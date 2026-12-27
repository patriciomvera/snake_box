import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s22806 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 6198817661073102192664) (lf 90117) (lf 90117)) (node (lf 1433647) (lf 10805739540) (lf 1433647) (lf 1433647)) (node (lf 135804250415255) (lf 1062930883167862804) (lf 135804250415255) (lf 135804250415255)) (node (lf 2105585) (lf 9003083075740035301450) (lf 2105585) (lf 2105585))) (node (node (lf 774704907479523466) (lf 7600815248872875294748) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1515689) (lf 945864784204152902) (lf 1515689) (lf 1515689)) (node (lf 16980353243) (lf 7305658333195195957270) (lf 16980353243) (lf 16980353243)) (lf 3326251)) (node (node (lf 10604445847) (lf 9150485867354883948574) (lf 10604445847) (lf 10604445847)) (node (lf 119310502125705) (lf 9076897037348888281096) (lf 119310502125705) (lf 119310502125705)) (node (lf 7584161833) (lf 111061680865316) (lf 7584161833) (lf 7584161833)) (lf 3506545)) (node (node (lf 1324087980348211239) (lf 9372026949020989390894) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 8781650092566125265038) (lf 675618011176157198) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69827109511223) (lf 11409358890) (lf 69827109511223) (lf 69827109511223)) (lf 1080983770423492698))) (node (node (node (lf 22541666230281) (lf 9297915701458217795608) (lf 22541666230281) (lf 22541666230281)) (node (lf 105015105904783) (lf 1098966829831716886) (lf 105015105904783) (lf 105015105904783)) (node (lf 9076798001593970114710) (lf 747678908983590932) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3547567)) (node (node (lf 783713206245908618) (lf 963856087936057372) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8523341879) (lf 78074452492296) (lf 8523341879) (lf 8523341879)) (node (lf 8523603999) (lf 134150485868566) (lf 8523603999) (lf 8523603999)) (lf 3211591)) (node (node (lf 7969822190145161576596) (lf 7379481348182792060968) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8634058124478226456770) (lf 675616916899020812) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 68726792233005) (lf 9224281854147646013476) (lf 68726792233005) (lf 68726792233005)) (lf 3441021)) (node (node (lf 89462576903014139050622984) (lf 9371909873022863589454) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 14027399313) (lf 1071934784021938190) (lf 14027399313) (lf 14027399313)) (node (lf 1153058410315284696) (lf 1071950177185366058) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 7822122127965194256400))) (node (node (node (lf 1812045835) (lf 7600959361861928157208) (lf 1812045835) (lf 1812045835)) (node (lf 3288702993) (lf 1125990077601628196) (lf 3288702993) (lf 3288702993)) (node (lf 16711885001) (lf 891794097059708948) (lf 16711885001) (lf 16711885001)) (lf 3375385)) (node (node (lf 114910844559497) (lf 9298122869240100470812) (lf 114910844559497) (lf 114910844559497)) (node (lf 2105535) (lf 9127018504) (lf 2105535) (lf 2105535)) (node (lf 1827037) (lf 1125990074983677978) (lf 1827037) (lf 1827037)) (lf 3195219)) (node (node (lf 120957017759892) (lf 7822347321140702724136) (lf 120957017759892) (lf 120957017759892)) (node (lf 1062963875027697804) (lf 7305676342096147333132) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 140203907735759) (lf 7453250308979743342630) (lf 140203907735759) (lf 140203907735759)) (lf 927848735823216664)) (node (node (lf 1342097980676988938) (lf 765700456466169864) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 12544200349672429731860) (lf 747675610448707598) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 68727732084845) (lf 135253487173706) (lf 68727732084845) (lf 68727732084845)) (lf 7822203192758487072784))) (node (node (node (lf 1155085) (lf 9372080980121890029592) (lf 1155085) (lf 1155085)) (node (lf 2007225) (lf 13556596769) (lf 2007225) (lf 2007225)) (node (lf 138003676356811) (lf 82470351618070) (lf 138003676356811) (lf 138003676356811)) (lf 3359007)) (node (node (lf 10182981046450943836164) (lf 9297933719155262193694) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 127007486189767) (lf 9127657480) (lf 127007486189767) (lf 127007486189767)) (node (lf 15705358530) (lf 16509747226) (lf 15705358530) (lf 15705358530)) (lf 3408225)) (node (node (lf 270365) (lf 9298122878036193493036) (lf 270365) (lf 270365)) (node (lf 114912858300559) (lf 9002902897670079692812) (lf 114912858300559) (lf 114912858300559)) (node (lf 111225898279995991730552880) (lf 8781541983078813581350) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 113262784528438)) (node (node (lf 90671650296583557193433100) (lf 725162012908371982) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1761367) (lf 1062927584633618446) (lf 1761367) (lf 1761367)) (node (lf 140204578889967) (lf 137454792163436) (lf 140204578889967) (lf 140204578889967)) (lf 7896134284241535614992)))) (node (node (node (node (lf 1597579) (lf 7526983234382605828120) (lf 1597579) (lf 1597579)) (node (lf 61026049810447) (lf 945844442366623764) (lf 61026049810447) (lf 61026049810447)) (node (lf 135804116164807) (lf 1125981278890573844) (lf 135804116164807) (lf 135804116164807)) (node (lf 3227907) (lf 1062964968028962898) (lf 3227907) (lf 3227907))) (node (node (lf 1171471) (lf 9371702679952213475356) (lf 1171471) (lf 1171471)) (node (lf 16711622809) (lf 111061479784522) (lf 16711622809) (lf 16711622809)) (node (lf 14832803997) (lf 9002758787979561713686) (lf 14832803997) (lf 14832803997)) (lf 3506477)) (node (node (lf 14362591383) (lf 9150512888952648220702) (lf 14362591383) (lf 14362591383)) (node (lf 118760746303624) (lf 78074720927756) (lf 118760746303624) (lf 118760746303624)) (node (lf 16846266603) (lf 130852890460196) (lf 16846266603) (lf 16846266603)) (lf 3342711)) (node (node (lf 127005338443943) (lf 1135020364117164086) (lf 127005338443943) (lf 127005338443943)) (node (lf 5436465169) (lf 82472901722126) (lf 5436465169) (lf 5436465169)) (node (lf 1684412239320891446) (lf 135251339690026) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 6420151563962208682000))) (node (node (node (lf 9740205152083120300036) (lf 7379481339386699038744) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 131404458746023) (lf 1318938) (lf 131404458746023) (lf 131404458746023)) (node (lf 5973401625) (lf 765693307493105684) (lf 5973401625) (lf 5973401625)) (lf 3211535)) (node (node (lf 927837191354310794) (lf 7822320292945868685340) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1564847) (lf 6124985639985762959368) (lf 1564847) (lf 1564847)) (node (lf 14967070879) (lf 945838392099880982) (lf 14967070879) (lf 14967070879)) (lf 3342663)) (node (node (lf 50029859676187) (lf 900812289283113000) (lf 50029859676187) (lf 50029859676187)) (node (lf 1679437) (lf 9395453964) (lf 1679437) (lf 1679437)) (node (lf 1135039063399416012) (lf 9076743930354720194596) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3359103)) (node (node (lf 92919941079177) (lf 9371909876321398472788) (lf 92919941079177) (lf 92919941079177)) (node (lf 50033618231379) (lf 90169483231246) (lf 50033618231379) (lf 50033618231379)) (node (lf 1153058410180837560) (lf 115462009143366) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 7526983229984559317008))) (node (node (node (lf 2885804043) (lf 8855337958876459368472) (lf 2885804043) (lf 2885804043)) (node (lf 11879702697) (lf 11141390374) (lf 11879702697) (lf 11879702697)) (node (lf 51133398278171) (lf 9076707892761608142868) (lf 51133398278171) (lf 51133398278171)) (lf 3162395)) (node (node (lf 1543675923) (lf 9372080982320913285148) (lf 1543675923) (lf 1543675923)) (node (lf 1450145) (lf 7748371176069194350600) (lf 1450145) (lf 1450145)) (node (lf 1826977) (lf 945847186716147738) (lf 1826977) (lf 1826977)) (lf 3342675)) (node (node (lf 17044242358287) (lf 7896161319033439420456) (lf 17044242358287) (lf 17044242358287)) (node (lf 44535523139655) (lf 9224137725765430362124) (lf 44535523139655) (lf 44535523139655)) (node (lf 140203773452495) (lf 108862791794726) (lf 140203773452495) (lf 140203773452495)) (lf 878294296917508126)) (node (node (lf 11611234443) (lf 945844441561317384) (lf 11611234443) (lf 11611234443)) (node (lf 119311307530389) (lf 765690008958222350) (lf 119311307530389) (lf 119311307530389)) (node (lf 139105067245805) (lf 130855977467986) (lf 139105067245805) (lf 139105067245805)) (lf 900799095143579664))) (node (node (node (lf 42334217707533) (lf 711654506655629340) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416491669) (lf 1319016) (lf 12416491669) (lf 12416491669)) (node (lf 1126021967399051466) (lf 6272631657866327261206) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3162407)) (node (node (lf 116558702772373) (lf 8043564129339985739806) (lf 116558702772373) (lf 116558702772373)) (node (lf 963883583378350274) (lf 137448081276936) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 958573) (lf 7453232293481722200100) (lf 958573) (lf 958573)) (lf 3514795)) (node (node (lf 1319069) (lf 1144009971319881774) (lf 1319069) (lf 1319069)) (node (lf 131405532717255) (lf 9224281840953506480140) (lf 131405532717255) (lf 131405532717255)) (node (lf 1153054011731837136) (lf 9224281855247157641254) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 963880284506996808)) (node (node (lf 130304007577771) (lf 17248141326) (lf 130304007577771) (lf 130304007577771)) (node (lf 52232641470487) (lf 6272568606372032331796) (lf 52232641470487) (lf 52232641470487)) (node (lf 140204310388927) (lf 135256305746036) (lf 140204310388927) (lf 140204310388927)) (lf 9371900831738748370960)))) (node (node (node (node (lf 2483101701) (lf 8043492068447412797464) (lf 2483101701) (lf 2483101701)) (node (lf 97318524510351) (lf 765700457405693974) (lf 97318524510351) (lf 97318524510351)) (node (lf 122609976533143) (lf 7453223277486374420500) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293443) (lf 1099009158747635816) (lf 3293443) (lf 3293443))) (node (node (lf 43433863667727) (lf 783712100693688348) (lf 43433863667727) (lf 43433863667727)) (node (lf 2056363) (lf 115459526295634) (lf 2056363) (lf 2056363)) (node (lf 1826911) (lf 765694407004733462) (lf 1826911) (lf 1826911)) (lf 3522871)) (node (node (lf 84628054252200188107210772) (lf 8855392005370522796062) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 50033081294923) (lf 9076437672385918910476) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040943819) (lf 7453376408669798318116) (lf 16040943819) (lf 16040943819)) (lf 3219847)) (node (node (lf 15436415143) (lf 1144030862041055286) (lf 15436415143) (lf 15436415143)) (node (lf 14027448525) (lf 8781325797102559870990) (lf 14027448525) (lf 14027448525)) (node (lf 136905775440087) (lf 8707755008982864412714) (lf 136905775440087) (lf 136905775440087)) (lf 7822104113566684741648))) (node (node (node (lf 110512261243017) (lf 8855220865286147522584) (lf 110512261243017) (lf 110512261243017)) (node (lf 8781505959783715651750) (lf 1157518573728776228) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8120901657) (lf 115458653700116) (lf 8120901657) (lf 8120901657)) (lf 3490065)) (node (node (lf 44531361898505) (lf 9371846795140289593372) (lf 44531361898505) (lf 44531361898505)) (node (lf 17114325167) (lf 7748299118475156291592) (lf 17114325167) (lf 17114325167)) (node (lf 17114587343) (lf 9076870023447705403414) (lf 17114587343) (lf 17114587343)) (lf 3244363)) (node (node (lf 10404368996933625331722) (lf 1144006672784998440) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 12249124504285802504204) (lf 1098955282677186572) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 1957999) (lf 1107975676206317604) (lf 1957999) (lf 1957999)) (lf 3506559)) (node (node (lf 101716168319113) (lf 9372081014206750490710) (lf 101716168319113) (lf 101716168319113)) (node (lf 120410953392339) (lf 9002749776382260445198) (lf 120410953392339) (lf 120410953392339)) (node (lf 207816154374234) (lf 134153707094086) (lf 207816154374234) (lf 207816154374234)) (lf 6420223621556246741008))) (node (node (node (lf 5033517067) (lf 9298086838244058185752) (lf 5033517067) (lf 5033517067)) (node (lf 11879686289) (lf 11409825834) (lf 11879686289) (lf 11879686289)) (node (lf 67626072694811) (lf 9076743921558627172372) (lf 67626072694811) (lf 67626072694811)) (lf 3293467)) (node (node (lf 5570224147) (lf 7527028273677414498334) (lf 5570224147) (lf 5570224147)) (node (lf 1663171) (lf 747672311913824264) (lf 1663171) (lf 1663171)) (node (lf 1777873) (lf 1107978974740693018) (lf 1777873) (lf 1777873)) (lf 3490133)) (node (node (lf 122606218043535) (lf 9298122875837170237480) (lf 122606218043535) (lf 122606218043535)) (node (lf 61028197556295) (lf 9396092940) (lf 61028197556295) (lf 61028197556295)) (node (lf 9372026984762366017710) (lf 129753513033766) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 954870334661230632)) (node (node (lf 26941055131685) (lf 1157506477490077708) (lf 26941055131685) (lf 26941055131685)) (node (lf 134704738771093) (lf 9530310670) (lf 134704738771093) (lf 134704738771093)) (node (lf 2089087) (lf 15838576744) (lf 2089087) (lf 2089087)) (lf 7527172381168909221904))) (node (node (node (lf 80999653353768227677749252) (lf 7822131141761518780444) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 31339772698647) (lf 15973228654) (lf 31339772698647) (lf 31339772698647)) (node (lf 6241820749) (lf 7748371183765775745046) (lf 6241820749) (lf 6241820749)) (lf 3309863)) (node (node (lf 47832447000599) (lf 927828389891850270) (lf 47832447000599) (lf 47832447000599)) (node (lf 1646665) (lf 9002920909869565952008) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 93469494558756) (lf 16040911047) (lf 16040911047)) (lf 3211631)) (node (node (lf 24741763391493) (lf 9150512897748741242926) (lf 24741763391493) (lf 24741763391493)) (node (lf 131405532717199) (lf 9003083041655174840332) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727597867093) (lf 9224317884044176670758) (lf 68727597867093) (lf 68727597867093)) (lf 954876383787122766)) (node (node (lf 97318390243469) (lf 1071945231530573838) (lf 97318390243469) (lf 97318390243469)) (node (lf 65426780905495) (lf 7748308132271480815636) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445881518900173848766) (lf 9002920943954426413126) (lf 9445881518900173848766) (lf 9445881518900173848766)) (lf 5829873772398985314328)))) (node (node (node (node (lf 1122313) (lf 9371657641756916432920) (lf 1122313) (lf 1122313)) (node (lf 131403519221903) (lf 945844442500841494) (lf 131403519221903) (lf 131403519221903)) (node (lf 8191327264458147414166) (lf 9224110708565712601108) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3416479)) (node (node (lf 87420906365067) (lf 9297942725255005323292) (lf 87420906365067) (lf 87420906365067)) (node (lf 8389107741) (lf 76974940848136) (lf 8389107741) (lf 8389107741)) (node (lf 8523604055) (lf 115458787917846) (lf 8523604055) (lf 8523604055)) (lf 3440961)) (node (node (lf 101715094462601) (lf 9298239963929923944478) (lf 101715094462601) (lf 101715094462601)) (node (lf 120410416455883) (lf 81373255860236) (lf 120410416455883) (lf 120410416455883)) (node (lf 1941613) (lf 9076689887159191650340) (lf 1941613) (lf 1941613)) (lf 3342715)) (node (node (lf 22542605918217) (lf 9298113886230101524552) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027432137) (lf 765690004797341710) (lf 14027432137) (lf 14027432137)) (node (lf 136356019618006) (lf 8781559999676346351658) (lf 136356019618006) (lf 136356019618006)) (lf 6198808649475800924176))) (node (node (node (lf 109962438312073) (lf 963853888912801816) (lf 109962438312073) (lf 109962438312073)) (node (lf 1450033) (lf 17248321572) (lf 1450033) (lf 1450033)) (node (lf 14564384921) (lf 134150351650836) (lf 14564384921) (lf 14564384921)) (lf 3211543)) (node (node (lf 97316511015053) (lf 7896161312436369653788) (lf 97316511015053) (lf 97316511015053)) (node (lf 96718788214909369626001440) (lf 6272568599774962565128) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1056861) (lf 90166933094426) (lf 1056861) (lf 1056861)) (lf 3375437)) (node (node (lf 51129237069845) (lf 8043681228427855724584) (lf 51129237069845) (lf 51129237069845)) (node (lf 130306155323533) (lf 7453223273088327909388) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826438094895) (lf 9224434976534976888868) (lf 69826438094895) (lf 69826438094895)) (lf 981891930814890000)) (node (node (lf 828759099802173576) (lf 725157614459142152) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1744981) (lf 91268994875406) (lf 1744981) (lf 1744981)) (node (lf 17114816747) (lf 13556842570) (lf 17114816747) (lf 17114816747)) (lf 9297915697060171284496))) (node (node (node (lf 11476787339) (lf 9371900836136794882072) (lf 11476787339) (lf 11476787339)) (node (lf 16174686353) (lf 93469293740074) (lf 16174686353) (lf 16174686353)) (node (lf 121510733439179) (lf 9224443974938138624020) (lf 121510733439179) (lf 121510733439179)) (lf 3440925)) (node (node (lf 15944596496389) (lf 6420241643651337650206) (lf 15944596496389) (lf 15944596496389)) (node (lf 179225630408775) (lf 9002776794681489833992) (lf 179225630408775) (lf 179225630408775)) (node (lf 9445732885817342951584) (lf 14093533210) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3359067)) (node (node (lf 999903581619609750) (lf 9372080988917983051816) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 61028197523471) (lf 135249326424076) (lf 61028197523471) (lf 61028197523471)) (node (lf 9372022478413690945710) (lf 137450094542886) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 900827139535339566)) (node (node (lf 59926403964965) (lf 891801246301208588) (lf 59926403964965) (lf 59926403964965)) (node (lf 9003002018649834406036) (lf 137448483930126) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 69827243663423) (lf 16778215528) (lf 69827243663423) (lf 69827243663423)) (lf 8043681215233716191248))) (node (node (node (lf 112711552835723) (lf 9297870667660967264284) (lf 112711552835723) (lf 112711552835723)) (node (lf 93696104730989123407757334) (lf 17248977012) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6241755165) (lf 9076536757075279380502) (lf 6241755165) (lf 6241755165)) (lf 3195179)) (node (node (lf 10256777031044749778962) (lf 1144001175226859550) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 48933166964745) (lf 1071931485487693832) (lf 48933166964745) (lf 48933166964745)) (node (lf 15503777959) (lf 8781415881189735350308) (lf 15503777959) (lf 15503777959)) (lf 3342703)) (node (node (lf 11611218085) (lf 9298113871936450363438) (lf 11611218085) (lf 11611218085)) (node (lf 8781650092566125297862) (lf 6051198666989325418510) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16712114389) (lf 9076870032243798425638) (lf 16712114389) (lf 16712114389)) (lf 1135020368882270286)) (node (node (lf 792728653582860428) (lf 747686058761961492) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 135804250415315) (lf 747678904554307604) (lf 135804250415315) (lf 135804250415315)) (node (lf 1056881) (lf 1062960569982451786) (lf 1056881) (lf 1056881)) (lf 7379400274593406222360))))) (node (node (node (node (node (lf 155653) (lf 6346391613663047041048) (lf 155653) (lf 155653)) (node (lf 26941189349415) (lf 891801246838079508) (lf 26941189349415) (lf 26941189349415)) (node (lf 122609976631495) (lf 1071938082556821524) (lf 122609976631495) (lf 122609976631495)) (node (lf 3187075) (lf 9076870052035007725642) (lf 3187075) (lf 3187075))) (node (node (lf 918820095555379338) (lf 7822176177757792567324) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1515673) (lf 1071965573770756166) (lf 1515673) (lf 1515673)) (node (lf 14832853149) (lf 7748380190965030502422) (lf 14832853149) (lf 14832853149)) (lf 3391789)) (node (node (lf 117658348617879) (lf 7822347315643144585246) (lf 117658348617879) (lf 117658348617879)) (node (lf 118761216090310) (lf 9224470989938833129480) (lf 118761216090310) (lf 118761216090310)) (node (lf 62129453998121) (lf 115459727441956) (lf 62129453998121) (lf 62129453998121)) (lf 3539313)) (node (node (lf 161631296618535) (lf 9372080992216517935150) (lf 161631296618535) (lf 161631296618535)) (node (lf 8781650092016033906830) (lf 6051207674188580175886) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528440148023) (lf 129753781469226) (lf 66528440148023) (lf 66528440148023)) (lf 1135039060579942512))) (node (node (node (lf 40133852274697) (lf 9371702677753190219800) (lf 40133852274697) (lf 40133852274697)) (node (lf 131404458746027) (lf 1107974029086474262) (lf 131404458746027) (lf 131404458746027)) (node (lf 1777753) (lf 93468420816916) (lf 1777753) (lf 1777753)) (lf 3383707)) (node (node (lf 927828394321764490) (lf 1134992876326273052) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 4228243487) (lf 639585920856735752) (lf 4228243487) (lf 4228243487)) (node (lf 14967070935) (lf 135249997512726) (lf 14967070935) (lf 14967070935)) (lf 3227975)) (node (node (lf 7969822190145161576584) (lf 7822203205952626606120) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8634004080183119200394) (lf 8781325796003048243212) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13429788193594314162220) (lf 945846088681275428) (lf 13429788193594314162220) (lf 13429788193594314162220)) (lf 3473789)) (node (node (lf 89464347826477860678582280) (lf 9372081009808703979598) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 16174948497) (lf 1098956382188814350) (lf 16174948497) (lf 16174948497)) (node (lf 1153058410315284664) (lf 1107978974741200938) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 7895909104260166680592))) (node (node (node (lf 2885787659) (lf 7822320290746845429784) (lf 2885787659) (lf 2885787659)) (node (lf 7583703081) (lf 1157562554194542628) (lf 7583703081) (lf 7583703081)) (node (lf 14564270233) (lf 7748542319452104507412) (lf 14564270233) (lf 14564270233)) (lf 3408153)) (node (node (lf 7674566190327676371080) (lf 9371909845535072895004) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1515697) (lf 74773770223624) (lf 1515697) (lf 1515697)) (node (lf 1827033) (lf 765703198936973338) (lf 1827033) (lf 1827033)) (lf 3227987)) (node (node (lf 120957017759884) (lf 8855364989270316662824) (lf 120957017759884) (lf 120957017759884)) (node (lf 1062970472097464460) (lf 7453250294686092181516) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507191861423) (lf 7748398214159633039398) (lf 132507191861423) (lf 132507191861423)) (lf 954870333587488792)) (node (node (lf 163830185680906) (lf 10805641224) (lf 163830185680906) (lf 163830185680906)) (node (lf 102762974726248130400632852) (lf 8781397854696597929998) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 114852675792889672658419804) (lf 137452510462026) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 8043564121643404345360))) (node (node (node (lf 15944059559947) (lf 6198817663272125448220) (lf 15944059559947) (lf 15944059559947)) (node (lf 1351829) (lf 13557309514) (lf 1351829) (lf 1351829)) (node (lf 138003407855819) (lf 1071939182068449302) (lf 138003407855819) (lf 138003407855819)) (lf 3440927)) (node (node (lf 10537345173) (lf 7379481342685233922078) (lf 10537345173) (lf 10537345173)) (node (lf 127008023060679) (lf 130851011411976) (lf 127008023060679) (lf 127008023060679)) (node (lf 893033) (lf 16778215450) (lf 893033) (lf 893033)) (lf 3440993)) (node (node (lf 270361) (lf 900815587817996334) (lf 270361) (lf 270361)) (node (lf 131405666967751) (lf 7748542315054057996300) (lf 131405666967751) (lf 131405666967751)) (node (lf 111225898279994892218925104) (lf 9076689888258703278118) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 117660831105078)) (node (node (lf 90673421238059478307602444) (lf 747686058359308302) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 48934106587207) (lf 1098956382189453326) (lf 48934106587207) (lf 48934106587207)) (node (lf 140204578889951) (lf 134156391448686) (lf 140204578889951) (lf 140204578889951)) (lf 8043708236831480463376)))) (node (node (node (node (lf 1589386) (lf 7600770210677578252312) (lf 1589386) (lf 1589386)) (node (lf 61026049777679) (lf 1157540562887917588) (lf 61026049777679) (lf 61026049777679)) (node (lf 118211661586583) (lf 6125057704176870785044) (lf 118211661586583) (lf 118211661586583)) (node (lf 3252619) (lf 1071972167417921618) (lf 3252619) (lf 3252619))) (node (node (lf 25840603766799) (lf 6420241642551826022428) (lf 25840603766799) (lf 25840603766799)) (node (lf 1564843) (lf 1071967772794011722) (lf 1564843) (lf 1564843)) (node (lf 16980353229) (lf 9076545764274534137878) (lf 16980353229) (lf 16980353229)) (lf 3522863)) (node (node (lf 1253401) (lf 9371873817837565493278) (lf 1253401) (lf 1253401)) (node (lf 972891882211819656) (lf 7305550241306580729868) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 15906726091) (lf 134151425392676) (lf 15906726091) (lf 15906726091)) (lf 3449251)) (node (node (lf 11678318759) (lf 1144027563506122806) (lf 11678318759) (lf 11678318759)) (node (lf 7583965257) (lf 7305586271203111387150) (lf 7583965257) (lf 7583965257)) (node (lf 1684415537855774774) (lf 137450362978346) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 684626311821590544))) (node (node (node (lf 9740205152083657170948) (lf 7600842268271616311320) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 131403384938639) (lf 111061479538714) (lf 131403384938639) (lf 131403384938639)) (node (lf 5973385289) (lf 9224137730163476873236) (lf 5973385289) (lf 5973385289)) (lf 3244303)) (node (node (lf 1187857) (lf 7896107269240841109532) (lf 1187857) (lf 1187857)) (node (lf 1564831) (lf 81372987424776) (lf 1564831) (lf 1564831)) (node (lf 14967038159) (lf 8781596017478249103382) (lf 14967038159) (lf 14967038159)) (lf 3375433)) (node (node (lf 50029859659795) (lf 954855485616865320) (lf 50029859659795) (lf 50029859659795)) (node (lf 51132458688525) (lf 891789696731136012) (lf 51132458688525) (lf 51132458688525)) (node (lf 1135039063399415980) (lf 9224317882944665042980) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3383707)) (node (node (lf 97318121824393) (lf 8855419056655101018196) (lf 97318121824393) (lf 97318121824393)) (node (lf 1522263958689046546) (lf 7453223274187839537166) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 2056315) (lf 13288407110) (lf 2056315) (lf 2056315)) (lf 7822131135164449013776))) (node (node (node (lf 5033287691) (lf 9298059816646293913624) (lf 5033287691) (lf 5033287691)) (node (lf 11879702673) (lf 909818394999078950) (lf 11879702673) (lf 11879702673)) (node (lf 51133398212635) (lf 9224281845351552991252) (lf 51133398212635) (lf 51133398212635)) (lf 3195163)) (node (node (lf 1812111379) (lf 6420223629252828135454) (lf 1812111379) (lf 1812111379)) (node (lf 2105521) (lf 9076536749378697986056) (lf 2105521) (lf 2105521)) (node (lf 1810649) (lf 1125991174495322138) (lf 1810649) (lf 1810649)) (lf 3375445)) (node (node (lf 86441664369572614550798358) (lf 9298113868637915480104) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 61028331806795) (lf 108861046964236) (lf 61028331806795) (lf 61028331806795)) (node (lf 140203773452463) (lf 111061815083046) (lf 140203773452463) (lf 140203773452463)) (lf 878297595452440606)) (node (node (lf 15772000427) (lf 1071945231127920648) (lf 15772000427) (lf 15772000427)) (node (lf 134705007206611) (lf 108861181181966) (lf 134705007206611) (lf 134705007206611)) (node (lf 1153060609606975724) (lf 134154512400466) (lf 1153060609606975724) (lf 1153060609606975724)) (lf 954842291477331984))) (node (node (node (lf 42333143932933) (lf 7379409283991684235292) (lf 42333143932933) (lf 42333143932933)) (node (lf 16443187365) (lf 1056872) (lf 16443187365) (lf 16443187365)) (node (lf 1126020867820241098) (lf 90170020102166) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3211559)) (node (node (lf 1237015) (lf 8855220868584682405918) (lf 1237015) (lf 1237015)) (node (lf 1035941177416278210) (lf 891787499989942280) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 892965) (lf 7748380198661611896868) (lf 892965) (lf 892965)) (lf 3539297)) (node (node (lf 1319065) (lf 9150485876150976970798) (lf 1319065) (lf 1319065)) (node (lf 113813078204559) (lf 8781596011980690964492) (lf 113813078204559) (lf 113813078204559)) (node (lf 1153054011731607728) (lf 945847188192903206) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 981894683016511560)) (node (node (lf 95119232770189) (lf 891801246435426318) (lf 95119232770189) (lf 95119232770189)) (node (lf 65426781003847) (lf 82473304375316) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445881521099734106334) (lf 137455329034356) (lf 9445881521099734106334) (lf 9445881521099734106334)) (lf 8043744265628499492880)))) (node (node (node (node (lf 1409392645) (lf 8855148807692109463576) (lf 1409392645) (lf 1409392645)) (node (lf 131403519221931) (lf 10805755926) (lf 131403519221931) (lf 131403519221931)) (node (lf 135804653068439) (lf 7748371182666264117268) (lf 135804653068439) (lf 135804653068439)) (node (lf 3318163) (lf 1108019656671527016) (lf 3318163) (lf 3318163))) (node (node (lf 9961448981879765196810) (lf 7600842270470639566876) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 16778772650) (lf 1108000967859552338) (lf 16778772650) (lf 16778772650)) (node (lf 6376087631) (lf 8781415873493153955862) (lf 6376087631) (lf 6376087631)) (lf 3350935)) (node (node (lf 84628054252200188107210760) (lf 9298113863140357341214) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1486230763086635018) (lf 6051198665889813790732) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 16040943787) (lf 7748524313849688014884) (lf 16040943787) (lf 16040943787)) (lf 3244411)) (node (node (lf 15436464295) (lf 1144046255204073526) (lf 15436464295) (lf 15436464295)) (node (lf 14027448521) (lf 9076473702282449567758) (lf 14027448521) (lf 14027448521)) (node (lf 140204310323415) (lf 9224263843047671382058) (lf 140204310323415) (lf 140204310323415)) (lf 7895891089861657165840))) (node (node (node (lf 92369178460297) (lf 900803493190090776) (lf 92369178460297) (lf 92369178460297)) (node (lf 8781442908838841073806) (lf 11006148641) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14564384981) (lf 9932963860) (lf 14564384981) (lf 14564384981)) (lf 3522833)) (node (node (lf 82209907429036952849072136) (lf 7896134290838605381660) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 17114325151) (lf 666607518621007880) (lf 17114325151) (lf 17114325151)) (node (lf 14966972575) (lf 11006148634) (lf 14966972575) (lf 14966972575)) (lf 3260747)) (node (node (lf 10404368998033136959498) (lf 7527172394363048755240) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 130306155323595) (lf 6272631652368769122316) (lf 130306155323595) (lf 130306155323595)) (node (lf 69826572574799) (lf 1125990074984235044) (lf 69826572574799) (lf 69826572574799)) (lf 3539327)) (node (node (lf 828759099802173604) (lf 9372026973210245202010) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 117661972979906) (lf 9076536752677232869390) (lf 117661972979906) (lf 117661972979906)) (node (lf 17114833147) (lf 135253218738246) (lf 17114833147) (lf 17114833147)) (lf 7379454313390888255504))) (node (node (node (lf 9597722763) (lf 9371873814539030609944) (lf 9597722763) (lf 9597722763)) (node (lf 16174686381) (lf 891806195512819754) (lf 16174686381) (lf 16174686381)) (node (lf 67626072629275) (lf 9224317874148572020756) (lf 67626072629275) (lf 67626072629275)) (lf 3326235)) (node (node (lf 5570256915) (lf 7822176178857304195102) (lf 5570256915) (lf 5570256915)) (node (lf 1728707) (lf 8781397851398063046664) (lf 1728707) (lf 1728707)) (node (lf 2105561) (lf 1125993373518610458) (lf 2105561) (lf 2105561)) (lf 3539285)) (node (node (lf 122608365592727) (lf 9371909852132142661672) (lf 122608365592727) (lf 122608365592727)) (node (lf 43435743043599) (lf 129751768203276) (lf 43435743043599) (lf 43435743043599)) (node (lf 8855513644349823500462) (lf 130853024677926) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 963877533915988008)) (node (node (lf 26941055131661) (lf 747686058225090572) (lf 26941055131661) (lf 26941055131661)) (node (lf 134705007206549) (lf 130851414065166) (lf 134705007206549) (lf 134705007206549)) (node (lf 69827243729007) (lf 15972810856) (lf 69827243729007) (lf 69827243729007)) (lf 7600959357463881646096))) (node (node (node (lf 81000833945388945089052676) (lf 7895918118056491204636) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 34638307581975) (lf 16375513121) (lf 34638307581975) (lf 34638307581975)) (node (lf 8389369941) (lf 738672809240461334) (lf 8389369941) (lf 8389369941)) (lf 3326247)) (node (node (lf 30238650327059) (lf 954849988058726430) (lf 30238650327059) (lf 30238650327059)) (node (lf 57729796874311) (lf 9224281838754483224584) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911015) (lf 7305676355290286866468) (lf 16040911015) (lf 16040911015)) (lf 3244399)) (node (node (lf 3020234789) (lf 9298086850338686091310) (lf 3020234789) (lf 3020234789)) (node (lf 131406606491847) (lf 9076870017950147264524) (lf 131406606491847) (lf 131406606491847)) (node (lf 8121131093) (lf 1071947978162110502) (lf 8121131093) (lf 8121131093)) (lf 963883583041880142)) (node (node (lf 130304007577765) (lf 1098966829294845966) (lf 130304007577765) (lf 130304007577765)) (node (lf 103367511432038939215151174) (lf 675621314945531924) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1056895) (lf 945864780378947654) (lf 1056895) (lf 1056895)) (lf 6198808653873847435288)))) (node (node (node (node (lf 13745036271621) (lf 6420223625954293252120) (lf 13745036271621) (lf 13745036271621)) (node (lf 105015105904807) (lf 88520753217558) (lf 105015105904807) (lf 105015105904807)) (node (lf 9076798002144061571222) (lf 91269397528596) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3449251)) (node (node (lf 113809185431691) (lf 9371729701549977747484) (lf 113809185431691) (lf 113809185431691)) (node (lf 1564735) (lf 630578721601978376) (lf 1564735) (lf 1564735)) (node (lf 6376054815) (lf 10067181590) (lf 6376054815) (lf 6376054815)) (lf 3473729)) (node (node (lf 119307280507017) (lf 9372026940224896368670) (lf 119307280507017) (lf 119307280507017)) (node (lf 113813212455051) (lf 7453151215494289850380) (lf 113813212455051) (lf 113813212455051)) (node (lf 7584194637) (lf 7748542328248197529636) (lf 7584194637) (lf 7584194637)) (lf 3375485)) (node (node (lf 57727112241189) (lf 9298122893429356281928) (lf 57727112241189) (lf 57727112241189)) (node (lf 16174948557) (lf 891790796242763790) (lf 16174948557) (lf 16174948557)) (node (lf 139654554501334) (lf 9076707904856236048426) (lf 139654554501334) (lf 139654554501334)) (lf 6420169578360718196752))) (node (node (node (lf 900812294652559497) (lf 1134990677303017496) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 3288719405) (lf 909817295487451172) (lf 3288719405) (lf 3288719405)) (node (lf 14564368585) (lf 135249863294996) (lf 14564368585) (lf 14564368585)) (lf 3227927)) (node (node (lf 97316511015049) (lf 9371900838335818137628) (lf 97316511015049) (lf 97316511015049)) (node (lf 1564857) (lf 82472499068936) (lf 1564857) (lf 1564857)) (node (lf 729169) (lf 1062939679260966938) (lf 729169) (lf 729169)) (lf 3457357)) (node (node (lf 85837127663781805736230924) (lf 8855337967672552390696) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 130306960629901) (lf 8781388846397831544844) (lf 130306960629901) (lf 130306960629901)) (node (lf 1648379043718479918) (lf 9224443983734231646244) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 878288798956634136)) (node (node (lf 828759099802157192) (lf 725160912994074632) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 48933972369429) (lf 7305658328797149446158) (lf 48933972369429) (lf 48933972369429)) (node (lf 17114816731) (lf 129755928952906) (lf 17114816731) (lf 17114816731)) (lf 8043555114444149587984))) (node (node (node (lf 13624270987) (lf 9298122867041077215256) (lf 13624270987) (lf 13624270987)) (node (lf 8855234388183685070992) (lf 1071950180607967274) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 138003542139091) (lf 747680004065935382) (lf 138003542139091) (lf 138003542139091)) (lf 3473693)) (node (node (lf 46731190542357) (lf 7379472335485979164702) (lf 46731190542357) (lf 46731190542357)) (node (lf 179226167279687) (lf 108860778528776) (lf 179226167279687) (lf 179226167279687)) (node (lf 1925351) (lf 851994) (lf 1925351) (lf 1925351)) (lf 3539291)) (node (node (lf 999903581619609742) (lf 8043564137036567134252) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 100949364644900102929465414) (lf 137448349712396) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1974385) (lf 7453376409769309945894) (lf 1974385) (lf 1974385)) (lf 927848737299611694)) (node (node (lf 33538124898317) (lf 88520082128908) (lf 33538124898317) (lf 33538124898317)) (node (lf 1098997070630109332) (lf 7748542316153569624078) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 115457138711704186634616894) (lf 130857722298476) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 8855337954478412857360))) (node (node (node (lf 95118293082253) (lf 9371657643955939688476) (lf 95118293082253) (lf 95118293082253)) (node (lf 3825655849) (lf 16510099574) (lf 3825655849) (lf 3825655849)) (node (lf 8389369885) (lf 9224110709665224228886) (lf 8389369885) (lf 8389369885)) (lf 3244331)) (node (node (lf 10256777044238889312274) (lf 7527172388865490616350) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 57729259986953) (lf 1107960283043528712) (lf 57729259986953) (lf 57729259986953)) (node (lf 1108016365720617126) (lf 9076563786369625047076) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3375473)) (node (node (lf 11544101029) (lf 9371900848231422787630) (lf 11544101029) (lf 11544101029)) (node (lf 8191291231262545068174) (lf 6272559595874242691086) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980549845) (lf 108863060230186) (lf 16980549845) (lf 16980549845)) (lf 1144027568137027662)) (node (node (lf 1062946280693907620) (lf 1157516373631746068) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 119311441748119) (lf 765693303332225044) (lf 119311441748119) (lf 119311441748119)) (node (lf 2105599) (lf 1071967769371410506) (lf 2105599) (lf 2105599)) (lf 7600761203478323494936))))) (node (node (node (node (node (lf 155659) (lf 6420178589958019465240) (lf 155659) (lf 155659)) (node (lf 25841409253391) (lf 909815645347594260) (lf 25841409253391) (lf 25841409253391)) (node (lf 135804653068499) (lf 1098959680723697684) (lf 135804653068499) (lf 135804653068499)) (node (lf 3195139) (lf 9076897073632771997770) (lf 3195139) (lf 3195139))) (node (node (lf 918828891648401546) (lf 7895963154052764991516) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 2039993) (lf 1107994370789785670) (lf 2039993) (lf 2039993)) (node (lf 14832804045) (lf 747680008495218710) (lf 14832804045) (lf 14832804045)) (lf 3440941)) (node (node (lf 117658348617879) (lf 7896134291938117009438) (lf 117658348617879) (lf 117658348617879)) (node (lf 972891882211819656) (lf 6051171644292049518604) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 13282196226605859799080) (lf 11006705700) (lf 13282196226605859799080) (lf 13282196226605859799080)) (lf 3252619)) (node (node (lf 161631833489447) (lf 963880277192015926) (lf 161631833489447) (lf 161631833489447)) (node (lf 5436465225) (lf 6124994650483552600078) (lf 5436465225) (lf 5436465225)) (node (lf 69826975031351) (lf 130853293113386) (lf 69826975031351) (lf 69826975031351)) (lf 5756068777307456864272))) (node (node (node (lf 40134926016521) (lf 7895981166252251250712) (lf 40134926016521) (lf 40134926016521)) (node (lf 131403384971407) (lf 91270269943834) (lf 131403384971407) (lf 131403384971407)) (node (lf 5973401685) (lf 7453250299084138692628) (lf 5973401685) (lf 5973401685)) (lf 3211529)) (node (node (lf 927837190414786698) (lf 1144000075715231772) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 8523341871) (lf 5534689829625983565832) (lf 8523341871) (lf 8523341871)) (node (lf 14967070927) (lf 137449020801046) (lf 14967070927) (lf 14967070927)) (lf 3260743)) (node (node (lf 7969822190145161560200) (lf 9297942731852075089960) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8634058123378647646346) (lf 738667307118837772) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 132507057627309) (lf 8781596025174830497828) (lf 132507057627309) (lf 132507057627309)) (lf 3506557)) (node (node (lf 97318121824421) (lf 8855401042256591503444) (lf 97318121824421) (lf 97318121824421)) (node (lf 8855378520966094717072) (lf 1107963581577773070) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 9445854497302812229816) (lf 9076870034442821681194) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 9371648630159615164432))) (node (node (node (lf 5033271307) (lf 7896107267041817853976) (lf 5033271307) (lf 5033271307)) (node (lf 7583703057) (lf 765703206922960934) (lf 7583703057) (lf 7583703057)) (node (lf 16711884953) (lf 909808495569223700) (lf 16711884953) (lf 16711884953)) (lf 3424537)) (node (node (lf 7674638256168252850316) (lf 9298239962830412316700) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1515681) (lf 1098953083653931016) (lf 1515681) (lf 1515681)) (node (lf 1827025) (lf 11140382746) (lf 1827025) (lf 1827025)) (lf 3277139)) (node (node (lf 990879889489035404) (lf 9298086847040151207976) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1062970472298815628) (lf 7748398199865981878284) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 140203773485263) (lf 765703203097755686) (lf 140203773485263) (lf 140203773485263)) (lf 954870333855924252)) (node (node (lf 163830319898634) (lf 891801246032773128) (lf 163830319898634) (lf 163830319898634)) (node (lf 12544308438262711230484) (lf 93468018163726) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 114852675792889672121417788) (lf 14093713490) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 8855220860888101011472))) (node (node (node (lf 24740957921293) (lf 6346391615862070296604) (lf 24740957921293) (lf 24740957921293)) (node (lf 2007205) (lf 14094180434) (lf 2007205) (lf 2007205)) (node (lf 999920078253867210) (lf 1098960780235325462) (lf 999920078253867210) (lf 999920078253867210)) (lf 3490079)) (node (node (lf 14295441557) (lf 7600842271570151194654) (lf 14295441557) (lf 14295441557)) (node (lf 127008023109831) (lf 134149546344456) (lf 127008023109831) (lf 127008023109831)) (node (lf 958569) (lf 91270471270436) (lf 958569) (lf 958569)) (lf 3473761)) (node (node (lf 270353) (lf 927837185984872494) (lf 270353) (lf 270353)) (node (lf 114912858267791) (lf 8781559983183671934988) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507192107185) (lf 7748542329347709157414) (lf 132507192107185) (lf 132507192107185)) (lf 927851487487967304)) (node (node (lf 97318390292645) (lf 765700456868823054) (lf 97318390292645) (lf 97318390292645)) (node (lf 48934106587159) (lf 6051207677487115059220) (lf 48934106587159) (lf 48934106587159)) (node (lf 140204578889919) (lf 135255903092846) (lf 140204578889919) (lf 140204578889919)) (lf 7896161305839299887120)))) (node (node (node (node (lf 872488965) (lf 7822131139562495524888) (lf 872488965) (lf 872488965)) (node (lf 91277957943850287122137102) (lf 1071945231933227028) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 135804116164759) (lf 6272631656766815633428) (lf 135804116164759) (lf 135804116164759)) (node (lf 3260675) (lf 9003083080138081812562) (lf 3260675) (lf 3260675))) (node (node (lf 43432789811215) (lf 7895981168451274506268) (lf 43432789811215) (lf 43432789811215)) (node (lf 2056383) (lf 1098989370558283850) (lf 2056383) (lf 2056383)) (node (lf 14832738461) (lf 93468555034646) (lf 14832738461) (lf 14832738461)) (lf 3359031)) (node (node (lf 13745439023113) (lf 7896161313535881281566) (lf 13745439023113) (lf 13745439023113)) (node (lf 118761216090248) (lf 7453124193896525578252) (lf 118761216090248) (lf 118761216090248)) (node (lf 15906726059) (lf 135250937036836) (lf 15906726059) (lf 15906726059)) (lf 3187075)) (node (node (lf 126455515512999) (lf 963886874261880886) (lf 126455515512999) (lf 126455515512999)) (node (lf 5436416017) (lf 7453160223793056235534) (lf 5436416017) (lf 5436416017)) (node (lf 140204444672231) (lf 7453376411968333201450) (lf 140204444672231) (lf 140204444672231)) (lf 7379382255796850196496))) (node (node (node (lf 92919001391241) (lf 7822203197156533583896) (lf 92919001391241) (lf 92919001391241)) (node (lf 131404458745999) (lf 130852689133594) (lf 131404458745999) (lf 131404458745999)) (node (lf 8120901717) (lf 108861583835156) (lf 8120901717) (lf 8120901717)) (lf 3293455)) (node (node (lf 9346855575561) (lf 8855337961075482624028) (lf 9346855575561) (lf 9346855575561)) (node (lf 2089151) (lf 7305577260705321746440) (lf 2089151) (lf 2089151)) (node (lf 17114587351) (lf 1071939182069088278) (lf 17114587351) (lf 17114587351)) (lf 3490121)) (node (node (lf 10404098780955983101962) (lf 963862685005824040) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 59928551710733) (lf 909804095509053452) (lf 59928551710733) (lf 59928551710733)) (node (lf 1080994218401956012) (lf 1062939679261524004) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3408255)) (node (node (lf 101716168335497) (lf 9372026969911710318676) (lf 101716168335497) (lf 101716168335497)) (node (lf 1522266157712302098) (lf 738668411193950222) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 207816154382459) (lf 129755660517446) (lf 207816154382459) (lf 207816154382459)) (lf 7895918111459421437968))) (node (node (node (lf 2885902347) (lf 7896134288639582126104) (lf 2885902347) (lf 2885902347)) (node (lf 16174686383) (lf 945847192018108454) (lf 16174686383) (lf 16174686383)) (node (lf 67626072694859) (lf 945837292588253204) (lf 67626072694859) (lf 67626072694859)) (lf 3244315)) (node (node (lf 5570207763) (lf 756691602441043998) (lf 5570207763) (lf 5570207763)) (node (lf 1153025970560958624) (lf 91268592222216) (lf 1153025970560958624) (lf 1153025970560958624)) (node (lf 1810641) (lf 11408850970) (lf 1810641) (lf 1810641)) (lf 3391829)) (node (node (lf 86441664369572614550765582) (lf 9371900844932887904296) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 44535523106831) (lf 111060070252556) (lf 44535523106831) (lf 44535523106831)) (node (lf 131407143362735) (lf 115459861659686) (lf 131407143362735) (lf 131407143362735)) (lf 963877533244899358)) (node (node (lf 1053937981860438154) (lf 725157614727577612) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 121510330785941) (lf 111060204470286) (lf 121510330785941) (lf 121510330785941)) (node (lf 1153060609606975708) (lf 135254024044626) (lf 1153060609606975708) (lf 1153060609606975708)) (lf 963849490866290704))) (node (node (node (lf 42334217674757) (lf 7526983236581629083676) (lf 42334217674757) (lf 42334217674757)) (node (lf 16443023509) (lf 2105448) (lf 16443023509) (lf 16443023509)) (node (lf 1126021967331868874) (lf 7305649325995941199894) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3227943)) (node (node (lf 30238650343447) (lf 9371729702649489375262) (lf 30238650343447) (lf 30238650343447)) (node (lf 1035945575462789314) (lf 9002902895471056437256) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 958501) (lf 8781397866791225835556) (lf 958501) (lf 958501)) (lf 3211625)) (node (node (lf 1319057) (lf 7822347324439237607470) (lf 1319057) (lf 1319057)) (node (lf 131406606491851) (lf 9076743917160580661260) (lf 131406606491851) (lf 131406606491851)) (node (lf 1153054011597390000) (lf 8781596026274342125606) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 1080973874818842696)) (node (node (lf 130303739125925) (lf 909815644944941070) (lf 130303739125925) (lf 130303739125925)) (node (lf 47834326425623) (lf 7305586274501646270484) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445881521099733975230) (lf 137455463252086) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 9298122862643030704144)))) (node (node (node (node (lf 2483134469) (lf 9150296712871999160344) (lf 2483134469) (lf 2483134469)) (node (lf 97318524477583) (lf 891801246972297238) (lf 97318524477583) (lf 97318524477583)) (node (lf 135804116066455) (lf 738671709728833556) (lf 135804116066455) (lf 135804116066455)) (node (lf 3326211) (lf 1126035154961088616) (lf 3326211) (lf 3326211))) (node (node (lf 9961593105863934074890) (lf 7822203199355556839452) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 4094009373) (lf 130852689133672) (lf 4094009373) (lf 4094009373)) (node (lf 6376087583) (lf 108861718052886) (lf 6376087583) (lf 6376087583)) (lf 3375425)) (node (node (lf 84628054252200188107194376) (lf 9298122870339612098590) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1486237360156401674) (lf 6124985642184786214924) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 16846250187) (lf 8707755005684329529380) (lf 16846250187) (lf 16846250187)) (lf 3277179)) (node (node (lf 1384489) (lf 7896161336625625464904) (lf 1384489) (lf 1384489)) (node (lf 16174948559) (lf 9224047654872394416142) (lf 16174948559) (lf 16174948559)) (node (lf 139654621749478) (lf 909820590197129258) (lf 139654621749478) (lf 139654621749478)) (lf 9297843639466133225488))) (node (node (node (lf 109961364504713) (lf 927825091356966936) (lf 109961364504713) (lf 109961364504713)) (node (lf 8781505959783715651726) (lf 11007172644) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14564384969) (lf 129752305074196) (lf 14564384969) (lf 14564384969)) (lf 3178773)) (node (node (lf 82209907429036952849055752) (lf 8855364982673246896156) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 499761) (lf 6051207670890045292552) (lf 499761) (lf 499761)) (node (lf 17114587295) (lf 909817289648668698) (lf 17114587295) (lf 17114587295)) (lf 3293515)) (node (node (lf 1286173) (lf 7600959370658021179432) (lf 1286173) (lf 1286173)) (node (lf 130306960629963) (lf 90169349013516) (lf 130306960629963) (lf 130306960629963)) (node (lf 69826572574767) (lf 8781713118765142343716) (lf 69826572574767) (lf 69826572574767)) (lf 878285499884830736)) (node (node (lf 792726454291169416) (lf 9372081028500401651824) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 119860996235458) (lf 9224110705267177717774) (lf 119860996235458) (lf 119860996235458)) (node (lf 16980599003) (lf 137452242026566) (lf 16980599003) (lf 16980599003)) (lf 7600815242275805528080))) (node (node (node (lf 11476770955) (lf 7896161310237346398232) (lf 11476770955) (lf 11476770955)) (node (lf 11879653521) (lf 909820594022334506) (lf 11879653521) (lf 11879653521)) (node (lf 104576584825608357357961290) (lf 1071938082557460500) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3375389)) (node (node (lf 1220629) (lf 7895963155152276619294) (lf 1220629) (lf 1220629)) (node (lf 1630279) (lf 93467615510536) (lf 1630279) (lf 1630279)) (node (lf 1777825) (lf 13288128538) (lf 1777825) (lf 1777825)) (lf 3359063)) (node (node (lf 855771900802154638) (lf 9298239969427482083368) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 61028197556239) (lf 130851279847436) (lf 61028197556239) (lf 61028197556239)) (node (lf 9372026984762365821102) (lf 134151559610406) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 1135014319756378152)) (node (node (lf 33538124898341) (lf 765700456734605324) (lf 33538124898341) (lf 33538124898341)) (node (lf 1098999269854716114) (lf 134149948997646) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 69827243728959) (lf 16375513192) (lf 69827243728959) (lf 69827243728959)) (lf 7822320286348798918672))) (node (node (node (lf 81000834017453136196747268) (lf 8043492070646436053020) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 65425170161703) (lf 16375881844) (lf 65425170161703) (lf 65425170161703)) (node (lf 6241820701) (lf 8707601875600417259542) (lf 6241820701) (lf 6241820701)) (lf 3457321)) (node (node (lf 47832447049751) (lf 963857187447685150) (lf 47832447049751) (lf 47832447049751)) (node (lf 44535120453641) (lf 945830695518486536) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781959) (lf 7453250307880231714852) (lf 16577781959) (lf 16577781959)) (lf 3285391)) (node (node (lf 2751766533) (lf 9371873826633658515502) (lf 2751766533) (lf 2751766533)) (node (lf 122609439662223) (lf 9224443970540092112908) (lf 122609439662223) (lf 122609439662223)) (node (lf 8389566549) (lf 1107976775717945382) (lf 8389566549) (lf 8389566549)) (lf 981897981551394894)) (node (node (lf 130304007577741) (lf 1107974028549603342) (lf 130304007577741) (lf 130304007577741)) (node (lf 103367511432038939215052822) (lf 8781325800401094754324) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1056893) (lf 1071965570348154950) (lf 1056893) (lf 1056893)) (lf 6420169582758764707864)))) (node (node (node (node (lf 22541129293829) (lf 756688303906160664) (lf 22541129293829) (lf 22541129293829)) (node (lf 96218744414351) (lf 141297311350806) (lf 96218744414351) (lf 96218744414351)) (node (lf 9076770979996205891734) (lf 7453232284685629177876) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3482023)) (node (node (lf 113810124972175) (lf 900805692213346332) (lf 113810124972175) (lf 113810124972175)) (node (lf 4228309039) (lf 6051171642093026263048) (lf 4228309039) (lf 4228309039)) (node (lf 8523604047) (lf 129752439291926) (lf 8523604047) (lf 8523604047)) (lf 3522881)) (node (node (lf 6789122479188201341064) (lf 9372080983420424912926) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 120410282221707) (lf 9224038646573628030988) (lf 120410282221707) (lf 120410282221707)) (node (lf 68727060930605) (lf 8781559996377811468324) (lf 68727060930605) (lf 68727060930605)) (lf 3391869)) (node (node (lf 57727112241161) (lf 7896161339924160348238) (lf 57727112241161) (lf 57727112241161)) (node (lf 14027432081) (lf 909805195020681230) (lf 14027432081) (lf 14027432081)) (node (lf 66528440393833) (lf 9224281857446180896810) (lf 66528440393833) (lf 66528440393833)) (lf 7379400270195359711248))) (node (node (node (lf 1138699) (lf 1143997876691976216) (lf 1138699) (lf 1138699)) (node (lf 3288719401) (lf 909817293339967524) (lf 3288719401) (lf 3288719401)) (node (lf 16711885013) (lf 137448886583316) (lf 16711885013) (lf 16711885013)) (lf 3277079)) (node (node (lf 97316510998665) (lf 8043744272225569259548) (lf 97316510998665) (lf 97316510998665)) (node (lf 1564849) (lf 675614717875765256) (lf 1564849) (lf 1564849)) (node (lf 1056857) (lf 1071946878649925658) (lf 1056857) (lf 1056857)) (lf 3490125)) (node (node (lf 121506572181645) (lf 9150485872852442087464) (lf 121506572181645) (lf 121506572181645)) (node (lf 1062970472298815690) (lf 9224110704167666089996) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1648386740299874350) (lf 93469628776486) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 878297595049787416)) (node (node (lf 1400875) (lf 725162012505718792) (lf 1400875) (lf 1400875)) (node (lf 51132995624981) (lf 7453232281387094294542) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846250203) (lf 130855440597066) (lf 16846250203) (lf 16846250203)) (lf 7379481334988652527632))) (node (node (node (lf 13624500363) (lf 9371909843336049639448) (lf 13624500363) (lf 13624500363)) (node (lf 1515685) (lf 1107978977626996778) (lf 1515685) (lf 1515685)) (node (lf 122610245066955) (lf 765694402843852822) (lf 122610245066955) (lf 122610245066955)) (lf 3490077)) (node (node (lf 46731190509573) (lf 7527046288075924013086) (lf 46731190509573) (lf 46731190509573)) (node (lf 179226167328839) (lf 111059801817096) (lf 179226167328839) (lf 179226167328839)) (node (lf 1892547) (lf 15972810778) (lf 1892547) (lf 1892547)) (lf 3318163)) (node (node (lf 8191210140627843072142) (lf 1135001672419295276) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 114912858300615) (lf 891789699013197836) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129856946281) (lf 7748524314949199642662) (lf 62129856946281) (lf 62129856946281)) (lf 963877534318641198)) (node (node (lf 59926403964941) (lf 1071945231396356108) (lf 59926403964941) (lf 59926403964941)) (node (lf 1098999269653364884) (lf 909805197034340366) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 115457138711704186097745982) (lf 134156257230956) (lf 115457138711704186097745982) (lf 115457138711704186097745982)) (lf 9298059812248247402512))) (node (node (node (lf 112711552868493) (lf 756690502929416220) (lf 112711552868493) (lf 112711552868493)) (node (lf 3825655833) (lf 16778535034) (lf 3825655833) (lf 3825655833)) (node (lf 14832853205) (lf 6272640665065582018582) (lf 14832853205) (lf 14832853205)) (lf 3260715)) (node (node (lf 10256777044239291965458) (lf 7822320294045380313118) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 12101532535098593320968) (lf 9003074032256896827400) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 8121098345) (lf 9224137738959569895460) (lf 8121098345) (lf 8121098345)) (lf 3457393)) (node (node (lf 1368103) (lf 9298122879135705120814) (lf 1368103) (lf 1368103)) (node (lf 8781587041621250719886) (lf 81373390077966) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 138555110105300) (lf 111062083518506) (lf 138555110105300) (lf 138555110105300)) (lf 1117009268907638868)) (node (node (lf 1062946280693907596) (lf 765700457271476244) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 135804250415303) (lf 9932324884) (lf 135804250415303) (lf 135804250415303)) (node (lf 2105597) (lf 1107996566927245386) (lf 2105597) (lf 2105597)) (lf 7895909108658213191704))))) (node (node (node (node (node (lf 141838208024580) (lf 7379409281792660979736) (lf 141838208024580) (lf 141838208024580)) (node (lf 61026049810471) (lf 1157536164841340948) (lf 61026049810471) (lf 61026049810471)) (node (lf 122609976631447) (lf 1107966880112656404) (lf 122609976631447) (lf 122609976631447)) (node (lf 3219847) (lf 9224480033421971603530) (lf 3219847) (lf 3219847))) (node (node (lf 918828892453732493) (lf 9297915703657241051164) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12416524441) (lf 945866983227408458) (lf 12416524441) (lf 12416524441)) (node (lf 16980353237) (lf 8781397859094644441110) (lf 16980353237) (lf 16980353237)) (lf 3457325)) (node (node (lf 14362542231) (lf 8043708244528061857822) (lf 14362542231) (lf 14362542231)) (node (lf 114362699792520) (lf 6272532573176966791180) (lf 114362699792520) (lf 114362699792520)) (node (lf 16040960235) (lf 129753378816036) (lf 16040960235) (lf 16040960235)) (lf 3277175)) (node (node (lf 161631833538599) (lf 954876376337989686) (lf 161631833538599) (lf 161631833538599)) (node (lf 7583965263) (lf 6272568603073497448462) (lf 7583965263) (lf 7583965263)) (node (lf 1684415537923154006) (lf 134151828045866) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 5829855753602429288464))) (node (node (node (lf 40134926082057) (lf 783709901670432792) (lf 40134926082057) (lf 40134926082057)) (node (lf 105015105872015) (lf 93469293232154) (lf 105015105872015) (lf 105015105872015)) (node (lf 5973401673) (lf 7748398204264028389396) (lf 5973401673) (lf 5973401673)) (lf 3244301)) (node (node (lf 927837191354318991) (lf 7600959364060951412764) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8523341855) (lf 6051198663690790535176) (lf 8523341855) (lf 8523341855)) (node (lf 17114587355) (lf 909809595080851478) (lf 17114587355) (lf 17114587355)) (lf 3293511)) (node (node (lf 17044376608779) (lf 9371729708147047514152) (lf 17044376608779) (lf 17044376608779)) (node (lf 8634058124478159274122) (lf 765688905285713932) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104127393965) (lf 9002956954059747770404) (lf 139104127393965) (lf 139104127393965)) (lf 3539325)) (node (node (lf 101716168335525) (lf 9298122900026426048596) (lf 101716168335525) (lf 101716168335525)) (node (lf 1728595) (lf 6272631653468280750094) (lf 1728595) (lf 1728595)) (node (lf 1153058410315055288) (lf 111063962566726) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 6346391609265000529936))) (node (node (node (lf 1812062219) (lf 8043681219631762702360) (lf 1812062219) (lf 1812062219)) (node (lf 11879702701) (lf 1157518573862993958) (lf 11879702701) (lf 11879702701)) (node (lf 1794139) (lf 8781559987581718446100) (lf 1794139) (lf 1794139)) (lf 3473689)) (node (node (lf 7674638256168252833928) (lf 9298275991627431346204) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 2105529) (lf 90169080578056) (lf 2105529) (lf 2105529)) (node (lf 2105567) (lf 909818389160312858) (lf 2105567) (lf 2105567)) (lf 3293523)) (node (node (lf 1302559) (lf 9371873823335123632168) (lf 1302559) (lf 1302559)) (node (lf 1695823) (lf 9076563773175485513740) (lf 1695823) (lf 1695823)) (node (lf 131407411798191) (lf 9002776811174164250662) (lf 131407411798191) (lf 131407411798191)) (lf 981891931620196380)) (node (node (lf 11745468587) (lf 909815644542287880) (lf 11745468587) (lf 11745468587)) (node (lf 134704738771155) (lf 7305676343195658960910) (lf 134704738771155) (lf 134704738771155)) (node (lf 114852675792886373586534460) (lf 129756465823826) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 9371729694952907980816))) (node (node (node (lf 42333143965709) (lf 6420178592157042720796) (lf 42333143965709) (lf 42333143965709)) (node (lf 2007189) (lf 852001) (lf 2007189) (lf 2007189)) (node (lf 1126021967399051474) (lf 6125057705276382412822) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3522847)) (node (node (lf 14295474325) (lf 7822203200455068467230) (lf 14295474325) (lf 14295474325)) (node (lf 8486466157489772093634) (lf 135249057988616) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 860197) (lf 7305658340891777351716) (lf 860197) (lf 860197)) (lf 3490145)) (node (node (lf 1319071) (lf 954858784151748654) (lf 1319071) (lf 1319071)) (node (lf 122609439695047) (lf 9076707888363561631756) (lf 122609439695047) (lf 122609439695047)) (node (lf 132507057660081) (lf 8781559997477323096102) (lf 132507057660081) (lf 132507057660081)) (lf 954873085252239432)) (node (node (lf 97318390292621) (lf 10805690382) (lf 97318390292621) (lf 97318390292621)) (node (lf 48934106488855) (lf 6124994653782087483412) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204578824415) (lf 137454926381166) (lf 140204578824415) (lf 140204578824415)) (lf 9298113855443775946768)))) (node (node (node (node (lf 1409359877) (lf 7895918115857467949080) (lf 1409359877) (lf 1409359877)) (node (lf 97318524510375) (lf 738678859641421846) (lf 97318524510375) (lf 97318524510375)) (node (lf 135804653068487) (lf 90169885884436) (lf 135804653068487) (lf 135804653068487)) (node (lf 3285391) (lf 1071986461069115496) (lf 3285391) (lf 3285391))) (node (node (lf 43433863553039) (lf 8043555121041219354652) (lf 43433863553039) (lf 43433863553039)) (node (lf 16845889707) (lf 1107996569813041226) (lf 16845889707) (lf 16845889707)) (node (lf 16980353181) (lf 7748398205363540017174) (lf 16980353181) (lf 16980353181)) (lf 3424567)) (node (node (lf 31337759285257) (lf 8043735266125826129950) (lf 31337759285257) (lf 31337759285257)) (node (lf 1663051) (lf 8781289767206029213708) (lf 1663051) (lf 1663051)) (node (lf 16846282987) (lf 137449960325156) (lf 16846282987) (lf 16846282987)) (lf 3195259)) (node (node (lf 126455515512999) (lf 1135023662652096566) (lf 126455515512999) (lf 126455515512999)) (node (lf 7583965201) (lf 7748308128972945932302) (lf 7583965201) (lf 7583965201)) (node (lf 140204444672215) (lf 891806191687614506) (lf 140204444672215) (lf 140204444672215)) (lf 7600743184681767469072))) (node (node (node (lf 110511187435657) (lf 7895990173451506008088) (lf 110511187435657) (lf 110511187435657)) (node (lf 7010555477762724118670) (lf 765702107411333156) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5973385241) (lf 111060607123476) (lf 5973385241) (lf 5973385241)) (lf 3457297)) (node (node (lf 26939175854089) (lf 9298059818845317169180) (lf 26939175854089) (lf 26939175854089)) (node (lf 12819226783) (lf 7453151213295266594824) (lf 12819226783) (lf 12819226783)) (node (lf 14967038111) (lf 1107967979624923158) (lf 14967038111) (lf 14967038111)) (lf 3195211)) (node (node (lf 85232590831888008332066826) (lf 1134999473396039720) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12249052440094493458444) (lf 76972793479180) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1135037413930401964) (lf 1071946878650482724) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3441023)) (node (node (lf 97318121808009) (lf 9372081013107238862932) (lf 97318121808009) (lf 97318121808009)) (node (lf 1522266157846519826) (lf 8707601871202370748430) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 207816020156506) (lf 130855172161606) (lf 207816020156506) (lf 207816020156506)) (lf 8043492064049366286352))) (node (node (node (lf 5033385995) (lf 8855364980474223640600) (lf 5033385995) (lf 5033385995)) (node (lf 11879686313) (lf 1071947981584711718) (lf 11879686313) (lf 11879686313)) (node (lf 50033349713947) (lf 8781596016378737475604) (lf 50033349713947) (lf 50033349713947)) (lf 3277083)) (node (node (lf 1812127763) (lf 7379454321087469649950) (lf 1812127763) (lf 1812127763)) (node (lf 1630403) (lf 7748380183268449107976) (lf 1630403) (lf 1630403)) (node (lf 1810593) (lf 93465468026906) (lf 1810593) (lf 1810593)) (lf 3424597)) (node (node (lf 105014031999119) (lf 8855401018067335692328) (lf 105014031999119) (lf 105014031999119)) (node (lf 52232104534087) (lf 115458116829196) (lf 52232104534087) (lf 52232104534087)) (node (lf 9372026984762366017742) (lf 11140923430) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 981891931754414110)) (node (node (lf 1417261) (lf 725160913262510092) (lf 1417261) (lf 1417261)) (node (lf 134704470319253) (lf 115458251046926) (lf 134704470319253) (lf 134704470319253)) (node (lf 1153060609204256988) (lf 137453047332946) (lf 1153060609204256988) (lf 1153060609204256988)) (lf 1134986279256506384))) (node (node (node (lf 42334217805837) (lf 7600770212876601507868) (lf 42334217805837) (lf 42334217805837)) (node (lf 134152767963284) (lf 15839010924) (lf 134152767963284) (lf 134152767963284)) (node (lf 6241869853) (lf 7453223278585886048278) (lf 6241869853) (lf 6241869853)) (lf 3260711)) (node (node (lf 47830836387863) (lf 900806791724974110) (lf 47830836387863) (lf 47830836387863)) (node (lf 1035945575865442498) (lf 909801898499457032) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16577847527) (lf 9076545771971115532324) (lf 16577847527) (lf 16577847527)) (lf 3178861)) (node (node (lf 1351717) (lf 8043708253324154880046) (lf 1351717) (lf 1351717)) (node (lf 122609439694991) (lf 1071933684510949388) (lf 122609439694991) (lf 122609439694991)) (node (lf 2007157) (lf 9076743931454231822374) (lf 2007157) (lf 2007157)) (lf 954875284275494988)) (node (node (lf 130303739125901) (lf 945844441963970574) (lf 130303739125901) (lf 130303739125901)) (node (lf 65426781003799) (lf 7453160227091591118868) (lf 65426781003799) (lf 65426781003799)) (node (lf 9445881521099197104318) (lf 909835983359918150) (lf 9445881521099197104318) (lf 9445881521099197104318)) (lf 9372080975723843518480)))) (node (node (node (node (lf 2483200005) (lf 9297870665461944008728) (lf 2483200005) (lf 2483200005)) (node (lf 131403519221927) (lf 909815645481811990) (lf 131403519221927) (lf 131403519221927)) (node (lf 9076798002144061571270) (lf 8781388850795878055956) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3350935)) (node (node (lf 9961593105864873598986) (lf 7895990175650529263644) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 8389107757) (lf 1108016361022341230) (lf 8389107757) (lf 8389107757)) (node (lf 6376054863) (lf 111060741341206) (lf 6376054863) (lf 6376054863)) (lf 3408193)) (node (node (lf 84122774184073) (lf 9371909846634584522782) (lf 84122774184073) (lf 84122774184073)) (node (lf 1486237360290619402) (lf 6272559594774731063308) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 15772246187) (lf 8781541981979301953572) (lf 15772246187) (lf 15772246187)) (lf 3309947)) (node (node (lf 31338833174565) (lf 8855392028460266979400) (lf 31338833174565) (lf 31338833174565)) (node (lf 14027448465) (lf 738668406630465550) (lf 14027448465) (lf 14027448465)) (node (lf 139654621749462) (lf 8707773023381373927466) (lf 139654621749462) (lf 139654621749462)) (lf 5829873768000938803216))) (node (node (node (lf 109962438246537) (lf 954846689523843096) (lf 109962438246537) (lf 109962438246537)) (node (lf 8781505959233624260750) (lf 11006910500) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16711885015) (lf 130851816718356) (lf 16711885015) (lf 16711885015)) (lf 3277077)) (node (node (lf 79724190736521) (lf 9298086840443081441308) (lf 79724190736521) (lf 79724190736521)) (node (lf 1056829) (lf 6124994647185017716744) (lf 1056829) (lf 1056829)) (node (lf 1056863) (lf 945846087204503578) (lf 1056863) (lf 1056863)) (lf 3342667)) (node (node (lf 15944730714125) (lf 7896107275837910876200) (lf 15944730714125) (lf 15944730714125)) (node (lf 130305886871693) (lf 7305649320498383061004) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856700463) (lf 9076861023945032040484) (lf 62129856700463) (lf 62129856700463)) (lf 900827137522073616)) (node (node (lf 828755251310133384) (lf 725156514947497992) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 119861130453186) (lf 6272640660667535507470) (lf 119861130453186) (lf 119861130453186)) (node (lf 140204578791643) (lf 115462277578826) (lf 140204578791643) (lf 140204578791643)) (lf 7895963147455695224848))) (node (node (node (lf 13624254603) (lf 8043735262827291246616) (lf 13624254603) (lf 13624254603)) (node (lf 16174686377) (lf 945849391041364010) (lf 16174686377) (lf 16174686377)) (node (lf 104576584825608357357961242) (lf 9076870022348193775636) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3391773)) (node (node (lf 15944596496403) (lf 9297915704756752678942) (lf 15944596496403) (lf 15944596496403)) (node (lf 47834058006599) (lf 765686710423339016) (lf 47834058006599) (lf 47834058006599)) (node (lf 1712289) (lf 13556596762) (lf 1712289) (lf 1712289)) (lf 3424599)) (node (node (lf 999887088878010510) (lf 9372026945722454507560) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 52232104501263) (lf 134149814779916) (lf 52232104501263) (lf 52232104501263)) (node (lf 9372026984762097385646) (lf 135251071254566) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 107214061092910)) (node (node (lf 24741897609229) (lf 10805673996) (lf 24741897609229) (lf 24741897609229)) (node (lf 990910679573217428) (lf 135249460641806) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 69827243663455) (lf 16509747304) (lf 69827243663455) (lf 69827243663455)) (lf 7896107262643771342864))) (node (node (node (lf 112710479093899) (lf 8855148809891132719132) (lf 112710479093899) (lf 112710479093899)) (node (lf 65424633159703) (lf 16375619700) (lf 65424633159703) (lf 65424633159703)) (node (lf 8389369933) (lf 9002749780780306956310) (lf 8389369933) (lf 8389369933)) (lf 3522857)) (node (node (lf 10256632915856673923090) (lf 1134993975837900830) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 57730333745223) (lf 9002956938666584981512) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577781927) (lf 765702103586127908) (lf 16577781927) (lf 16577781927)) (lf 3309935)) (node (node (lf 3020201989) (lf 7896161322331974303790) (lf 3020201989) (lf 3020201989)) (node (lf 131405532684431) (lf 9224479999337111142412) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104933028053) (lf 1125991174495862822) (lf 139104933028053) (lf 139104933028053)) (lf 1117005970372755534)) (node (node (lf 130303739076749) (lf 725162013311025172) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311441748167) (lf 738671705165348884) (lf 119311441748167) (lf 119311441748167)) (node (lf 1056889) (lf 945866979402203210) (lf 1056889) (lf 1056889)) (lf 702645108377616408)))) (node (node (node (node (lf 40133315338245) (lf 7895963151853741735960) (lf 40133315338245) (lf 40133315338245)) (node (lf 131403384971431) (lf 1071945232067444758) (lf 131403384971431) (lf 131403384971431)) (node (lf 9076798002144061472918) (lf 7748380189865518874644) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3514795)) (node (node (lf 113811198828687) (lf 954848888547098652) (lf 113811198828687) (lf 113811198828687)) (node (lf 4228309023) (lf 6124958618387998687240) (lf 4228309023) (lf 4228309023)) (node (lf 6375989279) (lf 130851950936086) (lf 6375989279) (lf 6375989279)) (lf 3547567)) (node (node (lf 7969714099905612644488) (lf 783718697763455016) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 120410416439435) (lf 82472767504396) (lf 120410416439435) (lf 120410416439435)) (node (lf 62129722466349) (lf 9076707901557701165092) (lf 62129722466349) (lf 62129722466349)) (lf 3416479)) (node (node (lf 57727112224777) (lf 9298122896727891165262) (lf 57727112224777) (lf 57727112224777)) (node (lf 16174948553) (lf 78072305106958) (lf 16174948553) (lf 16174948553)) (node (lf 136905775554777) (lf 945849387216158762) (lf 136905775554777) (lf 136905775554777)) (lf 7600761199080276983824))) (node (node (node (lf 1006739467) (lf 7527172385566955733016) (lf 1006739467) (lf 1006739467)) (node (lf 7583703087) (lf 1157536165915082788) (lf 7583703087) (lf 7583703087)) (node (lf 14564368537) (lf 7748524305053594992660) (lf 14564368537) (lf 14564368537)) (lf 3326231)) (node (node (lf 114908697043081) (lf 8855401011470265925660) (lf 114908697043081) (lf 114908697043081)) (node (lf 1564833) (lf 747672307484540936) (lf 1564833) (lf 1564833)) (node (lf 106390194915959185433296928) (lf 1107975676205760538) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3359055)) (node (node (lf 87971467526284) (lf 9298059825442386935848) (lf 87971467526284) (lf 87971467526284)) (node (lf 990906280989769868) (lf 93467883945996) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 132507192058063) (lf 7305676356389798494246) (lf 132507192058063) (lf 132507192058063)) (lf 900827138058944536)) (node (node (lf 1342097980676988938) (lf 747686057956655112) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 64327135158293) (lf 7748380186566983991310) (lf 64327135158293) (lf 64327135158293)) (node (lf 1144052860663447770) (lf 134153975529546) (lf 1144052860663447770) (lf 1144052860663447770)) (lf 7600842263873569800208))) (node (node (node (lf 909820592747806859) (lf 9372026936926361485336) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1515669) (lf 13288874054) (lf 1515669) (lf 1515669)) (node (lf 138003676356819) (lf 10066542614) (lf 138003676356819) (lf 138003676356819)) (lf 3522845)) (node (node (lf 10182728842672787832836) (lf 9150359766565317345310) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 118211393167559) (lf 115457848393736) (lf 118211393167559) (lf 118211393167559)) (node (lf 1925315) (lf 16375513114) (lf 1925315) (lf 1925315)) (lf 3375457)) (node (node (lf 270367) (lf 7896161321232462676012) (lf 270367) (lf 270367)) (node (lf 131405666967755) (lf 8707754992490189996044) (lf 131405666967755) (lf 131405666967755)) (node (lf 111225898279995991998988336) (lf 891803992664358950) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 1135014320159031342)) (node (node (lf 59926403915789) (lf 725160913396727822) (lf 59926403915789) (lf 59926403915789)) (node (lf 1098999269854716052) (lf 945833994053369870) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 115457138711701987074490430) (lf 135255768875116) (lf 115457138711701987074490430) (lf 115457138711701987074490430)) (lf 7822347307946563190800))) (node (node (node (lf 112711552966797) (lf 7379454319987958022172) (lf 112711552966797) (lf 112711552966797)) (node (lf 3825541145) (lf 909835987185123398) (lf 3825541145) (lf 3825541145)) (node (lf 14832853197) (lf 91269531746326) (lf 14832853197) (lf 14832853197)) (lf 3309867)) (node (node (lf 118208171548823) (lf 7896107270340352737310) (lf 118208171548823) (lf 118208171548823)) (node (lf 114912455614601) (lf 9003083039456151584776) (lf 114912455614601) (lf 114912455614601)) (node (lf 7584161865) (lf 108862657576996) (lf 7584161865) (lf 7584161865)) (lf 3482023)) (node (node (lf 30239724216359) (lf 9371909855430677545006) (lf 30239724216359) (lf 30239724216359)) (node (lf 8781650092566125297806) (lf 7453151216593801478158) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2023543) (lf 115460130095146) (lf 2023543) (lf 2023543)) (lf 981902379597906006)) (node (node (lf 1062944631225090188) (lf 1157518572655034388) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311441649815) (lf 81370839990292) (lf 119311441649815) (lf 119311441649815)) (node (lf 2105593) (lf 1126010965705162826) (lf 2105593) (lf 2105593)) (lf 9371648634557661675544))))))
set_option maxRecDepth 524288 in
private def p22806 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18a431c809701f20d1c24983e107ce344427c82ee947f098c12e8c4b140e281408e828d02aa0b340bd8249100928ee5a38ce91a4228fc51d8c11051a097c1668247049e062a59cc135029202ac0078011000202040e78b39037e19e43038629012e002c16782d105a62d8c22783531b512d8e5a38d00941707c4131825d18a628245058b44968f07c4131825d1896281c5028b45851a0b3259cc00f002219aa58bc16705560552386c001012e0c4c36ac6290e221aba335ccf104c6308a32ac70d0cd5182e35886c286b71b7438b42718c7a1a8a0c0c181003a006c0a482711d0e003c006801106b6182c32a8b170416023c004805d0e262d9c5b284ef0da92cce71086ae963739641d74b17801a00740a4818106b6195404787130dde002a387c4f109c11bee28b84e08ddf0b445a646d596ca1afe28984e08d0f0a64343460b962e098c59944bd8a2612f21adc1811d0e00341ad845108a62cfc305805d1699182e006860b05a2002a35cc0970cda18f6382862a8c1712e45b1435b888e06047438089001a0d6c187844f0c160a445ad460b80be12e45a2435b803a006c0a48271001a0d6c59f829116ea2da45bb84b78a220b4425e435b803a006c138800f001a004400180010416060c336866f0c16183c315863d012e03e41a3835907c212dc16886b900ba2d1c1ad8b408d73078459f44b79636098c59c41e185a2145c193418182923a1c09a80ab0302082c04781e1096e1c4a1f4c3e907ca12fa34dc6b30cd3183c3278132896f007400d8271088e113c22984b700aa00246c58d850c473624301c50f097b13bc27044b7803a006c138801f01560044000808101060ca425e84b70b5b0b642aec6a10c0e1abc18945238bc213bc2cd44bd83d60a4469584b985a6002a25bcd891af635fc1f9c2cf08120eda197c51109c109c600182771d21078609a801103c2020413881eb04e7002c1688d0084e309c41688d7c84e3002c0f0c05500ae35f20e5c50f09c1060600e814900023a6434d801d003605240c082771d0e04d4055800f0022000c0e58e9706aa0d4c22981830cde183c31e80f907c2078402a82711af5078604081e103d607bc68a8d371a6a34e427a832e83c30784138c3f31b1636141978d8883c333cc0fb8d90839700740e586ef0c0619a20e5c34704e20a6415b869b088e0044006800f02ca02bc743801d003605240c081e104ee04d4055800304e60d541888353089e114c291855b09c6060c337860f0c7a03e41f081cb001201541db8d9e865f17842cd41cb81020cbc0f581cb096e345c2778d18896f13c469741cb8522071c0e585531a750cbe19784dd00150fce27884f51b490cbe6c58d851d063622139c46f002200340078165015e007400d818103c209cc13b813503060d1c223801b015e02c40b280ab001a0044001866b0cde181c307870f0c7a03e41f08e95065e0fcc04080830652148c2ae85330b5a12dc0f58dab059e0a440e583271a4112de1f98d7b059e365419385151b150fce004805500ae366c6c6835b89ea0bba197c49306b61afc31186b90df60cbc29184e30ac109c634d846f002200340078165015e3a1c00e801b029206040f0827304e204d434384b90276188c32b865b0daa186430e86970d763a3c00e814900023a642fc84bd096e007400d8149030209dc05880ab001e00340088003065e19a430186ef0a463a5c1f98e8101f10fce1a9844f07e519a63348182865f0c441974e99812e18ac305866d03053a5e74c808101063a5c0f581ef1a0d3a6602a805719ea098c61242e7859e0b9a741c5e10a1e153a34dc01d0292195600180011d05177e2f985de8973195434a84b88d0f17d423d82b902761a5c38f86568d070ae437e86ff0d35078614a81e10d061a1c30c861d0d2e196c25cc4b91d1d3a5e6c181f7066e33d2389c003000204cc327860f0d660c5a36cc6c308ab1c1438943e787da0f9c22a84bf0db21cac36f4e95892e0d641f6835307ce12fc36f86230db21ca422a85df0b593a4e02a81eb01013a4607b863d0c1e19bc0c24e8f84e209cc15c4e8d8e561b52745ce3d1c813a2633c81c09d0f081400e8e859cee390e72186789d07060c33586070c9604ca740c63d0c1e19bc0c144b9897204ea0c0c003030203dc73fc66f1cfb1bd431e4e7b88a2396a353c6dd0d4d39e618b8e3d038939de0248205038939d606580131ce7395c0038e719c8e193272bc0cb1cad185e30b86809cdf19fc309c0070c23184c3084e6d862e38f47154e339c660b62735c67305ba39a630b86a89ccf033c0a48133012e192c732c7110c51398e20581089cc31a8430386af062d397e1d78e5d9cb20b7272dc3eb05ba386c72cc6a10e1b1c4436046b18e0a1ac2324c041026e004c03a46358c921c3431a4e57826e04c2363c6dd0d8d395637a86c49ca7081c0e04e518416061a727c0cb026e004c0704e4d83de0cfa725c3151c93001c3588e478e0a1822722c0b700a60292721ce210305390602883149c33014470c4e3f9c760c5a71ec67f1c771b7435a4e39809e0c5a71bc3511c6b0c5c16e8e339c4e1aba718c4df1c5f014c0054e2d9c460712715c04d038938a633f81c49c4f1c44350467b8e0a19ea712c1871c4719e4710c7110cd5387e1a882dc9c3b013410381c49c37034c1d74e1986a20c5a70bc2df0605) (q (ReplayFast.packedGroup 6 0x32ca08ec695057103de0b3815681cf0b3c00540af89ea166a03bc6210dd5007649882a5123d006e00e801b029201dc04480eb030101de0918149003e006c00e80af0162003c0068011003204740aa87f11002201c0b480f7057a0b0403b814109121234247880d1012205c607817910060a5c0fd407781ee0b0415e814900360064008800d016202bc00e801f024604740aa87f102d2201c40080e7101a282c4018077101207ec14b813d102e123c0a141fb88e210b4409839f0ada1464344413d815601dc00c801b003e003c0b280b1003a0524091811d02aa1fc440080f7057a282c0428057027a039c406880908e2200c075800300020adc14b812d102e0ab4154864b103207ec303808f0c72202c07c84990782204425285b508d101de0a4801b0032007c091811d02aa1fc40b4873b00ed11de0b4848d00fe050a1e0c425075212fc1e086e10e3e1b320f1c61f0dce12fa07bc14900360064008800d016202bc00e801f024604740aa87f102d2200407b8141091a123c35e8809102e200c14b847681ef052400d80190022003400780b1015e007400f8123023a05543f8816910021cec073880d0d7a200c0f182cd04ae204c07b842d101201de2468077028510b6238851f0d1101de03b800a81ef006400d801f01d6007440087f102d20b3412481fb04ae204c008873b01ce1af4401880d0006000414b812d102e192c24786070c7203e407b83e104ce098c2e785cd076614242da85b3102220641d485350b0a349469484ef0aa1078e2fe85ff0c02205c40a881308e60a5c2b8842d0a3a0f140f186cf0e161a1235ec24f02f2232a23bc4770a421a260f183310d121ba435e46958d2a1ca639587288cb30c6423244938e2218e20aac0190036007c0a48123023a03ac044816702aa055c15784c3098a12cc2498829011e210230ccd2b089e3482249c01906190476075808902d6047424984c30886055c071886a82470524075801b003a02240c0800f001a048c30c8b188c9b11042d34619801a004430c461b82660fa636181358e0a1932091c019003603ac4ff8149003e003400781650162007409183e91002196415e81bb015605940a480eb13fe0fa4400861b026a05e4043808100ae238a32cc01b13fe007440080ab002219642d581351196093c04080550525232e51c8a350599196609a8e930b560a4a1f4c0eb02d60474249844307d2233c30dc2bd04c606ea091c14901d6006c00e80890246060615d88cb05060a04400412380320044006800f02ca02c400e801b003e060409180eb13fe196430d48db8a1214ba32cc8db04c6196246dc28d167919661468b1c8c3705241f488010c32274458989cf11f62c5230cc263166917de284852c89a7093c0bc81f887d303ac24984d3084610fc22184450872236c47f88fd12020a5423a85f70276195c32c86190c361b8436783e90781282e0bc81ba93ff022458b49fb89f21382269c16b0926134c22188cf13f3093c16648e3857a03ac468814901120aac400880707320aa40fd808f101606e40c984f909e60df2468c16b0239232e0b381548e1b1424270466b93f227ec166462989521192307ca45148e0b321f3c133031a070a139c00f185d07ee4718a3d1009048e09a80ab0246015404081e703d6003c008828b052230645208a430cd5063632786f50cf9048e0c681350292022409181fb0c5203ac00e80ab0006000458b81330c9e183c33e86b307ce003c0088001039e09cc0df8cfd181a28bc518828d0cd7097c16641fb8246063409a8149011207ec314c08f0e2507ee075801d0156003c0018001162e098c12e81330c9e183c33e86b303f60f9e0438329062907ee00081cf03e205e40df88cb055219aa091c011024607ec02b8d0084e7091c12788ca83f7048c00882728247060409a81490112048c02b81fb001e080431441fb81d6006c007801903f628fa091c0eb003e006c00e80ab001e00640918080831b0f9c1008181002206346788ce50412281c684466b93fa27fc166418d8112052409a8181088e0f9c047818d089e234400480eb00360074055800f002200643868263010e0ca433582010006000410483130d5e181c31c80f907c20edc60f8c4f140f13cc0c948d18156003c00880810106073c194866b00021d261898e3d03851c3658b81790e92282a0c6c3e7040206040078011031a002402b862919d233d469082091a3a143c27984e08c53098c12e8c1d1896281c50288d1031507ee0078011147506361f38181026a02ac0088081010618a41008cf11a02339410483371a1207ec279824f031918a609a80ab01020524075801f00360074044800f0032048e58b826302f2097446788011402048a1f3c3e7089e2ce40048447030204d40a480eb003602ac044800f00222c5c314808706522d143358003000207143868679068e0d541a986070c7203e41f083b719d6349468984f305dd2d16007826304ca30c41da83b7086612141ef48fb834a0b32468c1a5168918a600f801b003a003c00880190002073c03c88d10622025c31486070cf206fc33548d191a2202447d8281147b05ac091c4430245282e12e8a0b02f20ed41db88010866124e0b5812287cf2ce402b800908de06040a480eb003602c40b28089001e004400c8003000228ec51f8ce919ea28f40e286790c0e) (ReplayFast.packedGroup 6 0x82428f81c09cb339bc0e14e578c4e1822388c1cf0e2104be306864d025d39260ac80a89c8f091c1664e3d89e20baa712ce6f038136a627484e31ba936960e787110309366e383866e9a73138c6e2471d81961c7269bc25907460ada697c3eb05b534ae06686fe9a530e54175411d823a1772692c28103712cc659886b68a3f0c4c28f853a9a330d444e84cfd958e003c6074ce9819e001a385c0c90e1531b62e785be98a70f341da46f581921bd260ec44718330f841db4c1188b6117c26c4c0d802e306a5bbcd4d040a2f3a5bac00f0c1915761a8855d1c3d2da618b8b658c160eb25b1c3bf07551b7622786dc968f18b433f4b458ce60eaa59ec4e31a092ce613b81869663185c0e04b2f89c634ba58ec20903812c560088612962708140c34a479c4a07024fcc4370b491cae0088acc8e3b004c30946bd8a1e0b3c3874589840a07022c3c5890b0e17cc15086bd0bb91c460ca817a8e17043400780fb1cfa1832382c6b706251bfe0078006842f13cc10b81a5031d1bd600786128dd3138c37446ed87d60fbc63646eb8ba21562374c4eb1a091b961f0834705dd1b8622782eb05da0d1c1f086dd862e182c35d4699889e1aec3058e40847f08fc34c46d78456063a367c11701d11af60f18730891f123c2b146bb889e386a32ec35305b914ce2af86c50c0911be29c8532829711bc0a541fb82c21972091c12303f51a1e0b086868d5b10bc39545c58bea171234fc28113f1176e2f985da8bbb17cc2ee40b582ca02d208ac163022904460b181108227058c08945c78bea171a2e1c5f50b85157e2fc855e8d171a7c345465f8d3e197a349c6e90d5919963748664800f1a4c00346538d26194a31fc6930c7d194636e86508d3b1bfc35d468f8e161b5a333c70b0d9d193e385868e8c9b1bd432746378dea18da313c7050c4d189638886ec8c2b1c4431244bf8dd612fa302c6e5097d180637084be800f185400345638c0a001a059c165016505360af814c87170e2c2b145fb8bf61c722fec5fd0ccd17fe2ff864c818b05b406245f18bf21af22b8c1670ae10f061cc83c0818f05b406340c382da030a09fc169027d050e0b4814286470b44191415d82ce05720acc16702b115ae300856a8ad318042b443b385a60eca176c2cf05d90ba616782e885d70b3c17543b585a60ed21dbc2d3076d0c861688320864f0b44193412582d6049208fc16b023d04860b58120864b0b4419245cf8bfa173a2d4c5ff0b5117be2fd85f08b4f17fc2d345a58bfe16922d1c5ff0b4516862ff85a082b7059c0ad45ed8bf617ba2f5c5fb0bd917362fd85ea8b9717f42e642b98bfa172a0f0c05d03c101de15c84bf00ee1a72521c4e709d637e2520c2b90d3e1a7251fc4f106ee0bba51ec053016e021251dc3171473182c1d7438387d611341c180051cbd1cee27384e31a0d0e0e1f5844d1c690df610582091a7d08de1c184c506f908ce11982bd046d1ad6023873a86b716c41ad86b48c1b18340034a31843a064a517c0590151282e22883ac93ff11441d7462d8dba18b24e8c3f105b923d62288e1a8f9b23d404687cc8c13182400349cf8b3a1622383c6f50e0d1c5637a8714927b0b74498ce270cf123ee47d82dc8de71c14379491f9c920c5a480c44f1cb514062e985b089ff010472b44fd89fa140427f48fd809e114c18b4611800e184433846fd826e1bf247dc6a30ba61c14379853c91d7075c0e148e980a239b2471c3ed10d51c6635382dc8db316c436c83ae8d031a042d886930e3121ae16e86a1800e1a843888604891f1c4424744ff89fe24f2420c5d30a792056357853d0de31c4437847c587c20b723a4c0510e9114ce29987c5011a23aa404c32d03ba1f0a401c1a902f51f0e74581c28f5f200c3d780910f85200e046808f11d11cee06781490c57025c0038e470c551cae0b080db04fe04522b1c5f90486140c2b1471f8a760c4c71d86f68e3b129c2f846db895a105a184c2ab02010c1e18384d106111b361cc847f09b115862fc8560818b0e8406246678af6121c2e6414582d205122e2c2990b891256283855888af12fc36d814c8297058424a812901ea052c22b86cd0ccd04ee0b0829500ca04ea37ec0071ce204b2373c2d3079e0ed2317c4bf0c5e044236fc0bb035e00da31cc63903091b4602a800a8c631c0437486308cbb11ec36f85c70e4a1ba432e46218c42199a341c6830ac519d6278854e8c8f017400541a18342191c37f86748c87058c32146458e16191234cc6990571187e30f86d08d231884348468d8e561a32371c05b00151b7e14c813a8db7198436f462f8c8a1c2c371461d8c3a18ba366c6210db5198639586608c870454321813a8caf045c08346338c4218ca321c6570e3e190a362c61d0df919de310867680f301e400546bd848a0e3c2b146978e3e1c722abc179036515562ab84db0aa91a5602c800a8d13012c1894685875e19ce00386c50dea1832325c4f105dd18e63398e6905b5181e22683ac8ae30aac0ad42ef859e0bba244c489028115b640f80f51039147625f85db0e521b7a263c2d3083105060b481408247023c04688048037006c007801102462ff2247c6a105b511c61028e84885b131c26482cc8783121419f42b78c0215b20fdc80b011620aa0c0c6970571055e59884e5165d055607a8834827b08140c1412384c6))) (q (ReplayFast.packedGroup 6 0xa640fd455f80a21f0a0dbc38f0abd06d60db82c303693cc602d8f309d73128c75c4ec38a2a3b0a2e2c47b0b8927ee28b89fa8c670ab43194f49887a3d22799c05b1e653dbe27c82ee884312c4210415d85660572759c2891d653c1e1568f068063110c01846fb85a21bea4fdc05d064911b616789fa88d711b4260846a9edb0af414581f89d63045c32b8eb102013dae24085ca9ed3091c1174f6783ee05ea7b2c17f1ec7044c13c868d0c8118ce2dd84a70bd912fe25f8633016525be23d85c68d0709141c78682911f29d42728a688f7705b40b487bb00ce223a3f1c16d02ce241c3f1808b12dd3d8627782ca9ebf0dc479c455f848a157a299c245071e14ca7aec5d30b153d6e2858057066e0c927acc4d509ae05ac79983031d45196e32d80b4947328e418a4f5786aa08241634f558a2a13822eec4a10bb93bae2f085951dd6148a5b1c3eb16c53d4e06580d318253d46241814097ef2fdc5f24ccf9852032c6674589809216227a7c4a308313d3614180e5087e04927a5c0cf01f13bfe104853a9de3145c778407f80fe3bfa7a4c2850af216a27a3c251018d3d163258ee51c793d0e02680068dbb013c36e46d586aa082c36a4e3385da0e4c17749ff9c66071230dc9ff08a2186a7a0c32507220c9a404c043101114fe29f83950ad53cfe1aa891e84431adc18b4211844208441664f3d8986131418682e89e7714546364e61809e0d447308e1e9d8f0e4472383b71d8e0ed279cc511064d3cde26b84cf067a3c9a795c23101413c8e1f081029dab0fac1f68a22952313a453749e994ea13b451a49db93920bec54849b7860600d2093cf231e5627a40b6816702d600f40238041139a3ccc76a89d913a63cd41a380a10402049c4678195030619c401a86a71d3d233e0b6816b0065049e02089d313b2276c26a82c502ce05a426b82c9136e06e4185819d05f621fc09388ce9e6b05b40b380a29e6705b40b38f3186d6028a797c2f100693c8e4f48f2b1e4605b40b48f2d9d2628d42758a6e9e5729440268a289e5305b40b480809e4b3c94028804b13c93c9652a804913d927a65318f250096135426484d7099e27a2793c16d02d2020a792ca2b007a05b40b380a30992135c050822501ce0de2515cf2514aa01345154f25809e01445134f2382da0cdc74d492982da05ac0ca8021007626da3e4c16d02d624a441980210f9116e62dc85ec9e430a040c84bf796f205245fb4f1f949609dc50b4f1d86a621aa2b0c00904aa09240524541848a0e3c2b04421859e0b442a0839506f1107621084c308393c6e16982cf05a212ac1bd84d1082d3c6616784cb099a0c0a78bc2cf098a130c181415d896a057258bcb170556056c20384a9076d282e0698a0a9e2b064c0c882a904920a041664f13887610cc1764f1183e60b320f8c1f105993c3e02d836b064534a677a8d290ad53c3627c8ecf05de10d41864f0b849a150c77a8ece8daf13cc36b4f0989ee1382756c51106e20c8a53cc1eb039a3ab453c4f07894e16ec2f54f018a9e156412682b69dcb128c7724efb83da14ba143c4af050d29e653c8efb1e012da62268b689e0b144c0e64f038a2e07341548f0184920b3277fc48d02893bf60d8817a9df70a0453c4ef98866107a77bc4af02b53bd61cf856a9de713cc11581929de301741914eef889a0eba1a1c39106fd0d061a184cd06813bb62ca859b1dd710dc2d44ee989f2064a51dc44d14753b9e23183b69dcb10d43664ee386aa0c5a74dc1ef1d353b8676e81cc9dbf0d5436ac3170daa025a76ec24f05993b6e22985b085bf0b7c1bd4a0f941e26f476bc16d02d63b5a76cc16702d6040276bc1a900653b5610e80a08fc3012400347cd84ee20723d6c16d0fc2059c3d68ed301da1f32769c16d02ce05ac4268793011a203a768c52b0a5a122c2e54543872a150c126856a9d9f13e41754a0789b614bc295839b0ad5087e10f8a069d9b12bc07b4ecb81fa0b74764c63f0d513b1e2198ec589561362761c46306493b0615584a902b13afe02980b70282020a75ec05b0a2a0c9275dc4370b4d3ae621983b108353ade20683b29d6b111414481249d6711140904eb1895e15c2757c21f1d153ab602a82a90399391e23f848507690b061608e4698230b0460846cd85821b3234fc2c10d3d136616084d8859b0b041664eab83d20732754c447068e0c9a753c36b064d147625082a70a39177615385dc9d4b1284153807690d321cc07687fc8fef21a407787f69d43013c7504ea3816e00d232dc61d0cb53a861f786dc8a43115433d81c30a4216ba730c4531cc118e61f882770c713a7e17882d89d3b102c1db48e988a623a274dc05501093a6602480949cf3174c36c4e67808e399a719cb47012d2cc61a98e330d111b8602786e094f307ac0bd4a6d8336060a160c2c114d9232e0288e78858f014416342cb8a0e1382163cb3106250b0627282cb058e0b042738a7904ca232a74bc149012d1a0634081c49d2b1c5433e4e918416060a747c50d09c13a2e28681ef00aa0732743c6970c0138fe71f867e9d0b01f419f4e838a16015c19b83229d03010c0e04e7188fa11a211ac233046a09240c84287855e056a018c031050e0492736c43b08660b9a4f4c9e713d21362734c24b018d287608580389437287450d82cc83031a5c0c0451f8de61ac433d805106aa) (q (ReplayFast.packedGroup 6 0x135c2678e4d067941b60138790a0d70b44270506989ea1382833c2bf052528268338a0913ed419e50480cd1431282606880c9141108ae264816d02ce135c05080a304560de2163d06713e2278c1038351058d419e1a98f57058e08145275065855a0a4a831c2bd05520c240c58117037541867c78120a0bf129c1db45cf876e0ed421984ab083d0ae615c85cf08b6121c1da505d832209240c945fb8bde17ec25683b69f1f10e421f83b29ad310fc6b44e17886e3e3a5e1c4351c2d2ef65de8bc306a22eea82dc56b1ec20ada82cc433090e136207bc10701ed122e083815886830e4419f8341091614aa82bc2490065415626d8528a0a709440fc5051835e05ea81ac4f91fdd401602b800a87970f2c1da4639833a0bec31c4f1581a6184a6dbc4dd1e2935c61038182845308a40c94d6981ca048265bc047019e4012111c223206932d665a8cb7089e11446e14cb79b9e114c6db4cb599c633642268cd68c3318646608cb7089a32d230cc61908a6114468d4d659f1a0ed2664c25702f5331e6638d711992114c6b24cc79ad211442268cc69ad335a46654ec5864a3b1231ac4ff0c6a393a77dc50d1df502be20a80aea09f1034084504d89ee166a825c6af10831bc442050499a9a35541df8c1a9f8b0a0c08041e5834a0792399c0a11f8a02921d1c3a30ad51a463488732a08f038c0a041e583ca05ea822c57d08820a142d35043824a0402762c4331d892e862878ba0a0830e7c2944289888a0a242d3460b8d76182c7be503f894a136281ecd85041634f26b6c205041235b2763c6a90d923b1a5b2c0d316c93f4e0078fd29c6b012c71a45338bf214ca341c5f90d051b5602586d48a3b17cc28e4e4b8a2a392a7acc0571eb107ee2fa81fa9fab13d47ea503b816e00da81cc2d10c8d2f260268047179140de1678e2e9eab0b447aa503584260b32819c50908d940c62618464a05f17242df464b86d2192a816c10b01d129e602a8a7883d701540f54f7180b60dac7b8502b85a21b8a814c36b05dd236e2e488daa04f013c22783eb1c6940962e4852aa0470d444805021840e060c281853a9f4311341a88f8a9eb7013c3398fa08dd70fac73c468b8dd616c21c0c3811eb5171e02681c2841b171c106868b0e4d3e967d281c0a03f19c4748501d8b9214a2809c50d202538e62278e38a03712b42e650198ba61a0280bc2011c5540560e78e58a02707bc19b852ca0230824715500f808e40363088e5087d30fa427f500b8b923fa2804ce211ca1401e0f6817a97b7013c0238bdaa00b05240994b65889e2d947be500384120712800c135026128f60fb8a3c9fff014418b4ffd8c2e3f5a79fc04b1e7d35a62278d689ff712b42f64ff9808e05247fc860c9ee30bac7b882ee9f6f01247db4669808e0524334860c9ff339f407e4ff78a2a0c9a310c05100962eda2efc5df029a18843994ff3809a3fae10386130ce219fc7f94f719e660dac7b88f0e83d707ac7f54ff5840e3fce0e0871103053fc622983149fdf06a40c84fed84ee06127f5c51314f13fa62df8fe7855a17ba0f5c1eb1e513aee1428eba9e8b14447a24fe5809a39bc70e4fe383363f6a7cbc20b012d1a6e028869a86730ce47cb4fe183b207027e4c1cf1f913f7e10486b49fbb02dc7cc4fdb8c223a421b2c37506ca136234dc69b1c813f661028a6c9faf113c36486b70d760f8417783471c712cb60218b2c9f6f184c7db4e25841238927eac3fd06020bb2517cec1145d3f4e17d810d033a00aa7bec04f1ef93f461df83ac9f9f096412b80368443013c1a98fb104413f3615581589c6b0d4c71a4fcb87c219727e4c32914793e861f686ba8d431a847d04fc78e062cd203ac1dd00e93ef60a48fbc9f8b12cc0ac47c5868e1f127e1c03f172d1c0e00a8013181d19de5ad80131879031601980c50071068e0d186770e053f0601f86129f7f0d6410586b49f7b0fc407e4fbb86b208240a489fe9f7319fc0e14fb78cfe16227d4c3471f513ed602386129f6702dc0194e5d816e02021d5ce5d07553ec602380069d531aa43648ea896370fb458d8fa09f5f06540194f1d889e013c78e4fad898213341bc48d191a200ca7d5c011002e2aaa7d4c2011c893e9e1f682dc9f4b073c51e4fa3855e05627d0c3ed05b53e7e1f582dc91a323440908443006d3e7621983d69f37130426584189f330204042848d028110b6166842d09aa10627cbc33b09b13e562528e709f270f847b74f9184a609640424f8f850a16a21c0c33707023a0a7c6c43307bd3e2e1f68e5e9d4b057c75245c18b8216ba7c4c2b10b293e1e17f80349f0b0aa47744f418b6a172a762c3271e823b127c1c2a903253e0626084c307bd3dfe26684d107bd2e862f085be973b12a407b4b9b973a2e841a88b9a9d5f0ecc1db847d07bd3a6e0fa82cc870312947578e9b072e0e027bec44f06293d161b483271e8a0c8a754ce1b1d520b72192c47d090a0c922d0c43d0b4133a60278ce89ef709dc0c28d9b139d3de6085802a9eef0fec1d94ec785ba3aa41d74e4b88c63b0c763832687bb113c0278e4a87b70f7426583da9eeb0d1c7b9c2010ab13dc677283269e3b19cc1d64ea58be63a92341c1650d0514ce0b285329e07012c78e49ff809227fa28ec15f0a392d8e0668b628c37034c30d4b7580ba3c0a3e1c0c916e9052e14f814a83f7) (ReplayFast.packedGroup 6 0x98c50485ab1dae1354264816d02ce135c26782c9057e08ac004805303fa06fc386850906f217bc3f185bf2016029c29383d903120b140a58a17138e281453f8a87001e1a820a5c2c50992135420d89c302da059c0b4816b0f920eac23783110042210c40387f9108e21141d4814a86231f4c18887d888df24d41888938875705b40b58933107e00843e8437785920b3c27c8e2f12e106e605681b909f20b3c8388ed70992135c005850506fe3c320dcc0ad1db241c41318f2502de0ddc50481b9141e278450b89f7142a28641a9800f1daa21aa0dcd07104c602b476c837714121354264841f09ae0dec76b816908de151c0dc89c7137227244dd83531da622cc06d83aa8373151c1318f250b4a28144ef8353037116962a38f25021a1f0c72a8ed313ea27bc5b1826513e5151e1f683f1152511be4e289eb150a280c540810d07de3b4a1bbd07104c613542678ed90992107c1d983df058f099483842c588de297a0dfc4f3059506e63d6801b10d502b6838816b02da02b40bc8032815b0b1c8388263015a00f40e782c505920afc0dc8a45149a19ac1bb89be83730b1c8388263015a00f40dc81cf037e294c5408a03138a0dde066800f1cb106fe83881b9015a0b1c131803d039e1354264816702d60ddc237854709de105c08181bf038619e471382db1daa29922a3c0ad0a0b00240e59066858f0b1c838826306ee13bc0dc84d50992059c0b58101083e099475744fd8652157a237ca6905f6270a1bbc0ad0372073c76c816d02ce132426b837905920afc11880a7007a0ddc27e846f0a0a151c1028209149d151e01e816d02ce05ac0e0882b0f7e239433c8e2705b20b74178802301de00d44de450585920afc118816902d62a0c1be8a03142a224c41580c901b2389227ec4fd14fe38fc54144fd86a60d64545446f85920afc11884c909ae0de40b3816902d6295452d8a53142227f41a989690192224c41588e501b203bc435442d9c462c4a1bbc16d02ce132426b837905920afc11880a713d627c44f289ed13c638fc103842d06ee3a22163d07104c6135426782c704ca11bc1ef83b488df16f4833442d93e2279427e89de858f02b400484e0815b059c0b58101037202b452f41bf9422270452c863914b902b60dc82c7145602b483881cf058a05b40b382c9057e028405182010a9a0d1c2a3906709c20b4c2168a51037e19e40bc8e27119e148c16e82d91daa276a1bbc16702d6389c79182dc858f0b1c4f68a511496081479281cf03820b1c4f68a511496081433c8e21030606544678505138d0b8601380250f110b1e52881b90992135c1bd82bf1ed2279c163835314bd0b1e0e782c70e920b840b581670246073c1948f2700ce274c4ec8589040a19e47138e2108dd0b860b381691126022c43742c782da1efc1028a48815b06e483884c9058a05b40b484d705920afc0b5837904623cd417081f7058e295452d860f14a627944ea8e3f0416224c3df80ad00ce27047978b30858f41c417081f70992135c0dc83791e6a3c9416482bf0462073c0b6816906ee0b1c2d28a83149e27c44ee8353040a18922d2c2c705920afc118816d02d238fc2d289e3139a081c312c89300ce1efa2d2c2c9057e08c40b6816902d625a40e0889310561efc33c80671c4e38844e989d908df060c74f892886ef132426b837914fe292c54589ed06b2082c3ad800a85c30b2478f42c7858e27ac7ab8a82837305b40b382c9057e06e40fe82e100a60ddc79542e1a0e205e4838826320ce11bc0e7816d02d600cc35e8a5b145a28344f889cb0196003c7db8a4e837341c40fb906708de0b3c0e782c502da059c16482bf02d6098c38684f509e22a541188a5b149e28344ee8a97145a004c0658fb713e2029c17082e5006a040c4e581b9143e04340ce87cc86ef05b40b38377014514160ce8a8889fb16944f0446f859e0b2415f80e708de014c0fe86f50f5e41c40e7826301ce11bc0b6816705920afc2988231014e014c0fe8347007a1354162816b09b613d417082e50a7e169c01a83b707660a4c2da81b9088e0ee42948265065218d40e1855f0cf22a2454789c714962a3471086250de216740ce902109fa141231ac9fd144e18d44ea47af839e039c237816d02ce0b2415f85310462029c02981fd0f5e0d1c01e82cf0992133c23282930a12138427a900b12ca295452e8a1114ae3a845134965838619e433f8e211c76286c5108a4b12ca0c5a510c207167229ea50dc2c505920afc50d84e514411ebe1678167057e05ac08182e50deb1c34149446f81ce00f40e7846f20e2098c0b3816b13ca278c4ef85a5020227822d2c207038219e4710867f02da05ac37a8d711f5e26e2237c2c9057e14c411884c909ae02241bf846f1446169451287ae9e3f3cdc0fe4a259452298c2278a64944713d420482ee92e31c340fe446f89ae14c41648ed90ad611ba4b2ca4b149a113c51245a58992133c232446f857e132429885ef12d2135c044837f059208c483884d5058a059c0b5846f105623944ba896501da288c2c0897104ca16924b4c2c505920afc839446f82da059c1aa846f151e3c7c4b450738412082c30747e389aa135c236830a8f5f05b40b387af0fc538fe1a8835513d529c671f81c08e1f0d541a98a710e1e297a838ca3509ce29a2837c35905b919a606786689c9b)))) (q (q (ReplayFast.packedGroup 6 0x9405a469b84a607e2059c245016519ae2528f3c8c4b13e47b78e33094a071a308cb3902921ae2097c0cb002604dc097460f895212bc1db4187830e39fc07e45ed86aa412c18b45a58ba6081c3404547822e040a0d6c1ab035a06e226cc3b31f2a0eda26bce6b0305015602a8db68447015411144d580aa4162267c0551d890ce602a83388993015453c436580aa0d921eac0551c950cf602a8f44864f015474d41f180aa07c218ec0551e21084602a8210862b0154772431180aa3b82166c05516e90b2602a8edc8583015416042bf80aa3042117c0550d9907f602a869e838f015426c41b980aa0b320b6c44d147105a602d8f5e82cf01f47a3414b83e63322093c05509ea11f41eb84091c6640fc17740ad90d22282033c35111f9018e3e1863701bd015603384d7099e0154223812700c605a419f80ad1e521eb40a5805314ca279c0b38a010dce223a0b4c1b9024e018c2a389d6824f049c514406380c6015403384d7099e28a40b4833f14c60cf405684530c220c4453e89e70a121c3a0b4c6251452033c031834700aa111c15f81e105261454193805700b6275c2d289e680c7133c26b806700c60cfc37f89d7000e1aa4838816914ca18940b689e71e663e9c52f416d94521bfc0b64169a0e2018c37f89d7145205a44f3816d8f5204dc1318a0082d3133c26b806700c60cfc37f8055088e3ccc52f8c1910d5018e0318a630dfe182433d80571e52019c19b8a6f02da05a40e781c314a23a4c0e3406380ce0ca4382862519d228a202ac05513ce07f44eb806314ca05ae1698e2e80ab0154044860e80ab05ac4f38055145105ae0fe89d700ce014c79480ad02d628040078f59138505ae03381fd13ae014c79480ad066e29bc0318a6502d205ac07483cf09d229d202ac00303fa275c03383290c4a05240b38a01062a298c0568f2900aa1a6c5284167811205b40b3816905920afc0b5800f002e270c51a8e931dae29441178a49040a219c06c8804862b018c532816b02d203a41e78a7503fa275c0338337152107f62a384cf09ae019c030833f03fa297c799860e83fb018c53284cf09ae019c030833f063a07f402e860f062a0d1c79a431d80c6299426784d700ce018419f86ff145201041a2850b08c63b9c1f0860f00b619ac19341fd94a2133c26b806700c20cfc2f6860e80c7133c26b80670dfa018419f83a70c4a018c02d831d1452279c0a481fc80c7133c26b80670dfa018419f83a71db21354264816d02ce0f547998a5f08321d24051862507da03440b68169068e0c6443588bd00c61faa3a4c4cf09ae019c030833f1e6613540b6816b001a26dc4e143d58dfa151c37e89e7007e189406883a714521ea409b83d514011bf603389d70dfa1ebc3a480ad0f5b18947948a2900a61eb2056ce4d01591ebe26786fd074e13242324749874e07f60fe83a707ab13540b484cf02d60f5407446fd8372275a0fec16902ce21d40b5881109aa133c50083d701b6243a0dcc067066e06e20e3c4eb1469019e3a481fd0c4a1d2451481c713ce052402380670dfe0b2403087af088e27ec0fc82630a8e1bf450047af838e151c30741c78e921bfc0e387af0c49019e0e3874914521bfc31280670292279c3d7c05b1e661ebc75e8ec314be0d1c2238f8b14c91d263df844702da05a40e387cd13ce0a44056808713ae151c3128a2914c6294402780cf0e911efe0b68169038e1f344f38291015a021c4eb854714c62944514804f0c4a033c26a84cf0e92052c53283b50c2619fc0e181d703ba28d43df8a6e8f9b18945148a63009e033c3e689d70a8e16963d481370b4a2802033c16d02d2021c03389d68f531894306864d0f5101be03781308f9b05b40b480870106015405647c9819e3f92034c5bb2099019e03480668f530524096406982da059c0b4806910da01943d4406982da059c0b4806f00d21e5a3dfc26311b60f7a3ddc3ed0d091ec602d8eac8f5f016c79a47a7888e19a20e3c7a70992133c52887af13ae151c0e389fb1de2111c2338347062b28a402085470c4a033c3078f3314be21ac1bb83e114020ecc13183cf13d1071e51480410c4a033c53e84c902da059c2678a6308d2114c30780070c121adc09a8317062a04c41a3806f014e071c3dd47af8f4e29440b68169010e07bc79647ad8292279a3d3c1bd20cd1d260b68167000e1bd435b8201062e0d1c053471d87de1a12033c16d02ce05a446e886500ce1e9a2a3c013002a151a2f6c0430bd91bfe31280cf145117b63128f3314be016c0de84c902da059c16482bf014602841a38371040217b411881c50cf2389c4e882dd14f60f8482646f58c2638a2097c149025d19ae1a3886a8c6b005c34241fd83fa275a312ced9142518460048f288c1f3b6451489e70cd2284a1eac26707a916f6020871c8a8f151c50045a584c6099c4f4454784c628d2282c0cb0dfd11be3088182885b0d5471c441b81963fca1ecc9210f62008c40d43ab924a251404888d686ef032c739431180a63ca2163c6b7058b185c73b422b885a39da0fec0571e4d06e653784e314d1052e514844f14c502b6056814b09ee41c40bc81908297419c0a580ad037241c426a84c904c63b641bb841f058e3aba0c4c189130a03bc477418981e203b447f414b8992133c23280ad0372419c1bb81b920ce28ac0568ed920e2) (q (ReplayFast.packedGroup 6 0x28122b5c423088203ba252c47f094a196229fc4451d66042425481c689370ecc38e80a7020a2e3c5f88cab191e0824413896701b622421e1c3c30c8223fc3ff87f50b0a14e21e1c49b0e52198432d814d0122226a077c0ef01ea03c440588070fe20a9440b40ef8fee0f0c24d80ef103220cc41a883b0be612761c2890e878723c447788f7054b125c1c285f5121d02d646d85090b9214ac1cd857d050a146413385ff088e11fc05a89bf057e071c25384a9094611840a0870d0b4e15fc784860320b618bc27a8239049a096405385ab0522042409087a104760f0c06d88c3112e22cc4508873054a21a429c43c3905e20e440f829782fe21d211dcc1f184e313c61f8847188502d62e4857d0a1214ac13385ff09c217242be859f086e1104222842311b611fc284852b07360a1428c856f0b563c1c0a080b5037214fc432856b055614c414b89a71352257c4bb899510aa22e44ce898d121a0a6411d847b07850a5e51385dd052a230446188ab0ffa223444b88b3114221cc14b823b07870e1413e8ea4852b058406d884510ba216c42685f30b86127439240b58472095c12682590f42289c05a899b12c2216c4a887ed118209fc0138065052a036c32140b58bea170c39087230e4e199c30e83c3016a1ff44468885112e058c14b827f14820a9446140b581b621144128793103e01941c680b48f43269c3d089a912be25244bb8855117217d414b827f054a06042e245ff850a14244f382ad03721594270858d0b4e130c80542418b1a1382017c2851336258442d85ff0616411c0178019118209043f6411d84f60472513c47508e623022eec3c30d96187c39487250b8624542ee89b085cf13d420482e6881b10342cb4a2589ee21b22cbc3b707663d242cb4a238946107c26584688a8b0b3c27a854509c12886069844f1e7d25a613081b88e3b12a424546118416184237dc51508c60c8221ec0d10e390d9e27a86fa86bb0d9c1ae81c7087a25a219ec05b067921064c28209108219e21f4c45107d2282a35cc6b90b8d287e1418d689437303467249f3898a14444f94005800a081c7168d709433014c05b87328b130814721858880c7003c08680c900c5285e27c818e942b00343094a139ae2388c49c4a1180923f82507c117006928360518fa3014928261f58e5e907b06640cf8c20903320f407a8818940b03bc07888f294070b5c64a4a0190b221542c2883693fb227c45c8585117527ee23383208f4305940b087a0813b0b3c168809d06f51fa626e8f828e6b1f0c3f48025004e1cd24fbc2cf05f633fa4fac5e30bce169c161856a8fc71f8c3e149f386da3c02151c2a30a71249e12b81b28f872b1c682819d19c9168655987c3154d04762f9811c8aef36ac2738cfe8933125c24c8946853b15dc2d0401d803a0a8414e892690872b1c3f4c7cd15c11f2e3e5906d0fa91f2e012802110851e463f487ab0f221f2c15280ed0a7127c60cc8ad48fc727bc3f18ad293df06640cd8af88d9b1b346c3411181b60442153c2a70bb527b66c184eb19e127ae26284d1083127a628a83208b2f16642cb84ef0c65279e284902e93cb03447d049cf8b3216541568ffa8c63016c1ea4241848218c231fc0411ce90c2e27084f506150dce08b810086c70dcc1b140fd939e03f431f870893c7111c71a4193844e064a4f0c277030d277e4ef8aab001a2c624efc013001e2a624eecadf001e30c24edc24902f527661ac8fde825f00fc09749d780a201345964815902a27560258ee293a7051c4e6c3e10211272e02d8ea6939313d420489c7876e16e61d982ef1c66129423e8f13038d151627a82ef0b3612c415685450b7127162048eae93871344265833e822309f407881109383143475549bf894a0e440e349bd81a2158a4ddc05707a926e61dc832916c926de10a818a8bbf13bc2ef49858092400a4b7c2d12009150e74590130a863a0a4b4c3b5076611641fc81c68c37011c0a483ed0c35259658e835912620b6249cc2071d0124ce2a985410ce924b623183b49253034c020800d0c19133e1db84cf0769238e06888e2919b2c5c82741598566056232dc499119918c609d80650cb518be12b905a8bbf1784287855084f309ec0bf82788717058c23a80db0c5d068e1c580250a06068a29cc4a1012214e42ef45eb853e127c0a6437f894a0dfa2a0c2b10bd502ce2a08631016524961e783b292430a644b7449d893a0e140f1490f82c211ec74385c486eb095c77a4305860a0dd479e48ff81da09f408948dd893e115a0acc4b502b1235624288cf8732071a0b3c39d02cd23362c285da8adb23342b680ed01de24b2466c8d5100203c4466423f8bf208fa059c38f0165077e46e88cf1b22077c5a048dd9a2a2cdc0ee8cf2919f07640eb8b5e917b0a842ed431986320cfa447c405076d21d65df8d6d1a8521b60c9905d1e42219615481b8908f0d4410388ca907f0144523481b84ee0fc407d481181a61a123f5c0411f8512562d881c50ba2080424a47e39ae6067c67647d9957a2ad40cd8ab68fa3302c0ce8c148f9b066c56647c383362aa23dfc4e717e51ebe25784168f5b139c57547a99902322c1f58c828e93353c387c4e719c91c1667d86ff89ce368a1b1c363038d1bf60eb80151cde3a02042c39101091b366bf83bf18451ae633f865102611a7e127852a816b) (ReplayFast.packedGroup 6 0x44c214842f12ed047608e87f10fea1fec15187fe823b047411e882d10b20a8c406423d82c211d41c483e50736109442e82a3105d04760b0885110a620ac41a884f053214d411e811c87cb0e1c42f82a310610e6e05a851d10c10e261c4880e827717242be802f050a1424294859f011e02c40dc85e513ce117c25183e509ea131443285df08fe02b4784857f1d0a04ea1c4c8171026202c0c4c387049905e61c380b482ab2434076898c827700bc2e4857d050a06e428482ab13ce11fc4df8865051e029c09d80f102aa05e47b3833e82ab06cc2b6839b007606243e180270f9a0e2209dc5c90afa0a142848865005e06e415580a708ee279c223828f0652073c077826d036615b41cd803b179a157c5d389f1176d03be0538105039e12940458b7f0abe2dea047c333066a071c23085e313cd022e053815501de03c409d808b01b6023c2204155814e01940aa842b17362ef409b8b0f161a2c2c4238b0682ab11144268155101511162ee80db1339022e078813b01b621bc3cf808b11251106433808d0f3510ae07880db0275023e078813b0122023c06d879687132bac56b8af915863eec55142538b4220f43e8424d884a02d2058c5c90afa1424294824d0b2202c2126c0ad0e19063e23985c2816b17d42398444816300bc0fa80ad0b9215f428483b309c212ec2c689e6815b00bc2e4857d050a142428c84dd05a2002416782d3073602c41f083e5057a094c0fa81f3048e093c1288529031e00dc13384bb1d6a279c08381590e66270c2d38ba1046e02d4056849b071209321f2c28503720ab44f3859b0b4e132c818439b87ca0e6482040b18b9215f4142802f08820b4c16782d10a1202c4155831d03fa0c9c0dc905304a6099c01b85291d6a0e6c25a848b086e10aa058c5c90afa0a14017850904ce02c429483a984a6090614681b881630a1422084a509a60b4c16884dd0976279c21082ad031e0c7482980371d6a040412083a9016112ee23f8465098a0cfa252c28d064d111630086970b8504462128110888307a414781b888430ac416041a382fe068a126c7690ece1d943ac87370eda125c21284730a6e14ca056c4dd031e1e0c3bc875f0eaa14dc3f1402f815a236c01782d105a60e6c15984b50a12172429584210afa002414281b9049a0964052815a8737279c23f8628815b17242be88db0a1214ac1cd802f059e0b4c22081090159110621b824b13ce10ae2c786da849711fc25181c6815b17242be828511b61424295802f04960904056424b85a610ac25280090152028c1258864885700244f38421055a02a4051824b0371090616982cf083a10dc7a7858f13cd02b601782cf05a2236c28485c90a560e6c056837b04810f962208302848300bc16982cf00120b4446d85090b9214ac1cd857d04ce099414680551d6625a412b824d04b23e64019833f060e11fc05880b5093609041d4838994060e243ba43a98eba1d8c0bf875287130b3c50183a90ee109063b4876707521daa05ac2cf00660c1c2b6873503121cfa058c2cf00660c1c63f856d01621cd439f40b1859e0c1c0c480270f861f3456840ad805e137446d85090b9214ac1cd857d050a130c2ff859b0b4d00be46d824113ce11fc22385c90a1202d4295839b0afa0a1428c856f0b561c3422285a7137e071c2bf8f090c06416c31784f50b22124425484610472093412c80a704ce099414881410a7e042401780ad01de03c409d816307760ef406d82a10bea170c38d87210e4a1ca432281e301621e5c15387a4816302c41c4811304fe220209dc1230276240c045896c8277023404788e682471f7c3c887c081e3048c3c7878701221e22077cb8d17222e145c58847170d02b629c83bb077a019406d80ef10ba216c42687930be602b2077c8190be603bc07a851d0f160e2441a40ef8f0e205c40580ad8712243a032c0ad0fee03d407887f0805f029c1cd81c709220a142d3857f0b560f1429c802f015a0f9409d402f873616ac23a80ef09761094215842f005e20943c9806503f514e63d08a05101a03d441b40ef8ada0c0c19f803b01de01842d081fb107a2fdc48a43c597ea2fa45f38bed108e2fba150c8b7119221e444c88a3054214e209dc13b144e11d4239887901ea228a09dc3c50d961b4c30f87290cbe1c942e1865b0cce1c9c09d88c9117a228a393c7ef117a1f3a333c95d01ea238232dc9610fda04ec46044458b9215f42cf84370882111421184c311b609044f3847f088e142405a83a70a5614642b785ab04ce0a44146848b028212942328969020a0cdc11c8257049a096432d8beb18be18fc58f465b8076277c07780ad0f42289c14a8c3b0cb3308c21e80431631187651382948483236c28485c90a560e6c2be824108fe129c0e3859f1e0d090646d85090b9214ac1cd8285055a06e42b285ff0482402a05ac509016a13822ffc4c313e90a5e2738df2816b099c05a423b802a19a205ac5c90afa142429580b507c2236c1cd82850a3216ac2ff847f0b7605041d9826505220a340dc856504ae093412c853f0e3a041425280a704760a5c24dcc7109ce32a214bc3e10ada15ac07a80f10b4e2014784829684770f8438e83b3088e17242be82850a1214642d5849b0fee15ac0e385a70922118478484f50476177440c88370f1620d441d85f30712109448745dd81b6))) (q (ReplayFast.packedGroup 6 0xaac050402187b20b843de80211051041614a810517710a5681e82050412354a147c459038d0a2627882cf059509f625582de84f309e40bc427b88fa3c4c3124279898a0c12136c0430df9096613e8f6284a7013435c4251808e1842126c04b1dbd091e1aa8814848b01343404243809617b211fc04d0b4908f60678ff88473034435041fb81a22c6a0fac0d307b907ce0698f1c83d3093c2ab41e3809e3fc20dbc04912c9047606a811c813b12cc04e41a389420a9a0c7c0491639062602881c083030e4c5e14179887623520b3c4811e810596279822882c7014448f41619e16285a0aac0e5020103ee71380fb05b505362cd85951f3627ac2578437038d03ee710849301f6009c0c2413b89e20bb2091c4ab095a156208ec0171f8d044e1ca8558822312ac0e383fd06f104165e98207178903d65dd8207178d03c60288a7081df09641d140db89da384a05acb2f1a6902c60eb8a12815b092411840a78f52029c6b183ed1add029e1f783f11ab902462738c90811f111c71b408b89da381203fc2bf076d00be2768de2803b17242be8285005e0ea400e4079895215c2032c4ad1fcd009615482c0803b022c2e4857d050a00bc00e842100f2169c21184c3208a3aec14485090a5202b428c856f0b560ecc133826509c201fc15685bb052212940fe85ef0916414c29884f309e200ec0488253004a02c43fc879d115a229c45588af1152058c1c78497049900960828025004e023c03287d8811f009c06d80a70a06023c4d28acb0dda2b22053ca9b026e2b0a047c503033626ac4888129157d0096053808f01e2009454f8aa303362a72058c0ef0bea248405a80b10f1903be42580db133102d639087230c8a1b140db8849132e00843564091816a03bc3d9893f126e24ec49a847b012103be07a80ef071a17d4490890f0e461b140db894f092e250a07ac7b70f6a0a943dc40b5910221fc3cc8883110a221c24b838502ca02d2077c94b12a225144aa8475012102c606d87e50fbe1f9c3ea84970939024624b8532811f1e4c3c2878f0f1a0a943ca408b803a17242be828500f2169c26180ad055a17bc2a482ca803b17242be828500f2169c26884cb0a1214a401789e7094a0c642e4857d050a00bc284852900f23aec2d389e7208a129423b844708460a2428c856f0b56022c04782bd047207cc0f48247049e094401d83b304ce1c7408280a713be02445f580b101de007407a811101b603c45c441118f962aea07ac0f5125616144a640f58932036c0918585103900764fe811101ea0074440879910fa218c3f980230785044644e8585116103d62818877116a23140af849f070a0932077cc6116422f241bb40b1816218743fe8885112e1e8c45088bf115609fc0d140b1807625243e58995134a140c55e409193be108c2b580650ada02c45138295012102c60aa8a00812319646098c4d033e2ac2045c5c90afa0a1401785090a5201e475d89e708ee0a240458241057a1c740828ca2811717244f380eb1d8215f403c8ebb051200bc04781f5048e094403280a704ce022c61d408f8b9215f41428240811710ac5888137174901e62e485090a520ca4056802f0afa0a142bf8f090b3e023c05881b90bca279c14788650556111c23f89bf08ee177c2ab807908ca08bc19c81c71d6e0b9c0fc8971073a09b42c88eb30076022c07789df078a19a45fe40798b9215f4142802f015a142478485290b3e023c05885570372179423b89e708fe26fc1558865051e0a6c2bf85190ade16ac24884a30222047409d816701ea0244075807881231094150816108ea044c0a6891d130626d404885f9070e23720a6c5f30bb61cbc398868f0cca078c1fa834d070e053448c41139312268c4b985db0d2209e207ac425031e1c6c39486610d1a3a342ed81790226057c07a814d016a0fd413c834d12e9044e2fa887b1236044c48541798bea262c45281131325059e14281b9053615bc03c80eb02ce063c38d87290cc2176c4d0891712fe02440a6416792fa24544d882a3133d01e6759826d00f207e209dc28503720a6c2b78167027624344d389a5131a22e40af85f51242090c13d82990301059e0b3827b02f2176c45d897b135e26b414c82790c9e058411f41798e5a1cbc34b864f04f222542e2897882cf264447989670546261a09dc28503720a6c2b780eb1d66035413681f900c201f409d889f03f6263a09dc0f504f61eac438891312220914343411d8276252449588d301ea047209dc1230bb61cb439886970cca063c4a8892f11ae0eac4a280f50bd5048e4a98959128e255c44484250bea044e1c3890e822317242be802f050a1424294859f011e02c40dc85e513ce128c24884c5015a3c242ab847708fe26fc1558865053615fc28c856f0b5604ec089811d0222176c4a9882312b2251c4ab842902c605e2088c72d0e5e1a5c322818f12a20a844108111125d04764a688d312460a8c4a041138afe16ac08e81630226006401380210616059c3eb87d30fba1f6c0c48122822709fc11e83890226190439485db11f23d944764389885210bc486423d84fe08f41c482a70e5e19140898429085e26721c4c27f134225d44c584291ec908f613f823d071202440a686630c8a193c0898279085210bc4c643899136260c4bd89810bea10bc1c3838a847b0a9c151872f0c8a) (q (ReplayFast.packedGroup 6 0x3d20ffc463076a145472384870df615242df409998a6026424682e68253118c1db83e11b66061c64a40218bc6008207ac1ff025100860be84630a2a133c07a83dd0c6214c411983b7076a10cc27d888f0b2623342df8a1f0af6121c26a82b907be0f9c12f86fb07260e5c01c81b500421eb22f1c51508c614c41db83b5086613d42eec2e508060c847f483e70af60ae22edc199162a407a217c92d1dce118c28a83f3085d11fe2738bde83bf005459f412983be222c4ad812911b110be23f8487085e16fa0c3c0cf030d172e02c82251e09090e10582428b8b38ec7ff45c3879e0072047c6e7011e24922e0c0cd0c6902c60cc80b08b730ecc04783b48b6f01140288b26811f0f8404745a787de3bba2c3c59d0b0d16965ff84e51809168663084e518c91646226891e8b1f21ac2c6cc1d123d162e60e8ffe8afb02fc7c3457188b6314a2b6c01115810d6e1ad8ffe8ad7388471385e10a1e060c10085230f8a15622afcc1d0cb9155e1848292895f0144339860687cb0f942cd409986e6195c25780988aa70d441c144d783320d4410383eb09ad11de2e984768a8b111c1da454189ce336a29fc2f1207514e666d84e7196514d63748cba8a670ee400e428782020a1c0834529820e06547bc451d851a25a220ac3471f25084620a85448367084414581b28a3306a440180250315140e086881a89fb102c2dc8e9c89973e0473843cb88b60f2a1b1c1c706c60bfc71e44c7819a3f4225dc2d309ea10241f984e10b6e166a25ac6e50d0912c621f843b006912b668084a989ce36e2253c4e71c1d128625885cc893f0e542a8449d81ee040a1b0c2090de90d7e0eb8588838b01440e2411f9cc6047a173c51106420d7c173431986c20c621bec50d0a5e01fc2e540f580b601741be80f4886b10ec21a83b2892b1254787413b82760dfc74e449b9396125626d902884a704dc129435d89ea0d742cc448d87320c0a166c28105160b241664485850a27e223fc06518d911de1038498885f05e421740c7941a031c73482bd1c91061e13b8186831b38ac0c68cb688cf0a0c090442f88120192208cf0f08fe272a207c1c7057e101c1db430d81a60c3213dc4f9076609ec1db439b87da38d21b4c4e715c1067e42187c3085e067c6a7433d96fa003c550433581a60c5602686f4861b114436c428f8856337a136cc9b09ce31aa0f0c45101a623d436c86c30ba219ec80b855883bb1444278906a82f307740bc836903c238f4262847706d213c4288839f0aa619d41d984090a8107860f083b48497117414741e188ba116424241dd83c211dc1b484f10a22092c7788323064200f402b844705d6192c21a84a313f61334241847d03ba0c3464c8dcf169e35fc66c86cf1862123427f41dd86d21444125832108ee0c8c2238057007a3bc46e38dcf169e35fc66c81dd038619fc33e86510e2a13fc2e08c3104ce372a125c24b1a72371a125c1e106d213c419a8c9905de0ffc20841e18c960cf418a8467092a0da47418b4f066603ac278851107c2126c1f3824b0246103c0f082011afe0bac66c839b061a033c81a826d1a05126e1b484351c79125618a846708ee0da42788511067a3bc41918321007a111c66c8bcf1b9e35fc06781490266123632686510cfa1c5c24a446788ee0da4278851105d6192c21a840908060f9c190845908ce071a1f3c33507cd12160e383f707650f9e19981c682f30da4278851105d6192c20183b102f20c8218ac3e708ee0da42788511062a0c8c190805708ba1164175864b086a10242458467873e24ca18ac64b06d238f4201831502f20ed21f3c36909e20cf46e383e708ce078479c803d00ae0bac325839907c233645e78d7f068a2d3c0678149091a12140ee81c30cf219fc24986511e9604b4085813701d230c2233c3e708fe11dc2788467094e27ca1f3cdc706d2144419e8ef106460c8401e8057088e33645e78d7f169e033c0a481dd07cd126613b8b391b36162a24bcc1b17d62aac6198c3b187206747bd423d84ee08f2248c4e909d6342a245c1c7068a128c190447789e23d5223acdd108e713946ee4445888a00540068ac6888b2cd40088a98873732645e78dcd19b235345bb80cf07351106024804d172d10be0cc87c288230bac1778411119d07060e081dd03b22cd20d3c0c90c2506960d281a7037110ae2728cda885313ac7044425851606e2054c05b0f6205a41b8847f015205442334187829208140c344219f623aa21fec3eb0cb90fd664d84e51941083e10781b887cb385c2ca4069876241340349065043e18ca0d9c059018327040dc4039806a00e406081b287bb0174267415b8096184a04cc117141e00e412a809903660aec0ad41ab835626da1ecc28b06210f160688a3a87870d6449e89848757003c1d4c0cd07d60efc5a243a386a60e0a1cdc14913c10e3e1f58ec687170f844f14389888e18fa0a2c14509060f2a1c3c2cf098d00b6016810085830a0c16040c3873a030a16fc2bd05bd0cde19b87b0870b0124102846e86f3020404181cf09f90dde1aa820911950dbe145834c86db0d644e84075865a04dc0098074869b097c0dc431986de071a185c50b09c10c160ce8d7085db01340218b2a85cf0db40e342e1968e3a6216fc2550e650a9e0238e96854b004c30642a39ffa38aa150c01115750a6600a8b08852b) (ReplayFast.packedGroup 6 0x161e0bb81750b1111262738c44885b19ec0c743e58cca311a1cac39506f5007e148801e82e303c47ff81710d5e388409e401f802e007c1a9844f085a396c1ab8d851846362427785e104ce0f921abc5c50c3d007e00b8015000616ac5a68c2f1afa081400f8dbd0a1e36e453686710cda19bc35386c70cf61c1c5088dbb06ae370427785e104be0a340dc83270aca40941f243579b7229842d583eb1a5e3e7c13383af05ee0bcc1ab8dbf0892161a00fc00109ce007a347c4e715dd1a362738af888ff066c246847e8d0f139c57d46759c7638e2246c4e70d7a36aa23fc1c1018e10b621686af1c4205d474841c1804212a20cdc1c108fe066c01081c102f20d4c5ed848d03e60a446bf448d8c26139c30f82911b3d07ce102861f0c5a38ec04b812b062d07060e080210cea139c0f9848c8383066c01081c08c57011c2b18e6506b2082c7df8fe310d6025c4e98ca685cf36641738dfa8c4b13b470041c185220702299c0d3089e08820e0c04701a6139c7d886a91f6a18ac30f81c0852f142431241c19b2a368478183fd07c2148c6d1419b8336070423f419b838210a401081c1052e0a440bc8d7f0a66032c2f3828904ce3134627819b000914ce0ad861e83e713b40f9853317c507061a281c1015a0a44010868701a6011c00386b7085a139c27586bd1c1d1a1e0238f150ce213ac341cd971fb237e20e0c0210d06139c0e085928d07011c78a8671052235f41028a6d1b7118ae06980070d6e3c54216862a8d032d842728b5c8ceb139c5ee4099803a26e404c46738d7a18ac333c4e71bf518ae7f1861f0a7b0a446ca442f89ce37ba14fc4ed1bb907662738dd4838300741dc81f283470a446c2417989ce37da04cc70d0b92236c148869b20a9008614f89bb053e18c404c8021196502660bc82d50c560a7c231802105a205f40e08ba91f8e0edc1da83d507c210cc222842f1a1202646358187034507060bc862b00420a7c23182d117520edc1f0842f038231ac2f181a283830084320862b02f20a7c5d48463076e0f841028d050382032c60786e70c5d0706309886b0cfe0d1c0e081d91a0d10be1ac871906bd0cce2de861e82f3008467f829f0a7a118c1db840307e60ed40bc85151eaa3fa417284d50af61bec199842e8c57008414f84630a2a0f74678429f804214f46814021804215020eccee70df60fec20383e6832f3edc1ac81d9040e01247db862b0fc20e142b18fe3201a075414f86f9032e399477f86831d31198666a81dd19b914f629e8661196519961ac87190c3d198e2738d8e8c570124102862a8cc314f42a0436180920d8229ec3a70a790c0639d8d2c845f0c04117465f98e6139463b465b976213945d64659967a341a327cbad09c62eba325cc7509c631ca322ccf303ba33e2320c041008e2c1229ed02b0a7918a610386f48a7b25bc31443e3828e04220d1cd090c06343200fc20501a60d641af86a70c5a3ed47cf82dd05b2025404b83e3003e0e3417e86ab0e52068c29e82c50df118a614880211a0618a4010863584ce18ce682862f89ca342a314c021175200847e383cf1e2a19fc73b802119e118964b485652049187e33f8e768c3b032c6184611840a0d7c1ac86018c5a0a9a2ffc017184517e62738c9a8beb005c2f7436980220da2010c96f004110a6273842880430a4401045f389d6377a2f7c4e71865164e2768dd488df139c614435f8cfe3872010c46f06be18c40a1835f00b6008428a80150082034c00385931e2a19fc16885ed09ce36040eb89390c06374a2f6c4e71bad17ae55985db18a90d7e148835e8bcf13b46e5435f868a17941e7835f08df139c5a8435f80420b540be84e703ae0d7c0b98ae101a6032c0678dc51866326c23183d51dce24b41e4809907c211bc6e945e589ce36020b9c01502e50d7e0cc835e88df0d6449e893882e7081423781731f6d178e1f8823c8ad713bc2b545dda01e2c4c6d0459387d63aa22a5c3eb1021152627a8f5480430a44010441187ce0e721ffc4e7099d0e7627384eb1ba10d162738bd08573011c7ed41ff89da2b92010c96f0041031e2738dd2807701340ff402989da2f52010c0f5004200ec1a28029088a0774273804d1e2a19c433f82b91ae2374a014c51513961184787841106d6016c4f881df0052010459f402981a63c542b186710c2a060c10080a501560e7406381c707fe0ba4178802915a90ae60cc89ef05722a6a01dc0f503ba00840be8515068a016c787836b0822272c22384610076071c18082e907c2139c6c084cf009a2042267c01516a112362758be0868b008406984e716a236045e8801506890f3e020804d008e2c1a1e5c20514210d160eb8fb685cf066c1c242b983ae24e20ffcf150ce219fc6b881731ca505167db8173070902b62758dac804300840a1403b86d60bfc1ce82e91e62283405280ff029e02b401d414389ce3712094cee7085e100c1fb83e681eb139c6d5402188c63d5428a83b7076a10cc01084f509e21772010cf550042118c1db83b5086614544dd8631162e0f7409483cb079e05140a182e703fe0f9c5e589ed040a03d42a5857b0b7d07fe26285e713ce0d12094c4630a2a0f746bd80210c62050c27781291795050e2738df48253081428a84630c6226ec1db83b508662c5c1ee817d09f604a420381ff05ce0f9c79d81430a96))))) (q (q (q (ReplayFast.packedGroup 6 0x1b3e1d68c8c8d8b09dc36246cb819218a2362c0c920191afe35f80db9a1a139c06d4481859e120235fc04b091a0c3c14f81d905122c5c29c86bf092209dc067900d1a111afe2058e9d02060ecc7c78e711d5e1a4431543018dd20e74180465f868a2ea232dc63303b313b40ec40f393aa1b5435780f3201112460b8865e805300a432d429f89220a7c683448d88ca123235cc1a51ecd085e10b81b88d5b139461c46738ce63212355c3b304be24941e485a90b310936104824c891b353c272848d04ca3552350cbc11aee35d46a283ad1ae51a6e286892518351a3e2738ba88d1b1394572468989ca37aa341ce8f0e7517d62fa8d0e8ceb0654803467389ca3222286c4e51aa907b60f690071a4a143412b8ed0891b3394273848c8cdf19bc5f380cb18b519be06480cf17f119ae0e78ed082530774094413b881604ea03ac04100e90b7e12482de8cab03443dd462f84c6418a1a6c0cf1f79086e260834c83bf077c678420f8436083a13cc43b04f118ae251866a8b6f013c2db462385a606fa0e5c2d303950f7628b83dc88af142481241e9850207a213ec39304f902761cb809c832313dc0c8401f82de007a0afc15f08ad18060278453123d17d62768dea8963361c2748d82891b11946a7448189e21afa232c4f910d90eb61aa8840869b120426a83b481330d3429c8127059e007c37490371a0e026431742e7809e0b9a1a6c34d003e0a44678434d824e0d3423242e781a60b9a1a6c3ad06991196093834d0bd6007c68485390a1e014400f80d30a963c5448f8d0d0cfe0d1c27785e11ee60712037c06f03850eb61c38538813712c404d82e8869b007c67f4127803e340a059ce2f167d007e05984e7003e14e41a6812705a6065a093c12703ae013461985bd1f710d361488d808167139c05941979c5e2d42059c0b31b8903de02c80e681670a4405984e701ee065c1a680170022133c6c08ae11866007c0758539070e164c6e9434d832e03dc29c830981a23d6a0cbc0f701a2007c0e08d8100a218a40cb41c1899e40dc6d54197891a374a059c291032e07041d684e7074e007c04480210bea005c00884cf1b02326c6198ae10bd638bc08b80b70a723a8c1848033070e3c5c78c834d04ae119439c80b30f0117d600f85eb1b022d4429c8e2f09ba014406983870a96374c6eb85e10d0a0f842cd43ad89ce070402280151b02075c29c8f151f71065e14881970042179425480f509ce03342f586e909da37446ea86bd003a374c1dc8207075a1b0c33d81c48bd7113c29c4197832e17ba2f1c01700222aba1afc4ed16e10c5e027835106be1a9c71d8e1f183a0c5a2eec04d00822d0a29fc1950a7d16fe06780cb17d5019603285be894f13ac25345db84321cca2e1c3eb07da328a2c9c25f051a286410c81b88a7b02ec01944a589ce3682224c50911b64094194855b0e3d007e00f8538879701944f3438b8ab63bfa138c271054d0b9e00386b71c710a5e1aa8688803f007c1a241b586a2163a048c6e70716249200fc01f01220da200fc01f032f139c093c2670b2504362768dbe803f007c0cb810d024e0d4c1f284e70522333a093c0cb019e139c620869717e5047e5568697154904360238197003e049c048817d036a007c14b810d008e139c30986bd0c3e0a446c7410d808e176c0cc8b1709ce37d42f58e63195a052408688011f1e047a14bc19701220a5c346809109ce1af4575429786aa0ae41f2829113e1065e0108091032e032c2244197808e158c3478e21033204f4273853c8227143c2f084ef0226177a0b9cc951392328a0b8c4ed1941049e1a9858e81fb005c61740918522024207bc0211b71024607b801f162e049c048800301fa0d4c0b88373162e0b54169802102fa32340a481730c460fc413b8eca82e708dc119810511c903f60488003003e2c5c01083731afa08141698db9192e29b40a486110cda36f433d83cb1b76170c6df80fd0c06370207ec3f104ee03f2048c01f162e05cc1a983e506e6065c0678090832f0d4c023858e82e7007c58b82d3004235f41b98173019e19ba0b9c4e7032e329c14b82e6824f03dc00f8021024e005c617846f02e305c430f84470d4e3f2c1db4127803e03dc023812706a60f942ee846e824f03dc023801f05a6008422480cb0ac618242738e210cf636541e581730d06049c3158ca71bf60a5e2f186031bf9049e1468021003e2c5c07b812716a23f14252829704dd049e09380cb0c560b9a2eec0cb0b1d0f960238654824f309458b89cd07c903de148812701ea008400f85f50d7a03dc0be81050952139c6c08dd319360d54300861e83e713946d84127852203d400f81f301aa032c0938b1709ce398c2ee412787e610247ea8127076507ce010801f0ce62c5c33a80cf0d361a4427380cf008e32440f983550d7a32b234dc7bf0d2f2c5c7314675808e139c33a86910976177602386130d2e177430f8da28bbb011c2b18e2104ee1af42ee46978c3e324233ac6130c3e30a2339c0470cea032c33940f79d3a102c08b869108be03da33acb170cea033c224866f0d23102c2a34675808e19ce30986728cab08140f986f48bcf0d54128447f8caa3fb21c3c3510cea0d7a0cdc4ab070d007e1a2801f0336005c61882670bcd007e0cd8021003e11fa0b8c353040a05c2337c4e7194d162615382711f4d) (q (ReplayFast.packedGroup 6 0x1fc04a801b088a1a34073830f00be099c01c83b707661364174847d07920bfc1e081c906fa0a7a01cc01b012a0a641878539088a01fc3468267162e1a4423284910292000c00083e107ee100c01c81c718a60f34241844701d2042c07c863b026a04ca01cc4cd05fe11a41da825f143e00e203fc01b01ce0c3c148805e806f09bc15d82928053003c570401b812a00a401b86bf003601fc0f586f280ff02540148037067a0c3c35f82650276006c37b807f0d7a1be4362820501a905c62728ae08037025401480370e520c3c35f826502761bdc19e84650d8a006c37c870301cb052422986d481ab1234381409389ca378a00dc465006e00a414880950d8a1bcc0828095061e1afc132813b0dee0cf400087030292187c31686e50126006c571403784c600dc2408095005200dc03f851f09e213f435e855b0e0e19d435a8205091a14e203fc4f110d900de13184650052025428f855b061e272429c803708163a741d984470c5639c4388801f1a1100de2ad8267006e00440b88ae70bce2b8a01bcc6b1a12179c6864029962e398c01b802913920b3c368830f05aa01fc132846502e60f8406a84f105961bf414780f301ca355c6f68d8908a6146a072c0e5030e12c2072cd5509d2354206ac30f02e60f8406a80e482e70edc26583b281cb31fc0728b9517022e1c5c88b9308a608fa072cca502e61b3c64f40d581e603546718ce119ba0eb466640d581aa114c6ac80e51bd903560a480d501ca1b546f240e5830e179c6c240d58a1a1a8203fc029012a272416786d10e4217fc3918465143609dc1158696806f1af44e482cf0da200a4232807f04a209941198037076a0edc7c68f7f1f02086c7f48509051a15a412e81b903e206bc05e825a80ff2c5c04a85391436007c5d485ff00fe398c391407f93921c842f381871a120f8427889c6806f0c3c01b84d107ee10d41bf82e8806f119c2be82be8053098c1338b170d2214e401b84f1138e0fdc201836318a60f34241844701d2042c248802909e2271c1f0807e806f119401b8b170d22272416786d101ca03541da83b718a60f2450f840305c6071c05f803481ab14e413384470922072c014814901aa1b54082818d1b09035606a869b0d41072e18782670a72111c24883e108063ae42348483205a01fc01440e5938e0fdc20181cb076a314c07281c68397271c20183e1006e0c3c29c8267162e1a442238e7108d2120c074810b0052124403fc1491e9618ec09a8cb6806f098c58b86910ae201fc20183f7038e0bfc05f8035143e00dc1da407f87660f2403f80e585fe02fc0728034806f072c22f846504ce0fdc17282e3057e02fc12f8037124e0e9419c829e8397117c2b8846503960c3c4e383f7057e0bfc05f82eb006a00dc823834303d2021a394cc37001e2b8a393cb51002630ca392cb59002630ea391cc6b002e2faa390cd0d002e30ea2ffc5ff19e11c7e2868d4e8e3b375c2728de88e333b345ce83b68e1b13945a84707854231aa381cac1001e2ff237ccae9001e30f237bcabb001e2faa379cad5001e308a362cacd001e306a35fcfab19f91ad6687801115d11a5e5d4801716f91a36381811d163119d656a801119e1156e3958ce48a772c240098b7c85330a645d4451f954200445d4451b840a063226acac509ca2b0a25dc68d15c11236229818c8877188c32c43e589ca2e7a04ac0950d7e0f7e13280f397aa13945e840ab8ce219fc7fa4095887612ec38c843b0d7e123404a86970522098c079835501560a5c1f282650b4102ae02580aa81e703cc631429797d2032c62e4251962e102c74e81030766098c22d826502b73e3c1ef40f399262fd430f80cb02b502ae3148c8c812b1c6421d804b0d7e123413182910156123435f843b04a21c6428482cf0e1a09dc079804b012a4032079c26301e6146a128c7190876123435f829104c6094402580aa84a3123435f843b0e320a4413182508157362405586cb0f92301a128c04b04ee02ac1aa86c51ca209445fd866d0a3e3002055c0ab01e7033c0648c028157056c30f8d84812b012c1aa820b01e6394422386710cda0edc1da80650c5a38ec379840305ca0b8c26a8095052e14ec05583290ab60e9221dc9c90d7e099424686bf04c61c64187813b087619d46518ca5193e090c2298c5e8ceb19d46f2835504161ad467046758a3603240678bfc8a3709dc025815b201a19c430f8fed0cea361221dc6fd00961c1c064815b000e10ec37b86f90d6e09dc1aa820b0a3510ee025900d0df104ee20583b31d5e3dfc21d813b05d11c6e64d80c918651c6635f82650d7e123438c84f109fa098c16782cb0dfa0324383471982b6187c27882cf0596120425847118daa051c73144759b5211d228dc53b052e146c6ef4707986a13a461c46fd994213a464e46f99bc613a46ed46ed9f6e1c441c246e79b0e1b662728d808d7f123435f801f17521b6424686bf003e342437386bf162e123429c801f06aa0f941488e6318d11b9e24686bf0a72052402580cf0c1218f4372815b0db2007c30f829119f11b9602583551f2d1b6635f81cb89e2072a35fc9c90cbe123402586bf04ce1b4c36c8d0d0dca111c74e8d0918d61b1460746e59a12090c68746838dd23a3c3418d2c8db3139c0258dd71bb230cc6e982430d8a111c74e8c9a8da70b3c27882cb0601) (ReplayFast.packedGroup 6 0xd64144429f85a21cec14b850b119a13ec27042998a16016c18c83e706450a26144861119ed0a5e6598c6b175218441ac820b19e20a261ee84471ccd09ee5da85d3176509e617d848e84a312d448f41c9889a174c73c841506b503e61ce903301f1067600d8142832f139c6b5415b89ca372a0a8c01b013737142738d0280bf056c00e401b8036017c20583b301360dac24a815104f20ba204dc05f08160edc04d83b282a3017c205801b06d6126c0e484948137026c00d8e7102a2398a0b1c4e515e1026e167801b0d2a06740b181cb02c6006c02f840b076e111c51f82cf0cb638bc2db819704a2026c1318eaf086a0ba41a38fff0d5e1adc710827b09ca336c619850515c109ee5728dd5060a378a04dc01b00be102c1d982cf0016098c04d425182c61b9a0cbc05f081609ec38f816384ca006c02f840b076e116c1d983c706ca103c174839909fa136c1cf901d0601017e4e4816300be1c720b1c26500be040a031c13700c5017e02f801b032e099481581ca81ab13946dc405f832e058c131830f05120fdc201805f04ca035202fc197061e058c00d82cf1c5e098c14483e100be0942144c26502e509466528c5f163e2fac0e0c4530c7d017e00d82cf032e38bc2db805f04c60a2413281c082c7017c00d82cf032e38bc14882510b6e098c14b83b7088e0994757843505d20d1c14c8c8d18be2fac065816285330a64064891e8533308c5fe80cf02c50a5e0cb801b059e38bc13182910b6e017c14483e104ca0fd40e0c17d04ee125c38584ba80bf0c3c144801b059e065c717869504ca0a5c131817307c20fd414781c109e2017a0e0c2cf1c5e0a3c02f82cb08e9017e13b80b300be33a43848f5d012502ce3448dd880bf017c0e080b2852f006c25c826504c60a5c14c83b301373abc21a809a8533097400d82e304831b7c12042978036098c4e383f708ce0a3412e81b9035e14f2144c4650496065a128c26313bd092e132871e847b114c27f4197832e03dc00d422f84ce196a0e0cb1f16b611dc5aa4197860208bc00d9037018a065c59a8c6b0086196c14482671a121a343658c0e832f006c16782d509ce076414481970382326c1338dd300861b2c619422f88ca1d22115c1291ba5085e80d84a105dd07a6028804d19ad071e0298fdc833b006c02d836b08c63fda0c3c5d31db5056e75c83ca8127024c6e9412989ce342208fc50b1ee1040e2f68d0c81f304ec68740759cae01d2074d033060103162f28cf0803703a400d8b170206031400d82d50cc2006c81c80c5023e03e41f28ba281f3119408f80c501f2168208fc26501d103e6074812901f2098c062801b12de099401f811f02b616940648cc5053218a4668415b83d2331208fccd3199619dc3658c08818b006c58b80e9018a040e2058e9d02060ecc131826508b2056a062c01b01f203140ee8bd3003640e407480f908ca098c062801b03ba25bc08f8c871646324c1998bf4823f006c0ee80f9018a11946c28d53045609dc6f240f9803603a427a840907e60ecc132845906ba1aac73689c4818b03a41ef801b207203a4232826305aa03e406286f7030e0d8433780cb000a047c0ce8bf2830f324455c8c7d052e061a062c0f901d204a42328263003625bc1328c8d202219e471086731d2209740ca906105260af4062412d84ca11d207cc149003607742328233008e04a40f580e904c62c5c4b7812d038e082407c88ed0ba61c920e3c265025a085c0e382771b11085e06781c7201e07a614c8724838f35142728d46825b033c02386770c1204d433d8149019e011c4c2812d169204dc615412980363d542a481c702510726174845d045d00fe01f8049164d04a623183a71dce04a417289e8838f006c231851503ba3b9c496857b00c9006e00d8db901d2006c13281c8831b097410b4187833a0ae2074c65f01d207a40c3829f038e063458b823d03d22334635423d9cc631e20c6c1dd05aa092c11e8cbd0c8a011c0c6424b86ce0f743d38cbe847b0b3c11e84f50616196211eccbf0f9233ea0e3c1e901d2077468480e903ba2c5c0f48187053e071c11e80210afe07ac0be82cf0416174c635840b1d3a0944081823300163e3c476831f049625d4174808d07421f1a11ec299197a011c11e80cf02920f8430683b70c9a111c09941c783d203a40c3802103ba34ec14f8b171982071c63d840b1d3a040c1d984b91f1e0c7c12582e905fe3d320e3c047038d0a7e0f48b17053e2724686429f81d2061c01081e91a1e0a7c14c8c6b12de1114348868c853f0774684429984ee082c2e98e51093219b41f08455076e081622385b0830f07a467280e903d2061c32c41eba036417c2e641e981d207a416784e7073a375c285906883d307ac0f480e903ba0814273813b0bf2031c6a78e9d04a2174c10584471b02091466d4251a07203a2102c1eb01d2077407584e7018e07646a7826704ee1c6c6198017201e336a0f5c0e9030e0e720f4c0e91dce3d541fb840305ca104437d41cb9b7207262728dbe81d3006c0748d00838f033c13b900c831b081407c41878a1611b209dc4e71bb103e606786f481d3006c25440e78a2a11b203fcb4d002a340202fc01300731ab4619401b861e00e403f82650036098c0b983f7080612e402f80d581aa071c10d8e471df611d206ac4cd1efe025623483b48073))) (q (ReplayFast.packedGroup 6 0x1b0c33d84e71c56171c10081d71c8a2dba0ddccd701a606ec7038c4908a2039c5b381d180aa38ba0ddc0d31b8611443758666821707a40dd8539011205f40e88687089e034c00882e70ac60c24342835105ae18540858cb083a3113c06983eb12021aec1a886c3026a19ec22a84ed09d608441868e2b0b8e16bc09885d503aa074423d820c8423170462c41bb83d2335c2f18dc101a60a7c1f58af304f237fa093cef306b903a6168830a81cf075c12940af96b2075c2e34099808623aa047c31d0a5901e624483b480430a040dd81fd04de095c22b40018042006c298800119fd0086681802105220084298808f059e084429c8079175228843688fc680f334041a58cb30a62023c4b78f53042200841678d0f08a21a0c27a8d0d0a0201e438b4021804214c405780e9024d00866788099004208fc68080e717510266298808f059e02bc11f80211a02341404c8e2f1f8d08fe67280e98a62023c07480ae81cf0d542f58356804314c4057802119ca14c404780e7015d084605780f7011d02be6818cf106c608440478d0f047e339429c8207015e0d54474423f99ca081c11f868d12de340211fc2bf196502be5bc80cd040e11045cb84511c3a091433f85d104f6194436380af0262282c5c180dd0f9108461b1808f042233c418786190a72343c11f84f51fae185c70e8ce4847f08fc672421186c633c40478211068613d46728d01023e0d2c3e4853486873394687837d197e1c843e44211811e0d0c27a821106ee31ba1a1cce51a1e0d0c659823f847e34321bec3ef08ed0dde08f864a86c7119404742a39dd20804151434b92de1a3211ac4f91dd20aa411a4317944a40ac6908cf51a3e14e430c85d302bf09141008ee88273013c22680cd040e387412288e906ee19fc2ec85d70696194436381310266282c09c80dd07761f240af416189f2058412b8d288487113c31f40e5803633fa047c06919fd01e659a8fc1175101a6684800180560a4418b835d0a72343c73083e10b2e0d7403c8001062e0d8c03482430a72343c1be808f1cc20e6424880e517510e6663383f119dd0df650d869701ca1c8a121c35d00f20d8c18b8069081a343c58b853908a639841f0837d0a8e147c2ad82431a190df650d869704861c82034c0010b720df468785391cc20f841db806918d60fc4686437d9a1e2c5c1cc8538862f0d7401582d30c8e340203cc02b05220d7403c836306fa14e40278317019e032c5f2808f09210df603c835d081a14e41be8d0e873304241c3c3e11cc10df603386b30e2a114c2808d0c86c700ac02c84b906b901e616a807900ad0d8615d836280f30df403c8d0100560b541b083811966011c327407986fa34041ae802b07ba0b34223807906fe289465983870732140438b8613019e31aa1cccbb30cd231e21c3cbb50cd231ea1bfc18b1f8a083a1bed02b1a010dae169869486cf114c110431786a20c3c2c6831686cb16347814363858625a21b0c6410fd62c921aecd090056340c1b08d0106a20a4468789e5089a31ac29c8e6106ba0b9a1b0d03900550d764e9871286b7034c29c434388a232ca093c12719d50c5e18a886b06a22eaa162c2c506ae1aa42af402b9a1200ac6784129878e3dda015c02b025214e46358fbb17510bfe2e28670825300ac09482fe825704ac1bb4129962e0a5c5d4402b82520bfc015831705a638bc512853900a20d446358b351a1a033c68c83f10b1e1a8c2ae806d8cf601b40e1431799ca0c5c29c43379c5e1112015c12905fe00ac02882d30016014c346808f0cb500ae094835105fe1034686802b0a720c5c1918ce51a1e06ac199c51d0cb50c8e2e9845306b500ae0288ac7005614e40658c0f011e18ca18fc3b51df20eda14bc31f021104a617f8d01025231ac8158ba904120c8c14b8ce4864740ac5d48359144a3434659827106d904a617f840d1a1a04a43188ee717520c7e1f083c28253343c15c81288057158c314861519ca341417d827906c20f840158ba885ff34246818cf105fe0c7c29c838719c90c7e1a88a25063314e44808d0c85ff340417f8cf0862b0d644354305889a211a17fd02b17520c140108ce5144a0bfc1e1410b87c200ae0848107029e042c0158195136e0a0c0dc41918a520642182c2d51a1e2ea41ac8209060a289402b430585fe23ec68642ff9a060fac68641f5889e0e6a037c44f01a601440068929142a07d4326867f00dd0bbe69384e51a450bae1ac82090b110ba61ac820911f50b9602d83191fed0b8e0068278857f3d4c18a42b986b22102152c3591dfd0a26020829e823b010415240c180260ea204bc2230181015e67f80971a02339414486351a0a015c25b8d0d07d61964288868f181e016c19b80cd1d8e1a3459a82b9000e010c6784057896e34341f586590a22303c06682b919e20124162861f0c263b1c02b811c85730084687854319662cd4228863e853f11442a542899a0a3394681812919660a24678861f0cb6099c60785bd12de2cd2144c3dd088e1cec32d8543166a18fc1338c0e82530b443718ba8812f3404682812919fe33941688289053e06f43718096853f40e4678409799e21a3c10383590092199430f83e107da18b404b83e318d50a266808cff1a0633948158d0900420b4414f8cb91a662eb41ac828918e6233427d8d3110821a0c67b42898416) (q (ReplayFast.packedGroup 6 0x64c04c906f0d4611542f280fd07ba328c65284470a01017e231892d0a2a0a44773806502aa323201eca2500be00f40c980990a72033c1f083f1076e111c6f28149049a3702067c19300be14e401e80cf02be36f46f381c988a638d20afc193007a14e40678de5032600f402f8539019e02646de83530cba3b240ea40cf86b20824138906e80bf00f40c9809900be0fc46708de507e207ac4ec405f962e017c0af8cdd019e03e44b78b5482bf0d64104906f0d4618f41538ce105d2338a02fc0eb0036118c49689bb0a2a3b9c0e480650b9e0c8402f8527053a0f0c6f28cdd1ba62d546f181490b3a075c46f403d944a026400d8205046e00f40c98b170a7236240a482d30522057c1f083b7088e19a400a820f06a61c4a0afc14901d6006c169815f002a37b4107835308a624145118906841f1b445b3415f819e057a102c03d1b1202641ee844719c219a40f5c015061500f60c9809900360fc401e830f06a6197411b86a51cfa07540f583f101d6006c58b853902920d3448589050b02288c48483b50af212120eac01b046e0fc4075828d0e3214e42fd8149069a242c48285811d76242201ec4eb0952064c1f88099007a0fc400d81d5073a081466e8d8507ba0e04223823b16a908161b685d30d46179422a820507b907566f08ce31b16379c1c08047019e036c18a403d87aa0a4401e827b199a361406783148393006c231892d13761454773831f0b9e10cc26084c5091504ae104804b039204ac37a41c986aa08244ff4155890e05542bd8f8c832702bc04c4151803610ba07ec517041e03f4140818a81fb0174145820f0622062a04cc143068a289411a81930392004404c84a906a603f40018cb50a72282436e872115ce0c3465140fd83ea14e204cc2990392064c11a8291064607540a88539042e026475880fc82a3328c64f8c97191a0a7c0a8849083ab08d414881930a7203ac0ea81f505d635f20e4c235032608fc65a8539062e011c2a586b71b8207246f6423f847e0a66279886c847f0a4414c832306863c0c18a8dbc8327050c1a28193047e25bc1ff427b92de077a11fc23f09e609ea192c0d3019a2ff213dc2d105c108fe11a823f04f60d2c19783248697034c2a0434381a603446668cdd050e317a197c3eb0bd908fe27385ed047e336a192c31504550c8e1f585c31b123794143c20906b227fc4e983c2841f083c1418286862f034c7d8430d87c2195a185c96f16b10bbe06885a6846b08d407a42e5808e11444084235859e08d427982e185960e7211ac0f5046a13e41678e8f07390b5e21d8068857f39ec1f5834703c10a7e1fe86a302ee27b421684a6853301240258d7c84f701240238ccc84f30d4c025836484df0bec6dc4251a02a236a122c35904120b840c7423f80ba145c06983eb0841087616884f3065d085e1a986dc83ab36f46e481f5193d07261a988fc82bf3ec435480470cba0c5470141518a120d5410480490892073c0c78f570cf20ca4378838b203900060008c168217005458f40f9802a08fa06dc01516b5015607a8054815f006c07a40558002345a00ec055015e1424236801c815f196400e80550b5603e2045c0b91f310076045810b003a015436b80af02860bba045c1d5003b087407a8055003a08740ec86d7015e0e7200ec21d00aa042c00e8a250116036c04583eb09da139c0868e1106a21b7429c408b851a147413381ab004226da00ec05503b2016c284851d003a022c19283d71f3a10fc08382df136d042e1ce821c815f143c28e85c90aca1a7a04cc01115b9022e00e83d107a60a6423082e480cf0004684405580aa050c6818055944a057c02a903709f23bcc815853900ce32d4045810b1fae185c2f280d3015e072404c8b54821735f46e08dbd04de2d32045c25309f2370c6c58b5b1fae075c30b81c280cf0154815846b02be14e481b8253144a13e4779821700ce34346788d0f02a23422033c05520563bcc0af83171a390156085902b043a14e47798a25011603d40af8a2500aa09140f48e2f00cd09161288d7c80cf099c033408b9b6a370c6f390231bd9019e512808b048a09e40338b7284f30914099835e8117022c22880d30dd6189210ecef3043909be04c8e950a01094e02785dc84a336142a98d88848b005404c81270cfd08fe0218e6f013108761ae8cfe842327945aa420d889a19520eac14306ba344a0c9c4f701d20e72085c10b02bf016410e818b1462136c14083d882a3114c2e9832320320d1c29b82011d9e26cc1ba8a168217042c0a8810b1de607548158539032611bc51284f9054631246238c4b0ba611440af4193821640ac0ea85e5002e14e40698ef309f207a40c9844f04a1064e6e18451144a13e47748193040208544b48e2b0cfa13b438a8e050a0238020eac10b1de613e40008d3b182e40ac68e844d0a723f5c32984ff206e2cea0ddc66319e5042e2bb8a250215049e0278f148217042c6bf902b021614e409381791de6373c22981bb03aa04cc62880e716d907566278b6b01cf032c07341bb9c5e1fa4149413386a20c8a085d02b0216049c29c8ef31afa1bfc48083510949042e779902b024e07a408581bb0a72113c06981d5041a019c62b80e703a22dca033c44f01a60d4403389e51476139c35983e10c9a04cc1f18cae841b139c70a41d587d6240435d834706a2) (ReplayFast.packedGroup 6 0x37ac5ab8c39009a032c1b38dbe8133008c148826304f6008c169869500f2098c06580df0132013406a40df8ade0c3c0b983e101be3c0c07940df8cee072429d4099969a0b34274900716a501361c483dc8047008c013c2650dcd008e132802319be10ac011c2650036008c6d8822b0047008c02680df04c601e4132829716ae30e415180470d5218dc01383e105ba0d1c04c8dbf08c61bec72382a68133098c03c8265052e30e45ab804105e2037c04c810e81bf098c03c82651bd62d5c61c85bd0c7e187c2298bd5205636fa026c02301be0384026826504c603bc06a84631dce0a9c1f08e470df60d1c43580cb04f503be13180ef04f5055e0dc831d20a103be04c80ef00820bc4087c26504ba090407940ef80f21c32070c26300f2032206fc26304f601e438682650b7a037c815861f01e5037e06a80470c9a08f405940c989ca1c9a011c023199a008c00d8d7b004601e413180de8083010406580470192123a06fc9df167e09346118ad51b02032c02382e3019318dc1f080268047008c064407784ca337a011c023003601c66d5826503e5008e011807904c6277c031807104ca30e2038c04d0196183431b8071004e0f8417182651ba901c603c826516ad018e1328ae48047008c131827a8047018c0b8804d00f2098c4ef80cb054618a430686a90c6e1c3409b802707c20b6c17180231ba5009e09b80cb07660ee4070402385a60bec10e8f6105f6375c5358a6705ea0be430686370c12189c30986710ade187c07986311b72163c1a780df021e009c0118185030601c403982750406076c195807680c701e41318063199a277c59f8c23008e032c09b863701de0382031c06301930994147406380c6098c13280cb0071018e132828f04ca098c01c807904ca013413189df0c1a18dc0ab8063027e03220abcb571c9e03be1dc85450c7d032603c826313be0134132860d0c6e13945a881371c9e0ee42b98575076a0ecc75b8f6b090a231a031c07904c6032459f824d199a308c56a80631919032603c8263003603241768b4b19aa325456d80631859032603c82650192013402181568193098c07785bf019103be096807904c6277c16985630c52185424980ef17fa2b0462f8cdd1fa6140c7b08dd681df01e413189df0c52099416983f504c6277c0778f61058a1c7413b81a681df30dc571806316a903265fe80c918bd021e154829e80f325bc0b3826504c603bc0968f6703ee06bc0d881b900f20a341698e2f162e05cc152840707f600b419c808681df059c13282d304c6097420681f102e604b41fc840503ee3d8419c829f00f2095404384db01de3b420f8c25d051a0a7a0b3c1f104ca098c0be812d1ece07dc2848d2504ae17dc295833b02ce0a9a162cc3315562fac31c8c3a834f03240d38e590ce2369203ccf5100f10a960aa801b144605ca0aac3b51f02055212ac17300360aec1528a23053a0fe412a42a585760ed47c08433054a0552153cd65076d022e029808a854b0a7412ac5a9139d07c6132826302fa04b47b381f71a4a095415283b50766128c2348f5103e10a960b984891f1a07c67238086811706e40f8808a8547032c7a1429f837207c4828429d89de17a4776429796ae004c61c428784c600e213dc4e5186509361268b3e84e31134263425380862ca2126c0411999091631b8e4e847f0d4c1aa8dae847711fc177423589ca3762115c01b043f13946d5403f807e01240218b08843b13a46e8421b863a05ea0adc15b1b89085e2778eea81e3081c1a880f0841f08b40a780a0840b139457b41eb89ca2c020eac4e515d9064e0c98b331ae106de70584e51c19068e6f884e51bdd064e2268e18831f094c2db8cd680bf1134720403f807e017a0afc4cf1a09055600d831e81b7036c68740b5894e02d208ec2bb0c5d011e065811c807f011c01f412b899a086a048c4e308e500f60b7803c803b0074032404b9752012c67f80910c66099c033409189e20b3c165865880970244681812b02aa012c1a98318809702443198155009601a431985e102be111c4f3865882bf38d41f085228097012c1ad8353061e057c686404b8096343c1a9844d06ae33c2025c35b1a1e01a4277804b06a628ec1f086590b3612f413085e90012025a0afc6191411055616a806500ad033e16984bc8123006c67f8065019e006c02b82d319e214e43198091181e032c3688fc704f104ae0328ce4819f019400d8cff0036015c672809986a60b12032c065007a02640728d02813300f403282d71a050196512803d175200f4686803d0132019429c90271a01019604c806509e600f429c821f1a0233fc1518cf081330874032c363007b00f41a2405f879e2e6201ec099007a13cc16982e0807b28940c980650a72017c01e822b050e13ac27380cf002205dc1e181b7031e0914213838d05fa19e434986f10e0217c415240cf8256325a032c05f013200f40c98065019e08aa07eccdd019630da067cb17052e329415c8ca280cb3b9c1f083c30455017e1158099032600f458b805f0a7201940678c8d0212362c1c38d7c819f02640c9803d162e017c29c80470bf204041bf828b035a3d342dc84a880cb068c0238291191a21b408484db1afa16e40aa83b100c9017e01e8099162e017c1f081090bf1017e04c803d162e017c01e80cf193e03f46c240cf807a)))) (q (q (ReplayFast.packedGroup 6 0x1bd2058c007002e09b4277801f000e0fb40588c3d04ce17d2058c051078a0d1c0f085388157001c1b4826d00a20834047c01f0275022600f81bd0112155c0478099822e139c5a88c33019a03e2047c1bd003e155c14184ef00de099c03c4089803e17e41ff806c80ef03441f689bd0caa03ec2268ae880db0144068865501f211345ad4057816e023a015c013000e05f402b806d0082001c6818cff1a1a0fac0de802b1a0201dc68786e91a0e0a3429c86990652196c1b0832711b501de0038e2f1c621374039c2bf0a7101b602b801300ee001c59a8d0319fe34341f58d010086001c29c80d3089e1a6470d806d0d09016e0688007089a08ec177843d03f60654360844505e2124c50e881a80af001c00981bd0056016c25b8053000e06f401584ef1a0633fc680805700e602dc044808f0bc2148c2ca8401050a06e410c85df02260c0c7e7408f85260226116829480e7001c6808051037a00ac2778cff00e60a3428785e1011214e419a8f7505cd01ce0298007037a00ac2778d0f0aae1134141806f04ce038c1bc80b9053a06e2037c1251d6a10042cc405789de001c6818c6b07da015c718806f1a1e196c2c9828d016e014c13088d105923e62037c051078a0d1c0f08cb280af0fb40688051000e2b1c03780731a1e0a3404489bd00ae03ea039c007158e11340fd89f71a0901be003807300dd02262f0850f158e014c27786bf04be06e410c85df0ab23e441a38d0506520bec2d64073800e2b1c22681fb05f6341202dc007037a00ac2778cff0026340c59a80771a02016c0398089011e178429c859504860a146078267042d023e0038b35037a343c2ab8117181e070465940898012001c63580891a1e0a34047868d061232ca047c25f037202ec2ed408987da034459a8043089a3bbc0b6865500db01b43614073800e340c6808b35037a00ac037844d10123d84683406f8c06343a02dc007158e2cd4680806f1965015e2b5817f0de90136227854a8027004c03c4005800e1afc0be819f009a001407e404d8c52031a009c05b05a638bc0098267000e14e400f84e716a236e461981c11bb1004e003817d19fe004c020c30f00ad004e00382d304ce023c6878d051c5e001c6078539019634040288a33146e022459a868d00e6013402082a30b1e182400c8d0705ee0bcc35b834f0c4e004c1948250811f0b4c7178007181e340459a81c10a7101ce003868d166a303c56382fb008214e2017c02f00e602c40ff408b88a6039a02dc05b097101e6003865a80ef001c187817d00ad00ae0158cfe80e7001c5ab84ed1669017e003830080630d441038051006219e435781891f920c4a023c3530d521adc2c5865c807f013c02f40319c42389c16c853f0305008e0298e5c802704dc00980511c821924039844b03a612fa003c00704ca0a4403c896f0116098c01180310d9a33346118047167d00c601f826313be00c4131832513be01dc66e8b551bc602ac61b40779fe6094c7f54031804600c46bf403f81161b9c03c8077025a12dc1318007064a1424146825d063a06e42b2852b011e277c0ee80e90b6a02640b4854d0636030c12d8195070a00fc5be40998b66276c2aa408f83721594047407980f2022e09680b3000d01e637381e9013204b4064825d03ee3d9c06a800704c605f469282bd04ae022c2fb832900f2037c06e40998132008c6bf409981aa07a4011826313ba0262048c091186d00c601182631b9200c461840c98dce03240c7826313be035403c40c981aa063c13189df0133008c13180c90072032c66c407980f2026206ac6e701aa04b47b3819504ba098c0be8d25057a022c23880f281bf1c0c19e82c71ef903761398adc81ab001c0968509051a09740dc831d0aca05ec295808f04920d042d9855480f3033403c40c98c5206da059c25d051a055a055c3bf008d017e06586090d62078a003c265000e11d402f825d0516055a02fc475000e05f40f6400784ca1b9c003896f04ca017a01fc0cd17ae2a845e5803f1a560e3a02fc28700be001c81580cd04c603cc37680c9052d0266314809281232b8c6f18daf0756379203cc0d30b49017e13280768063106c66c4007804e09940e58099000e01dc143805f1bd61134066803100a2184c34280ab00f100c602f8deb089a29dc066802300a2098c1ed8dd508d6337c09c8de309e21b847eb80910ca63d9c098803101b2037442b405f80be02cc1df80cd095d017e11a800f04e21394361867b0d62017c1948e7701a901e61f08de3147e1bb45ea400780ee02640e5828700a2018406680791b6229dc5398deb089a037c1de83bb01c216440038609069e0d2435b860500be1a74290833081c311340078ae504c611d47b381f7032a071c079835305fe04f206fc0cd00a22da430384af068e0d4c361800f17aa19ec3588ae51c8a017c10083291f4901e610f83bf019a01e40078235077e0334028827116d2139436183530d62017c19480d588ea2f4451e8ae08133008c03b809904c6275c5a68c2f1b7e004c06680070d9232d4263409984c600e40288263019a026414b8deb16ae182409a823d19bd026613180cd077e032403cc4e5095e376203bc02302b501d627284e315f901360658074808f09140234023804601dc2158023803601c401182910132008c03c82d304c61a54132829717aa) (q (ReplayFast.packedGroup 6 0x14e01682d3059e02740298023000e0b4c02e802d006a137c26484dd010e15640404053805a00d478d8108806b02dc0a7810900a610e4080402d801200b405b8035041e016e14f8022806b00b405b8023001200d4050814f053d00d616882cf005a00d47d684df00461324169805d010a04241b9805b022100d605b80230012391405182af053d00b626f80230992001c169805d0102008c016829f059e137c16884dd0bd2166c2ac855102460e52016c09f0046001c169805d1772137c16884dd053e0af415882af0b3602f401a8cc70a9e1dd43a7808d0e7202fc0168f67056d02f616982d108d5027e043809f0bc20b3c26f82d109ba044c2ac837b0246148a04fc023000e0b4c02e84df09920202043c0870045027604e810902361b6a04ec2b30201020e167800905a20dec24e84cd072e0e440414035859e0024168841304fa0dec2668397072200d4041c083022e0502042c2cf00120b44157809d013e12cc7b4808506f5029605b80091c8a02842598fcc8117022c6ad83551ac1022e1ac83531acd020611982cf05a208dc5dc8d4b020a08fc3ad405385a60b3c00480a3021212ac20b402585a60b3c00484dd016e02840ac814c8047022c0298025000a14e404080bd004602941698d8b178a35fc30d8c8c8047002406782df057a3ecc50c82c1004502f60458081004a001416781ba8103002426f828b037202f40f38f990102073407190568117032413081d90095014e02980c90115014e0298025000a33c401280c3800a1792029c00909be0a2c0dc80bd03ce3e640e6811720ad009616882d300ba352c29c802500960b4c02e8bb900a6030c06982cf089e35241a9822114361c4c0a3837280a72ee41698d4d05a20b3c63f8d4b03ea3522012c0cf057a02dc004802503fa014c16f85610046195c0c08ea2804b0b0c16780091f6640ec0118443004a39141c98302804702dc01180e31f31033e05b80090192219414a81b881930a0c1408fb281870b4c0cb805d89ba017205dc27f0c86045415a81a081730d4430040b3805602a45dc40b184ca0192055c25d0a3102a61ef8064814b001c00f804a813309740d2821a812f09740f2842480e701cc69f408f809218846a0408b857604640838ef70201022612f81b280ef00741b5806480db40ac032406b851a063202ecfef00390116003853880830a2c04b400380da13c402084e7008a000c6c04045808201b40a180450952007c2738dd909e2001c2bb84ef02060fac180805d0a862f440af82e519b5011600f84e71bb213c4003857709de040c18083a3089a2f4400185e50b9607bc5a8815f008a152c66d404189e201b40038d03008201ac148800319e101ae0038d0109e215dc277810307d6012c1808d0f089a001467885cb0a7207bc069804f166a1aec30586850d8601ac800404180da001c27884f3008101ce0038cf3003e364a036c06d09e601be132874880bb089402e837102d202a4517406d89e6196c003871e80bb01743d8837102d208942e585bb0aaa02942928d3680cf0124712405b87223afa02bc4dd05760abc1588f8901463bb42cd859f0335014e1278f988077139c6af4013896e00ec08682610026290a01dc03b000e14e400f84bd0012014c1b782131382290a029c3a7027e11ac3778c2f196a00c201dc4b7019e05e2018c1370e8d004e1118e8a800b004c018803b000a161c1a2403b800640dc018801300a613b401d8015000b139c003865b17a2099c002814480772c242c3803a80a7000c00984e716a20b3c37180070cb6099c2738db9000e007c6ec8c33011614e201dcb0916ae051413380cd163100c6001819d0027004c03c8267000e019a009c003000e1b4a001c0030056001c009804a805f0c9430e8cd88027004c273800719b6196c0658267186500ae003865e8027161c0a240038026000c01540118212053c1494003800603d2002c0cd1865000e81584a90286007c00281bd02fa014401780110076000c0298031016e37946f383eb070611342e08347186e39140518117055e08c41248fb28007007c0018ded1bce2d6c1f581d7127224c470f400380a21134001805b16b237940eb80f08077023c003803b1c5e38c426e84e700e6375a01dc44d00a2000c2f6854b0a81000e0288003002a2d641f583af0d8619ec0bb81c2802300140a1801f007600446f68de709ae2ba2008c051089a01b40cc80110326015c6f2406d95ce154c571405b889a154c02bc54b19b900ee0a18005003e04ec197844d000e007c01d805106961a1201dc0110d6a0cdc57384dd09be0afc2b6402f8286001420e85c300a2007c017803b1c5e11ac3bf844d1bda329413b80b100ad00ee028801f007617e402bccb50ca900ee00f800701b60054085805b16b100be028801f005e00ec003826c8077195403b844d04ee37b2017c01f000e004415086b515ce05d411d40058952050c02b8005005e00c4063402f800e00bc063803b0a7100be00f800700221ad41828ae2800b014400f81bd00da155c04c802f04ce0012036c007003e01bc0368c9f060a3292037c0db002a084408540578286007c0de800709de022405585570506015c117806e80af014c02b40b1803e05dc0ba883f030a08043388e450d4e38ec1a38fa71ffe113465240ab80a2001c0558e31016209b406888e31f52) (ReplayFast.packedGroup 6 0x1c2bb400b803e00540058011003a1c3a00ac00b0496007c00d801504ca075200dc01f2056006c00a826502c5006e00f8015003609940f5401b8022002c03b801b003e00541f58023204624041a384e504ca01d456c8aff00d6141c00181e11605008e00a826509a9007e57080150016353a00dc0110016006c5678af50022007413280110409006e0088d4d002b004400e825d0352023c0c5400b802200140058d7f001640ac008801b15be00440118b4f002a0cb46e380891862004414880070a7232d431f40158022001c6818023169e00541488dcf0a7200fc61880890851006e008800702f2346a005c0072056002c00d8da715ba02040118061169a0a2466b401ba056002c00d801f00220fac0038291004a011422790231cb6386c01883470d86115405a80030a2608943454031800e01340458ae8804b001c037865a803f40ac005801b000e33fc05684ed00de36c200dc0050036008c56a401b800a001c0be8031003616ac00f807319ea0134022401b800a00c4003817d003600946ce8b43051214e200dc0050062001c00d81ba8063001c0ef401b800a05f4026801a80170014003902b0066002c02c87048017002c01180351b82004401b8291000e2d6461d8ded089a14e409f846b006100de00380050e0900d60028d89000e343404485f28067001c3438aca805b004400e84e500c5008600882630039006e0228cc28023006c008812c80370c04008c03d144a00d4132805b0a72015c02a8037006600840088b4d16b604cc5ac4011806e00d4023803d0c4600cc13280690086016c29c805700aa1a34008802d0b7e06d42544011806a00f402d80b10c462894008801a80b700f401a902b0161015e01a803d0c4600cc132809680ab00f401a816b0161011e1338034807b00d41328037000a1d2201ac035144a00f201ac035007a02ac32d4035808e015401b80050e3e016c0508021006a0a4c1318f6d00ad016e010803500b63e3c1418293023a049202dc021006a155a023c055007a016c02381ca80b7188c049404782d600dc01980b3008e082430b81c480ab015481582d3006e001401980210166353c0df80931bb20ae46eb40558a1600dc002803300420b4c27284e10e3e13cc6f1902b0e3a37ac15c80b2807b00dc002871e8037008c0558021006a006c0d5886d03f2281c2fe806d00f500460118021006a02ac43681ab002207e42038a0700ae15ec0958094806f00dc01a803d0c4634f201ec03d006a1b6201ec033007a020c034403d806a09946c34037806e001c0be803509ce01fa01bc0351b0100ce019800700f900b60328021006a00b401b403380b600f4311802100aa09940fb8033011900b65128021006a006c043801102520d8401682ab0525015602d806502d600f602d801b007a0994133808500a900f601a803d09a6028c03289b703f1028e01a84d304ba0c74154818a807b00f41878056811b023443640a180420a92046c4db140e052c295405790da13cc010803309b6281c768852f0ace391c19f403d80ae00f400d81511a2209940d1403d803600f4815804b162e0974131808d01560284043810907f600b2050c01b0096098c05880a902aa111c0508039025e1a02050c01b192900f6815803c8043008404e8021013f001c125409d851a0262010c09d003e00843a4409d804200d403f4021851a02740d6822f0041027603289b70665025e0638068811f085411381b8811b13dc074408b8046036a042c2650109021e30784070211021614c8749053200d4061807e805300a46194083806a1792040cd01003e370a03fcce5000a33c203ec035003600140dd4035806a0dac059403580fe07640408077000e00d429c807d00fe005c06582788103099c2f7807f80ee001c1b5804a806b40e401a407d815e01dc00380e4806b00d403b407980f201da02fc05f00ed00066198077000e139c000407b8766288c1da407780ee025c027407780ee013a037c2610365013e037871e809b013c0264061800e01fa02ec01d19cd016e00d8d4880af006c66a405381ee012a01ac007095900ce2fe8f6b076900b6821841e804b352c0028d8c804738bc030801905a2137c169805d004605bc00384c9004a06c414182691dfa09ac7d98033039e01ec03e83db20920a145dc87450e861dbc3a8877d011e11e421880bb01ae036472c8d3c804b008c00382d300ba0b3c26f82d109ba00b402d8025083a029c01a8bb900a605741578057046e12cc0424057859e137c16884dd0ee61564045405385a601740118007005a31fc01a8bb9059e009420e80a70e9a0524662403580b60aa401680a4804b00b401a8025006a02dc02d802d0012015a01ac0870046098c011800705a601745dc805b005a31fc16782d1006a014c04185e9046e0202041cbb9059e137c16884dd010608dc042c49f06f5020e16784df05a213742ac808181161d6a029c4c302421cf4155874b01da1d5a01ac2cf05a60174011800709be13240168bb91a7a016c26e8209055a16542cd84370832048c6a9402d80460a7c01684df0046132400382d300ba0b3c16884dd00320a6c01a8bb900a6054c15782b30102020c2ac808b0eb61dec3b087731a7a16141048d7881032ee407582d3059e137c16884dd1e3603fc3d78559084610dc04587770ef61d843a0858104b1))) (q (q (ReplayFast.packedGroup 4 0x139401486b91f0a002a009c013007213941df8cdb1bb20fa45a84013802e14242368012802f02ac4ef40138002004400a802f00a2004c5fe8cdb19c202ac1d5802c80271424236800b8002113c0288015044202a438e80390756002a004c09f000f0044002801d19c9001600280018022006c03b80070002002407b804b00060b3c17040098022006c03b80070136006c03b80070002014c004802700de0e72004c001059e006c00484f5003601dc003804b0bda006c03b8291000e012c27380c7068a336c6ec85d30416114412390390951002603b80071d1e0c02000c01b00ee001c012804b068a008c00d8077000e12b400880010046006c03b8291196a007c0188007004a012c00a83531cb617b2000c0110062008c00d80270002007c0698077052232d40038025009600541308013005608842758017097a00240208267186900ae01580768003008c0188027004a006c03b80150522001c0008bd9179a2f4c133801f064a1a5c05c4001804e006c03b8007004a012c019801704ce0002019c0150062008c00d8077000e0094025801f0a6612a2018c011004a006c03b80070286012a012c01b004a01bc013c0790035009602f801a804740e400d401f8036011403b401b804e031200ac015002201c400d801d0075006e008805c802b) (ReplayFast.packedGroup 3 0xe00880030452026200dc01505f6006c61983ab1ba90036000800d205607a2006c1d100260054007902b04de2d340068239192e007c2b1848f0c2a0f841f581911b81007e1318011005d006e00a82fb144a375a00bc007001202ac00080070012002c0098015001e2b744b78a99008628941328ae715ca03041318aaa8027003c00980cd04ca008401c4013800213e41328021039625bc28581dd023e3d5400b81610152024c33580668017001c005800f802209940ad400b800e0024512826304ca002c6f48cdf187202746f58099001e02ac572400f801e049c38b8165030e024a005c011002610ac0fb8803005e)) (q (ReplayFast.packedGroup 1 0x2c00b826304ca0004001800d0152012400c8013001e21b427b80910002082427b8019060e012400a825d0132006c2d182a912d6258c38e85830785) (ReplayFast.packedGroup 0 0x2804f0002004400e400182de001c0968009000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22806 : (runProg 6 (evenMask 217) (s22806,get4 s22806 0) p22806).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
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
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6545 := (m.poolC false [33, 51] [15] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [63] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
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
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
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
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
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
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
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
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h3 h34 h50 h66 h67 h73 h77 h89 h91 h98 h116 h121
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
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
  have u90 := (R (R (R u89 (R (R Z1304 u73 73) u81 81) 89) u91 91) u121 121)
  have u93 := (R (R (R u89 (R (R Z1306 u73 73) u81 81) 89) u91 91) u121 121)
  have u26 := (R u90 Z1307 90)
  have u29 := (R u93 Z1466 93)
  have u94 := (R u96 (R u93 (R u90 Z1546 90) 93) 96)
  have good : Claims4 f s22806 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4921,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1148,(R (R Z6194 u34 34) u98 98),Z1148,Z1148⟩,⟨Z2225,(R Z7197 u77 77),Z2225,Z2225⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7812,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z294 u66 66),Z5080,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u96 (R u90 Z1450 90) 96),Z6574,(R u96 (R u90 Z1450 90) 96),(R u96 (R u90 Z1450 90) 96)⟩,⟨(R u112 Z2377 112),Z7323,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3525⟩,⟨⟨(R (R (R Z559 u67 67) u73 73) u91 91),Z5274,(R (R (R Z559 u67 67) u73 73) u91 91),(R (R (R Z559 u67 67) u73 73) u91 91)⟩,⟨Z1853,Z6881,Z1853,Z1853⟩,⟨(R u50 Z2641 50),(R (R Z7523 u34 34) u98 98),(R u50 Z2641 50),(R u50 Z2641 50)⟩,Z3831⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5583,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z2028,(R Z7053 u77 77),Z2028,Z2028⟩,⟨Z3006,(R (R (R Z7646 u34 34) u98 98) u116 116),Z3006,Z3006⟩,Z4696⟩⟩,⟨⟨⟨Z158,Z4950,Z158,Z158⟩,⟨Z1188,Z6282,Z1188,Z1188⟩,⟨Z2241,(R Z7221 u116 116),Z2241,Z2241⟩,Z3339⟩,⟨⟨(R Z347 u67 67),(R Z5132 u91 91),(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1579 32),(R (R Z6738 u34 34) u98 98),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2411 48),(R (R Z7359 u34 34) u98 98),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3644⟩,⟨⟨Z614,Z5330,Z614,Z614⟩,⟨Z1918,(R Z6926 u116 116),Z1918,Z1918⟩,⟨Z2754,Z7545,Z2754,Z2754⟩,Z3876⟩,⟨⟨Z1010,Z5827,Z1010,Z1010⟩,⟨(R u112 Z2074 112),(R Z7078 u77 77),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3099 u116 116),(R Z7674 u116 116),(R Z3099 u116 116),(R Z3099 u116 116)⟩,Z4761⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5013,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1215 32),Z6398,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2285 112),(R Z7259 u116 116),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3432⟩,⟨⟨Z398,Z5181,Z398,Z398⟩,⟨(R u96 Z1647 96),(R (R (R Z6783 u34 34) u77 77) u98 98),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2472 112),(R Z7410 u77 77),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3699⟩,⟨⟨(R (R Z720 u77 77) u94 94),Z5390,(R (R Z720 u77 77) u94 94),(R (R Z720 u77 77) u94 94)⟩,⟨(R Z1973 u98 98),Z6973,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z2821,Z7570,Z2821,Z2821⟩,Z4092⟩,⟨⟨(R (R Z1065 u17 17) u53 53),Z5982,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨(R Z2158 u34 34),(R Z7101 u116 116),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z3163,(R (R Z7746 u34 34) u98 98),Z3163,Z3163⟩,Z4819⟩⟩,⟨⟨⟨Z247,Z5056,Z247,Z247⟩,⟨(R u90 (R u89 Z1337 89) 90),(R (R Z6537 u34 34) u98 98),(R u90 (R u89 Z1337 89) 90),(R u90 (R u89 Z1337 89) 90)⟩,⟨Z2335,(R (R Z7301 u77 77) u116 116),Z2335,Z2335⟩,Z3460⟩,⟨⟨(R Z484 u26 26),Z5220,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1797,(R (R (R Z6842 u34 34) u98 98) u116 116),Z1797,Z1797⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121),(R (R (R Z7451 u34 34) u77 77) u98 98),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121)⟩,Z3759⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5497,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z2007,Z7006,Z2007,Z2007⟩,⟨Z2865,Z7601,Z2865,Z2865⟩,(R Z4484 u91 91)⟩,⟨⟨Z1116,Z6106,Z1116,Z1116⟩,⟨Z2189,(R Z7158 u116 116),Z2189,Z2189⟩,⟨Z3248,(R (R Z7762 u34 34) u98 98),Z3248,Z3248⟩,Z4877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4928,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1164,Z6206,Z1164,Z1164⟩,⟨Z2229,(R Z7201 u77 77),Z2229,Z2229⟩,⟨Z3321,(R Z7818 u116 116),Z3321,Z3321⟩⟩,⟨⟨Z300,Z5087,Z300,Z300⟩,⟨(R u96 Z1458 96),(R Z6606 u116 116),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2387 112),Z7329,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3533⟩,⟨⟨(R (R (R Z564 u67 67) u73 73) u91 91),Z5289,(R (R (R Z564 u67 67) u73 73) u91 91),(R (R (R Z564 u67 67) u73 73) u91 91)⟩,⟨(R (R Z1868 u98 98) u116 116),(R (R Z6891 u34 34) u98 98),(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R u113 Z2712 113),(R (R Z7527 u34 34) u98 98),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3857⟩,⟨⟨Z969,(R Z5685 u91 91),Z969,Z969⟩,⟨(R u48 Z2039 48),(R (R Z7058 u34 34) u98 98),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7650 u34 34) u98 98),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4737⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4969,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1192,(R (R (R Z6310 u34 34) u77 77) u98 98),Z1192,Z1192⟩,⟨(R u48 Z2249 48),(R Z7232 u116 116),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3384⟩,⟨⟨(R Z352 u67 67),Z5150,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 (R u93 Z1600 93) 96),Z6751,(R u96 (R u93 Z1600 93) 96),(R u96 (R u93 Z1600 93) 96)⟩,⟨(R u112 Z2431 112),(R Z7377 u116 116),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3651⟩,⟨⟨Z622,(R Z5353 u91 91),Z622,Z622⟩,⟨Z1924,(R (R (R Z6936 u34 34) u77 77) u98 98),Z1924,Z1924⟩,⟨(R Z2781 u114 114),Z7550,(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z3880⟩,⟨⟨Z1018,Z5842,Z1018,Z1018⟩,⟨Z2084,(R (R Z7085 u34 34) u98 98),Z2084,Z2084⟩,⟨(R Z3104 u116 116),(R (R Z7734 u34 34) u98 98),(R Z3104 u116 116),(R Z3104 u116 116)⟩,Z4775⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5017,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u96 Z1232 96),(R (R Z6410 u34 34) u98 98),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2302,Z7270,Z2302,Z2302⟩,Z3441⟩,⟨⟨(R u1 Z408 1),Z5192,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u96 Z1655 96),Z6799,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2476 112),(R Z7416 u77 77),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3706⟩,⟨⟨Z735,Z5397,Z735,Z735⟩,⟨Z1978,Z6981,Z1978,Z1978⟩,⟨Z2830,(R (R Z7588 u34 34) u98 98),Z2830,Z2830⟩,Z4192⟩,⟨⟨(R u93 Z1076 93),Z6002,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2166,(R Z7112 u116 116),Z2166,Z2166⟩,⟨Z3189,(R (R Z7750 u34 34) u98 98),Z3189,Z3189⟩,(R Z4839 u91 91)⟩⟩,⟨⟨⟨Z263,(R Z5061 u91 91),Z263,Z263⟩,⟨(R u90 Z1347 90),(R (R (R Z6546 u34 34) u98 98) u116 116),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R Z2345 u77 77),Z7308,(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3498⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z5230,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R Z1813 u67 67),(R (R Z6847 u34 34) u98 98),(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u50 (R u49 Z2527 49) 50),Z7493,(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,Z3763⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z5531 u91 91),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z2015,Z7015,Z2015,Z2015⟩,⟨(R Z2887 u116 116),Z7611,(R Z2887 u116 116),(R Z2887 u116 116)⟩,Z4568⟩,⟨⟨Z1125,(R (R Z6132 u34 34) u98 98),Z1125,Z1125⟩,⟨Z2202,Z7176,Z2202,Z2202⟩,⟨Z3255,(R (R Z7766 u34 34) u98 98),Z3255,Z3255⟩,Z4888⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4932,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1177,Z6246,Z1177,Z1177⟩,⟨Z2233,Z7207,Z2233,Z2233⟩,⟨Z3325,(R Z7837 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z320,(R Z5103 u91 91),Z320,Z320⟩,⟨(R u93 (R u89 Z1510 89) 93),(R Z6630 u116 116),(R u93 (R u89 Z1510 89) 93),(R u93 (R u89 Z1510 89) 93)⟩,⟨Z2401,(R Z7337 u116 116),Z2401,Z2401⟩,Z3579⟩,⟨⟨Z588,Z5294,Z588,Z588⟩,⟨Z1873,Z6899,Z1873,Z1873⟩,⟨(R u113 Z2719 113),Z7531,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3868⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u91 91),(R Z5692 u91 91),(R (R (R Z986 u67 67) u81 81) u91 91),(R (R (R Z986 u67 67) u81 81) u91 91)⟩,⟨(R u112 Z2058 112),Z7064,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3033,Z7655,Z3033,Z3033⟩,Z4744⟩⟩,⟨⟨⟨Z187,Z4975,Z187,Z187⟩,⟨Z1196,Z6356,Z1196,Z1196⟩,⟨(R u48 Z2261 48),(R (R Z7250 u34 34) u98 98),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3397⟩,⟨⟨Z360,Z5156,Z360,Z360⟩,⟨(R u96 Z1607 96),Z6757,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2435 112),Z7393,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3665⟩,⟨⟨(R Z643 u29 29),(R Z5362 u91 91),(R Z643 u29 29),(R Z643 u29 29)⟩,⟨(R Z1950 u34 34),(R Z6943 u77 77),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2787,(R Z7555 u116 116),Z2787,Z2787⟩,Z3885⟩,⟨⟨Z1029,Z5862,Z1029,Z1029⟩,⟨Z2110,Z7092,Z2110,Z2110⟩,⟨(R (R (R Z3131 u29 29) u53 53) u57 57),(R (R Z7738 u34 34) u98 98),(R (R (R Z3131 u29 29) u53 53) u57 57),(R (R (R Z3131 u29 29) u53 53) u57 57)⟩,Z4785⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5034,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u96 Z1241 96),(R (R Z6454 u34 34) u98 98),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2314,Z7276,Z2314,Z2314⟩,Z3447⟩,⟨⟨(R u1 Z421 1),Z5199,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6812 u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2481 112),(R Z7432 u77 77),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3713⟩,⟨⟨Z768,Z5406,Z768,Z768⟩,⟨Z1989,(R (R (R Z6995 u34 34) u98 98) u116 116),Z1989,Z1989⟩,⟨Z2835,(R (R Z7592 u34 34) u98 98),Z2835,Z2835⟩,Z4288⟩,⟨⟨Z1096,Z6036,Z1096,Z1096⟩,⟨Z2178,(R (R (R Z7131 u34 34) u98 98) u116 116),Z2178,Z2178⟩,⟨Z3211,(R (R (R Z7754 u34 34) u98 98) u116 116),Z3211,Z3211⟩,Z4859⟩⟩,⟨⟨⟨Z268,Z5066,Z268,Z268⟩,⟨Z1368,(R (R Z6554 u34 34) u98 98),Z1368,Z1368⟩,⟨(R u48 Z2359 48),Z7313,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3505⟩,⟨⟨Z522,(R Z5250 u91 91),Z522,Z522⟩,⟨Z1818,Z6860,Z1818,Z1818⟩,⟨(R u113 Z2613 113),(R (R Z7502 u34 34) u98 98),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3820⟩,⟨⟨Z895,Z5563,Z895,Z895⟩,⟨Z2019,Z7031,Z2019,Z2019⟩,⟨Z2958,Z7617,Z2958,Z2958⟩,Z4624⟩,⟨⟨Z1133,Z6154,Z1133,Z1133⟩,⟨Z2209,Z7181,Z2209,Z2209⟩,⟨Z3262,Z7773,Z3262,Z3262⟩,Z4904⟩⟩⟩,⟨⟨⟨⟨Z141,Z4936,Z141,Z141⟩,⟨Z1184,Z6266,Z1184,Z1184⟩,⟨Z2237,Z7214,Z2237,Z2237⟩,Z3331⟩,⟨⟨Z328,Z5113,Z328,Z328⟩,⟨(R u32 Z1535 32),(R (R Z6721 u34 34) u98 98),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2407 48),(R (R Z7355 u34 34) u98 98),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3616⟩,⟨⟨Z599,Z5308,Z599,Z599⟩,⟨Z1899,(R (R Z6907 u34 34) u98 98),Z1899,Z1899⟩,⟨Z2734,Z7537,Z2734,Z2734⟩,Z3872⟩,⟨⟨Z992,Z5772,Z992,Z992⟩,⟨(R u112 Z2067 112),(R Z7070 u77 77),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z3049 u91 91) u121 121),Z7663,(R (R Z3049 u91 91) u121 121),(R (R Z3049 u91 91) u121 121)⟩,Z4752⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z4996 u91 91),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1201,(R (R Z6364 u34 34) u98 98),Z1201,Z1201⟩,⟨(R u112 Z2275 112),(R (R Z7254 u34 34) u98 98),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3424⟩,⟨⟨Z382,Z5172,Z382,Z382⟩,⟨(R u32 Z1642 32),Z6767,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2463 48),(R (R Z7405 u77 77) u116 116),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3671⟩,⟨⟨Z678,Z5377,Z678,Z678⟩,⟨Z1966,Z6951,Z1966,Z1966⟩,⟨Z2807,Z7560,Z2807,Z2807⟩,Z4032⟩,⟨⟨(R Z1040 u116 116),Z5958,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z2136,(R (R Z7097 u34 34) u98 98),Z2136,Z2136⟩,⟨(R u93 Z3146 93),(R (R (R Z7742 u34 34) u98 98) u116 116),(R u93 Z3146 93),(R u93 Z3146 93)⟩,Z4797⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5041,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u96 Z1247 96),(R Z6470 u116 116),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2326,Z7289,Z2326,Z2326⟩,Z3454⟩,⟨⟨Z470,Z5208,Z470,Z470⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6826,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2487 112),(R (R (R Z7446 u34 34) u77 77) u98 98),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3733⟩,⟨⟨(R Z773 u77 77),Z5417,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1996,(R (R Z6999 u34 34) u98 98),Z1996,Z1996⟩,⟨Z2839,(R (R Z7596 u34 34) u98 98),Z2839,Z2839⟩,Z4384⟩,⟨⟨Z1102,Z6066,Z1102,Z1102⟩,⟨Z2185,(R (R Z7136 u34 34) u98 98),Z2185,Z2185⟩,⟨Z3226,(R (R (R Z7758 u34 34) u98 98) u116 116),Z3226,Z3226⟩,Z4863⟩⟩,⟨⟨⟨Z283,Z5071,Z283,Z283⟩,⟨Z1385,(R (R Z6560 u34 34) u98 98),Z1385,Z1385⟩,⟨(R u48 Z2363 48),Z7318,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3519⟩,⟨⟨(R Z534 u3 3),(R Z5257 u91 91),(R Z534 u3 3),(R Z534 u3 3)⟩,⟨Z1827,(R Z6870 u116 116),Z1827,Z1827⟩,⟨(R u113 Z2617 113),Z7508,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3825⟩,⟨⟨(R u90 Z920 90),Z5570,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z2024,Z7039,Z2024,Z2024⟩,⟨(R u90 Z2988 90),Z7628,(R u90 Z2988 90),(R u90 Z2988 90)⟩,Z4644⟩,⟨⟨(R Z1142 u94 94),Z6182,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2218,(R Z7189 u77 77),Z2218,Z2218⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7803 u116 116),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,Z4911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4922,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1149,Z6198,Z1149,Z1149⟩,⟨Z2226,(R Z7198 u77 77),Z2226,Z2226⟩,⟨Z3318,Z7813,Z3318,Z3318⟩⟩,⟨⟨(R Z295 u66 66),Z5081,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u96 (R u90 Z1451 90) 96),Z6586,(R u96 (R u90 Z1451 90) 96),(R u96 (R u90 Z1451 90) 96)⟩,⟨(R u112 Z2378 112),Z7325,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3528⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5285,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R (R Z1865 u98 98) u116 116),Z6882,(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨Z2647,(R (R Z7524 u34 34) u98 98),Z2647,Z2647⟩,Z3832⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5586,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z2029,Z7054,Z2029,Z2029⟩,⟨Z3009,(R (R Z7647 u34 34) u98 98),Z3009,Z3009⟩,Z4716⟩⟩,⟨⟨⟨Z159,Z4951,Z159,Z159⟩,⟨Z1189,Z6286,Z1189,Z1189⟩,⟨Z2242,(R (R Z7228 u34 34) u98 98),Z2242,Z2242⟩,Z3341⟩,⟨⟨(R Z348 u67 67),(R Z5136 u91 91),(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1580 32),(R Z6742 u116 116),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2428 112),(R (R Z7360 u34 34) u98 98),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3645⟩,⟨⟨Z616,Z5333,Z616,Z616⟩,⟨Z1920,Z6928,Z1920,Z1920⟩,⟨(R Z2758 u53 53),(R Z7546 u116 116),(R Z2758 u53 53),(R Z2758 u53 53)⟩,Z3877⟩,⟨⟨Z1014,Z5837,Z1014,Z1014⟩,⟨(R u112 Z2076 112),(R Z7079 u77 77),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3100 u116 116),(R Z7676 u116 116),(R Z3100 u116 116),(R Z3100 u116 116)⟩,Z4762⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5014,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u32 Z1219 32),Z6400,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2286 112),Z7265,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3433⟩,⟨⟨Z401,Z5182,Z401,Z401⟩,⟨(R u96 Z1652 96),(R (R Z6787 u77 77) u116 116),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2473 112),(R Z7411 u77 77),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3701⟩,⟨⟨(R (R Z721 u77 77) u94 94),Z5393,(R (R Z721 u77 77) u94 94),(R (R Z721 u77 77) u94 94)⟩,⟨(R Z1975 u98 98),Z6974,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2823,Z7571,Z2823,Z2823⟩,Z4096⟩,⟨⟨(R (R (R Z1067 u17 17) u29 29) u53 53),(R (R Z5990 u34 34) u98 98),(R (R (R Z1067 u17 17) u29 29) u53 53),(R (R (R Z1067 u17 17) u29 29) u53 53)⟩,⟨Z2159,Z7103,Z2159,Z2159⟩,⟨Z3179,(R (R Z7747 u34 34) u98 98),Z3179,Z3179⟩,Z4821⟩⟩,⟨⟨⟨Z249,Z5057,Z249,Z249⟩,⟨(R u90 (R u89 Z1341 89) 90),(R (R Z6538 u34 34) u98 98),(R u90 (R u89 Z1341 89) 90),(R u90 (R u89 Z1341 89) 90)⟩,⟨Z2338,(R Z7303 u77 77),Z2338,Z2338⟩,Z3463⟩,⟨⟨(R u90 Z497 90),Z5225,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1799,(R (R Z6844 u34 34) u98 98),Z1799,Z1799⟩,⟨(R u50 (R u49 Z2523 49) 50),(R (R (R Z7452 u34 34) u77 77) u98 98),(R u50 (R u49 Z2523 49) 50),(R u50 (R u49 Z2523 49) 50)⟩,Z3760⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z5522 u91 91),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z2009,Z7009,Z2009,Z2009⟩,⟨Z2866,Z7603,Z2866,Z2866⟩,(R Z4492 u91 91)⟩,⟨⟨Z1121,Z6118,Z1121,Z1121⟩,⟨Z2191,(R Z7160 u116 116),Z2191,Z2191⟩,⟨Z3249,(R (R Z7763 u34 34) u98 98),Z3249,Z3249⟩,Z4878⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),Z4929,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81)⟩,⟨Z1167,Z6208,Z1167,Z1167⟩,⟨Z2230,Z7202,Z2230,Z2230⟩,⟨Z3322,(R Z7819 u116 116),Z3322,Z3322⟩⟩,⟨⟨Z308,Z5088,Z308,Z308⟩,⟨(R u93 (R u89 Z1503 89) 93),Z6614,(R u93 (R u89 Z1503 89) 93),(R u93 (R u89 Z1503 89) 93)⟩,⟨(R u112 Z2388 112),Z7330,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3543⟩,⟨⟨Z565,Z5291,Z565,Z565⟩,⟨(R Z1869 u116 116),Z6892,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u113 Z2713 113),(R (R Z7528 u34 34) u98 98),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3861⟩,⟨⟨(R (R (R Z983 u67 67) u81 81) u91 91),(R Z5686 u91 91),(R (R (R Z983 u67 67) u81 81) u91 91),(R (R (R Z983 u67 67) u81 81) u91 91)⟩,⟨(R u48 Z2047 48),Z7059,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7651 u34 34) u98 98),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,(R Z4739 u91 91)⟩⟩,⟨⟨⟨(R Z165 u3 3),Z4971,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1193,(R Z6318 u77 77),Z1193,Z1193⟩,⟨(R u48 Z2253 48),Z7237,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3385⟩,⟨⟨Z353,Z5151,Z353,Z353⟩,⟨(R u96 (R u93 Z1601 93) 96),(R (R Z6754 u34 34) u98 98),(R u96 (R u93 Z1601 93) 96),(R u96 (R u93 Z1601 93) 96)⟩,⟨(R u112 Z2432 112),Z7379,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3652⟩,⟨⟨Z631,(R Z5356 u91 91),Z631,Z631⟩,⟨Z1933,(R Z6937 u77 77),Z1933,Z1933⟩,⟨(R Z2782 u114 114),Z7551,(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z3881⟩,⟨⟨Z1021,Z5843,Z1021,Z1021⟩,⟨(R (R Z2107 u33 33) u57 57),Z7087,(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨Z3105,(R (R (R Z7735 u34 34) u98 98) u116 116),Z3105,Z3105⟩,Z4777⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5019,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1235 96),Z6418,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2304,Z7271,Z2304,Z2304⟩,Z3443⟩,⟨⟨(R u1 Z411 1),Z5194,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u96 Z1656 96),Z6804,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2477 112),(R Z7422 u77 77),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3707⟩,⟨⟨Z747,Z5401,Z747,Z747⟩,⟨Z1980,(R (R Z6992 u34 34) u98 98),Z1980,Z1980⟩,⟨Z2831,(R (R Z7589 u34 34) u98 98),Z2831,Z2831⟩,Z4200⟩,⟨⟨(R u93 Z1077 93),Z6014,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2168,(R (R Z7128 u34 34) u98 98),Z2168,Z2168⟩,⟨(R Z3206 u94 94),(R (R Z7751 u34 34) u98 98),(R Z3206 u94 94),(R Z3206 u94 94)⟩,(R Z4842 u91 91)⟩⟩,⟨⟨⟨Z265,Z5063,Z265,Z265⟩,⟨(R u90 Z1348 90),(R (R (R Z6547 u34 34) u98 98) u116 116),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R Z2346 u77 77),(R (R Z7310 u34 34) u98 98),(R Z2346 u77 77),(R Z2346 u77 77)⟩,Z3500⟩,⟨⟨Z512,Z5231,Z512,Z512⟩,⟨(R Z1814 u67 67),(R Z6850 u116 116),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u50 (R u49 Z2529 49) 50),Z7494,(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,Z3764⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5548,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z2016,Z7018,Z2016,Z2016⟩,⟨(R Z2891 u116 116),(R Z7612 u116 116),(R Z2891 u116 116),(R Z2891 u116 116)⟩,Z4572⟩,⟨⟨Z1127,Z6134,Z1127,Z1127⟩,⟨Z2203,(R (R Z7178 u34 34) u98 98),Z2203,Z2203⟩,⟨Z3258,(R (R Z7767 u34 34) u98 98),Z3258,Z3258⟩,Z4889⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4933,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1178,(R (R Z6254 u34 34) u98 98),Z1178,Z1178⟩,⟨Z2234,Z7208,Z2234,Z2234⟩,⟨Z3326,(R Z7840 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R Z321 u3 3),Z5107,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R (R u93 (R Z1516 u77 77) 93) u94 94),Z6646,(R (R u93 (R Z1516 u77 77) 93) u94 94),(R (R u93 (R Z1516 u77 77) 93) u94 94)⟩,⟨(R u48 Z2403 48),Z7339,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3613⟩,⟨⟨Z590,Z5296,Z590,Z590⟩,⟨(R (R Z1894 u33 33) u53 53),Z6903,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u113 Z2720 113),Z7532,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3869⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u91 91),(R Z5704 u91 91),(R (R (R Z988 u67 67) u81 81) u91 91),(R (R (R Z988 u67 67) u81 81) u91 91)⟩,⟨(R u112 Z2061 112),Z7066,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3042,Z7659,Z3042,Z3042⟩,Z4745⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R Z4992 u91 91),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1197,(R (R Z6361 u34 34) u98 98),Z1197,Z1197⟩,⟨(R u112 Z2269 112),(R (R (R Z7251 u34 34) u98 98) u116 116),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3399⟩,⟨⟨Z378,Z5166,Z378,Z378⟩,⟨(R u96 Z1608 96),(R Z6758 u116 116),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2436 112),(R (R (R Z7401 u34 34) u77 77) u98 98),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3666⟩,⟨⟨(R Z644 u29 29),Z5373,(R Z644 u29 29),(R Z644 u29 29)⟩,⟨Z1953,Z6947,Z1953,Z1953⟩,⟨Z2795,(R Z7556 u116 116),Z2795,Z2795⟩,Z3886⟩,⟨⟨(R Z1037 u116 116),Z5865,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R (R Z2133 u73 73) u121 121),Z7093,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨(R u93 Z3135 93),(R (R Z7739 u34 34) u98 98),(R u93 Z3135 93),(R u93 Z3135 93)⟩,Z4789⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5035,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1242 96),Z6458,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2315,Z7277,Z2315,Z2315⟩,Z3449⟩,⟨⟨(R u1 Z424 1),Z5201,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6814,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2482 112),(R Z7433 u77 77),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3715⟩,⟨⟨Z769,Z5407,Z769,Z769⟩,⟨Z1990,(R (R Z6996 u34 34) u98 98),Z1990,Z1990⟩,⟨Z2836,(R (R Z7593 u34 34) u98 98),Z2836,Z2836⟩,Z4292⟩,⟨⟨Z1098,Z6050,Z1098,Z1098⟩,⟨Z2181,(R (R Z7133 u34 34) u98 98),Z2181,Z2181⟩,⟨Z3222,(R (R (R Z7755 u34 34) u98 98) u116 116),Z3222,Z3222⟩,Z4860⟩⟩,⟨⟨⟨Z269,Z5067,Z269,Z269⟩,⟨Z1377,(R (R Z6557 u34 34) u98 98),Z1377,Z1377⟩,⟨(R u48 Z2360 48),(R Z7314 u116 116),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3506⟩,⟨⟨Z524,(R Z5251 u91 91),Z524,Z524⟩,⟨Z1824,Z6862,Z1824,Z1824⟩,⟨(R u113 Z2614 113),Z7503,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3821⟩,⟨⟨(R u50 Z896 50),Z5564,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨Z2020,Z7032,Z2020,Z2020⟩,⟨(R u50 Z2960 50),(R Z7619 u116 116),(R u50 Z2960 50),(R u50 Z2960 50)⟩,Z4628⟩,⟨⟨Z1134,Z6158,Z1134,Z1134⟩,⟨Z2210,(R Z7182 u116 116),Z2210,Z2210⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7776 u116 116),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z4905⟩⟩⟩,⟨⟨⟨⟨Z152,Z4938,Z152,Z152⟩,⟨Z1185,(R Z6270 u116 116),Z1185,Z1185⟩,⟨Z2238,(R (R Z7217 u34 34) u98 98),Z2238,Z2238⟩,Z3333⟩,⟨⟨Z330,Z5114,Z330,Z330⟩,⟨Z1572,(R Z6725 u116 116),Z1572,Z1572⟩,⟨(R u48 Z2408 48),(R (R (R Z7356 u34 34) u98 98) u116 116),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3617⟩,⟨⟨Z600,Z5309,Z600,Z600⟩,⟨Z1901,Z6909,Z1901,Z1901⟩,⟨(R u50 Z2746 50),Z7539,(R u50 Z2746 50),(R u50 Z2746 50)⟩,Z3873⟩,⟨⟨Z993,Z5777,Z993,Z993⟩,⟨(R u112 Z2070 112),(R Z7073 u77 77),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z3051 u91 91) u121 121),Z7665,(R (R Z3051 u91 91) u121 121),(R (R Z3051 u91 91) u121 121)⟩,Z4754⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z5000 u91 91),(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u32 Z1203 32),Z6370,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2279 112),(R (R Z7255 u34 34) u98 98),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3425⟩,⟨⟨Z385,Z5177,Z385,Z385⟩,⟨(R u96 Z1644 96),(R (R Z6769 u34 34) u98 98),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2465 48),(R Z7406 u77 77),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3675⟩,⟨⟨Z697,Z5378,Z697,Z697⟩,⟨Z1970,Z6955,Z1970,Z1970⟩,⟨(R (R Z2810 u51 51) u53 53),Z7563,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z4056⟩,⟨⟨(R Z1041 u116 116),Z5962,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z2140,Z7098,Z2140,Z2140⟩,⟨(R u93 Z3147 93),(R (R Z7743 u34 34) u98 98),(R u93 Z3147 93),(R u93 Z3147 93)⟩,Z4808⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5045,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1250,Z6478,Z1250,Z1250⟩,⟨Z2327,(R Z7294 u77 77),Z2327,Z2327⟩,Z3455⟩,⟨⟨Z472,Z5212,Z472,Z472⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z6839 u34 34) u98 98),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2511 113),(R (R (R (R Z7447 u34 34) u77 77) u98 98) u116 116),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3741⟩,⟨⟨(R Z774 u77 77),Z5426,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1998,(R (R Z7000 u34 34) u98 98),Z1998,Z1998⟩,⟨Z2840,Z7597,Z2840,Z2840⟩,Z4392⟩,⟨⟨Z1103,(R Z6078 u116 116),Z1103,Z1103⟩,⟨(R Z2186 u98 98),Z7145,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z3234,(R (R Z7759 u34 34) u98 98),Z3234,Z3234⟩,Z4864⟩⟩,⟨⟨⟨Z287,Z5072,Z287,Z287⟩,⟨(R u32 Z1418 32),(R (R Z6562 u34 34) u98 98),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2364 48),Z7319,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3521⟩,⟨⟨(R Z536 u3 3),Z5268,(R Z536 u3 3),(R Z536 u3 3)⟩,⟨Z1828,(R Z6872 u116 116),Z1828,Z1828⟩,⟨(R Z2626 u116 116),Z7510,(R Z2626 u116 116),(R Z2626 u116 116)⟩,Z3826⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5571,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z2025,Z7041,Z2025,Z2025⟩,⟨(R u90 Z2991 90),(R (R Z7643 u34 34) u98 98),(R u90 Z2991 90),(R u90 Z2991 90)⟩,Z4648⟩,⟨⟨(R Z1143 u94 94),Z6184,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2219,(R Z7190 u77 77),Z2219,Z2219⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7804 u116 116),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩,Z4913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4923,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1160,Z6202,Z1160,Z1160⟩,⟨Z2227,(R Z7199 u77 77),Z2227,Z2227⟩,⟨Z3319,Z7815,Z3319,Z3319⟩⟩,⟨⟨(R Z296 u66 66),Z5082,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u96 (R u90 Z1452 90) 96),Z6594,(R u96 (R u90 Z1452 90) 96),(R u96 (R u90 Z1452 90) 96)⟩,⟨(R u112 Z2385 112),(R Z7326 u116 116),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3530⟩,⟨⟨(R (R Z561 u73 73) u91 91),Z5286,(R (R Z561 u73 73) u91 91),(R (R Z561 u73 73) u91 91)⟩,⟨(R Z1866 u98 98),Z6887,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R Z2653 u51 51),(R (R (R Z7525 u34 34) u98 98) u116 116),(R Z2653 u51 51),(R Z2653 u51 51)⟩,Z3854⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z5666 u91 91),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u48 Z2035 48),Z7055,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3018,(R (R Z7648 u34 34) u98 98),Z3018,Z3018⟩,Z4733⟩⟩,⟨⟨⟨Z160,Z4960,Z160,Z160⟩,⟨Z1190,(R Z6298 u77 77),Z1190,Z1190⟩,⟨(R u48 Z2243 48),Z7230,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3352⟩,⟨⟨(R Z349 u67 67),(R Z5137 u91 91),(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1581 32),Z6748,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2429 112),(R (R Z7361 u34 34) u98 98),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3647⟩,⟨⟨Z617,Z5338,Z617,Z617⟩,⟨Z1922,(R Z6932 u77 77),Z1922,Z1922⟩,⟨Z2776,Z7548,Z2776,Z2776⟩,Z3878⟩,⟨⟨Z1016,Z5839,Z1016,Z1016⟩,⟨Z2079,(R Z7080 u77 77),Z2079,Z2079⟩,⟨Z3101,Z7683,Z3101,Z3101⟩,Z4767⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5015,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 Z1221 32),Z6402,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2287 112),(R Z7266 u116 116),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3434⟩,⟨⟨Z403,Z5188,Z403,Z403⟩,⟨(R u96 Z1653 96),(R Z6790 u77 77),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2474 112),(R (R (R Z7413 u34 34) u77 77) u98 98),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3703⟩,⟨⟨(R Z723 u94 94),Z5395,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R Z1976 u98 98),Z6975,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2827,(R Z7572 u116 116),Z2827,Z2827⟩,Z4164⟩,⟨⟨(R (R (R Z1068 u17 17) u29 29) u53 53),Z5994,(R (R (R Z1068 u17 17) u29 29) u53 53),(R (R (R Z1068 u17 17) u29 29) u53 53)⟩,⟨(R Z2162 u34 34),(R (R Z7108 u34 34) u98 98),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3182,(R (R (R Z7748 u34 34) u98 98) u116 116),Z3182,Z3182⟩,Z4822⟩⟩,⟨⟨⟨Z261,Z5058,Z261,Z261⟩,⟨(R u90 (R u89 Z1342 89) 90),(R (R Z6542 u34 34) u98 98),(R u90 (R u89 Z1342 89) 90),(R u90 (R u89 Z1342 89) 90)⟩,⟨(R Z2343 u77 77),(R Z7304 u77 77),(R Z2343 u77 77),(R Z2343 u77 77)⟩,Z3465⟩,⟨⟨(R u90 Z501 90),Z5227,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1808,(R (R Z6845 u34 34) u98 98),Z1808,Z1808⟩,⟨(R u50 (R u49 Z2524 49) 50),(R (R Z7491 u34 34) u98 98),(R u50 (R u49 Z2524 49) 50),(R u50 (R u49 Z2524 49) 50)⟩,Z3761⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z5524 u91 91),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z2010,Z7012,Z2010,Z2010⟩,⟨Z2870,Z7605,Z2870,Z2870⟩,Z4560⟩,⟨⟨Z1122,Z6122,Z1122,Z1122⟩,⟨Z2193,Z7174,Z2193,Z2193⟩,⟨Z3250,(R (R Z7764 u34 34) u98 98),Z3250,Z3250⟩,Z4883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4930,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1173,Z6218,Z1173,Z1173⟩,⟨Z2231,Z7203,Z2231,Z2231⟩,⟨Z3323,Z7827,Z3323,Z3323⟩⟩,⟨⟨Z309,Z5096,Z309,Z309⟩,⟨(R u93 (R u89 Z1505 89) 93),Z6618,(R u93 (R u89 Z1505 89) 93),(R u93 (R u89 Z1505 89) 93)⟩,⟨(R u112 Z2389 112),(R (R Z7333 u34 34) u98 98),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3572⟩,⟨⟨Z567,Z5292,Z567,Z567⟩,⟨(R (R Z1870 u98 98) u116 116),Z6893,(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨(R u113 Z2714 113),(R (R Z7529 u34 34) u98 98),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3866⟩,⟨⟨(R (R Z984 u81 81) u91 91),(R Z5687 u91 91),(R (R Z984 u81 81) u91 91),(R (R Z984 u81 81) u91 91)⟩,⟨(R u48 Z2048 48),Z7060,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3030,Z7652,Z3030,Z3030⟩,Z4741⟩⟩,⟨⟨⟨Z184,Z4972,Z184,Z184⟩,⟨Z1194,(R Z6334 u77 77),Z1194,Z1194⟩,⟨(R u48 Z2254 48),(R (R Z7248 u34 34) u98 98),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3388⟩,⟨⟨Z354,Z5153,Z354,Z354⟩,⟨(R u96 (R u93 Z1602 93) 96),Z6755,(R u96 (R u93 Z1602 93) 96),(R u96 (R u93 Z1602 93) 96)⟩,⟨(R u112 Z2433 112),(R Z7384 u116 116),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3658⟩,⟨⟨(R Z639 u29 29),(R Z5357 u91 91),(R Z639 u29 29),(R Z639 u29 29)⟩,⟨Z1934,(R Z6938 u77 77),Z1934,Z1934⟩,⟨(R Z2783 u114 114),(R Z7552 u116 116),(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z3882⟩,⟨⟨Z1023,Z5849,Z1023,Z1023⟩,⟨(R (R Z2108 u33 33) u57 57),(R Z7089 u116 116),(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨(R (R (R Z3127 u29 29) u53 53) u57 57),(R (R Z7736 u34 34) u98 98),(R (R (R Z3127 u29 29) u53 53) u57 57),(R (R (R Z3127 u29 29) u53 53) u57 57)⟩,Z4778⟩⟩,⟨⟨⟨(R u1 Z211 1),Z5030,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u96 Z1236 96),Z6422,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2312,(R Z7272 u116 116),Z2312,Z2312⟩,Z3445⟩,⟨⟨(R u1 Z415 1),(R Z5196 u91 91),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u96 (R Z1658 u94 94) 96),(R (R Z6808 u34 34) u98 98),(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨(R u112 Z2478 112),(R (R (R Z7424 u34 34) u77 77) u98 98),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3708⟩,⟨⟨Z749,Z5402,Z749,Z749⟩,⟨Z1984,(R (R Z6993 u34 34) u98 98),Z1984,Z1984⟩,⟨Z2832,(R (R Z7590 u34 34) u98 98),Z2832,Z2832⟩,Z4232⟩,⟨⟨(R Z1091 u81 81),Z6030,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z2169,(R (R Z7129 u34 34) u98 98),Z2169,Z2169⟩,⟨(R Z3207 u94 94),(R (R Z7752 u34 34) u98 98),(R Z3207 u94 94),(R Z3207 u94 94)⟩,(R Z4843 u91 91)⟩⟩,⟨⟨⟨Z266,Z5064,Z266,Z266⟩,⟨(R u90 Z1353 90),(R (R (R Z6548 u34 34) u98 98) u116 116),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R Z2347 u77 77),Z7311,(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z3501⟩,⟨⟨Z518,Z5234,Z518,Z518⟩,⟨(R Z1815 u67 67),Z6853,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u50 (R u49 Z2531 49) 50),Z7497,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z3794⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5559,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z2017,Z7020,Z2017,Z2017⟩,⟨(R Z2892 u116 116),Z7614,(R Z2892 u116 116),(R Z2892 u116 116)⟩,Z4576⟩,⟨⟨Z1128,Z6138,Z1128,Z1128⟩,⟨Z2204,Z7179,Z2204,Z2204⟩,⟨Z3260,(R (R Z7768 u34 34) u98 98),Z3260,Z3260⟩,Z4892⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4934,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1180,Z6258,Z1180,Z1180⟩,⟨Z2235,(R Z7209 u116 116),Z2235,Z2235⟩,⟨Z3327,(R Z7842 u116 116),Z3327,Z3327⟩⟩,⟨⟨(R Z323 u3 3),Z5108,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1533 32),(R Z6658 u116 116),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2405 48),(R (R Z7353 u34 34) u98 98),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3614⟩,⟨⟨Z591,Z5301,Z591,Z591⟩,⟨(R (R Z1896 u33 33) u53 53),Z6904,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u113 Z2724 113),Z7534,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3870⟩,⟨⟨Z989,Z5768,Z989,Z989⟩,⟨(R u112 Z2064 112),Z7067,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z3047 u91 91) u121 121),(R Z7661 u116 116),(R (R Z3047 u91 91) u121 121),(R (R Z3047 u91 91) u121 121)⟩,Z4749⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R Z4994 u91 91),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1198,(R (R Z6362 u34 34) u98 98),Z1198,Z1198⟩,⟨(R u112 Z2273 112),(R (R Z7252 u34 34) u98 98),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3412⟩,⟨⟨Z379,Z5168,Z379,Z379⟩,⟨(R u32 Z1633 32),Z6765,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2437 112),(R Z7403 u77 77),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3668⟩,⟨⟨Z671,Z5374,Z671,Z671⟩,⟨Z1958,(R (R Z6949 u34 34) u98 98),Z1958,Z1958⟩,⟨Z2796,Z7557,Z2796,Z2796⟩,Z3976⟩,⟨⟨(R Z1038 u116 116),Z5871,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R (R Z2134 u73 73) u121 121),Z7094,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨(R u93 Z3141 93),(R (R Z7740 u34 34) u98 98),(R u93 Z3141 93),(R u93 Z3141 93)⟩,Z4791⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5036,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u96 Z1244 96),Z6462,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2316,(R Z7279 u116 116),Z2316,Z2316⟩,Z3451⟩,⟨⟨Z459,Z5202,Z459,Z459⟩,⟨Z1765,(R (R Z6819 u34 34) u98 98),Z1765,Z1765⟩,⟨(R u112 Z2483 112),(R (R (R Z7444 u34 34) u77 77) u98 98),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3716⟩,⟨⟨(R Z771 u77 77),Z5413,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1993,(R (R Z6997 u34 34) u98 98),Z1993,Z1993⟩,⟨Z2837,(R (R Z7594 u34 34) u98 98),Z2837,Z2837⟩,Z4308⟩,⟨⟨Z1100,Z6054,Z1100,Z1100⟩,⟨(R Z2183 u98 98),(R (R Z7134 u34 34) u98 98),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3224,(R (R (R Z7756 u34 34) u98 98) u116 116),Z3224,Z3224⟩,Z4861⟩⟩,⟨⟨⟨Z272,Z5068,Z272,Z272⟩,⟨Z1378,(R (R Z6558 u34 34) u98 98),Z1378,Z1378⟩,⟨(R u48 Z2361 48),Z7315,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3512⟩,⟨⟨Z531,(R Z5252 u91 91),Z531,Z531⟩,⟨Z1825,(R Z6863 u116 116),Z1825,Z1825⟩,⟨(R u113 Z2615 113),Z7504,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3823⟩,⟨⟨(R u50 Z899 50),Z5565,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨Z2021,Z7033,Z2021,Z2021⟩,⟨(R u50 Z2963 50),(R Z7621 u116 116),(R u50 Z2963 50),(R u50 Z2963 50)⟩,Z4632⟩,⟨⟨Z1137,Z6162,Z1137,Z1137⟩,⟨Z2214,Z7184,Z2214,Z2214⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7783 u116 116),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z4907⟩⟩⟩,⟨⟨⟨⟨Z153,(R Z4940 u91 91),Z153,Z153⟩,⟨Z1186,(R Z6272 u116 116),Z1186,Z1186⟩,⟨Z2239,Z7219,Z2239,Z2239⟩,Z3335⟩,⟨⟨Z335,(R Z5128 u91 91),Z335,Z335⟩,⟨(R u32 Z1577 32),Z6734,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2409 48),(R (R Z7357 u34 34) u98 98),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3619⟩,⟨⟨Z612,Z5312,Z612,Z612⟩,⟨Z1906,Z6916,Z1906,Z1906⟩,⟨Z2749,Z7542,Z2749,Z2749⟩,Z3874⟩,⟨⟨Z999,Z5817,Z999,Z999⟩,⟨(R u112 Z2071 112),(R Z7074 u77 77),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3054,Z7666,Z3054,Z3054⟩,Z4758⟩⟩,⟨⟨⟨Z194,(R Z5001 u91 91),Z194,Z194⟩,⟨(R u32 Z1206 32),Z6371,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2280 112),(R (R Z7256 u34 34) u98 98),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3427⟩,⟨⟨Z391,Z5178,Z391,Z391⟩,⟨(R u96 Z1645 96),(R Z6773 u116 116),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2466 48),(R Z7407 u77 77),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3677⟩,⟨⟨Z715,Z5379,Z715,Z715⟩,⟨(R Z1971 u98 98),Z6958,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z7568 u34 34) u98 98),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z4068⟩,⟨⟨Z1042,Z5966,Z1042,Z1042⟩,⟨Z2143,Z7099,Z2143,Z2143⟩,⟨(R u93 Z3151 93),(R (R Z7744 u34 34) u98 98),(R u93 Z3151 93),(R u93 Z3151 93)⟩,Z4816⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5046,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 (R u89 Z1335 89) 90),Z6486,(R u90 (R u89 Z1335 89) 90),(R u90 (R u89 Z1335 89) 90)⟩,⟨Z2332,(R Z7295 u77 77),Z2332,Z2332⟩,Z3456⟩,⟨⟨Z477,Z5213,Z477,Z477⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z6840 u34 34) u98 98),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2513 113),(R (R (R Z7449 u34 34) u77 77) u98 98),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3756⟩,⟨⟨Z775,(R Z5452 u91 91),Z775,Z775⟩,⟨Z2004,(R Z7003 u116 116),Z2004,Z2004⟩,⟨Z2841,Z7598,Z2841,Z2841⟩,Z4400⟩,⟨⟨Z1105,Z6086,Z1105,Z1105⟩,⟨(R Z2187 u98 98),(R Z7146 u116 116),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3235,(R (R Z7760 u34 34) u98 98),Z3235,Z3235⟩,Z4866⟩⟩,⟨⟨⟨Z289,(R Z5076 u91 91),Z289,Z289⟩,⟨(R u32 Z1419 32),(R (R Z6566 u34 34) u98 98),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2375 112),Z7320,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3522⟩,⟨⟨(R Z538 u3 3),Z5270,(R Z538 u3 3),(R Z538 u3 3)⟩,⟨(R Z1844 u34 34),Z6875,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u50 Z2639 50),Z7511,(R u50 Z2639 50),(R u50 Z2639 50)⟩,Z3829⟩,⟨⟨Z936,Z5575,Z936,Z936⟩,⟨Z2026,(R (R Z7043 u34 34) u98 98),Z2026,Z2026⟩,⟨(R (R Z2993 u114 114) u121 121),(R (R Z7644 u34 34) u98 98),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩,Z4664⟩,⟨⟨(R Z1145 u94 94),Z6186,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2223,(R (R (R Z7192 u34 34) u77 77) u98 98),Z2223,Z2223⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7806 u116 116),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩,Z4915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u17 17) u33 33),Z4927,(R (R (R (R u1 Z18 1) u3 3) u17 17) u33 33),(R (R (R (R u1 Z18 1) u3 3) u17 17) u33 33)⟩,⟨Z1161,Z6204,Z1161,Z1161⟩,⟨Z2228,(R Z7200 u77 77),Z2228,Z2228⟩,⟨Z3320,Z7817,Z3320,Z3320⟩⟩,⟨⟨(R Z299 u66 66),Z5086,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1456 96),Z6602,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2386 112),Z7328,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3531⟩,⟨⟨(R (R (R Z562 u67 67) u73 73) u91 91),Z5287,(R (R (R Z562 u67 67) u73 73) u91 91),(R (R (R Z562 u67 67) u73 73) u91 91)⟩,⟨(R (R Z1867 u98 98) u116 116),Z6889,(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨(R u113 Z2708 113),(R (R Z7526 u34 34) u98 98),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3855⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z5680 u91 91),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u48 Z2038 48),Z7056,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7649 u34 34) u98 98),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z4734⟩⟩,⟨⟨⟨Z161,(R Z4967 u91 91),Z161,Z161⟩,⟨Z1191,(R Z6302 u77 77),Z1191,Z1191⟩,⟨(R u48 Z2247 48),Z7231,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3375⟩,⟨⟨(R Z351 u67 67),Z5149,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1582 32),Z6750,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2430 112),(R Z7371 u116 116),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3649⟩,⟨⟨Z620,Z5339,Z620,Z620⟩,⟨Z1923,(R Z6934 u77 77),Z1923,Z1923⟩,⟨Z2780,Z7549,Z2780,Z2780⟩,Z3879⟩,⟨⟨Z1017,Z5841,Z1017,Z1017⟩,⟨Z2083,Z7083,Z2083,Z2083⟩,⟨(R Z3103 u116 116),(R (R Z7733 u34 34) u98 98),(R Z3103 u116 116),(R Z3103 u116 116)⟩,Z4769⟩⟩,⟨⟨⟨(R u1 Z205 1),Z5016,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1229 96),Z6404,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2295,Z7268,Z2295,Z2295⟩,Z3436⟩,⟨⟨Z405,Z5190,Z405,Z405⟩,⟨(R u96 Z1654 96),(R (R Z6796 u34 34) u98 98),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2475 112),(R Z7415 u77 77),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3704⟩,⟨⟨Z724,Z5396,Z724,Z724⟩,⟨Z1977,Z6980,Z1977,Z1977⟩,⟨Z2829,Z7575,Z2829,Z2829⟩,Z4172⟩,⟨⟨(R u93 Z1070 93),Z5998,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2165,Z7109,Z2165,Z2165⟩,⟨Z3184,(R (R Z7749 u34 34) u98 98),Z3184,Z3184⟩,Z4825⟩⟩,⟨⟨⟨Z262,Z5059,Z262,Z262⟩,⟨(R u90 (R u89 Z1343 89) 90),(R (R (R Z6545 u34 34) u98 98) u116 116),(R u90 (R u89 Z1343 89) 90),(R u90 (R u89 Z1343 89) 90)⟩,⟨(R Z2344 u77 77),Z7307,(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3467⟩,⟨⟨(R u90 Z504 90),Z5228,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1812,(R (R Z6846 u34 34) u98 98),Z1812,Z1812⟩,⟨(R u50 (R u49 Z2526 49) 50),Z7492,(R u50 (R u49 Z2526 49) 50),(R u50 (R u49 Z2526 49) 50)⟩,Z3762⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z5525 u91 91),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z2014,Z7014,Z2014,Z2014⟩,⟨Z2882,Z7608,Z2882,Z2882⟩,Z4564⟩,⟨⟨Z1124,(R (R Z6130 u34 34) u98 98),Z1124,Z1124⟩,⟨Z2198,Z7175,Z2198,Z2198⟩,⟨Z3251,(R (R Z7765 u34 34) u98 98),Z3251,Z3251⟩,Z4887⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4931,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1175,Z6238,Z1175,Z1175⟩,⟨Z2232,(R (R Z7205 u34 34) u98 98),Z2232,Z2232⟩,⟨Z3324,(R Z7833 u116 116),Z3324,Z3324⟩⟩,⟨⟨Z310,Z5097,Z310,Z310⟩,⟨(R u93 Z1507 93),Z6622,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u112 Z2390 112),Z7336,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3575⟩,⟨⟨Z579,Z5293,Z579,Z579⟩,⟨Z1871,Z6897,Z1871,Z1871⟩,⟨(R u113 Z2718 113),(R (R Z7530 u34 34) u98 98),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3867⟩,⟨⟨(R (R Z985 u67 67) u81 81),(R Z5691 u91 91),(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R u48 Z2050 48),Z7061,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3031,(R Z7654 u116 116),Z3031,Z3031⟩,Z4743⟩⟩,⟨⟨⟨Z185,Z4973,Z185,Z185⟩,⟨Z1195,Z6354,Z1195,Z1195⟩,⟨(R u48 Z2255 48),(R (R Z7249 u34 34) u98 98),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3395⟩,⟨⟨Z359,Z5155,Z359,Z359⟩,⟨(R u96 Z1606 96),Z6756,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2434 112),(R Z7386 u116 116),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3663⟩,⟨⟨Z640,(R Z5361 u91 91),Z640,Z640⟩,⟨(R Z1946 u34 34),(R (R Z6940 u77 77) u116 116),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R Z2785 u114 114),(R Z7553 u116 116),(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z3883⟩,⟨⟨Z1027,Z5852,Z1027,Z1027⟩,⟨(R (R Z2109 u33 33) u57 57),Z7090,(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨(R (R (R Z3130 u29 29) u53 53) u57 57),(R (R Z7737 u34 34) u98 98),(R (R (R Z3130 u29 29) u53 53) u57 57),(R (R (R Z3130 u29 29) u53 53) u57 57)⟩,Z4779⟩⟩,⟨⟨⟨(R u1 Z212 1),Z5032,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u96 Z1238 96),Z6434,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2313,Z7274,Z2313,Z2313⟩,Z3446⟩,⟨⟨(R u1 Z417 1),Z5198,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6811,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2480 112),(R (R Z7428 u77 77) u116 116),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3710⟩,⟨⟨Z767,Z5404,Z767,Z767⟩,⟨Z1988,(R (R Z6994 u34 34) u98 98),Z1988,Z1988⟩,⟨Z2834,(R (R (R Z7591 u34 34) u98 98) u116 116),Z2834,Z2834⟩,Z4236⟩,⟨⟨Z1095,Z6034,Z1095,Z1095⟩,⟨Z2172,(R (R Z7130 u34 34) u98 98),Z2172,Z2172⟩,⟨(R Z3210 u94 94),(R (R Z7753 u34 34) u98 98),(R Z3210 u94 94),(R Z3210 u94 94)⟩,(R Z4847 u91 91)⟩⟩,⟨⟨⟨Z267,Z5065,Z267,Z267⟩,⟨(R (R u90 Z1359 90) u94 94),(R (R Z6550 u34 34) u98 98),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u48 Z2352 48),Z7312,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3503⟩,⟨⟨Z519,(R Z5248 u91 91),Z519,Z519⟩,⟨(R Z1817 u67 67),(R Z6857 u116 116),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u113 Z2612 113),Z7499,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3810⟩,⟨⟨Z883,Z5561,Z883,Z883⟩,⟨Z2018,(R Z7023 u116 116),Z2018,Z2018⟩,⟨Z2946,Z7616,Z2946,Z2946⟩,Z4596⟩,⟨⟨Z1131,Z6142,Z1131,Z1131⟩,⟨Z2205,Z7180,Z2205,Z2205⟩,⟨Z3261,(R Z7770 u116 116),Z3261,Z3261⟩,Z4903⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4935,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1181,Z6262,Z1181,Z1181⟩,⟨Z2236,Z7211,Z2236,Z2236⟩,Z3328⟩,⟨⟨(R Z326 u3 3),Z5109,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1534 32),Z6694,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2406 48),(R (R Z7354 u34 34) u98 98),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3615⟩,⟨⟨Z593,Z5302,Z593,Z593⟩,⟨(R (R Z1897 u33 33) u53 53),Z6905,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u113 Z2726 113),Z7535,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3871⟩,⟨⟨Z991,Z5770,Z991,Z991⟩,⟨(R u112 Z2065 112),(R Z7068 u77 77),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z3048 u91 91) u121 121),Z7662,(R (R Z3048 u91 91) u121 121),(R (R Z3048 u91 91) u121 121)⟩,Z4751⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z4995 u91 91),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1200,(R (R Z6363 u34 34) u98 98),Z1200,Z1200⟩,⟨(R u112 Z2274 112),(R (R Z7253 u34 34) u98 98),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3417⟩,⟨⟨Z380,Z5170,Z380,Z380⟩,⟨(R u32 Z1635 32),Z6766,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2459 48),(R Z7404 u77 77),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3670⟩,⟨⟨Z676,Z5376,Z676,Z676⟩,⟨Z1960,Z6950,Z1960,Z1960⟩,⟨Z2797,Z7559,Z2797,Z2797⟩,Z4012⟩,⟨⟨(R Z1039 u116 116),Z5954,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R (R Z2135 u73 73) u121 121),Z7095,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z3145,(R (R Z7741 u34 34) u98 98),Z3145,Z3145⟩,Z4793⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5037,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1245 96),Z6466,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2318,Z7288,Z2318,Z2318⟩,Z3452⟩,⟨⟨Z460,Z5206,Z460,Z460⟩,⟨Z1770,(R Z6823 u116 116),Z1770,Z1770⟩,⟨(R u112 Z2485 112),(R (R (R Z7445 u34 34) u77 77) u98 98),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3719⟩,⟨⟨(R Z772 u77 77),Z5414,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1995,(R (R Z6998 u34 34) u98 98),Z1995,Z1995⟩,⟨Z2838,(R (R Z7595 u34 34) u98 98),Z2838,Z2838⟩,(R Z4376 u91 91)⟩,⟨⟨Z1101,(R (R Z6062 u34 34) u98 98),Z1101,Z1101⟩,⟨(R Z2184 u98 98),(R (R Z7135 u34 34) u98 98),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z3225,(R (R (R Z7757 u34 34) u98 98) u116 116),Z3225,Z3225⟩,Z4862⟩⟩,⟨⟨⟨Z282,Z5069,Z282,Z282⟩,⟨Z1380,(R (R Z6559 u34 34) u98 98),Z1380,Z1380⟩,⟨(R u48 Z2362 48),Z7317,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3515⟩,⟨⟨(R Z533 u3 3),(R Z5256 u91 91),(R Z533 u3 3),(R Z533 u3 3)⟩,⟨Z1826,Z6866,Z1826,Z1826⟩,⟨(R u113 Z2616 113),(R Z7506 u116 116),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3824⟩,⟨⟨(R u50 Z902 50),Z5566,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨Z2022,Z7036,Z2022,Z2022⟩,⟨Z2984,(R Z7622 u116 116),Z2984,Z2984⟩,Z4640⟩,⟨⟨Z1140,Z6170,Z1140,Z1140⟩,⟨Z2217,(R Z7188 u77 77),Z2217,Z2217⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7797 u116 116),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,(R Z4909 u91 91)⟩⟩⟩,⟨⟨⟨⟨Z154,Z4946,Z154,Z154⟩,⟨Z1187,Z6278,Z1187,Z1187⟩,⟨Z2240,Z7220,Z2240,Z2240⟩,Z3337⟩,⟨⟨Z346,(R Z5131 u91 91),Z346,Z346⟩,⟨(R u32 Z1578 32),Z6735,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2410 48),(R (R Z7358 u34 34) u98 98),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3620⟩,⟨⟨Z613,(R Z5328 u91 91),Z613,Z613⟩,⟨Z1912,(R (R Z6922 u34 34) u98 98),Z1912,Z1912⟩,⟨Z2750,Z7544,Z2750,Z2750⟩,Z3875⟩,⟨⟨Z1005,Z5826,Z1005,Z1005⟩,⟨(R u112 Z2073 112),(R (R Z7076 u77 77) u116 116),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3081,(R Z7667 u116 116),Z3081,Z3081⟩,Z4760⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5012,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1210 32),Z6372,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2281 112),Z7258,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3430⟩,⟨⟨Z392,Z5179,Z392,Z392⟩,⟨(R u96 Z1646 96),(R Z6780 u77 77),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2471 48),(R Z7409 u77 77),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3680⟩,⟨⟨(R (R Z718 u77 77) u94 94),Z5380,(R (R Z718 u77 77) u94 94),(R (R Z718 u77 77) u94 94)⟩,⟨(R Z1972 u98 98),(R (R Z6972 u34 34) u98 98),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2819,Z7569,Z2819,Z2819⟩,Z4084⟩,⟨⟨(R (R Z1063 u17 17) u29 29),Z5978,(R (R Z1063 u17 17) u29 29),(R (R Z1063 u17 17) u29 29)⟩,⟨Z2146,Z7100,Z2146,Z2146⟩,⟨(R Z3152 u121 121),(R (R Z7745 u34 34) u98 98),(R Z3152 u121 121),(R Z3152 u121 121)⟩,Z4818⟩⟩,⟨⟨⟨(R Z244 u77 77),Z5053,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u90 (R u89 Z1336 89) 90),(R (R Z6534 u34 34) u98 98),(R u90 (R u89 Z1336 89) 90),(R u90 (R u89 Z1336 89) 90)⟩,⟨Z2333,(R (R (R Z7297 u34 34) u77 77) u98 98),Z2333,Z2333⟩,Z3458⟩,⟨⟨(R Z480 u26 26),Z5219,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1796,(R (R Z6841 u34 34) u98 98),Z1796,Z1796⟩,⟨(R u113 Z2516 113),(R (R (R Z7450 u34 34) u77 77) u98 98),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3758⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5488,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z2006,Z7004,Z2006,Z2006⟩,⟨Z2864,(R Z7599 u116 116),Z2864,Z2864⟩,Z4416⟩,⟨⟨Z1114,Z6102,Z1114,Z1114⟩,⟨(R Z2188 u98 98),(R Z7152 u116 116),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z3236,(R (R Z7761 u34 34) u98 98),Z3236,Z3236⟩,Z4876⟩⟩,⟨⟨⟨Z293,Z5078,Z293,Z293⟩,⟨(R u32 Z1430 32),Z6570,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2376 112),(R (R Z7322 u34 34) u98 98),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3524⟩,⟨⟨Z545,Z5271,Z545,Z545⟩,⟨Z1851,Z6878,Z1851,Z1851⟩,⟨(R u50 Z2640 50),(R (R Z7522 u34 34) u98 98),(R u50 Z2640 50),(R u50 Z2640 50)⟩,Z3830⟩,⟨⟨Z941,Z5576,Z941,Z941⟩,⟨Z2027,Z7045,Z2027,Z2027⟩,⟨Z2999,(R (R Z7645 u34 34) u98 98),Z2999,Z2999⟩,Z4676⟩,⟨⟨(R Z1146 u94 94),Z6188,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2224,(R (R Z7196 u77 77) u116 116),Z2224,Z2224⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7807 u116 116),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩,Z4920⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22806 ok22806)
