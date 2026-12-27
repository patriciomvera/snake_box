import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s29547 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162439) (lf 57349) (lf 57349)) (node (lf 86441664369572614550765582) (lf 8043744273325080887326) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1548465) (lf 1107976778603741222) (lf 1548465) (lf 1548465)) (node (lf 16040943787) (lf 78072305303566) (lf 16040943787) (lf 16040943787))) (node (node (lf 1812062219) (lf 3539325) (lf 1812062219) (lf 1812062219)) (node (lf 102816082649227) (lf 9371864822732938641460) (lf 102816082649227) (lf 102816082649227)) (node (lf 8781650092566125265038) (lf 76974940848136) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1135041812513849524) (lf 8781397859094644441110) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 44531361898505) (lf 8855148807692109463576) (lf 44531361898505) (lf 44531361898505)) (node (lf 11879686313) (lf 9298276025712291807322) (lf 11879686313) (lf 11879686313)) (node (lf 135804250415303) (lf 1107960283043086344) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980598973) (lf 9076563787469136674854) (lf 16980598973) (lf 16980598973))) (node (node (lf 118209782161559) (lf 7822257242551085383708) (lf 118209782161559) (lf 118209782161559)) (node (lf 34638576115755) (lf 141296774479886) (lf 34638576115755) (lf 34638576115755)) (node (lf 16980353181) (lf 747674510937079820) (lf 16980353181) (lf 16980353181)) (node (lf 3522833) (lf 1126034055449444402) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2617368583) (lf 3293523) (lf 2617368583) (lf 2617368583)) (node (lf 1319057) (lf 7896026211044618059816) (lf 1319057) (lf 1319057)) (node (lf 47834058006599) (lf 130852689133618) (lf 47834058006599) (lf 47834058006599)) (node (lf 69826572574767) (lf 945833994053369870) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 80999653353768227677749252) (lf 6641530507245635469328) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1417387) (lf 9371909859828724056118) (lf 1417387) (lf 1417387)) (node (lf 16174948557) (lf 9002650693891923230728) (lf 16174948557) (lf 16174948557)) (node (lf 140204310323415) (lf 134150485868566) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 14161207443) (lf 7379517368183718068248) (lf 14161207443) (lf 14161207443)) (node (lf 11363716799950966136852) (lf 88519813251080) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 9076798001593970114710) (lf 9076743914961557405704) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310388959) (lf 945847188192903206) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 84628054252200188107194376) (lf 9372080982320913285148) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4094124061) (lf 88520618999828) (lf 4094124061) (lf 4094124061)) (node (lf 14967038111) (lf 9002902897670079692812) (lf 14967038111) (lf 14967038111)) (node (lf 3293467) (lf 9224471024023693590598) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1122313) (lf 3211631) (lf 1122313) (lf 1122313)) (node (lf 127005875314855) (lf 9298122875837170237480) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729259986953) (lf 17248698450) (lf 57729259986953) (lf 57729259986953)) (node (lf 9372022478413690945710) (lf 1125981278890573844) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1171471) (lf 7822230214356251344912) (lf 1171471) (lf 1171471)) (node (lf 131403519221931) (lf 9371927876426256826426) (lf 131403519221931) (lf 131403519221931)) (node (lf 981902380739747986) (lf 6124994647185017716744) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 136905775554777) (lf 409626) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10182981059645553156100) (lf 9371909843336049639448) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 135802102669479) (lf 1157507577001721868) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711885001) (lf 7305550241306580729868) (lf 16711885001) (lf 16711885001)) (node (lf 2105593) (lf 135251339690026) (lf 2105593) (lf 2105593))) (node (node (lf 10404224882845128286218) (lf 8855220868584682405918) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1564735) (lf 17248206870) (lf 1564735) (lf 1564735)) (node (lf 1810593) (lf 7748299121773691174926) (lf 1810593) (lf 1810593)) (node (lf 3522857) (lf 9076897078030818508882) (lf 3522857) (lf 3522857)))) (node (node (node (lf 92919001325703) (lf 3408249) (lf 92919001325703) (lf 92919001325703)) (node (lf 11342766217) (lf 7600959373956556062766) (lf 11342766217) (lf 11342766217)) (node (lf 14027432077) (lf 130852689133672) (lf 14027432077) (lf 14027432077)) (node (lf 68727597867093) (lf 9932963860) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 113811198713999) (lf 6641530511643681980440) (lf 113811198713999) (lf 113811198713999)) (node (lf 8781505959783715618958) (lf 9372062994310682837068) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14832803989) (lf 1107960283042889736) (lf 14832803989) (lf 14832803989)) (node (lf 138004481663163) (lf 16778215450) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 1237015) (lf 6862963500321660567580) (lf 1237015) (lf 1237015)) (node (lf 3825541145) (lf 1125988426924900364) (lf 3825541145) (lf 3825541145)) (node (lf 6241869901) (lf 675616911664529420) (lf 6241869901) (lf 6241869901)) (node (lf 3383707) (lf 1098987168514752562) (lf 3383707) (lf 3383707))) (node (node (lf 990879889489035404) (lf 7822257243650597011486) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12819292319) (lf 141303216979994) (lf 12819292319) (lf 12819292319)) (node (lf 16577781959) (lf 78072305106958) (lf 16577781959) (lf 16577781959)) (lf 3391797)))) (node (node (node (node (lf 1204359) (lf 3293511) (lf 1204359) (lf 1204359)) (node (lf 999887088878010510) (lf 8855419026968287068190) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1515681) (lf 945849391041364010) (lf 1515681) (lf 1515681)) (node (lf 15772262573) (lf 1125977980355887118) (lf 15772262573) (lf 15772262573))) (node (node (lf 9597722763) (lf 3441023) (lf 9597722763) (lf 9597722763)) (node (lf 1053944578930204810) (lf 9371783759039157452854) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 7583965263) (lf 9002641686692668473352) (lf 7583965263) (lf 7583965263)) (node (lf 66528440148023) (lf 9224137731262988501014) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 82209907356971112272592904) (lf 7895963151853741735960) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 16174686377) (lf 9372081028500401651824) (lf 16174686377) (lf 16174686377)) (node (lf 122609976631447) (lf 891787499989942280) (lf 122609976631447) (lf 122609976631447)) (node (lf 2089087) (lf 91266444836902) (lf 2089087) (lf 2089087))) (node (node (lf 6715326495144419672198) (lf 9297996768450533867548) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 67623924883483) (lf 1157559254183215118) (lf 67623924883483) (lf 67623924883483)) (node (lf 6376087583) (lf 765688909446594572) (lf 6376087583) (lf 6376087583)) (node (lf 3162391) (lf 134153707094086) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4765048839) (lf 3490133) (lf 4765048839) (lf 4765048839)) (node (lf 1474728) (lf 9371783751342576058408) (lf 1474728) (lf 1474728)) (node (lf 1468220762757849094) (lf 141304022384690) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 1648379043718479918) (lf 1071934784022577166) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 95118293049483) (lf 6715326490739862650896) (lf 95118293049483) (lf 95118293049483)) (node (lf 1450157) (lf 9372080996614564446262) (lf 1450157) (lf 1450157)) (node (lf 16174948497) (lf 666607513386516488) (lf 16174948497) (lf 16174948497)) (node (lf 9372063017957968363734) (lf 9002956946363166375958) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 29139004497941) (lf 8855256894083166552088) (lf 29139004497941) (lf 29139004497941)) (node (lf 16443220149) (lf 1157540562082611208) (lf 16443220149) (lf 16443220149)) (node (lf 8120901717) (lf 1125974681821446152) (lf 8120901717) (lf 8120901717)) (node (lf 9445881521099734106334) (lf 93465468092458) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 7969714099905612644488) (lf 9297915704756752678942) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4094009373) (lf 1157559254585868308) (lf 4094009373) (lf 4094009373)) (node (lf 9371950412022486253726) (lf 134149814779916) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3490077) (lf 135254024044626) (lf 3490077) (lf 3490077)))) (node (node (node (lf 40133852209157) (lf 3342703) (lf 40133852209157) (lf 40133852209157)) (node (lf 127005875298439) (lf 7822230229749414133804) (lf 127005875298439) (lf 127005875298439)) (node (lf 12101532535098593320968) (lf 17248927854) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 16175194321) (lf 7748398204264028389396) (lf 16175194321) (lf 16175194321))) (node (node (lf 43432789794827) (lf 9371765723749927010320) (lf 43432789794827) (lf 43432789794827)) (node (lf 96218744414351) (lf 9372062984415078187066) (lf 96218744414351) (lf 96218744414351)) (node (lf 1744981) (lf 82472499068936) (lf 1744981) (lf 1744981)) (node (lf 2056315) (lf 135247849472026) (lf 2056315) (lf 2056315))) (node (node (lf 99516339626131) (lf 6420178592157042720796) (lf 99516339626131) (lf 99516339626131)) (node (lf 135801968320663) (lf 88520081686540) (lf 135801968320663) (lf 135801968320663)) (node (lf 67626206978075) (lf 5534689831825006821388) (lf 67626206978075) (lf 67626206978075)) (node (lf 3219847) (lf 9076743933653255077930) (lf 3219847) (lf 3219847))) (node (node (lf 1286173) (lf 7822230222052832739358) (lf 1286173) (lf 1286173)) (node (lf 8523341883) (lf 1107974029086474262) (lf 8523341883) (lf 8523341883)) (node (lf 2105553) (lf 6272568603073497448462) (lf 2105553) (lf 2105553)) (node (lf 3309867) (lf 9076897093423981297774) (lf 3309867) (lf 3309867)))) (node (node (node (lf 110511187435657) (lf 3506553) (lf 110511187435657) (lf 110511187435657)) (node (lf 12416524425) (lf 7896161322331974303790) (lf 12416524425) (lf 12416524425)) (node (lf 1695823) (lf 141304022384744) (lf 1695823) (lf 1695823)) (node (lf 8389566549) (lf 137448886583316) (lf 8389566549) (lf 8389566549))) (node (node (lf 113811198828687) (lf 7895909108658213191704) (lf 113811198828687) (lf 113811198828687)) (node (lf 3288719377) (lf 9371909873022863589454) (lf 3288719377) (lf 3288719377)) (node (lf 48934106587159) (lf 7305676339897124077576) (lf 48934106587159) (lf 48934106587159)) (node (lf 9372081034554964132026) (lf 1126015363751493658) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 47832447049751) (lf 7822203199355556839452) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416639145) (lf 1157507577135939598) (lf 12416639145) (lf 12416639145)) (node (lf 8389369941) (lf 8781325796003048243212) (lf 8389369941) (lf 8389369941)) (node (lf 3293449) (lf 15972810802) (lf 3293449) (lf 3293449))) (node (node (lf 1302559) (lf 9297996769550045495326) (lf 1302559) (lf 1302559)) (node (lf 17114325151) (lf 141304022384666) (lf 17114325151) (lf 17114325151)) (node (lf 8121098345) (lf 91268994875406) (lf 8121098345) (lf 8121098345)) (lf 3359031)))) (node (node (node (node (lf 1409359877) (lf 3457353) (lf 1409359877) (lf 1409359877)) (node (lf 1318945) (lf 9298239963929923944478) (lf 1318945) (lf 1318945)) (node (lf 2105505) (lf 1125993376136511530) (lf 2105505) (lf 2105505)) (node (lf 16980222125) (lf 9002902898769591320590) (lf 16980222125) (lf 16980222125))) (node (node (lf 1155085) (lf 5829855753602429288464) (lf 1155085) (lf 1155085)) (node (lf 11068316686594672508940) (lf 7896134305132256542774) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 7583965257) (lf 5534662808028219293704) (lf 7583965257) (lf 7583965257)) (node (lf 1684415537855774774) (lf 1098960780235522070) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 79724190736521) (lf 7600842268271616311320) (lf 79724190736521) (lf 79724190736521)) (node (lf 168228903354419) (lf 725156514947497992) (lf 168228903354419) (lf 168228903354419)) (node (lf 135804653068487) (lf 9127657480) (lf 135804653068487) (lf 135804653068487)) (node (lf 115457138711704186097745982) (lf 9002902911963730853926) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 7896026205551489900678) (lf 9371873816738053865500) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 104466222637226) (lf 747686058761961492) (lf 104466222637226) (lf 104466222637226)) (node (lf 6375989279) (lf 891789696731332620) (lf 6375989279) (lf 6375989279)) (node (lf 3375385) (lf 9002956972751445442630) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13355786375) (lf 3375457) (lf 13355786375) (lf 13355786375)) (node (lf 1324087980348211239) (lf 9371864816135868874792) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 127008023060679) (lf 1157540566243360838) (lf 127008023060679) (lf 127008023060679)) (node (lf 132507191861423) (lf 9076897040647423164430) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 112710479126669) (lf 7822131135164449013776) (lf 112710479126669) (lf 112710479126669)) (node (lf 1433647) (lf 8043708259921224646714) (lf 1433647) (lf 1433647)) (node (lf 185823505580115) (lf 81372987424776) (lf 185823505580115) (lf 185823505580115)) (node (lf 9372063017957162926262) (lf 9076897045045469675542) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 46732801155093) (lf 8043618169236979400728) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339772796967) (lf 1098966828892192776) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120901657) (lf 9076897037348888281096) (lf 8120901657) (lf 8120901657)) (node (lf 9445881518900173848766) (lf 7748524317148222898218) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 32437673631771) (lf 9371720695450234617886) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685107373) (lf 141297310711830) (lf 12685107373) (lf 12685107373)) (node (lf 1827037) (lf 8781596011980690964492) (lf 1827037) (lf 1827037)) (node (lf 3490079) (lf 134156391448686) (lf 3490079) (lf 3490079)))) (node (node (node (lf 40134926016521) (lf 3482023) (lf 40134926016521) (lf 40134926016521)) (node (lf 1035927981128999046) (lf 7600878309163263246382) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 14027399305) (lf 17248993398) (lf 14027399305) (lf 14027399305)) (node (lf 16846332147) (lf 945837291111596052) (lf 16846332147) (lf 16846332147))) (node (node (lf 81605370723237347941498886) (lf 8855337954478412857360) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 105015105872015) (lf 8855392028460266979400) (lf 105015105872015) (lf 105015105872015)) (node (lf 14564368595) (lf 765686706262458376) (lf 14564368595) (lf 14564368595)) (node (lf 69827243499579) (lf 1071965570347876378) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 117108525703317) (lf 7526983236581629083676) (lf 117108525703317) (lf 117108525703317)) (node (lf 1107986675685179542) (lf 1157540562351046668) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 138003542139091) (lf 7305577262904345001996) (lf 138003542139091) (lf 138003542139091)) (node (lf 3318163) (lf 9003083058147849257002) (lf 3318163) (lf 3318163))) (node (node (lf 51129237069837) (lf 7822239229252087496734) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228243487) (lf 17247387674) (lf 4228243487) (lf 4228243487)) (node (lf 1990887) (lf 7748308128972945932302) (lf 1990887) (lf 1990887)) (lf 3506477))) (node (node (node (lf 900803498022609030) (lf 3277179) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 10994520702001000833034) (lf 9371909855430677545006) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 114912858267791) (lf 1157562559563251828) (lf 114912858267791) (lf 114912858267791)) (node (lf 134706483601589) (lf 1107966880113295380) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 7600842271574581174410) (lf 6420178589958019465240) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 7583703085) (lf 9150666041026793046100) (lf 7583703085) (lf 7583703085)) (node (lf 47834326425623) (lf 9002776794681489833992) (lf 47834326425623) (lf 47834326425623)) (node (lf 14020102025499227619420) (lf 1099009158747635738) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 87421443301523) (lf 6862999529118679597084) (lf 87421443301523) (lf 87421443301523)) (node (lf 12416622745) (lf 765700456868823054) (lf 12416622745) (lf 12416622745)) (node (lf 8389369885) (lf 891789696731136012) (lf 8389369885) (lf 8389369885)) (node (lf 3293453) (lf 115455700910130) (lf 3293453) (lf 3293453))) (node (node (lf 52231030431771) (lf 7822347315643144585246) (lf 52231030431771) (lf 52231030431771)) (node (lf 466993) (lf 141298384650278) (lf 466993) (lf 466993)) (node (lf 66528037642313) (lf 7748398200965493506062) (lf 66528037642313) (lf 66528037642313)) (lf 3350935)))) (node (node (node (node (lf 1543577607) (lf 3490125) (lf 1543577607) (lf 1543577607)) (node (lf 270353) (lf 7822203205952626606120) (lf 270353) (lf 270353)) (node (lf 1671368) (lf 2105394) (lf 1671368) (lf 1671368)) (node (lf 138554170245292) (lf 9530310670) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 42333143965709) (lf 7822104113566684741648) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879686315) (lf 7896161326730020814902) (lf 11879686315) (lf 11879686315)) (node (lf 14027448521) (lf 7305550239107557474312) (lf 14027448521) (lf 14027448521)) (node (lf 136905775440055) (lf 9002902903167637831702) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 7674638256168252850312) (lf 6715425574329711493144) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 31339638579221) (lf 725160912994074632) (lf 31339638579221) (lf 31339638579221)) (node (lf 8191327264458147414166) (lf 137448081276936) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204578889919) (lf 130853024677926) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 31337759301641) (lf 9150566931048665137180) (lf 31337759301641) (lf 31337759301641)) (node (lf 137451571470506) (lf 10805739540) (lf 137451571470506) (lf 137451571470506)) (node (lf 17114587355) (lf 1107962482066341900) (lf 17114587355) (lf 17114587355)) (node (lf 3490073) (lf 1107994367903989830) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11208417415) (lf 3490145) (lf 11208417415) (lf 11208417415)) (node (lf 100617059377319) (lf 7896161319033439420456) (lf 100617059377319) (lf 100617059377319)) (node (lf 1035941177416278150) (lf 1098987171535028294) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 9372026984762366017710) (lf 9932324884) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 918820095555379338) (lf 7379481334988652527632) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 61026049810471) (lf 8043744288718243676218) (lf 61026049810471) (lf 61026049810471)) (node (lf 133605361361107) (lf 9002677715489687502856) (lf 133605361361107) (lf 133605361361107)) (node (lf 113643749955258445950943288) (lf 945849385739436058) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 46732801122309) (lf 9371873814539030609944) (lf 46732801122309) (lf 46732801122309)) (node (lf 65424633258007) (lf 725157614727577612) (lf 65424633258007) (lf 65424633258007)) (node (lf 14564384921) (lf 5534662810227242549260) (lf 14564384921) (lf 14564384921)) (node (lf 1056889) (lf 115460130095146) (lf 1056889) (lf 1056889))) (node (node (lf 32437673615371) (lf 7600842271570151194654) (lf 32437673615371) (lf 32437673615371)) (node (lf 16980091061) (lf 88520752775190) (lf 16980091061) (lf 16980091061)) (node (lf 1826977) (lf 6272559595874242691086) (lf 1826977) (lf 1826977)) (node (lf 3227943) (lf 137455463252086) (lf 3227943) (lf 3227943)))) (node (node (node (lf 79791760605864921497911300) (lf 3252619) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727649128457) (lf 9371765740242601426990) (lf 57727649128457) (lf 57727649128457)) (node (lf 182525104881741) (lf 141301337882706) (lf 182525104881741) (lf 182525104881741)) (node (lf 16846315731) (lf 7748524305053594992660) (lf 16846315731) (lf 16846315731))) (node (node (lf 113809185431691) (lf 9372026932528314974224) (lf 113809185431691) (lf 113809185431691)) (node (lf 7010555477762724118670) (lf 9372026963314640552008) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 134704470319253) (lf 945830694041632776) (lf 134704470319253) (lf 134704470319253)) (node (lf 139105067163867) (lf 851994) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 954848893111279762) (lf 8043492070646436053020) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 3825655833) (lf 1071933685786066956) (lf 3825655833) (lf 3825655833)) (node (lf 137453853442267) (lf 8781316788803793485836) (lf 137453853442267) (lf 137453853442267)) (node (lf 3449251) (lf 13288128562) (lf 3449251) (lf 3449251))) (node (node (lf 85837127663781805736280076) (lf 9150404802561591132190) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12819325103) (lf 115459526115354) (lf 12819325103) (lf 12819325103)) (node (lf 23891705960) (lf 765690004797341710) (lf 23891705960) (lf 23891705960)) (lf 3227955))) (node (node (node (lf 1138699) (lf 3391869) (lf 1138699) (lf 1138699)) (node (lf 1342104577880973322) (lf 7896026217641687826484) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 1071978771065200838) (lf 630578716367486984) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 139104664330421) (lf 1098960780235325462) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 9346855575561) (lf 7600770210677578252312) (lf 9346855575561) (lf 9346855575561)) (node (lf 11879702701) (lf 9298276023513268551766) (lf 11879702701) (lf 11879702701)) (node (lf 103367511432038939215052822) (lf 945830694041829384) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 14020102025498824769596) (lf 1126034055449444378) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 100615985504407) (lf 7896026204447548293148) (lf 100615985504407) (lf 100615985504407)) (node (lf 16711622809) (lf 10805690382) (lf 16711622809) (lf 16711622809)) (node (lf 16980353237) (lf 1098955282677186572) (lf 16980353237) (lf 16980353237)) (node (lf 3408145) (lf 137447141605426) (lf 3408145) (lf 3408145))) (node (node (lf 86440483642843358226989070) (lf 9371873817837565493278) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1564849) (lf 945847192018108454) (lf 1564849) (lf 1564849)) (node (lf 1958123) (lf 9224137726864941989902) (lf 1958123) (lf 1958123)) (lf 3473729))))) (node (node (node (node (node (lf 90117) (lf 3211591) (lf 90117) (lf 90117)) (node (lf 105014031999119) (lf 8855401012569777553438) (lf 105014031999119) (lf 105014031999119)) (node (lf 1548449) (lf 141298653085738) (lf 1548449) (lf 1548449)) (node (lf 16846250155) (lf 1071934784022134798) (lf 16846250155) (lf 16846250155))) (node (node (lf 2885804043) (lf 3359103) (lf 2885804043) (lf 2885804043)) (node (lf 837765199746654346) (lf 9372026952319524274228) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1071978770998018190) (lf 7748263089678137262088) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1135043461982617780) (lf 93468555034646) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 44531361882121) (lf 9297870665461944008728) (lf 44531361882121) (lf 44531361882121)) (node (lf 11879686289) (lf 9372063002007264231514) (lf 11879686289) (lf 11879686289)) (node (lf 119311441649815) (lf 1125974681821003784) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980549821) (lf 9224137740059081523238) (lf 16980549821) (lf 16980549821))) (node (node (lf 100615985488019) (lf 8043618171436002656284) (lf 100615985488019) (lf 100615985488019)) (node (lf 32439015923739) (lf 1071945231530573838) (lf 32439015923739) (lf 32439015923739)) (node (lf 1826911) (lf 765688905822715916) (lf 1826911) (lf 1826911)) (node (lf 3178773) (lf 115462009143366) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4764852231) (lf 3342675) (lf 4764852231) (lf 4764852231)) (node (lf 12148121769) (lf 9297978760649094119464) (lf 12148121769) (lf 12148121769)) (node (lf 12027664488512367419398) (lf 141303619682354) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 62129856700463) (lf 9002956941965119864846) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 81000834017446539126980612) (lf 6862891436130552741904) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915460059277) (lf 9371927874227233570870) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027432081) (lf 9076437670186895654920) (lf 14027432081) (lf 14027432081)) (node (lf 140204310323383) (lf 135249997512726) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 115458788458643) (lf 7600878297068635340824) (lf 115458788458643) (lf 115458788458643)) (node (lf 12416622741) (lf 891801246032773128) (lf 12416622741) (lf 12416622741)) (node (lf 5973401685) (lf 1071931485487693832) (lf 5973401685) (lf 5973401685)) (node (lf 140204310388927) (lf 9002956955159259398182) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 84122774184073) (lf 6715371534432717832222) (lf 84122774184073) (lf 84122774184073)) (node (lf 8389107771) (lf 141297177133076) (lf 8389107771) (lf 8389107771)) (node (lf 17114587343) (lf 115458116829196) (lf 17114587343) (lf 17114587343)) (node (lf 3375389) (lf 14093713490) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13745036271623) (lf 3244399) (lf 13745036271623) (lf 13745036271623)) (node (lf 127004935774343) (lf 9371909852132142661672) (lf 127004935774343) (lf 127004935774343)) (node (lf 12101532535098593321030) (lf 1319016) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 13577380161132323012656) (lf 91269397528596) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 25840603766799) (lf 7379517363785671557136) (lf 25840603766799) (lf 25840603766799)) (node (lf 97318524477583) (lf 9298239979323086733370) (lf 97318524477583) (lf 97318524477583)) (node (lf 1089988771796639890) (lf 6272568599774962565128) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 1153058410315284696) (lf 115454224252954) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 86321931657363) (lf 9372026936926361485336) (lf 86321931657363) (lf 86321931657363)) (node (lf 105015642742935) (lf 88520081489932) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564270233) (lf 78074720927756) (lf 14564270233) (lf 14564270233)) (node (lf 2105585) (lf 137450362978346) (lf 2105585) (lf 2105585))) (node (node (lf 10404368998033204142090) (lf 9371729702649489375262) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 4228341815) (lf 141297311350806) (lf 4228341815) (lf 4228341815)) (node (lf 1777873) (lf 666610817155891214) (lf 1777873) (lf 1777873)) (node (lf 3195179) (lf 9224471030620763357266) (lf 3195179) (lf 3195179)))) (node (node (node (lf 110511187370119) (lf 3424633) (lf 110511187370119) (lf 110511187370119)) (node (lf 97318121824393) (lf 7822347324439237607470) (lf 97318121824393) (lf 97318121824393)) (node (lf 1810637) (lf 141303619682408) (lf 1810637) (lf 1810637)) (node (lf 68727597867061) (lf 130851816718356) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 96217938911371) (lf 6715317487938654404632) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781505959233624260750) (lf 9372081008709192351820) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443416725) (lf 1125974681820807176) (lf 16443416725) (lf 16443416725)) (node (lf 9372081034555501134042) (lf 115455700910106) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 30238650343447) (lf 8043555121041219354652) (lf 30238650343447) (lf 30238650343447)) (node (lf 8120639529) (lf 725160913396727822) (lf 8120639529) (lf 8120639529)) (node (lf 8389369947) (lf 6272568601973985820684) (lf 8389369947) (lf 8389369947)) (node (lf 3178761) (lf 1126008766681628722) (lf 3178761) (lf 3178761))) (node (node (lf 990895282853224596) (lf 8043618172535514284062) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 17114325175) (lf 134151224066074) (lf 17114325175) (lf 17114325175)) (node (lf 16577781927) (lf 1107963581577773070) (lf 16577781927) (lf 16577781927)) (lf 3424565)))) (node (node (node (node (lf 1204363) (lf 3342663) (lf 1204363) (lf 1204363)) (node (lf 999903581619609750) (lf 9150566932148176764958) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 2105529) (lf 141298653528106) (lf 2105529) (lf 2105529)) (node (lf 16980517069) (lf 108861181181966) (lf 16980517069) (lf 16980517069))) (node (node (lf 11476770955) (lf 3473791) (lf 11476770955) (lf 11476770955)) (node (lf 1053944579064422538) (lf 9371846809433940754486) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 5436465169) (lf 9076428662987640897544) (lf 5436465169) (lf 5436465169)) (node (lf 69826975031351) (lf 10066739222) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 82209907429036952849072140) (lf 9297915701458217795608) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16174686353) (lf 9372081032898448162936) (lf 16174686353) (lf 16174686353)) (node (lf 135804116164807) (lf 9002902895471056437256) (lf 135804116164807) (lf 135804116164807)) (node (lf 69827243729007) (lf 1098969576328544294) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 7895918115861830975622) (lf 9371783744745506291740) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 94905178124558541550600218) (lf 1107974028549603342) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8523604055) (lf 8781415867995595816972) (lf 8523604055) (lf 8523604055)) (node (lf 3211543) (lf 135253218738246) (lf 3211543) (lf 3211543)))) (node (node (node (lf 9597689991) (lf 3359063) (lf 9597689991) (lf 9597689991)) (node (lf 1474732) (lf 7822320299542938452008) (lf 1474732) (lf 1474732)) (node (lf 118211393167559) (lf 13288874054) (lf 118211393167559) (lf 118211393167559)) (node (lf 1648386740299874350) (lf 1107963581578412046) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 112710479093899) (lf 6862900443329807499280) (lf 112710479093899) (lf 112710479093899)) (node (lf 12684992653) (lf 8043681238323460374586) (lf 12684992653) (lf 12684992653)) (node (lf 1728595) (lf 6272559592575707807752) (lf 1728595) (lf 1728595)) (node (lf 9372063017957968363702) (lf 1071939182069088278) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 46731190542357) (lf 9150404799263056248856) (lf 46731190542357) (lf 46731190542357)) (node (lf 16443154581) (lf 88519813693448) (lf 16443154581) (lf 16443154581)) (node (lf 5973385241) (lf 9003083039456151584776) (lf 5973385241) (lf 5973385241)) (node (lf 9445881521099734106302) (lf 1071950177184923690) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 7969822190145161576596) (lf 9371702681051725103134) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8389107757) (lf 1107974028952256532) (lf 8389107757) (lf 8389107757)) (node (lf 778329) (lf 135249326424076) (lf 778329) (lf 778329)) (node (lf 3359007) (lf 15972810856) (lf 3359007) (lf 3359007)))) (node (node (node (lf 40134925950981) (lf 3408241) (lf 40134925950981) (lf 40134925950981)) (node (lf 819750800968704134) (lf 8043618180232095678508) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 14027399367) (lf 16375881844) (lf 14027399367) (lf 14027399367)) (node (lf 16175194289) (lf 9076563777573532024852) (lf 16175194289) (lf 16175194289))) (node (node (lf 43433863667727) (lf 8043618164838932889616) (lf 43433863667727) (lf 43433863667727)) (node (lf 131403384971431) (lf 9372080998813587701818) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327135158293) (lf 7748308125674411048968) (lf 64327135158293) (lf 64327135158293)) (node (lf 69827377979483) (lf 13288128538) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 117108525670547) (lf 6641539521041959993372) (lf 117108525670547) (lf 117108525670547)) (node (lf 855785096552431766) (lf 891801246301208588) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 52232909905947) (lf 666609712409772044) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227907) (lf 1071950177185366058) (lf 3227907) (lf 3227907))) (node (node (lf 15944730714125) (lf 7896017198347805163550) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228309039) (lf 1157560354231730198) (lf 4228309039) (lf 4228309039)) (node (lf 1712289) (lf 675618012786769934) (lf 1712289) (lf 1712289)) (lf 3326251))) (node (node (node (lf 110512261177481) (lf 3187075) (lf 110512261177481) (lf 110512261177481)) (node (lf 828759099802173576) (lf 9298113871936450363438) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 44535523106831) (lf 1108016361022341230) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389566517) (lf 945837292588253204) (lf 8389566517) (lf 8389566517))) (node (node (lf 6420178585566483398790) (lf 8043483061248158040088) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 7583703087) (lf 9371927887421373104206) (lf 7583703087) (lf 7583703087)) (node (lf 65427317907539) (lf 93467615510536) (lf 65427317907539) (lf 65427317907539)) (node (lf 9298289549712696230074) (lf 130849266532378) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10256777031044749778950) (lf 9150368772665060474908) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12416639129) (lf 88520215707662) (lf 12416639129) (lf 12416639129)) (node (lf 6241820701) (lf 9224047653772882788364) (lf 6241820701) (lf 6241820701)) (node (lf 3326217) (lf 16375513138) (lf 3326217) (lf 3326217))) (node (node (lf 17044242358287) (lf 9371783745845017919518) (lf 17044242358287) (lf 17044242358287)) (node (lf 9371806279240076607646) (lf 765703206922960934) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 7584161865) (lf 765690005334343694) (lf 7584161865) (lf 7584161865)) (lf 3424567)))) (node (node (node (node (lf 1409392645) (lf 3490121) (lf 1409392645) (lf 1409392645)) (node (lf 270367) (lf 9372026940224896368670) (lf 270367) (lf 270367)) (node (lf 9445588753034933305504) (lf 1157562554597195818) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 138554573144268) (lf 9076689875064563744782) (lf 138554573144268) (lf 138554573144268))) (node (node (lf 15944059559941) (lf 6420151563962208682000) (lf 15944059559941) (lf 15944059559941)) (node (lf 11068316686594672508940) (lf 8855364996966898057270) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 5436416017) (lf 6124958618387998687240) (lf 5436416017) (lf 5436416017)) (node (lf 140204444672231) (lf 108861718052886) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 114908697059465) (lf 7822203197156533583896) (lf 114908697059465) (lf 114908697059465)) (node (lf 168229171789875) (lf 1157502079175065608) (lf 168229171789875) (lf 168229171789875)) (node (lf 122609976533143) (lf 130851011411976) (lf 122609976533143) (lf 122609976533143)) (node (lf 115457138711701987074490430) (lf 9224263840848648126502) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 7896026205551422750854) (lf 8043735265026314502172) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1126004373065261226) (lf 88520618557460) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 8523603999) (lf 9395650572) (lf 8523603999) (lf 8523603999)) (node (lf 3408153) (lf 9224317901636362715206) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10134610055) (lf 3408225) (lf 10134610055) (lf 10134610055)) (node (lf 1324083581899038726) (lf 7822347321140702724136) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 118210990497927) (lf 108862456528966) (lf 118210990497927) (lf 118210990497927)) (node (lf 140203773485263) (lf 675621309711040532) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 112711552868493) (lf 7895918111459421437968) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941189349415) (lf 9298086856935755857978) (lf 26941189349415) (lf 26941189349415)) (node (lf 185823505596499) (lf 7748299118475156291592) (lf 185823505596499) (lf 185823505596499)) (node (lf 9372058511608756486326) (lf 11140382746) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 29139004465157) (lf 7896134288639582126104) (lf 29139004465157) (lf 29139004465157)) (node (lf 34638307680295) (lf 1157559253780561928) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564384981) (lf 9224470989938833129480) (lf 14564384981) (lf 14564384981)) (node (lf 2105473) (lf 891806191687614506) (lf 2105473) (lf 2105473))) (node (node (lf 50029859676187) (lf 6715398556030482104350) (lf 50029859676187) (lf 50029859676187)) (node (lf 16980091067) (lf 747686058896179222) (lf 16980091067) (lf 16980091067)) (node (lf 1827033) (lf 9002956940865608237068) (lf 1827033) (lf 1827033)) (node (lf 3522847) (lf 135255903092846) (lf 3522847) (lf 3522847)))) (node (node (node (lf 40134926082057) (lf 3506545) (lf 40134926082057) (lf 40134926082057)) (node (lf 1035927981531652230) (lf 7822239238048180518958) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14564270217) (lf 16778535034) (lf 14564270217) (lf 14564270217)) (node (lf 16443662547) (lf 81370840186900) (lf 16443662547) (lf 16443662547))) (node (node (lf 81605370723245044522893318) (lf 9298059812248247402512) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 131404458746023) (lf 9150539933640156676168) (lf 131404458746023) (lf 131404458746023)) (node (lf 14832804051) (lf 74770146344968) (lf 14832804051) (lf 14832804051)) (node (lf 1702428837122097210) (lf 1098987168514752538) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 117110136316053) (lf 7600770212876601507868) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076653869361651826838) (lf 141296640262156) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003676356819) (lf 81373255860236) (lf 138003676356819) (lf 138003676356819)) (node (lf 3326211) (lf 9224443987032766529578) (lf 3326211) (lf 3326211))) (node (node (lf 51131384569883) (lf 7896026205547059920926) (lf 51131384569883) (lf 51131384569883)) (node (lf 8523341871) (lf 108862456250394) (lf 8523341871) (lf 8523341871)) (node (lf 1990891) (lf 675618016410648590) (lf 1990891) (lf 1990891)) (lf 3522863))) (node (node (node (lf 900812294115631238) (lf 3309947) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1342104577880981547) (lf 9371927869829187059758) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 131406606491847) (lf 1157562559697469558) (lf 131406606491847) (lf 131406606491847)) (node (lf 139104933028053) (lf 9076897043945958047764) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7600842271574581174406) (lf 6641539518842936737816) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 3288670225) (lf 9372026969911710318676) (lf 3288670225) (lf 3288670225)) (node (lf 65426781003799) (lf 9224137723566407106568) (lf 65426781003799) (lf 65426781003799)) (node (lf 14020102025499227619388) (lf 1108016358136594458) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 100615582834835) (lf 7822230220953321111580) (lf 100615582834835) (lf 100615582834835)) (node (lf 16711622837) (lf 1157518572252381198) (lf 16711622837) (lf 16711622837)) (node (lf 14832853205) (lf 9395453964) (lf 14832853205) (lf 14832853205)) (node (lf 3211535) (lf 1098993765584617522) (lf 3211535) (lf 3211535))) (node (node (lf 34636696838159) (lf 7896134291938117009438) (lf 34636696838159) (lf 34636696838159)) (node (lf 96718788214909369626001440) (lf 891803996489564198) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 66528037642281) (lf 765690008958222350) (lf 66528037642281) (lf 66528037642281)) (lf 3375425)))) (node (node (node (node (lf 2617319431) (lf 3195219) (lf 2617319431) (lf 2617319431)) (node (lf 1319071) (lf 9297942731852075089960) (lf 1319071) (lf 1319071)) (node (lf 1736904) (lf 115459526115378) (lf 1736904) (lf 1736904)) (node (lf 138554572898476) (lf 134149948997646) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 42334217707533) (lf 7895891089861657165840) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879686315) (lf 9371900852629469298742) (lf 11879686315) (lf 11879686315)) (node (lf 16174948559) (lf 78074452492296) (lf 16174948559) (lf 16174948559)) (node (lf 136905775308983) (lf 115458787917846) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 7674638256168252833928) (lf 6862999526919656341528) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 33538661834773) (lf 1157506477221642248) (lf 33538661834773) (lf 33538661834773)) (node (lf 9076798002144061571222) (lf 945830695518486536) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204578824415) (lf 134151559610406) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 48929945346057) (lf 9298140883638609985564) (lf 48929945346057) (lf 48929945346057)) (node (lf 137451705688234) (lf 17248190484) (lf 137451705688234) (lf 137451705688234)) (node (lf 14967070879) (lf 1125976880844259340) (lf 14967070879) (lf 14967070879)) (node (lf 3522841) (lf 1126008766681907270) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13355901063) (lf 3514795) (lf 13355901063) (lf 13355901063)) (node (lf 96218610196615) (lf 8855392010868080934952) (lf 96218610196615) (lf 96218610196615)) (node (lf 1035945575462789254) (lf 1107994370789785670) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 8855513644349823500462) (lf 81370839990292) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 918828891648401546) (lf 7600842263873569800208) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 61026049810447) (lf 8855419042361449857082) (lf 61026049810447) (lf 61026049810447)) (node (lf 120410819158163) (lf 9076464691784659927048) (lf 120410819158163) (lf 120410819158163)) (node (lf 113643749955258445950812216) (lf 1098971775351734298) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10182836931263069331460) (lf 7896161310237346398232) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 65424633159703) (lf 1157503178955145228) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564368585) (lf 6124958620587021942796) (lf 14564368585) (lf 14564368585)) (node (lf 1056881) (lf 11409358890) (lf 1056881) (lf 1056881))) (node (node (lf 50029859659787) (lf 7822203200455068467230) (lf 50029859659787) (lf 50029859659787)) (node (lf 12684992669) (lf 141297310908438) (lf 12684992669) (lf 12684992669)) (node (lf 1810649) (lf 666610813532012558) (lf 1810649) (lf 1810649)) (node (lf 3260711) (lf 1071972167417921618) (lf 3260711) (lf 3260711)))) (node (node (node (lf 79791760605869319544422404) (lf 3277175) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 10920940896786848227336) (lf 8043618181331607306286) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 1495245659191222284) (lf 1071972170840522834) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 1126035163149394130) (lf 891794097059708948) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 96216999387271) (lf 9372080975723843518480) (lf 96216999387271) (lf 96216999387271)) (node (lf 8781505959783715651750) (lf 9372081006510169096264) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16443449557) (lf 74773770223624) (lf 16443449557) (lf 16443449557)) (node (lf 140204578857147) (lf 15972810778) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 954862087250813074) (lf 9297870667660967264284) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 8120639543) (lf 1157555955514064908) (lf 8120639543) (lf 8120639543)) (node (lf 137453719216338) (lf 9002677717688710758412) (lf 137453719216338) (lf 137453719216338)) (node (lf 3482023) (lf 945864778902454322) (lf 3482023) (lf 3482023))) (node (node (lf 85837127663781805736230924) (lf 9371765731446508404766) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12819325087) (lf 10805379098) (lf 12819325087) (lf 12819325087)) (node (lf 16577847527) (lf 78068681228302) (lf 16577847527) (lf 16577847527)) (lf 3277107))) (node (node (node (lf 1006739467) (lf 3416479) (lf 1006739467) (lf 1006739467)) (node (lf 102816082665643) (lf 9371765743541136310324) (lf 102816082665643) (lf 102816082665643)) (node (lf 999913480378695822) (lf 6272523563778688778248) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1135043461982863572) (lf 1107967979624284182) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 26939175854093) (lf 7822131139562495524888) (lf 26939175854093) (lf 26939175854093)) (node (lf 11879702697) (lf 9372081014206750490710) (lf 11879702697) (lf 11879702697)) (node (lf 119311441748167) (lf 74773770420232) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980599029) (lf 1126035154961088538) (lf 16980599029) (lf 16980599029))) (node (node (lf 118208171548823) (lf 9297978754052024352796) (lf 118208171548823) (lf 118208171548823)) (node (lf 1531963) (lf 17248141326) (lf 1531963) (lf 1531963)) (node (lf 14832803997) (lf 1125976880844062732) (lf 14832803997) (lf 14832803997)) (node (lf 3440913) (lf 1099009158747635762) (lf 3440913) (lf 3440913))) (node (node (lf 86441664234464075638292494) (lf 7896161313535881281566) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1564833) (lf 91270270484518) (lf 1564833) (lf 1564833)) (node (lf 2056427) (lf 891790796242960398) (lf 2056427) (lf 2056427)) (lf 3506497))))) (node (node (node (node (node (lf 141837671120900) (lf 3227975) (lf 141837671120900) (lf 141837671120900)) (node (lf 122606218043535) (lf 9298122870339612098590) (lf 122606218043535) (lf 122606218043535)) (node (lf 2105533) (lf 11409825834) (lf 2105533) (lf 2105533)) (node (lf 16980467917) (lf 1098956382189010958) (lf 16980467917) (lf 16980467917))) (node (node (lf 2885902347) (lf 3383707) (lf 2885902347) (lf 2885902347)) (node (lf 1053944579064430763) (lf 9372080995515052818484) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 5436465229) (lf 630578721601978376) (lf 5436465229) (lf 5436465229)) (node (lf 2023543) (lf 765694407004733462) (lf 2023543) (lf 2023543))) (node (node (lf 44533509398537) (lf 9371657641756916432920) (lf 44533509398537) (lf 44533509398537)) (node (lf 16174686381) (lf 9372081016405773746266) (lf 16174686381) (lf 16174686381)) (node (lf 122609976631495) (lf 108860778528776) (lf 122609976631495) (lf 122609976631495)) (node (lf 139104664395965) (lf 891803990382493734) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 118208171532435) (lf 8855274910680699322396) (lf 118208171532435) (lf 118208171532435)) (node (lf 67623924949035) (lf 1157555955648282638) (lf 67623924949035) (lf 67623924949035)) (node (lf 6376087639) (lf 7305676342096147333132) (lf 6376087639) (lf 6376087639)) (node (lf 3277077) (lf 13288407110) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2617434119) (lf 3391829) (lf 2617434119) (lf 2617434119)) (node (lf 12081004712) (lf 9371765736944066543656) (lf 12081004712) (lf 12081004712)) (node (lf 1468216364308684806) (lf 135250735710258) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 69826438094895) (lf 9076743918260092289038) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 95117487743115) (lf 7600761199080276983824) (lf 95117487743115) (lf 95117487743115)) (node (lf 11611234445) (lf 9372026953419035902006) (lf 11611234445) (lf 11611234445)) (node (lf 16174948553) (lf 9224011622776840503304) (lf 16174948553) (lf 16174948553)) (node (lf 140204310192311) (lf 137449020801046) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1220629) (lf 7822239225953552613400) (lf 1220629) (lf 1220629)) (node (lf 16443187381) (lf 10805641224) (lf 16443187381) (lf 16443187381)) (node (lf 8120901719) (lf 1098953083654569992) (lf 8120901719) (lf 8120901719)) (node (lf 140204310257855) (lf 891806189405749290) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 101715094462601) (lf 7822176178857304195102) (lf 101715094462601) (lf 101715094462601)) (node (lf 4094074909) (lf 1157555956050935828) (lf 4094074909) (lf 4094074909)) (node (lf 14966972575) (lf 9396092940) (lf 14966972575) (lf 14966972575)) (node (lf 3391773) (lf 130855977467986) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13745036271621) (lf 3285391) (lf 13745036271621) (lf 13745036271621)) (node (lf 100617059360903) (lf 9372026945722454507560) (lf 100617059360903) (lf 100617059360903)) (node (lf 12101460473106039095304) (lf 2105448) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 111225898279995991730552880) (lf 7305676346494193844244) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 43432789811215) (lf 7822239221555506102288) (lf 43432789811215) (lf 43432789811215)) (node (lf 131403519221927) (lf 9372026955618059157562) (lf 131403519221927) (lf 131403519221927)) (node (lf 1089990970819895442) (lf 675614714251886600) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 1153058410315055288) (lf 6979731482) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 99516071190675) (lf 9372080980121890029592) (lf 99516071190675) (lf 99516071190675)) (node (lf 135802505322663) (lf 747686058225090572) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711884953) (lf 7748272099076415275020) (lf 16711884953) (lf 16711884953)) (node (lf 3162371) (lf 945849387216158762) (lf 3162371) (lf 3162371))) (node (node (lf 10404369013426366930954) (lf 6715425577628246376478) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 4228341807) (lf 1157555956185153558) (lf 4228341807) (lf 4228341807)) (node (lf 2105561) (lf 9076464695083194810382) (lf 2105561) (lf 2105561)) (node (lf 3244331) (lf 1108016358136594536) (lf 3244331) (lf 3244331)))) (node (node (node (lf 110512261111943) (lf 3449251) (lf 110512261111943) (lf 110512261111943)) (node (lf 101716168335497) (lf 9298086850338686091310) (lf 101716168335497) (lf 101716168335497)) (node (lf 14832738445) (lf 135250735710312) (lf 14832738445) (lf 14832738445)) (node (lf 8121131061) (lf 134150351650836) (lf 8121131061) (lf 8121131061))) (node (node (lf 113810124955787) (lf 6862891440528599253016) (lf 113810124955787) (lf 113810124955787)) (node (lf 3288719405) (lf 7896161339924160348238) (lf 3288719405) (lf 3288719405)) (node (lf 9003002018649834406036) (lf 91268592222216) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9372081034555501134010) (lf 1071972167417741338) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 47830836387863) (lf 9297933718055750565916) (lf 47830836387863) (lf 47830836387863)) (node (lf 8120639513) (lf 1157506477624295438) (lf 8120639513) (lf 8120639513)) (node (lf 6241869853) (lf 675616913275142156) (lf 6241869853) (lf 6241869853)) (node (lf 3211529) (lf 14093533234) (lf 3211529) (lf 3211529))) (node (node (lf 990895282853224588) (lf 8855274911780210950174) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12819226783) (lf 141303619682330) (lf 12819226783) (lf 12819226783)) (node (lf 15503777959) (lf 1125977980355690510) (lf 15503777959) (lf 15503777959)) (lf 3473717)))) (node (node (node (node (lf 9799024774) (lf 3408201) (lf 9799024774) (lf 9799024774)) (node (lf 999903581619609742) (lf 9298140884738121613342) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1450145) (lf 1071950180607967274) (lf 1450145) (lf 1450145)) (node (lf 16980517037) (lf 7748524301755060109326) (lf 16980517037) (lf 16980517037))) (node (node (lf 11476787339) (lf 3506559) (lf 11476787339) (lf 11476787339)) (node (lf 1417261) (lf 9371864823832450269238) (lf 1417261) (lf 1417261)) (node (lf 7583965261) (lf 9224002615577585745928) (lf 7583965261) (lf 7583965261)) (node (lf 1684415537923153974) (lf 945838390623223830) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 82209907429036952849072136) (lf 9371702677753190219800) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 32439284441139) (lf 17247830049) (lf 32439284441139) (lf 32439284441139)) (node (lf 118211661586583) (lf 9224263824355973709832) (lf 118211661586583) (lf 118211661586583)) (node (lf 69826975227999) (lf 108862791794726) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 7896026205551489900690) (lf 8043699236229295472668) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 138001394393259) (lf 1157560353694859278) (lf 138001394393259) (lf 138001394393259)) (node (lf 6376054815) (lf 9002776796880513089548) (lf 6376054815) (lf 6376054815)) (node (lf 3277079) (lf 137452242026566) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10134560903) (lf 3424599) (lf 10134560903) (lf 10134560903)) (node (lf 1368103) (lf 8855337967672552390696) (lf 1368103) (lf 1368103)) (node (lf 127007486189767) (lf 17248600134) (lf 127007486189767) (lf 127007486189767)) (node (lf 132507192058063) (lf 1125977980356329486) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 112711552835723) (lf 7379409277394614468624) (lf 112711552835723) (lf 112711552835723)) (node (lf 1548461) (lf 8043699252721969889338) (lf 1548461) (lf 1548461)) (node (lf 50033618231379) (lf 666607514997129224) (lf 50033618231379) (lf 50033618231379)) (node (lf 9372063017957968232630) (lf 1107967979624923158) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 29138736029701) (lf 9297978751853001097240) (lf 29138736029701) (lf 29138736029701)) (node (lf 1098981675520925844) (lf 141296371826696) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 8120901705) (lf 9076870015751124008968) (lf 8120901705) (lf 8120901705)) (node (lf 9445881521099733975230) (lf 1098971775351799850) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 7969822190145161576584) (lf 6862963501421172195358) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8389107741) (lf 1157560354097512468) (lf 8389107741) (lf 8389107741)) (node (lf 761937) (lf 137448349712396) (lf 761937) (lf 761937)) (node (lf 3408159) (lf 16509747304) (lf 3408159) (lf 3408159)))) (node (node (node (lf 22541666230281) (lf 3441009) (lf 22541666230281) (lf 22541666230281)) (node (lf 1035927981531660455) (lf 9372026947921477763116) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 14564270279) (lf 17248977012) (lf 14564270279) (lf 14564270279)) (node (lf 1153054011731607728) (lf 891794094777843732) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 81604190059559036492267526) (lf 7600959357463881646096) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 131404458746027) (lf 8855365006862502707272) (lf 131404458746027) (lf 131404458746027)) (node (lf 102762974726248130400632852) (lf 675614717875765256) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69827377979451) (lf 945864778902454298) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 117110136283283) (lf 6715326497336932417564) (lf 117110136283283) (lf 117110136283283)) (node (lf 1107989974287311014) (lf 10805673996) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 67626341195803) (lf 6272559594774731063308) (lf 67626341195803) (lf 67626341195803)) (node (lf 3260675) (lf 1098971775352242218) (lf 3260675) (lf 3260675))) (node (node (lf 33537051025429) (lf 8043591150937750011934) (lf 33537051025429) (lf 33537051025429)) (node (lf 4228309023) (lf 91270269943834) (lf 4228309023) (lf 4228309023)) (node (lf 9445732885817342951584) (lf 7305586271203111387150) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3391789))) (node (node (node (lf 110512261243017) (lf 3219847) (lf 110512261243017) (lf 110512261243017)) (node (lf 1400875) (lf 9371900848231422787630) (lf 1400875) (lf 1400875)) (node (lf 61028197523471) (lf 1157562559160598638) (lf 61028197523471) (lf 61028197523471)) (node (lf 136905641320661) (lf 9224317874148572020756) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 7600770206283894702214) (lf 9371648634557661675544) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3288703017) (lf 9372026966613175435342) (lf 3288703017) (lf 3288703017)) (node (lf 52232641470487) (lf 7748398197666958622728) (lf 52232641470487) (lf 52232641470487)) (node (lf 9372076526007534436538) (lf 135247849914394) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 10256777044238889312262) (lf 9297942725255005323292) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 16711622839) (lf 747686058359308302) (lf 16711622839) (lf 16711622839)) (node (lf 8389369933) (lf 765688905285713932) (lf 8389369933) (lf 8389369933)) (node (lf 3391755) (lf 16509747250) (lf 3391755) (lf 3391755))) (node (node (lf 52228882915351) (lf 7600959365160463040542) (lf 52228882915351) (lf 52228882915351)) (node (lf 516153) (lf 1157518573862993958) (lf 516153) (lf 516153)) (node (lf 7584161833) (lf 7305676343195658960910) (lf 7584161833) (lf 7584161833)) (lf 3522871)))) (node (node (node (node (lf 1105927) (lf 3539273) (lf 1105927) (lf 1105927)) (node (lf 270365) (lf 9372062969021915398174) (lf 270365) (lf 270365)) (node (lf 14295867593) (lf 108862456250418) (lf 14295867593) (lf 14295867593)) (node (lf 138554573144236) (lf 9224263827654508593166) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 42332338626565) (lf 6715299469142098378768) (lf 42332338626565) (lf 42332338626565)) (node (lf 1351112876580225036) (lf 9298086854736732602422) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 7583965201) (lf 6272532570977943535624) (lf 7583965201) (lf 7583965201)) (node (lf 140204444672183) (lf 7748524306153106620438) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 7674566190327676371080) (lf 7895990173451506008088) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 168229171806259) (lf 725157614459142152) (lf 168229171806259) (lf 168229171806259)) (node (lf 135804116066455) (lf 134149546344456) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204578889967) (lf 115459861659686) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 1253401) (lf 9371900838335818137628) (lf 1253401) (lf 1253401)) (node (lf 137451705696443) (lf 891801246838079508) (lf 137451705696443) (lf 137451705696443)) (node (lf 14967070935) (lf 76972793675788) (lf 14967070935) (lf 14967070935)) (node (lf 3424537) (lf 1071965570348154950) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208351879) (lf 3440993) (lf 11208351879) (lf 11208351879)) (node (lf 1324087979945549830) (lf 9298086847040151207976) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 118211393151111) (lf 141300532576326) (lf 118211393151111) (lf 118211393151111)) (node (lf 140203773255855) (lf 82473304375316) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 112711552966797) (lf 8043492064049366286352) (lf 112711552966797) (lf 112711552966797)) (node (lf 34637770743847) (lf 9371873833230728282170) (lf 34637770743847) (lf 34637770743847)) (node (lf 120410953392339) (lf 666607518621007880) (lf 120410953392339) (lf 120410953392339)) (node (lf 2039929) (lf 891806189405683738) (lf 2039929) (lf 2039929))) (node (node (lf 46731190509573) (lf 8855364980474223640600) (lf 46731190509573) (lf 46731190509573)) (node (lf 30239992635415) (lf 1107974028146950152) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564384969) (lf 9224479997138087886856) (lf 14564384969) (lf 14564384969)) (node (lf 1056895) (lf 9002902914162754109482) (lf 1056895) (lf 1056895))) (node (node (lf 32437539397643) (lf 6862972508620426952734) (lf 32437539397643) (lf 32437539397643)) (node (lf 12685058221) (lf 1157516373765963798) (lf 12685058221) (lf 12685058221)) (node (lf 1827025) (lf 9076743917160580661260) (lf 1827025) (lf 1827025)) (node (lf 3162407) (lf 135256305746036) (lf 3162407) (lf 3162407)))) (node (node (node (lf 79790579942186610048679940) (lf 3539313) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1384489) (lf 7896026214343152943150) (lf 1384489) (lf 1384489)) (node (lf 972891882211819656) (lf 17249026170) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16846348531) (lf 1107966880112853012) (lf 16846348531) (lf 16846348531))) (node (node (lf 87420906365067) (lf 7822347307946563190800) (lf 87420906365067) (lf 87420906365067)) (node (lf 131403384938639) (lf 8855401035659521736776) (lf 131403384938639) (lf 131403384938639)) (node (lf 16443416787) (lf 891787497707880456) (lf 16443416787) (lf 16443416787)) (node (lf 1702429936633724986) (lf 1126008766681628698) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 117110136348821) (lf 7822131141761518780444) (lf 117110136348821) (lf 117110136348821)) (node (lf 1107989974220062870) (lf 1071933684510367756) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 122060556427474) (lf 7748299120674179547148) (lf 122060556427474) (lf 122060556427474)) (node (lf 3350935) (lf 9076897056040585953322) (lf 3350935) (lf 3350935))) (node (node (lf 51131384569877) (lf 8043600158137004769310) (lf 51131384569877) (lf 51131384569877)) (node (lf 8523341855) (lf 1318938) (lf 8523341855) (lf 8523341855)) (node (lf 16242262246) (lf 9076473702282449567758) (lf 16242262246) (lf 16242262246)) (lf 3162419))) (node (node (node (lf 900812294652502150) (lf 3342715) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1342097980676988938) (lf 9372026949020989390894) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 122609439662223) (lf 5239505895649074839560) (lf 122609439662223) (lf 122609439662223)) (node (lf 139104933028021) (lf 10066542614) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 7600842271574514024582) (lf 6862900447727854010392) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 7583703081) (lf 9372081013107238862932) (lf 7583703081) (lf 7583703081)) (node (lf 65427317907479) (lf 891787497708077064) (lf 65427317907479) (lf 65427317907479)) (node (lf 114852675792889672658288700) (lf 1126030756914511898) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 118207768879251) (lf 8043591149838238384156) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416524441) (lf 88520215904270) (lf 12416524441) (lf 12416524441)) (node (lf 14832853197) (lf 945832893064888332) (lf 14832853197) (lf 14832853197)) (node (lf 3244303) (lf 130849266532402) (lf 3244303) (lf 3244303))) (node (node (lf 52228882882575) (lf 8043708244528061857822) (lf 52228882882575) (lf 52228882882575)) (node (lf 1564861) (lf 11141390374) (lf 1564861) (lf 1564861)) (node (lf 62129453998121) (lf 8781415869095107444750) (lf 62129453998121) (lf 62129453998121)) (lf 3408193)))) (node (node (node (node (lf 4764803079) (lf 3227987) (lf 4764803079) (lf 4764803079)) (node (lf 1319069) (lf 7379517376979811090472) (lf 1319069) (lf 1319069)) (node (lf 1736908) (lf 10805379122) (lf 1736908) (lf 1736908)) (node (lf 1957999) (lf 135249460641806) (lf 1957999) (lf 1957999))) (node (node (lf 42333143932933) (lf 5829873768000938803216) (lf 42333143932933) (lf 42333143932933)) (node (lf 12684992683) (lf 8855401025763917086774) (lf 12684992683) (lf 12684992683)) (node (lf 14027448465) (lf 7748272096877392019464) (lf 14027448465) (lf 14027448465)) (node (lf 140204310421687) (lf 10067181590) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10134659219) (lf 7896017195049270280216) (lf 10134659219) (lf 10134659219)) (node (lf 64324987412501) (lf 1157507576733286408) (lf 64324987412501) (lf 64324987412501)) (node (lf 9076770979996205891734) (lf 8781596009781667708936) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204578824383) (lf 135251071254566) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 84628054252200188107210772) (lf 9371927859933582409756) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4094124085) (lf 945844442366623764) (lf 4094124085) (lf 4094124085)) (node (lf 14967038159) (lf 108861046964236) (lf 14967038159) (lf 14967038159)) (node (lf 3244315) (lf 9003083073541012045894) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13356032135) (lf 3539297) (lf 13356032135) (lf 13356032135)) (node (lf 127005338443943) (lf 9150539916047970631720) (lf 127005338443943) (lf 127005338443943)) (node (lf 1035945575865442438) (lf 1107994368642302022) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 9372026984762365821102) (lf 1098959680723697684) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 918828892453707914) (lf 7822203192758487072784) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 61026049777679) (lf 9150566947541339553850) (lf 61026049777679) (lf 61026049777679)) (node (lf 133605361377491) (lf 9224038644374604775432) (lf 133605361377491) (lf 133605361377491)) (node (lf 113643749955258445145505848) (lf 1107978974740693018) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10182981046451145187332) (lf 9371900836136794882072) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 93696104730989123407757334) (lf 725160913262510092) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16711885013) (lf 6272532573176966791180) (lf 16711885013) (lf 16711885013)) (node (lf 2105599) (lf 130853293113386) (lf 2105599) (lf 2105599))) (node (node (lf 50031738740763) (lf 7895990176750040891422) (lf 50031738740763) (lf 50031738740763)) (node (lf 16980091053) (lf 1157533965952270358) (lf 16980091053) (lf 16980091053)) (node (lf 1810641) (lf 7305577264003856629774) (lf 1810641) (lf 1810641)) (node (lf 3309863) (lf 1108000964973756498) (lf 3309863) (lf 3309863)))) (node (node (node (lf 92918464454791) (lf 3309943) (lf 92918464454791) (lf 92918464454791)) (node (lf 11879653543) (lf 9297996778346138517550) (lf 11879653543) (lf 11879653543)) (node (lf 1495245659191222284) (lf 1098993768604794962) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 2007157) (lf 9002902902068126203924) (lf 2007157) (lf 2007157))) (node (node (lf 96217938927759) (lf 5829873772398985314328) (lf 96217938927759) (lf 96217938927759)) (node (lf 8781442908838841073806) (lf 9371927886321861476428) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14564368533) (lf 1071931485487054856) (lf 14564368533) (lf 14564368533)) (node (lf 140204578791643) (lf 16375513114) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 954862087519248530) (lf 9371657643955939688476) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 3825639449) (lf 1157559254048997388) (lf 3825639449) (lf 3825639449)) (node (lf 137453853434066) (lf 9076464693983683182604) (lf 137453853434066) (lf 137453853434066)) (node (lf 3514795) (lf 108858631045170) (lf 3514795) (lf 3514795))) (node (node (lf 121508719730837) (lf 7527109338470707314718) (lf 121508719730837) (lf 121508719730837)) (node (lf 17114325179) (lf 17247830042) (lf 17114325179) (lf 17114325179)) (node (lf 16040911047) (lf 9529671694) (lf 16040911047) (lf 16040911047)) (lf 3309875))) (node (node (node (lf 1812045835) (lf 3441021) (lf 1812045835) (lf 1812045835)) (node (lf 96218878664843) (lf 7822257255745224917044) (lf 96218878664843) (lf 96218878664843)) (node (lf 1071971074416623758) (lf 630578717978099720) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1135043461982863540) (lf 1125982378402201622) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 44531361898509) (lf 7895918115857467949080) (lf 44531361898509) (lf 44531361898509)) (node (lf 11879702673) (lf 9298239996915272777818) (lf 11879702673) (lf 11879702673)) (node (lf 135804250415315) (lf 1071931485487251464) (lf 135804250415315) (lf 135804250415315)) (node (lf 139105067245757) (lf 93469628776486) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 100615582834823) (lf 9371765730346996776988) (lf 100615582834823) (lf 100615582834823)) (node (lf 33539064422427) (lf 945844441963970574) (lf 33539064422427) (lf 33539064422427)) (node (lf 16980353229) (lf 747674507313201164) (lf 16980353229) (lf 16980353229)) (node (lf 3457297) (lf 1108016358136594482) (lf 3457297) (lf 3457297))) (node (node (lf 86441664369572614550798358) (lf 8043735266125826129950) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 2105535) (lf 141298385092646) (lf 2105535) (lf 2105535)) (node (lf 1925291) (lf 9529868302) (lf 1925291) (lf 1925291)) (lf 3522881))))) (node (node (node (node (node (lf 1138823) (lf 3260743) (lf 1138823) (lf 1138823)) (node (lf 122608365592727) (lf 9371909846634584522782) (lf 122608365592727) (lf 122608365592727)) (node (lf 1515697) (lf 17248370730) (lf 1515697) (lf 1515697)) (node (lf 16980467885) (lf 1107963581577969678) (lf 16980467885) (lf 16980467885))) (node (node (lf 9813857012692421804043) (lf 3408255) (lf 9813857012692421804043) (lf 9813857012692421804043)) (node (lf 1053937981860438154) (lf 8043618185729653817398) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 5436465225) (lf 8781280757807751200776) (lf 5436465225) (lf 5436465225)) (node (lf 69827109511255) (lf 9002776802378071228438) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 82208726765350394861289480) (lf 6715371531134182948888) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 11879653521) (lf 9372063014101892137072) (lf 11879653521) (lf 11879653521)) (node (lf 135804653068499) (lf 7748524298456525225992) (lf 135804653068499) (lf 135804653068499)) (node (lf 9445872513900345000124) (lf 11140481062) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 118209782210711) (lf 9150422815860589019164) (lf 118209782210711) (lf 118209782210711)) (node (lf 67623924949019) (lf 1098966829294845966) (lf 67623924949019) (lf 67623924949019)) (node (lf 8523604059) (lf 93467883945996) (lf 8523604059) (lf 8523604059)) (node (lf 3293461) (lf 130855172161606) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4764917767) (lf 3424597) (lf 4764917767) (lf 4764917767)) (node (lf 1409192) (lf 8043618178033072422952) (lf 1409192) (lf 1409192)) (node (lf 1468220762355195910) (lf 141303753916466) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 1648386740367253550) (lf 9224317870850037137422) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 112709673787531) (lf 8043483056850111528976) (lf 112709673787531) (lf 112709673787531)) (node (lf 11879686285) (lf 9372062982216054931510) (lf 11879686285) (lf 11879686285)) (node (lf 14027399313) (lf 5534689829625983565832) (lf 14027399313) (lf 14027399313)) (node (lf 135805189939383) (lf 945838392099880982) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 15944596496389) (lf 7896026202248525037592) (lf 15944596496389) (lf 15944596496389)) (node (lf 12685058197) (lf 945844441561317384) (lf 12685058197) (lf 12685058197)) (node (lf 5973401625) (lf 1107960283043528712) (lf 5973401625) (lf 5973401625)) (node (lf 140203773386943) (lf 11408916522) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 6789122479188201341064) (lf 7895963155152276619294) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8389107765) (lf 1098966829697499156) (lf 8389107765) (lf 8389107765)) (node (lf 17114587295) (lf 130851279847436) (lf 17114587295) (lf 17114587295)) (node (lf 3440925) (lf 134154512400466) (lf 3440925) (lf 3440925)))) (node (node (node (lf 40133315338245) (lf 3309935) (lf 40133315338245) (lf 40133315338245)) (node (lf 127005875364007) (lf 9372080988917983051816) (lf 127005875364007) (lf 127005875364007)) (node (lf 99135754527527676485877768) (lf 15973228654) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13577380161131920359472) (lf 93468420816916) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 43433863553039) (lf 7896026197850478526480) (lf 43433863553039) (lf 43433863553039)) (node (lf 105015105904807) (lf 9298276008120105762874) (lf 105015105904807) (lf 105015105904807)) (node (lf 1089990970954113170) (lf 7305586267904576503816) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 1153058410180837560) (lf 134148203626522) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 117108257235091) (lf 6346391615862070296604) (lf 117108257235091) (lf 117108257235091)) (node (lf 135802505322647) (lf 765700456734605324) (lf 135802505322647) (lf 135802505322647)) (node (lf 1794139) (lf 639588119879991308) (lf 1794139) (lf 1794139)) (node (lf 3195139) (lf 9002956957358282653738) (lf 3195139) (lf 3195139))) (node (node (lf 10404369013426501148682) (lf 6862999530218191224862) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 4228341791) (lf 1157559254720086038) (lf 4228341791) (lf 4228341791)) (node (lf 1777825) (lf 6124994650483552600078) (lf 1777825) (lf 1777825)) (node (lf 3260715) (lf 1126035154961088616) (lf 3260715) (lf 3260715)))) (node (node (node (lf 92919001391241) (lf 3473785) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879653513) (lf 9371873826633658515502) (lf 11879653513) (lf 11879653513)) (node (lf 1679501) (lf 141303753916520) (lf 1679501) (lf 1679501)) (node (lf 66528305913909) (lf 135249863294996) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 113811198697611) (lf 7600761203478323494936) (lf 113811198697611) (lf 113811198697611)) (node (lf 3288719401) (lf 9298122896727891165262) (lf 3288719401) (lf 3288719401)) (node (lf 1761367) (lf 765686706799460360) (lf 1761367) (lf 1761367)) (node (lf 9372081034555501002938) (lf 1098993765584617498) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 47832447000599) (lf 7600842270470639566876) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416639157) (lf 725162012908371982) (lf 12416639157) (lf 12416639157)) (node (lf 6241820749) (lf 82472767504396) (lf 6241820749) (lf 6241820749)) (node (lf 3260681) (lf 852018) (lf 3260681) (lf 3260681))) (node (node (lf 8117414157133615890572) (lf 9150422816960100646942) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 17114325167) (lf 141303753916442) (lf 17114325167) (lf 17114325167)) (node (lf 1108016365720617126) (lf 6272640660667535507470) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3506485)))) (node (node (node (node (lf 872488965) (lf 3424585) (lf 872488965) (lf 872488965)) (node (lf 8191210140627843072142) (lf 9371927861033094037534) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 2105521) (lf 1157559256062263338) (lf 2105521) (lf 2105521)) (node (lf 16174915757) (lf 891790798524825614) (lf 16174915757) (lf 16174915757))) (node (node (lf 93468018966667) (lf 3539327) (lf 93468018966667) (lf 93468018966667)) (node (lf 33538124898317) (lf 7822347328837284118582) (lf 33538124898317) (lf 33538124898317)) (node (lf 5436448785) (lf 5460875831733246869512) (lf 5436448785) (lf 5436448785)) (node (lf 1684412239320891446) (lf 82470351814678) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 82209907429036952849055752) (lf 6715398552731947221016) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1378133375436881971) (lf 141303619682337) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 135804116164759) (lf 115457848393736) (lf 135804116164759) (lf 135804116164759)) (node (lf 115457138711704186634616894) (lf 891803992664358950) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 7896026202252887867526) (lf 9298086840443081441308) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 138001528610987) (lf 1157562552718147598) (lf 138001528610987) (lf 138001528610987)) (node (lf 8523604047) (lf 9076563773175485513740) (lf 8523604047) (lf 8523604047)) (node (lf 3326231) (lf 945864780378947654) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11208302727) (lf 3318163) (lf 11208302727) (lf 11208302727)) (node (lf 30239724216359) (lf 9371846801737359360040) (lf 30239724216359) (lf 30239724216359)) (node (lf 113812943986823) (lf 945864784204152902) (lf 113812943986823) (lf 113812943986823)) (node (lf 132507192058031) (lf 9003083042754686468110) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 95118293082253) (lf 7526983229984559317008) (lf 95118293082253) (lf 95118293082253)) (node (lf 1417357) (lf 9371864826031473524794) (lf 1417357) (lf 1417357)) (node (lf 185823237144659) (lf 7305577260705321746440) (lf 185823237144659) (lf 185823237144659)) (node (lf 9150697582724241866934) (lf 9003083047152732979222) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 46730922074117) (lf 9371765728147973521432) (lf 46730922074117) (lf 46730922074117)) (node (lf 1499191) (lf 1071945231127920648) (lf 1499191) (lf 1499191)) (node (lf 5973286937) (lf 9224443968341068857352) (lf 5973286937) (lf 5973286937)) (node (lf 9445881521099197104318) (lf 108863060230186) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 7969822190145161560200) (lf 8043555122140730982430) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12685107381) (lf 1125988427461771284) (lf 12685107381) (lf 12685107381)) (node (lf 106390194915959185433296928) (lf 945832894541742092) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3440927) (lf 16778215528) (lf 3440927) (lf 3440927)))) (node (node (node (lf 40133852274697) (lf 3457393) (lf 40133852274697) (lf 40133852274697)) (node (lf 1035923583082487942) (lf 9372080991117006307372) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 13490512009) (lf 16510099574) (lf 13490512009) (lf 13490512009)) (node (lf 16577896691) (lf 9932521492) (lf 16577896691) (lf 16577896691))) (node (node (lf 81605370651179753903570950) (lf 7896107262643771342864) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 131403384971407) (lf 9371873840927309676616) (lf 131403384971407) (lf 131403384971407)) (node (lf 12544308438262711230484) (lf 9002686722688942260232) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 68727731871803) (lf 108858631045146) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 99516339658901) (lf 6862900449926877265948) (lf 99516339658901) (lf 99516339658901)) (node (lf 1107989974287310998) (lf 945844441829752844) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 67626072694811) (lf 666609714020384780) (lf 67626072694811) (lf 67626072694811)) (node (lf 3293443) (lf 1107978974741200938) (lf 3293443) (lf 3293443))) (node (node (lf 51129237069845) (lf 7600878300367170224158) (lf 51129237069845) (lf 51129237069845)) (node (lf 8523341879) (lf 141298653020186) (lf 8523341879) (lf 8523341879)) (node (lf 1925351) (lf 82472901722126) (lf 1925351) (lf 1925351)) (lf 3457325))) (node (node (node (lf 756688309946753158) (lf 3244411) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 32438747504683) (lf 9298122879135705120814) (lf 32438747504683) (lf 32438747504683)) (node (lf 131405666967751) (lf 1157560360539963508) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104664576181) (lf 1071938082557460500) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7600842263877932630150) (lf 6198817661073102192664) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3288702993) (lf 9372081009808703979598) (lf 3288702993) (lf 3288702993)) (node (lf 65426781003847) (lf 765686710423339016) (lf 65426781003847) (lf 65426781003847)) (node (lf 2072701) (lf 137447141605402) (lf 2072701) (lf 2072701))) (node (node (lf 10256777044239291965446) (lf 9371729701549977747484) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12416622761) (lf 1157516373229092878) (lf 12416622761) (lf 12416622761)) (node (lf 6241755165) (lf 76969169600524) (lf 6241755165) (lf 6241755165)) (node (lf 3244301) (lf 16778215474) (lf 3244301) (lf 3244301))) (node (node (lf 52228882915343) (lf 8043699237328807100446) (lf 52228882915343) (lf 52228882915343)) (node (lf 516145) (lf 91270270042150) (lf 516145) (lf 516145)) (node (lf 8121032777) (lf 93468018163726) (lf 8121032777) (lf 8121032777)) (lf 3506491)))) (node (node (node (node (lf 1006706695) (lf 3391821) (lf 1006706695) (lf 1006706695)) (node (lf 270361) (lf 9372080983420424912926) (lf 270361) (lf 270361)) (node (lf 14228750536) (lf 1318962) (lf 14228750536) (lf 14228750536)) (node (lf 131957100478636) (lf 115458251046926) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 24740957921293) (lf 7600743184681767469072) (lf 24740957921293) (lf 24740957921293)) (node (lf 1351112876781576204) (lf 9371873831031705026614) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 14027448525) (lf 639585917232857096) (lf 14027448525) (lf 14027448525)) (node (lf 136905775440087) (lf 891795196571336726) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 7674638256168252850316) (lf 8855220865286147522584) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1482805) (lf 1157503178686709768) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571270) (lf 135249057988616) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204578889951) (lf 11140923430) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 13745439023113) (lf 8855419025868775440412) (lf 13745439023113) (lf 13745439023113)) (node (lf 1126004373065261226) (lf 1157533965818052628) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 14967070927) (lf 1098955282677383180) (lf 14967070927) (lf 14967070927)) (node (lf 3473689) (lf 1098987168515031110) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13355835527) (lf 3473761) (lf 13355835527) (lf 13355835527)) (node (lf 1324087980348203014) (lf 9371873823335123632168) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 963883583378350214) (lf 1071965573770756166) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 9372026984762366017742) (lf 9076473705580984451092) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 774704907479523466) (lf 9371657637358869921808) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 25841409253391) (lf 8043735281518988918842) (lf 25841409253391) (lf 25841409253391)) (node (lf 118211795902611) (lf 8781316786604770230280) (lf 118211795902611) (lf 118211795902611)) (node (lf 66528440393833) (lf 11408850970) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 46732801187861) (lf 9298086838244058185752) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424633258023) (lf 1157560353292206088) (lf 65424633258023) (lf 65424633258023)) (node (lf 16711885015) (lf 5460875833932270125068) (lf 16711885015) (lf 16711885015)) (node (lf 1056893) (lf 9224263843047671382058) (lf 1056893) (lf 1056893))) (node (node (lf 50031738724379) (lf 7379481342685233922078) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685058205) (lf 1157518572789252118) (lf 12685058205) (lf 12685058205)) (node (lf 2105567) (lf 1125976880844701708) (lf 2105567) (lf 2105567)) (node (lf 3211559) (lf 137455329034356) (lf 3211559) (lf 3211559)))) (node (node (node (lf 79791760533807327459983364) (lf 3211639) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57727112241161) (lf 9150404811357684154414) (lf 57727112241161) (lf 57727112241161)) (node (lf 1679437) (lf 115459526295634) (lf 1679437) (lf 1679437)) (node (lf 16577880275) (lf 108861583835156) (lf 16577880275) (lf 16577880275))) (node (node (lf 96216999387275) (lf 9371900831738748370960) (lf 96216999387275) (lf 96216999387275)) (node (lf 131404458745999) (lf 9371909869724328706120) (lf 131404458745999) (lf 131404458745999)) (node (lf 14295916693) (lf 9127018504) (lf 14295916693) (lf 14295916693)) (node (lf 139105067229371) (lf 14093533210) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 810733705035423890) (lf 7895918118056491204636) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 3825655849) (lf 1071945231396356108) (lf 3825655849) (lf 3825655849)) (node (lf 1126021967399051474) (lf 666609717644263436) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3416479) (lf 9224480015829785559082) (lf 3416479) (lf 3416479))) (node (node (lf 85837127663781805736280084) (lf 8855256897381701435422) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12819325111) (lf 2105370) (lf 12819325111) (lf 12819325111)) (node (lf 958569) (lf 9224047654872394416142) (lf 958569) (lf 958569)) (lf 3195187))) (node (node (node (lf 900812294652559497) (lf 3375485) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1342104577746755594) (lf 9372080992216517935150) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 131405532684431) (lf 5534653800828964536328) (lf 131405532684431) (lf 131405532684431)) (node (lf 136905641074869) (lf 82470351618070) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1187857) (lf 7379409281792660979736) (lf 1187857) (lf 1187857)) (node (lf 7583703057) (lf 9372026971011221946454) (lf 7583703057) (lf 7583703057)) (node (lf 65426780905495) (lf 9127215112) (lf 65426780905495) (lf 65426780905495)) (node (lf 14020102025499227422780) (lf 1108019656671526938) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 87421443301511) (lf 9371756723147742019612) (lf 87421443301511) (lf 87421443301511)) (node (lf 16711622825) (lf 891801246435426318) (lf 16711622825) (lf 16711622825)) (node (lf 14832804045) (lf 76972793479180) (lf 14832804045) (lf 14832804045)) (node (lf 3293455) (lf 135247849914418) (lf 3293455) (lf 3293455))) (node (node (lf 52231030431759) (lf 8855364983772758523934) (lf 52231030431759) (lf 52231030431759)) (node (lf 1564857) (lf 17248337958) (lf 1564857) (lf 1564857)) (node (lf 66527500509225) (lf 9076563774274997141518) (lf 66527500509225) (lf 66527500509225)) (lf 3440961)))) (node (node (node (node (lf 1543626759) (lf 3277139) (lf 1543626759) (lf 1543626759)) (node (lf 1319065) (lf 7822239234749645635624) (lf 1319065) (lf 1319065)) (node (lf 1630279) (lf 17247830066) (lf 1630279) (lf 1630279)) (node (lf 69826572574799) (lf 137448483930126) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 42334217805837) (lf 6420169578360718196752) (lf 42334217805837) (lf 42334217805837)) (node (lf 11611234445) (lf 9150548930943806783542) (lf 11611234445) (lf 11611234445)) (node (lf 14027432137) (lf 639585920856735752) (lf 14027432137) (lf 14027432137)) (node (lf 135805995245751) (lf 130851950936086) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 14161191059) (lf 8043591147639215128600) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593337364) (lf 747686057956655112) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798002144061472918) (lf 9002956938666584981512) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204578693311) (lf 137450094542886) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 84628054252200188107210760) (lf 9372026939125384740892) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4094124077) (lf 1157540562887917588) (lf 4094124077) (lf 4094124077)) (node (lf 17114587351) (lf 891789699013197836) (lf 17114587351) (lf 17114587351)) (node (lf 3277083) (lf 9076897071433748742214) (lf 3277083) (lf 3277083)))) (node (node (node (lf 7305658333200028598407) (lf 3457381) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 100616656707719) (lf 9371900844932887904296) (lf 100616656707719) (lf 100616656707719)) (node (lf 1646665) (lf 14094180434) (lf 1646665) (lf 1646665)) (node (lf 9372026984762097385646) (lf 1107966880112656404) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 918828892453732493) (lf 8855220860888101011472) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 91277957943850287122137102) (lf 9298140900131284402234) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1089990970954121427) (lf 675614712641273864) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 113643749955257345633878072) (lf 108856349179930) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10182981059645284720644) (lf 8855401009271242670104) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 101717107859607) (lf 1157506477490077708) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564368537) (lf 639588116256112652) (lf 14564368537) (lf 14564368537)) (node (lf 2105597) (lf 134151828045866) (lf 2105597) (lf 2105597))) (node (node (lf 50031738707979) (lf 8043564129339985739806) (lf 50031738707979) (lf 50031738707979)) (node (lf 16980091037) (lf 10805755926) (lf 16980091037) (lf 16980091037)) (node (lf 2105565) (lf 81373390077966) (lf 2105565) (lf 2105565)) (node (lf 3326247) (lf 9003083080138081812562) (lf 3326247) (lf 3326247)))) (node (node (node (lf 110510650499207) (lf 3375481) (lf 110510650499207) (lf 110510650499207)) (node (lf 12416524455) (lf 9371783754641110941742) (lf 12416524455) (lf 12416524455)) (node (lf 1712333) (lf 1108000967859552338) (lf 1712333) (lf 1712333)) (node (lf 8389599349) (lf 115458653700116) (lf 8389599349) (lf 8389599349))) (node (node (lf 113810124972175) (lf 6420169582758764707864) (lf 113810124972175) (lf 113810124972175)) (node (lf 8781505959783715651726) (lf 9372026965513663807564) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16443482325) (lf 1098953083653931016) (lf 16443482325) (lf 16443482325)) (node (lf 140204578791611) (lf 16509747226) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 954862087519273109) (lf 9371702679952213475356) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 8120639541) (lf 1107974028415385612) (lf 8120639541) (lf 8120639541)) (node (lf 6241869909) (lf 9224038646573628030988) (lf 6241869909) (lf 6241869909)) (node (lf 3547567) (lf 1071965570347876402) (lf 3547567) (lf 3547567))) (node (node (lf 846764701413179532) (lf 7600896314765679738910) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12819292335) (lf 130852689133594) (lf 12819292335) (lf 12819292335)) (node (lf 16040911015) (lf 945833992576516110) (lf 16040911015) (lf 16040911015)) (lf 3326259))) (node (node (node (lf 2885787659) (lf 3506557) (lf 2885787659) (lf 2885787659)) (node (lf 102815948431499) (lf 8043618184630142189620) (lf 102815948431499) (lf 102815948431499)) (node (lf 1071978771065200782) (lf 7305541231908302716936) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 1117027414004367540) (lf 91269531746326) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 26939175854089) (lf 8043492068447412797464) (lf 26939175854089) (lf 26939175854089)) (node (lf 16174686383) (lf 9372026973210245202010) (lf 16174686383) (lf 16174686383)) (node (lf 119311441748119) (lf 1098953083654127624) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980599005) (lf 765703203097755686) (lf 16980599005) (lf 16980599005))) (node (node (lf 118207768879239) (lf 7527109337371195686940) (lf 118207768879239) (lf 118207768879239)) (node (lf 67624059232283) (lf 88520216346638) (lf 67624059232283) (lf 67624059232283)) (node (lf 14832738461) (lf 91268860657676) (lf 14832738461) (lf 14832738461)) (node (lf 3490065) (lf 1108019656671526962) (lf 3490065) (lf 3490065))) (node (node (lf 86441664369572614550798350) (lf 9371900839435329765406) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1548473) (lf 1071947981584711718) (lf 1548473) (lf 1548473)) (node (lf 16846282987) (lf 945833992576712718) (lf 16846282987) (lf 16846282987)) (lf 3547567))))))
set_option maxRecDepth 524288 in
private def p29547 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x46a7f6d0df024a1d0c39f863f0c2618545d6873d0e822a9c552873321c21afc430886310d21d5c3ac875d10f221343cc90e3125e085c0d080411fda2324872c2f7092a191a871c73f0e7a2aa43998151029e2a6c53d8569074e1be2870c36506be24bc0a78a7aa1bf197c3a1873f0c7e184c30a873d0b7e104420290df21c225f405a81e6a1c32eb439e8741154e1d0c552873f15521ccc2e28411081615c41d686f921b621e41f8836306ca1d5c512892f109606bc323806d09222a2a86fc73d0e822a9c39f8aa90b8a16fc32e866109ca2a6a86dc3ad0ae21afc37c886121b321ec43c501b8a5214b454d841515153fb62e48411081e02cc08d465f8e7e1d0432f8c0f8ca63fb232fc73d0e822a9c39f8bad1552197c6314bad8e7a1d04553874320352a362f88c448c7f1cf43a08aa70e7e2aa432f863e95132eb435b8ba28c7f18fc6078a890bf617f42e9873d0e822a9c3a18aa50e7e2aa439985bf082210140f3897d0ae20eb437c88790eae212c86c867b21be105430d8a8d0446123451282f50be6191a607ca890ba61cf43a08aa70e7e2aa453d867d0cc618fc86c4a898e7a1d04553873f15521ccc0928a8914f608ac33183a706be18241908a8d0fc615b43ac887d0df12a2686d85fb0bfa1cf43a08aa70e862a9439f8aa9080a0ff41c98a89181e198454d90df082a186c1118a250be6437286fc73d07fa10141c98a890e822a9c3a18aa5151617c486ecc1f18160e1463450db8ba61d0439f832b0cf9308e0db86cf17d1303e6388c0f070a308a31fc7430e7e0abc233861a8c7b18fc2e7863ca1b31cf420285bf0822079c4be8b5d1752072c5f250d78b8a104420581ab005a06ba86ac08d0019434e20283fd1fde0e52868c7430e7e17e4309502d8966207e002881f108a1d32435c5dd08791ed63da876390d61d8a3dfc7bf205a109a867c03b087943363a1873f0bfa184a865c73d0b4617324b2c3db041925864b083a3073e25924b0c961075626222c2c7390a4a16142d75099a132076a864c5b708f5431e1fe85b7041942f629a90bca18b0abc11350c38a66106a860c5af0e1e220c41850bf876e08742bd815503c542f624c842b08a942ee17d823904d542e610e81e2a16f27b42aa50b5818e031447850b38ca21752858c803084d42be29d84e4a143165c85090ad8ae615d420e50ab91f2030c48850a98b661152853c7f507e542966bc85d71aed428624c90a10b9927b626084c30cb215624dbc9ed018e03144db49ed93da030c5305093a1260fca01fc6ad007e1aac32b800d08661462851c64f0d55082610d8208a143113423d46b1885e0032356c6ad0ba21ac284fc385062942763af883ca00f08e41a5478ba00e1e2a84dc75910c542662d787a510f620ca84bc57f0839425610e857f016a079241cc87b104920663ae88390b5d116e2d788330eae205c22d47d18b6611ea14bc56d052e11743e8883b1031424e3f98883910a220a848c86d0f15423e43d87e0a11b09ac01e8454a11715043625089838e421e40e879d90b21e72842c5fb0c31420e2fd8616a103087c82d85c5082541fe0ed83210f4e21943f1507d8caa175283dc41502b941e630185d4a0e314fc83850778bca17520d3c21f034d41d62fd85d4a0e7416c838c543083541be2ff906d8bbe0b4c38e8640a0d7086c10f88ee97db1c7431c4beb97d62fb4209506987ae0e42833c03d00194196191906384be08a282fc15720be057280fd01f0f15418642287c6a0bf14fc82d505d843e150c0d6505b843e06b201fc5e30bc200fc0065059a03e1eda82bc5dd0ba941461d690508eeb180482a44ed90b21dd2274c4ed09d216ba82ac5db0ba91c5638a85db0d65414e28584c68e271cd438950518e6e15c41f981db0fea21ec3d2504f87e6213c42887f8a09b2074437c85910dd412e0459049853e02da823c88510554116195822aa0870fcc3fa87570f9a0a5a820c5e10d5d1e36422878c96e70ae415e8b72a04f153c813503f905e202281ec083056e09e281dc455083540e60099037a03a00147fdcffb0f3940d6006802b04d51d563aa87caa0671f24818c0050e9f1d443a7502f8eaa1efa816c75510151dce43687728e931d2411b502b8a1a00ec0c95029a04610a2813c4ef0852409625990239006407e436881a9fdf1cfc39e85fb1fde1b8c328901ea0430cdc18a501f989a175c62250138e861cfc809478390d61e0a80ec1cb03892a4e31286211525406e2f48aa4a03300b400650178626402c2584821905e208280ac845103d404e15086149fdf3fbc2df85b70aa940460148234a01f0ae413a500d89660c54805c821105e1f72804c021057a08da803c86d0fad401625d800c8283072c00981409fdf19647f747498f6e1d243eb8314a0073f4c3eb5001823e135c0ae4fff8e821cfc26c867a9ffb21143ed4ffb90b21d2a7fcc05f02313fde7e982329fdf1d0439f8c450bae3fba7fac7410e7a142c3544ff3851a09d27f8c50d08793fbe6268fed89aa19ea7f5c03300193fa6044802b00193f9e044800c9fcb021413c4fe38e921edc11b4fe18f9209e27efc86d10051f1642c87c49fbb14342634fdb804a00a45de4fd985723f447ebc2371fab1f0c7e9c86d0f6d2f165e282b9176d3f4604282b904f13f3e213843f08353f3601482369f97124417a85f50c89) (q (ReplayFast.packedGroup 6 0x10d4018843315da046456c88d9009e031458b4151824a1cf43a08743160e01844a183650a62085c048873f16122f1c0ce86610cc61e4c5798a830eae05543d28a8b133d0416092873d0e821d0c583806112860d9429882170e6617242db841102c200b4019803b033a1e543ac8835218e284c0a785af0b2204120a7c73d0e8617242078411023223640a1c5b70916041623d8aec80c3024439f873d0e862c243a08b070e661724208840f00c2050c86b8177005a05f40bf8033029e049450983f10d5a2bdc08c899f04260d6c1e685250b1a1a2446c8571075a414484c8105166d050e0488061028605843a1873d0e7e2c243a08b07082200340a8808b01120bb409290c7133e284c10a857115161e9c3ac882702e2438483483f103022bdc2718525099e2bca0b8c73f0e7a1d0c5848741160e19843318af302a62a0a0a1c7430e7a1d045838171028605d40b98a13133e2bdc1f886ad0d122f9c0d890d315891e8e3af87ec82a301840b080910e861cf4208840507fa0034045808905da431c4cf8a1302a243841f8818115ee1634637873f0e7a1d0c58483ad0ae20854399840507fa07643d187a90ec21d743d5887f03fa1bd41e386c9072e2b12870c73f0e7a1d0c58483ad0ae2085439985bf0b6e0f3487081d90f461ea43b0875d0f5621fc0fe86f50b121b24871c55915fd438639e8743080a0ff463750df910a1fa2834c73d0e8610448638a13080a0ff45f28c6f83622c3e1c88ac482a31cf43a1873f16121d04583840b080a1974331832d1505053e39f873d0e862c243a08b0721ae05440a78af30cc22c3a030c40f081610141fe806121012c3e39e87410e862c1c0be817f07e21ab457b868918dd050e2df8411080a050c0f142ed8e7e1d0c834406181221d0c39e8741160e0bb4587800d00c2018c0bb802b21bb2a0450990cd97862e040f58bdc961f104420585c50356049439f873d0e862c243a08b070e6616fc2db83fd023e051c0a2814304162bcc5418683133e284c2b48661074e2c3c5458be50f5206cc3ae8aff10fe155c36486f485db104420585c50356049439f873d0e8616dc1fe8089041e284c176899f20d302ac054861a85db084c04580910e7e1cf43a18b090e822c1c39984050ae20eb454587a50eae1fd48668a4d21ba29141b182ed07e60f341e383f120d22b1286ec73d0e821d0c583806d00ce2b6446c82ef03ed433639f873d0e862c242b8821301222a2c3d287570ef202240458041081e0ff405280ad11b2036c247810f05d229d486882de83ef1d0c39e873f161215c424987330a5a085441985af0b1a2bdc3fa8779075a1714205810f0216010402781f712860fcc82d835b03020fc2846c83b0f3101462fa8050a0ff05340065035879a0fca545c3ad03b512163a1873d091a12145764a818e861cf454085f115152a063a1873d15022b624bbc5f312ed20c66388830a0371e5443288349fdb022486341778b6e10441fe8177041531c644287aa975b17142db811f023a1462570c69115bf1f5c42bc86d10ad2b761308228955f12bc8058310954f08d43dd8ffd06212a8e0d1811d031d2a2e2fb8a44950317cc517414f8e821cfc0a8814f0d0501460288b2c94f71a2457b4a318e821cfc39e8b0b0d122bea512c40f081610141fe802f0072420250ac7430e821cf45838943148a2b642fb8053165905263a0873f0296052434149ff89c610724d8c689179526ae1a486ac92ef013459648c9824a078a45bc033023121362e48411081e02fc05e80890231204610a907e901f0c8484787928eb717242e2840f081601948464393807a09aa06dc7410e7a2b843a18adf0e7e10141fe861b01b6184c86685fb044628c41c985f321ba2aba06dc73f0e86186c39e874115c22b8c540863f0cc60a8430985fb01b631c231fc7430e821cfc33e85d30c250bc63d2887b0f25037e3ad884e81b71b2439e873f15c616fc2db840507fa0e5c2ac8aaf0d9e2b72057c16107e2058c06f812506b21d0c3a0873f0e7a1ccc2df8411080a036c32e863f142e284c50a85f121b61afc4ae886303ce1d64426864705e20bdc4d880af116d197e35f844910ce214440840db82c20fc40b180df02ce049406d863f0e861d0439f873d142e284c50a89ff0be21984631463f82c218fa243c131025625da06fc7430e7a16dc20883fd0922124c2438a1311b22bb406f820e81b717142df84e50e861cf42e485b70822103c1fe865f01b6083c5038a13096e0bc417a82f7136226ac45b8119022e029402e800c81b717142df84e50e861cf431f8a07142612dc17582f7138622dc06d80d70019197e31f87430e821cf43998a13142a17c42248647101e2194426463f8b6e10441fe820a8887103c205903487e318fc39e8741154e1d0c39f86132036197c3a1873f0c7e184c5d6873d0e822a9c55487330b7e16dc86f812507e219843318a9b14f6054c0aa8415125e25f454582170ae20eb422187570f4a21e40eb86f70aaa2a8c425c54f1881110e39e8743154a12443a08aa706ca085c39985c50b6e1e4c4068861033a110c35e816109ee1a1428d8aa087e3437c0928bad0e7a1d045538743154a1cfc55487330b9210442078fed12fa08542b883ad21b61be41f8836306ca21e443f8a25125e1d5c3ae884b0f52191c0ed8491092a024454588c900da) (ReplayFast.packedGroup 6 0xfc420583fd069e1a1435d88610eae21e43f083a700ba16fc208840503c6049418f82ed001a05240a58be515e615a437a86c9070e02d20a8c1b1158904165448ba880bf431439e87430162284c02f805d0e822c1c030894306ca14c410b873f16121ccc11d8125044629341d5810502c204740ce81890f2a08e43ac8a750fee0f4417283f2820b1cf43a182950446293402f8261047602c4509806112861cfc58481f715e615a40a88185020907de39f873d0e862c2452683ab024a02c4509805d00c2250c10b80910e822c1c0a68155001a267c42680a70ae2076c20a88d90f4a2b64177887b03ed0a56195823b8e7a1d0c0588a1300be01740308943012217242df8411081e102c202832d04c2088c32e8a4d030a0fc40b1823b04a609bc14a82910312002c0f1899f016e046416490e0852b1d0439e90a285231cf43a08743160e17142db8bcb0a3629ea137c7410e7e303a12cc6530cf508ee39e87430162284c030894307e2058c02f805d0e822c1c39f85c50b6e17442f285e30cf6135428b8af7032226c20c2c73f0e7a1d0c58483ab0162284c02f8741160e01844a18365042e0244399840507fa08e453a83d105ca0fcc3fa87570f9a0a44136826f161d050e43287948163050c02e840b07fa02c40c2834f030600320c2c3fd0b6e1044058805f0692082a058c3f102860174058800c82ef267c2b8812915160bc40ce414f8fee0fca058c73d0e821d0c58385b708220ff4058868915ee0614105414388223fb2058c5b708220ff4105816100be08b439e87410e862c1c030894306ca14c439f8b090e6616fc208840507fa047405881e30cba267c35d8571075a217c43087610eae1fa443c833d0dea0f0c36480b5872a2b1202fc05d0e861cf43a08b0700be02d400681431426060c0c283f115ee1ab43448be7184e3fbc8698c73070e2b120a1c73f0e7a1d0c584840500be017405a800d0b7e104408e81e3133e0eb40308943016219740b08741160e0d9429882170e66103c20583fd02861d5c3c987f510c2067c35f86bb00821a14135834d148a0fc412c903482871cfc39e87431612101402f805d016a00342df8411023a078c4cf83ad0ae201844a180b10cba048410b80910e6616dc3d2887903b21bd40d981078d92155c57f40b58e861cfc39e8411081e0ff40458089016a0b648638a751426030c46c80a7014a186a058c73f0e7a1d0c5848741160e17142df84110816101408e8121065a13940f18a8315e6121c3318ba880bf018402f873d0e86250c3a1873d0b6e104420583fd041602c2082c16307e102d639f873d0e862c242df85b7080a0ff404580891fde0e5c2ac8b8f158a1b3c57f40b19426058c1a583f080bf02d402f805d01621d0c39e8741160e01844a183650a62085c08240b5963a2ed43a1873d081e102c5e1826b016902c65da87430e7a2edc0588b69020e29d45e284770c79041e5da8bb701622da439e8743081e102c1fe82db08ee177421c844f178609ac58e80b584ae2912058c7430e7a103c1fe80c1056e0b6453a405f976a1d0c39e840f07fa017c5b480b105b202d45db40b18e7a1d043a18b0700c2250c1b28531042e02c4082c041033e1e4c3ab87cd04da1cf43a180910e7e2c2414f8a4d07560a52058c0610865017e5da8bbd1fb6018402f82b10866030402e873d0e821d0c583806112860d94298821701220104088819f11b201bc038879504aa10fc3ac82330ef61ef4084875109162024212405f8e7a1d0c0308a750866030439e87410e862c1c030894306ca14c410b8091008204440cf88d90f2a0ba43ac877b020d01760588061086a1cf43a08743160e17242db8411081e0ff408c802d00be017410790dc816b0adc53a40b18e7a1d0c46c80b1016a019456c84930b6e00ac1fe8411005a083c509802f006201040308943081e050c16c8a75018604145b78b6916e605dc2ed8b84820b02d401580310b9204120a1c73d0e8601844a1821701221cfc584826d053e29341d582ef0522043c3e6887b0ef102d605885c9081e102c05a814304d6090c082d0c90209050e0048007006a110a082c0b10e7a1d0c46c8aed020a29d40638b7a820b1d0c39e840f07fa08ec16c82e10c0218da05ac40f08160e4a058c73d0e862364004800700c2250c10b8091148a013417980b1142a02d43ac877b021e041c24580c115da1ac40a740b5809a1cf43a08743160e0d9429882170b9217143ca819f02c2115400480070e861cf42db841107fa1ac401b8aed162e083c0628a1281631cf43a188d9148a0bcc0308943009a02c40038741160e0d94298821701221cfc58487330b7e1044202802b005a00c40178077016a043c3bd87590f2a218c0cf81770d0a1aec3308af3082a078c05c40b58e7a1d0c2e481428163049439e87410e862c1c030894306ca14c4048873f161204142d685710ada267c06d80b50162293446c82ef0f56013c0268ad90eb629123d5c2170342043c3ca88650ef504160308105086b00dc0158035086717242e2840f081609ac22a8a1482ef1d0c39e85c50b6e102c1fe851f06a62bdc0b383f0820b041439e874300c2250c2e285b708220ff41078a131782059457b81770a32147c32b8fff09ae1cfc39e874316121d045838af30cc22f940f58b8882ff1d7441441778e861cf42e48411081e))) (q (q (ReplayFast.packedGroup 6 0x102c202832c820301d45408153174502c63a1873d01ee025c0588a4c816b198c1af83208163088c039807702a6435a030c05f0eae1e9439f873d0e862c242b8821500ba1d0458385c90822103c08d88d900c22bcc07f8663150602c45458097149a088c0808ad9142a054c05a410180ba1cf43a185c9081e104408d88d90e7e2c242b8821500be1d5c3d280b11516026406d8061082a2bca058c7430e7a018457985c9081e104402e811b11b2205c3d2873f161215c4058841501b60264247845c81ff1d0c39e805f0eae21e407ec73f16120eb42b887330df102c639e87430822102c2e28125035e250c0948a830b92103c02e811b11b22b6450a80b101f7088c04b8a4c816b1cf43a185c9081e104402e811b11b2171420581af1636013c4a140618e7a1d0c412873f161215c43a08b070cc214a426787430e7a1714208840b024a04ac03040b18e7a1d0c2e4840f0822017408d88d90e7e2c241d68571042a171420581db162604940278061835e250a02fc73f0e7a1d0c58483ad042a01743a08b070b921044207879300be2a0c03089430a620d940cf819d008204ac08d8af311b201340278a4515b2088c526809705de105406d848f052d018639e874300be2a0c4308741160e1cfc2e2841108160ff403081ab02e2054c5e38af30a5202c41ad83f1069e193c33d40b18822102c2e281ab02e22f1c1fe873d0e821d0c58387330d761a141a783f10522194c7ff406190c2017439e87410e862c1c39985c90822103c0308af70a4a02c446c811b0292068c0338a4506c62d4c5d186bd0396041a058c73d0e821d0c583806115ee149402f8a8310661eb439f8b090ae2085402e8733016a02c41f6836306b629141f880fb02f2068c509858d0b5e080408080fd162502c6430873d0e86017c5418741160e018457b8525016a1fd439f8b09075a0854399840507fa0fcc058814502e21aec34483f102f205f4509800d07a20f1c53a8ac505020e42058c7f5042a1cfc39e874316120eb43998861016a0fcc41980fb21ae104420585c5035e03dc39e87410e862c1c2928733080a01cc07f800d01620cb432e86ba81ff1cf43a08743160e149439f8b090ae2085439985c90b6e03fc509858d07a216bc53a848b15da039c227847a81ff1d0c39e85b7082205e41f883c307962b1453a80e312c903ee208840b0b8a06bc020873d0e821d0c583852510661de439f8b090ae20854399806d15b2124c2d7810d0b1a03048638a1280c31cf43a1805f15061fd439f8b09075a085402e8741160e1ccc2e48411081e05ec0c08a1307e20d6c1e683f301f6068c08d806111b103ee39e874300be2a0c3d6821500ba1d0458385c90b8a1044207840b035e02d446c8117029203045d18b53039607e205ac7430e7a018617982ef148a088c526405f8fea1eb43c9873f0e7a1d0c58483ad042a01743a08b070e661724208840f0cc60d7c02f894300c216ac29285290a5a2bdc5798ad901fe05ec0c08a1307e20f341f982010182045c46c80fb016903fe2e28411081606ac2718bc681f71d0c39e85c508160fbc17980fb148a08040368a1302f6416a05ac73d0e861d0458380610a5a2b642928af70b561e4c02f894306be1fd43d6873f16120eb410a805d0e662d040bd818114260fc41e683f304020bcc07f8a4500da2c4a030c73d0e861d04583879300be250c1af873f1612198c18b88610ef2085439985c50822102c35d86bf00c2049409b81af21ae06ac57980410162003405a814911b2052c084810e82971d0c39e848f0926036c20a8ad8821301043a1873d081e0ff417982ef05d229145268a7500da09f456c849315ba042406082d88293019c0348a80816b1044205873d0e861d04583879300be250c2e28061024a06ac1af873f1612198c39988610d761fd43d683ad042a01742e4840f0396041c57b817b0302284c1f883cd03f20fcc06080fb0169041e41987ad0e7e1cf43a18b090ae2085402e8741160e1ccc2e48411081e1a241f88179142616342d781fb018203f405ac11711b102c639e87410e86041c58340618e7a1d043a18b0706be1cfc58486630e66218435d86bf0f26017c4a183171066018405880b51751041e0ba817315ee1a241f840b58e7e1d043418411081617140d780410d0a20cc406873d0e862c242b88215160e1ccc2db84d5173e02d420a8ad91502019c46c84930b5e1114275841f0a2e2bda05ac73d0e86036c20c809900d22362058c0610e7e1cf43a18b090e822c1c331831701622f1c271868281631cf43a08743160e0d7c39f8b090cc60c5c1d68571042a072402e87330b9216fc2db8411081e068c08e811b11b2026406d907b15b2124c2d7815d06421f8c26b87590f4e21f40eb86f50a9a041a030c73d0e821d0c583835f0e7e2c2433183ad0ae2204202fc35f042a14c4094819c80bb1cfc39e874316121d04583809100c2250c10b853106ca017c54180b102ee16fc208840503c602c439f873d0e862c243a08b0700be2a0c331805d05da003408e8149178d02c639f873d0e862c243a08b0700be2a0c33180b1142601844a183650a620244399840b07fa05840b183f1069e1a1435d88610eae1e940a580b5133d052e10b857102522a2a05ac73d0e821d0c583806112860d9429887330e7e2c2402f8a830cc605840588a1302c6) (ReplayFast.packedGroup 6 0x85432e873f0e7a1d04585805d0e6601a403688db148e0bdc24a85f318b230d40ec8c670d72193c431867b10ca10543bd8ae30132043a0ecc73f0e7a17142db868509de145c57d41858e7e1cf44d0805f0cba1d04585805d0e6610442e2840b062e0d7c3418185128a06bc02081d715b6105431f41d7892217c4296865e830b1d0439f805f0e7a2c2c02e81290bd22e8a0c0cc59178605f62788afa82f305140064051948e014456d41778a1a062a0b9c44f0831041e39f873d1462041c57d414b8c9e1752084c44f00e9041e0b38bca815f3fbc05740ff8bca41d2057c3fd080a0e5405740db81b626744c581bd12b9036e06d89eb03662b02057c0ff0bfa03fc05782a10511040e5a98bdd03962e8a07fc5bf015e1d0439f85b701fe040c2ab8653200a19ea081c0ff0b7e02bc3a0873f0b6e194433d90050aa903fe07f873f0e7a194437340ff816216fc202841103ca03fc5eb873d158216dc20883fd036627ac105810310963152081c1210ca63f72058c10701620e1c1c48c0281ff1cfc39e89a1133a262c36781070163304c1c18c28815f197439e85bf082210141fe81e501fe023402f839102a205c40a580b1015e038c081899d131625740de8106820710141fe839102a205c40848102816310141fe83910b7e10440f2805d0e861cf4158863d016205dc55a862316b605cc5f041778b7e101420881e507fa0e4405887430e7a0ac431e805d020e06dc575862316b605ce0e58ba481631d0c39e82b10c7a017439f89a1132226744c586230161052e202808d07fa0e440a8817101821cfc39e80e501ce02bc0a589a112ba26744c586cf037a2fa20b8c73f0e7a027a0a8c73f0e7a16fc2db85590aaa17ec32c86e4829710141fe83910e7e1cf40a5809f0211052e10a873f0e7a1ccc5658ac113d615c41d686f90b120f440d9888103fe05263af87b282131cf406d8107979e2fa41c28bd082071cf456089eb03662f5a07fc0d501fd04063a1873f0c3503fe04787430e7e17f430a40fda09e191a07dc05d0e821cf456485f31451036e0db81b1141d0356150808e815f1cf4057896e81631b3c63640af8e7e1cf453b8a731846297a02fc7410e7e138c195868280bb1d0c39e85bf0822101402e805f03ca267a04fc5fb0dd1017e02e873f0e7a1d0c5848741160e1724208840f081610141fe805f02c2027c08d908111b2250c05780db01322c4c0cb804d167e29144ff8b5d0cc62a0c111861a815f1cf43a08743160e103c1fe84050816017c0b0809f2102250c2e4841100ba046c46c873f161202bc330866315e62a0c20a8ad9142a013c07d8b12815f02bc2e4805d0e7a1d0c20783fd080a102c02f8161013e42044a18411023623640e48b3316ba065c027804d012e2ea456c8a45149a1054111815e815f172402e873d0e821d0c583840f07fa1014205805f02c2027c840894306ca14c4208811b11b21cfc58483ad0ae2085439985c50b6e197413786f910f21d5c41988610d761a1428d8af709e613d45a88b29020616ba04fc05f02c21cfc39e874316120eb42b88741160e1ccc2e285b708160ff402080d515e602c408089430a620d9407f81070cba027c06d841515b2135405786f921b621e4540875710c21aec342851b06a62bdc017824109e613dc21d8c30813f1724207841100ba1cf43a182150e7e2c242b883ad0082035457980b101fa076404c88d9022e00ac04f8a4d08ae04044a18741160e14c41b280ff02522a0c083865d00be0584399840b07fa184c37c82230b9e21e43ab88610d761a141a783f104a20ce419d8bf0820f1cfc39e8743161215c41d6804101aa2bcc058810112861d04583853106ca03fc0928129020e2a0a07ec73d0e86010406a8af30202250c39f8b090ae20eb40588741160e14c41b280ff02522a0c092840b080a03f432e832c81fb1ea43ae887f0e7a1d0c07e40ff842a03fa080c0b100be058439f873d0e862c241d68571042a1ccc2e28411081606ac0b8812503ae1ea43ae887f0df102c602f81610e861cf42e285bf0b6e104420583fd0416284c0d881b3158a2bfc2ac85550dc202c44a184d70355035602f81610e7e1cf43a18b09075a15c43a08b070e6617142df85b70822102c1fe86610a5204041058a1303662bfc2ac85550d9212ac37a887d0eb2209c266812502560352080c73d0e821d0c58385290e7e2c24330805f02c20eb42b882150b8a10442058101128606ac09281d7016a1e9a080c529042a0d9409580ff83420bc40eb40d58356250a058c73d0e860ff42db805f02c210441058a130b8a05940b18af707e212d428d86a7016102d63ac8827099d02c634f85d480c300ac86a405f80be1d5c40b873f0e7a1d0c58485710b9216dc03080b1016a036c868844f08f2121422c40b58e861cf439f8b090e822c1c1d6805f0eae21e42b887330df2198457984150163106c02f875710f21cfc39e874316120eb42b88741160e1ccc0588a830cc61bd4364873f0e7a1d0c58485bf0b6e10141fe8395158a1b3c87140b18162049402f875710f21cfc39e874316120eb42b88733020e197437c40b180c2017c3ab87e10f4a1cfc39e874316120eb42b8821500ba1d0458385c90822103c20283fd1516075c05a8a830162236408b802b01fe19740808261020e0534221808d01aa0e440a88a12820f)) (q (ReplayFast.packedGroup 6 0x174207840b165a17cc35b8a47166e09ac28a89aa830b017439e873f0b92103c208810f0232236c17b8051024a0ff40ca81f90c3a061416f81d58bfa404a0c2c61d0e7a1cfc2e4840f0822046446d85b708fe01a2087c1d50082019c20f803f0e7e1cf43a08b0b00ba1ccc20783fd15b612442f8852d088e204c41d88531702043c46d807305ee09843228bfd0c3a0af40c2410f80a200fc20885c9081e045c20d8419014e02cc83f822a80a3019c02f873f0e7a10442e4840f0816101402888db0232045c22784190166040e196822a80a3019c028844f0e7e1cf420285bf0822014408781e7134201743a08b0b15b617c4081410f8082017424a82f70432019c20f873f0e7a1d045858091021e1e043ff881503aa2b6c2f8852d088d0756227806680a3019c02881d5020b017c5d4873f0e7a1d0458585c50b7e102c20281050bc20cb4542866715ea139432b8ff483ab1cfc39e809103b62b6c208840b0b8a06bc4a280f70e822c2c02e81d503e607620edc73d0e7e104420585c5035e25143a08b0b03b60172028c73d0e7e104420585c5035e251402e85bf080a079c0fa89a1025604a457a8a8503f6025c04c8a4f15c6088c20a805083f71cfc39e87411616017458981db009a2b6c5238101882a088c08041f5967e2c6c07c8b6480cf1cfc39e84110b6e0ff40fd873f0e7a1724207841100ce046446d85b708f62bbc0628b7a83b714c424a82f7043217c4027810f08921e043ff881483ab10442df84051191019e39f873d0e822c2c02e84110b7e101402080670be217cc56d8a4703ee01b4035894511b6085c1b28531092a076c08787ab0efe1e043be812510761ffc42887fb107a1e5c0cf81d503c607ce39f873d134204ac0948af5150a105411180be83ab1cfc39e85b707fa10440b0820f142e049439985bf080a2cec0f381f303ea26841f981d50b5d076e39e873f00ba1d0458580670be22b6c2f98a4700d6236c036894503ee010420885bf080a024413081db0c3a07e409281e71342025c0948a4f04462a120fcc05d092a1cfc39e8741161625142988365042e1ccc0d087991076214c32140af934204a4542406780ce07dc02e873f0e7a1ccc2e485b7170230d40fc80af0c8a122423d8aee815f019c0fb80410e7e1cf43a08b0b109e215442887ff0f8202bc4a2806d148e0d8c12d40af8f2e219c5868c350e7e1cf43a08b0b0e6617142db83650a621af40cf868509ee058405741f780ba1cfc39e82f505ee291c03588da80cf010439f873d0e822c2c02e873315b6124429681f7128a2e0461a8449102620ec42981f90c8a3f2c17b8a4700ce236a0fcc73f0e7a17242db861d08da120457741db8b9216dc20783fd03b507de0fc81f683f7083450b41f980ba1cfc39e8adb092201043a08b0b0a5a058410b8365033e1e6c3ff8815089107de39f873d0b6e0ff4208820f219a285a0edc48105c201a20c2c2e114ed00fe02e873f0e7a1d04585803f020f2a3456d40698e7e1cf4577805d14ee188c0fb403f8b92171401f842f08aa00fc0c2861d085e017439e873f00d2236c24a82f704321d045858733082217142db83fd008200b40328063041e291c4a28a170be60d8c2988645109e214443387970d7a067c3428106807f1cf439f85c90b8a2bbc01f81db007611520fbc73f0e7a2bbc3a18a770c7a031c5c241db8e7e1cf4577803f00d2236c20885c50b6e102c1fe81ad041e251450b80c5162e01343ad8a46807f00fc02e84890e7a1cfc03488db05ee08643a08b0b0e6610442db83fd008200b4032820f148e285c2f980c50c8a043442981d790761dfa034c4110b92103c7fc403f8012001c39f873d00ba1d042e285b7081e0ff430e862314ee0b845128245007200bc01e8945155200fc03441858b9216dc217848082170bdc24a810a820f0594057c51f15f501a628f810680bf017c20885bf080a078c02f873f0e7a1d04585805d0822172420780af21ae2514034818503ae2b6c08d875b11b607664bb8a4680d31cfc39e8741161602bc4d0805d082216dc1fe802d0056083c50b806915b617c486641d78e7a1cfc02f80af21ae251400389a1082217242e2840f030a2b6c22a81d9006e046405c41858e7a1cfc02f90d7128a1d0458583650cba017439984110b92103c2f881d71746013c0cb88db116e2f0a057c73d0e7e02bc56d805d0e7e1cf43a08a8d161502be137873d0e7e061454289a1042a017c32e87411616017439984110b9217142df85b7081601a40d78455128a02bc1b2853103b22b8c426848d0ade088c52385f318b21afc4318865106a16bc5ee854b0aaa2c120ecc05f0e7e1cf420a8af502562e6a034c73f0e7a1d04585806906c60d94523806d128901a6227804104de017c32e873f0e7a1d04585805d0e6617142db8069128a14c40ed85f3148e01ac46d82f7092a07dc35d86850a2e2bec0fc8ae3082a2bd40958b9f03b22e5a0fcc2150ade026408787810efa1ffc428883d0f2e16bc27a819e83ef017424a82f70e7e1cf43a08b0b0a620854431886910ca20ec3bd8799021e068404c812b15c6105457a41db8e7e1cf43a08b0b00d22514298844f008209bc10a805f0cba017439985c50b6e2e8c62c86bf0256218c4348af510ca20ec20a88350f322b8c0cf848d0ade0584274851915f501a6227804104de) (ReplayFast.packedGroup 6 0xbc2275c3bb212913a60168aa2899b0c54243827689770fcc2d7909d0ff9124e3f983f289230fcc3ff87fc891b0c5413c8487a0c21f6a241c5dd08ee00dc21e447d8112044405d42e3890616d423e42dd85ba0fe4171405180520142242c08d059200d407a445d8cae1752224c603088f19642ea42f18bfa0bc2222c74d0009110e164803504a510d630f8ac0886717f42ea442f81f20342208cfdf0fad103e2a784b0881720bc3bb440589ee10a21fec54f09650fc64e980c5118d0fbe01c800c87db1d2c00243cb805e00321d5c4b508350e9e35b868e87270cbc356436384ae08d21adc68f100e0bd6422885a85e7211443842f1854a0a22176c2b701063fca172c3fd080a0e5a14bcfdf0f850a563a1873f00ba2bf43668aba85232164421427d80fa4072137c23704b700143a787bc81f703ec2e79012847713c401381e281f71cf42e885cf0e7e03ec372840507fa0e420fdc5ef0d1d07e636a904d096507de2f48ac883cf1f2c36a87f110e9078e21481ad800a200c4368746830b21b4858418190da210201fc6d10d9e00fa07dc185180e16fc2db8559080a0ff41cb873f03c631545eb8389188a03ec0d681f681f7312420783fd05b608f42f1818101f5078e2ef85db0bba31545eb8bf718a230b41c48085005209e43e1886d0f6e08dc19b8c18830b301c20283fd072e078c2df85b70ab231545eb8c4907120ae40c28bf703ce1cfc39e8ab1156a1b2c55941e385621d0c39e863d08d231540f18bd683ef1cf401f8a730d9e297a0fac61f117e03144e041f38b7e16dc2ac41e78b9216dc2ef85e508f1078e2ef85db0bba31145fb8c51185a175c0148c4d204e09bc62041db87221b920ecc5d7189906b652d86cb14b90616312862300b906063858c5082fb29845678621159905ee4db88cc82f30c0c08b41718b321cc20a8cfd504e5053624f85750b99043e2538116821b19e42bc8706820f0eb437b41058bf21902080c03301d502c62d78831040102be308841c80d300147fd81c080cf16bc80d819c80bf14e40d540518f7e08d201fc03f01821cfc39e87411616017420885c90b8a16fc202805100be2bd429480690be217cc56d8a4708aa01ac036804103ee236c4a28219092a04341b2877d10a21e5c0d081250256078c4d0405f80ce014401f873f0e7a02bc02f80b117460034015803321ae2cb45e18197128902c602880af00be30d4033803f0e7e1cf42e285b709ae003462c8033178614640be405f986a1cfc39e805f1746047408f8bad0301017e02f8c630e7e1cf42058405024a043a057c06700a200fc060805f0e7e1cf43a08b0b00ba17242e285bf0be217cc56d8a4708aa1054032806b008207dc0368ae3001a236c4a2848d04320d94298810d0f021df43ff8851107a1e5c0d0812509ca12dc25d8afb160a15842c2406780a200fc060873f0e7a1d04585805d082217242e285bf080a02240f289a1042a019c2f885f315b6291c22a806b008207dc03688db128a12541b28531021a1df44288797034204ac0948af502022a12028c05100ba1cfc39e8741020e2c2a034d0d317ba307c39f873d15960e1c7f78c6880a300fc01b873f0e7a1d04585805d080a0ff422780690be6291c028800d011a0e4456580b102a205c2028c00b0816103c135803f006e107c39f873d082217142db840507fa02bc092811d041606b450b8945042607640bc842b17622eec07a82c9072201445db40af80be1cfc39e84110b8a16fc2058405035e04140f1832d015e2512034c03f006e113c39f873d00d2291c01f8037081605340928b0d0e7e1cf420885c50b6e0ff4033800d023a082c5e18179035a25120bcc73f0e7a285c01f8037083e102c1fe816303b22aa4215900701e9019e60f803f0e7e1cf420283fd011a019a0a6c05f18c61cfc39e840b080a2e8c087c32d183e0c745424069807e017c39f873d0e822c2c02e84110b92103c205840504aa08a41138069128a25dc46d811b01663f9c20e814d065901a601f873f0e7a10442e2840b080a0ff40d78179011a307c033c39117ba302c028c3831595013e045800c807f1cfc39e8741161601740838067009e00fc39f873d00a2076c08e800d030a17242078411021e046446d874116160174205826b148e08a411385f302a62e0420e80f9015a2d4a033c41100ce16dc1fe817b08560834027803f0e7e1cf402881db023a00340c285c9081e1044087811911b6017c3a08b0b00ba285c0c9834900d203e40618a770472291c11482270be6054c5a980ad083905ee03385e5009e076c39e873f0b92103c208810f0232236c01f805f0e822c2c577843d02f6145450b80c500d32e245c086b71719013e01f873f0e7a01440ed811d030a17242078411021e046446d80670b6e0ff44a2804f009a2b6c52381e703e610ac0348239041a06220f9c11d082216dc1fe820d0315079e39e873f0b92103c208810f0232236c0c2804d148e102c13541db830a1cf439f85c9081e1044087811911b60864028812500ce107c2e285b708160ff40d6820f128a285c027804d15b6291c0ec842b15de01a40628b6902c6401c55441d98e7e1cf43a08b0b0a620d9402f8afb02ca16345e3819d0f22221441584f90d6e2f0a0c2c10f00ce1cfc39e84110b8a102c0ec81ad030a25120ecc05f16661cfc39e87411616)))) (q (q (ReplayFast.packedGroup 6 0x1072540c6150c2e0ee42be84f48c63126c31882ff0b5529ee2f2843894e7173c530c61914bf185452ec4a10b55293e362880a949b0cd412d8234946314dc2b74a298a6612d428d4a258242143c32b84c2942b0ddc2c646a58b3e1a924f5c0f313af16840c383e104151a961f186a50a5915162a28379035d2706185811a9363151429c86ac935f14d42a1818e935b15140d541918076145421e418d831a00240c849ab8caa41524cfc46708312676045828707b20a2240bc5750aee13123c5c0bd01720c0c08c403f807e205a3afc03f0ebd173601f878a8aa300fc2a8414d807e0532209c03f21410e6e01f85cc873300fc209417587320fd41cd405f82ea017a4c8c03f050e093c129829b06d2104a212c023084922164428a0c931306cc4c442738ef609ca4c5c255045125de2c983d5218125961ea86f691d3255c0b188e891c725340b288e28e8f0cbc2738746928f195483c48db928e26bc0db89ac91b312d42aa48c9822201c242fc33510bd22fe1c48278916f135c20e488b8a2a0d32442cabf0362266a43dc08d050d21e601e825081a3020c06847438072093a0fcc70b03f11d0620580d28e7f1b2c4f5473d807a10ea172c29f044d0a56017826100e907ce1308226807f00fc62241d98be62b4207dc6510cf900fe01f8c550bf603ec0ec41d584aa1fea02ec5f90ba900fe0ea826d0d9207cc172805d007e0a542f4873c807f1d0c3a0873f007e1b2c56185e9158d017636481d504da01720eac1d5180d1cf63a0873f16021b3455e405d80ba07cc17285e90e821cf4581803f1591079e0f3827890e30bcc3e340fb81f642ca436c2bd004208ca432c03108750a962fe82a501160a1a431d0d90c6d217e012874890b724a40b289d6814701ec051485980fe1332361c6c31015215606f888a90a3098442848538bf642ca428c02f049d213e03f884d870a133241ac01d106904560038117022a0c1c03a484b83c207941db815a908b16ec2d9853f0a7242da421c5730ab12106074883c907f00f4129483d87ca083241dc06d06ea06ba41bc44d083520d60d68424906703d4076883185fa046a417c3df069d20b61138229051a0c5c3ef479b87061e6a415c539035d20a681982768ea300643a8482786720c52412c5a504191dee146877a8387111432f81c2902f0ed417c8412902b177421c481396a22d3c20948118bfe0b4c5f6480da06609d2118c3370461202619b831090071cb418847ff889e09aa3fec229044e0c5c1468311090e09d23fdc31704511fe684d86be8fef009411a47b189e60cec3d847f589de1e3a3f9c49b08711da600d87688fe3424c37b47ef86de09aa3f6c32504511fae25181788fd313cc19c876e8fc73ff422247e188de1e9a0b8c6eb0dca0f8c0b847df84ee1f6e243831286ab12fc273841b087e1e3a1a8c35507ee0d423e9c38320411f3e26a841a8aa315442a985cc8f9b135420e47cb8032004422247c1803a109a3dfc5ff21651ede26584ae8817102c3e447b3903e12ba3d8c02502dd1eae19d8025046d1ea6227841a8f4f112c21c47a5857609d23d0c49708311e7e848816e8f370cdc24647998dc21fba3cbc2b7004208da3cacfd704e91e3e01484268f17106c20c85330aee17323c3c4af0f0b10fc264841a8f03004c818477f856e09d23bec441084d1dee12a82268ef31f2413a47778832107421f84c90ee3109c81184ae8edf065c00880190edb05b43c684448ed740c43ee83108ed300442e2476586d20d3a3b0c5ff0bbe42ca3afc6510bfe1bb4375871d0dfa104a3aec32520c51d6e1888131095d1d66193822a8eaf177c162875384ba093a232c46508391d4600890308e9f009c213474d85d6053a3a5c2d5049d1d1e265831d155d191e15882528147005c07c800f07da191c051474587061cba399c5ff0bba42ca398c1a302b11cbe13b83130e5b0a34395c3170455115e2088426830b10fc22b8418827306142df412f800204e4097872986221e2c0b64711889e00c403845af81be16ba0fac62503e91c3e39b90da880b009c2024707a16a42aa083c737020d1afe39c86be8df31cd438746f78e6a1c4235dc7390d751bce39b86f28343085c0d0419d842e06720cfc217033d1bd639b86f48de31cdc37c46e98e6e1bc2321c73b0c851b9e3ff87d28dc320ec3d845c58fe21712363c7f10fbd1b163f8878e8d871fc43b546bd905e1e8235cc82f0f0d1ac641787708d4f20bc3b445d990a2176234fc8510f9d1a26432882c8ccf2194413466390ca1faa043c87b010d198643d88168cbf21143cf464d908a1e12323c8590edd191643687648bb320fc2ec45af906e16ba31fc8350b5d18de41985ae87e71fec1f945c98ff20fca043c76d010d00163a280048b8b1d4c00245bf8e8e00120fec21303f907fe10981fe8403084c10041718e7a05c2086c73f021908663a0908a82f308840bc410f8442043a02fc21f00bd042e10c810a8b6f1cec87245ad80763fc208dc2210235045611081148233088408c41178442045a0f0c21d03c1077e10e81de83cb08740f2420f8436083a105c21b041516ae3a1864c835f087c0d741a9843e06a20d5c21f035516363a086c68b0b1cf4398456f8e821b122b0c7410d85083610d820c8a971cf4397452d8e7a1cb2294c73d0e55149639e872889eb1cfc38342f18116) (q (ReplayFast.packedGroup 6 0x6cc2b2869301b60df447a86cb0dd221f4333812913c214ac0e84129843619dc4e3812909c62eba1bec21b043a2f540db831f0366239410f86730cea057c4f0812b17310c7e5ea81b711ca2ed432e821b043a087c34980db063e19cc33a815f130225c40988b98863f086c10e894f07aa16242e3840911ea1b2c2b1837d0dd106de5da865d17aa171c204821b043a06dc0de869301b61b442c383c9063e256c1d186f306fb21dc44186f90d0a15ba18fc21b043e087446e86730cea057c4aa894b02622eba0f8c5c7081215bc5ea81f10d2a1a6439d88ff0e7e2ed432e82210436084410e837d03620e8445a83c305ee1a4c06d837f13d20e1c339867513fa2734095835d063d0dfe10d821d17aa2ed40d8869301b60f0c1d0868511fe1974108837f110a283437888771102220c24886f906b2162c4ea869b14010dfe10d821d043e19cc33a815f13fa04ac5d7437d8e7e1a145ea81f10d2a1a6439d88ff176a088410d821d114e256434982f7078e036c2c9837f0df2221c44790d910aa0e7c1be89630542304242ac65d04220874379849113360d7433a897486ff086c10e8bd5176a1a4c06d8959078e23fc32e821106fe27a41c386730cea264c4ba835d02620c7e853908f063d1a5634a873e8d33086c10e8997036228220f8c73f03e22aec34aca0b131107c62e384090ade088446584950436278c10e8bd50e7e2ed434980db0b261a54342864f0976310c2f685eb144e2aac34c85cf0bfa283c389885503e1283e10d821d17aa036c2dc85cb081a0fec310861f14b62ac416d8479047210ac35946998e7e193c10d89e3043e24c42ea86970d322ae40c68165177d282e2e5840d13cf193c25d85aa8d2716e41fd854b0a5a1a4c2fc814a92cb2f544b28abc910b2f5410d821d11092666150828492cb086c10e89988e7f312c2eb8c428d9f177c2c246cd8bc61752321c5db029512ee2ed805c87e7195c82941f185ee190a0f7c70b0d2107b60f686cf0d9a283a0f6c73f13c5075e01b80ea83a304ac26741cf8b262592085c1ed092a0bdc25d83f3039e07440eb908d021607ac0ce41ed85ee07c40f781ed07e6075c8468a0a8d2b086c4f1821d07aa0f3406d8695150d0f0e10d821d07860f244ea869501b526262e384090add1a562e384090d2a15ba4c3c21b043a279c0d9898691eb086c10e898891cb086c10e821f11ca06cc47a4a0b8216072c0ce4999933206c45054a0d836215c450648ff8436087410f88ff036223aa4f4c21b043a1b4436688848d97086c10e86cb131326244f44bd7828e06aa5e8c2b90f352f3e27787b68eff020c3bf4bcb86e2054c5e3c53f035d18a615d8628978b0dcc33b858c86070c0c08d4bc3810217125e0c4db09be0e6a5dec01d08512eee21d849908791d063a08278976f0ff42a79088976b17ec32886fb0dd52ec615788d908ce185c541861890cb113c4324b138aea106c24f8b12960f17f45834bad89a2106a445c40904360fec10f803b0312222c0c54ba9975201ec0408b4297532ce403e8b6a953b088410d840d07f603c4076803505b5280e10d821f153a280c0b1893e9543086c10f8aa1140e058c4a04ba58436087c47c816713e52e8e01980ec973f2c9c2208c569737088410f806e972f10fc0384b8f8442087405b4b8d980a020c5bc4b89969a01f45ea41778436087c0908176970b2874110821d00f22f5403e904916992876602808517a911762ed845c8deb0eb437a49218fc60c52461c221043e2874490804d11852e061b5825096f70dbc1b3825096e7174c1da83b90c312366157822a81e715cc2ca88d881e303c400380f296df01bc03a84a702f1226e459816311352da65fa833b177d14861b382288a3b14842d9851c8c7f14d428b4567891e159c31f4b6586d242ea5aec02d03252d6e29d853308750aae15682a907310a9e15382ab07312d4e4f5843c821b0ee4086463d887a18ec31e85ff0d491fce57687f30b550bfe17f863115da29ea3a5c0350bbe1d2a057c0af0d052d462f1907c968300e41a18252967f13c42574b3b8606089a59bc5df005e09840f988510eae08a4169803f0b4f00bc2d383710451169e037810f05290fa61f485a704192cce144828b053a0a64596c2c70731267614f899c96530a8430b499d850e0a244ce8b00963b150429e841a9637168c58bc3e30a592c4e2ca839b0a6a430a107c595041d2c3e08e800c961b0a8430c4b0b8b4220f2580c29f05ca2bdc580822a960f001c581c289050e089c1158aff075e2c0a580c3af16012c16300828696070f64580c2fb07312bfe115836f044d2bf6134822895ef0a7c172836f045529ee01e8a7a95db12942d54aeb877229ca571c26115b12b6e01a85df05aa094a56cc227076a08a2568c03d087929862fe829d080208ac1dc8a60959f125c23f4acd853a412c1db822a8a6f1aac35985370b192b2e2d1854a959300bc132824a907f179441f4ac7832e016a562c3bd07312b0e14583b1050d2b06527816c841f14d40a6418785c600f41f085a505c611fc10785e50932061c21d4ab58b4a169c3204ab386020ec41cc4aa9849e092c2e783d705152a2e01a8a8a951b088410f802f15192a8e5e681cb17212a36130806e95170b2407541918bc20642544c0830b892a16110821b043e24cc44d80c511f92a0e1dc860b021a) (ReplayFast.packedGroup 6 0x3a0a3cfc79f062921a6042886892c3258408f811d1d35258672f81211c69232e04288ca92b338e408f8ed6835b009c0d6874092ab38ec08f8ee2929f01fc0428d6e86b70d6c094491d832a2472498c5a50415247621f807492330ac408048ff8e82408c59f47d58f061f52465c6f70706232a47ac06f021e01d246dc43f11b523ae03d9030819f1dcc06748c98a7614fc4644699863a1a62472c2b1046515b6013846d057607ac2b64839803a20e246dc0f700e5232e3e48276916b1f243bf48ab8562042a453c08120610da61298369049d1e7e3cf87d691470e1c5db488580462f0a440c547202d21fe130874a90fb09a4191822490eb40a42574869870609da430c4f1204a1d0242ac195027d20ee27784269073009c66248119036403484881b902dd1fe619c8ae08f370c7409f47938d8e21d23a7c0270e9d074e08880091192074c03947658e2a01ba3afc4f1004e10a23a7c4f120522cfa3a2c027103e2cfa3a0c4f10e9d1cfe16582528e7b13bc2144715834e06ac2a18072817702dc05d857f21711c3e1b9858c858b0b1412646cb876e0ed43658401076e0ed408c80b68def009c81846f5a01612ba379cadf074d1bc616982528da30f9c35546cb817a128c05b46bb87ae0e6234fc2530eca093a34dc3d707b220fa34cc38306251a5653c89c502ca2462349c6931396058c48e469382d2059c4794677843e08740ab467585620932339c3e70a95199e1658ac28cc3407c0b645af8a2a16bc0c8463d832a016a31ac50b0985172628a85b7807610ea2d7c6350d65169e1c3854f2019155e2ab80988b1f0e1c2a790168b1717f44c84587810a1d1204dc52b013515b604187408acf00945264565842625da2b1c0850f3515760428bd08ab709842d3454d806e2d4a2a4c5dd0c7914b65468b368a430f64580449581321d7a0e6c497039912461b48520891f047480c448b8bfe26aa22dc2c7155111662fe899881bf0ddc06f43c98a7e2f5a1e1c4e308350ea61508b06874b04847ee43a38b2a28a21d0c08d15150e7e32a871486ff00a4119437d8bbe2042084c0310211041e2b88106821700e408543798a7a2f120bbc03b02ed0c7e2f28ad085df179439e42e98a82285216cc4a913810a4e1bc89ac8423150c41d41f1854208aa0f6c25104a6097c12e8b2c83a70dd40d541d1893a045a0e6c4990831053e2ae85b10ab504a627b84268217178c1a4825281fb0be416c40df8a7a163206dc37102a60cb205ac22f033e0cf486f8790813704ac0d084cf10721e4a04ccbd50442086c108821d043e1cfc32e8bb50252026c4b28739029e02644f189311196037c29880db0b2603f41d483a503a607341d68a4b14fe2afc33c8611156e2ab405a856681fb026c10d809913c608745ea873f176a037c06d83d50252259410f893106ca0884465814f0e72084407e8a4b05de025c82140fd813602641088bd50436278c11088cb029e087c498812912ca1ce41b2821d0e7e2ed406f80db07aa14c40858abb0b261974306860f110a2ab42b886f1091e218a04cc14f0252026c4b287390e7e2ed432e8bd50442086c108821d0b96103447f81b107420d9445a80df01b60f2407e8699013222144f48a0d0dea21dc44085ab1106124430e82e90dee26fc2c7863113e902665ea809b042204a44b2814f074223fc1b28221043606c445a821d0e7e2ed406f80db079203f434c87390c1618344f788db017e02641778b610b920e2434f829281fb1ce42f482f7092a03f20a7c1290136259439c873f176a19745ea82210436084410e821f1306229c47589590a620d9406f80db0b26053c1cf83a3073a258c4cd89750c22183433c898d0d32264c2b385e90ff1053e0e8821b043a026c4ac8bd50e7e2ed406f80db0b26260c1e3812912ca087c47583650a62088445387390cba08440a782ef05ee07b44b18699110a183c379898d21b2123c2b68636829f1ce410885cb081a053c249909b11061afc37b85e90c3a16ac34c41ed843a0884453898317aa0bbc17b89630c1a1a620e8cbd5013608744c1821b0e7e2ed406f80db13d204a44b281ed0bd2074434c41ed97aa026c10e8983070e307206fc5b907f607b204dc73f176a2f542dc821b043a0fec04d80df0da2036c0f6c54b0a5a06de32784ba81bf1cfc5da8c5281371cfc5da8c530436087404d894f0b1208844518bd511ca04a44c385310e7208442a480df12fe123c31b866108b1037e5ea85490436087404d894f0b12088445188e50252261c29887390e7e197410880df10c221a486c8819092a2614305860f11ea258437840df81362f544728129130e0d94298873f176a19742dc821b043a0fec35d86bf0d0a17a4296898501b6182c365409b97aa2394094898706ca14c439c8221043608440d98565115606dc47a809b0a9a037c4ee860b13ca17a424a85af0b6d037e247809908b5026e10d822111561cfc5da865d17aa08740f686bf10ce037c2db89e50c16183405f89dd11b6026c5b041ed843617a44f281d18c1a2a0c11541b7843608845ea81b3115615944728129130e0d9429887390e7e2ed432e85b9042208742e5840d07f60eb4378870f10ee21f443f85e91106426c4f286bb0b561a1430e852d01b607b42c386f710320f4c24589b50c62277a094c73f176a19745ea821b043a07c40db88e5063e))) (q (q (ReplayFast.packedGroup 6 0x128c20c417f8fce05fc2674fef89523fba14cc29911d7099c11348bf804222fc01088eaa03f117c20c501d89e612ba80dc5e510a1406659f87850e81404e03f80130b7d1aee1b386baa01b0e0c3ed8868a0170ae4119464b8bf2192c540475385861d4a803c6fb0bf62ed437285990ae61552596c4cb16592a9e1698b40907b00b40d18b6e8d2b0d2401c82508d2708ac113831704aa2a9a2bdc15702b615ec0f242e38d261a520a9c15303550b3630186ec85830b34160418785c6061c2d2883d107d40162f185e50a393ffe01c81889ff70c241134ff99e2a3c7c2a78eb2961b17f45864ff586e206227f9c51d0a3614d421c4fed84ba3fb2498c0eb126203ba7f8c0350495223e25485aa8f471e8c44746e78dce223a7f7c30b022d3fb614c82269fc7194c004820f09853f7632984c49fb70c443eb8fdf02513f662a085609faf1944340867b0a820dcc2b74fd1832e004409f4fcb8076140c0d78188877b185c30983bd0af213d2795c65309aa130a41ac4411069083e107841a894b1294309420f883a083c2624c738b2e0e6a637c2b7057a3caa217c4ed085d31b6195822893170c5c4c5856688b700bc22d49858022261204dc56b0135159639a856498a7022c6294851805e2142514c0111451156e203855a96272c4c20e4c238bc6308a4dfc037137d1cfe2ef873e8ccf180433345c98bc21722614c73b0e6a189a0e4c16d03920c4256fc03521a9217e15b885e85830b041cc4a278ca203fa4ccc5b30aa90ec61d8839092431bec371481185424112034c01f010211147fe878d099207ac034479f9dfa30a451341bf804e13c419a8921102206fc0dd879e92430cd401384f1088a40b456f892083930c5c0ca815a80d3266403481c906252676045899c941f022c5074c69a0b616ec0f249e3804a278a633c08d0511318e1dc832c98b31bec8424c55866e1e5a629c603144d314637d8a72989b040c624c2a1188b1bec30a4325864a2bf2620c19503190c36403880b1ffa40bc404830d20411dc6014877097db19445f6445b95c62a3413081f30532116a61ac33b0f2d2b7e3c681bd02dd204601384f1102212ca35ac6810cf60c5c35a831115be1a3a407c5e3128d09ce2778273095e206c4118fd30d8e0c3440441a1901e0682618c335062230b618683148deb00a415c8150861b0c5c186822904aa4042139c4ef0dea40820a8c151062e0c4c3eb87d91fa61f14139823282a308a41158255051a05441194c298bfa3bf2613c2290456097c1534c23868a0b44129445b88b60e620fcc4ef03f10bce1798444983f23646c74a018c9e1dd2179cffd05e60c4c50086d28d9b193c3664ac7867213cc5634c1d98862c0a60cc54f1f19304e27783fc82330c1c08c4c11a03e12ba0f3c70b03cd1e4e3c986d497bb19f457e8bdc981f05840914c0b8ca241e2603c4f306721114816878d1ffa05bc0de882698070ce42798aae97fb00840408bf784b640225f8d08704f9293637d8a4d17692fb637d868097d32b0c832839897cf0cdc8044be580f6358a5f0c01b156d2f7629e856e84e30cbc18b825304560ac4146827095a313cc257833515a12f5e00c819702d92f461c3840f201640825e2cd130e6634521b1c01b06c52f0e2aa8098975f17f40a54b8f8542089a5b0c07f1a85040e58182a1080610240814b038bfa2c0a490c025066a2482256c5e109592d4e15d82788e93009419a8748931317844c44749870a1d22581c00b05422c0a4fac021070a020c4fa455787f6170420183950aad03a62f0800901d12cde19681f0965b0c742c74b07950208aa074c11d01d122fe3de82348bff021445f44478bfe111a563c081003e07ac563844496030cbc0c648b5810622d24ccc081003e07ac4cc8444931b26343544ae1989e36ac4ce8f4095a3206c4118fd30d8e1fdc0ea88089597398c08e8e9e958f1e340b7478b8aee15ec3c54ac3853a1d62543c7c9150d29fe222903114fd2afe27986f5104d2af61ca809890a32a344284ab98e2608040a4c149111d2ade0428aa9857240c43de87c915512ab6234819094f3103c505c81d1416208a507ca0f14f12aae15c8aa984ea1dec1194a8b853e08aa543c7dd0b0d2146571885104c207cc128822905f20f7c5bd839895072dec01f4a7f9ffa1f242c349898d5e1aa44c4843c94f318044ce4a4d8dc6292e1ee8584945300645634a27933a283e14f8b8e941b0ca411549e98d0219ec1b98a3081d327a408580e90322169441e4a0b8f8a2826363858694031bbc18b868093fb00941c183351fb109be012833504dd03a60c889e901d2042a45ac021116927d6819903c93d30d2428a89e90b9127be721811d1cfd27a61288211031927960108bc293c70cd43b549e1875e0cb24efc2b11fc5277618e831093ab0ac4197883e939b021479349cb810a3cfa4e3c50b0879271612d886c938311d4238839a937f144423a843c895b1444239843c83930c5c0e484ad02be06540b549b580fa350a4d6c07f1ae522d681888b49357007c4cdc2bb1019266632f81c6932f13cc19c83a7095e208442e499387063f424c8c3871e6d1d2615c8748931b1abc4c4c3e3159507be19c81ee930f140421d4985804e11040cb825700b5260612b823292ff3a2c0908f6492ef3a2c08e8e4e86db0db42c64965826a07124b1ce47023a) (ReplayFast.packedGroup 6 0x87c0c487470315010e2018409065a17042e384e5027e010c5f1831d0996294411088c1043a25cc8258b43012e0a845244043827e2e342018409065a17042e384e50442086c10e821f0362132c61c8711166200440d988e11142252c0218557037a06ec445c7e30625155e2dc821d0b8215544ba41b38b72086c2e0821f025623cc0d98555123d06c610d821d12e627240d981b1202d04fe2e384090442086c10e84030b82087c617813f0aae0cbc7ff811d17b210ac5ce8a270e223174272832d164e0c7444583a116fa230c8258b4e9187088410e80f903962282445cbd9043a100c1fd821f18120e441c1891b14fa04ac4b847ff843a087c0ac4557827e2e8c62f803b0436087410f8557173a047433b818b02b20c5c27384e306221ffc62e4557843e04fc5d1803b0436155c0c584e71116229e513842a9117317c62e89dd0fff1f5c42b83a718ad17266058a508aaf04fc2f281f50f2a10ae2dc8556827f00ec204822104360fec10f888b17f2002c08e8bd9173a1c4459380110b92317c1a68337031a10ac5fc8337043e08843888b270812103420d84c904d6004400d88c30ff60c443eb87dd1fa61ae411a8053027d10ae5fc821f04421c44593801b043610ac62b80ed06c62df445387bc8b93087c1108711164e2fe4204821b081a172428a87ff031a315c19783630f763ff43fd83108f2b302c3ca48f1823a2e740088bd90012002c00e848b11e2203c3ca48f198b6088410d8bf917662df456380eb08d20ac44788b850b7d2ece5d9808108da23c42df4bb3857a06dc62d4b9789aa2892592c58d0d5d159e2b38b74953b2c9454e8c2a80a301445cb8ba78bc60e5c5d2c65520e92e8e01e821b043e03a428a818a972f0e5c528865900a22a342dc840307f60e445b885fb0b0a2f345d14b8d863a312a548cba10bae2e9a542c4f109ee317a4f9c5b90b9611ec10d89b9150a2a440b189f296e3177c02e4a9d953a310a5abca8d1fbe2d5c58a801d084e2da62208b7e96af2a340118427164a11046214a9d8b8e16e42e5841f088211ec22a817a925f24ac4938687125d0b8e00880fd8c8a16fa028c0fd00a22fd207ec0fd0016001c204821b07f6087c0c4818b069a143c528405180a22efa0ebc47905b603c2099c33506763092028c40907f60d2c07e80790016001c0eb8c17066a04cc111867700a22e62099cc431856171c11085cb043e01bc59284550882230a028c3351856086c10e821f04520954028856709ce238c09982e287570eac04c405188120884206821f04aa09ac5cb8050937330ac2368c468eff1dfc093cfd50f2d03f607e812703ae088410d8c2b17ea26e454e82b101e203ac234802b143a2c940048bbf043a087c5ab8b9902b213243a784d7187d2d5e3b4880b0ebe101461f8c4f160317e422e4a9d81fa075c6158bf513722efc6028a9d0f863f4c7e68335182d2a761468b8504e926e6602828d0442086c0808ac7056211a447887c3143a09d2478c0290436087c7ef8fd308523f342738b0081fb2de46028bf5056e2e34146827516f230145fa82b703ae30ac01183fb01fa1f0c7ef8fd30f2e0dfc12a88f116e22c92478c2210436087c03b806f087e00b42138bbf1177059c0b488f0824f30142dc85cb03ae11e454e840d07f60b6c14685b90b9611e40938c468f2b048452841278442086c10e821f18562fd45bc846d057a22d44b38911117626e43ca8127008a058c5cc8b25091e2efa0ebc39703ae0a341578a510cb241d42f085dd181a2ffc6108b5718d62f7c19b838310b12d9e19c884e83eb31742eb8c5683af29440fa840d07f6187416d8221043605dc5b381d70dbd2d9e0bb83fb0b7218745b485e10b0a17442e781f5081a0b6c14682210436100c2e0807916ce03c41c8842d013215645d1c6e50c2210625b8c25718852d9e5b88b6d16ea2d9c15c83350f2a09ba5b4c3fb0b72100c2e08391013215642aa8a598cb241d236fcb7116da2dd45b589fd16cd07d61cb85b90b961874060847f03ea064420483fb06961b7c2858a508dbf19542f085c708121acc357858d21661b7c36e809883eb172c30e840d14b216ac0fa4a5982ee29462dc84030b820fec5d141f587f616e430e858514b2172c060847f081a0b6c204821b043e0d4c0fa8911137229440b18bc917660cdc5dc4a598812100c20683fb174907d620483fb06a6088410d81f5189e2da452c4beb8b8e172c22a4ba585760af45f549cf84362e944e74bcd8b8e172c83b8454872f16e42e08559072d2e8e1c88bc2958f088410d8ba2936f0c5c33b48b996da2ecc5e68bef17f22b1c60046cf8b720fec5a886ce82f7088410d817a872f026420183fb072d05ee4db817b1172032c456417b8442086c0bd507d8b72088410d85cb006a03ac07682d508f141ee2a3906986f602623cac00300021e52831c4dd09c20e6a830c37720ab0c041355053963a0ba43878228a0a315dc2724ac5845208ac12e8ac4a09f2c742b7504da06a094c1f283989677099c59d8076a093293c213503584a20bec12941718bf605c20a9c53f02a514e629c8192a05b0c1c08d502984461a02104c3e1031e0822813c3b909e9082e105820d204b00cc0c7425984b20cb2811c02d031130667658c191f0503ee37d80fa81bb037403741df8af6077a3f3c5cf0c25185e2518616899f)) (q (ReplayFast.packedGroup 6 0x5f225ac3a10086171c2dc841f09e21464450407780ee02760de8b9880ef087c11087110742010c2e385b90a322284459821f04421c4403b87e3151a1e5433b40478442087c59e8b11037a1c4404e40458436087c25a8045008e23da04ec3fb0812100c20688130742010c2e385b90a322d2c27888a6812b0e842e38221043608742e58013001e025420a809d115a115454688af037a2e4c3e08b90915f0e8445788b3972a13c45ce48af951a087410f815902be00245cd8795844600041d088af09e22fe43ca8c1a915f00041d08bf30f2a3052456c4e70742171c2048221043a087c3888b19037a057c593832b09e610ac2c68b350caa410204ec04308120fec1a5834f151a178c58c81bd02f90256110821b043a027444e809512a10276110821b013a024c45748a99142003c00980430b8e16e4110821f11521c442188b19037a05f428d48a9887e00041d080430b8e16e42e5851908aa06f45468b93172a2e4419a8427149e05ba453c3a100861024110821b07f6087c45988fd008a2c445468b4906962d1419a89d29143088410d821d1166024c4ab48758f96193409d47ff867640423fdc4e702711f8e110821f001201c23e0c335129a024c4544795866a1a4a3c3c9bd02c624520e1c3a1003e111432f81c28173088410e80bf0172022c028478180fa0e845cc8b790396070e0f581c120f6070a3b8d0311fc11b3e2fc90568d470e84012802717e5070e00f81eb038510be21783ec8adb0e0c2b646a185962c1234bc7871075187e01190308743010c5df423d8ab22af20ebc5b90442086c2e581d707420e5c83a85e5047a11e407841d78b721024110821b0b9610341fd821f04d61c4403081d6837b047c0de41b3811a06ca2e4c92b02ca2a7a081c603081a0fec2f281b30bba0b8408144b58442086c10f88ad009222420fac0430b8e16e44a385c8836706cc25a802b03e906ce0d984b48b93112428d44b58442086c1d084b48aaf17845d744b5881a10241358b8e83eb16e4110821b0b9603b40fa80ea890301f43c040fd81fa01621f7caa316890eae01990d4850300a412d837e83eb0b3c23c41db97a62e540e58b4a8367088410f8710827f2fcc09f8b1e82f7286c51a80cb135105de37d867c824f049c81e4043982e05ec0218177185506c615b856282f7010c090817b005a087c10d9023031610241fd850f151a0d320bdc04302f605dc5f5417b80860484204822104360fec10f817b000e01e40c5818900e2139c287834d037a06cc0ed8b63162a06c400885c510161b3c21341db8442086c20183fb07420e441d541b3808604840bd821b043e001c0c58177036506f610e821f09ae05620d9c221043e001c03881b3083506ee3f189dc8367030420183fb096a02641c88281153905ee021821b08060fec10f817b031a06cc04c8097072106ce079841a82f706cc0218177024216e4204821b0b820fec10f834d0a1e195c263818b0ab200cc016848b081a0fec17085b90b9611ec2fd85d50d4605ec54e86ce8367010c09083ee836300740118b14827f11045fd40978812100c20d84d509ae2cda021c13f03ea025c01980390086001c0be840d07f610ac24582e10b9e2944081c2a1050d025e09f8097023a040c528417d8856251c528409782fa025c0d88b9882fb04fc62540438086107c0d9821f0436171c2dc8517031a06f42e0813f023a13942e5841b151a115209fc0430856155c10f821b03b6063427381bb031205f43ca86970bc6122c0058651044204fc037807104aa1724213848110162fe462d902f10da0dfc48c8b7c8b93002c20f85b90b9600a40118b6d08f22b1a240c4270eee201c20a8ffd202a19fc25983170a8e41a4189413f8f2a178c20f85c70b9604fc22a841b099212bc3b8881b163e3f7c3e0417d8f2a178c245800b0442086c10f843f00e2106c09f84c91886110458f802910ea11a4076817c8377087c10d81db031a139c2ab842b0086107c2e385b90b96005401c8033005a06ec245848108aa1a841e1841b02f613245cf84af10ea208c0be844117f62f6c5d08b7f002227920bec5c9162905ee2e5840d0b56102413583fb05c205ec5b68b83162a2dfc0be8257145a187c51741db8aae10ac2e5840d0376122c2e786a30b5631240dd85cf0856194420183fb03b51d1e37d86e483b71bec0ed46cf96d22c522e4c46d165d155e21586510086107c2e385b90442086c2e5840d043e145c0d9818d007206f40dd800b0b9e09042ef86cf048e2e6c2d580eb179a106c2648557173e172459a8b15165e13bc236802310e9172620f8441153a2dfa2abc5cb083e16e424085c70a2e05ec5be8b8b170613bc0be8ad50c3e2b5a0d9c5c70b72102410d83fb043e145c1a6818c827f23c45934043808610ac615813f0bc2172209fcc2b027e010c204821b07f6087c453834d031a229c27385b9081208842e0840d043e1c440dd8431083609ac26484af10461b1c3fd81b2837b171c2dc840904360fec10f8517069a00e40c541bb8b9210aa0d8c7ff099226dc0d84043827e102410d821d07f6087c021811d02b219dc2648317036200e401d803317e62ddc0dd84e7031a0cbc1a683110fae3f4c8048c37091610aa0ddc5b90b8212bc41186c703670c4c1bd8bc28363086c10f818903160cbc2738aae8087010c54840978436) (ReplayFast.packedGroup 6 0x83a1d0c04315050b0602182c0873f010c831439b80862b121ccc0431fc50e5e02186ba86a7010c826434b8086309a182c04317d10c0e0218b028557010c4ce42a78086270213fc043178107b602181ec84b3010c153423d80862cca11bc0430555088602183a8843f010c589421d80862aca10dc0430a4107d6021858a807f010c01f41db808617320ebc0430aa10536021814c8387010c20941bf8086432a0dec043073506ce0218398827f1864099c30515d9040e3d59059095d02e60598302813b0aa47fd40998316025e1b581ae80cb010c090844f0a1a10dc21d85d100ca106c1d28817092e1344639409588d21d7a03bc5fb16a101a615c877080cb10b420c4051a0621f744134047870a1dc2021c5b9080617041fd80430479011647489788087011c5ea8069037a2e240328045074201dc01385bf1fbe010c0d98051008a2d7c5c58bab0396070a028c129087e025a021c069037a01145c483a100ee009c222864d0b7e3f7c03280430cb21324110821b00a2026404e8405017211a407882d5012a41f400581d7044d027604e8b5e81730e8427b8b56813301145c483a100ee009c2df8fdf20621ef405c809500ca0e845a38b4516be30d404c8b388173019403b8051012a01a40de804517120e8401384450c9a16fc7ef83ed0f3a40c43de80430992027404c8780813b2eac395814081330e8401382210436087c0948405087e11a407882b10f5604fc015807080ef010c03484d5012a30e404a85d7186501a65c4804309920254615806507422a140138045088a40542578c3e8087025403285c7008616e428f80450742102420185cb07f602e404c837b02fa01dc2e885d30db60d3c1c881b308f62ea40348027150a027481889f30f7a190416582b1117204cc11b407780ca171c02185b9012a147c05c817d00ee30ac50e83a100ca01140138a850b7e3f7c1d080271f9d01de1d080650b8e010c2dc80950a3e02e40be809906f60114204822104360fec0d99079069e2ea40348027150a078c04e83f100ee04cc2ef8bf480d32ea41d0809500ca011461d8c15185e2f4c5bb810300d22afa0bec659097d02e603285b9008a0e842e08b850aaa06f420d843f017206cc08180270b7e3f7c0948c4e820702540228bd303b6070c5bb40b980ca171c2dc85c1081215bc0288555045606f42048403065a1bec12c409588060fec04a809907220e54301821f04421c44021806508120d3c2068b8f04d6179401e883f20ee07d421e827b0c621b5c30a409d80ca01141d08b7517162dac6038b7c812b16e42e081bf0ab2155432c90570b7217042ac85550cb206f40df8065008602541d185d50862106a04ac5d50b9610342d583fb00860194204834f013a087c11087110bca09ac05c81b302060b84045827f02fa02520dfc5b90b8217ec2ac40b988120fec02183530b7210342c282db043a027413f81bf0172188404a427f8b8e10242b783fb0b7216141d0827f1542295454f8a210c4217cc630427f8b8e10242b783fb0b72161410d827f1366276c4ec86210d0e31aa13fc5c7081215bc1d0821f02ca172449789070be6319204ec3a10436087c04e885b140508762e5840d0b5502561d0821b043e02543c340b9874202e45ff41bf8742086c10f8aa102d2059c482417d8742086c10e821f02fa05a40b3906b11ba08bc1f7417d87f616e403285850812010c1a983a10436087410f8aa111d218841f780b9867631aa04ec3a10436087c501816902ce240204ac3a10436087c45d4093800e01c2032c04308120fec049834b008a0e842e385b900ca10ac52881b3128e19543ba85e10a3201dc5b68b6b16ee2df40df8b7480cb010c20483fb01260d2c201865700ca0e441cb8099012a106c21f80b90bc2142c359809d0dba42ca05cca1d008a1a8c2e2880b0172139c2138c2a81730e5c021840907f60d2c2dc82210436172c206839f05b611e407880770dbe2e0a04ac40307f601941c88099072e195c021840901260d2c2dc82210436172c20684d501e60e7c16d809d08f203c404a409d8b8e10242f08b24812b010c0de80450d462e1481887dd08120fec1a583a109aa03cc03b8b6d16c62dd45c3833513b9019632b877500ca16e42e085590c06172c20685ab037a10242018c49166d0196110821d20960fec2018099072a019404a8415012d025632b87750b96103430185ab037a3134262406583662ea404c80930cae0fec20183950eea06cc22485e1037a102420e84d5065a08ac13f841917d602540328228812b010c20483fb069601141d08221043e003403784b704aa01dc2b38b6c812716e420185c107f62e9c407823c80ef26e42dc85cb08fe0e8410f89cf13e605a40b28922808b0114023c467017101165a68013008e011404a88a8808f01dc5a68093008d01de5a680130139011e009800f16322a3410f82210e222e541d080430b8e16e420483fb173a14642788047069601da049c3a10086171c2dc84090442086c10e83fb043e06f40be834f0a36024a0bec1bd0742010c2e385b90812088410d821d07f6087c0be85e30bc20d2c28c8093808e01dc0b288e30126225203bc221043a25e404988c6808f0e84110821b043a087c0b488e90126226a022c045083613241d0804700ee2cac58c81bd09c62c9c5908b31132e2cd425a8b230bc2))))) (q (q (q (ReplayFast.packedGroup 6 0x1ba20b2c941127e249c48a893305d6188c15f416382d2148c491892d125204ae2448636818b249449d816911f5026e1b0809b02ca27ec0b18a9881871a5c5f683b50ca21bec33d8373036617ec37284eb07b60e5c02289050aea1e842d0865d018640a42e3841b08aa010406240c397da194437d867b06e617ec37285a10d2e0ed40d983db09d60e5c19580f1031a0abc0618dbe818f1a5c14d83f90ca21bec33d86c10bf6184c231845f037a1c5c1d886e4818b059c34383610135030e07887071b9e059c34380c30256031c062470781e201143838ddd0396350a061c1670d0e04ac4a988a50186259a062c949018a227a383c16702561a1a063c1670d0e032c063812b11391ba629186368ad315a437446378e6e15a431b456f86e619440d9839707ba2414359856f0b76266231bc63721b21ba20cec52303391a1e1e9868713e2030c5314687818a031c4dd43d391aa0f4c45e41678e0e225c44880cb1125011602288e302d2059c46e43cf931e26844ad896d12f60f3c343492f8aea165c2aa46978ca21bec33d8b1d18b22fb432886fb0cf617ec30a84a106e615bc34b82268fe30d5c3f8407188a6106c29f80708a3f165428f85bb0ab1136601d8bba86830d141a081b282b713640ad47938f26209a495c0370bc2271a490c0090f2a10ea46bc657098d0bc62a78bf1081d0a964cf846711b20abc862841d00d642fc05f415386e2054a10dc2f104360a92462c38f0365205601b8814916317f45c785cd165115ce2e485732059069e1ba81a690eb00440cb8874825313dc00c819708822b040944899807a1794127466d803a003c818453d866e08d2099c6fb0832316409986128127068c04942e980160ea206fc0df045505960b2816713a1037e18485ab01be0ddc10c81b705d1037e18485ab01be14f430784168a7b0ddc336853d097615ba06fc60f01be105a1e8c3d10d0d1fc639a87f087a7235c4588899118a0f4c0b18686833b04ac0ce42bf845e0afa48fc3d50df1246e2da85c30a3124662388037089610da484c01318f5241e7ec8bad0ac1241632885fb124123de195904518da418433f48f3804e04a2262c4c7098a23c628288ef89a606f2474c07d20711186157846118b1238632984d5083a106c33d85410299040e2798102918f126425380ec918719542ea85e108a9230628082ee8f1716f43c548bb89ae106a45cc65903bd22ce0d19022915f063c2a286ae88df11cc23747b189e630443d843ef85de0fbc53d48ad894605ca454c0790019229e27784ae8f131d8c3c448a18bae321244dc5d1112b0944114824f048a089a43cc5e3006a308c81a81b290c700d4611485b85a22d02425d06506960c9c0d9483d80060e143ef48178bc6097c1a0824c86b71adc27b833906b50efe05f83bf0c31204e1a783f506591fe604289ac8fa3170c3e840cf80f6005c07c80cf0b7d1f8e03e8029206d0d660f484e7032506761ac816703391f060d9823715d608aa1cbc3af072d09ee13d83b08f43165c24b81bc8f3b14942cc859f09811e562ce81da83931e347fe81c88f0f1104514478186221e043eb84c90c8a106c21f8a288f030c443ea8fd08b170b0c125454981062d4a208c22b044e0c5c12a8fd10f0a28a2202c4050822209a212c08103d613c45db42978f4a11b414b8424874311dc2c582d90a91091e114807502a6106a122c245048e0e823bac5e510f10a1e2fe82a1171e0a24143822b15fe0bec2d0475b866e0d8a36dc5dd0db6433c226851303791d361ba826a8e27127c22a46df8bae3aa22bfc4150dad044e20a81a30e222cec25180a7022e0e7c2898112815713ac2bf800d045602ac36f41138066068c1fd8071040a044c1cf46e796e608aa36fc3b703c90406080840101e91b765a0834307ca3ffa36dc03b087118d626b86348daf212c0ac46bb80fa003c22246a3875e0f5c1ca46978612279c50a433d86ae08bc19e4067842e15ac09580668d0f164c065862515710afe38986e7057d19de08e8fea879b0f342c882008c63134c20e45f3866e1daa10ec3d7043915c610a857110c6041a2e6c30915d90d7e1af86be8b97166c10640b18b2202c22e4c4a30171171e2e385c9121205a448345c982c6059451045c7934e23bc0b389a28b831cec3a645b985d215bc32786808a0f195c28384c68b430ebc1ec81b283eb0b2c300828b0bbe1cfc1eb81f48b1711dc4f584828b0b00f42f2824f10f208a411383a187be0e8224ec4d103790e6626a83988803127481642e188020fd414482830c020b822c0c7f9104d15ce25384188acf0e1c1c18cf28a2f168428b43818b42408c28e41498702164c1c1838503fa052437c446f88de06f22a8c46708390826104820c8a67137c25b45218a42366c1c18d7a8a430e241c28d6e896f118c20e44b58802101c196442b86e2069a0efc11f09ae010a0abc007034620f4052806e8153002c0d1815701520eec0ef41c38b2e15cc26882a7037a070c3d044138016001c21e85d10985025e0c581930a7e025a206c07f1afd102630186010a95100e3eb881b0eb50fee08e81a303150fc627787d70fba3f7c410869684cb098c13281b2877f16041df90b887df167420c849703b50ea632984d500850dbe1ff836f0af50e8e2998516841f3ba41c28ec28087010c26140ef8016002407740438086) (q (ReplayFast.packedGroup 6 0x14e2a986d911c1012e40d8fdf012a206c00e84f11fbe1df47b3881b2122007427880c900a6208c02585c502da3f7c3be83390515032600e881b1fbe13c43be90150d763b62043c009001603d4076824f099e20c2029c2bf003a208c02585c510363f7c278877d2122014c04380c902de032c0b5888505cd05ae759848502d63782065cfdf003a032c3c740c980a60074411804b0b8a206c7ef84f1053d021e00e88230096171440d8fdf09e21df4167828b10461b1c40d909102de0c540dc8ed880a70afc0cc819b003a208c02585c510363f7c278877d0d8e215c7e99091084e2ef402987ff010e0b3c19c8827062205bc34781b9078e03242c881ff0f5e426c33286be810f208c2e284f11036215c848826d05d605bc34880c90b220f5417381ff010e1eb2173c6c703720c5417342eb90460ce4760888505cf3c1c2428dfc857f007440d8fdf09e21df484881e902de0afc19c8f66859f273476042bf803a13c440d909103d205bc411804b0b8a3f7c14fc77d05170cbc14d8f3b05163d9c19a8f168537021476c428b90463b644428e191f5a178c2214271887e267a127c0090016231c419421d8012002c39f82cb0d4218041278369043a0a2a0b5c0c90ebd032e7e9909102da014c3fb404b9036424400e84f11fbe012c1738741009205ac0f4843f08521df4020846d08d2002400584191c3203d407682fd0946267c08d404b90363f7c00e84f11fa64244004800b019609c414d8f070f1e10a4025804908d208cc0b582b103d207ac07a8dfc853709c4065800f0006206c7ef801d09e21df44108041057e0a6c1758387150e0a7c2128de7141e34ea14fc8230d8e0e1c1898317045208ac45181e910422a1c004800b059e03d40758401053e3bf2175ca0b05d6283c6c042eb8616122c78042cf859e0baa185ca0b1e050bae4108a871dfd0a6e8488fdf003a1e3c19a829a84e3206c7ef801d09e21df4001800f019608d42ef90910012002c3ab8f6704e20bac129832f02da05bc02481e903d6108c23480f51be6283c6a342eb85a60b2c4258d8884e3208c363881d0f8a00241c1831504e20c4a11ac1610956048a065c81b1fbe0074278877d002238ec40d84f10196177c0078fdf003a1df400487571d8a35dc42582bf07ea0b4c776834104a5032e40d84f11d663f4c8488fdf003a0024005878f0852012c0248469046a08cc0b58335056207a406580f51bb50b9e40d8fdf003a13c43be8faa857f42447ef801d084e0ce414dc04902d9085e2538454842b006c4c041fd8bba16da0cfc3e507be06220cec59d0b3e19020bdc3830ee105a6254861682cf0cdc19c8e8082cb170c0ed41638a0206f20a1c30b111d04ae2eb8e90820f132402240c783fa1e641c540c588a2407a022c697008a183c20e40c387ce0f6437240b98b3e292a05ac6eb0b321b92058c4970f4206fc482409b87b200fa033cd3f006a35f2026c3390d69011637d80451fae106a022c6fb0bf6184c5f68697076a194433d83730d82031c0d98719120a01140a6841a808b2fb432886fb0cf60dcc34b85fb0c261b040638223076a06cc38c86e509d624142ba87a107b616841cb83c10d0a197436485830b2a011403380b90136013405a8523079e08542b580c3018a285c53b8b0901961cec24480b0818b1cd437c8889111a1a24370881909f211ac24482011421030e54a8aef14ca1be43d1833c809b148c2b48877110631c486f90470df2030c026821302d2080431b84f9067a11ac533404d8e6e2574509804d13f1030e39b8a9712fa0134552409b876a0dcc0d983c10cba026c0b080c30ad221dc4418c710df22ba45038a7101960802061ca6f140a2bec1e88ae681730ed41b981b3078202d405c835701861be44ca8a6d15ea2bcc1d6833d0cc608542e040c3910e222486c8663067a25a40838a6a81732a6c4e88a5307a22a3a05ac16101370cac1494067813628e450f89a502d2019a04dc09b0df2221c44690d90dc215a45208a23135205ec51a81690799026e5218a47146e29144af85230e6e01362448570808b2fb432886fb0cf61a5c1da83730bf6184c36080c703661c6448286e50b2a160c2da822309d615d43d083db0b420e5c1e086850cba1b24022804d00ce026c37c8a43121a291c51b8a450a4e085c095409b910e222486c81430ad229041e7890b033a288a033ca3f134a28641e88a32809b1a14364809b042e019c0208053009a230c2e488cf119a234c468816707a5019e1b080670172067c3c888830df2276c05a89c28173149c29589fa80cf0d8403380b9123e22240a1819f0a4e14ac57240b986c22ba45338a970a4e02d2033c3610172019c06582010f5e050c331819f067a149c2958a9880cf25bc53b8a6d14ea1cdc295848900cd02e648f83d11112050c0cf85270a5629a204dc09b11ba237c47383d111d9026e062809b122624f41e888fa813708542b5809b018602e4291894107a22452062c215126e24e44888923126a0eb431082e70fe1030e244894307a2245a05cc6370aca251204dc29b11f901165f686510df619ec34b83b506e617ec30986c1018e06cc38c89050aa61b942ca856f0bc2160c2da85a109d615d43d083db072e0f04342865d0d92011410a80c3017202cc08b8041044603042e3809b018a05940b1829b9206240447c81678912) (ReplayFast.packedGroup 6 0x127c85485588417335c0268ec10b163b2c76b8eb30b2638e41058e75066a3b644c287b506c5082e0268cd71dae164c71c8eb31d82056c0908f2b1dba3b64105832f13ba400c1b1420b944a13440908f2b11ae0afc114822b0602285413586ad07ee0dd42cc820b03190afe0908a2517960de41f4404d9d82056c2c58ecb1dae3b7c1c5804d005e09845718ed90452226c18b81df057e39d4013833909ee0d542e3843f0f9e3b7215fc1211e56130c19680db06ce063a026cec11dbe162c7658ed71d6600a419b82bf1cea13dc3498ed90b8e3b7432984d50f9a184402642bf9d823b7c75983370b163b2c014838b02b63b5c090802d1e56003476e8079057e38e418e876b069b004c1528d72857f13a415f83e1069a0c8c054887c87173b0476f858b1d963b5c66b801d071639d419c84fd1c7204a476c44fd89ee0ce408f84d71176072421f880711e50e2e0ad8ed702423cac291435586720e2a0adc5231dae19fc2878e750b163b2c01383550bc613f4273885119ae3b6417388070f1a2f5c0b68e3912b20654195815a8cff148c76f84fd06aa162c7658ed70ca613543ae841b00863b04827843f024219fc73a8317071513f61aa8ed7065e3b0427e8261005e3b6412885e31dbe0ce473a81210796175c1748edc89fb148c2c58ed70e7613f426a87cd0e271c4c20d473b9d820d5476b8edf067239d4090803905d20032291c5231db9026e130802f03e6026c12543559db20d5439b45c78b163b2c76b83a70b8e217471c903f09ae3f3a1aaceb31d82162c7658ed70ca6135410f804306aa0484403880b1cea3ff48178c308b173b5c76c858b0bca1d7c76c873b1dad162e76c87370efa3b5c2e881df1c72178476f8eb30e7a3b6426a8f2b0f9e1ea47608121087e335c3ad8e7504ae162c3de477d9dae1cf476c875f8e6e1d4e1cc86630f9a12140dc843c8e7b3b6439dc7370b93142c28284fb09aa15f42e481bc8e6f175c76e470780422fda37ec2a10d251be6770884f1d6d1bce3fc8eb688a30c8c57e426588a61142131c0351fce098c13283cb03663fc41b880d68dd3143409084c08ad73db47a0856b1f711b667a082b91f651b2e14f81bc8d7f3a0c0938ea4841308240c5456f8b4615ba2e0c5df0b811ad615d877085370a6c79d46a98ff21dc20b5c9050b4605aa350c0230e791a7615080c88b63400c4ee436d8d520db435943e98d5a063c0c6803307d1167e01d81210a1a16b421b859f0ba2112c2cd88ef09850dae2868121007602620d4c1af03520dac2d8447388e621aa333d0830191145628a8192827f04fc3f34499870e0c4a0dfc499037d14ee20c841d10a214ec22a4205824214240198205012d16c6090902a892f16c42d984e4813302640c944158cae178424b83f3097e105449045758cce135c08f85750b2e42da34bcfab0bae3ec2344c1210066025a24ec577093905f60eb817c8d0f00c421b46378c6e3c944c88eb48c6f1a1c31b83891ec51a1e75f83851da9199e26b811f0981198e26a8653097d192e1158aff13c118de1c383831e6d188e01680748afb194c4f4857d0f99186e7508d15032e399230bc3f705bd184e5eb878914511726225841a82c714440b1445188a206f22e3c6f313b91706329805c810f112c226803b037a0a9c2898205010e062a2dbc4d5008916be23186308b4319640de81d70a12131a2cfc3a50a1a174486745938cae077a2c8c15f0455162e3538a288b0702143b845718c961fba2b7c69d162d15ae1c2885e8697002c0d986cb069515a612e825f0365159612e825f06960ca40d945498ca21bf433e452d84221462293c5d71ecd148e2eb8ed88a33106c8288418885310a47604501900a207480c42ff844e08a4146831710790bf6041861e841b0fdc106410f8b761b5a06bc00700ea01bc06b82fd021d098e13182fe85c31a9458d843c824f0cdc1c2812685470a8c04582e0816702cc3f544f986e200fa267c5350a3112a604182b71fee16fa244c5e10b5d121e380861483d707ac3d84403880605b2242c44d09f610ea235cffd13b9102e042807f1ae1034620580d0884f020c6fe4425884e00942124427884e371c00d8c90884f008400f8426888700940108dce887311344c3442b86ea2e02214cf650a9e3dba0a3c1470e21109e00b8cc0884b007c00c8c9288473b9c08f8e3c880301ec1fdc01308890f4e34c838307a61f621efc993090e1a621ecc2c703650f563e5864d1fa10f4e3e2854883db0d040f6415f89d6057a1e8cbcb08560c8c83943cf84ae21b21e6c03b1f96064a1e3c0070016063a1e0c0e510490ed62fc81bd08be192430943b190ca113c1d6879508710eb60e687a6820300cc080435b804e0d6a1d0d00700890e2e0138fda86e7020c4d5436986ce204a1b0c03707410d5e00987e2819f003c067433d8bf631220b5c5fb02d50326064822a84f70f6413d429781060a5a0fac66703e90c2e43f852c860b164c48f42ff806a162a175c0830f490b9e00e877c857f00b41fd40658062019214fc5dd0fc10a2e01a8752843b177c10e41ff88ee20520dcc5750f4106662ef8aa682df17844df416b8ca2293208ccfed06090436357859f0d5503b64cf8467055e431446c85cd21060322035c4a700d60462065c2ff11310326113841d0832043430d86190bf2173204ac8b10831))) (q (q (ReplayFast.packedGroup 6 0x16e2099c5fb026506861ae81a082f702140bd46619d56348c3b78e6e825f13cc000812f155e12bc096866088e311c43d341d38012074a201c8071fbe1e342014147828e1ea23d7c50f144a063c26488548f5b175c7b947a5904240620b5c16b086d074e46481d28f473e942ae8f388f4313c40ad479b8a8e24123a0c08500fa361a1c5c38b0e811e6671088b91b851e56680848b19f91e462eb8f2c81732ed405c89048f1f17ec32886fb01851e2668e848b1a411df6714848b1c55172e65085af8bae327a2a9ce010bae381228ac659018a16bc02184d10a290e9632c803b074a14342a984c30412025c5e383f70b951d7e2eb8e108e7b1774223473b97ce3d020dfc5e1037d1cde2eb8fa68e1b3e3c2eb8f908df3122c68b46f38916399a368c5271ed51b0e018844f001a267c04746b58bae3652348cda10bae367a340c6550bc241d233fc37b074319441d0463d810226d2318c00f10691886010800f01f2110412b80fc8b93020c35a45c783d206322d0c0811389166603e8085010234f22bac3130faa05022a4c6c7062112a601084a88a47138c02245178a2610da28ac1210b4113a626a87a8899f151c331419188ce11f2074c10b069200e407481910a2a1694420448f806a3f9a244ce770bae39e220ac16313110fce19c876a87d33bac2eb8ef087ab175c75d43c584fe19ea1e0c0930a16195c1f984c309a20ec442141bf8126142c32b848508762eec21e836d03ae105431881be876316641b6438b8d8628a20fbc8b70a1a15d42d641ad80620ec2049c5c90ea5013e027848f0346045404940e788b21a8c115406983122c2c0c74047808e148a026c237160d011e02380e71d9601a42f1885119ae3b642208069008e178c4288cd701ce3b2c00e804d00ee06dc5d780ed1dc23adc6b987f9001e06b473a810b05623b041c286a881cf3b640738736830f03b42fc8bb081cf01a402385e310a2335c32780e71cea006403b81b7175e03b47708eb71ae61fe400790310f921f747608385213e275413c40e7807a03a41a4810b03221454006848901ce061a023c5231dbe01340238ecb09de01a43ae8ed9209e07dc1308cd7003a0b9c7ef80af041638e46b980112026056c75b8079050d07de0268229062e3b041c581f71ce90e2e0268c6d1c7201a43ae84ef00d200e4113804d218a2e3c11b8d731d6e0d0c00987f90496056c16880231bb907de1aa87851805011e76c873700d2406c2c2825f1dbe013476080471cea13cc19c81f7063f0cac82283c320ba057a0fbce7500d2406c66b803d009a12ac71c812311521dba023c0690b0a3b0412f904f008e0cbc1a185690aca0ca46b9822b0a920a3414e86f8808f01a42c2901b19ae097c8278a27015e38e418f83031d6e05d40088ec11dc20e14034803d0bca094c80d8cd703ee2b6c6ee8017008d07de77080690b0a3b64158825f209e406c66b8edf1db603b438587f90d5209e400b87c31bba060416886270a5207da18fc03d0bca094c00683cd07ca0f040718b0b063d02be195904509c602ba1c0c18f04aa18f21a6c5e30d561abc086867302160c3648d84cf03b505960d184e911660e0428b863f02c9082e2338776818f178c1a081b30da220fa023c069007a20fc39f82b11d6e020c02340698a46031c0db80691d66031c1c583c503fa3b2c0148e39069a171a034c0691dc23acc06383c503fa3b2c014830c80d3148c12a80c709163b6c32a8eb3009a12ac1c583c503fa3b2c0148e39054a2e3c1d08d7304163adc1bd801300d10f1666b83e9071638e40088eb30036013406385c7036e17e41e28edd1d82208c3db84e709160e2c71c831d009a132c0088eb300363b845d8820b07aa40c4222876b1cea1f74326832f06261e6c1c281951d6e0f1c14345c79d663b6c076820b0b7e3f4c436900b1bba3adc2c5c08d050d0fa675982571db10e2e1c583e90a4614461959045078601b40af43e998da148a1e2c0c709163acc00d85f9176235cc1058399801e17121c5c0c7057e148a105c07904150c367608eb304aa089c8628b8f051a35cc75b884f070a08bc0a842bf8c9e138c47b41fd8bc2113c018843b075a14440ed40c79d66013476f82bf1d8206e476587a90992031c5688e74818f0afc0268eb31dbe3b040dc8ecb0f5205cc2bb8ed9089e0cdc2eb8edd09b6031c273868703fa0a9c76d8ddd0042402434987b9051a1f1415082eb1d6d031e15f804d1d663b7c76081b91d961ea476c81131c72175c76e84db02c205cc2bb84c9089e0cdc55784af062e0c6c40d882304523f4c42b86c704aa099c1188691204214f41e280211bba07fc1538edb14ba1a1c15c86250e1a1c2c3108a9313ae031c4fb411382e61ea4089848e857f0afc76f41b9861a06e215fc5231d66335c00d8ec1066e1a4c76c875b0f763ff4404831704520c04135837502be38e4008805300f22364105c2870de5057e271815f083906e613987850fe9056e3d987850271014e19b876b20620c5c3de822904aa14f2026c04d00a6056c75985e310a1056e291858b1d9600a4760804d1dae164c029865702b63cac174839909aa198c3e787cd024242b42298265037239d42cd83350d26184433d868120520a4c18b806f062202cc3eb89df01e9014e76b804d0cae056c2c5820b0bc6175476c87370cc61f3c3e690ad00a6) (ReplayFast.packedGroup 6 0x8c63fe825504621ee43dd87c51ffa200c807442d885a15f4127c05109d2093c049442d8b6e15f2208c0ff0822131220bc051089e1ea40b984d309a2117c15387a70d0d104602884e9012616dc127c4170f9e10b421887cd0cc6118c23385590b36093a200c28d08210f4e4fe83c19dee175c77642e193fa1d2477d40ff81fe1794028803708ee2b6c22382d505c204121a8c5d71ef503fe07f85e501261a5a19dcfc50bae3f22176c5d71ea103fe07f8046852301fc6d5420d806e11c207fc5e5041a03fa137ce870bae3a12106c5e501260a443f1901b041a15c4042861d150e03b413788050bae40c400c8d30841b083436842e98f223ca2148c5e5012615f2137cd270ea239c2106c08507060ce4266848d051a0ac441f8369045506a63858580824f0084319410987ee152a073c07b010635b2032c42b20b5014602880651c3a1a041e0406580a237f40848def00a201946e7833901ce37a422186fc821301446fe80651b9e0ce470c81091c3e427c2eb87d71c363f4c27480e719361d6c6f4410980a238640be883281cf014470c85e5012620ca028c06500a23a2c028806501ce3a8c2f083c10e7a18d44a380931d3e38d40238e8307a63a82073c0e700a2019474e826f1029039e02880651d06039c35f8e7f0bca03fe04983c881cf014403287e11cfe008419b81a880a303fc1e081090bba06b40288f6d1a2e049c50780e71b563c7403d81bb801e1212093c0ff078201447b681090bba06b468b8fb900ca3d042b580831e3a1cbc3f187511ccd014607f8109041a014407384d880a3042410686d101fe042410685dd035a007c032833900a2131434984eb052206ec0938f3f19d6391c2d8875a80a303fc084820d0bba06b403287e300a106ee68c8f431cd23edc008808303750a464208d1100223982028c57d030e0142084c0ff07820424148826f056f3ed42eb8fac852303fc1e081091f723db47d9801f00ca3d042b580830efe3c7439782ff0bca1f8c1f788510d4e0954733843f1452345a084c0ff003e0424137829106761bf4368429184de13143d8826f85d20a1a084c0ff02120cec3cb87b90f760a4417a826f18de3dbc7b4870b0c4e1a342f48f6684df0cec3cb87bb1ffa09bc8108f43070e011a084c1091e0e179404986d0821303fc00f8109098a01942f287e310a215f407680518ff2210402888188213194c04981df01da17946bf8efd1e3e390c023807b09021cba07fc73d1172196400f817d01fe180c2248c53008e41dc2f081091e3a3db419a86fc8213007c084833b0dfa3da47278d93002611fa084c01f1afe3c1c7218f1b08020ce423540ff9172007c07f8109056e3da47b68e4f1e4e178404181ad09461d4467b42b781fe04240be83350f2e3f5419a801f0d260bb42be41098cb21a0483a85e51e3903fe0be80650d0a03fc116835101da042436841a78bae3daa084c33b0f2e1eec7fe822d05ba05f43428907117201941888317045204240d38711056e295c48786650c351c46723831d1e7d042645c80650f522bf408484d103561c4207fc17d0cb203fc2624797a0121e5c79e426f856e020c21e826e90833ebc0288f3a8afb3cfc2eb8f3a882f024c26a8f2b0afa13ec2828431082e06f223fc08108fd20f670c88338bae386a418cfaf1033175c7db48158bae3a82028c3850106014239dc73b1e79014600f80508eff0e142e444c59e2e101e2eb8f1a87933a842eb8e9c83af075c0088013190d0e9640c8814860f0c1c008801318f90c1e656800f1a9d075e6ac800f196d042645684d1074a19640eb8117098a101c18383c902111d4e78585d71e1118ce15b8150887b0cdc00081a983521dfa1e0c6570a1617843a983c1001210e45dd843d0baa18cc1b64825899a06a6146869280cb06a403248198022004c63b4815994e003c6a447b78f6e3de2409ccfb001e3652275c11f09ae22dc275900107a20562404ccdf0bae336a402c7ff1916004c65d47ff801e00446ae47e3823e1f8a3fcc7f10fea004c3fbcc850bae32223faccb50bae32e23f8c00f0022356c2eb8d568fd7047c00647e7866e1a4a251c7bd0f922aaa0bec7cd09aa024c20d8837093e10c40be42098452415411541c38fce3ac204ac5fd054202545c786150612297208aceaf0bae3aaa053c031089e05cc388800d0946029c08a40658076048428680650412174426381c300851f9e2eb8eac8e0f17440ef45ad9d22175c74741a98bba06a229ec5f303aa14f22d2cf7b0bae3dd2254c8b50ef612a22b8cf7f0bae3dda26cc2a10bba07c40d68571044d12164c589e288ff0cec383420d8ca61b3a104c50d09b216b423f85b30b4a07dc032836a8353143401d8473007604842868065090a08240fb81a9041a06ba31ac11f0c69105e22f84168fc700f42f281ad090a419426b88b720b602ac0ac41c383be070c268859f01311f862f28a588c67168c319847e8fab175c66747b78bae3e023dac5f901d91ec601e85e51fda0a842fe80e70fe62c1a073c03d05420b2c073873e82af055c113472f8fba1f2439743a58cb2048403281df07491cbe1c2872e8c4301ec31045a1804216822bec4d50af90dbe1ba836e8a2b048428a415f82be411215fc511057d1e9e26888f08c6b195c31a45118a2231b221cc5e108711a562fd8c448b73178c34a437786ee)) (q (ReplayFast.packedGroup 6 0x8be2a0837681f3118c270841c819f139c1fe8046819b031427f40578b4e011a02ac4e7065e008c002876307da13b407c80550842016402b822f032a171c0664055865e01ec00780050ec603e420b80cf045e07a462080548b3316646ec457f9f3a175c7ca4435886a2aea0f1c1e31e79115e4d78454834713dc22b8826809f068c2bf804e8b6b13c42778ea28b63399c0db8e648b4b202c41181488b47095433a42dd9b56369c2458dac81a3008c23682bb01a20baa11dc4f102e5052641d8785114d034e01180830b7e1dcc5448849101611b415d85c905ba08ec315814901a5167e2e981de8b3700746484581803a326a1acc65f1ffa0d621dfc06b077d15de2a1845487a702041e94575806233da1acd015070e153c1fe83590629146e00b851a86b30d640e3451b80f6146a2b7c46f0db515ae1d48f828a97175c72d451b81f203f228bc045074213241bd8574803f007c00c8c988a1f342c2eb8d08842f014420e841909a2085a286c5f900ba18e42b7863a888f177c223450b8dbe3a9a282cf450bae3d1a281c7511a0d13fe2fd8651008a1bec05a827e82e305c412544fb8fae1f747ef87a489d701fc1db43f3804e0fca274c085206621a226ccf350bae3cca1dbc0270f4102ee79e843b1e8102de05b83b70175133e00e8d1883cf153c1c4808503cd12de8248bd688ff16f42e184e488e30d0c16883ea88d716d42e1851b123110b6090842c889342bc20e40cb807a179406583090fe5105e00b8416826f04dc0e241ef89ee07ba0d4c3870351110e27f81bc882f01ec20b43c58c9e1b041e2443d80f619b221dc54f070e07e221bc33909ee16042028625091906a627b81a883c7008c23681e2870300e41a483810b7110c61c281a8885f260c264909703c110b62f1865700720d2428788ae87f7004c47483fb02710d661978358882f003c2174413801e1aa2208c0110ee10fee27384ce87bf003c0b943d3903e103a1d9c01d0723003c1b6c4ef02b506b61c381ac867b153c13e42ed8ca6077a16ec46d0d41096e236862884631f1428041ff8b1a14dc2d9867283fb01f41fd41f78902011a0e8c02303a107ae2a7835683a301ec0d8c01302b506b62a788e882e70074220813882d700ec5874147870a049a018c031008d040e15c8337046103ce2eb8e8681b70e1419d40b18042315421e825a814f0d04378403180620bb422780a720363c1c20d841903fa06b426485771eda17747b480b11bfa018479382b902063a2c06280db09b609fc153851681b7029c176901b1e0e01440fe8f6d089e106c26481ad0bba3da40588dfd00c23c9c15c81031d16044c72780311ece267c6c981cb083215dc0f08f6b09ca1adc2818b1d00e210dc070896a8163029c0d685dd1ed20bb40fe8f6d0b9e113c20d84c908323d9c80d8f07010200840f582bd1d16044c72780b11e4e0aac6c9801309022ff42d087b3108e1a2c2f686268163008455b801308ce364a053c0b100c207f40b580b1089e0bb420d84c9014e036c7dc858f062e07c206dc33717a207dc70f40a7816206b42ee844f083603cc0f8809506060ee406d80a681e705cc0d685dd0532297419e40b182d60bb405881fd089e07fc018841b02e613242bb814709b603cc153843709ce12bc5058f4117a23d0a0a3c57d0d2e157415b40f3883607fc26d82a7086e03cc05c40b183fa05ac176844f006201440d6841b02e6173c2e885dd099206c416e8823095e12c42738547086e2b3c2d985a30dda1b8c1d9839107f202c424b899f0d8607440a340b18aee02c216ed02f0eaa1b1c2c3873b1bdd06c611682dd029e05d40d883870a9e2f4436c8a5a83633d0c7dc81b11c3d05ae0b5844f2036106c0d685dd098a07c433c809482d70bb40fe844f0062406c77e841b035a282c26484c50bba103c25884af1e3e151c273816a86d7008445f81d50ed50bc61c382f086a33144605433b866a009441242ed80a23d94028901b1e2a07f47d48337035a17743d180611c2e07de01086fc837f0b1c5a040ff8eaa2822030c30300c103561bd8fd311ca1162049c8d901aa08aa028c051006e024c090841701fe06fc00680930a1a0144072859f09a2104a0dfc09302421434028803703160dac34488450dd103fe049870703ed024e028803701fe1784285843b090624ac0b78657037e26342a08093021106fe0288037037d04261b681090b190b862eb8cb485230a447a042cf839621d2127c40d1df903fe07f858b00a1074e1de841c822b0e141c18e7c81ff045407f417d8706011a0b3c085008d045602884830a0a13ec01b829f0f4e12dc0de40ff82ce03fc08a817d049e1d4c2d285711d160ae43d587b90f8a074c2eb8ec50bfe3de20e9cec70bfe3e020bec11503a63dd40be835083a704540be85ad01fe04540b382cf05c205f40288037004a0bb476484a3117239543a884811a02366422787a903a63f9a176c2b9059e1eac3dc87c5201e0a34115822715fe22e425a87ef065a06b41fa87c085c305f43a94167822a3ca40b3824f0f21059e794817d0f21045620880ff05c20bb40b3824f0229059e20882e105da03fc0be81158676059c08a83e9004a0e0c042882485db3d2c1e9824f05d90f4e7a5817d05d90b86208842d07a6093c21882e103850f4e45c817d08620f4c73d8e3707be3ac2218c55d008d) (ReplayFast.packedGroup 6 0x4aa2bbc01b1e6239140d68eb48937126c445456f801e006c03f90310f7a1cbc29e8a871df6193c25d801b0a0b40c439784a3150e3bd2276c0ef2049138e39a8739187a0cdc34644ada0621f741c2831309371cb441444519602322a21ec08514fd104e6468ce30ace01fc44543e98c9a05021d8c38319c503562df80d511150c8e191857a873318f402343938b5629742de902716190e462d985950761037e11b85f90c9e176c39181050c72126c30680df0cf90e3e014801b1a090cee54380468043008420980311c150c8e634905e821f0cdc08742cd9d06020c6e7425984b2020c03f8d3884b32f946e4415584b2089a073c01b073100ae27680e6804b009445c802b02a909ae67f85d719f501ae35a8d96805709ac2c582cd00560094018822d00d609ac19b86fd0042006c2e5426b84d60b34015833702ce0094018822d00d6011c1c1855d01f20cec26683c9051a00ec349801b1a250b3601282cd045a01ac15b426b804a08b4035857c805708b4012806b00560b5a04ec467055e431457f9083013a09aa0b5cded1b0a33a403d816a83cb079476942cd80560094116806b0d020b5a0aac155004900ae012802b02ab08b403586d0817b154423382af11b2055405e402b804a08b4035802a8583347c2eb8d1a816301fc6d1402b8056162c0588322854b3b9c2eb8ee282273f042eb8fbc821f0e0c0148824817f122c1f440b1804a122c023857d07061bd434b406b8ca2138c28888f68057043c152802b045a1664368406382aa01ac05f402b804a043c6298029024a08b42cc80b10056044c04180628227314c02740b1891603b2015c02b022602c45438a0b0bae40fc71881491c4502c63cc81b91c55018e16080b100c6175c77b42c18162018c77642bf8bae33c2087c2bf0a22043a15fc22d0b32043e36882c1057e043c166851110790b3616082bf021e08b42cc883c8583009456182c10a22114414c81b3059a144419142cd871e00a432a8719059a42b42aa85b30b2a07c437e870f07250b06160822d0b320c8e15b81b905b50b061168599107a0094245822d083e07c45c783170646095413582fb08b20dec18987d70fba3f4c436843c857f013c11682bf0af905667b28cf71b260e447b641139bc606e46ef410f808e018e1c18126809f3ce40dc8f40805737c40dc8df6804b061c01284d7083622dc24f811f00a2013c2288025116e164c26b841b023e018c01580ab02b201b411382370b1603e413281df0c1e044c146815d062e0bb402382c10afa175c8068f6680c7009426b841b116e127c08f805100c6013e22a804f021d018e01284d70836047c07c8063171e01b436b436f8a6a1152160cf3f1ed63ed42ae8fb080c7135c08f808f0dae018c3f5404f80a215dc45d4025845a171c012858b004a08b45618b8f01f217f40f882210606086c150869d08be0dbc27a814f1502025404e8fef058206cc1358459006201c402783db0d460f742c681bd0942196c28e805d0c5a16a2250c5db033a1ab222bc6390c82128423d405789e6015a209c0210036326a054c439095a1b2a012c147004a02a40578413030e20c41c283c9067601fc212cda50bae36a2209c0af0da105be0b780370bc210e410681bc87ab38b41c28e0086d7362c15e8d3c86573a5c2eb8e9885d33eec2eb8fbe83cb175c76740a98152051e057857c815302bc16d818701f202bc16b8147045a02a419381e5062e00cc014811d008e1b44505900d1062103c14684c901921a4c20d844f08be0cbc22b42db8e6e3e8a0a3c0af0da2051c41981270bae0e147db41479f5e051c70c42d79f12175c7c2422f9eba175c7b040a98456047433b80a90b4d08263af8e0e825700a47938d8719d604ac6f741bb80523da42518d930cda33da057c4e3208a0f0c63689ff065602bc308822e825701ec007836b00aa056a089c5d30ba20b5c3938638804b044c0c3856f045a00c42cc812b00623cec01282e881e71d04023402587aa0e1c0798025066a0c542eb8ffd19e21aec6c6412b81f208b40188599030e15bc09581bb02ce08242f480db1d35082601b8167045a00c42cc81870b1e104c0058317045608a410482a90ae60fdc16d8930837700dc282412b8256039c0188f3b0f22175c7438cf103763632095c4ed0062172409580db034d04ae116842502560e143978127206234e40078c908bdb351c0078c9e8b9313b42e480db1ecd172674781471ba515be11680310add141624186cf053e058c32d416b801e0daa089c11d02d6044c03c80f9007617241168599030e169c18b858f0a0a17a41c283130fb21f1413c82b91f49163e11685a7062e16642be841388260e1418987d90f8a21bc13c82b907d2153c2c786d30cd23ec2209c5ed0bae3dec7638cff1b2e0ae41c4801b082517b667d8ec510262f847ba45e99ee6175c7b845c9845a044c2b7c599106100ee01d85dd053e15bc5ad8836882f34a46db8fc7155a105a2d3c5a7045113ae00784ea8b8f14442cc45a786de08222ccd04518da057c180874c8a832c742c6451b8f7a1f74618443d9a263e1c21e8da681cf039c2cc41a3804e068a27ec00f0a3511c6101847088d7014423543c58b660f12097c339025d13b60418b60803f009c00f40e78102039a0afc32b02bd113e08e8730884304843d74377804e13f2043c44f010d)))) (q (q (q (ReplayFast.packedGroup 6 0x6ec13540f7804a32b4669838903d5033e0028ceb019e001407b85b70fee16dc012812700261fd2093c07f00a216dc0128cb11a2a0e3c18e90310be6054207bc0cf000a3204012812701ee011c68886811a2e15742eb8bc481ef01fc07b8d05005206e4818815189461be468940f780fe00946598d070052404c8188fd3094614f43c440cf800a00940678cab18f6004c07b815100a233a40148025195633cc242903119861f7409083a919e20c7424c8cd082a301f466840f7800a033c0128ced18f632ac6798cd102ea053c2b382f10a9e072c21740cf800a033c02880f718fe32341c286f5190e054463c810f08a105460428c7881ef009407b8127802632c207bc07f00a2009407b8d0d197a00a480990311fa614f469a8b01094634ba07bc07f00a21cbc81880291a09033e0028025042a03dc000800305e6004c6468c83070a1cbc09381511042033c63a42f3800600040128cb3197a0e14397812702a2208464780cf8572033c0eb40f79902009403f8d19070a1cbc07b86bd05820c6440442bd8faa333207bc2bd00fe27d439786bd1a1e0e1403f80250632326c07b82f28633153c13e8cb085e733840818cdc857b01fc2548d190e5e208415e82c1019e326a15ec07f090a1cbc41082f3019e0af464840cf819e120a179cccb057b14cc01d4215842a0af40098c80857b00946584215842a31fc01481670aed0856012807f042a00a481887bd0a7a1cbc65e8d35057a128c69981b71a5d0af618e8412842b01fc0128caf1a1a341c1c2872f0d7a0cf466a41e38fde089a0acc43f02b1039e008800f1aa90166008800f1abd00160f1800500b215f4073802501e6006c3f8868120621ef429e82b681cf006c07980e6800b00140f1c0590da105ae2eb8e5280ab3d641b68f6c800b001401582bd0036009410a80fd090a40c43de87dd0a7a01543b58c2d02d501560158f2f1b0e3a0c7a08def091601540f14215800a016415e801b004a0c6410a82f3005640c43de853d06d50c66002802b00b20af400d801120621ef4251853d06320dae81884a30bae12a43be4319895238bc2458e30800b016415e80f3004a0c6479f8e47004a03f400d90310f7a14f43ee80050f06121418e89dd065e011c6c38e831e8205041b584cb1e710dae0198420863300943f8801b004a0c641b590310f7a128c29e83b487831bcc73143b5a0622a1c05f8e3e86d701fc6a94319803603cc81887bd0fba128c29e83190d320d8e05f83c086332a1c778848b1ded0bce0128e64857b016415e8f6b0a4e0af615e80590af90af60b380590036039e01280e704af004410ac00f1aa5039e818872f1061016610a8f27042a253c10a805901ce1ccc00d8025060e40c42518f68842b0164073821501e6006c01280fd00a61a047a0421581e61ccc00d80250d020dac818805309462a1c77940e780b2039c793805901ce253c00d805901ce0094183903109461ef425482571eda37f47b48533006e01442ee85f908ee120c01d8ff3033a0ac43d582151d1d095e6fe80f78a6605ba073c25701e6361c01280fd0036014c7a08025003603f424280530a6603dc81887bd00a206dc79c80e71d1237e47a983cf057a105a073c64f01ce011a07bc05102de03dc7a442578ade059c00d80250af615da07ec011001e353207bcf571c9606b475e40e78b8a208c1c3840f0a9e1324179405b866a13c420187a50a3501660128059060e039c793804509b6137c2db83191b26011426d84df099216dc37d801b004a01fc33685c50946208c02d836d0962151c48280f71efa1c5c099845f04fd03de38d83b480b7006c00287630cda1ef47288f7104ae18c41ef8441130a188410a836301fa016c23484e71d1a03dc6ff4319808a132437d801b004a36447ad8e4d00fe1da48188823094612c47af8547076a1c6c48240e780b2364c07381bb89aa1f3420d846308be04ac22a415987120fea095c5b30a6a156433140e780b23c9c0128059060e006c03f90310946039c0dd8f5e81cf17e432180e71eb103de158832f01ed039e00d807f02b1016602c812b01e6361c2db85fb21660114264801b004a08b400780e700a6208c18c81330bce117c13f84ff0e2e0dec48285470962397c4748eb88633011426d84df0b6e132437d85fb0c860ed42768f488257059c00d802502560c642bdc0111aa50c6601285c52062014c41184a30af604cc6ac8b5516b2117c27f837b063115ee02284db09be16dc26486fb0bf6190c1da8db509db1c6c3cd84b086d7075c08187fe8257006c012822d001e039c81880531046128c02284db09be16dc2fd90b309921bec09585e7076a1c6c482854709623ea2095c5b7008a13242fd86430266117c13f84ff0e2e0dec48285470962397c4748ee480b304ac2bd8d8501e600946a6801100360014818848500a61d8c3de8d631b1e193c25d8d8904ae11040b9883506c6085402c805b09ce11a419782b106d603de07b819509d915ee0b3801b004a15dc0088d511abe0e1437a81d70bf2190c6a5810f0ffd15de81887dd0f92161c3978d7a86331dc4445882905660ad418c831b208504ae079856f001e121409583a902423a0a095c56f1e86003c00d80250ade40c43de80050ec6121479d825706c6085419782b10aee1104318817301fa016c27380f7032a11a479c8e8309da) (ReplayFast.packedGroup 6 0x16dc04a84c91cbe09cc2d84021800a009472b8e4f009e00a473480211cbe1bf419a83371c6a399c11082a10bfa0c0c01280051c9e02741138643075609547318dbf008e0e6443683590f75008601280051c9e013c18183a901390016116809d004200c406a822d004a0c140108031000903561508b8f04561fbc184832907f20bec34a839508b100861168025060a0082066c01103f9016e2fd86fb218a0abc230861504ce16aa029c237141a0332010c09d00a6016c7ac8d9d060607c414383a9062e02340238f83004206b428b8f8c80b7014c04e802905420c0c1108287171e0ea403c808d04aa011c08887e7026e016c06a8357002603dc0db8d671a860a646d3886d06a21eec1ac8dac826f368c7d48e17002606dc2d08fa4822300a404e8d931eca37f400981110b423da2029c053009e3d62029c09d0052013c7938d93129e004c09b836d1552014c7b641379eca13542db8ec1083605647b7405b8052016a088ca011eda0db403e8046813b0094088809d045a0a8401881e303e1044608881f7004a39940fb80250a9605ac2558137005200940fb8e4f013a0a6415083030bfa08840628b8f00c21bf43258117065e0cd414280711c6a14b4034416b82d600940fb854a834b0694119416b813a00940b5828106610a8e57f8c62850300a40fb809d004a18042eb82a11cd611743f38e7082d707dc012816a84d30cdc7334137826e08ac012822d03c712d40f1413785420272040c3870a9e0f4c04084451116197c09b423384d20994311422586ea08920fbc1f702230274012822d15162bdc17284b5065a2b341d782a302221fba06ac02905421cac06a41f783ee36a411980131ed6027401481f1050e0c5c19e41f783ee08ce04e8025045a0a842fe81f1171e192c142831b096a011c12a82b1004208cc3de84810fde00c46ce41f78052009418c809d054217f40f88287171e192c57f8285008e01e412a832d056229841bf82810c3a1ef4009903f104207dc6d18149165a0b7218cc09d04360c64028809d004a0a842fe8333050e2e3c325843300f2095422c865705620d5c14082d686af000400987e71b55035606a8b8e867b2e3c03c80d584aa0352199c2a103e2192c57f8285065a0ee4530862f0c290c6604e821b06310cc615081f115fe2984196431b8c96319a18cc09d00a200941508b8f0c96095422c82b1045e00a41bf87bd03ef07dc6c942f78932376204ec09d004a0bdc0c8d0c5055e061c233899f0bf60efa04ec22d05ee0abc0c8809c860b4314157809d030e119c4cf85fb08fa0efa17bc04f0da10bce008801318fd03f607e8cab0022242213fc01100263222073c0e704fe32ca0d5c5c303550bc60e68478857341c40d742b58c7e0e8c20d42b3995e003c6a8428f8892106213fc0e70026320a10ac54f008d084e68a85d71a21080672c85031d2907f63e585bf10521934322840081ef004c07b41eb88be08dc06441cf8026003c65c41518722141a087c5d71a8d040e0088c8481ef004464040db87d207f2066c1b3046e23aa04ec09d030d02fe4e58eba80a706dc7b4404f800a00c40298d87004a014c02780131c8d013e029804f01e612147418121075215f2050c5d71e7d013e02980050142009406280bf1c8e361c023804f0afa13fc022837b04fe05441ab40bf8052391c6c380471e7206b47a140a19e5e014e002803100a6000c00080db000a009405080bf066e043c3f3828d099a0dec07b80131c76175c0668e3c81ef35dc2eb80cd1af102fe07b8025017e004c1e040bf817e03de0be86f4817f1b2416e40a1804a049c029c0db000a059c2428053014200a407b8a7f004a145471940a1804a395a029c00502ce121406d80a1005240c402984a3150e03dc2db8515017e39ea07bc02920622a1c24d837b0946014c1d08362814300140b3848501b6028400280db0b6e145419540a19b3a03dc08180f7057212a424286c9008e0e0c54381cb1326123435886bd038a07043e187c706660cc41098589040206047fe8c710dc230a4189888d062e0c6c182822b0926189c14682f7014106e61d081e482a31c5c3cd40f78952121436480f70d0a0cdc0a88383150e072c3e9856310b21ae435e81c503821f5c15982b5051a0a3c109858910ae080411584e318e21b8418b8493111a04ec1b281cf0d1905463428ecd1da2031476785d71da619441d086fb008a09fc1bd8bdd09921c6c18b8881120903de7c3848b1f15036e07b802502a2036c6d680131cd1036e06d838500061bd40128047021e398c73085d70b61036e1c280030e5e1af437a80db002607ac0dc8d671b4a04842eb83a91b5107ae1c28003008e29e42a78964837336c46ba8daf021e175c6da81b71b65054607b8025024f36740098e5681ef03cc01281b901ee14140148d9d1cae049c31b848502a20b5c5cb8e92837303cc0dc8029095a40c40298a871df506e607980251b3a395c0938637090a054425582d71d2604842b541518d7a306413e8046824f1cbc5438ed481ef03cc07b8029095a40c45438eef0bae06dc77c40f781e618dc58080251b3a395c60c8f8d0e5e1af413e81b703c9033e1c180851115001600280cf0aea00140678ce718fa01fc012830719ea03dc0938cf90b6e09aa093c02906da40c4251879481ef00140678ce718fa33d468180f719f2)) (q (ReplayFast.packedGroup 6 0x92c158835104e600a401582fe805338247018dff1bd600a470342ff85fe37d46fc8df11bee10ec6ec42ffa01a1f7c1c28de484e737ec6a08ded06b2385212ccd431936385c6f784eb1b9d0826031839883e3350c64d8e17076638720cec2a10bfa2c1a0b8c58504ba097c1f785cd20a6112c01e85e5009a08dc2e985fd0cce0b7c23184150d3d043e1a983cc81bf097c2fd8569046e121a06dc36301be082406f8e1b0bbe21442d780db01be386c2eb801d11b2037c0b8819d1c5a370c00881f1005637cc256855281b7037c0b880db1c36097c0ce85df10a20c5c11185d7193e370c008864b1c02018c14f802b05fd037e06d8255033a0d8c2ef88510bf2170406f83170652087c18d86cd04e6043c64f8dc31c56388470082591ba5043e19e8e25194637140878dd4867b0dac64e8dc11bfe0cf46e8436b86d6325c64883390a9216921b5cdcf08820d540878dba84e70c6c7068c991b7a37ec6e68e1304b3065c279833481bf17041b580db04aa06741b181710bbe214446c80df022208ac0f88199051a0c6c1b7825906ea0ddc1b882731bf50dde7138d451bfe0ccc6f84375994a328c64b8c9516ce31d212cc259074a372c6eb84ad1b910dc60878d3709d636e21b7ce0f193e351c7108df309d6374a06fc25f01be08aa1b5c0db04be0b4c11b822b01b60b4c2b482cb06c605c42ef8851062e0ca470d806300560dac2eb8e0f193e0bfc700436b8bae17b217fc01d1116175c1ea8df285ef26c40d740db86c6177c42880db0b720c6c1b590c5033a05c4113828d054208dc40b82b104520c5c01582f7060e03f480682ff1bc90bde1f684450f8a3ff413a8df905ee37aa06dc36b218a06741b181710bbe21445b882290222226c18b8e1b002a002432d837101b6132420e841b0982117c1b74371897212f4856841d083642dc22f90a886d706742ef85f903320b4c126834507c618e4113822900ba183c1b48671083909ce64c8e151b9a35041998dec833b41941b181710bf2177c5b880af020a0d94169836b04e608fc20c841b08be135c1cf84dd033a1c9c2c686ad0cb50d968328237029a089a139c3630bbe21440b880af01f22dc483282730bf20fd427a836508be12921b5c2d3015e2dc42ef8227049a0d14286865b0c1e22da1b2c2d31c36177c22a87d10c821c8c32d85d71c1e374c70083771c5504162ef8851015e2dc4832889b029a0b4c129850d068a0f8c324865b020a135c3e8903a86c702ac41e43198cb602a423180c9055a08dc1a083530d361c8c16983ea807700ec231826882e30c6404dc07706c5016e32886fb00b6006c017826115ba156c1fc878f013605c21b1c06306b6386c32886fb0eba148c827867d062e350c6df8dfd0a2e011a1adc5d71c310d661c2807f0fbd0086010801a83770c640288351037504ae2dd812a86af02142564351875200146f480090eba048417681f304c21d9405987cc867b0ce4094419189ee0ce425b406383222364862899f08ce0abc0318550866f156c196433586721ca2199c07f001e0064256410f88820e2a06dc5d7021e370c06d8de086630484006808f088e03b218dc01f0b36373218cce190bae16dc70d43099fda05ac14f42fb87de1134225858504be179407c814d037a1c7c169846f02090b76114822b055a15a2164c38303450a7e7f6829f08b229841ec42c7859221ea08ccfed023205ac1638458819f0074067429f85961162140c01d06d909ce0cc821f029a2b62134c21f16e20ab4373426788163cba112c189032620ac1b88224843f00e43ab819903660cfc10f423d96ca0402119c00b000e14e40c4421f8bbe06642b4825083fb020c77e41f78266117c27f41e7803a005c70541e386e20dd411441d186ce3fd20aac75d0aca05520d5c26108b608a42ad836705923fc20bcc2a114be2c320bbc23d02d70e3446241658eca2dbc0d5817882b312441a18236829b15a411b875881370e5c04d41118eba08dc113822b065215a2055c5330eba17e42ef83ef007a0a7c2268757037a11cc0ce82d3046e28340d940958f7e01b600280950bb6177c088806d1e3a3c5c27781871afe02ac67283df026f01e4143824e8157177c03680950222176c78e81871afe13bc26285c71c8602ac0e88de88157177c03680950222176c78e8f1f030e35fc26285c71c8613bc0308efd008e3fe41fe838917e101b608880950bb6177c78e80ab026e176c2ef8f1d0ba23c5c0ac85cf10461b1c2eb8f1b1e0e059418b831306220dec19783391cfe01b411382a906520c940d9871d0e8d01b6194832504ce06cc24a871d0dca19e420d841d043e114c0a6806d040e06320b2c5db02b2177c2e88f170bae3c6c192904f02ed02ae04a81110bb6177c78e84ef1e2e05642ee8e430b8e3c1c78d80ab1036215c1d3832f067227bc0b28e7e8157390c78388a70992106c20e843f06b627bc73f802d0156113a0acc111012a176c2ef8f1d1e2e33940ac8e430b8e101a0acc4ef05ce201c80a8137914e13245e780451e3504462ee85df1e19027678785d71e2102562ef80051e29014e79085c70bae3c8a027c083133500a60f38dda804324141ee8bb480370c940294005804a08b41828025000a00840188cb10036393c04e804f0aae09a437e4021804a08b41828005004a395c727809d0cba013c01086fb008a) (ReplayFast.packedGroup 6 0x19742eb8c1d0af9030e005828719d500fe023802101863dbc08380c3007e21442f18f6c820f0e240618cf7003e0084061803f023a00740838187060d041e2c188ab1ed9030e01f801f02ce008408e838301861cbc505882d0d7a097c130810714f2153c0b181c51cce345c09a801d0879041e00f812102ce0e0c010803f018620b41308d0f003e059c0108121023a0074256818701cd030e1c18167023a20b47dc8e6904c2042c68c82b1003a104201fc01f02ce008402380c301fe282c1c1882d04c200fc2d28c13099d00fe08e81211a1e00fc72f40c3803e048401080471ede10a44bf838903f21b447b48199022100fe00e80110879008600f8021008e00fc0618077003e0474083801d034a03fc21e85a50022399a0d2c077001606941438f40834b0694181857c834b030c03b803f020e0074005875d0ec205dc4b1801106da03b43a041078016345c68885d71a2a1d740838ceb02ef3fb43018176820f282c08388a68187007c0908d0f003e048401f801d034a030c02341a580222582061c43d001602d61438f3880ab180c005822b04520c0412f8176807f015400f8cf70043048442885df0ba2173c0f9826115ba002408e81590042092c2318611018609ec01f80b50349015603b897f060625dc0238011003a107c4e6805482e30aac0aa85cf037d058e042810b06920ac40b188710bfd058e2a783fd0daa071c273870903d20bdc0c6415f8016072c0d540eb82460196428815f0786150c03240c78b221072022c0090872032c1f7807720a6031c231816f037a01143928170818f0fbc8298077083a03241de82ad0ba6031a022c16f02c605c41a286ac803f007c7498e9d00a2175c75080af0245007e00f823d00f5007e00f800900160a1c07580ed00f60fd41fb822f01161fac1968add008908be09180af079103ce4318028808b0e9474580f304de04540224117803a0af2022c045057903ae1e480ab8116148c091401f803e02ac223807a815702ac20f80eb003e0014004806d0246006c06dc5f906ca0b4c38e837d20da04f4129847b0a760f5c2cb81168157007c0028e7f088e1d8409182fb0655007e075800900160a1c031820900f6177c5b8885101b6226c12a822f0156041400f83a520623a943978e82849f02ac0048b711136097c2ef83f505a60cb4129850d04561924307853a815700245b8889b04be1d5c2ef805101560c62117c07b1d1e33146b284fd087e11041f78e9281d70024005822f030e01ec2ef88510e962b6c16a825f0a1a0b6407580d3047b04441e4422f800a006c10cc48b0012002c2ef88510e960b54223825f0d3e048c069837d017a0b6407541fd804a048a0f8c29d03d9078600f831a8397098417241c19ce634c40b5c01905c628a20adc2a1058e00a200fc0c10046007c00b8cc6813b022c04e413d8c920df2087c2ad2036179401e81590eea097c087413798b217ec46c861915fe1c0419641338832106c22f839e804317ec0998419004204fa098c2f3056504be2d2880482573d941838054822f182c04f40d588fe14ea069c3f507c20d4a062c6ff0c220a3a05cc08b0da1025e0458051045d022e03d865309aa014420d87cd0116127c3ae845510a207cc2f18611209e19ea045c4d5083616dc095407b800a006a038c86302a9018603e82ce808b007424d4037800a3c12010c6ff051d006e26280211e2a00dc005801b19ca01846bf800f0b3204dc72183030a66086477e8f0700f63c340b78f1d0fd239fc75981cb07062a1c505882d0d721af40f881c1095e04f40f484e7032a08f40c640378956006c67280611afe003c78380711dfa093c0fe85991c8601ec7868037008e072c1c18a870d7a1d440e0827d1cfe07a42a38ff9012a011434080b9012d01ee336833a80e3006c06a40618b8e0c1200dc511003500861d487cd08ce0c0c0388efc8037390c0108efd00f635fc00984c5060601841d4801b1e2901ee77e808b0f3d0086092830500e23c546bf826d024a3c1c2628533008e00840f081cb07063fe40a78175130501c678380511e1a10346bf84c505da0ea42db8e4302423c7c0098e7f004e12b2016c12f067213c401387450ed604c43b640219e0e0c9425580470396008477e829902d60e82010c07d150e0e0c35e81c50a8e008200dcde900f6024410c80c500360fe408b801b018a14cc78380311e1a008c1db836d02b639fc78e84e7005a0d1c32784bb00e23c640de80d3040e3bf41818b5c8433339478380d503fb37a40fe8efd002e40c4255872f093619fc78f41f18d7a132c78d84c90956011478f8ff90aa235fc13e83871e0d07660ec8a3d147617c451541d983b22bc42fa8ad283b317dc0ec41bb807a10ac032905d1181026e518821905dd00a604d802906b606ec70d409b86b6386c02dc75d0222016c34d829e80b7161401e85e500a20fbc03180af022214cc1d6844d042206f4047800d0246081c2898343031900a6705809b1c2e016c1ad8e1b02220d142f18209015e018c327802903e2002412983e70d66139c2c0815b01ee36fa0f8c02906b6386c057805b0c9e107c06d8111068a0d342a285e300c62ebc36e825880b700a402d821b050e01e40f8405b80c600a40f88063005500a61ad8e1b01b600bc130901b10a22b740f987ed218a31b45c785e3062e0a340b2805b02b2))) (q (q (ReplayFast.packedGroup 6 0x3d9c002801b034e007c255801702c201163ae802480770fbc225858504ba097c00f84ab002e058405a803b0089014e00b8235003d00ee00f84ab014d00960808122803f001400f8017004a009c01d801b013a011c02f80550706021424d805300c201540428383002601cc1c180171a4e321413881a280a7018402a80850706178c428807d002632140458d25063a1f7c146822b00a6119c10b407d8bc6214400b802706ae01dc694406180aa02141c18017004e033202acf3b00aa026c7d6405580c2002400b8027023e002c19c84f7012e07d402a831706220cd43eb87dd032e215c2408d2303de32146298d2880ab002400581f5002e13dc19c816100aa2a2c03e876f0cc206a4694407d80fa369204bc01709ee009c6778197066a0c740458f4c80c3214456e826102be178c18b80b71e9d017e03080c3087e017c03ac0ef0835017e02f85d7012d017e05d80c3087e005c013800900be0ac403a85df10a2094c19785d7020e043442b84f703f501d600b80bb010a0e0c03a810b0bae10dc0458d2a8217175c0864075810a0e0c039c2611059017e04283830012047c00b816102f6042c3e487c70d7a3ff434c8827021a2144130807501de01cc2e885df03c60a4c02f84bf028607642a38964821b022c698410b87063f92083c3830f861f5c434872d061d030e00b85d70176030c04b8add02be0c5c1aa808b1ea9025e18180968187047c00b8383010a068c416825504c2022c0e040bb8bae005c01385e30cae026c42885d5012e10f404587b504fd025e0458cf080c3005c00480610bc6195c05482550f0e1d8c40082e709ce025c18b80bb04a61acc1f382dc81770d1416e40978882004400b81970175018600b802708820644030809701860c5c1818c1e8187110400b8027002206440308097032e030c2e780a904aa02ee3c3816b0ece19347fe80ba8187002c57040bb827606d418940b7802e009c00484f706aa247419a40a98012225204ec01f023e39842eb808b1cc9018600b807d00c207540b540978022005c04288cb0ef605aa029c11f001602da01dc0b9003d009604b802500a2047c72d808b0bae3972012c02500a20272012c02500a60e0c01d405380a2022c0f2403b810a20b4130803a807f175c0458f9e8077014400b8a870ea234242eb808b1a150096028800b050e008679985d701163cd200fc01f0042014c01d4021804a00ea00fc00b050e02ec005801f1ee23e3c7a2803f12aa39ac0428383105a2a1c1308d1b0cda02f46d7401f8176005c0b0801f1e62008483281010e19008605d8f5b002e058438680ab030e02c47c983850e5e20b41308200803f005c0b080a9018600ec09290650202041c00f85d71f820b24211401f8076419400b81610202150408380bb0bc6008400f834506c900862f188510016005c0b09065020219542eb80bd0041007e00b8161003d041e00b8161007641943d681018a220c7a061c43f0882106c077803f018632ca077c01702c22b740a982948187106c004800b078641fc56e82c0815300fc72485d7015e3d1a04dc5e30012002c0fa8fed101e026c113822b15fe02a41fa8329075e0a0c14482390ba614dc0ff810d081102a67f685e303d9029e2c2825d0bca406c00b816103760024054803b09c2031c19380a70ad102ee16d80b5802e058400485e501d5026e2f181f0810310fc0ca829480e30494607403f824a00ee60780168043005c7e18f471a3e0ccc6d9401f821a0c343574017800a006c0108303002e3cbc023801700423d6400f80210606005c01d806304ce04741c1882d04c22a1c682812703ce40c201dc01f023a00ec0c382af08ce04da01dc01f002e0c0c01080090076089c114828d02b20c5c12582d1022201c426c900d1eb100ee00f80170016098405d81110102170c816803b04c2002c16a8adb0306040201dc01f0242098400b8111010216ec2d985550b86047412f82370c96097418180210b56030c17880df01de18dc3398c19086a2ac200bc303003e04742f283ef0b0a084412f809b0076032c00b885b01da08dc04384630ccd005e01d80cb0b0a097412a83ef087e406c01f802b00b600a408382df05ba037c41f8317065e02d4109811d002e13f4290806b091a1dac15d81d6816b047407e80b5002e13f43b58d82820f17942c2825f023a0fbc108844d00120eb480d83f50686034c5a0832d031a0ac411584e70a260a340de8463083a1324257881d10461f1413a80fd0b8a005c05ac2bf1a2100fe2c2825d04be04741f78211089a00242f283ad2036002c01f409b803e04847d1801f02421cdc00f80e90b0a097c04d811d07de084402d858504be0fbc2f2885b0ad205541948087073602d2061c0211f0d02ee1688203020102d626f8682810304740908519010216f424f828e8103047409084550a3101c601081e4807f0d2c1a180d3031a144c0de878b08c90086010803f00e2002c1438f4280e3011c01f801f024201c4428815f0bbe178c79c80bb1e4d01c600f8121007e002c05a8047003e153c0388081043a3da45658d13070e2cb400e88e91f6205c46d3408180e2011c01f801f19d6258c79d8f271e7a00742eb81ad03323cfc0aa8d8680e3011c01f807108760c0c7934071807e011c061801d020e0c0c4b18f411e4e3cfc0088081035a37bc0388d86820f) (ReplayFast.packedGroup 6 0x24e04981031aad024e009800f1969008603d80eb0042178c428808b012602cc6448593039d02ce075807b0042178c32b85d510a2024c04588a10026167c3fa409381d6022c0078da901d6003c2eb8da4804301ec01080eb012603bc04080b3018e106c26b80f71aa5031e0498339004213dc0758027087e23cc1aa808b100e0c5c3c682f502da1a3c0ca812d0cca356c26b80c68167024c03d802101020ce427b80eb004e004c007808b01e610fc47988070fea135c05940f3801e004c049807b00420204045841b09ae0b840e7408195ba0c5c051808106a903be03d80eb1b56003c05f8d1681d703ac04580ef0042024c15b80270b7e3f7c37b885d09ee0ce41f988f30d1e1db42f785310cca0d7c2ec886681df01ec010808b0126009c32b85e3174a2c04066804309a613440de845f0192106415682a9087e0d043fd8017802e1aba075c07b01af0184048c079001a00d401540218042018c04840bf8116098401788511136178c0ef80d700850246028808b0d21018e03d805f817a018a01fc2c305a206ca010c03f00f6008403f86590122024c028808b03be010c264805f017e035c09881e50706126c2eb80ea81af0984017809b15ba12d41b4815311ea035c7f840bf811601447cb8e5b1f320c7419c89dd0fba1ae40a08ece80bf00fc03b807a804301840288020807f01840288f2f00be00fc045807b0126014442883330a1d017e028805e807f014401f805f9f3601442eb80be807f01ec2f185df0ba2024c028803f00be022c2bf405f870a017a01fc0511f32014401f405f88621c2c273805f0f2503ae00c8d0a817f022c7d040a3804e13dc19a409381160f22046c70710a1021674582cd095a3a92030c005000f0884003404b8146061427e40258962407410a8e6702d634d2003c01b01de1d7407980bf000e3fb407580250bfa0a8410d828700962e3c049829f011a0c240f986ef0e0619e43378569062e0dec35183db20ee036c0f08109206221cc0308101020a041a030c0610a3e0212084c1d70262201418383a508da1012083c88b1edd041610a86d28203039c4458f6481df03cc05f80ef050d02fe05f801a81ff0cfc1a181b281e7006c7f6860105961cfc150822b072e0a12077c00700363fb4150804b0546024a076c50900dd023600d85e3175d001e1438007011a006c7f682a110220d9404980ed15fe0c2414f839307ae1cfa076c01b054220440ce8aff023103ae10d801b017e0e62070c44102d5017e2a3805e8013002408740dd8012074206dc0090449034e0048322819b00240a840c380120e0205fc00915bd02f6004848e817700241314069801201a204cc009013102de00483cc816b00240cf40b380120722055c0090dad02a6004879c814f002436e409d8012419a021c0090085026e00483ca812f00247ff40958012417a042c0091fb901f60048fe880eb00244d74071801227b2037c009031d018600484c280bf0024263405d8012062a02bc00903110156004819280a700240ae400d8012003200fc01f03ed012e2fe8178808b1c8425040258bfa056a00fc08b0129005e08485608017173c09f400980be006c029800b02ce002400b8161004a1794032801f0bae0c0c05f400b8012005c0b080250bca014c032901b003e015400585d70606011c68a8f3f150e006402b403b81e60b7200fc01f1f5a018401d8024803f01840228faf002e012c00c80250bca02a412f825500aa0ce400f84f302c2002400581771e760fbc21f86131cc20194023829b150e015e818800f017a1092025c02520363442022c055003e005c19c8056804b012c7c285d700963e24012801702c202aa012c04b004a005c0b0801f0956017c78985d7008a3e82012c061004a012c02a8017060603b47978d9d070a102c199882d04c23412012c30300ba0cbc012405d80c2007c255806d0012094c169801702c20d94091402580be006c00f84ab00da005c0b080a904be009400f84ab00da0174037865b003e12ac00b8161024601b4004821901b501be00f84ab00da02a412a88510096015400b848b00e201bc12782dd062e1e0468240718916007c255806d0152097c004836502ea0d14169872301a60faa037c48b0096002472b810510c60d92025c04b00c3006c02fc017003e12ac0b081fc8097005c00f84f1004e015425581610012012c4288add04c207cc0af85cf0ba2177c2f19005062e1ddc02f831306f601d421f88610a8e0c44197824b00c201c403781e3028a1c52038c0b301c20b4430884630dd6099429485a880c30be400483e505be13e406e405f803e13ec00b404b803e12ac00b84f1004e107c02a816100be14743bb8061067216941f888270d8a0c440b68317073a0d7411582290c22097c827807d00e202140d08321009617643f240858cd6199457c4071802e007c255807080fb007c00b852b0a5e23fa025c01700aa175c1ae8339003e13c4025812903362cfc25983210abe05fa030c017004e007c278820b0606017c0b082910f4220148328101056d017e00f801709e2009c20f877700be012c59f84c90836127c22a807d003e015400b804b2032202c07f84eb004e13c43bb8b3f0992106c24f85e304160184852407d893e115404d85e30afa01860a586050789017e00b801f1a22175c2f184ab02c200240758d1480ab)) (q (ReplayFast.packedGroup 6 0x161411c828b017a083408d854d217a0034072844d054e11d407f8099064e07741cf8052804b018400b8003083e009400380bd012201ac2b8800f050217a2012c02500560074109402b80c2004400b832f000602f4048802b099a0a341158317062a1f7441087d71fbe1b1c4168241004a0064024836510b60284285402b802200641c1802b062e08ac0ac8488805701840128003003202f4048832f062220243ee801d0cda01240468d60804b00440308003017a02440be8072803301840088003017a024400c8261005605f4416401980c2004400b8019006e000c05e849102c20d3c1f183e107f20fd44178091065e009406980f9062e0f4405584c900e217ec04e83110fba208459f807b07060a9203dc011099a20b4146807b01e211a404a409d802200dc003808909d601aa044c0170bd101c600b803702c214740a7807108d21d3c04486d1012b10140524089802e0044107838307121eda038c0f10b52046c2538132804b005c00c8003017a12440b0834f07c60f5c1f0882f06d208a411582410ae603c40e6853b0c221824497809f0cb6175200cc0610022000c05e849102c20d3c1f183d707c220bc01a8091065e406c1b083ef0b0a11ac065844d00860a9c07c8463215a107433384c90af20a3404f801904d613341c283b08033018400b80110b0a09541f7843f2036000c05e8091065e00640388089004a39444268e6c8113004440e88230f8a171413b800f0a4102063e282eb03ad000e02f8061000600c6047809c800702040f9815901022b741b3800300621444368403183e60984017803102c9020604080030112005c01b8839012a3d9400880830f423a2a04ac017002220e46ff8dcb084e1e82044c3430222000c36840818102000c02f826b001e01aa040c003015e017c1834031813600bc13080888007017c0088031015e1d7401b832f0102089c114828d062e403418887dd0fb21f140518003012a00a2001c229062e0cbc18887dd10421f5c7ef9019044e091400080030152178c124804902b20592054c8510e860e92051c011002e089c146802905d60254073830b1dc9025617e80108103018411f808f0019012600b83110ed61b1c09780e6806300dc197803100920c5c1b3832d00c62b6411f800d062201e401487dd0c3e017c3fc4049806208a41158241009208fc00680ad00c2023a024c01701aa1072018c03700920c5c115815904562b748328095077600c2024c011002e0cbc18887d70fba1b1c7ef88210052020c011861f06ca0d0c1a280a10a16029404088f30146012416040a5802e044a050c5a52032070a046c34306c9022e1a18110810f2034008407d8022020c30f877880f705a4816406395c60cb456e403380660042018c8d901a500ae03080410062098404d8007218a023a008c0610021008601f824a8023005c79c8f3b000a004400d8063006e051c010814700c600dc2f1885100be03f403d8def005633ac741802302e616fc22084e70c8a030a03dc02b076d01968278b1d0eba1582010cf4109de37bc723802300be08240d88d868023051c03d8f3b0022018c01b80bd0bc602447238d871e82004c14083b719d600847414011802201ec4288cea80230014723801100363cec03180370882007405e809104760a040b985bf09ce191474180c31e81018e002801b2036018c05080651986018c050805f00ca161412a83ef087e01f46b184fd1b9101f6741858507de02bc108825f0bca03a40538087209e15a426f83290e0a1a0a032c58507de17940578211014e0442031c07b007a003403c901b19d601c403d803d0bca058472380650af900de0318d9d011601f401b408b80fa018c030808b0082026c003808e80fb01ec03e806308160184045807306f60e0c31b80170371022e7ac8d05001e011c03e806308160e0c5439031105a00540f3801904be003474982d7015e04441018343046606bc04b40898eca02940f9407d80c23cba003c00500363d647b38089000a001c67b8f2700fa364c03f81a7015e393c00983b700423a2a044c0171ec901c62c283ef04aa10fc0b5404d85a6013202ec7db04f1015e0a785a880a300740138cc8809b177c2b482c50365010e07880f5011240b2019c0d111b60a5a010c0a90135005e045805700f6023401986570bc6010c06684d109a606f422f80c905520ab41a08017018200d443c8b7b0075005e03d8051011a00cc32b804309a6134404585e3019a06f422f8419087e164c216802110722c0402b80c9055a0aa41a0801709ce061c1838209027100ce04580c700f600cc02b8039001a061c03081df06ca174442d808e8067015c03d8039001a01740c3806102ea023c019825f04ba02cc026405d80ae00e400685f90bbe087c134819907fe2b6422f8463029a0ae405c8b65017e017455a849d00e102fe352850903b642f432040b9878e03b422140518116014416b408d80f6015c0468187017d023603d808b0119015e03d8057004202e202bc65916e2018401c8331001a015c01940c780421b42046c261218a026c56e8ae3011a0cdc054c261006700cc1138ad904520564125803f01c60372026c08b0836010c0548aed0ba611c402640b389a613441028525037a11c40f5405784c2097412f80330cb222e452c8043178e09043e0820300ad008603d805f0041) (ReplayFast.packedGroup 6 0x2801b002e004c02f801d001e00dc004800703e600043ae82270032097412a80030456002c02885b5002201b453982430cf2003420d8079087e007c09c40118022018400e800f006e000c004800703e6089c12a80010eba006402f800b002616d4028822b065200544298209003e0edc0424013802e00740078003000e07cc11580010bc6193c0db8013069a032458e83790e2500760038227000208ac1948569001207cc3ae8019014e178c00e400b8022005c6878fa301ce02c40b9800b09ce00e4037401f81ee024c65883df1aa5007600b800f000e089c000822b065215a400481f30eba0064001803901b601bc10382b4802b00d401f82528027005c0078007044e000411583290ad2000c0f987190d661aac48d8b1d06f240ea007c0010006001c11583290eba20fc01f805a800f001c01b8003107e003c000875d055a00fa007c007006e016c000400780c2017c00380c1001e023c04d400f8022005c0038023003e01fc00a801300da017c1468009003a003c68e81d706d9001e00b80150026178c036828d00021d7400180210052005c6878011083e001c00080651a26345c023843b201a346418b80fa803f005402f80010eba000c00f8c81004300bc0108028803f005c02f801300da0a340048da7003b0044011804f05d60a5c3e1818104b617ac049802f04c200ca00ac0110026178c02f822d0082007400a801f00f201fc04180670019007e00b841f001204aa00ac011051a007400a84e9008d005602f800904ad004e02f800900021d740018851002600541d2803904a2094c00c80b5046d00560088027003e005401180830026017c14680010006009403e804f095a0ac41268255009635a43df8d6a804f007c00a801310a2017c146800900060c1c0128d6500fa168c0254025800601f401c8646803f00044288009002a0304009805f051a1d74001801f074a00e41288253003201a200fc851000601f415882530072332200ac0610026214402f828d001200043ae8003005200d4006825104a6024400c82b101c6025c1d28051010d004e001801515b600a40088001002a1efc004885100be0a34041801f0a020edc3e2830704ee0e1402c8c8d002632f200fc0170022020c004816110a2017c146800301ce01f4158824d04aa002a00ac01100be0a340018015003e035c012803504a60ac41188274804b0054014401f80c2005c004885100be0a3400180e70122005c01380870b7e0ac43228253049a00d412a8c9d1b821e1c71040158022005c004885100be0a3400a80e706e63e9200ac0110106017c14680090a0202041db400f802e01b42f18d2c8017005c7d18e5f1a1e038474d4009815e000600880170006003c000901b01362144017826103e6002c0ab803700f201b42f1802904960a3401182b1006609d417487c30f921d547ef882101410006030800f0002017c00480290ff200540188036802b005400b82da802b004404183b7079100060088017003e00f401b805f004a0004035826b0b5a13ac2f44001804a007c01e8037002a0d941fa800f0052017c83280d30002004434b80470ada0f22000c017062e15041fa800f000601b45b8804d0bf2093411180010cb60324391804508ad00060088017000601b42fc8037001e00a4041805f091641bc09e871d08f62ad41f5837b0002222a00fc05f00c2007c006402580722c3c030805f003f023c007c003001e00dc41f82d106ca003c01b8003107e0b4416e8011000600d400780370eea097c41f800d01c6406c05b83ef087e0b44158825515b6032c0b383170da201741c1880901be00441c28383022a05ac720400f8006003c00f86d10022003c0b380bd008e00245438a0b079240fc01586f6801f000c05e803520ca00843688025062e0c9c43c802d0003004400b8001056e011c1098a871416003c81f81491b4500b60088047019e084a012c41f002e000c01a9065004208a405e822b0ae603041b2803b055a0b44069820300aa03c42ce82b4804309845718020803f2b8c56e806307ee02ea00cc211178e106a005c01700c2000c4288add00c62b2403684b50c2d002601c800300320024156821f003e002c22f8463004a106c03a8454804b005c01c8003092e42bc27281db0a7e01ba005c0170832107400580d4803f005c06286070c2218340e9401984562bfc6318061044e097401c800301b600340478adb01c629cc129400380c2009400f800300320d242f1885110c602f4048849101820cbc01d823706ca01dc18b80c90622118c3eb87dd02de3f7c410803700561dac37b81168057005c1d2901901cd0096030801f000600641a485e310a2218c05e8091092208dc1b28077060e0324231816f006e20e42d687a10111007e001801910c6044200cc0190116018400180bd003202bc0488491065e0d3c1eb8025006e00ac024802d003e010a024c017004a14740018491069e0f8c1eb83e1003202bc01a800d04c2091c3b2801f0a66099406c8056805b005c0248cbf195233640168ce0809300441c184cd051a08ac18b80510091010e00b8011003a012418b822b051a13341c18521022a13ac107402b802e00dc0038041003a04aa012c00309220d3c1f0882f003200d42f2901b07de1614106844d008614cc15340198032009401b83c907de000c01a901b0bca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29547 : (runProg 6 (evenMask 217) (s29547,get4 s29547 0) p29547).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 54] [63] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [63] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h9 h37 h50 h66 h77 h82 h89 h98 h101 h116 h118
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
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
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s29547 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3642,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z749,Z5298,Z749,Z749⟩,⟨(R u96 Z1649 96),Z6442,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2720 113),(R (R Z7122 u89 89) u116 116),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z205 1),Z3879,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1082,Z5624,Z1082,Z1082⟩,⟨Z2028,(R (R Z6723 u37 37) u101 101),Z2028,Z2028⟩,⟨(R Z2997 u114 114),Z7328,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z360,Z4933,Z360,Z360⟩,⟨(R u96 Z1238 96),Z5866,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2223,(R Z6837 u89 89),Z2223,Z2223⟩,⟨(R u118 Z3193 118),Z7576,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z548,Z5141,Z548,Z548⟩,⟨Z1477,(R Z6148 u116 116),Z1477,Z1477⟩,⟨(R u112 Z2390 112),(R Z6965 u116 116),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3399,(R Z7731 u89 89),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3704,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u112 (R u96 Z823 96) 112),Z5357,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1770,(R Z6518 u89 89),Z1770,Z1770⟩,⟨Z2796,(R Z7152 u116 116),Z2796,Z2796⟩⟩,⟨⟨Z268,Z4755,Z268,Z268⟩,⟨(R u118 (R u82 Z1128 82) 118),Z5697,(R u118 (R u82 Z1128 82) 118),(R u118 (R u82 Z1128 82) 118)⟩,⟨(R u112 Z2070 112),Z6745,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3042,(R (R Z7374 u37 37) u101 101),Z3042,Z3042⟩⟩,⟨⟨(R u65 Z447 65),Z4992,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1333 u18 18),(R Z5986 u89 89),(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨Z2241,Z6867,Z2241,Z2241⟩,⟨Z3254,(R Z7612 u116 116),Z3254,Z3254⟩⟩,⟨⟨Z591,Z5192,Z591,Z591⟩,⟨(R u32 Z1522 32),(R Z6210 u116 116),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2434 112),Z7006,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3447,Z7795,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z141,Z3820,Z141,Z141⟩,⟨Z971,Z5406,Z971,Z971⟩,⟨Z1828,(R (R Z6604 u37 37) u101 101),Z1828,Z1828⟩,⟨Z2839,(R Z7201 u77 77),Z2839,Z2839⟩⟩,⟨⟨Z300,Z4831,Z300,Z300⟩,⟨Z1178,Z5746,Z1178,Z1178⟩,⟨(R Z2131 u97 97),Z6766,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3081,(R (R (R (R Z7436 u37 37) u77 77) u89 89) u101 101),Z3081,Z3081⟩⟩,⟨⟨(R Z484 u9 9),Z5046,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1395,Z6040,Z1395,Z1395⟩,⟨(R u112 Z2285 112),Z6892,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7665 u37 37) u101 101),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z639 u9 9),Z5231,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨Z1572,(R (R Z6264 u37 37) u101 101),Z1572,Z1572⟩,⟨(R u112 Z2480 112),Z7046,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3515,Z7830,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z175,Z3859,Z175,Z175⟩,⟨(R u82 Z1018 82),Z5543,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u118 Z1966 118),(R Z6658 u116 116),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2958,(R (R (R Z7266 u37 37) u101 101) u116 116),Z2958,Z2958⟩⟩,⟨⟨Z336,Z4908,Z336,Z336⟩,⟨Z1199,Z5815,Z1199,Z1199⟩,⟨(R u98 Z2180 98),(R Z6791 u77 77),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z3151,(R (R (R Z7467 u37 37) u77 77) u101 101),Z3151,Z3151⟩⟩,⟨⟨Z512,Z5091,Z512,Z512⟩,⟨(R u32 Z1430 32),Z6098,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2350 48),(R Z6917 u77 77),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3341,(R Z7702 u89 89),Z3341,Z3341⟩⟩,⟨⟨(R Z719 u77 77),Z5261,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨(R u96 Z1604 96),(R Z6336 u77 77),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u113 Z2615 113),(R (R Z7076 u77 77) u116 116),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3649,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z772 u77 77),Z5303,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u96 Z1653 96),Z6466,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u118 Z2770 118),(R Z7127 u89 89),(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨(R u65 Z221 65),Z3883,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1093 u81 81),Z5662,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R u48 Z2038 48),Z6728,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3009,Z7342,Z3009,Z3009⟩⟩,⟨⟨Z375,Z4946,Z375,Z375⟩,⟨(R u96 Z1245 96),Z5871,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2228,(R Z6850 u116 116),Z2228,Z2228⟩,⟨Z3211,(R (R Z7582 u89 89) u116 116),Z3211,Z3211⟩⟩,⟨⟨Z559,Z5146,Z559,Z559⟩,⟨Z1486,Z6160,Z1486,Z1486⟩,⟨(R u48 Z2405 48),(R Z6976 u116 116),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3422,(R (R Z7773 u37 37) u101 101),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3713,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),Z5372,(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1791 u33 33) u51 51),(R Z6532 u89 89),(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7159 u116 116),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z281,Z4772,Z281,Z281⟩,⟨(R u118 (R u82 Z1134 82) 118),Z5707,(R u118 (R u82 Z1134 82) 118),(R u118 (R u82 Z1134 82) 118)⟩,⟨(R u112 Z2076 112),(R Z6749 u77 77),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3046,Z7380,Z3046,Z3046⟩⟩,⟨⟨Z471,Z4998,Z471,Z471⟩,⟨(R u82 Z1351 82),Z6004,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u48 Z2254 48),(R Z6873 u116 116),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3258,(R (R Z7637 u89 89) u116 116),Z3258,Z3258⟩⟩,⟨⟨Z613,Z5206,Z613,Z613⟩,⟨(R u32 Z1533 32),Z6224,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2453,(R (R Z7013 u37 37) u101 101),Z2453,Z2453⟩,⟨Z3456,(R (R Z7801 u37 37) u101 101),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z156,Z3825,Z156,Z156⟩,⟨Z982,Z5436,Z982,Z982⟩,⟨(R Z1844 u34 34),(R (R Z6616 u37 37) u101 101),(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u118 Z2869 118),Z7231,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z315,Z4848,Z315,Z315⟩,⟨Z1186,Z5751,Z1186,Z1186⟩,⟨Z2136,(R (R Z6771 u37 37) u101 101),Z2136,Z2136⟩,⟨Z3105,(R (R Z7442 u77 77) u89 89),Z3105,Z3105⟩⟩,⟨⟨Z491,Z5059,Z491,Z491⟩,⟨Z1406,(R Z6058 u89 89),Z1406,Z1406⟩,⟨Z2305,Z6901,Z2305,Z2305⟩,⟨Z3320,Z7671,Z3320,Z3320⟩⟩,⟨⟨Z671,Z5240,Z671,Z671⟩,⟨(R u32 Z1576 32),Z6286,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2484 112),Z7056,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3524,Z7849,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z185,Z3863,Z185,Z185⟩,⟨(R u82 Z1029 82),Z5566,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1977,(R Z6672 u116 116),Z1977,Z1977⟩,⟨(R u50 Z2963 50),(R (R Z7271 u37 37) u101 101),(R u50 Z2963 50),(R u50 Z2963 50)⟩⟩,⟨⟨Z346,Z4915,Z346,Z346⟩,⟨(R u32 Z1209 32),Z5827,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2193,Z6820,Z2193,Z2193⟩,⟨Z3155,(R Z7473 u77 77),Z3155,Z3155⟩⟩,⟨⟨Z531,Z5108,Z531,Z531⟩,⟨(R u96 Z1444 96),Z6108,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2360 48),Z6928,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3357,(R (R (R Z7708 u37 37) u89 89) u101 101),Z3357,Z3357⟩⟩,⟨⟨Z724,Z5266,Z724,Z724⟩,⟨(R u96 Z1608 96),(R Z6348 u77 77),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u50 Z2639 50),(R (R Z7099 u37 37) u101 101),(R u50 Z2639 50),(R u50 Z2639 50)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3656,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z777,Z5308,Z777,Z777⟩,⟨(R u96 Z1657 96),Z6490,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u118 Z2780 118),Z7142,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z247,Z4734,Z247,Z247⟩,⟨(R Z1116 u18 18),Z5681,(R Z1116 u18 18),(R Z1116 u18 18)⟩,⟨(R u48 Z2047 48),Z6732,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7350 u89 89),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z380,Z4971,Z380,Z380⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5954,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2232,(R (R (R Z6857 u37 37) u101 101) u116 116),Z2232,Z2232⟩,⟨Z3235,Z7602,Z3235,Z3235⟩⟩,⟨⟨Z563,Z5171,Z563,Z563⟩,⟨(R (R Z1513 u77 77) u89 89),Z6182,(R (R Z1513 u77 77) u89 89),(R (R Z1513 u77 77) u89 89)⟩,⟨(R u48 Z2410 48),(R Z6983 u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3432,Z7779,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3758,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z958 u17 17) u51 51),Z5389,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1799,Z6576,Z1799,Z1799⟩,⟨Z2823,Z7170,Z2823,Z2823⟩⟩,⟨⟨Z288,Z4777,Z288,Z288⟩,⟨Z1148,Z5727,Z1148,Z1148⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z6756 u37 37) u101 101),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3050,Z7395,Z3050,Z3050⟩⟩,⟨⟨Z475,Z5007,Z475,Z475⟩,⟨Z1362,Z6018,Z1362,Z1362⟩,⟨(R u48 Z2261 48),Z6881,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3262,Z7653,Z3262,Z3262⟩⟩,⟨⟨Z621,Z5221,Z621,Z621⟩,⟨(R u96 Z1547 96),(R Z6236 u77 77),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2472 112),Z7018,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3465,(R (R Z7812 u37 37) u101 101),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z160,Z3830,Z160,Z160⟩,⟨(R Z986 u81 81),Z5524,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u98 Z1857 98),(R (R Z6624 u37 37) u101 101),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u113 Z2924 113),(R Z7241 u89 89),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z323,Z4864,Z323,Z323⟩,⟨Z1191,Z5770,Z1191,Z1191⟩,⟨(R u98 Z2164 98),(R Z6781 u77 77),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3121,(R Z7457 u77 77),Z3121,Z3121⟩⟩,⟨⟨Z498,Z5064,Z498,Z498⟩,⟨(R Z1410 u89 89),Z6076,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2327,Z6908,Z2327,Z2327⟩,⟨Z3326,Z7682,Z3326,Z3326⟩⟩,⟨⟨Z680,Z5251,Z680,Z680⟩,⟨(R u32 Z1580 32),(R (R Z6308 u77 77) u89 89),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u113 Z2512 113),Z7061,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3533⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3870,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R Z1063 u17 17),Z5576,(R Z1063 u17 17),(R Z1063 u17 17)⟩,⟨Z2010,Z6708,Z2010,Z2010⟩,⟨Z2982,(R Z7281 u116 116),Z2982,Z2982⟩⟩,⟨⟨Z350,Z4923,Z350,Z350⟩,⟨(R u32 Z1216 32),Z5847,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2204,Z6826,Z2204,Z2204⟩,⟨(R Z3179 u54 54),(R Z7483 u77 77),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z539,Z5116,Z539,Z539⟩,⟨(R u96 Z1451 96),Z6122,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2364 48),(R Z6937 u77 77),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3378,(R (R Z7712 u89 89) u116 116),Z3378,Z3378⟩⟩,⟨⟨Z740,Z5285,Z740,Z740⟩,⟨(R u32 Z1636 32),(R Z6408 u89 89),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2645,Z7111,Z2645,Z2645⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3677,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u48 (R u32 Z797 32) 48),Z5333,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R (R Z6504 u37 37) u89 89) u101 101),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u118 (R Z2785 u114 114) 118),(R (R (R Z7146 u37 37) u101 101) u116 116),(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩⟩,⟨⟨Z262,Z4744,Z262,Z262⟩,⟨(R u82 Z1122 82),Z5687,(R u82 Z1122 82),(R u82 Z1122 82)⟩,⟨(R u112 Z2061 112),Z6739,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3034,Z7367,Z3034,Z3034⟩⟩,⟨⟨Z404,Z4979,Z404,Z404⟩,⟨Z1310,Z5962,Z1310,Z1310⟩,⟨Z2237,(R (R Z6862 u37 37) u101 101),Z2237,Z2237⟩,⟨Z3250,(R (R Z7608 u37 37) u101 101),Z3250,Z3250⟩⟩,⟨⟨Z573,Z5184,Z573,Z573⟩,⟨(R (R Z1517 u77 77) u89 89),(R (R Z6202 u37 37) u101 101),(R (R Z1517 u77 77) u89 89),(R (R Z1517 u77 77) u89 89)⟩,⟨(R u112 Z2430 112),(R Z6990 u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3437,(R Z7785 u116 116),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3762,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z967,Z5397,Z967,Z967⟩,⟨(R Z1814 u97 97),Z6590,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2835,(R (R (R Z7194 u37 37) u77 77) u101 101),Z2835,Z2835⟩⟩,⟨⟨(R Z295 u66 66),Z4816,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1161,Z5738,Z1161,Z1161⟩,⟨Z2115,Z6761,Z2115,Z2115⟩,⟨Z3074,(R Z7427 u77 77),Z3074,Z3074⟩⟩,⟨⟨Z479,Z5035,Z479,Z479⟩,⟨Z1376,Z6030,Z1376,Z1376⟩,⟨(R u112 Z2275 112),Z6885,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7660 u37 37) u101 101),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z632,Z5227,Z632,Z632⟩,⟨(R u96 Z1558 96),(R Z6250 u89 89),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2476 112),Z7041,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3501,(R (R Z7817 u37 37) u101 101),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z164,Z3854,Z164,Z164⟩,⟨Z1008,Z5531,Z1008,Z1008⟩,⟨(R (R (R Z1945 u34 34) u37 37) u54 54),(R Z6632 u116 116),(R (R (R Z1945 u34 34) u37 37) u54 54),(R (R (R Z1945 u34 34) u37 37) u54 54)⟩,⟨(R u113 Z2936 113),Z7258,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z330,Z4900,Z330,Z330⟩,⟨Z1195,Z5785,Z1195,Z1195⟩,⟨Z2172,(R Z6786 u77 77),Z2172,Z2172⟩,⟨Z3139,(R (R (R (R Z7462 u37 37) u77 77) u101 101) u116 116),Z3139,Z3139⟩⟩,⟨⟨(R Z507 u66 66),Z5068,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u32 Z1419 32),Z6087,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R (R Z2345 u77 77) u101 101),Z6913,(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,⟨Z3333,(R (R (R Z7697 u37 37) u89 89) u101 101),Z3333,Z3333⟩⟩,⟨⟨Z695,Z5255,Z695,Z695⟩,⟨(R u96 Z1600 96),(R Z6322 u77 77),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R (R u50 (R (R Z2548 u18 18) u34 34) 50) u54 54),(R Z7070 u77 77),(R (R u50 (R (R Z2548 u18 18) u34 34) 50) u54 54),(R (R u50 (R (R Z2548 u18 18) u34 34) 50) u54 54)⟩,Z3557⟩⟩,⟨⟨⟨Z194,Z3874,Z194,Z194⟩,⟨(R (R Z1068 u17 17) u53 53),Z5592,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨(R Z2024 u101 101),(R Z6716 u77 77),(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨Z2991,(R Z7304 u77 77),Z2991,Z2991⟩⟩,⟨⟨Z354,Z4929,Z354,Z354⟩,⟨(R u96 Z1229 96),Z5860,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2214,(R Z6832 u89 89),Z2214,Z2214⟩,⟨(R Z3184 u54 54),(R Z7487 u77 77),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z544,Z5132,Z544,Z544⟩,⟨(R u96 Z1458 96),(R (R Z6138 u37 37) u101 101),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2386 112),(R Z6943 u77 77),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3393,(R (R Z7722 u89 89) u116 116),Z3393,Z3393⟩⟩,⟨⟨Z745,Z5291,Z745,Z745⟩,⟨(R u96 Z1645 96),Z6422,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u118 (R u113 Z2708 113) 118),Z7117,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z767,Z5299,Z767,Z767⟩,⟨(R u96 Z1650 96),(R Z6452 u89 89),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2725 113),(R Z7124 u89 89),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3880,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1089 u81 81),Z5649,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R Z2029 u101 101),Z6724,(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨(R Z2998 u114 114),(R (R Z7335 u37 37) u101 101),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z366,Z4935,Z366,Z366⟩,⟨(R u96 Z1241 96),Z5867,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2224,(R Z6838 u89 89),Z2224,Z2224⟩,⟨(R u118 Z3202 118),Z7577,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z550,Z5143,Z550,Z550⟩,⟨Z1483,Z6154,Z1483,Z1483⟩,⟨Z2401,(R Z6971 u89 89),Z2401,Z2401⟩,⟨Z3412,(R (R Z7769 u37 37) u101 101),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3706,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u82 Z920 82),Z5361,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R Z1787 u33 33),(R Z6524 u89 89),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z2797,Z7155,Z2797,Z2797⟩⟩,⟨⟨Z270,Z4757,Z270,Z270⟩,⟨Z1129,Z5701,Z1129,Z1129⟩,⟨(R u112 Z2071 112),Z6746,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3043,(R (R Z7375 u37 37) u101 101),Z3043,Z3043⟩⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z4994,(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨(R u82 Z1347 82),Z5994,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R u48 Z2243 48),(R Z6870 u116 116),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3255,Z7615,Z3255,Z3255⟩⟩,⟨⟨Z593,Z5196,Z593,Z593⟩,⟨(R u32 Z1523 32),(R Z6212 u116 116),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2435 112),(R (R Z7009 u37 37) u101 101),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3451,(R (R (R Z7797 u37 37) u101 101) u116 116),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z146,Z3821,Z146,Z146⟩,⟨Z972,Z5407,Z972,Z972⟩,⟨(R Z1839 u34 34),(R (R (R Z6606 u37 37) u101 101) u116 116),(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R Z2864 u54 54),(R (R Z7219 u37 37) u101 101),(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z308,Z4839,Z308,Z308⟩,⟨Z1180,Z5748,Z1180,Z1180⟩,⟨(R Z2133 u97 97),Z6767,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R Z3099 u116 116),(R (R Z7437 u77 77) u89 89),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z486,Z5053,Z486,Z486⟩,⟨Z1403,(R Z6042 u77 77),Z1403,Z1403⟩,⟨(R u112 Z2286 112),(R (R Z6893 u37 37) u101 101),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7666 u37 37) u101 101),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z640 u9 9),Z5234,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1573 32),(R Z6272 u116 116),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2481 112),(R Z7047 u116 116),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3519,Z7831,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z176,Z3860,Z176,Z176⟩,⟨Z1021,Z5559,Z1021,Z1021⟩,⟨(R u118 (R u98 Z1967 98) 118),(R Z6664 u116 116),(R u118 (R u98 Z1967 98) 118),(R u118 (R u98 Z1967 98) 118)⟩,⟨Z2959,(R (R Z7268 u37 37) u101 101),Z2959,Z2959⟩⟩,⟨⟨Z340,Z4909,Z340,Z340⟩,⟨Z1200,Z5816,Z1200,Z1200⟩,⟨(R u98 Z2182 98),(R Z6792 u77 77),(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z3152,(R (R Z7468 u77 77) u116 116),Z3152,Z3152⟩⟩,⟨⟨Z518,Z5097,Z518,Z518⟩,⟨(R u32 Z1431 32),Z6102,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2351 48),Z6920,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3351,(R Z7704 u89 89),Z3351,Z3351⟩⟩,⟨⟨(R Z720 u77 77),Z5263,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R u96 Z1605 96),(R Z6338 u77 77),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u113 Z2616 113),(R Z7080 u77 77),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3651,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z773 u77 77),Z5304,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u96 Z1654 96),(R Z6472 u116 116),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u118 Z2774 118),(R (R Z7137 u37 37) u101 101),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R u65 Z226 65),Z3884,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1094 u81 81),Z5671,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R u48 Z2039 48),Z6729,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3018,(R (R (R Z7345 u37 37) u89 89) u101 101),Z3018,Z3018⟩⟩,⟨⟨Z377,Z4950,Z377,Z377⟩,⟨(R u96 Z1247 96),Z5872,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2229,Z6853,Z2229,Z2229⟩,⟨Z3222,(R Z7585 u89 89),Z3222,Z3222⟩⟩,⟨⟨Z560,Z5147,Z560,Z560⟩,⟨Z1490,Z6162,Z1490,Z1490⟩,⟨(R u48 Z2407 48),Z6978,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3424,(R (R Z7774 u37 37) u101 101),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3716,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),Z5375,(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨Z1796,(R (R Z6570 u37 37) u101 101),Z1796,Z1796⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7161 u116 116),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z282,Z4773,Z282,Z282⟩,⟨(R u82 Z1138 82),Z5712,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z2083,Z6752,Z2083,Z2083⟩,⟨Z3047,(R Z7384 u116 116),Z3047,Z3047⟩⟩,⟨⟨Z472,Z4999,Z472,Z472⟩,⟨(R u82 Z1353 82),(R Z6006 u116 116),(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R u48 Z2255 48),Z6878,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3259,(R Z7639 u89 89),Z3259,Z3259⟩⟩,⟨⟨Z614,Z5207,Z614,Z614⟩,⟨(R u32 Z1534 32),Z6226,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2457 48),(R (R Z7014 u37 37) u101 101),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3460,(R (R (R Z7804 u37 37) u101 101) u116 116),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z157,Z3827,Z157,Z157⟩,⟨(R Z983 u81 81),Z5459,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u98 Z1845 98),(R (R Z6618 u37 37) u101 101),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u118 Z2870 118),Z7236,(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z320,Z4854,Z320,Z320⟩,⟨Z1187,Z5752,Z1187,Z1187⟩,⟨Z2146,Z6772,Z2146,Z2146⟩,⟨Z3108,(R (R (R Z7453 u37 37) u77 77) u101 101),Z3108,Z3108⟩⟩,⟨⟨Z492,Z5060,Z492,Z492⟩,⟨(R Z1407 u89 89),Z6066,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2308,(R Z6902 u77 77),Z2308,Z2308⟩,⟨Z3321,(R Z7674 u116 116),Z3321,Z3321⟩⟩,⟨⟨Z676,Z5241,Z676,Z676⟩,⟨(R u32 Z1577 32),Z6288,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2485 112),(R Z7057 u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3525⟩⟩,⟨⟨⟨Z186,Z3866,Z186,Z186⟩,⟨(R Z1040 u116 116),Z5570,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1984,Z6694,Z1984,Z1984⟩,⟨(R u50 Z2964 50),(R Z7272 u116 116),(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨Z347,Z4916,Z347,Z347⟩,⟨(R u32 Z1210 32),Z5831,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2201,(R (R Z6821 u37 37) u101 101),Z2201,Z2201⟩,⟨Z3156,(R (R Z7475 u77 77) u116 116),Z3156,Z3156⟩⟩,⟨⟨(R Z534 u9 9),Z5112,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u96 Z1445 96),(R Z6110 u77 77),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2361 48),Z6931,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3359,(R (R (R Z7709 u37 37) u89 89) u101 101),Z3359,Z3359⟩⟩,⟨⟨Z735,Z5267,Z735,Z735⟩,⟨Z1624,Z6402,Z1624,Z1624⟩,⟨(R u50 Z2640 50),(R Z7107 u89 89),(R u50 Z2640 50),(R u50 Z2640 50)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3658,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u48 (R u32 Z787 32) 48),Z5309,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1658 96),Z6492,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u118 (R Z2781 u114 114) 118),Z7143,(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩⟩,⟨⟨Z258,Z4737,Z258,Z258⟩,⟨(R Z1119 u54 54),Z5683,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R u48 Z2048 48),Z6735,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3030,(R (R Z7362 u37 37) u101 101),Z3030,Z3030⟩⟩,⟨⟨Z386,Z4972,Z386,Z386⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5956,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2233,(R (R Z6859 u37 37) u101 101),Z2233,Z2233⟩,⟨Z3236,Z7604,Z3236,Z3236⟩⟩,⟨⟨Z564,Z5173,Z564,Z564⟩,⟨(R Z1514 u89 89),(R Z6190 u89 89),(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R u48 Z2411 48),(R (R (R Z6984 u37 37) u89 89) u101 101),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3433,Z7781,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3759,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z959 u17 17) u51 51),Z5390,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨Z1800,(R Z6578 u116 116),Z1800,Z1800⟩,⟨Z2827,(R Z7173 u77 77),Z2827,Z2827⟩⟩,⟨⟨Z289,Z4778,Z289,Z289⟩,⟨Z1149,Z5730,Z1149,Z1149⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6757,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3051,(R (R (R Z7415 u37 37) u77 77) u101 101),Z3051,Z3051⟩⟩,⟨⟨Z476,Z5030,Z476,Z476⟩,⟨Z1371,Z6020,Z1371,Z1371⟩,⟨(R u112 Z2269 112),Z6882,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3264,(R Z7654 u116 116),Z3264,Z3264⟩⟩,⟨⟨Z622,Z5223,Z622,Z622⟩,⟨(R u96 Z1549 96),Z6242,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2473 112),Z7019,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3467,(R (R Z7813 u37 37) u101 101),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z161,Z3831,Z161,Z161⟩,⟨(R Z988 u81 81),Z5525,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u98 Z1859 98),(R (R Z6626 u37 37) u101 101),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u113 Z2927 113),(R (R Z7242 u89 89) u116 116),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z326,Z4866,Z326,Z326⟩,⟨Z1192,Z5771,Z1192,Z1192⟩,⟨(R u98 Z2167 98),(R (R Z6782 u77 77) u89 89),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7458 u77 77),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z501,Z5065,Z501,Z501⟩,⟨Z1411,(R Z6080 u116 116),Z1411,Z1411⟩,⟨Z2333,(R (R Z6909 u37 37) u101 101),Z2333,Z2333⟩,⟨Z3327,Z7684,Z3327,Z3327⟩⟩,⟨⟨Z681,Z5252,Z681,Z681⟩,⟨(R u32 Z1581 32),(R Z6314 u77 77),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u113 Z2515 113),(R Z7062 u116 116),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3543⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3871,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R (R Z1064 u17 17) u53 53),Z5580,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z2020,Z6712,Z2020,Z2020⟩,⟨Z2984,Z7290,Z2984,Z2984⟩⟩,⟨⟨Z351,Z4924,Z351,Z351⟩,⟨(R u32 Z1218 32),Z5849,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2205,Z6828,Z2205,Z2205⟩,⟨(R Z3180 u54 54),(R Z7484 u77 77),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z541,Z5120,Z541,Z541⟩,⟨(R u96 Z1452 96),Z6124,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2375 112),(R (R (R Z6938 u37 37) u77 77) u101 101),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3384,(R Z7715 u89 89),Z3384,Z3384⟩⟩,⟨⟨Z741,Z5286,Z741,Z741⟩,⟨(R u32 Z1642 32),Z6414,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2646,(R Z7112 u116 116),Z2646,Z2646⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3699,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u112 (R u96 Z813 96) 112),Z5338,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R Z6506 u89 89),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u118 (R Z2786 u114 114) 118),(R (R Z7149 u37 37) u101 101),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨Z263,Z4745,Z263,Z263⟩,⟨(R u118 Z1125 118),Z5692,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R u112 Z2064 112),(R (R Z6740 u37 37) u101 101),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3035,(R (R Z7370 u37 37) u101 101),Z3035,Z3035⟩⟩,⟨⟨Z405,Z4980,Z405,Z405⟩,⟨Z1313,Z5964,Z1313,Z1313⟩,⟨Z2238,(R Z6863 u116 116),Z2238,Z2238⟩,⟨Z3251,(R (R Z7609 u37 37) u101 101),Z3251,Z3251⟩⟩,⟨⟨Z574,Z5185,Z574,Z574⟩,⟨(R (R Z1518 u77 77) u89 89),(R (R Z6204 u37 37) u101 101),(R (R Z1518 u77 77) u89 89),(R (R Z1518 u77 77) u89 89)⟩,⟨(R u112 Z2431 112),(R Z6991 u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3439,(R Z7786 u116 116),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3763,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z968,Z5399,Z968,Z968⟩,⟨(R Z1815 u97 97),Z6594,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2836,(R (R Z7196 u77 77) u116 116),Z2836,Z2836⟩⟩,⟨⟨(R Z296 u66 66),Z4818,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1164,Z5743,Z1164,Z1164⟩,⟨Z2116,Z6762,Z2116,Z2116⟩,⟨Z3075,(R Z7431 u77 77),Z3075,Z3075⟩⟩,⟨⟨(R Z480 u9 9),Z5036,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨Z1380,Z6032,Z1380,Z1380⟩,⟨(R u112 Z2279 112),Z6888,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R (R Z7661 u37 37) u101 101) u116 116),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z633,Z5228,Z633,Z633⟩,⟨(R u96 Z1559 96),(R Z6252 u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2477 112),(R Z7042 u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3503,(R Z7819 u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z165,Z3855,Z165,Z165⟩,⟨(R Z1015 u18 18),Z5537,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨(R (R Z1946 u34 34) u37 37),Z6638,(R (R Z1946 u34 34) u37 37),(R (R Z1946 u34 34) u37 37)⟩,⟨(R Z2942 u89 89),(R Z7259 u116 116),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z332,Z4903,Z332,Z332⟩,⟨Z1196,Z5788,Z1196,Z1196⟩,⟨(R u98 Z2176 98),(R (R Z6787 u77 77) u116 116),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3144,(R (R (R Z7464 u37 37) u77 77) u101 101),Z3144,Z3144⟩⟩,⟨⟨(R Z509 u66 66),Z5071,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u32 Z1420 32),Z6088,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R (R Z2346 u77 77) u101 101),Z6914,(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,⟨Z3335,(R Z7698 u89 89),Z3335,Z3335⟩⟩,⟨⟨Z697,Z5257,Z697,Z697⟩,⟨(R u96 Z1601 96),(R (R Z6326 u77 77) u116 116),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u113 Z2612 113),(R (R Z7071 u77 77) u89 89),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3875,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1070,Z5597,Z1070,Z1070⟩,⟨(R Z2025 u101 101),Z6719,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨(R Z2993 u114 114),(R Z7305 u77 77),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z356,Z4930,Z356,Z356⟩,⟨(R u96 Z1232 96),Z5862,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2217,(R (R Z6833 u89 89) u116 116),Z2217,Z2217⟩,⟨(R u118 Z3189 118),(R Z7488 u77 77),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z545,Z5136,Z545,Z545⟩,⟨Z1466,(R (R Z6140 u37 37) u101 101),Z1466,Z1466⟩,⟨(R u112 Z2387 112),(R Z6945 u77 77),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3394,(R Z7727 u89 89),Z3394,Z3394⟩⟩,⟨⟨Z746,Z5292,Z746,Z746⟩,⟨(R u96 Z1646 96),(R Z6426 u116 116),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u118 (R u113 Z2712 113) 118),(R Z7119 u89 89),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3645,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z768,Z5301,Z768,Z768⟩,⟨(R u96 Z1651 96),(R (R Z6462 u37 37) u101 101),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u118 Z2768 118),(R Z7125 u89 89),(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨(R u1 Z211 1),Z3881,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1090 u81 81),Z5652,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R u48 Z2032 48),(R Z6725 u116 116),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2999,(R Z7337 u116 116),Z2999,Z2999⟩⟩,⟨⟨Z372,Z4936,Z372,Z372⟩,⟨(R u96 Z1242 96),Z5868,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2226,(R (R Z6848 u37 37) u101 101),Z2226,Z2226⟩,⟨Z3203,(R Z7579 u89 89),Z3203,Z3203⟩⟩,⟨⟨Z551,Z5144,Z551,Z551⟩,⟨Z1484,Z6156,Z1484,Z1484⟩,⟨(R u48 Z2402 48),Z6973,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3417,(R (R (R Z7770 u37 37) u101 101) u116 116),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3708,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R u82 (R Z931 u81 81) 82) u114 114),Z5362,(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨(R (R Z1788 u33 33) u51 51),(R Z6526 u89 89),(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨Z2807,Z7156,Z2807,Z2807⟩⟩,⟨⟨Z276,Z4760,Z276,Z276⟩,⟨(R u118 Z1131 118),Z5704,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R u112 Z2073 112),Z6747,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3044,(R (R Z7376 u37 37) u101 101),Z3044,Z3044⟩⟩,⟨⟨Z459,Z4995,Z459,Z459⟩,⟨(R u82 Z1348 82),(R (R Z5998 u37 37) u101 101),(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u48 Z2248 48),(R Z6871 u116 116),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3256,(R Z7634 u89 89),Z3256,Z3256⟩⟩,⟨⟨Z599,Z5201,Z599,Z599⟩,⟨(R u32 Z1531 32),Z6220,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2436 112),(R (R (R Z7010 u37 37) u101 101) u116 116),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3452,(R (R Z7799 u37 37) u101 101),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z152,Z3823,Z152,Z152⟩,⟨Z979,Z5414,Z979,Z979⟩,⟨(R Z1840 u34 34),(R (R (R Z6608 u37 37) u101 101) u116 116),(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨Z2865,Z7229,Z2865,Z2865⟩⟩,⟨⟨Z309,Z4842,Z309,Z309⟩,⟨Z1181,Z5749,Z1181,Z1181⟩,⟨(R Z2134 u97 97),(R Z6768 u89 89),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R Z3103 u116 116),(R (R (R Z7438 u77 77) u89 89) u116 116),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z488,Z5056,Z488,Z488⟩,⟨Z1404,Z6050,Z1404,Z1404⟩,⟨(R u112 Z2287 112),Z6894,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3317,(R Z7667 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R Z643 u9 9),Z5235,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1574 32),Z6280,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2482 112),Z7051,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3521,(R Z7838 u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z177,Z3861,Z177,Z177⟩,⟨Z1023,Z5564,Z1023,Z1023⟩,⟨(R u98 Z1968 98),(R Z6666 u116 116),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u50 Z2961 50),(R (R Z7269 u37 37) u101 101),(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨Z341,Z4910,Z341,Z341⟩,⟨(R u32 Z1203 32),Z5817,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2185,(R (R Z6810 u37 37) u101 101),Z2185,Z2185⟩,⟨Z3153,(R Z7470 u77 77),Z3153,Z3153⟩⟩,⟨⟨Z519,Z5100,Z519,Z519⟩,⟨(R u32 Z1432 32),Z6104,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2352 48),(R Z6921 u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3352,(R (R (R Z7705 u37 37) u89 89) u101 101),Z3352,Z3352⟩⟩,⟨⟨(R Z721 u77 77),Z5264,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1606 96),(R Z6340 u77 77),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u113 Z2617 113),(R Z7081 u77 77),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3653,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R Z774 u77 77),Z5305,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u96 Z1655 96),Z6478,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u118 Z2775 118),Z7138,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R u65 Z232 65),Z3885,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1095,Z5679,Z1095,Z1095⟩,⟨(R u48 Z2044 48),Z6730,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7346 u89 89),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z378,Z4951,Z378,Z378⟩,⟨Z1255,(R Z5930 u116 116),Z1255,Z1255⟩,⟨Z2230,Z6855,Z2230,Z2230⟩,⟨Z3228,(R (R Z7597 u37 37) u101 101),Z3228,Z3228⟩⟩,⟨⟨Z561,Z5160,Z561,Z561⟩,⟨Z1501,Z6164,Z1501,Z1501⟩,⟨(R u48 Z2408 48),Z6979,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3427,(R (R Z7775 u37 37) u101 101),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3719,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z936,Z5378,Z936,Z936⟩,⟨Z1797,(R (R Z6572 u37 37) u101 101),Z1797,Z1797⟩,⟨Z2819,(R Z7162 u116 116),Z2819,Z2819⟩⟩,⟨⟨Z283,Z4774,Z283,Z283⟩,⟨(R u118 (R u82 Z1139 82) 118),Z5720,(R u118 (R u82 Z1139 82) 118),(R u118 (R u82 Z1139 82) 118)⟩,⟨Z2084,(R Z6753 u89 89),Z2084,Z2084⟩,⟨Z3048,(R Z7386 u116 116),Z3048,Z3048⟩⟩,⟨⟨Z473,Z5000,Z473,Z473⟩,⟨(R Z1356 u89 89),(R Z6008 u116 116),(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u48 Z2259 48),Z6879,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3260,(R Z7640 u89 89),Z3260,Z3260⟩⟩,⟨⟨Z616,Z5211,Z616,Z616⟩,⟨(R u32 Z1535 32),Z6228,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2462 48),(R (R Z7015 u37 37) u101 101),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3462,(R (R (R Z7806 u37 37) u101 101) u116 116),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z158,Z3828,Z158,Z158⟩,⟨(R Z984 u81 81),Z5505,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u98 Z1846 98),(R (R Z6620 u37 37) u101 101),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R Z2891 u116 116),(R Z7239 u89 89),(R Z2891 u116 116),(R Z2891 u116 116)⟩⟩,⟨⟨Z321,Z4860,Z321,Z321⟩,⟨Z1189,Z5764,Z1189,Z1189⟩,⟨Z2159,(R Z6773 u116 116),Z2159,Z2159⟩,⟨Z3109,(R Z7454 u77 77),Z3109,Z3109⟩⟩,⟨⟨Z495,Z5061,Z495,Z495⟩,⟨(R Z1408 u89 89),(R (R Z6070 u37 37) u101 101),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2311,Z6905,Z2311,Z2311⟩,⟨Z3323,(R Z7675 u116 116),Z3323,Z3323⟩⟩,⟨⟨Z677,Z5242,Z677,Z677⟩,⟨(R u32 Z1578 32),(R Z6298 u77 77),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2487 112),Z7059,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3528⟩⟩,⟨⟨⟨Z187,Z3868,Z187,Z187⟩,⟨Z1042,Z5571,Z1042,Z1042⟩,⟨Z1996,Z6700,Z1996,Z1996⟩,⟨Z2975,Z7277,Z2975,Z2975⟩⟩,⟨⟨Z348,Z4920,Z348,Z348⟩,⟨(R u32 Z1212 32),Z5834,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2202,Z6822,Z2202,Z2202⟩,⟨Z3157,(R (R Z7477 u77 77) u116 116),Z3157,Z3157⟩⟩,⟨⟨(R Z536 u9 9),Z5113,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u96 Z1446 96),Z6118,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2362 48),(R Z6934 u77 77),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3363,(R (R (R Z7710 u37 37) u89 89) u101 101),Z3363,Z3363⟩⟩,⟨⟨Z737,Z5269,Z737,Z737⟩,⟨(R u32 Z1628 32),Z6404,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u50 Z2641 50),Z7109,(R u50 Z2641 50),(R u50 Z2641 50)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨Z88,Z3660,Z88,Z88⟩,⟨(R u48 (R u32 Z793 32) 48),Z5311,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u98 Z1749 98),(R Z6498 u89 89),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u118 (R Z2782 u114 114) 118),Z7144,(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩⟩,⟨⟨Z260,Z4739,Z260,Z260⟩,⟨(R (R Z1120 u18 18) u54 54),Z5685,(R (R Z1120 u18 18) u54 54),(R (R Z1120 u18 18) u54 54)⟩,⟨(R u48 Z2050 48),Z6736,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3032,Z7363,Z3032,Z3032⟩⟩,⟨⟨Z401,Z4973,Z401,Z401⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5958,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2235,(R (R Z6860 u37 37) u101 101),Z2235,Z2235⟩,⟨Z3248,(R (R Z7605 u37 37) u101 101),Z3248,Z3248⟩⟩,⟨⟨Z565,Z5177,Z565,Z565⟩,⟨(R (R Z1515 u77 77) u89 89),Z6198,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u112 Z2428 112),(R (R Z6986 u89 89) u116 116),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3434,(R Z7783 u116 116),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3760,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z960 u17 17) u51 51),Z5395,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨Z1809,(R Z6580 u116 116),Z1809,Z1809⟩,⟨Z2833,(R (R Z7180 u37 37) u101 101),Z2833,Z2833⟩⟩,⟨⟨Z293,Z4779,Z293,Z293⟩,⟨Z1159,Z5731,Z1159,Z1159⟩,⟨Z2110,(R Z6758 u116 116),Z2110,Z2110⟩,⟨Z3052,(R Z7425 u77 77),Z3052,Z3052⟩⟩,⟨⟨Z477,Z5032,Z477,Z477⟩,⟨Z1374,Z6022,Z1374,Z1374⟩,⟨(R u112 Z2273 112),Z6883,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7657,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z626,Z5224,Z626,Z626⟩,⟨(R u96 Z1556 96),Z6244,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2474 112),Z7020,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3498,(R (R Z7815 u37 37) u101 101),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z162,Z3832,Z162,Z162⟩,⟨Z989,Z5526,Z989,Z989⟩,⟨(R Z1869 u116 116),(R (R Z6628 u37 37) u101 101),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u113 Z2930 113),(R Z7246 u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z328,Z4876,Z328,Z328⟩,⟨Z1193,Z5775,Z1193,Z1193⟩,⟨(R u98 Z2170 98),(R Z6784 u77 77),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7460 u77 77),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z504,Z5066,Z504,Z504⟩,⟨(R Z1412 u89 89),Z6085,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R (R Z2343 u77 77) u101 101),Z6910,(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,⟨Z3328,Z7685,Z3328,Z3328⟩⟩,⟨⟨Z690,Z5253,Z690,Z690⟩,⟨(R u32 Z1582 32),(R (R (R Z6318 u37 37) u77 77) u101 101),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z7066,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,Z3553⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3872,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R (R Z1065 u17 17) u53 53),Z5583,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨Z2021,Z6713,Z2021,Z2021⟩,⟨Z2985,(R (R (R Z7299 u37 37) u77 77) u101 101),Z2985,Z2985⟩⟩,⟨⟨Z352,Z4926,Z352,Z352⟩,⟨(R u32 Z1219 32),Z5852,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2208,(R Z6830 u89 89),Z2208,Z2208⟩,⟨Z3181,(R Z7485 u77 77),Z3181,Z3181⟩⟩,⟨⟨Z542,Z5122,Z542,Z542⟩,⟨(R u96 Z1456 96),(R Z6126 u89 89),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2376 112),(R Z6939 u77 77),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3385,(R (R Z7719 u89 89) u116 116),Z3385,Z3385⟩⟩,⟨⟨Z742,Z5287,Z742,Z742⟩,⟨(R u96 Z1643 96),(R (R Z6418 u37 37) u101 101),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2647,Z7114,Z2647,Z2647⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3701,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u112 (R u96 Z819 96) 112),Z5353,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R Z6510 u89 89) u116 116),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨Z2787,(R (R Z7150 u37 37) u101 101),Z2787,Z2787⟩⟩,⟨⟨Z265,Z4751,Z265,Z265⟩,⟨(R u82 Z1126 82),Z5694,(R u82 Z1126 82),(R u82 Z1126 82)⟩,⟨(R u112 Z2065 112),Z6741,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3038,(R (R (R Z7371 u37 37) u101 101) u116 116),Z3038,Z3038⟩⟩,⟨⟨(R u65 Z434 65),Z4985,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1317,Z5968,Z1317,Z1317⟩,⟨Z2239,Z6865,Z2239,Z2239⟩,⟨Z3252,(R (R Z7610 u37 37) u101 101),Z3252,Z3252⟩⟩,⟨⟨Z588,Z5186,Z588,Z588⟩,⟨(R u32 Z1520 32),Z6206,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2432 112),(R (R Z7001 u37 37) u101 101),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3445,Z7791,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3764,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z969,Z5400,Z969,Z969⟩,⟨(R Z1817 u97 97),Z6595,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2837,(R Z7199 u77 77),Z2837,Z2837⟩⟩,⟨⟨(R Z298 u66 66),Z4819,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1167,Z5744,Z1167,Z1167⟩,⟨Z2121,Z6763,Z2121,Z2121⟩,⟨Z3077,(R Z7432 u77 77),Z3077,Z3077⟩⟩,⟨⟨(R Z481 u9 9),Z5041,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨Z1385,Z6034,Z1385,Z1385⟩,⟨(R u112 Z2280 112),Z6889,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7663 u37 37) u101 101),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z634,Z5229,Z634,Z634⟩,⟨(R u96 Z1560 96),Z6260,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2478 112),Z7044,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3505,(R Z7821 u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z173,Z3856,Z173,Z173⟩,⟨(R u82 Z1016 82),Z5540,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R (R Z1950 u34 34) u54 54),Z6642,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨Z2946,Z7262,Z2946,Z2946⟩⟩,⟨⟨Z334,Z4904,Z334,Z334⟩,⟨Z1197,Z5810,Z1197,Z1197⟩,⟨(R u98 Z2177 98),(R Z6789 u77 77),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3145,(R (R (R Z7465 u37 37) u77 77) u101 101),Z3145,Z3145⟩⟩,⟨⟨(R Z510 u66 66),Z5072,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u32 Z1425 32),Z6092,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R (R Z2347 u77 77) u101 101),Z6915,(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,⟨Z3337,(R (R Z7699 u89 89) u116 116),Z3337,Z3337⟩⟩,⟨⟨Z716,Z5259,Z716,Z716⟩,⟨(R u96 Z1602 96),(R (R Z6328 u77 77) u116 116),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u113 Z2613 113),(R (R (R Z7074 u37 37) u77 77) u101 101),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3560⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3876,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1071,Z5601,Z1071,Z1071⟩,⟨(R Z2026 u101 101),(R Z6720 u89 89),(R Z2026 u101 101),(R Z2026 u101 101)⟩,⟨(R Z2994 u114 114),(R Z7306 u77 77),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z357,Z4931,Z357,Z357⟩,⟨(R u96 Z1235 96),Z5864,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2218,(R Z6835 u89 89),Z2218,Z2218⟩,⟨Z3191,(R (R Z7570 u37 37) u101 101),Z3191,Z3191⟩⟩,⟨⟨Z546,Z5137,Z546,Z546⟩,⟨Z1474,Z6142,Z1474,Z1474⟩,⟨(R u112 Z2388 112),(R Z6960 u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3395,(R Z7728 u89 89),Z3395,Z3395⟩⟩,⟨⟨Z747,Z5293,Z747,Z747⟩,⟨(R u96 Z1647 96),(R Z6428 u116 116),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u118 (R u113 Z2714 113) 118),(R (R (R Z7120 u37 37) u89 89) u101 101),(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3647,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z769,Z5302,Z769,Z769⟩,⟨(R u96 Z1652 96),(R (R Z6464 u37 37) u101 101),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u118 Z2769 118),(R Z7126 u89 89),(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨(R Z218 u37 37),Z3882,(R Z218 u37 37),(R Z218 u37 37)⟩,⟨(R Z1091 u81 81),Z5658,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u48 Z2035 48),Z6727,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3005,Z7340,Z3005,Z3005⟩⟩,⟨⟨Z374,Z4940,Z374,Z374⟩,⟨(R u96 Z1244 96),Z5870,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2227,Z6849,Z2227,Z2227⟩,⟨Z3207,(R (R (R Z7580 u37 37) u89 89) u101 101),Z3207,Z3207⟩⟩,⟨⟨Z557,Z5145,Z557,Z557⟩,⟨Z1485,Z6158,Z1485,Z1485⟩,⟨(R u48 Z2404 48),(R (R Z6974 u37 37) u101 101),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3418,(R (R Z7772 u37 37) u101 101),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3710,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),Z5368,(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1789 u33 33) u51 51),(R Z6528 u89 89),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R (R Z2809 u51 51) u53 53),Z7157,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z277,Z4763,Z277,Z277⟩,⟨(R u82 Z1133 82),Z5706,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u112 Z2074 112),Z6748,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3045,(R Z7377 u116 116),Z3045,Z3045⟩⟩,⟨⟨Z470,Z4996,Z470,Z470⟩,⟨(R u82 Z1350 82),Z6002,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R u48 Z2249 48),(R Z6872 u116 116),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3257,(R (R (R Z7635 u37 37) u89 89) u101 101),Z3257,Z3257⟩⟩,⟨⟨Z612,Z5202,Z612,Z612⟩,⟨(R u32 Z1532 32),Z6222,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2437 112),(R (R Z7012 u37 37) u101 101),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3454,(R (R Z7800 u37 37) u101 101),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z154,Z3824,Z154,Z154⟩,⟨Z980,Z5417,Z980,Z980⟩,⟨Z1843,(R (R Z6614 u37 37) u101 101),Z1843,Z1843⟩,⟨(R Z2866 u54 54),(R (R Z7230 u37 37) u101 101),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z310,Z4843,Z310,Z310⟩,⟨Z1185,Z5750,Z1185,Z1185⟩,⟨(R Z2135 u97 97),Z6770,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R Z3104 u116 116),(R (R Z7441 u77 77) u89 89),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z489,Z5058,Z489,Z489⟩,⟨Z1405,Z6054,Z1405,Z1405⟩,⟨Z2295,(R Z6895 u116 116),Z2295,Z2295⟩,⟨Z3319,Z7670,Z3319,Z3319⟩⟩,⟨⟨(R Z644 u9 9),Z5236,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1575 32),Z6284,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2483 112),Z7055,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3522,(R Z7842 u116 116),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z184,Z3862,Z184,Z184⟩,⟨(R u82 Z1027 82),Z5565,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u118 (R u98 Z1969 98) 118),(R Z6668 u116 116),(R u118 (R u98 Z1969 98) 118),(R u118 (R u98 Z1969 98) 118)⟩,⟨Z2962,(R (R Z7270 u37 37) u101 101),Z2962,Z2962⟩⟩,⟨⟨Z342,Z4913,Z342,Z342⟩,⟨(R u32 Z1206 32),Z5826,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2189,(R Z6818 u89 89),Z2189,Z2189⟩,⟨Z3154,(R Z7471 u77 77),Z3154,Z3154⟩⟩,⟨⟨Z522,Z5107,Z522,Z522⟩,⟨(R u96 Z1440 96),Z6106,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2359 48),(R (R Z6924 u37 37) u101 101),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3355,(R (R (R (R Z7706 u37 37) u89 89) u101 101) u116 116),Z3355,Z3355⟩⟩,⟨⟨Z723,Z5265,Z723,Z723⟩,⟨(R u96 Z1607 96),(R Z6344 u77 77),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R Z2626 u116 116),Z7095,(R Z2626 u116 116),(R Z2626 u116 116)⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3654,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z775,Z5306,Z775,Z775⟩,⟨(R u96 Z1656 96),Z6484,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u118 Z2776 118),(R Z7139 u116 116),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R (R Z244 u77 77) u101 101),Z3886,(R (R Z244 u77 77) u101 101),(R (R Z244 u77 77) u101 101)⟩,⟨Z1103,Z5680,Z1103,Z1103⟩,⟨(R u48 Z2045 48),Z6731,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7347 u89 89) u116 116),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z379,Z4967,Z379,Z379⟩,⟨(R (R Z1275 u9 9) u17 17),Z5942,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2231,(R (R Z6856 u37 37) u101 101),Z2231,Z2231⟩,⟨Z3234,(R Z7599 u116 116),Z3234,Z3234⟩⟩,⟨⟨Z562,Z5170,Z562,Z562⟩,⟨Z1507,Z6168,Z1507,Z1507⟩,⟨(R u48 Z2409 48),Z6980,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3430,(R Z7776 u116 116),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3756,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z941,Z5381,Z941,Z941⟩,⟨Z1798,Z6574,Z1798,Z1798⟩,⟨Z2820,Z7167,Z2820,Z2820⟩⟩,⟨⟨Z287,Z4775,Z287,Z287⟩,⟨(R u118 (R u82 Z1140 82) 118),Z5724,(R u118 (R u82 Z1140 82) 118),(R u118 (R u82 Z1140 82) 118)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6755,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3049,Z7392,Z3049,Z3049⟩⟩,⟨⟨Z474,Z5001,Z474,Z474⟩,⟨Z1360,Z6014,Z1360,Z1360⟩,⟨(R u48 Z2260 48),Z6880,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3261,(R (R Z7652 u37 37) u101 101),Z3261,Z3261⟩⟩,⟨⟨Z617,Z5217,Z617,Z617⟩,⟨(R u96 Z1546 96),Z6230,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2471 48),(R Z7016 u116 116),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3463,(R (R (R Z7807 u37 37) u101 101) u116 116),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z159,Z3829,Z159,Z159⟩,⟨(R Z985 u81 81),Z5508,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u98 Z1848 98),(R (R Z6622 u37 37) u101 101),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u113 Z2921 113),(R (R (R Z7240 u37 37) u89 89) u101 101),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z322,Z4862,Z322,Z322⟩,⟨Z1190,Z5767,Z1190,Z1190⟩,⟨(R Z2162 u34 34),Z6776,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3115,(R (R Z7455 u77 77) u116 116),Z3115,Z3115⟩⟩,⟨⟨Z497,Z5062,Z497,Z497⟩,⟨(R Z1409 u89 89),Z6074,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2314,(R Z6906 u89 89),Z2314,Z2314⟩,⟨Z3325,(R Z7676 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z678,Z5250,Z678,Z678⟩,⟨(R u32 Z1579 32),(R Z6304 u77 77),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u113 Z2511 113),(R (R Z7060 u37 37) u101 101),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3531⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3869,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1044,Z5575,Z1044,Z1044⟩,⟨Z2009,Z6704,Z2009,Z2009⟩,⟨Z2979,(R Z7279 u116 116),Z2979,Z2979⟩⟩,⟨⟨Z349,Z4921,Z349,Z349⟩,⟨(R u32 Z1215 32),Z5837,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2203,(R Z6823 u116 116),Z2203,Z2203⟩,⟨Z3158,(R (R Z7478 u77 77) u116 116),Z3158,Z3158⟩⟩,⟨⟨(R Z538 u9 9),Z5114,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1450 96),Z6120,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2363 48),(R (R Z6935 u77 77) u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3375,(R (R (R Z7711 u37 37) u89 89) u101 101),Z3375,Z3375⟩⟩,⟨⟨Z739,Z5280,Z739,Z739⟩,⟨(R u32 Z1629 32),(R Z6406 u89 89),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u50 Z2642 50),(R (R Z7110 u37 37) u101 101),(R u50 Z2642 50),(R u50 Z2642 50)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3672,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u48 (R u32 Z796 32) 48),Z5312,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R (R Z6502 u37 37) u89 89) u101 101),(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u118 (R Z2783 u114 114) 118),(R (R Z7145 u37 37) u101 101),(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩⟩,⟨⟨Z261,Z4743,Z261,Z261⟩,⟨(R (R Z1121 u18 18) u54 54),Z5686,(R (R Z1121 u18 18) u54 54),(R (R Z1121 u18 18) u54 54)⟩,⟨(R u112 Z2058 112),(R Z6737 u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3033,(R Z7364 u116 116),Z3033,Z3033⟩⟩,⟨⟨Z403,Z4975,Z403,Z403⟩,⟨Z1307,Z5960,Z1307,Z1307⟩,⟨Z2236,(R (R Z6861 u37 37) u101 101),Z2236,Z2236⟩,⟨Z3249,(R (R (R Z7606 u37 37) u101 101) u116 116),Z3249,Z3249⟩⟩,⟨⟨Z567,Z5183,Z567,Z567⟩,⟨(R Z1516 u77 77),Z6200,(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨(R u112 Z2429 112),(R Z6989 u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3436,(R Z7784 u116 116),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3761,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z962 u17 17) u51 51),Z5396,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R Z1813 u97 97),Z6586,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2834,Z7186,Z2834,Z2834⟩⟩,⟨⟨(R Z294 u66 66),Z4783,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1160,Z5733,Z1160,Z1160⟩,⟨Z2113,Z6760,Z2113,Z2113⟩,⟨Z3054,(R (R (R Z7426 u37 37) u77 77) u101 101),Z3054,Z3054⟩⟩,⟨⟨Z478,Z5034,Z478,Z478⟩,⟨Z1375,Z6024,Z1375,Z1375⟩,⟨(R u112 Z2274 112),Z6884,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7659,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z628,Z5225,Z628,Z628⟩,⟨(R u96 Z1557 96),Z6248,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2475 112),(R Z7026 u116 116),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3500,(R (R Z7816 u37 37) u101 101),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z163,Z3852,Z163,Z163⟩,⟨Z999,Z5529,Z999,Z999⟩,⟨Z1924,(R Z6630 u116 116),Z1924,Z1924⟩,⟨(R u113 Z2933 113),(R (R Z7257 u37 37) u101 101),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z329,Z4888,Z329,Z329⟩,⟨Z1194,Z5778,Z1194,Z1194⟩,⟨(R u98 Z2171 98),(R (R (R Z6785 u37 37) u77 77) u101 101),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3138,(R (R (R Z7461 u37 37) u77 77) u101 101),Z3138,Z3138⟩⟩,⟨⟨(R Z506 u66 66),Z5067,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u32 Z1418 32),Z6086,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2344 u77 77),(R Z6911 u116 116),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3331,Z7687,Z3331,Z3331⟩⟩,⟨⟨Z694,Z5254,Z694,Z694⟩,⟨(R u96 Z1599 96),(R (R (R Z6320 u37 37) u77 77) u101 101),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u50 (R u49 Z2524 49) 50),Z7067,(R u50 (R u49 Z2524 49) 50),(R u50 (R u49 Z2524 49) 50)⟩,Z3555⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3873,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R (R Z1067 u17 17) u53 53),Z5586,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨Z2022,Z6715,Z2022,Z2022⟩,⟨Z2988,(R (R Z7301 u77 77) u116 116),Z2988,Z2988⟩⟩,⟨⟨Z353,Z4927,Z353,Z353⟩,⟨(R u32 Z1221 32),Z5859,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2209,(R (R (R Z6831 u37 37) u89 89) u101 101),Z2209,Z2209⟩,⟨(R Z3182 u54 54),(R Z7486 u77 77),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z543,Z5126,Z543,Z543⟩,⟨(R u96 Z1457 96),Z6134,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2385 112),(R (R Z6940 u77 77) u116 116),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3388,(R (R Z7721 u89 89) u116 116),Z3388,Z3388⟩⟩,⟨⟨Z744,Z5288,Z744,Z744⟩,⟨(R u96 Z1644 96),(R (R Z6420 u37 37) u101 101),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2648,Z7116,Z2648,Z2648⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3703,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u112 (R u96 Z822 96) 112),Z5356,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1765,(R (R Z6512 u89 89) u116 116),Z1765,Z1765⟩,⟨Z2795,(R (R Z7151 u37 37) u101 101),Z2795,Z2795⟩⟩,⟨⟨Z267,Z4754,Z267,Z267⟩,⟨(R u82 Z1127 82),Z5695,(R u82 Z1127 82),(R u82 Z1127 82)⟩,⟨(R u112 Z2067 112),(R Z6742 u116 116),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3041,(R (R Z7373 u37 37) u101 101),Z3041,Z3041⟩⟩,⟨⟨(R u65 Z441 65),Z4986,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1330,Z5978,Z1330,Z1330⟩,⟨Z2240,Z6866,Z2240,Z2240⟩,⟨Z3253,(R (R Z7611 u37 37) u101 101),Z3253,Z3253⟩⟩,⟨⟨Z590,Z5189,Z590,Z590⟩,⟨(R u32 Z1521 32),Z6208,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2433 112),(R Z7003 u116 116),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3446,Z7794,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z139,Z3780,Z139,Z139⟩,⟨Z970,Z5402,Z970,Z970⟩,⟨Z1818,(R (R Z6602 u37 37) u101 101),Z1818,Z1818⟩,⟨Z2838,(R Z7200 u77 77),Z2838,Z2838⟩⟩,⟨⟨(R Z299 u66 66),Z4822,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1173,Z5745,Z1173,Z1173⟩,⟨(R Z2130 u97 97),(R Z6764 u77 77),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3078,(R (R Z7435 u77 77) u89 89),Z3078,Z3078⟩⟩,⟨⟨(R Z483 u9 9),Z5043,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1394,Z6036,Z1394,Z1394⟩,⟨(R u112 Z2281 112),(R Z6890 u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7664 u37 37) u101 101),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z638,Z5230,Z638,Z638⟩,⟨(R u96 Z1561 96),(R (R Z6262 u37 37) u101 101),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2479 112),(R (R Z7045 u37 37) u101 101),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3506,Z7827,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z174,Z3858,Z174,Z174⟩,⟨(R u82 Z1017 82),Z5541,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨(R u118 (R u98 Z1962 98) 118),Z6646,(R u118 (R u98 Z1962 98) 118),(R u118 (R u98 Z1962 98) 118)⟩,⟨(R u50 Z2957 50),(R (R Z7265 u37 37) u101 101),(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z335,Z4907,Z335,Z335⟩,⟨Z1198,Z5813,Z1198,Z1198⟩,⟨(R u98 Z2179 98),(R Z6790 u77 77),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3146,(R (R (R Z7466 u37 37) u77 77) u101 101),Z3146,Z3146⟩⟩,⟨⟨(R Z511 u66 66),Z5087,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u32 Z1426 32),Z6094,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2349 48),Z6916,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3339,(R Z7701 u89 89),Z3339,Z3339⟩⟩,⟨⟨(R Z718 u77 77),Z5260,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨(R u96 Z1603 96),(R Z6334 u77 77),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u113 Z2614 113),(R Z7075 u77 77),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3561⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3878,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1076,Z5603,Z1076,Z1076⟩,⟨(R Z2027 u101 101),Z6722,(R Z2027 u101 101),(R Z2027 u101 101)⟩,⟨(R Z2996 u114 114),(R (R Z7324 u37 37) u101 101),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z359,Z4932,Z359,Z359⟩,⟨(R u96 Z1236 96),Z5865,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2219,(R Z6836 u89 89),Z2219,Z2219⟩,⟨(R u118 Z3192 118),(R Z7572 u116 116),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z547,Z5139,Z547,Z547⟩,⟨Z1476,(R Z6146 u116 116),Z1476,Z1476⟩,⟨(R u112 Z2389 112),(R (R Z6963 u37 37) u101 101),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3397,(R Z7730 u89 89),Z3397,Z3397⟩⟩,⟨⟨Z748,Z5297,Z748,Z748⟩,⟨(R u96 Z1648 96),Z6434,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2718 113),(R Z7121 u89 89),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3620⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29547 ok29547)
