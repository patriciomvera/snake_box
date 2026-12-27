import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s16145 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9372081028500401651824) (lf 90117) (lf 90117)) (lf 12416524441) (lf 729121) (lf 3342691)) (node (node (lf 30238650343447) (lf 13154656324) (lf 30238650343447) (lf 30238650343447)) (lf 1564833) (lf 139104933028021) (lf 981884780365135907)) (node (node (lf 29140078370853) (lf 15570108430) (lf 29140078370853) (lf 29140078370853)) (lf 1712209) (lf 1056881) (lf 7896026204447548293148)) (node (node (lf 11879653521) (lf 11946262578) (lf 11879653521) (lf 11879653521)) (lf 5973286937) (lf 3506473) (lf 8855247897879028072492))) (node (node (node (lf 13490266265) (lf 1157559254048997388) (lf 13490266265) (lf 13490266265)) (lf 1548349) (lf 9445732885817342951584) (lf 3309941)) (node (node (lf 32437673615371) (lf 2105454) (lf 32437673615371) (lf 32437673615371)) (lf 1613893) (lf 136905775308983) (lf 1144046255204073507)) (node (node (lf 26940786663461) (lf 573462) (lf 26940786663461) (lf 26940786663461)) (lf 16174948557) (lf 3449251) (lf 6862999530218191224862)) (node (node (lf 11363464596172608782372) (lf 901190) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 12765696389844770185242) (lf 3359035) (lf 9371864822732938641460))) (node (node (node (lf 112711552868493) (lf 141302814277654) (lf 112711552868493) (lf 112711552868493)) (lf 16980091061) (lf 136355079848104) (lf 3416479)) (node (node (lf 10537361549) (lf 76974001405964) (lf 10537361549) (lf 10537361549)) (lf 1646665) (lf 136905641238745) (lf 5829873772398985314328)) (node (node (lf 1417261) (lf 127553684439066) (lf 1417261) (lf 1417261)) (lf 64327672045651) (lf 3424537) (lf 8043681222930297585694)) (node (lf 31339772796967) (lf 14832853149) (lf 3211591) (lf 8855364999165921312826))) (node (node (node (lf 1187857) (lf 1318950) (lf 1187857) (lf 1187857)) (lf 12819325087) (lf 62129856946281) (lf 1134992876326117404)) (node (node (lf 999903581619609754) (lf 11006148622) (lf 999903581619609754) (lf 999903581619609754)) (lf 990906280989720716) (lf 140754468896988) (lf 6641539521041959993372)) (node (node (lf 12752126127) (lf 11945787430) (lf 12752126127) (lf 12752126127)) (lf 65426781003799) (lf 3440927) (lf 9150422822457658785832)) (node (lf 3825655849) (lf 14967070927) (lf 3424599) (lf 9371900864724097204300)))) (node (node (node (node (lf 4630618117) (lf 10805583994) (lf 4630618117) (lf 4630618117)) (lf 33539064487963) (lf 1827025) (lf 3244397)) (node (node (lf 1252047979033067543) (lf 2105414) (lf 1252047979033067543) (lf 1252047979033067543)) (lf 1548449) (lf 136355885252788) (lf 981896874993221667)) (node (node (lf 10773132748219717271556) (lf 999438) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 5436465169) (lf 2105585) (lf 9297996768450533867548)) (node (node (lf 32439284441139) (lf 11946377266) (lf 32439284441139) (lf 32439284441139)) (lf 16711885015) (lf 3408175) (lf 8043618180232095678508))) (node (node (node (lf 1812062219) (lf 141299189956622) (lf 1812062219) (lf 1812062219)) (lf 8389107771) (lf 66528037642281) (lf 3424633)) (node (node (lf 10404369013426366930954) (lf 141301337931858) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 11953868501719538221060) (lf 1144050661371592886) (lf 6862900443329807499280)) (node (node (lf 10920940896786848227364) (lf 901142) (lf 10920940896786848227364) (lf 10920940896786848227364)) (lf 16174948497) (lf 3457291) (lf 8043600158137004769310)) (node (node (lf 134702591025331) (lf 127557442535506) (lf 134702591025331) (lf 134702591025331)) (lf 999920078253867162) (lf 3408193) (lf 9371864823832450269238))) (node (node (node (lf 112161729937549) (lf 84671052955674) (lf 112161729937549) (lf 112161729937549)) (lf 1564735) (lf 62129722466349) (lf 3359103)) (node (node (lf 17044242358287) (lf 107761535320076) (lf 17044242358287) (lf 17044242358287)) (lf 12101532535098593321030) (lf 69827377979483) (lf 6862900447727854010392)) (node (node (lf 11068532865974057410596) (lf 135250265948186) (lf 11068532865974057410596) (lf 11068532865974057410596)) (lf 14564368595) (lf 3195163) (lf 8043744273325080887326)) (node (lf 65424633258007) (lf 14832738461) (lf 3375433) (lf 9371909862027747311674))) (node (node (node (lf 14026940557) (lf 141302814277670) (lf 14026940557) (lf 14026940557)) (lf 17114325175) (lf 132506789224625) (lf 1080950779503992862)) (node (node (lf 270367) (lf 8187592718) (lf 270367) (lf 270367)) (lf 990906280989720716) (lf 1153060609204125884) (lf 7526983236581629083676)) (node (node (lf 7583703087) (lf 14093533222) (lf 7583703087) (lf 7583703087)) (lf 1108007568621101266) (lf 3178789) (lf 9372026945722454507560)) (node (lf 3825639449) (lf 17114587351) (lf 3375457) (lf 8855419053356566134862)))) (node (node (node (node (lf 1384593) (lf 801729253753634828) (lf 1384593) (lf 1384593)) (lf 11584834534455804051482) (lf 1810641) (lf 3375473)) (node (node (lf 10330573028833030774806) (lf 17247879238) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 2105529) (lf 69827109511255) (lf 1080977167783411747)) (node (node (lf 98967590600869) (lf 1044919782924828694) (lf 98967590600869) (lf 98967590600869)) (lf 7583965257) (lf 3219847) (lf 9371927859933582409756)) (node (node (lf 102816619602099) (lf 13154222148) (lf 102816619602099) (lf 102816619602099)) (lf 14564368537) (lf 3162419) (lf 9372062976718496792620))) (node (node (node (lf 42332338626565) (lf 141302814277646) (lf 42332338626565) (lf 42332338626565)) (lf 4094009373) (lf 1621361843598065704) (lf 3539321)) (node (node (lf 981886983952629915) (lf 141303619682412) (lf 981886983952629915) (lf 981886983952629915)) (lf 13691846853) (lf 66528440393833) (lf 7895963147455695224848)) (node (node (lf 15637749925) (lf 738675003834531866) (lf 15637749925) (lf 15637749925)) (lf 1522266157712302146) (lf 3440913) (lf 7600896314765679738910)) (node (node (lf 134702322573477) (lf 15570157672) (lf 134702322573477) (lf 134702322573477)) (lf 6241869853) (lf 3522881) (lf 9371909859828724056118))) (node (node (node (lf 25840603766799) (lf 1157559254988521498) (lf 25840603766799) (lf 25840603766799)) (lf 8523341883) (lf 1639378441399271468) (lf 3506559)) (node (node (lf 52231030431771) (lf 9396142092) (lf 52231030431771) (lf 52231030431771)) (lf 15638077641) (lf 1702429936701104218) (lf 7527091320773662916632)) (node (node (lf 11611185293) (lf 90168141070372) (lf 11611185293) (lf 11611185293)) (lf 14295916741) (lf 3375389) (lf 9371927861033094037534)) (node (lf 135802102669491) (lf 6376087631) (lf 3457357) (lf 9371927876426256826426))) (node (node (node (lf 14295474329) (lf 97867339972658) (lf 14295474329) (lf 14295474329)) (lf 9371806279240076607646) (lf 68727597867093) (lf 981879282806915107)) (node (node (lf 1319071) (lf 1044942872669356046) (lf 1319071) (lf 1319071)) (lf 61028197523471) (lf 115457138711701987074490430) (lf 8855148809891132719132)) (node (node (lf 7583703081) (lf 16375513126) (lf 7583703081) (lf 7583703081)) (lf 5973401685) (lf 3326245) (lf 6715425585324827770924)) (node (lf 8120639513) (lf 17114587295) (lf 3490145) (lf 9372026969911710318676)))) (node (node (node (node (lf 1646761) (lf 945844441829752844) (lf 1646761) (lf 1646761)) (lf 12819325107) (lf 2105561) (lf 3506545)) (node (node (lf 1269787) (lf 17248698450) (lf 1269787) (lf 1269787)) (lf 9445588753034933305504) (lf 1684412239320891446) (lf 1117012562409111587)) (node (node (lf 1324083581899038754) (lf 311318) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 14027448521) (lf 3326211) (lf 8043537107742221467678)) (node (node (lf 12483723443) (lf 13154336836) (lf 12483723443) (lf 12483723443)) (lf 1794139) (lf 3326259) (lf 9371873826633658515502))) (node (node (node (lf 42333143932933) (lf 10805526542) (lf 42333143932933) (lf 42333143932933)) (lf 12685107373) (lf 136904835670185) (lf 3277179)) (node (node (lf 10478020867438799962124) (lf 135250735743094) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 12027664488512367419458) (lf 113643749955257345633878072) (lf 8043618164838932889616)) (node (node (lf 1433773) (lf 97866870046746) (lf 1433773) (lf 1433773)) (lf 14631469267) (lf 3277079) (lf 8855274911780210950174)) (node (node (lf 12685058213) (lf 16375513198) (lf 12685058213) (lf 12685058213)) (lf 8389369885) (lf 3260741) (lf 8043681238323460374586))) (node (node (node (lf 43432789794827) (lf 97867339808806) (lf 43432789794827) (lf 43432789794827)) (lf 8523341871) (lf 69826438094895) (lf 927820693310300176)) (node (node (lf 86441664369572614550798358) (lf 180238) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 59929625468997) (lf 68727732084845) (lf 9371864807339775852568)) (node (node (lf 61026049777679) (lf 127554355527716) (lf 61026049777679) (lf 61026049777679)) (lf 1761367) (lf 3490077) (lf 9371765736944066543656)) (node (lf 1107989974287311026) (lf 8523604047) (lf 3277139) (lf 9372026963314640552008))) (node (node (node (lf 14228357272) (lf 1157552659529269298) (lf 14228357272) (lf 14228357272)) (lf 96718788214909369626001440) (lf 1675407239156768820) (lf 981880382318559267)) (node (node (lf 303139) (lf 127550328717326) (lf 303139) (lf 303139)) (lf 1704143) (lf 2105473) (lf 6641602571436743295004)) (node (node (lf 16174686383) (lf 8560172053591711318066) (lf 16174686383) (lf 16174686383)) (lf 5973385289) (lf 3326247) (lf 7600869300864496861228)) (node (lf 16711622839) (lf 761945) (lf 3195235) (lf 9372081014206750490710))))) (node (node (node (node (node (lf 286731) (lf 9372081032898448162936) (lf 286731) (lf 286731)) (lf 16711622825) (lf 106390194915959185433296928) (lf 3178857)) (node (node (lf 47830836387863) (lf 13154394180) (lf 47830836387863) (lf 47830836387863)) (lf 2105535) (lf 136905641074869) (lf 1144014369366499382)) (node (node (lf 29139809902597) (lf 884750) (lf 29139809902597) (lf 29139809902597)) (lf 5436465229) (lf 2105599) (lf 9371765730346996776988)) (node (node (lf 16174686377) (lf 11946278962) (lf 16174686377) (lf 16174686377)) (lf 8120901657) (lf 3522857) (lf 9150395803058917769260))) (node (node (node (lf 109962438312080) (lf 90170758299662) (lf 109962438312080) (lf 109962438312080)) (lf 4094124085) (lf 23757078562) (lf 3252619)) (node (node (lf 50029859659787) (lf 17248993398) (lf 50029859659787) (lf 50029859659787)) (lf 46734412161093) (lf 140204310192311) (lf 7895891089861657165840)) (node (node (lf 57727112241189) (lf 14093533206) (lf 57727112241189) (lf 57727112241189)) (lf 14027432081) (lf 3482023) (lf 8043591150937750011934)) (node (node (lf 11363716799950966136868) (lf 16375513158) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 121510733439131) (lf 3391803) (lf 9372026952319524274228))) (node (node (node (lf 112711552966797) (lf 17247862806) (lf 112711552966797) (lf 112711552966797)) (lf 12684992669) (lf 1117024664621220008) (lf 3473789)) (node (node (lf 14832345229) (lf 9395552268) (lf 14832345229) (lf 14832345229)) (lf 44535120453701) (lf 9445854497302812229816) (lf 6862891440528599253016)) (node (node (lf 59926672416805) (lf 10335649818) (lf 59926672416805) (lf 59926672416805)) (lf 64327135158341) (lf 3473689) (lf 8043699237328807100446)) (node (lf 34638307680295) (lf 16980353237) (lf 3260743) (lf 8043735281518988918842))) (node (node (node (lf 82209907429036952849072140) (lf 1056806) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 17114325179) (lf 111225898279995991998988336) (lf 783713199668355102)) (node (node (lf 999903581619609754) (lf 945846087204503566) (lf 999903581619609754) (lf 999903581619609754)) (lf 114362968211596) (lf 140754468896956) (lf 6715326497336932417564)) (node (node (lf 1450033) (lf 13153894438) (lf 1450033) (lf 1450033)) (lf 65426780905495) (lf 3473695) (lf 9371846801737359360040)) (node (lf 3825655833) (lf 17114587355) (lf 3359067) (lf 9372026965513663807564)))) (node (node (node (node (lf 4630814725) (lf 88520081391628) (lf 4630814725) (lf 4630814725)) (lf 67624059232307) (lf 2105567) (lf 3211631)) (node (node (lf 1252047979033116695) (lf 141302814277702) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 2105533) (lf 138554908508340) (lf 1080976068271767587)) (node (node (lf 10773132750418740527108) (lf 115456103563278) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 5436448841) (lf 3162371) (lf 9371783744745506291740)) (node (node (lf 1378131176279400482) (lf 13153910852) (lf 1378131176279400482) (lf 1378131176279400482)) (lf 14564384921) (lf 3440943) (lf 9371864818334892130348))) (node (node (node (lf 1197971795471335435) (lf 17247551502) (lf 1197971795471335435) (lf 1197971795471335435)) (lf 4094074925) (lf 62129453998121) (lf 3449251)) (node (node (lf 10404369013426501148682) (lf 141302814310504) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 11953868503918561476612) (lf 136356019486902) (lf 7526983229984559317008)) (node (node (lf 11879653541) (lf 16375513110) (lf 11879653541) (lf 11879653541)) (lf 1728595) (lf 3211535) (lf 9371765731446508404766)) (node (node (lf 103915996995749) (lf 14093746258) (lf 103915996995749) (lf 103915996995749)) (lf 122060556427418) (lf 3440961) (lf 9371873831031705026614))) (node (node (node (lf 918828892453732493) (lf 10805788698) (lf 918828892453732493) (lf 918828892453732493)) (lf 4228341815) (lf 68726792233005) (lf 3383707)) (node (node (lf 34636696870935) (lf 882782500161093644) (lf 34636696870935) (lf 34636696870935)) (lf 12101532535098593321028) (lf 69827377979451) (lf 7895918115857467949080)) (node (node (lf 11879686309) (lf 10335764506) (lf 11879686309) (lf 11879686309)) (lf 134705007206611) (lf 3277083) (lf 8855419026968287068190)) (node (lf 65424633159703) (lf 16980353181) (lf 3408201) (lf 8855419042361449857082))) (node (node (node (lf 114910844559501) (lf 17247862822) (lf 114910844559501) (lf 114910844559501)) (lf 12819226783) (lf 140753663295664) (lf 1144001175226703902)) (node (node (lf 270365) (lf 11945787406) (lf 270365) (lf 270365)) (lf 44535523106831) (lf 69827243729007) (lf 7822131141761518780444)) (node (node (lf 3288702993) (lf 15570108454) (lf 3288702993) (lf 3288702993)) (lf 122060287959250) (lf 3195173) (lf 9372062974519473537064)) (node (lf 8120639541) (lf 14967038111) (lf 3408225) (lf 9298239990318203011150)))) (node (node (node (node (lf 1646737) (lf 882782501436162060) (lf 1646737) (lf 1646737)) (lf 94905178124558541550665754) (lf 2105565) (lf 3441009)) (node (node (lf 1261056277933719577) (lf 141303753916486) (lf 1261056277933719577) (lf 1261056277933719577)) (lf 1450145) (lf 69827109511223) (lf 1144027563506122787)) (node (node (lf 11544101029) (lf 84669643309078) (lf 11544101029) (lf 11544101029)) (lf 5436416017) (lf 3260675) (lf 9372026939125384740892)) (node (node (lf 102266796671155) (lf 13154238532) (lf 102266796671155) (lf 102266796671155)) (lf 16711885001) (lf 3195187) (lf 9372080991117006307372))) (node (node (node (lf 24740957921293) (lf 17247879182) (lf 24740957921293) (lf 24740957921293)) (lf 8389107757) (lf 136905372803273) (lf 3187075)) (node (node (lf 119859250954395) (lf 10805526636) (lf 119859250954395) (lf 119859250954395)) (lf 14228717765) (lf 113643749955258445950943320) (lf 6641602564839673528336)) (node (node (lf 15637815465) (lf 90170288537626) (lf 15637815465) (lf 15637815465)) (lf 1522266157846519874) (lf 3457297) (lf 7822257243650597011486)) (node (node (lf 16443154611) (lf 134155988795496) (lf 16443154611) (lf 16443154611)) (lf 6241820701) (lf 3547567) (lf 9372026953419035902006))) (node (node (node (lf 43432789811215) (lf 90170758578212) (lf 43432789811215) (lf 43432789811215)) (lf 4228309023) (lf 69826572574799) (lf 3539327)) (node (node (lf 34636696838159) (lf 134149814779916) (lf 34636696838159) (lf 34636696838159)) (lf 1044953874766045380) (lf 1702429936701104186) (lf 9371765728147973521432)) (node (node (lf 12684992653) (lf 97867541135396) (lf 12684992653) (lf 12684992653)) (lf 16443416787) (lf 3391773) (lf 9372026940224896368670)) (node (lf 135802505322675) (lf 8523604059) (lf 3490127) (lf 9150666026733141884986))) (node (node (node (lf 14295670937) (lf 11946696754) (lf 14295670937) (lf 14295670937)) (lf 516153) (lf 68727597867061) (lf 1080958476085461027)) (node (node (lf 1319069) (lf 107759387836430) (lf 1319069) (lf 1319069)) (lf 100949364644900102929432590) (lf 140204310257855) (lf 9150296715071022415900)) (node (node (lf 7583703057) (lf 16509747238) (lf 7583703057) (lf 7583703057)) (lf 5973401673) (lf 3211559) (lf 6862999537914772619308)) (node (lf 12416639157) (lf 778333) (lf 3514795) (lf 9298140915524447191126)))) (node (node (node (node (lf 11342651537) (lf 1157540562351046668) (lf 11342651537) (lf 11342651537)) (lf 12819325083) (lf 1777825) (lf 3539313)) (node (node (lf 32437673631771) (lf 17248878696) (lf 32437673631771) (lf 32437673631771)) (lf 565315) (lf 1684415537855774774) (lf 1135026961187029027)) (node (node (lf 1324087979945549858) (lf 11945787414) (lf 1324087979945549858) (lf 1324087979945549858)) (lf 16174948559) (lf 3350935) (lf 6641602572536254922782)) (node (node (lf 12483739827) (lf 14093533254) (lf 12483739827) (lf 12483739827)) (lf 67626072694811) (lf 3391797) (lf 9372080992216517935150))) (node (node (node (lf 42334217805837) (lf 17247977486) (lf 42334217805837) (lf 42334217805837)) (lf 12685107357) (lf 136355549880520) (lf 3309947)) (node (node (lf 10478164998020239958042) (lf 9395355660) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 1468216364308684866) (lf 136905775554793) (lf 9371864802941729341456)) (node (node (lf 1532077) (lf 107762474844186) (lf 1532077) (lf 1532077)) (lf 14631485651) (lf 3293463) (lf 9150422816960100646942)) (node (node (lf 16443154597) (lf 999534) (lf 16443154597) (lf 16443154597)) (lf 14832853205) (lf 3293509) (lf 8855337977568157040698))) (node (node (node (lf 43433863536651) (lf 10805100582) (lf 43433863536651) (lf 43433863536651)) (lf 8523341855) (lf 1648386740367253582) (lf 981863889644052496)) (node (node (lf 86441664369572614550798350) (lf 84664945688590) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 59928551661581) (lf 114852675792889672658288700) (lf 9372026936926361485336)) (node (node (lf 11142112670088899641358) (lf 11006754852) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 65426915254355) (lf 3522845) (lf 7379535391378320605224)) (node (lf 135252682408119) (lf 6375989279) (lf 3293523) (lf 9372062992111659581512))) (node (node (node (lf 116560313417880) (lf 141299190431794) (lf 116560313417880) (lf 116560313417880)) (lf 1564861) (lf 1675405039931916340) (lf 1080959575597105187)) (node (node (lf 319523) (lf 7248330766) (lf 319523) (lf 319523)) (lf 14899871951) (lf 1056895) (lf 7600842270470639566876)) (node (node (lf 11879686313) (lf 11945951282) (lf 11879686313) (lf 11879686313)) (lf 8120901717) (lf 3408169) (lf 7822230229749414133804)) (node (lf 12416622761) (lf 761937) (lf 3228003) (lf 9372026973210245202010))))) (node (node (node (node (node (lf 1161964990027087876) (lf 141302814277665) (lf 1161964990027087876) (lf 1161964990027087876)) (lf 16711622809) (lf 1827037) (lf 3211625)) (node (node (lf 47832447049751) (lf 1157552660737228868) (lf 47832447049751) (lf 47832447049751)) (lf 1548473) (lf 138555110105300) (lf 981886979388424227)) (node (node (lf 10773132750418941878306) (lf 901134) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 5436465225) (lf 2105597) (lf 8043618171436002656284)) (node (node (lf 16174686353) (lf 134152364916786) (lf 16174686353) (lf 16174686353)) (lf 14564384981) (lf 3391789) (lf 9371756731943835041836))) (node (node (node (lf 1006739467) (lf 8657354766) (lf 1006739467) (lf 1006739467)) (lf 4094124077) (lf 1908841) (lf 3277175)) (node (node (lf 50031738740763) (lf 1319034) (lf 50031738740763) (lf 50031738740763)) (lf 46734143692805) (lf 139654621749462) (lf 5829873768000938803216)) (node (node (lf 10920724719606218145828) (lf 15570108438) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 16174948553) (lf 3514795) (lf 6863008537417445982238)) (node (node (lf 101716973740197) (lf 16509747270) (lf 101716973740197) (lf 101716973740197)) (lf 122610245066907) (lf 3350935) (lf 8043618185729653817398))) (node (node (node (lf 94568470151309) (lf 10805526550) (lf 94568470151309) (lf 94568470151309)) (lf 16980091053) (lf 68727060930637) (lf 3506557)) (node (node (lf 8117414157133615939724) (lf 76973196230668) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 48933166964805) (lf 9445854497302006923448) (lf 7895909108658213191704)) (node (node (lf 59926403915789) (lf 10335666202) (lf 59926403915789) (lf 59926403915789)) (lf 12544200349672429731908) (lf 3490073) (lf 9371864810638310735902)) (node (lf 30239992635415) (lf 14832803997) (lf 3293511) (lf 8043744288718243676218))) (node (node (node (lf 10035389090458612408332) (lf 2105382) (lf 10035389090458612408332) (lf 10035389090458612408332)) (lf 12819292335) (lf 111225898279995991730552880) (lf 927828389891694622)) (node (node (lf 122058542678175) (lf 311310) (lf 122058542678175) (lf 122058542678175)) (lf 120960239378572) (lf 1153060609204125884) (lf 6862900449926877265948)) (node (node (lf 3288719401) (lf 573478) (lf 3288719401) (lf 3288719401)) (lf 103367511432038939215052822) (lf 3490079) (lf 9371864816135868874792)) (node (lf 8120639543) (lf 14967070879) (lf 3391835) (lf 9372062994310682837068)))) (node (node (node (node (lf 1170973288927690757) (lf 738678858970333196) (lf 1170973288927690757) (lf 1170973288927690757)) (lf 67624193450035) (lf 1826977) (lf 3244399)) (node (node (lf 1253401) (lf 10805411910) (lf 1253401) (lf 1253401)) (lf 1515697) (lf 1135043461982617780) (lf 1135019264605519907)) (node (node (lf 99517413531813) (lf 127550597431310) (lf 99517413531813) (lf 99517413531813)) (lf 7583965261) (lf 3187075) (lf 9371864809538799108124)) (node (node (lf 1378133375302656034) (lf 115461874925636) (lf 1378133375302656034) (lf 1378133375302656034)) (lf 14564368585) (lf 3457327) (lf 9298140892434703007788))) (node (node (node (lf 1155085) (lf 1318926) (lf 1155085) (lf 1155085)) (lf 4094074909) (lf 66527500509225) (lf 3473785)) (node (node (lf 102265185861787) (lf 1157559260223012968) (lf 102265185861787) (lf 102265185861787)) (lf 117111747322053) (lf 139654554370230) (lf 7895918111459421437968)) (node (node (lf 128104984289445) (lf 16509747222) (lf 128104984289445) (lf 128104984289445)) (lf 50033618231379) (lf 3244303) (lf 7379535385880762466334)) (node (node (lf 12685058227) (lf 14093762642) (lf 12685058227) (lf 12685058227)) (lf 1810525) (lf 3473729) (lf 9371900852629469298742))) (node (node (node (lf 112161730035853) (lf 17248239642) (lf 112161730035853) (lf 112161730035853)) (lf 4228341807) (lf 1639378441600868396) (lf 3408255)) (node (node (lf 52228882915351) (lf 9395814412) (lf 52228882915351) (lf 52228882915351)) (lf 128107132035269) (lf 68727731871803) (lf 8043492068447412797464)) (node (node (lf 11879686285) (lf 11006165028) (lf 11879686285) (lf 11879686285)) (lf 14832804051) (lf 3293467) (lf 9150566932148176764958)) (node (lf 93694038668630720082395158) (lf 1826911) (lf 3457353) (lf 9150566947541339553850))) (node (node (node (lf 936845490254913676) (lf 17247879206) (lf 936845490254913676) (lf 936845490254913676)) (lf 17114325167) (lf 1153054011328954544) (lf 981877083783626787)) (node (node (lf 270361) (lf 107756837699598) (lf 270361) (lf 270361)) (lf 61029271330887) (lf 69826975227999) (lf 7895918118056491204636)) (node (node (lf 7583703085) (lf 884774) (lf 7583703085) (lf 7583703085)) (lf 135254830153943) (lf 3227941) (lf 9372080988917983051816)) (node (lf 3825541145) (lf 17114587343) (lf 3440993) (lf 9372026966613175435342)))) (node (node (node (node (lf 1384601) (lf 88520081850380) (lf 1384601) (lf 1384601)) (lf 12685107379) (lf 1810593) (lf 3457393)) (node (node (lf 1515673) (lf 17247977542) (lf 1515673) (lf 1515673)) (lf 2105521) (lf 66528440148023) (lf 981902372551442467)) (node (node (lf 12080971941) (lf 90162503909398) (lf 12080971941) (lf 12080971941)) (lf 7583965201) (lf 3293443) (lf 9372080982320913285148)) (node (node (lf 102266796671155) (lf 134153572876356) (lf 102266796671155) (lf 102266796671155)) (lf 14564270233) (lf 3277107) (lf 9371765740242601426990))) (node (node (node (lf 42333143965709) (lf 141303619682318) (lf 42333143965709) (lf 42333143965709)) (lf 8389107741) (lf 136905372803241) (lf 3219847)) (node (node (lf 119859250970779) (lf 141303753916526) (lf 119859250970779) (lf 119859250970779)) (lf 14228750533) (lf 113643749955258445950812216) (lf 7896026197850478526480)) (node (node (lf 1044936280432255140) (lf 738675008666370074) (lf 1044936280432255140) (lf 1044936280432255140)) (lf 120410953392339) (lf 3490065) (lf 7896044219945569435678)) (node (node (lf 12416622757) (lf 15570255976) (lf 12416622757) (lf 12416622757)) (lf 8389369933) (lf 3178821) (lf 9372062982216054931510))) (node (node (node (lf 43433863553039) (lf 11007172644) (lf 43433863553039) (lf 43433863553039)) (lf 8523341879) (lf 69826572574767) (lf 711647908310794256)) (node (node (lf 52228882882575) (lf 945832894944395276) (lf 52228882882575) (lf 52228882882575)) (lf 1679437) (lf 1702428837122097210) (lf 8043618169236979400728)) (node (node (lf 846773498580074636) (lf 107763145932836) (lf 846773498580074636) (lf 846773498580074636)) (lf 16443416773) (lf 3440925) (lf 9372080983420424912926)) (node (lf 104465954169010) (lf 6376054863) (lf 3162451) (lf 9371864833728054919240))) (node (node (node (lf 14295670941) (lf 17248436274) (lf 14295670941) (lf 14295670941)) (lf 499761) (lf 68727329169461) (lf 1135001672419213347)) (node (node (lf 1319065) (lf 107759522054158) (lf 1319065) (lf 1319065)) (lf 14899871951) (lf 1153061708849987774) (lf 9297870667660967264284)) (node (node (lf 11879702701) (lf 999462) (lf 11879702701) (lf 11879702701)) (lf 8120901719) (lf 3260711) (lf 7379508371979579588652)) (node (lf 12416639145) (lf 778329) (lf 3539297) (lf 9371927891819419615318)))) (node (node (node (node (lf 13490135185) (lf 1044923633632083980) (lf 13490135185) (lf 13490135185)) (lf 12550824091) (lf 2105553) (lf 3178869)) (node (node (lf 50029859676187) (lf 1319020) (lf 50029859676187) (lf 50029859676187)) (lf 581699) (lf 140204444672215) (lf 1144034160575987747)) (node (node (lf 1324087980348203042) (lf 13153894422) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 14027448465) (lf 3416479) (lf 6862963501421172195358)) (node (node (lf 1482805) (lf 15570108486) (lf 1482805) (lf 1482805)) (lf 12765570287955625000986) (lf 3424565) (lf 9371765743541136310324))) (node (node (node (lf 95118293082253) (lf 1318934) (lf 95118293082253) (lf 95118293082253)) (lf 16980091067) (lf 136355549880488) (lf 3342715)) (node (node (lf 85837127663781805736280076) (lf 693631310174011404) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1468220762355195970) (lf 136905775456473) (lf 9372026932528314974224)) (node (node (lf 1532079) (lf 10335338522) (lf 1532079) (lf 1532079)) (lf 1744981) (lf 3326231) (lf 9297996769550045495326)) (node (node (lf 9002857885867424759972) (lf 16375562356) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 14832853197) (lf 3342661) (lf 9371864826031473524794))) (node (node (node (lf 43433863667727) (lf 17247551526) (lf 43433863667727) (lf 43433863667727)) (lf 12819325111) (lf 1648379043718479918) (lf 981868287690563608)) (node (node (lf 104464343359642) (lf 10334978062) (lf 104464343359642) (lf 104464343359642)) (lf 12249052440094493409292) (lf 114852675792889672121417788) (lf 9372080980121890029592)) (node (node (lf 11142328850567662002214) (lf 90167336337444) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 65426781003847) (lf 3359007) (lf 8043618178033072422952)) (node (lf 1515577) (lf 8523603999) (lf 3342675) (lf 9372081006510169096264))) (node (node (node (lf 14228553880) (lf 141299190448178) (lf 14228553880) (lf 14228553880)) (lf 1564857) (lf 1675407238955171892) (lf 1144009971319816227)) (node (node (lf 417827) (lf 7382548494) (lf 417827) (lf 417827)) (lf 14899871951) (lf 1056893) (lf 6862999529118679597084)) (node (node (lf 11879686289) (lf 115460666966066) (lf 11879686289) (lf 11879686289)) (lf 5973385241) (lf 3424553) (lf 7896017206044386557996)) (node (lf 12416622745) (lf 1056861) (lf 3260771) (lf 9298276037806919712880))))) (node (node (node (node (node (lf 2483134469) (lf 17247862817) (lf 2483134469) (lf 2483134469)) (lf 1531963) (lf 1827033) (lf 3178861)) (node (node (lf 1252047977422454807) (lf 141300398391364) (lf 1252047977422454807) (lf 1252047977422454807)) (lf 1548465) (lf 138555110105268) (lf 981886979388497978)) (node (node (lf 10773096719422698307588) (lf 16375513102) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 7583965263) (lf 2105593) (lf 9150422815860589019164)) (node (node (lf 1466419) (lf 135251876560946) (lf 1466419) (lf 1466419)) (lf 14564384969) (lf 3359023) (lf 9371765739143089799212))) (node (node (node (lf 1812045835) (lf 17247289358) (lf 1812045835) (lf 1812045835)) (lf 4094124061) (lf 66528037642313) (lf 3408249)) (node (node (lf 50031738707979) (lf 2105466) (lf 50031738707979) (lf 50031738707979)) (lf 11953832472922519257092) (lf 139654621749430) (lf 6715317483540607893520)) (node (node (lf 10920940896786848227366) (lf 884758) (lf 10920940896786848227366) (lf 10920940896786848227366)) (lf 14027399313) (lf 3547567) (lf 7896026205547059920926)) (node (node (lf 12416622771) (lf 999494) (lf 12416622771) (lf 12416622771)) (lf 122060556427474) (lf 3375425) (lf 9371846809433940754486))) (node (node (node (lf 112160656195725) (lf 738678859909857306) (lf 112160656195725) (lf 112160656195725)) (lf 16980091037) (lf 68727060930605) (lf 3539325)) (node (node (lf 1302559) (lf 97865930522636) (lf 1302559) (lf 1302559)) (lf 57729259987013) (lf 9445854496202495295672) (lf 8043483061248158040088)) (node (node (lf 11068316686594672459788) (lf 134150754304026) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 12544308438262711230532) (lf 3522841) (lf 8043735266125826129950)) (node (lf 65424633258023) (lf 16980353229) (lf 3342663) (lf 9298122885732774887482))) (node (node (node (lf 11879456909) (lf 115459526115366) (lf 11879456909) (lf 11879456909)) (lf 12819292319) (lf 111225898279994892218925104) (lf 981871586225446942)) (node (node (lf 1318945) (lf 7382286350) (lf 1318945) (lf 1318945)) (lf 120960037978252) (lf 140754468700348) (lf 7379409283991684235292)) (node (node (lf 3288719377) (lf 8187854886) (lf 3288719377) (lf 3288719377)) (lf 135804653068499) (lf 3522847) (lf 9298239969427482083368)) (node (lf 3825639465) (lf 14967038159) (lf 3318163) (lf 9372081008709192351820)))) (node (node (node (node (lf 1253521) (lf 88520081588236) (lf 1253521) (lf 1253521)) (lf 67623924949019) (lf 1810649) (lf 3285391)) (node (node (lf 10330573028833030774806) (lf 17247862854) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 1515681) (lf 2023543) (lf 981897974504865827)) (node (node (lf 98967590600869) (lf 10334978070) (lf 98967590600869) (lf 98967590600869)) (lf 5436448785) (lf 3195139) (lf 9298140883638609985564)) (node (node (lf 1378133375436873762) (lf 127556503011396) (lf 1378133375436873762) (lf 1378133375436873762)) (lf 16711885013) (lf 3506479) (lf 9372026947921477763116))) (node (node (node (lf 15944059559941) (lf 2105358) (lf 15944059559941) (lf 15944059559941)) (lf 8389107765) (lf 1621357445551554600) (lf 3506553)) (node (node (lf 119857371906203) (lf 141302814425192) (lf 119857371906203) (lf 119857371906203)) (lf 116561924391109) (lf 2039929) (lf 8043492064049366286352)) (node (node (lf 12416524453) (lf 999446) (lf 12416524453) (lf 12416524453)) (lf 1522263958689046594) (lf 3408145) (lf 7527109338470707314718)) (node (node (lf 12148170917) (lf 15570141288) (lf 12148170917) (lf 12148170917)) (lf 8389369947) (lf 3506497) (lf 9298122883533751631926))) (node (node (node (lf 918828892453732493) (lf 1157552657918656538) (lf 918828892453732493) (lf 918828892453732493)) (lf 4228341791) (lf 1639371844329504812) (lf 3473791)) (node (node (lf 52228882915343) (lf 127552744914956) (lf 52228882915343) (lf 52228882915343)) (lf 15638012101) (lf 69827243499579) (lf 6641602569237720039448)) (node (node (lf 12684992677) (lf 90167335764004) (lf 12684992677) (lf 12684992677)) (lf 134704470319301) (lf 3326235) (lf 9298140884738121613342)) (node (lf 93696104730989123407855654) (lf 6376087639) (lf 3539273) (lf 9298140900131284402234))) (node (node (node (lf 12147990681) (lf 141303753916454) (lf 12147990681) (lf 12147990681)) (lf 17114325151) (lf 2007157) (lf 918828887084204067)) (node (node (lf 270353) (lf 13153894414) (lf 270353) (lf 270353)) (lf 52232104501263) (lf 115457138711704186634616894) (lf 8043492070646436053020)) (node (node (lf 3288670225) (lf 901158) (lf 3288670225) (lf 3288670225)) (lf 1777753) (lf 3309861) (lf 6641611587432091074604)) (node (lf 8120639529) (lf 14966972575) (lf 3473761) (lf 9372081009808703979598)))) (node (node (node (node (lf 1646745) (lf 10805673996) (lf 1646745) (lf 1646745)) (lf 12685107355) (lf 1777873) (lf 3482023)) (node (node (lf 1777817) (lf 14094180434) (lf 1777817) (lf 1777817)) (lf 2105505) (lf 1684415537923153974) (lf 1080983764853276707)) (node (node (lf 12081004709) (lf 11006148630) (lf 12081004709) (lf 12081004709)) (lf 14027448525) (lf 3318163) (lf 6862945487022662680606)) (node (node (lf 12215287987) (lf 135253084520516) (lf 12215287987) (lf 12215287987)) (lf 16711884953) (lf 3309875) (lf 9298086850338686091310))) (node (node (node (lf 42334217707533) (lf 141303753916430) (lf 42334217707533) (lf 42334217707533)) (lf 12685107381) (lf 132506789159081) (lf 3244411)) (node (node (lf 1286173) (lf 17247977582) (lf 1286173) (lf 1286173)) (lf 47834058006599) (lf 113643749955258445145505848) (lf 9371765723749927010320)) (node (node (lf 12550791341) (lf 10335076378) (lf 12550791341) (lf 12550791341)) (lf 14363033811) (lf 3211543) (lf 8043618172535514284062)) (node (node (lf 16443187381) (lf 16375513196) (lf 16443187381) (lf 16443187381)) (lf 6241755165) (lf 3195205) (lf 9372080996614564446262))) (node (node (node (lf 25840603750411) (lf 945846092506480676) (lf 25840603750411) (lf 25840603750411)) (lf 4228243487) (lf 62129856700463) (lf 783705503086960656)) (node (node (lf 52231030431767) (lf 2550317070) (lf 52231030431767) (lf 52231030431767)) (lf 59928820162629) (lf 2072701) (lf 8043699234030272217112)) (node (node (lf 1433647) (lf 11006427172) (lf 1433647) (lf 1433647)) (lf 9003002018649834406084) (lf 3473693) (lf 6641602578033813061672)) (node (lf 1107989974287311026) (lf 8523604055) (lf 3195219) (lf 9298239987019668127816))) (node (node (node (lf 12080873624) (lf 945853789087875122) (lf 12080873624) (lf 12080873624)) (lf 1056817) (lf 1675407239156768852) (lf 927837185984806947)) (node (node (lf 1319057) (lf 573454) (lf 1319057) (lf 1319057)) (lf 14899871951) (lf 140754602934462) (lf 9371657643955939688476)) (node (node (lf 11879702697) (lf 107764085456946) (lf 11879702697) (lf 11879702697)) (lf 5973401625) (lf 3309863) (lf 7527082324569524437036)) (node (lf 12416639129) (lf 1056863) (lf 3162467) (lf 9372026971011221946454)))) (node (node (node (node (lf 13490266257) (lf 141296640294924) (lf 13490266257) (lf 13490266257)) (lf 855787295844221082) (lf 1712289) (lf 3277173)) (node (node (lf 50031738724379) (lf 2105452) (lf 50031738724379) (lf 50031738724379)) (lf 680003) (lf 140204444672183) (lf 1135039055815114787)) (node (node (lf 1384489) (lf 1044942872669356054) (lf 1384489) (lf 1384489)) (lf 14027432137) (lf 3424517) (lf 8043555122140730982430)) (node (node (lf 64324987412517) (lf 884806) (lf 64324987412517) (lf 64324987412517)) (lf 104576584825608357357961242) (lf 3424567) (lf 8043618184630142189620))) (node (node (node (lf 112710479126669) (lf 2105366) (lf 112710479126669) (lf 112710479126669)) (lf 12685058221) (lf 131957033337000) (lf 3391869)) (node (node (lf 10478164998020239958028) (lf 9395421196) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 1468220762757849154) (lf 136905775456441) (lf 9372080975723843518480)) (node (node (lf 12483674284) (lf 115459056353306) (lf 12483674284) (lf 12483674284)) (lf 64327403610195) (lf 3408153) (lf 9371783745845017919518)) (node (lf 1499191) (lf 16980353243) (lf 3162439) (lf 8043708259921224646714))) (node (node (node (lf 9961593105864873598986) (lf 311329) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 12819325103) (lf 1974385) (lf 981870486713819164)) (node (node (lf 122056529404058) (lf 90162503909390) (lf 122056529404058) (lf 122056529404058)) (lf 120960239378628) (lf 114852675792886373586534460) (lf 6346391615862070296604)) (node (node (lf 11142328850567662002190) (lf 90168141660196) (lf 11142328850567662002190) (lf 11142328850567662002190)) (lf 47834326425623) (lf 3408159) (lf 8855274917277769089064)) (node (lf 3825655861) (lf 14967070935) (lf 3424597) (lf 9298086866831360507980))) (node (node (node (lf 14228553884) (lf 13153894433) (lf 14228553884) (lf 14228553884)) (lf 1564849) (lf 139104933028053) (lf 981883680853491747)) (node (node (lf 1351717) (lf 14093533198) (lf 1351717) (lf 1351717)) (lf 1818831) (lf 1056889) (lf 8043591149838238384156)) (node (node (lf 16174686381) (lf 127555295051826) (lf 16174686381) (lf 16174686381)) (lf 8120901705) (lf 3457321) (lf 8043591158634331406380)) (node (lf 16711622837) (lf 1056857) (lf 3309923) (lf 9372063014101892137072))))))
set_option maxRecDepth 524288 in
private def p16145 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x33c36980ed03e2035c3c3816d088e14bc23340d78a06035c3d485030a121ecc28287b7088a141c3da86830f4e109c06786d303e20dfc18884f9052a0a0c298846702d205843ca453181da14be3d8861281af140c28387b5019e1b4c0f880ed0d061e9c1bf85090f660c442c1802d0086010438186b702e61eac29785310a66147429085230aa615042d685ef01ae02422c1c5030a0e1ed428287b70b9a11cc3ce80cf0da607c428487b30d061e9c213837f06221074209829505160ba40aa82a101fe043416587590b9e05c409485270b05173628185070f6a033c36981f10f5a14243d986830f4e109c1bf83110a0a1edc27c841d082622c425c84450c5a1ea429185cd059618a415082e8819f1cac28185090f66141c3da86830f4e109c1bf85050f6e13e414a828b1462221c03980710f3a1c0c11781eb0972033c31381550a3a03fc51048878e56140c28387b50a0a221c3db4a318f5a1cac28185090f66141c3da85050f6e1e1c22388b1110f11cc44347ad8a12141c341843b0f5918a601685030a121ecc28387b50d061e9c213837f062213e40f884b90c52148406780ed0a621c0c01e86b702e60192067c02d0a0614243d985070f6a1a0c3d3842706fe14143db84f91462033c22286b700821ea23d6c46f0e56140c28487b30a0e1ed434187a7084e0dfc28287b7083a104c4558447088a1e1c3d487ad05d200b402080430d6e1c0c06781f103d61b4c443c0730f391eb61aa872b8d060acc28285030f6e141c3da87ad08e214243d986830f4e109c20e8413110e1ea4174802d144a22c422387870082010c35b87030e5607bc0f88759002a1b4a443c4450546221a512c5070a0a1212067c5050a061edc11a83b90a121ecc18a817301de141c3da84f9052e033a395c5050a061edc11a83b90a121ecc18a817301de141c3da84f9052e11c41bd80cf8972189c314851d0a42154c29885ed017a018c2018099019e289439546838a0614243d985070f6a1a0c21480190eb1201e03285310f6314842a0809281af141428187b709f2102c14b8283077208d420180bd04f2035c04c80e10e551a0e28185090f6614143db841d08261a0c22384450f0e1ea440387b1146a0ba4016804100861adc38180ef02e60ee411a87ab0a5e14742a980be900f140c28388070f691ec628185070f6a1eb41bd85050f6e11c427c84b90c5a148c2bf86290a4214c428487b30d0611143d484470f0e10742098295051628dc3d582e902aa0b3c07f88ad0252123408687588f5700b402086b701de28ca341c5030a0e1ed428487b30a0a1edc27c8a370f56184c2908629100e1a0c3d6847106f612e2341c5030a0e1ed440388ab059e14243d98a370f56184c290857d110e223c1608683067a1ec41ba83830da600843ac812900160af41548a2f939e16fa403c1ef03e21d6401086d28f63140c28487b3146e1eac30985210c52150440385070f6a14143db84f9097212dc23987b10f3a024451747ab8a0614243d984f9083a102c233830705fa1eaa51bc17102e61d6400f86b68f63123c28184190816223c1b683630f6128d628185090f6614143db82ad0f52111416788aa94670c540324a31846a0ee425c84df0c4e18fe320863e945f01cc369456f8ade16ee2f385ba8a8f149c2a34a2d8a0e14140dd84868b6b108c2da86330bed27ce1458283043d176619980050bb2183c289411d93d204722bcc57913e60af2515c50307da1082514c435098d289e13c84b7143616aa50cca19017d2896141840b01c5288e20184ef0c9217a2510c59b034508ee079823b04ba0a62236c50908d916a62d48278943f118422e4a1d8a4e17d250dc5210c51286620185530c8217aa50bca0b017116163208584942703cc1e48043018917c629285f10805192632586488a6f18d429b41a184f2284c0d04a158c82166a509c59b0c8216a2508c439098d283e1568356941b14141e384e6847f043411f81bc81bb03c406e4a0b8ab209e429285ae89d30f1c274463b835e01da2b9c0f104c20372286c50d0ae5153626a854d0bce18ea504c235140914b6311852c8b43192c2d044f189f60f642784a0789f613c2502c4fd077209e405f85a9140719042a946378c4618da500c1510089181e319860693ff06ec08b49fd93d204624fdc5f908451d862ba85398c1e14e23afc5090a0a140c3f784550fd51d6e28485070ec21d6c213875e93f3179c2e24517800a145628b85148a37146c2bc49f78af20afc4f9c51b0b8d1446288829d0b820afa2a4c29f13e514ae06480ab00be152431a852a93eb17142f3857693e70afc19989f18b82143631a85d68a17009c15585b50a1a142c00249ef82a2045a4f6c00b0215276e07d89da8ae3146c2b84331853e0cc24f1c0fb13c5176e2f385da8bfb108c19885fd13d7183c2ec49e9884615cc31a85f893cf0a7c199818f13cb176c2f3859693c7056408e49e18246046a4e9c42313a6063a4efc5070a060a4414181d5094d27764e285928317062c2c985110ae6046a4edc1c7031d27662fe84228b2316442b4c6330ad1275e4eb89d30845275e0cf818c93ab141c28283530909274e2fe85958c1e16524e8c5070a0a06c424349cf8c6616d24e6c423057e272e2fc89c98c6a17024e3c5fb0845271631a857293870a7444449c181f604724dfc0fd0315) (q (ReplayFast.packedGroup 6 0x119e2bc811a85fb27a408d42b18c02108a14bc1ef0251004e28285030a0e200c00f8297083a102c14180130fba109c0728755056220c442084670dba003c35f805305fa1fba233c0e90a0a140c283880306fe007c21384f90832102c0f880830ff20db424785cd096d0ac6282850308160a0c20e829505621afc17e81610a0a140c3f7801f0f36115c2334013883a102c17b801288cf141428187ef0f36015441940138a0a140c3f7846700261afc14b840b050603943aa8053106511c62f9853488cf1414281801f052a0a0c22b81610f350ac6284850705610b960b9831500c50b86283850309490a2e1aa82b280e301c4388870b014a1bda038c0710e7e02743e840e1855a0ba206ac5270acd01c604f809b0ea100fe00f8461113d007e28185070a121ffc00f871301aa00fc03886db01da13e41c184b5091e106420582910506076c1b68494807f035401f82970a06142420e840b052a0a0c036883501ca1af43a980530b9d03562818509003e1c4c28288010a0e1ffc23884730bed007e28285030a12200411a83b90a0e1ffc00f87f101aa038436d838308cd038606a85050a0614244008235077203ac01f85070ffe13e420e8413052a0a2c2a980730f4602ec2aa85590a4214942ce86450c2a137c07f815505c9035628485030826102c14b828301a9007e28185090826102c14b8283003e035604c80e10ea602741d587fa803f140c28385090ffe0dec282880108e208d41dc80eb007e13e420e8413017615542ac85210a4a177c322834709be0a84170801f01aa0b6c410462986f6119e07581f10126119c05d451d8322087a172c2e50a3a007a30ac47303d6068a2bfc0730045157611a8541877203ac05f44958fee125406743fb8c2e15fa1dac151022509d62838505069e1212069c62b0a81010e2d58278807f140c28385090ffe034c36d81f1070600b42828801051600fc13a823504661c4c3c780c1142600f400f86bd061e184a01fc5030a0e14243ff80d30db607c41c1802d0a0a20042ae83fb07720ed4389801f008600fc3c786bd02d6184e07688068bef1fc403a87a28abb140c28385090ffe034c36d838301da00b427c841d0832104c2058297050603943a985f7107e020c3fb82f706d61fb44ea861306a20b7c00f855d113e20bc50c851d00a61c4c01e86bc8c27034c28285030a12200428387ff0fe201e423880c110a2032441a45f78a0614242058283052e03943a9841d07b6173e17b87ec8aa7141428185091002141c3ff847108e61fc403987a281a700b428485030a0a200428387ff002a005c2a9800f0ed2110c06b87530d7a07bc4028841106205bc06980c91412213c0608712896b07c425a85cd812618bc2a2c5f30a89166e11a80be8abb1424281830d06061fb2246c52501da151404940d78a12140c06b84270919035e284850301ae1f62299c5410c5617b2291c5230a65154e20582970506039229fc64b0ab914be10789d28a27144c002418b81f6062a28ec5090a0a140c297855310011236216876881af10a43b140718a0e1414038806f0919035606a85070a0a121c03a848481ab1474237801f0a12141c282850301ae20044018715061a03ac1db853f0eda07bc214859b0a0a140c2058283052e03943aa8507100613e420e841905a620c4442888b10821f7406a82c5080612e450d85ec8b3714fc2e6455388921e4a29fc1710a12141c14a8291026a006421d4171837601dc00a811481af289406b81708a5f1424281852e82e3141c282848681af0d4c0dd81b300e614742848507052a0a4429f80d7087604d206bc29105060754067841908160dac14b80e5003e107414a802300da01340a081710a12141c2218503088a035c3fb87530ed21f64042842d108114fe2848507083a106400c843d05a514be222844b0f1d007e2848507003e10f400c85090a0e10ea28ec35505690ac600880130885070e16782b082e321ec148828310d6075442181c5019d007e28385030fca14243f1852f0eca10a420582970506007c04c853e803f05c400f851d0a060a2c14a81550a0e1f9428487e30a5e1d94214840b052e0a0c42780c1043a03940564171803e1474281828b052a055428387e50a121f8c2978765085220140b881ef005a14143f384f90aa60264060870d046a285c43c8291050621a40e181d5019d154e28385030fca14243f1852f0eca10a443c884f13e622bc10787bc8a7f2104070883101921d12297c01f052a0a4409a451d8a06141c3f285050fce14243f1878b088e22ac21384290faa00643b242b98572013e4e58422803f03fc28385030fca14243f18553084e10a43ea8765003e1aec02780ef0a5e04343d085070a061f940f585050fce08bc28487e308521d9421387d50346166c28e853f00421b641c180928a5f013c28185090fc614143f3878b088e27fc458404f8a06141c3f285090fc6154c21387d508521d9400f86bb0a0a1f9c23984710f421f84086878b009e14ba2e6c5070a1210f22c1c1c7019d154e28385530a1204c421e45538a0614143f388ab145a22b426c88ae8a6317dc211452f80ea1c32233c5530c8214fa0b6c5230c29013e05b8141088e00cc027881e81af142428385050a06200c3ff8791088a01043f240cf8a12141c282850309f21edc3d987b50d061e9c188837f084e) (ReplayFast.packedGroup 6 0xeec1d5444f88c217ac2274629858210fa311c35d057d187e26d863f0b5118760e3811a8c2f0d6430ac33d066d183e0d781988c1b0ad419e847c8c13206c40c82988c0b071c4df4603864211b20bfc17f083917fe0ce81148bcf071c08d811f0bcd17e609881148aeb18942ba45e78bce04522e9c3610ba517de1ae82bc88cf0c8c23345f5859e0aca2f9c5950a2507e60fc840a820f0a9c2b781068bdf055c4e045ed869a0ce22f5c6070a610d3e1a783368bd327e415f45e7833a26fa2f2c9f90579178e230842e8bc3081c14145df867a0cc22e9c1cb0115174629b808a809f013c15e45c5833e26fa2e0c2c1067a0aca2d9c2c7057916c6501843c8b37166c21145af93e20cba2d6c39700f906e60dc81168b57099c07245a7865e27944df45918b22042a2d2c343065d168e2f886508b3f0304026459b8bb60cba2ccc0eb143116360758a16892b03b424a458781d628122c1c3b30c5115f60758a088a6b0df429a408f81da023a26ec4fd09b9159e075859a8a0f141c51445658a0e2842155c29b055512e627f84b8896f13fc25b44b389fe12ca05ec0eb017902ee07580ba817303ac05c44ef89f613ba154c29b05510a9e14d82a6820f03e408342bd853a0af2085c0f90215042607c8108820b03e4082406581de0192031c0ef00c5024e0768092812303b404844db89fa136a231c50108c5156e2d9855a8aa717cc2e9454f8be61592002c5a50009152e2d285988a7b16942a7453b8b4a14f2299c5e70a7500ae30b802a8a53185c2e845278c2e1632006c62b0019147e31585e08a3318ac2ef45098c56167a282c6410bc9140e32085a289ef192c2f144f58c1e187a274c60f0a95139e311860889cb18d430244e38c661872270c6330c05108e2ff8422880717d420144df8bde100a263c5ed080513162f58402898717a420142798b5e09e2258c5ad04f100ae294802a801b147c00640058a320012197c29f065d0cce14f833281b303a406c40db81d2036a0c6c0fd0319046e07d811a823303ec08c42bf853a0afa17bc3e105ed11ae282852688cf03dc29942e581de0b9221ec3b109bd10ae28284e8847f07ec11f406d81ee01b2062c0f30189039607880e4883b142423544198a0e131a209c5070989102e28384c281bf03c406f40e381e2038a1b4c50309ed0bfe28184f485f3141427342e18a0a1392169c50509c50aee28284e0824f049c13c85ab052b18ac2be429184f2100c50e85b08507030405942758b4e09e20ebc2790b6616c208ec0fb13c1007e17f840905f1004e08e89c30a0e004c28184a7037e007c284885d01f610f408f82fc823b141c0098503094e06fc00f82e106b2142421d843d0582047c0eb40138a06107420582950506004c44888951126217427582f51056058434181590f31004e14e801f0a12141c20e840b05ea10ec21e82c1023e004c45385f70d06228415d85c10b8a18d42f385f90aee21d407e811d10de1afc08c40138826102c148828300260eac10e81db0335075e43280cf853a033a009c40b002610641b6833a823b140c2758552807f192c2c340139112141c2818419081600fc00940cf81f6119a009c41908160da4067841908160da445088a7023a004a067c0cf114e0a0c14881d710ca228c2c18874823b228c1ae889881af03f44f3403f86d6129200fc01f10c9004e209840b074e140c009821d1146185427587f4803f007c4ef86dc803f229c36e85070a06102c25389c3083a0bd40df80fb007e087445080d7111612c408e801f0a12141437b40d78a0e1b7428184a7037e22844e185670a0e140c25283590c1900fe36e88a11112102c4e1841d05ea10642838503094a129c1b58505052a0a4436c848704ea27440c882d3026a226c01f80d708a610aa36cc5070a06129c0df85670db200fc3af88ab09b222b22b3c0fb023b159c08e403f8826102c1d585090db21d7c01f845509921fa237bc7c109961faa36ec8a71142228c275803f11351b6e03a80b28db3141c28184a7094a06fc1ac859c8da70d8c15f46bf90de056445a44b191221184447449989621262312c60f0c491af607c89ec8c73183c31c46bb80aa017435646838d06228235bc21d03351a0e1788888831f03f40c7462d853a0aea30ac899073621322fbc5f7107517ee26c842309aa18dc2fd460d81f627322cec29d13ee2702009c5050a06167400987c909921f1a305c6230c1918064e285b68b3b1414281859d0f89173e07e89d28a5f0a7407d811c8a2b03f429740cf85060a440eb8505116e21b445a887d115203ec0e3835d019e1ebc26584c913cd133621180050a2a17fa215c0d70a12141c21584cb0eb61f4c21687ba8857142428385050999035e2838503003e035c2e7842b0fb517de141829103ae20cc41388371052160e27585828a1f0a7415f80050b8218d428745cf8a0e140c06b876a8b9b18d4305459d8fe6132c3fa44cd8ffa1d9c21687d68027133c26680128af31e24265878c8acf116422b801e8ab303ec4fe45538d26108a29ac0eb03da024a299c17d00d9149e12384e685ef0c5c17b4525863e0ef421044658a021192290c50503fe120426144dd846a137227cc38707ce0c6421044df81d6089c04f80ba811f0ddc041808e817f03bc01a83b7017d12d61a98338892b07c41c184030a66023a239c155027d))) (q (q (ReplayFast.packedGroup 6 0x3d436a80f30e0a03c439b841b01ce09e42d485450c7e0ae43dc8565052e1f0c1d9837d0d0e0a4215cc5450702024a14bc46f08fe1c3c1dc84da84e703dc35c816f02e61d7421a87ca83af05ac07b80f101ce03cc15c861b0136089c357827307ea0ffc1fc837d06ee0e041c187470e921d043a6829707f601c4214843903ae05bc0b98719086e1d2a21cc41b01e207b40f487190e46120c2b2442988360a3c07886530c8e13bc247840b08de11fc37743fb881a0a0424e82fe852f03c4079824b04a21ca4384807084e703c430d809b01ee1abc11382b901ce03cc139871902de07b421c80710c621d2c2808315091a092c39487090e9a10a430981ed02de03c40798289052600b401986df012605542a180ff07f60a5a246c1ed091910e615c81ed01ee03c404d86af044e039c27d8251091909ce078861b013603dc35782b902d6039c0798289082a1b1c361827303c607c40f487290e9a1c8c21a874b062a1c2403884ed091e12843a483d709de19442f884390a43120417044ed81e203cc04d870900e203dc3578315044e106c14780e70a42104c0fc84390e9e109423788b909b6190c322816d0be213b43b54709881a0a0424f82fe8d8703c407986c304a201c4383c40d05020da2364c289082a0be2361c61b013603dc07886af083e0a4c36481730d851bbe26d874e8d9b034c04946c981ce186c04d86c7044e010c0698093057110de20f8293086e11b2363c0f10a0213fc3a584350e991b0e20e874a891b05bc2464687819a0242318c41f0526107230dc16b01e603c437785a390720324422416b881a0a041b4816a8af303dc07886a902e61ce2265c0f101e61cec04e8706899303c40798708897303c407980f50d860274364443981360ee43a742b981e203cc07a86cd01361b1a0b5c41505120be407b80f101e6107c03884cb09921ae43a982b902d605cc2bc817f0f950ae60798705082a0a2417c87cf077208d4078873707ba096c07a86d501ee1ae427d80e7083e0a4c21c827903ae194c3188a07091e168c3e5846d084a0ae43e684330f720c4c1c08290857303cc382841505120be43e783b901e21cdc1ee80f50daa03dc35c868709f61d8c07383830be212e4189830909b20ae444645a381ce075c30d80f50daa03dc35c841b051e0c543b58291084a0e0c20987cc887303c439b83dd04b603d436a80f70d7213ec20d828f01ce07b40f181f103d21d743d287cd0f3e10d43e583150872104c0ff848f09421f0c50387c506e2168a21cc425087211943dc8619070217c221ac41f052610d42364753882a0a2417c80f101e601c426584c9081a107c149841d0f96114c17a87be899703c407984cf09961d4a264c0f101e61324384c7090e791f261ef836a809f0a74163804e8f8f0f0406247c186e60f5420141ff83fe120c20c47bd805200123ddc0fb00091ede10e860e8f6b06c424547b3833207cc0cd45b5853616d23d8c9c70c16287a2fec29f0bf9144628885d68f5b081c05647ab8582047c220459181ee03c4079882d004a00a440b884b140221540568765040e21cc07b80f301ea01140a08591033a01da2c8c0010b2206323d4c4bb090d1e9e26c85ea8adf002c2b74135851e0a4c09a47a38122034c02147a1846a136a3cec4bb088117ce2f9818e8dbb1b742df479b835e04523ccc39b06651a8e35680810d451e5617882c70c591dae0b9831508c91a861f880e48d3f06ec08a469386be0cba33bc0c101591996475898305e225ea331c26f07e2038a32cc2670531195e1df82f88cab195c33286630ca9195e33b865700ba196233bc0510cc619da348c0fd01f62582153c2c7054d19f626584cf0d3519ee33e86930cf61164348469388aa114c33b467d8d261a8422b867c8d170f7c3b5466380aa014c331467389b211f2325c64b09b504be09781128cdf06d4097811485cf05441da81fb022d0b8e173841105c51126224868b0cde111c34644498ce6112422286748ce719cc225869e8f27129c256838908311e461f683688f1f0f8c1b4478d867a12223c5c36706751e1e194876d830a10723b5c38700251da613383eb01c91d9e0bd8239053106e60a781b88ecb03c4079821d01591d8e3b180f910a918ee07980f50c751d8e07a80f301fa03ec03b81af10b11d7e01681548a930d7c2a4475b81e603d403c4759832202b229dc08b057e14ec2e3461f894207e2200c3f907fe100426582510c3d1596101856489470fa413484a305fd1d5612282f88a4b0e5c20c40138026149227cc01309f108ee009823a8843004c210429980260a623a9c70f0e9d1c2604e87088e3f009428b46218bb6188238ec11f0229178e1ee825b144516d62da82aa89cb27ec27285e28d8b1bb404086c48dbf1b7c38f809f0e3916d607c85b485fb03ec17e43318bb60cc23a8c1c5137d1c3e3e7809b0e1d017e014805e8e8b27642ca89be8e7f030403f472b81f627a44f14715843a02d2389c5690d7914ae014852a8e230d4c19b42b989220ae22f5c5eb08a11c3600582aa8e17048c08c4703837e06740cb45ff823e17fa37bc0f900161a0a36ec9cf0551017e064805e8adf0a9c2b7810a8db3056408c46bf8052145a341c5b50551192e31f84c48c8303f4211463581f6271a319c1c50b9d18ae2b589c5023512362468278820f002c163810688c3) (ReplayFast.packedGroup 6 0x12ac1f484b08d5311040c1841c8d4327e42ed8535054a1a4a2e8c29b00121742343c4bb09091a0e2ca8639031a034426a464b81f603e44984629823e18a22dac29b0b69062e0ce811f0315117622f845c8c8f00a447f45f381fa17ca2e9c3e906d102ae01480c90156144a2e7c361039203f44ec85cf0a7227ac2e980a5066516d600485b483af276431281d68c8b12ec244464389761e3231fc15113fd114616d84508a170024285463d8976129212dc48904b6121a318c21b027d18ae38e811a8bff03f44f481c5079e17fc08d4621841e18ca068c4d701a1187e1b484ac8a170a6c28545f3838a17ca274c00b01f20a6c26640ab89d202aa30dc19d079d186650580be8c0307144f145f78392075a2c3c587031d178e16385348b5303242d445d986861a4a285c2db0a15174601380048b5f0d7c1a185af0a6911b6271846c854f0b6c15345b5804e145a2bac43913ba15d22d4c3630115168e2bb89c08b3b18ac084459b853a1afa2bac1230ae9161e2e885928af30a743de4575838a046a043c0870116078c04944338686035e0cf84328143175c06b85370142022a2b6c20f075d159e2a5863c8acb0e6c2fe454386be0afa288c35f0a221a4a2a0c2a9145e14d61af82bc8a4b086414c4521880a103c1b5450d818201e2283c0f301ee011205bc0b7015113b627a847c89bb047c08444db86460b7a265c10b08a2139c2b644c9853209940cd41e993ca0cba04ec09d03d21b8404f872283d302940f4409d8dfa1e7c04e8720897303d40798076896309b41b4449b877e0aea24cc4090755125627a847a891b27ac349448386ba03b2236c4af08f511ae09181cb023615d424c415f807e057a13cc2c704f111962868118889714dc0444439833e1d4221bc21d033110d630082a88867002c07c829b13b20ac41bb84f50ae211f4225810a88530b1c3414401841e0e6c06b43fb8c4211ea1e7c0fd0e8903b614f859a819703b406543b981fa17621d7c0f913ad077e12581de87030c143e0437d81fa1ef21bbc00b0b690bd614e87ba84470a7436942038406088a0fcc38303f10ae6131878e83ff0e3c0ff426f84de1a8214bc2050a490a461c4861e851b0f2c2354279868617dc1ae85ae84e708540d5819484b7091412ac3c305f1094e17881590b3908d613f828d03a908be1bf8427096d088e1c7850683bf088c0ef84b083f307c425b41ed899e094427741e981361bfa0ebc4eb093505ae0d98198820f04c408940e78ab602ea038c0710abd03460ce848a808703cc07880b10086212a066c123020d032e0f88383144d01c650180ba8087033407980430196029407b80f1013e1a9431886f1062a05cc28080f50d8205ac144841f082a034417086f5075e08a4383807104a222cc22286e901ce0df41c086eb0dce0ab416f40e781e203d407986c10836039c26182910c92078c0f884ef0dc61bcc24781f881a3033407980430196029407b80f1013e1a9431886f1062a05cc28080f50d8205ac073846f0d921bd41d7822909b619142f8837d06ee0e0c37586ed0de6120c1fd86e100e207a420040cd808603cc078840d05020f4c1b48070819703dc078841f0526032c35480cd062a107439c40cd808612e406684cb0706039c07880f301961b941d882530e0e01c41e9840303e2151c04940cd84a603c4065804301e6075c06880cd079e0f4c39a83fb00e1034607880cb01e61b9402184b908360a3c1be837707021ccc39a872d07f601c4068857903da08d4209841903fe128423f87210e4a132411781e904aa161a11ac0d10af203c439c81d701ee1aa4206841f084a0194238861908ca114c17a873083db03c407b86a901e61b9420f8415005a00d4070872e81a3107c14980d083af03c407b86a9083e0a4c18a83130e721cb4068c43308d9033602180f101e6032c37283b10972039c2f884c5080619142c08a030a8e033439c84350e2e07b404940cd808603c407980cb0dca0ec407b86a9097205ac20d828f0512105422f817301a211bc17084190992109426e8445088e1cbc36f81d70e66033407880f30dca08d412d802d0a81096e144841f082a0a4c0aa82e9021a0ab421f41d781e203cc3728289052611d42b38721005a055407f810d0e2e07b409440d181e203cc3728289082a1e8439e82e10902033639081e90125032e0b585a28087075c20f8293008610743e5404381ea075c36a80430f9a094c079870501ee1ae4078873701ce0a2420a80cb05f21c3a065c173070607c411a80cb01a203343d140cb846a0ee418a8173070607c414880cb0929010e12981d701ea1b54079870501ee1ae4078873702d6106c14780e70512105421b804303da078c0f4875d0f4a1e7c21a87090f9601c418a83dd04b60b8420585650e1e123c3dc83b90702178a12dc0f50daa03cc38280f10e6e039c237848309021f0c38783b306fa192a129c16b1011010e0eb8253086e09cc07a86d501e61c1407b86b901e21cdc0b5841b051e039c1448415052609e42d4804308e2151415c863f052a1ee412d875d0a6a1f0c14b82e108321c3c21284330772137409487cb01fe0c5422380650ebe1e2212dc1d704a610dc13980f70d7205ac21a8429062a1f2a129c0f10e6e03cc12d825300e21c243d2443781e6075c38280f10e6e0a2420a822d046a1e7c290870e8853)) (q (ReplayFast.packedGroup 6 0x1543488037018a06bc3078049032e01ac11d403781f6013401b897480ab000c1cc80fb0bda00f201bc0fb12da230c26c8036807b25a44ba839b126d00ee07d8970806f1984346803b0ce9000e031800301f6230a001c0030d2200dc10e803d00aa11740a8804d07820eaa031c691006e087410a8003005a1f1c22e803d0d2206bc230807e80ab0ef41d5403f8362044201ec03700060f841f183e5007e10243488219043a081c325803d01f203ec02a88df0eda195202ac0f901f619ec4a7403f8d2206bc3488219042a1d8c07d81970276043c0fa829902ee06040c186550cf6239a01ec0f901f6237c4a7815702c205e448a80c90a5619ac2298668806f11743078690806706ac0cc40038d2200dc01f8273006e1a440d7803f007a00cc3b1869104320a6401b8003026e069408b403f8066000c1328160807b06543484037806e000c0198160806f000c34880f901f60864135826d0d0a1c54333864b0d3a026c32f828d0cfa2542001c679000605a40b38697007a196a001c679006e00cc348876301f203ec001865b00aa199c028815b0b160a54284803f042a086414c81dd00c61a040fa81250cd9018e0ee869101fa03ec0e681cf010a020424786950cba081434c84930d3a0fa41dc403f8cf203ec01b80030cb60154333805102b61624281803f01de00cc3b180fd0d0a02a432f80dd051a1a6c27e822904ea0774031829881bb090c09f406381fa19e401b80550cce03ec001865b00a2056c2c485030d0a02a432f8527007e03bc03186810d0a0a3434d84fd0452077c13a867f03c601bc32e40638d0a19e401b80030cb6015433380510d221c5407d82690d3a236c474809b00c619f202ac0330d221d8c02a80dd016610a4121819b0f66196206ec0e904ce0372074c19b0d210156348821d0ae500de3488259049a095c34e86850cce08743314003806e19e407d800302b900f6019803c806f00cc01b8678800719e40198003006f00dc34b803d8652107201bc45508ae1a74347831d07da0bea001c691007e18442c485850066000c01b806d008200f40a986890cbe1e1c34b805501bf08740594055807e18442c485030d221d8c07e8501061a118c222869b05a60be420280df0cce015429286850153026c113821080ab03ac34881dd035209d4116867e806f1044180832306521a2434b8463088a1d5434d40038d2200cc3b180f90ce210a409f8207042a086414c800300da10441918329025e0be4224895c800703e4001802d05ce051c49a895f046608c42a680a880671a4413f8163050e05d4019865b030a05f40c084290cda015401b80dd0ccd00de34884290ce219e407c80fb01d2095c0ae8589006e16140168147046608c434d8063851a197a02ac0330cb6061434b81750cf209fc22a84570d3a1e4434740378d2e140433880f90b1200fc2c280370cbe08c413a81470292079c0f7803b088e19fc34c86890d36120421540378ce203e406283c907961a6c2248233029100ce0ba8679050e058c34880fb00aa19b40bd81830ce210a434b80630cce014412b815b0b1e11c4172802d006600dc32f86890792031202ac17504fe1a440d080dd01ca09bc214869d029a01520d0c1750cf203e407d866700a2237c0ba867901f6058c333805104ae056c01f80ef029619c441288d703421a0404081e10cba0bcc13a41a18ce205d433c80fb02c6199c028825702b600fc08f80ef00c21a4441281a1032219fc11581e704e9068633881750cf2199c12b86910e2a1a14112865b0cda03bc34880f901f6068433f81af09a906860b180f901fa079c0d042f3845608c433f806f0cbd05d6244817702ea1a44031866705e603e407d84d58c96237c064891485e706bc087406384fe037202ac28701f610141e683ef07d61a3c19d86950912031432f80550cf205e40ba86970ce2114c01988c480ab0c240b180f901f6015412c845902ba163c29384710aa6193c03182f309e200cc1ae86710296238a244c6910f6e117607c80fb129910a610e813e8803061403643b984320bfa15ac26502f20a62153c00b01f20a6c214420987760e141ef8420824f0784093418f831e0aca0e4c5ad0911068e1a983a6831f0ad4345833881570e6c055418b82621e6a0b2c009054d029e14e851681470a7c1dc409389ba1102046c1fd03790226044808d137d013e053835f01fa013c0538093014625aa094c1170316044a053c29b134e18844b240938536024c05040a38392028c2128093001600244a680a582620ed4461409380160d7c0e286a10aee165c4e0811b031e26fc0b2820903ce04a42c0857b0a8a28540d185d90b5e175c162809281470a6c0e480a1014600a447240a385360724050835f07720e6c4ba40a186be071405280a1014e028c2c340a5838a0d7c07e8513077202942f9408d833a023403e41c9853611741b081c90802173c4b3445d934a117419e834309aa0a6c4de89750c8a071430d44d588ba0d0c19e829b0736083c31989710c8a1a1c0ce84d7031a159c26a445d934e03f42b2432f88ba0cba225c51b0bcd06261ae8188865f27244e2862d0c520462049c0930895029629c80a5011502861af80a1066507a616386dd0bc506260f4832f0bae17744e2854b0312181235cc2c70c57048c0674189833a062431541e986ba07a44ed46af894e) (ReplayFast.packedGroup 6 0x6c4018401b86ea036c06c805301061acc367806d003600b400e87570eea10b418282b70592172c50180b88363091411e82410ee6093c12386f90136088414383df07c61df43c28491036213c432686511406153c06d80530d6601b401680b883630914120828708a606ae20e8780835311fc205418f8136027c38d877f07ca038a0c2c3c70c0617d417441718616131450180bd005a00d403686b2826b0984072410f872e0814205410d893a0fa417f40918106024207ec23704be009a07bc28704f6058409f40f583a218b2079c399016500361a8800c81e3071406ec9c10ec2022a01ec28503f600f2006c00d066d032608c89f5057d0036006818e8157003406e4085801a0ad201dc00d007501e6006820880a300343b34013801a004a021c00d09f100e60068a2a806300342104027801a0a6200cc2ab139e0522006c019001a009c0d88207035202aa017c1d10a85009e0e68026801b00342838027081a10540e68019075204ec0214019804e07340d5400d801a009c41e841b081a0a3c07880f3051200640188007039a17d442b81d706d60d54087835f0972208c02880c9037a00bc3ac884680630064013883d0836103414780f701e20a24149828101ea07342fa82cf0c12075c1b5833d101e008c1af880b023e144434986bb08c9006601380f701ea0b3c0988022801b0064018800d007218ec147828103a900e607a80f300f203f401381cd107a106c206836b00a2087c0178039010607bc368402f81ee03cc380802f0d69014641e80f701e203cc07a80850d8a00bc351400d902a009c00c80ff054220f420d840d051e03cc144841505260a0411381cd102218241b5835f001a203c0ea8555038a1c042ae87af02e20b82018c01900620434028410f907a106c206835f06d60612086c027039a106c206836b030a00e607a80f7004618ec01c84b880a3009c0e68281051e0a241498609107a106c206836b102a0d7c0284031804e006407f8031044e07341124031804e00c4156875a8073043441e803906be219c0878876807320f442d810f10e100c607b80f101e600e435280310dd100e607b80f1007200bc355405181fe20f414780f10502089c40881d5101e07143934019804e20f420d840d051e03dc078828905260a0407a8855000e20740e681350c120dac0eb82c106be14d42df85c309c214e400c86ad01161b2c0f180510246203a028c42f08620c540b983830c2500660138855000e075c140828f05120a4c0e68609103a20f409a82c10a6a171c28d835f083610341b580f70032203c40581230e160144358418581ee03c407986ad005e1bb209ac0f701ea04d4011412986a606cc245410f838a04a2013c10f004d044611f8022804f22040888211030a009c42541858422212c4408211081a10541d58229001222940e4889706720cf40c2889c839320f407880f5073607243a180830dad08a616d889c8157212c4168897107a02ac45242118eca0842113c63b1019084607880f304221eb4440829b107a164443988610be60024088c111102d08960d58210843f03dc079803900621a9a108c40d05121054140821f0756010a088c0f701e6044402341ef8836105450741e7938a04da0efc12f0b450416091810483bb00a402a41d7902a001c42941c9853e07220e8c9c9026d073e00581088393072419941cd81e603d41a88078839300142ee41b1881a03c40798415008602b41d441ab881a03c40798415074e02ba0d4c29f112d000e001871e80ab000c02a41a58006120a0d0c0030ba1065600181d68323000c2da41858006142a0c1c0030f790606001859a82ff000c2bc40a78006029a0bec0030f4d05ee00185ea82f3000c2664177800617f20bac0030f61059e00184e481db000c07641638006113a0aec0030a25056e00182b0829f000c4ec4149800614c20a3c003138d04f60018422826f000c4fd412f8006145a002c003000904b6001850e8257000c2fd412585e20afa088c2a1021f107c20a82de8157000c05540fd837612e207dc38f0b5903e60d7819680c70b4c32b806305f103be1c58391066d03a6086848a81bb0e141e18420818b0ca420040a982a204fa040c14b0256044a035c1910db60ce2031c34b0671015614f8516809b07440d38196807f0d4c19c83370c8a0f7c0e4836c807b01dc03e83c5018900ee1dd83e3084100de49d898d07362662019c1ad0331000e07d80f9129a1a443db80030d220694019803703ea043a01bc0030d2206940cb403380060a1402a8151018a1a440d2819703ee01da001c691006e00fc019821505f2000c1cc80fb078600f2019c0370d2200ec019403d867200f2019c03305a500fe3db8690806f1a443db800301f600f4031803f006e102400183990d220cec0cd83e707d20134132813f02fe03ec33d896e80c700fc01b8691035e1a4410c8003073203ec0cb803d009b0cec1b381da807f000c1cc86910ec603ec3da81b1090e0e3c01d821504320a640a5803f025a00f4209819709420cea01dc6910362066201bc763006e052c0a782990d22086400183990d2203ec01e833b0672066c1c281d306d900de3488037042a00ca01bc00307321d8c07d803b007a0cec19c8055070a108401b83170642044c34880fb0ec625bc026813d02ee1322026c691027e19ec10c8368806f)))) (q (q (ReplayFast.packedGroup 6 0x91412086f901d608f43b98221003a1e04192832906421dd4359877700720ffc1bf83730f061df423f829104061dc43ab824b02de078430c4039848e091412086f9003600743c083210eee0edc18d877906521acc204830101d6088413d80bf0aae156c29180390806010e1ec80aa8073091c12282410df2006c00e878106421ddc19486b3006a0c0413b8064803b006c123824504821be4075823d0ee6140400e877f076200e418f83170eea1de4021877d00f60e02021c245048200743bf823d0ee6091c37c843d048a090400e877f003600e418b877907a20c7c3ba82470df20ec42808417060203ac11e8773050a09ec2a88a030c9213141bf87830352043424781ed0f0900e6122823d04821dcc12386f9003a1dfc04f83b100360c04110877700720f443bc831d0d6600d40b980bd0aae148c0324039848a090411e8773048e1be400e877f0a02006c18080390f060ec4075843d140613141bf83830eea005c3674039848a09043bb80390f0a08f43b982470df200743bf83b10a02006c20b8301082203ac142827b08fe043420c877d087a280c26283730eea0b3419d83568073091411e82410ee6091c37c801d0efe006c20b828504a2133c1e980390f0606a424784ef0b62193201cc245047a09043b982470df2140400d8285044209ec1e984cf04a2027c21e80390aa213bc2d0848f0926084c3b8818703b100e61db830101d619343288a030be202fc1bf86b3064e1dd200ec01b08220aec00d84090822068a00dc241048a091c37c801d07660ec43bd877f00361e0c23f849a8037091411e824100721e1412386f9003a0ec43bf83b30ef601e41fe83f3075a0884143827b00361c6c1f28031071a0e4436781ab0eea1df4248877304a2109c065816902c21dba01cc2450482091c37c801d07621dfc13d878e803b0914120801d0f0a00e4021401d807201c40188245048200743ba806d0f020c4402982470df208f43b9822104f602443c18427010502461b780eb07121df41eb808f8806156c05d80990136038c38d40718072014c1228241003a1dd412386f9047a1dcc1108287078e0f0c1df87770ef61dfc1bc807081070914120801d0eea0dfc01c8053048e1be411e877304420a1c0418031078e0efc3bb80710efd020e1228241047a1dcc00e877506fe01b43c083110072014c12386f901d6088413d840f01061df41c586cf011e0f7438d87690ee2124c0fc86271406027405d408f83e203ac36684c681070f5c24885f10c5e12cc23782ba80f7156c21e407181d6027c1e9817080db0a1c20e40538482091427d8785008709ec1b440398482091411e8773048e1be403d83cd003a1dd40758221050e010c35980530e36093c036865300e200e42018311035500e61208245047a1dcc12386f900f6101c202877509f61e1401c83e307d21de4058877d056e2122038c407079a091411e82410ee60a141bc837f06e61dec3c1877d03520f7c1f4848f0efe1e1426784ee80db0884143855b017a00b4036405380f603ac1f883ef07d61e143bc877d09f6039c1c040438482091411e8773048e1be403d801d0eea088405d83130ee61be403d8407079a101407585510ab6020c27b80910e36014c3bc803907ce1e143be84fb06e6100a00ec247048a090437c823d0ee60884038801d0d66023c018807b01761dcc37c803100f60f342a886490a7e13dc04180910e36093c02980d90ef2010c01c83e10efa1e143bf84cf09de0d841cf4091879a0f941f881850efd020e2a884f70a7e19242ad87730df201ec1e680eb01221df4041871b07ca0fc41f7877f0f0a1de427d8251099e13bc184839f06b6100a047c241048a091c37c823d0ee6088413d840707260e1c1ca87830efa1b3c0f8809d01761554069808f01ca1c6a04ec099031d01ee04d809f0e360f943bf401d803a01ea048c3cd0ee60fac1ef871b013a020e12780da80f70904123807680e3091c12282410df208f43b98221078e0f0c1df877f013e02ec2ab852300e2007403d40718df21ddc3598035061e01ec010806502de1d5a00dc245048201c400d8779047a1dcc12782470df2026c1d683f907660ec43bd877f07c201e4018877d07221b3c04181f101b21584069809080e3091411e82410ee6093c12386f9013609ec204841700e20edc1d887770efe004c1918321062e1dd435987810ef2109c02980db0ac605b43b5845301570da43c24071848a08f41208773048e1be404d822100e20c042088773049e026c27f80eb01b602ac50184c506fe0dd43ba877d00860c9c3bc80530d6502ae06a87728037091411e82410ee6093c12386f9013613fc075822100361df405c80e10aa2280c29f84f701b6014c35980ab0ef60dec2c184c50d9e0c1400e87748157091411e82410ee6091c37c809b00f202ac3bf83e9030b1e1426783a081730904122801b0efa091c37c83b301720e143bd40e18482091411e8773048e1be406ac09b044202ea00dc245047a09043b9824f048e1be404d84ff01d6088414383750036157c29f80d5140606c405e8381098600b43ba830706061e043bb8185078e03820d8c2870442090412282470df208f43b9809b049e006c2b0851f06ea09ec1d9877b0172101c1c8838d0d9e1dd404182b706ca123c24882ff0f0902e61228241048e1be41d8877f075a) (q (ReplayFast.packedGroup 6 0x1360ba817d09b20b54306403b927a05d4487803b009a056c19e82b30582074429a415b921e03e401d40cf86be0714067413386be07142d340f986be03b207bc1c501cd03860ba815a81930d5403e409385e205640644057837e039a026c93702ba013401d893b00ae2504049893d058e03844a385af121d03860d2869e812706fc07c813280af05d40c585f9127206740f683ce809b24ec499893d00160134487803b06be015a026c03b009a251c1a1800b012625040f4890e812706fc099803b009a251c0058197033a243c2ec835f0b5e175407b82c10ad212bc049404d8076058402689410d720d7c487404d8076013449c816103c2067425d8645067a243c1af80e082c30134099c1ed127103860f285d70d250136005803b03660134047816b037e074c487835f0d72250425d80e10f52150411e82c1004e04cc220415d927624dc01d894902ba24e40b0893d0392251c1a181888393252401d893702ba058449e893903120cf40dd869f002a01f20aec949127600ec0ae894702c2062c4a0827912790586499893b0016058449b41a5823e039a0b0c93d129200ec1ae890f0396015e02b88dc82bb2524047815d067a06cc0b5807d012a076a0aec93d034a00ea073c17505f9038619e81b30c8900660ba82db003100ee49b80e1121e076401d40e19272014401dc03b1282078c49f8337067a24cc49e8351054e24ea01dc93f03c6075c0458947066e0cf4006893b007624cc06b89428077075c49981e3127a24fc49c8337067a24dc07381bf007625040918351039224ea01dc93f03c60cdc0e6893901c2251c01d819d0332081c4a5817503c624fc19d83990256250a01dc93f03c60cdc0eb893301c2251c19e833b02ba0b04168803b02c212942dc84af092905760ba893f03c6075c49c80e7037e24cc0058337126e03844a3859d023e0cf4220849f02b9039e19d80e70335038649f81d71272078c19b8937067a24cc49e834f1276022c07041c9801607220ebc1d7126d076e12e81da83af05d44a481df127a243c1b181d681c3250409182c701c205820f7c19f03c107b60e2890e83cb27244e282bd0f56046a0f1c359128a24f404d88dc83c305d41e741df8396243a01fc1b3007d07660ba85fe83af252c0ca8944839b0d4449d414f82ea053a0e4c11b058e10d200dc01b141906f60e381c5125906c61f184ac835705d42ac41a982ea1bda01ac175068600d20d1c23d04a9063e107818c82eb0a7c14e8175133506164c484d9130105d6006829b053a262a0b8c92b124e136449740b7935e25640a288ce80ff02dc03f40fd84de03f20b4c26504ba09fc13d847282bb1294236814882a714d42e0869280b301640b840f786860fec2d240db853605240ad85690a36036a06ec7030235022e0b4833a80db06cc036405d8156176c3cc405b82a603da020c04108cd01660fa81fb032d015e14e805701ba022c29d853900b6057202bc29d00ae171c15f805d00b2077a02bc51b05ea015c4e0417385e2088a0b8c133004d05be354843a82db18740e3811f092e12bc2214169897618f425582690f1d00ee1c6803a80a306bc028860e810709fc041409b853a026a032c00900c9028614e80a080db0d54036416180160aa209ac23d0cad043625d84850482191205ec4ab07d2129a03cc0bd00f103f625684a70a4202f41f583890061015614f80550c8103d62f280aa81d70b3c2fa85f9026215fa073c2b90959038e0dd807e81c316f42b885b7138a036e08d8703039d0366146848681ab030402240d3853a05e2065c267004d02fe0cf814909c611e205ec409082e0daa05dc29f029102e60ac817481630bc4288402f853e00ba055c29d0279027e25584a704c6174a04ec0c100ed01460288196813704f417885e880a70b1c02985b281230f141ab408f8366065a044c25d04ce02b2041c0fd04d602b203dc2c701e901c629c85950111014612e8117022a07d4028406d8516005c03e406585b605142654061815e04d4059405386b21854154404b85b605142b740438246073a01cc3a30bd900d623d84e30291007611b825d0a39006e1228241003600d435983270eea00743bd83230eee0a8c19487810a0209ec1108285047a1dcc12386f900720ecc2048301082203ac0218403098e156c28c80bb087a0d1404c877f06560ea2021c2450482006c01a86b3063a1de4204827b008500d600e801b0482091412386f9047a1dcc142822104f6012c1fb80530eea0c7c18c83250eee1de43c0803507b20f540b987850efa043425187830ee2079404e824b0b19014e13d8221050a091c1208245047a1dcc00d801d00961be43bd83b30602027405d85550aae286c29480530f0201843bc83170eee00d415182dc80c3006c2048241048a09ec1ec83d507b61e143be871b021a1da417f87830ee2123c0f2822e80a70884123824504821be400e877b076608f400d827b0ee6027405d85550a320a14025803906360c843bc877707a20a8c3bf834708de126a025c6f900721dec1d98409060203ac02587810a02023a025c0610df21dec1d98301064a0c843ba877700960a8c01a8599055e204a01cc77b082e0fd41bc837b06e21dd43c1877d063e0c641938325021a1ddc3bc86b30f021e141288453017e15442ab864902da281c3b5848f084a104a00ec01b048e) (ReplayFast.packedGroup 6 0x6743d4864501b2068c19e80f280c703842a586bd03c206340a081bf040e1abc09f4035807625d40e98969006a053a015c42500c6026442f886312ea25b44b180e10ae2152c0158971033e05842e286bd039e08341058143024d00ae09e89f9001625b4431885f021a022c19e8359014e0ddc0d4801901360afc01582d705b20b1417684de80c700ec4ba81d3039a12ec07081bf0a96027c25380bd031e12c40ce825b027d014e4b0897312de25940a78625123207d44ba40518016048c02985710a3603740844045824606240ad4035841e00d2008c0110089012610e86b70f66032a01ec4d909da053a01ac39b03b500760288021003a25dc00e803c803f008448e401d8042007401a8049004200740dc805705c6018c332801f130a231c0c2898105b61f7a024c01d004201b401ac151019e0ed44f78011006a280402480c300ea0b7c24c833880db01b40ec892080db007402b814709ce04f42dd80e10a960764067806d0282045c0898107033a047c0d581570c6201e40c781a1118101e648988bd02ca2442036c8bf124e05c4228405786a627fc34f84b501c603a41218656803b033c00e81af043204540c9811f00ad007600e806d00ef00844bb406d803a00f6010806c803b014400e892303b225f200ec01d035e27bc00e81af0f6e06e408b803d0296054a01ec1b5007a045201ac21b0182020c054401d803a04dc07089c9006a080405840358cca040a00ec01d13de045408f80810372033c00e85f9022a047c010821b006a055c135826d04ca02d41cc865700ee122c19e8119066215da03bc077012e0a5c3e484a880ef01f403b807901f612a201ac21b00ae03f200ec66f019e06ec01a810f033a007405c4081810203da00ec1510152041c00e82630f2502060ec81ca806b19bc0dd819d019e020401a810f827209b413281070f2500d610d80fd037e099c13481fb015a0f041d383df094a12bc01a80e10a9626fc4c240fd81fa09c405a80ad09e6060205cc0b90292138c09e85db021e07642ec8984821f24ac1a1817108f9038e1a980e2820725ec311898681ff07c447740f7807622fc46c8929001204ba067c1b9010219bc01340b99346267c0f288cc81630764496406d83b22472010c00d00da03fc01089ab00da03fc010899f009a249a011c441021e008a036c0b100da0d5402f80b912fa17d449180f7135102e614582c100da0d5405c85f50266040c0e8812302ce033c49341d1809a2492099c91b009a25ea081c92101ee267205cc28b058201b41aa8983134217d449489b106be071431540b180be02c44d68137138a23fc0ac870b017226a2058c0b1020604cc0a78595039610e40eb8906839725ec332802e8267078c081c9b91252260c4d0819f0aea04cc0f489b08163087c0f180b10176138c02689a311ee07440e581bf03ce2694081899e816324244d3835f0162024c19e81230bea26d20f1c8d903c604dc09189250316248210fc929009a268210bc21b013a025401340b98316266a010c02100be014405c88ea82a7009c10c81988173076446c404d829e04dc4f589c902a5008610f805f044200840288223044a013405c8216809b268c02689a0844b26cc02689b0844725ec4c180b912fd08864d389b5017226ea10fc0eb00bd01360a781e309ea047c08a8113033a0504026421783b224a20e1c21b004d03ae0e18107008203aa0b7c41702dd07fe0ff8196842704f44fc82bd054a03b202dc21700b507fe19b81ff095505ae10e816a8423026c4c940e587ca0392104c157028210a2029c5bd0b8e014a086c4bb090a0434031412d804a04b2102c2f11371080e0cf818e83f307e401d408d8a1a023439f40f381e605da0fdc0b5047602ba081c4d9020506061e083a680d7087435b843700d619dc1d285aa80bf017c4ad8953030223820fac3630bed06060fd891681570604055405f830e017a0f2c343003103260f285930bae03244df41df858e05d609b89c9057a185c0ba412d85e204b20b7c4c102dd040e0cb810303bd027e25d809e82070674257847880bb0d7c02e405f929a017c4a9895b020623820d2c5ef027d040e0fa81d080bf25344ab895b0076238448b815905e2017c29681a48123040c0bc407780fa024403b42018a96112a0e9c97503a625c2032c19f09b201920fdc1d71299072e0e581d083f3060c0704103838e040a0ebc1d70c0105d60ba82a88033002400c408384fa020a01ec20100790086010869e80f30cd403c41f5837e1ada0f8c025119103de09180f683db0d8c235418b85e205640c5410383c2040c073407f867a0cb403f40b985e202e20f4c33d0be904be014812e826b1c4c0a4412f825e1b62094c129096a04d40b541e786be026a0f1c1590355077e04f819a83b727ac2ef868282eb273c0a4412f825e15da03dc17500f502e60ba80b883af05d40f340bf82ea02fa0e9c1750ad904ae0ba812a83a305d4395400382ea000a0cac1750329060e0ba8182839b05d428a41c982ea0df20bec17502f905ee0ba817a82cf05d40b341a582ea18d20b1c17502c505260ba8148828f05d40a3413d82ea04f209bc175026d04be0ba812e800b05d4002417982ea05e20c5c5cd065d06263818108818b0314011416182ea0eba0aec1450d79056e09180e6819306743218692804306ec14580210191))) (q (q (ReplayFast.packedGroup 6 0x9413d81550c6100e6070854b026e27241ac82bf0b8a08144834033804e007c006800b02ea0b040198711009a12d41ef816f06d900ce013801f00560034014814f00661c441a9835900e22492019c02b000a071449240298016077a006c02b000a007c014800d131e056c0e2891c805300140148021132100a60158005003e00a419e8033029e13d401c803f00c500e601c8004807f067c339403386a600a60158005004e00cc006810d13320cdc4cb8359132600a407a4033803e00ac00280e10a9600844ca8439123900ae002801100ee007c008813713060014015802703be25fc0c588ea805b03440bd402b801601da00fc005003a017a008c005003a017c01580270022003c4c78137007e00140c589928023001401080050022007c01381ed084a00ac4cb815b037e07fc1ac8211007d007e015801f000900ae002800b004e014409b80e1005600b4004803b030600fa016c027000a233c01f818b11a100ae013800b000a05d416080db023e03842b8813d0066014400e802d008206740d3810b028202dc0c8803b00561ada020c13d086e064401d40118252001401380111366014401cc021132900460948039136e10dc0ce86b7043a001400e8021006600244ca88d302d201e4025805900de0b04008403982520014013803b0042265400580ab007d009e002801d12ae00e401081291316268c0208009133e009c4664041800a00744ab80390042262c00581f9007d00e64bd8005026e271447b89210c02268201ac009007500a61608137138a053c31281470c1613ac0e3816d032a117c15b845a804f002c0a48569028a0b6c00c810b08ea05ea012c1d50c3d006e3c583670361005e0ce807e802b0724070401391b2009445f4011818a10fa004c009001f00840024009801e027428680090182016c022821b002201241ab81b70085004620283bb00c1003e0048081012a016c00b80448013003c1a4834d01820054004804700d200c41d2813b0505002600780c1069a0d4400a80110082004c16f840900c20cd401a800904de12b416a805f067a04dc1bb89c9132623bc48e899702e6262a009c353069200d40608677015e08e41d28013029a085c0398110802b003c1a683510b3e005416f4011818205440088112802f05340e1401581aa0c8c2cf400f806a00e401480c10a1a1c4425a800f008e0bdc16a80ef002a1cfc0fe801707be0db43ce800d010206740a0801b029a0d6402f805b004e092410d80830cee031c002804f0cca014c2b589c9057e25ea029c6bd020a25e2027c71106b20034016804f00ae014c47780cd1201015e4d880cd1325014e0ac825305e2024c37d8797038204842be404f809e24844d0815901e1013e47e88f902c623ea01cc0c102a228042cf800d0072136a01ac06b006901262078407074e0182022c0c1050619dc1f283a707760ef4286800f008d00d6060821d01be19dc1f283a707760ef439f859f035a0534024402b8852021421f4029811a030439f827b046e01e2004c0c1011207540fb81f3013900160028969001200d44b04009800a25a40298965030e00ac4a688e5001225ac022807a800b0014014896280130024027896880a700344b140098012015c4b84009809e00244b4404f814a25b4075896302621a7c0f28970807b067c09a4005800a246201ac12912e200260048974805300344b4803512c9002601e896c800b23944b28005004a00a4461803b00ce0cf41a189710c7e1cfc4a681b300550016472807d06be00144618009025a25ba002c34312e20cf4029897306be022c05380050b2e171c2f1896b0c8a06740d989610146013c0c683990bc200ea045c00b0c7e253203ec8e500cf0d7c033812512dd019e2e1848d12c900f6033808b001a258c03e803d035206742fc894c811700344b1814f0c7213d409e85bb026e14dc26c89650656218c42f82c705860b144b5807d007a11dc0ce81eb0bf223944a6870d01ae0b644b08199032e081c0df812b09a60f4c26384c51436141425b839d0b52246203ec00d12c6038419e807d054a0a8c0be8141020e25340a288c311ca060c01d850d0103003c06a407d826e27244b282bd06b20cda033c00d12c625944b5807b00ce239203cc0b301ca02b2033c965008b0bc44b74043804e019c0a680d4807f2414006890311ca00fc09b89c5120e007403e805f032e06fc07389c1121200fc483807d0332081c0a386370292181c03c84d90202134c22a844c807f00fc00688e50252010c0df8045010223e2022c01d02b6017a021c907032e01140ce807d003a017c0a485690116010c479408b803a017c47c88f10016034a022c197003a017c000808f120e01f40a48569008a2432040c01d00be240402888ee80fb0674484807991ca007402f84d9027a00f40a480e1028e27e419e84e30a3618dc19c833708f20e641ac837b025613441038251033606fc03c88ed057a046c4e0811d057e0c14165812108b2057c2e44079807a0cf419c83990256081c0cd81bf0292038428d8569003a017c35e8141034900ce10a803280eb232c01288f480db2354012890a80c700844cc405382f20d74109404d86a60432015c96112de2594015800d12d200d60268918805700ac4b1813d13f225ac3ca88e48057014c015803512c625b44b48433017625c42b484bb00c6) (ReplayFast.packedGroup 4 0x4c008800b00bd004600f80030022008c00c803a80470034008803b0c8e13a200cc0e102fe242402e88d8802305242b48005086e1adc0ce81bf00221af2009c013002b00344be80030cca00bc48d4013800a007402f80130006002c00c801b11b2005401a401b800a006c0a7401980460382009c013001a0014274802500da075c47f40138006002c0028055029e0064076833d002607140384019804e0d7c4938433029215a449380191255009e0018005027a27e409b88d111761e540c588ce8047003447f81c90069006600c833d00450096006892280470b6c0a2802d02b9006e1af80f9038a0cf40384003800a0084006899b0006262c002813d0036002c01a81dd11ed000e4c58023001604f4466800311ed008e002801b803a255a008c2090a5d00360138005003a007c015800d006603842a58011005226cc4da801b040600d200dc9b3016e00f2008c01f001a002c0138011058205d2008c005006600ac00881bd01ce047c21f878700450046002801f005600cc00680e10a9600440e2892b125e249c0328203006a22fa008c0050022007c019802701ce047c015814f087e110425784bf097a006c19b835900e224ac0b880be8037001400d852f02ae0d3401c80250675006e204801b046a1072012c005003a1184018800908d2)) (q (ReplayFast.packedGroup 3 0x2652003c011000a00540018007097600240e2835f01910026007800b1239001e001803b000a004400f800b001e006c0038123123d001e002801f0016003c0088137138a002400c86d900ea232c00380548033003c00588ee802b00140108015000a00740058954802b0064008c0110029006600c803b000a0084005800901fe024200cc0050042002c4cb4011800a008400588ef001a004c0088003001605ac01b891d0a920bc44c94013801a002c4c64011801a002c00788ef131a266443f8883132a2474001813d0bb614cc1af802f00ba03e419982eb05de00ec19f83410732100c38a8547018e021a005c005003a) (ReplayFast.packedGroup 2 0x3001a00440008005000e02840044001800a008400589990002003400880070736083c070813d02ee14f42a585db031a005c199400d800a00840094007801a001c005800f1319001e007800b123a001c0088005001e007c00581c503de)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16145 : (runProg 6 (evenMask 217) (s16145,get4 s16145 0) p16145).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  intro h3 h9 h37 h50 h51 h57 h68 h69 h73 h74 h85 h117
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have u4 := (R u68 Z141 68)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u117 (R u113 Z2507 113) 117)
  have u115 := (R u117 (R u113 Z2511 113) 117)
  have u121 := (R u117 (R u113 Z2515 113) 117)
  have u97 := (R u117 (R u113 Z2516 113) 117)
  have u81 := (R u117 (R u113 Z2517 113) 117)
  have u53 := (R u117 Z2681 117)
  have u118 := (R u117 (R u113 (R u85 Z2714 85) 113) 117)
  have u119 := (R u117 (R u113 (R u85 Z2720 85) 113) 117)
  have u125 := (R u117 (R u113 (R u85 Z2725 85) 113) 117)
  have u101 := (R u117 (R u113 (R u85 Z2726 85) 113) 117)
  have u67 := (R (R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81) u97 97)
  have u71 := (R u68 (R u67 (R u65 Z115 65) 67) 68)
  have u75 := (R u68 (R u67 (R u65 Z116 65) 67) 68)
  have u83 := (R u68 (R u67 (R u65 Z117 65) 67) 68)
  have u99 := (R u68 (R u67 (R u65 Z118 65) 67) 68)
  have good : Claims4 f s16145 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5871,(R u1 Z4 1),(R u1 Z4 1)⟩,(R u96 Z1456 96),(R u48 Z2467 48),Z3774⟩,⟨⟨Z518,(R (R Z6538 u37 37) u101 101),Z518,Z518⟩,(R u96 Z1646 96),Z2985,Z4493⟩,⟨⟨Z894,(R (R (R Z7146 u37 37) u71 71) u101 101),Z894,Z894⟩,Z2030,(R u48 (R u32 Z3284 32) 48),Z5132⟩,⟨⟨(R u96 Z1244 96),(R (R (R Z7707 u37 37) u101 101) u118 118),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u48 Z2260 48),Z3514,Z5439⟩⟩,⟨⟨⟨(R u68 Z187 68),Z6092,(R u68 Z187 68),(R u68 Z187 68)⟩,Z1519,(R u112 Z2487 112),Z3848⟩,⟨⟨Z632,(R (R (R Z6616 u37 37) u101 101) u119 119),Z632,Z632⟩,Z1712,Z3035,Z4717⟩,⟨⟨Z990,(R (R (R (R Z7362 u37 37) u75 75) u99 99) u101 101),Z990,Z990⟩,(R u112 Z2070 112),Z3333,Z5236⟩,⟨⟨(R Z1328 u10 10),(R (R (R (R Z7772 u37 37) u99 99) u101 101) u119 119),(R Z1328 u10 10),(R Z1328 u10 10)⟩,(R Z2319 u37 37),Z3589,Z5624⟩⟩,⟨⟨⟨Z289,(R Z6272 u75 75),Z289,Z289⟩,(R u96 Z1558 96),(R (R Z2678 u114 114) u115 115),Z3875⟩,⟨⟨(R u74 Z702 74),(R (R Z6931 u75 75) u125 125),(R u74 Z702 74),(R u74 Z702 74)⟩,Z1818,Z3092,Z4904⟩,⟨⟨Z1095,(R (R Z7462 u37 37) u101 101),Z1095,Z1095⟩,Z2142,Z3434,Z5272⟩,⟨Z1362,(R u112 Z2378 112),Z3644,Z5728⟩⟩,⟨⟨⟨Z353,(R (R (R Z6418 u37 37) u83 83) u101 101),Z353,Z353⟩,(R u96 Z1601 96),Z2841,Z4181⟩,⟨⟨(R Z773 u75 75),(R (R (R Z7087 u37 37) u71 71) u101 101),(R Z773 u75 75),(R Z773 u75 75)⟩,(R Z1972 u101 101),(R (R Z3205 u118 118) u125 125),Z5060⟩,⟨⟨(R (R (R Z1199 u71 71) u83 83) u119 119),(R (R (R Z7580 u37 37) u83 83) u101 101),(R (R (R Z1199 u71 71) u83 83) u119 119),(R (R (R Z1199 u71 71) u83 83) u119 119)⟩,Z2205,Z3463,Z5370⟩,⟨(R u32 Z1418 32),(R u112 Z2429 112),Z3719,Z5801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z5951 u125 125),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1472,(R u112 Z2474 112),Z3813⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R (R (R Z6572 u37 37) u99 99) u101 101),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,(R u96 Z1650 96),(R (R Z2996 u114 114) u121 121),Z4601⟩,⟨⟨(R Z907 u50 50),(R (R (R (R Z7151 u37 37) u71 71) u101 101) u125 125),(R Z907 u50 50),(R Z907 u50 50)⟩,(R u48 Z2039 48),(R u112 (R u96 Z3310 96) 112),Z5146⟩,⟨⟨Z1255,(R (R (R Z7711 u37 37) u101 101) u125 125),Z1255,Z1255⟩,(R u112 Z2274 112),Z3538,Z5459⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z6128 u71 71),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u32 Z1523 32),Z2646,Z3860⟩,⟨⟨(R Z643 u9 9),(R Z6640 u119 119),(R Z643 u9 9),(R Z643 u9 9)⟩,(R Z1736 u50 50),(R Z3048 u121 121),Z4773⟩,⟨⟨(R Z1015 u4 4),(R (R (R (R Z7373 u37 37) u75 75) u101 101) u119 119),(R Z1015 u4 4),(R Z1015 u4 4)⟩,(R u112 Z2076 112),Z3366,Z5253⟩,⟨⟨Z1337,(R (R Z7797 u37 37) u101 101),Z1337,Z1337⟩,(R Z2343 u101 101),Z3615,Z5679⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z6315 u99 99),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1572,Z2750,Z3880⟩,⟨⟨Z735,(R (R Z6993 u37 37) u101 101),Z735,Z735⟩,(R Z1843 u4 4),Z3108,Z4926⟩,⟨⟨(R Z1117 u21 21),(R (R Z7466 u37 37) u101 101),(R Z1117 u21 21),(R Z1117 u21 21)⟩,(R u74 Z2166 74),Z3443,Z5298⟩,⟨Z1376,(R u112 Z2389 112),Z3652,Z5742⟩⟩,⟨⟨⟨(R u68 Z392 68),(R Z6428 u83 83),(R u68 Z392 68),(R u68 Z392 68)⟩,(R u96 Z1605 96),Z2885,Z4237⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R (R Z7106 u71 71) u83 83) u125 125),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R Z1976 u118 118),(R Z3210 u118 118),Z5064⟩,⟨⟨(R u32 Z1210 32),(R (R (R Z7605 u37 37) u83 83) u101 101),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R Z2236 u99 99),Z3488,Z5414⟩,⟨(R u32 Z1425 32),(R u112 Z2433 112),Z3758,Z5828⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z173 67) 68),Z6058,(R u68 (R u67 Z173 67) 68),(R u68 (R u67 Z173 67) 68)⟩,(R Z1487 u21 21),(R u112 Z2478 112),Z3826⟩,⟨⟨(R Z590 u4 4),(R (R Z6588 u99 99) u119 119),(R Z590 u4 4),(R Z590 u4 4)⟩,(R u96 Z1654 96),Z3005,Z4633⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R Z7301 u75 75),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,(R u48 Z2047 48),Z3320,Z5186⟩,⟨⟨Z1281,(R (R (R Z7743 u37 37) u101 101) u118 118),Z1281,Z1281⟩,(R u112 Z2281 112),Z3553,Z5507⟩⟩,⟨⟨⟨Z260,(R Z6148 u71 71),Z260,Z260⟩,(R u32 Z1533 32),(R (R Z2652 u50 50) u51 51),Z3864⟩,⟨⟨(R Z668 u69 69),(R Z6680 u118 118),(R Z668 u69 69),(R Z668 u69 69)⟩,(R (R (R Z1761 u66 66) u97 97) u114 114),Z3054,Z4793⟩,⟨⟨(R u68 Z1031 68),(R Z7398 u83 83),(R u68 Z1031 68),(R u68 Z1031 68)⟩,(R (R Z2108 u9 9) u57 57),Z3394,Z5260⟩,⟨⟨Z1342,(R (R (R Z7804 u37 37) u101 101) u119 119),Z1342,Z1342⟩,(R u48 Z2352 48),Z3619,Z5697⟩⟩,⟨⟨⟨Z308,Z6340,Z308,Z308⟩,(R u32 Z1576 32),(R (R Z2759 u50 50) u53 53),Z3885⟩,⟨⟨Z740,(R (R (R Z7012 u37 37) u101 101) u119 119),Z740,Z740⟩,(R u68 Z1863 68),(R (R Z3126 u53 53) u57 57),Z4993⟩,⟨⟨(R u85 Z1127 85),(R (R Z7500 u83 83) u125 125),(R u85 Z1127 85),(R u85 Z1127 85)⟩,(R u74 Z2171 74),Z3451,Z5306⟩,⟨Z1390,(R u48 Z2403 48),Z3675,Z5746⟩⟩,⟨⟨⟨(R u74 Z498 74),(R Z6498 u99 99),(R u74 Z498 74),(R u74 Z498 74)⟩,Z1624,Z2958,Z4349⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z7131 u71 71),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z1996,Z3236,Z5069⟩,⟨⟨(R u32 Z1219 32),(R (R (R Z7609 u37 37) u83 83) u101 101),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u48 Z2243 48),Z3496,Z5431⟩,⟨(R u32 Z1432 32),(R u112 Z2437 112),Z3762,Z5849⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z177 67) 68),Z6074,(R u68 (R u67 Z177 67) 68),(R u68 (R u67 Z177 67) 68)⟩,(R u85 Z1503 85),(R u112 Z2482 112),Z3831⟩,⟨⟨Z618,(R (R Z6604 u37 37) u101 101),Z618,Z618⟩,(R u96 Z1658 96),(R (R Z3023 u51 51) u57 57),Z4697⟩,⟨⟨(R (R Z959 u3 3) u51 51),(R (R (R (R Z7324 u37 37) u75 75) u83 83) u101 101),(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,(R u112 Z2061 112),Z3327,Z5203⟩,⟨⟨(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z7747 u37 37) u101 101) u125 125),(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,Z2295,Z3561,Z5565⟩⟩,⟨⟨⟨Z265,(R (R Z6166 u71 71) u125 125),Z265,Z265⟩,(R u96 Z1547 96),Z2674,Z3870⟩,⟨⟨(R Z692 u10 10),(R Z6710 u125 125),(R Z692 u10 10),(R Z692 u10 10)⟩,(R Z1786 u51 51),Z3078,Z4854⟩,⟨⟨(R u117 (R u85 Z1072 85) 117),(R (R Z7436 u37 37) u101 101),(R u117 (R u85 Z1072 85) 117),(R u117 (R u85 Z1072 85) 117)⟩,(R (R (R Z2134 u73 73) u97 97) u121 121),Z3427,Z5264⟩,⟨⟨(R u74 Z1350 74),(R (R (R Z7812 u37 37) u101 101) u119 119),(R u74 Z1350 74),(R u74 Z1350 74)⟩,(R u48 Z2364 48),Z3637,Z5712⟩⟩,⟨⟨⟨Z315,(R Z6406 u83 83),Z315,Z315⟩,(R u32 Z1581 32),Z2807,Z4017⟩,⟨⟨Z747,(R (R (R (R Z7060 u37 37) u71 71) u75 75) u101 101),Z747,Z747⟩,Z1941,Z3163,Z5028⟩,⟨⟨Z1167,(R (R Z7540 u37 37) u101 101),Z1167,Z1167⟩,Z2189,Z3456,Z5362⟩,⟨(R Z1409 u75 75),(R u48 Z2409 48),Z3703,Z5785⟩⟩,⟨⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z6512,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,(R u32 Z1642 32),(R (R Z2968 u50 50) u57 57),Z4401⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z7139 u71 71) u99 99),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R (R (R (R Z2026 u71 71) u99 99) u101 101) u119 119),Z3264,Z5089⟩,⟨⟨(R u96 Z1236 96),Z7691,(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u48 Z2253 48),Z3506,Z5435⟩,⟨(R u96 Z1446 96),(R u48 Z2461 48),Z3767,Z5862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z5872,(R u1 Z13 1),(R u1 Z13 1)⟩,(R u96 Z1457 96),(R u48 Z2471 48),Z3793⟩,⟨⟨Z519,(R (R Z6539 u37 37) u101 101),Z519,Z519⟩,(R u96 Z1647 96),Z2988,Z4511⟩,⟨⟨Z897,(R (R (R (R Z7147 u37 37) u71 71) u101 101) u118 118),Z897,Z897⟩,(R u48 Z2032 48),(R u112 (R u96 Z3300 96) 112),Z5137⟩,⟨⟨(R u96 Z1245 96),(R (R (R Z7708 u37 37) u101 101) u119 119),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u48 Z2261 48),Z3515,Z5440⟩⟩,⟨⟨⟨(R u68 (R Z193 u66 66) 68),(R Z6114 u71 71),(R u68 (R Z193 u66 66) 68),(R u68 (R Z193 u66 66) 68)⟩,(R u32 Z1520 32),(R (R (R (R (R u49 Z2505 49) u50 50) u51 51) u53 53) u57 57),Z3854⟩,⟨⟨Z633,(R (R Z6624 u37 37) u101 101),Z633,Z633⟩,Z1723,Z3044,Z4745⟩,⟨⟨Z993,(R (R (R Z7370 u37 37) u75 75) u101 101),Z993,Z993⟩,(R u112 Z2071 112),Z3335,Z5242⟩,⟨⟨(R Z1333 u10 10),(R (R (R Z7773 u37 37) u99 99) u101 101),(R Z1333 u10 10),(R Z1333 u10 10)⟩,Z2328,Z3591,Z5649⟩⟩,⟨⟨⟨Z293,(R (R Z6276 u75 75) u118 118),Z293,Z293⟩,(R u96 Z1559 96),(R Z2680 u114 114),Z3877⟩,⟨⟨(R u74 Z715 74),(R (R (R Z6963 u37 37) u83 83) u101 101),(R u74 Z715 74),(R u74 Z715 74)⟩,Z1819,Z3101,Z4910⟩,⟨⟨Z1108,(R (R (R Z7463 u37 37) u101 101) u118 118),Z1108,Z1108⟩,Z2144,Z3436,Z5280⟩,⟨Z1371,(R u112 Z2386 112),Z3647,Z5733⟩⟩,⟨⟨⟨Z377,(R (R (R Z6419 u37 37) u83 83) u101 101),Z377,Z377⟩,(R u96 Z1602 96),Z2864,Z4197⟩,⟨⟨(R Z774 u71 71),(R Z7088 u71 71),(R Z774 u71 71),(R Z774 u71 71)⟩,(R (R Z1973 u101 101) u118 118),(R (R Z3206 u118 118) u125 125),Z5061⟩,⟨⟨Z1201,(R (R (R Z7589 u37 37) u83 83) u101 101),Z1201,Z1201⟩,Z2209,Z3464,Z5381⟩,⟨(R u32 Z1419 32),(R u112 Z2430 112),Z3733,Z5813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z6030 u71 71),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1473,(R u112 Z2475 112),Z3820⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z6580 u99 99),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,(R u96 Z1651 96),(R (R Z2997 u114 114) u121 121),Z4605⟩,⟨⟨(R Z908 u50 50),(R (R Z7154 u71 71) u119 119),(R Z908 u50 50),(R Z908 u50 50)⟩,(R u48 Z2041 48),Z3317,Z5147⟩,⟨⟨(R (R Z1278 u9 9) u57 57),(R (R (R Z7733 u37 37) u99 99) u101 101),(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,(R u112 Z2275 112),Z3539,Z5480⟩⟩,⟨⟨⟨(R (R Z218 u21 21) u37 37),(R (R Z6136 u71 71) u99 99),(R (R Z218 u21 21) u37 37),(R (R Z218 u21 21) u37 37)⟩,(R u32 Z1530 32),Z2647,Z3861⟩,⟨⟨(R Z644 u9 9),(R Z6656 u118 118),(R Z644 u9 9),(R Z644 u9 9)⟩,(R Z1737 u50 50),(R (R Z3049 u115 115) u121 121),Z4775⟩,⟨⟨(R u68 Z1027 68),(R (R (R Z7374 u37 37) u75 75) u101 101),(R u68 Z1027 68),(R u68 Z1027 68)⟩,Z2083,Z3384,Z5257⟩,⟨⟨Z1338,(R (R (R Z7798 u37 37) u101 101) u118 118),Z1338,Z1338⟩,(R (R Z2345 u101 101) u125 125),Z3616,Z5686⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z6318 u37 37) u101 101),(R Z297 u69 69),(R Z297 u69 69)⟩,(R u32 Z1573 32),Z2754,Z3881⟩,⟨⟨Z736,(R Z6997 u119 119),Z736,Z736⟩,(R Z1844 u4 4),Z3109,Z4931⟩,⟨⟨(R u85 Z1122 85),(R (R (R Z7467 u37 37) u101 101) u125 125),(R u85 Z1122 85),(R u85 Z1122 85)⟩,Z2168,Z3446,Z5303⟩,⟨Z1380,(R u112 Z2390 112),Z3653,Z5743⟩⟩,⟨⟨⟨Z395,(R (R Z6432 u83 83) u118 118),Z395,Z395⟩,(R u96 Z1606 96),(R (R Z2890 u118 118) u119 119),Z4249⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R (R Z7120 u37 37) u71 71) u101 101),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z1984,Z3222,Z5066⟩,⟨⟨(R u32 Z1215 32),(R (R (R Z7606 u37 37) u83 83) u101 101),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R (R Z2237 u75 75) u99 99),Z3489,Z5416⟩,⟨(R u32 Z1426 32),(R u112 Z2434 112),Z3759,Z5833⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z174 67) 68),Z6063,(R u68 (R u67 Z174 67) 68),(R u68 (R u67 Z174 67) 68)⟩,Z1489,(R u112 Z2479 112),Z3828⟩,⟨⟨(R (R Z591 u4 4) u10 10),(R Z6596 u99 99),(R (R Z591 u4 4) u10 10),(R (R Z591 u4 4) u10 10)⟩,(R u96 Z1655 96),Z3006,Z4645⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R (R Z7302 u75 75) u118 118),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,(R u48 Z2048 48),Z3323,Z5189⟩,⟨⟨(R (R Z1301 u73 73) u81 81),(R (R (R Z7744 u37 37) u101 101) u119 119),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,(R u112 Z2285 112),Z3555,Z5508⟩⟩,⟨⟨⟨Z261,(R (R Z6156 u71 71) u119 119),Z261,Z261⟩,(R u32 Z1534 32),Z2671,Z3866⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R (R Z6686 u118 118) u125 125),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,(R (R (R Z1762 u66 66) u97 97) u114 114),Z3073,Z4800⟩,⟨⟨(R u68 Z1034 68),(R (R Z7403 u37 37) u101 101),(R u68 Z1034 68),(R u68 Z1034 68)⟩,(R (R Z2109 u9 9) u57 57),Z3395,Z5261⟩,⟨⟨(R u74 Z1343 74),(R (R Z7805 u37 37) u101 101),(R u74 Z1343 74),(R u74 Z1343 74)⟩,(R u48 Z2361 48),Z3620,Z5704⟩⟩,⟨⟨⟨Z309,(R Z6366 u99 99),Z309,Z309⟩,(R u32 Z1578 32),Z2795,Z3886⟩,⟨⟨Z741,(R (R Z7013 u37 37) u101 101),Z741,Z741⟩,(R Z1865 u99 99),(R (R Z3127 u53 53) u57 57),Z5001⟩,⟨⟨(R u85 Z1129 85),(R (R Z7514 u37 37) u101 101),(R u85 Z1129 85),(R u85 Z1129 85)⟩,(R u74 Z2172 74),Z3452,Z5309⟩,⟨Z1399,(R u48 Z2404 48),Z3686,Z5747⟩⟩,⟨⟨⟨(R u74 Z501 74),(R (R Z6502 u37 37) u101 101),(R u74 Z501 74),(R u74 Z501 74)⟩,(R u32 Z1628 32),Z2959,Z4353⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z7132 u71 71) u118 118),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z2002,Z3256,Z5070⟩,⟨⟨(R u32 Z1221 32),(R (R (R Z7610 u37 37) u83 83) u101 101),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u48 Z2247 48),Z3500,Z5432⟩,⟨(R u96 Z1440 96),(R u48 Z2456 48),Z3763,Z5855⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),Z6076,(R u68 Z184 68),(R u68 Z184 68)⟩,(R u85 Z1506 85),(R u112 Z2483 112),Z3832⟩,⟨⟨Z621,(R (R Z6608 u37 37) u101 101),Z621,Z621⟩,(R u49 (R u1 Z1669 1) 49),(R (R Z3025 u51 51) u57 57),Z4701⟩,⟨⟨(R (R Z960 u3 3) u51 51),(R (R (R Z7345 u37 37) u75 75) u101 101),(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,(R u112 Z2064 112),Z3328,Z5209⟩,⟨⟨(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z7769 u37 37) u99 99) u101 101),(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,Z2314,Z3564,Z5586⟩⟩,⟨⟨⟨Z267,(R (R Z6168 u71 71) u125 125),Z267,Z267⟩,(R u96 Z1548 96),(R (R Z2675 u114 114) u115 115),Z3871⟩,⟨⟨(R Z694 u10 10),(R (R (R Z6893 u37 37) u71 71) u101 101),(R Z694 u10 10),(R Z694 u10 10)⟩,(R (R Z1788 u3 3) u51 51),Z3080,Z4875⟩,⟨⟨(R u117 (R u85 Z1077 85) 117),(R (R Z7445 u37 37) u101 101),(R u117 (R u85 Z1077 85) 117),(R u117 (R u85 Z1077 85) 117)⟩,(R (R (R Z2135 u73 73) u97 97) u121 121),Z3428,Z5265⟩,⟨⟨(R u74 Z1353 74),(R (R (R (R Z7814 u37 37) u101 101) u119 119) u125 125),(R u74 Z1353 74),(R u74 Z1353 74)⟩,(R u112 Z2375 112),Z3639,Z5713⟩⟩,⟨⟨⟨Z316,(R (R Z6414 u83 83) u99 99),Z316,Z316⟩,(R u32 Z1582 32),(R (R Z2808 u51 51) u53 53),Z4029⟩,⟨⟨Z748,(R (R Z7069 u71 71) u83 83),Z748,Z748⟩,Z1943,Z3181,Z5053⟩,⟨⟨(R Z1169 u21 21),(R (R (R Z7542 u37 37) u101 101) u119 119),(R Z1169 u21 21),(R Z1169 u21 21)⟩,Z2192,Z3458,Z5363⟩,⟨(R (R Z1411 u75 75) u83 83),(R u48 Z2410 48),Z3704,Z5787⟩⟩,⟨⟨⟨(R u74 (R Z508 u73 73) 74),(R Z6516 u118 118),(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,(R u96 Z1643 96),(R (R Z2970 u50 50) u57 57),Z4405⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z7140 u71 71) u99 99) u118 118),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R (R (R Z2027 u71 71) u101 101) u119 119),(R u48 (R u32 Z3274 32) 48),Z5107⟩,⟨⟨(R u96 Z1238 96),(R (R (R Z7697 u37 37) u99 99) u101 101),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u48 Z2254 48),Z3509,Z5436⟩,⟨(R u96 Z1450 96),(R u48 Z2462 48),Z3769,Z5865⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u9 9),Z5930,(R (R (R u1 Z18 1) u3 3) u9 9),(R (R (R u1 Z18 1) u3 3) u9 9)⟩,(R u96 Z1458 96),(R u112 Z2472 112),Z3794⟩,⟨⟨Z531,Z6548,Z531,Z531⟩,(R u96 Z1648 96),(R (R Z2993 u114 114) u121 121),Z4533⟩,⟨⟨(R Z905 u50 50),(R (R (R (R Z7148 u37 37) u71 71) u101 101) u119 119),(R Z905 u50 50),(R Z905 u50 50)⟩,(R u48 Z2035 48),(R u112 (R u96 Z3306 96) 112),Z5143⟩,⟨⟨(R u96 Z1247 96),(R (R Z7709 u37 37) u101 101),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u112 Z2269 112),Z3528,Z5442⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z6119 u71 71) u83 83),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u32 Z1521 32),Z2628,Z3855⟩,⟨⟨Z634,(R (R (R Z6626 u37 37) u101 101) u125 125),Z634,Z634⟩,Z1727,(R (R Z3046 u115 115) u121 121),Z4751⟩,⟨⟨(R Z1010 u4 4),(R (R (R Z7371 u37 37) u75 75) u101 101),(R Z1010 u4 4),(R Z1010 u4 4)⟩,(R u112 Z2073 112),Z3337,Z5247⟩,⟨⟨Z1335,(R (R (R Z7774 u37 37) u99 99) u101 101),Z1335,Z1335⟩,Z2334,Z3613,Z5658⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R Z6290 u75 75) u125 125),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R u96 Z1560 96),Z2748,Z3878⟩,⟨⟨Z721,(R (R Z6967 u83 83) u119 119),Z721,Z721⟩,Z1820,Z3103,Z4915⟩,⟨⟨Z1114,(R (R (R Z7464 u37 37) u101 101) u119 119),Z1114,Z1114⟩,(R Z2158 u10 10),Z3437,Z5284⟩,⟨Z1374,(R u112 Z2387 112),Z3649,Z5738⟩⟩,⟨⟨⟨(R Z379 u4 4),(R (R (R Z6420 u37 37) u83 83) u101 101),(R Z379 u4 4),(R Z379 u4 4)⟩,(R u96 Z1603 96),Z2865,Z4221⟩,⟨⟨(R (R Z775 u71 71) u75 75),(R (R (R (R Z7099 u37 37) u71 71) u83 83) u101 101),(R (R Z775 u71 71) u75 75),(R (R Z775 u71 71) u75 75)⟩,(R (R Z1974 u101 101) u118 118),(R Z3207 u125 125),Z5062⟩,⟨⟨(R u32 Z1206 32),(R (R (R (R Z7597 u37 37) u83 83) u99 99) u101 101),(R u32 Z1206 32),(R u32 Z1206 32)⟩,Z2214,Z3465,Z5389⟩,⟨(R u32 Z1420 32),(R u112 Z2431 112),Z3735,Z5815⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u4 4) u10 10),Z6046,(R (R Z61 u4 4) u10 10),(R (R Z61 u4 4) u10 10)⟩,Z1479,(R u112 Z2476 112),Z3821⟩,⟨⟨Z565,(R (R Z6582 u99 99) u118 118),Z565,Z565⟩,(R u96 Z1652 96),(R Z2998 u114 114),Z4613⟩,⟨⟨Z920,(R (R Z7158 u71 71) u118 118),Z920,Z920⟩,(R u48 Z2044 48),Z3318,Z5164⟩,⟨⟨(R (R Z1279 u9 9) u57 57),(R (R Z7741 u37 37) u101 101),(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,(R u112 Z2279 112),Z3540,Z5501⟩⟩,⟨⟨⟨Z247,(R (R (R Z6138 u37 37) u71 71) u101 101),Z247,Z247⟩,(R u32 Z1531 32),Z2648,Z3862⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z6664,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,Z1749,(R (R Z3051 u115 115) u121 121),Z4778⟩,⟨⟨Z1028,(R (R (R Z7375 u37 37) u75 75) u101 101),Z1028,Z1028⟩,Z2084,Z3385,Z5258⟩,⟨⟨(R u74 Z1339 74),(R (R (R Z7799 u37 37) u101 101) u119 119),(R u74 Z1339 74),(R u74 Z1339 74)⟩,Z2348,Z3617,Z5692⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z6320 u37 37) u101 101),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u32 Z1574 32),(R (R Z2756 u50 50) u53 53),Z3882⟩,⟨⟨Z737,(R (R (R Z7001 u37 37) u99 99) u101 101),Z737,Z737⟩,Z1856,Z3115,Z4932⟩,⟨⟨(R u85 Z1124 85),(R (R (R Z7493 u37 37) u83 83) u101 101),(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R u74 Z2169 74),Z3447,Z5304⟩,⟨Z1381,Z2401,Z3656,Z5744⟩⟩,⟨⟨⟨(R Z403 u71 71),(R (R Z6436 u83 83) u119 119),(R Z403 u71 71),(R Z403 u71 71)⟩,(R u96 Z1607 96),(R Z2892 u118 118),Z4293⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z7128 u71 71) u99 99),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z1994,Z3228,Z5067⟩,⟨⟨(R u32 Z1216 32),(R (R (R (R Z7607 u37 37) u83 83) u101 101) u118 118),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R (R Z2240 u75 75) u99 99),Z3491,Z5417⟩,⟨(R u32 Z1430 32),(R u112 Z2435 112),Z3760,Z5834⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z175 67) 68),(R Z6066 u99 99),(R u68 (R u67 Z175 67) 68),(R u68 (R u67 Z175 67) 68)⟩,(R u85 Z1497 85),(R u112 Z2480 112),Z3829⟩,⟨⟨(R u74 (R u68 Z605 68) 74),(R (R Z6600 u99 99) u125 125),(R u74 (R u68 Z605 68) 74),(R u74 (R u68 Z605 68) 74)⟩,(R u96 Z1656 96),Z3009,Z4673⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R (R Z7307 u75 75) u83 83),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,(R u48 Z2050 48),Z3325,Z5192⟩,⟨⟨(R (R Z1302 u81 81) u121 121),(R (R Z7745 u37 37) u101 101),(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,(R u112 Z2286 112),Z3559,Z5531⟩⟩,⟨⟨⟨Z262,(R Z6160 u71 71),Z262,Z262⟩,(R u32 Z1535 32),Z2672,Z3868⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R Z6696 u119 119),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,(R (R (R Z1763 u66 66) u97 97) u114 114),Z3075,Z4843⟩,⟨⟨(R Z1037 u83 83),(R Z7407 u119 119),(R Z1037 u83 83),(R Z1037 u83 83)⟩,Z2110,Z3397,Z5262⟩,⟨⟨(R u74 Z1347 74),(R (R (R Z7807 u37 37) u101 101) u125 125),(R u74 Z1347 74),(R u74 Z1347 74)⟩,(R u48 Z2362 48),Z3632,Z5706⟩⟩,⟨⟨⟨Z310,(R (R Z6370 u37 37) u101 101),Z310,Z310⟩,(R u32 Z1579 32),Z2796,Z3981⟩,⟨⟨Z742,(R Z7018 u119 119),Z742,Z742⟩,Z1924,(R (R Z3130 u53 53) u57 57),Z5007⟩,⟨⟨(R Z1147 u118 118),(R (R Z7523 u37 37) u101 101),(R Z1147 u118 118),(R Z1147 u118 118)⟩,(R u74 Z2182 74),Z3454,Z5312⟩,⟨(R (R Z1407 u75 75) u83 83),(R u48 Z2406 48),Z3697,Z5760⟩⟩,⟨⟨⟨(R u74 Z504 74),(R (R Z6504 u37 37) u101 101),(R u74 Z504 74),(R u74 Z504 74)⟩,(R u32 Z1633 32),Z2965,Z4361⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z7133 u71 71) u119 119),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R (R (R Z2024 u99 99) u101 101) u119 119),(R Z3260 u125 125),Z5071⟩,⟨⟨(R u96 Z1229 96),(R (R (R (R Z7611 u37 37) u83 83) u101 101) u125 125),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u48 Z2248 48),Z3503,Z5433⟩,⟨(R u96 Z1444 96),(R u48 Z2457 48),Z3764,Z5856⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z6078,(R u68 Z185 68),(R u68 Z185 68)⟩,(R u85 Z1509 85),(R u112 Z2484 112),Z3842⟩,⟨⟨Z622,(R (R (R Z6610 u37 37) u101 101) u118 118),Z622,Z622⟩,(R u49 (R u1 Z1675 1) 49),Z3031,Z4705⟩,⟨⟨(R (R Z962 u3 3) u51 51),(R (R (R Z7354 u37 37) u75 75) u101 101),(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,(R u112 Z2065 112),Z3331,Z5211⟩,⟨⟨Z1307,(R (R (R Z7770 u37 37) u99 99) u101 101),Z1307,Z1307⟩,(R Z2317 u37 37),Z3566,Z5597⟩⟩,⟨⟨⟨Z287,(R (R (R Z6262 u37 37) u75 75) u101 101),Z287,Z287⟩,(R u96 Z1549 96),(R (R Z2676 u114 114) u115 115),Z3872⟩,⟨⟨Z695,(R Z6917 u75 75),Z695,Z695⟩,(R (R Z1789 u3 3) u51 51),Z3086,Z4900⟩,⟨⟨(R u117 (R u85 Z1083 85) 117),(R (R (R Z7453 u37 37) u99 99) u101 101),(R u117 (R u85 Z1083 85) 117),(R u117 (R u85 Z1083 85) 117)⟩,Z2136,Z3430,Z5266⟩,⟨⟨Z1355,(R (R (R Z7816 u37 37) u101 101) u125 125),Z1355,Z1355⟩,(R u112 Z2376 112),Z3641,Z5724⟩⟩,⟨⟨⟨Z320,(R (R Z6416 u83 83) u99 99),Z320,Z320⟩,(R u96 Z1599 96),(R (R Z2810 u51 51) u53 53),Z4101⟩,⟨⟨(R (R Z771 u71 71) u75 75),(R (R (R Z7074 u37 37) u71 71) u101 101),(R (R Z771 u71 71) u75 75),(R (R Z771 u71 71) u75 75)⟩,(R Z1946 u37 37),Z3182,Z5056⟩,⟨⟨(R Z1170 u21 21),(R (R Z7557 u118 118) u119 119),(R Z1170 u21 21),(R Z1170 u21 21)⟩,Z2203,Z3460,Z5368⟩,⟨Z1413,(R u48 Z2411 48),Z3706,Z5788⟩⟩,⟨⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),(R Z6520 u119 119),(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,(R u96 Z1644 96),(R (R Z2971 u50 50) u57 57),Z4417⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z7141 u71 71) u99 99) u119 119),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R (R (R Z2028 u71 71) u99 99) u119 119),(R u48 (R u32 Z3280 32) 48),Z5116⟩,⟨⟨(R u96 Z1241 96),(R (R Z7705 u37 37) u101 101),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u48 Z2255 48),Z3510,Z5437⟩,⟨(R u96 Z1451 96),(R u48 Z2463 48),Z3771,Z5869⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z41 1),(R Z5934 u118 118),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1466,(R u112 Z2473 112),Z3810⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R Z6552 u118 118),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,(R u96 Z1649 96),(R (R Z2994 u114 114) u121 121),Z4535⟩,⟨⟨(R Z906 u50 50),(R (R (R Z7149 u37 37) u71 71) u101 101),(R Z906 u50 50),(R Z906 u50 50)⟩,(R u48 Z2038 48),(R u112 (R u96 Z3309 96) 112),Z5145⟩,⟨⟨Z1254,(R (R Z7710 u37 37) u101 101),Z1254,Z1254⟩,(R u112 Z2273 112),Z3536,Z5453⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z6120 u71 71) u83 83),(R u1 Z199 1),(R u1 Z199 1)⟩,(R u32 Z1522 32),Z2645,Z3859⟩,⟨⟨Z638,(R (R (R Z6628 u37 37) u101 101) u125 125),Z638,Z638⟩,(R Z1735 u50 50),(R (R Z3047 u115 115) u121 121),Z4756⟩,⟨⟨(R Z1014 u4 4),(R (R (R (R Z7372 u37 37) u75 75) u101 101) u118 118),(R Z1014 u4 4),(R Z1014 u4 4)⟩,(R u112 Z2074 112),Z3339,Z5252⟩,⟨⟨(R u74 Z1336 74),(R (R (R (R Z7775 u37 37) u99 99) u101 101) u125 125),(R u74 Z1336 74),(R u74 Z1336 74)⟩,(R (R Z2342 u101 101) u125 125),Z3614,Z5671⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z6294,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u96 Z1561 96),Z2749,Z3879⟩,⟨⟨Z724,(R (R Z6984 u37 37) u101 101),Z724,Z724⟩,Z1821,Z3104,Z4916⟩,⟨⟨(R Z1116 u21 21),(R (R Z7465 u37 37) u101 101),(R Z1116 u21 21),(R Z1116 u21 21)⟩,(R Z2162 u10 10),Z3439,Z5293⟩,⟨Z1375,(R u112 Z2388 112),Z3651,Z5741⟩⟩,⟨⟨⟨(R u68 Z391 68),(R Z6422 u83 83),(R u68 Z391 68),(R u68 Z391 68)⟩,(R u96 Z1604 96),Z2866,Z4233⟩,⟨⟨Z777,(R (R (R Z7103 u71 71) u83 83) u119 119),Z777,Z777⟩,(R (R Z1975 u101 101) u118 118),(R (R Z3208 u118 118) u125 125),Z5063⟩,⟨⟨(R u32 Z1209 32),(R (R (R Z7604 u83 83) u99 99) u125 125),(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2227,Z3467,Z5413⟩,⟨(R u32 Z1424 32),(R u112 Z2432 112),Z3756,Z5816⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z172 67) 68),(R Z6050 u83 83),(R u68 (R u67 Z172 67) 68),(R u68 (R u67 Z172 67) 68)⟩,Z1485,(R u112 Z2477 112),Z3823⟩,⟨⟨(R Z588 u10 10),(R (R Z6584 u99 99) u118 118),(R Z588 u10 10),(R Z588 u10 10)⟩,(R u96 Z1653 96),Z2999,Z4629⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R (R (R Z7299 u37 37) u75 75) u101 101),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,(R u48 Z2045 48),Z3319,Z5185⟩,⟨⟨(R (R Z1280 u9 9) u57 57),(R (R Z7742 u37 37) u101 101),(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,(R u112 Z2280 112),Z3542,Z5505⟩⟩,⟨⟨⟨Z258,(R (R (R Z6140 u37 37) u71 71) u101 101),Z258,Z258⟩,(R u32 Z1532 32),(R (R Z2651 u50 50) u51 51),Z3863⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R Z6672 u125 125),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,(R (R Z1760 u66 66) u97 97),Z3052,Z4779⟩,⟨⟨(R u68 Z1029 68),(R (R (R (R Z7376 u37 37) u75 75) u101 101) u125 125),(R u68 Z1029 68),(R u68 Z1029 68)⟩,(R (R Z2107 u9 9) u57 57),Z3393,Z5259⟩,⟨⟨(R u74 Z1341 74),(R (R (R Z7803 u37 37) u101 101) u118 118),(R u74 Z1341 74),(R u74 Z1341 74)⟩,(R u48 Z2351 48),Z3618,Z5696⟩⟩,⟨⟨⟨(R Z299 u66 66),Z6328,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u32 Z1575 32),(R (R Z2757 u50 50) u53 53),Z3884⟩,⟨⟨Z739,(R (R Z7010 u37 37) u101 101),Z739,Z739⟩,(R u68 Z1860 68),Z3121,Z4953⟩,⟨⟨(R u85 Z1126 85),(R (R Z7497 u83 83) u119 119),(R u85 Z1126 85),(R u85 Z1126 85)⟩,Z2170,Z3449,Z5305⟩,⟨Z1382,(R u48 Z2402 48),Z3660,Z5745⟩⟩,⟨⟨⟨(R u74 Z497 74),(R Z6444 u83 83),(R u74 Z497 74),(R u74 Z497 74)⟩,(R u96 Z1608 96),Z2946,Z4333⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R (R Z7129 u37 37) u71 71) u101 101),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z1995,Z3234,Z5068⟩,⟨⟨(R u32 Z1218 32),(R (R (R (R Z7608 u37 37) u83 83) u101 101) u119 119),(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2242,Z3495,Z5418⟩,⟨(R u32 Z1431 32),(R u112 Z2436 112),Z3761,Z5837⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z176 67) 68),(R (R Z6070 u37 37) u101 101),(R u68 (R u67 Z176 67) 68),(R u68 (R u67 Z176 67) 68)⟩,(R u85 Z1500 85),(R u112 Z2481 112),Z3830⟩,⟨⟨(R u74 (R u68 Z606 68) 74),(R (R Z6602 u37 37) u101 101),(R u74 (R u68 Z606 68) 74),(R u74 (R u68 Z606 68) 74)⟩,(R u96 Z1657 96),(R (R Z3021 u51 51) u57 57),Z4693⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z7312 u37 37) u75 75) u101 101),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,(R u112 Z2058 112),Z3326,Z5197⟩,⟨⟨(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R Z7746 u37 37) u101 101),(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,(R u112 Z2287 112),Z3560,Z5564⟩⟩,⟨⟨⟨Z263,(R Z6164 u71 71),Z263,Z263⟩,(R u96 Z1546 96),Z2673,Z3869⟩,⟨⟨Z671,(R (R Z6700 u119 119) u125 125),Z671,Z671⟩,Z1770,Z3077,Z4848⟩,⟨⟨(R u85 Z1070 85),(R (R (R Z7415 u37 37) u83 83) u101 101),(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R (R (R Z2133 u73 73) u97 97) u121 121),Z3424,Z5263⟩,⟨⟨(R u74 Z1349 74),(R (R (R Z7809 u37 37) u101 101) u118 118),(R u74 Z1349 74),(R u74 Z1349 74)⟩,(R u48 Z2363 48),Z3633,Z5707⟩⟩,⟨⟨⟨Z314,Z6374,Z314,Z314⟩,(R u32 Z1580 32),Z2797,Z3993⟩,⟨⟨Z743,(R (R (R Z7055 u71 71) u75 75) u83 83),Z743,Z743⟩,Z1936,Z3158,Z5024⟩,⟨⟨Z1148,(R (R (R Z7531 u37 37) u99 99) u101 101),Z1148,Z1148⟩,Z2183,Z3455,Z5314⟩,⟨(R Z1408 u83 83),(R u48 Z2407 48),Z3699,Z5784⟩⟩,⟨⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z6506,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,(R u32 Z1640 32),(R (R Z2967 u50 50) u57 57),Z4389⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R (R (R Z7137 u37 37) u71 71) u99 99) u101 101),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R (R (R Z2025 u71 71) u99 99) u101 101),(R (R Z3261 u119 119) u125 125),Z5072⟩,⟨⟨(R u96 Z1232 96),(R (R Z7689 u37 37) u101 101),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u48 Z2249 48),Z3505,Z5434⟩,⟨(R u96 Z1445 96),(R u48 Z2459 48),Z3765,Z5859⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),(R Z6084 u118 118),(R u68 Z186 68),(R u68 Z186 68)⟩,(R Z1515 u125 125),(R u112 Z2485 112),Z3847⟩,⟨⟨Z628,(R (R (R Z6612 u37 37) u101 101) u118 118),Z628,Z628⟩,(R u49 (R u1 Z1679 1) 49),Z3032,Z4713⟩,⟨⟨Z989,(R Z7356 u75 75),Z989,Z989⟩,(R u112 Z2067 112),Z3332,Z5217⟩,⟨⟨Z1316,(R (R (R (R Z7771 u37 37) u99 99) u101 101) u118 118),Z1316,Z1316⟩,Z2318,Z3575,Z5603⟩⟩,⟨⟨⟨Z288,(R (R (R Z6264 u37 37) u75 75) u101 101),Z288,Z288⟩,(R u96 Z1556 96),(R (R Z2677 u114 114) u115 115),Z3874⟩,⟨⟨(R Z697 u10 10),(R (R (R Z6924 u37 37) u75 75) u101 101),(R Z697 u10 10),(R Z697 u10 10)⟩,(R (R Z1791 u3 3) u51 51),Z3087,Z4903⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R (R Z7461 u37 37) u101 101),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,Z2139,Z3433,Z5267⟩,⟨Z1360,(R u112 Z2377 112),Z3642,Z5727⟩⟩,⟨⟨⟨(R Z326 u3 3),(R (R (R Z6417 u37 37) u83 83) u101 101),(R Z326 u3 3),(R Z326 u3 3)⟩,(R u96 Z1600 96),Z2840,Z4169⟩,⟨⟨(R (R Z772 u71 71) u75 75),(R (R Z7082 u71 71) u83 83),(R (R Z772 u71 71) u75 75),(R (R Z772 u71 71) u75 75)⟩,(R (R Z1971 u101 101) u118 118),Z3184,Z5058⟩,⟨⟨(R Z1172 u21 21),(R (R Z7563 u119 119) u125 125),(R Z1172 u21 21),(R Z1172 u21 21)⟩,Z2204,Z3462,Z5369⟩,⟨(R u32 Z1414 32),(R u112 Z2428 112),Z3710,Z5794⟩⟩,⟨⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),(R (R Z6537 u37 37) u101 101),(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,(R u96 Z1645 96),Z2984,Z4449⟩,⟨⟨Z883,(R (R (R Z7145 u37 37) u71 71) u101 101),Z883,Z883⟩,(R (R (R (R Z2029 u71 71) u99 99) u101 101) u119 119),(R u48 (R u32 Z3283 32) 48),Z5122⟩,⟨⟨(R u96 Z1242 96),(R (R Z7706 u37 37) u101 101),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u48 Z2259 48),Z3512,Z5438⟩,⟨(R u96 Z1452 96),(R u48 Z2466 48),Z3773,Z5870⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16145 ok16145)
