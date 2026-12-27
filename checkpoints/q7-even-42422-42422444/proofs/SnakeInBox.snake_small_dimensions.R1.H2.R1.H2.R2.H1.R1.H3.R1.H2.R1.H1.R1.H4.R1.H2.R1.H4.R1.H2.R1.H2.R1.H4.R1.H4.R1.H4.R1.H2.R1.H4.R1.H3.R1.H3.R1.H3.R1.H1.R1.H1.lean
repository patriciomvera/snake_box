import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s42481 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522841) (lf 747687700647411734) (lf 90117)) (node (lf 26940786663461) (lf 9150485864056349065240) (lf 26940786663461) (lf 26940786663461)) (node (lf 127007486189767) (lf 9371873833230728282170) (lf 127007486189767) (lf 127007486189767)) (node (lf 1056863) (lf 1126015366369067090) (lf 1056863) (lf 1056863))) (node (node (lf 94568470151309) (lf 3260747) (lf 747682207786909722) (lf 94568470151309)) (node (lf 11879702673) (lf 8043681221830785957916) (lf 11879702673) (lf 11879702673)) (node (lf 114912858300615) (lf 891801246032773128) (lf 114912858300615) (lf 114912858300615)) (node (lf 140203907735783) (lf 9224110701968642834440) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14295670941) (lf 3473789) (lf 8781559996377811468324) (lf 14295670941)) (node (lf 135802505322663) (lf 8043708244528061857822) (lf 135802505322663) (lf 135802505322663)) (node (lf 16443416787) (lf 88521021014038) (lf 16443416787) (lf 16443416787)) (node (lf 140204444672215) (lf 8781343810401557757964) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 14832345243) (lf 7526983234382605828120) (lf 1098976173398786098) (lf 14832345243)) (node (lf 12685058221) (lf 9298276000423524368428) (lf 12685058221) (lf 12685058221)) (node (lf 121510733439179) (lf 801732003941990438) (lf 121510733439179) (lf 121510733439179)) (node (lf 115457138711704186634616894) (lf 7305604285601620901902) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 22541129293829) (lf 3162407) (lf 1098969576328445974) (lf 22541129293829)) (node (lf 12416524425) (lf 9372026936926361485336) (lf 12416524425) (lf 12416524425)) (node (lf 14564270279) (lf 9298276018015710412876) (lf 14564270279) (lf 14564270279)) (node (lf 1777873) (lf 630578716099051528) (lf 1777873) (lf 1777873))) (node (node (lf 9961593097067841052682) (lf 3539285) (lf 8781541976481743814682) (lf 9961593097067841052682)) (node (lf 133603213615283) (lf 7527028273677414498334) (lf 133603213615283) (lf 133603213615283)) (node (lf 8781587041621250719886) (lf 693631317086257164) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 13577380161132188794928) (lf 7453376393276635529224) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 48929945346057) (lf 6641539514444890226704) (lf 9224471005331995918372) (lf 48929945346057)) (node (lf 8120639513) (lf 7379481348182792060968) (lf 8120639513) (lf 8120639513)) (node (lf 65426780905495) (lf 130852689133590) (lf 65426780905495) (lf 65426780905495)) (node (lf 66528440393785) (lf 7748380185467472363532) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 86441664369572614550765582) (lf 7600815246673852039192) (lf 9002956972751445442630) (lf 86441664369572614550765582)) (node (lf 8523341855) (lf 9150548926545760272430) (lf 8523341855) (lf 8523341855)) (node (lf 9224371956933029675162) (lf 1157562554328760358) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056881) (lf 9076536752677232869390) (lf 1056881) (lf 1056881)))) (node (node (node (lf 92919001325703) (lf 3195187) (lf 945866977925742614) (lf 92919001325703)) (node (lf 97318390243469) (lf 9150296715071022415900) (lf 97318390243469) (lf 97318390243469)) (node (lf 1486237360290619402) (lf 8043744303011894837332) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 16040911047) (lf 9076437670186895654920) (lf 16040911047) (lf 16040911047))) (node (node (lf 1187857) (lf 3309935) (lf 1125984577426128922) (lf 1187857)) (node (lf 11363716799950966136868) (lf 8855220868584682405918) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14027432137) (lf 1071945231396356108) (lf 14027432137) (lf 14027432137)) (node (lf 68727597867093) (lf 1098953083654602760) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 50031738740763) (lf 9297942718657935556624) (lf 9224281855247157641254) (lf 50031738740763)) (node (lf 11584834534455804051482) (lf 8043600163634562908200) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 5973401673) (lf 1157533966220705818) (lf 5973401673) (lf 5973401673)) (node (lf 1702429936701104218) (lf 7748542315054057996300) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 1319069) (lf 7527055291976643887128) (lf 9224317903835385970762) (lf 1319069)) (node (lf 1056829) (lf 9372026952319524274228) (lf 1056829) (lf 1056829)) (node (lf 16980353243) (lf 945864784204152902) (lf 16980353243) (lf 16980353243)) (node (lf 3350935) (lf 891790798793261070) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9814001127880497659915) (lf 3506497) (lf 1108019656671526934) (lf 9814001127880497659915)) (node (lf 12819226767) (lf 6862972507520915324956) (lf 12819226767) (lf 12819226767)) (node (lf 14832738445) (lf 88520216551438) (lf 14832738445) (lf 14832738445)) (node (lf 136355549610152) (lf 7453178234893030866952) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 7674638256168252833928) (lf 3424633) (lf 7453286336677250744356) (lf 7674638256168252833928)) (node (lf 65424767508519) (lf 7896044219945569435678) (lf 65424767508519) (lf 65424767508519)) (node (lf 1089990970954121427) (lf 891801246435426318) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 1135043461982863572) (lf 9002650696090946486284) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 837756402579759250) (lf 6198808653873847435288) (lf 891810590002561074) (lf 837756402579759250)) (node (lf 9224227824150620029082) (lf 7822347321140702724136) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16711885001) (lf 801730904430362660) (lf 16711885001) (lf 16711885001)) (node (lf 68727329366109) (lf 9224443970540092112908) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1324087980348211239) (lf 7822239225953552613400) (lf 9076870056433054236754) (lf 1324087980348211239)) (node (lf 2105521) (lf 9298122883533751631926) (lf 2105521) (lf 2105521)) (node (lf 8523604047) (lf 141300801044554) (lf 8523604047) (lf 8523604047)) (node (lf 3244303) (lf 1107963581578444814) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 872488965) (lf 3293467) (lf 945846087204503574) (lf 872488965)) (node (lf 97318121824421) (lf 9371864807339775852568) (lf 97318121824421) (lf 97318121824421)) (node (lf 118211393151111) (lf 9298122885732774887482) (lf 118211393151111) (lf 118211393151111)) (node (lf 1056857) (lf 141303619682412) (lf 1056857) (lf 1056857))) (node (node (lf 918828892453732493) (lf 3391821) (lf 9224119719063502241818) (lf 918828892453732493)) (node (lf 16174686381) (lf 8043744272225569259548) (lf 16174686381) (lf 16174686381)) (node (lf 122609439695047) (lf 1157540562082611208) (lf 122609439695047) (lf 122609439695047)) (node (lf 140203773452495) (lf 747672312182259720) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 116560313417874) (lf 3383707) (lf 945846088949710884) (lf 116560313417874)) (node (lf 1107986675685277862) (lf 8043744273325080887326) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1810645) (lf 91270269943830) (lf 1810645) (lf 1810645)) (node (lf 140204310421687) (lf 6567779557548658819084) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1302559) (lf 8043492068447412797464) (lf 9076870038840868192306) (lf 1302559)) (node (lf 16980091053) (lf 9150404811357684154414) (lf 16980091053) (lf 16980091053)) (node (lf 122610245066955) (lf 909818394999078950) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204578693311) (lf 8781343811501069385742) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 40134925950981) (lf 3309863) (lf 909824986230177814) (lf 40134925950981)) (node (lf 1425580) (lf 6346391615862070296604) (lf 1425580) (lf 1425580)) (node (lf 1712329) (lf 8855401038958056620110) (lf 1712329) (lf 1712329)) (node (lf 1712289) (lf 7748263089678137262088) (lf 1712289) (lf 1712289))) (node (node (lf 96216999387271) (lf 3318163) (lf 7748542322750639390746) (lf 96216999387271)) (node (lf 1089973376620331187) (lf 8043537107742221467678) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 7583965263) (lf 1157515273583230988) (lf 7583965263) (lf 7583965263)) (node (lf 16846332147) (lf 9002902895471056437256) (lf 16846332147) (lf 16846332147))) (node (node (lf 12416393353) (lf 7600770206279531741200) (lf 7748434242956652068902) (lf 12416393353)) (node (lf 16711622839) (lf 6715425583125804515368) (lf 16711622839) (lf 16711622839)) (node (lf 122609976631495) (lf 135250735710230) (lf 122609976631495) (lf 122609976631495)) (node (lf 13872528070710125068344) (lf 9076545758776975998988) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 122608365592719) (lf 8855193843688383250456) (lf 1098987168515063878) (lf 122608365592719)) (node (lf 17114325179) (lf 9150666020136072118318) (lf 17114325179) (lf 17114325179)) (node (lf 1810525) (lf 1157536166854606898) (lf 1810525) (lf 1810525)) (node (lf 2105585) (lf 747675610717143054) (lf 2105585) (lf 2105585)))) (node (node (node (lf 110512261243017) (lf 3326259) (lf 1107996566926999574) (lf 110512261243017)) (node (lf 26941189316623) (lf 6420223628153316507676) (lf 26941189316623) (lf 26941189316623)) (node (lf 14631403723) (lf 9371927891819419615318) (lf 14631403723) (lf 14631403723)) (node (lf 15503777959) (lf 801715503818260488) (lf 15503777959) (lf 15503777959))) (node (node (lf 44531361882121) (lf 3441009) (lf 9224470999834437779482) (lf 44531361882121)) (node (lf 134702322573477) (lf 6862999530218191224862) (lf 134702322573477) (lf 134702322573477)) (node (lf 14027399313) (lf 1125988426924900364) (lf 14027399313) (lf 14027399313)) (node (lf 66528305913909) (lf 9076870015751124008968) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10404369013426501156891) (lf 9371765723749927010320) (lf 9076743931454231822374) (lf 10404369013426501156891)) (node (lf 12685107379) (lf 7600896320263237877800) (lf 12685107379) (lf 12685107379)) (node (lf 8120901717) (lf 1157540563290570778) (lf 8120901717) (lf 8120901717)) (node (lf 140204578857147) (lf 9224281840953506480140) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 29139809902597) (lf 8043564126041450856472) (lf 1126010965705195594) (lf 29139809902597)) (node (lf 1564857) (lf 7896125297933001785398) (lf 1564857) (lf 1564857)) (node (lf 14832803997) (lf 1071965573770756166) (lf 14832803997) (lf 14832803997)) (node (lf 3514795) (lf 909805197302775822) (lf 3514795) (lf 3514795)))) (node (node (node (lf 15944059559941) (lf 3211591) (lf 7305649328194964455450) (lf 15944059559941)) (node (lf 131404458746023) (lf 8043600157037493141532) (lf 131404458746023) (lf 131404458746023)) (node (lf 44535523139599) (lf 137449759055994) (lf 44535523139599) (lf 44535523139599)) (node (lf 62129722466349) (lf 9002704737087451774984) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12013756563) (lf 3539321) (lf 9002812838871671652388) (lf 12013756563)) (node (lf 65424633258023) (lf 9297996769550045495326) (lf 65424633258023) (lf 65424633258023)) (node (lf 1089990970954113170) (lf 945844441963970574) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 1135043461982617780) (lf 891789696731103244) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 981886983952621714) (lf 7379400274593406222360) (lf 7748542335944778924082) (lf 981886983952621714)) (node (lf 4094124061) (lf 8043744278822639026216) (lf 4094124061) (lf 4094124061)) (node (lf 51133398212635) (lf 909817289648668705) (lf 51133398212635) (lf 51133398212635)) (node (lf 114852675792889672121417788) (lf 738668406630432782) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 100617059377319) (lf 9150404799263056248856) (lf 1108016358136594540) (lf 100617059377319)) (node (lf 14228750536) (lf 9371927874227233570870) (lf 14228750536) (lf 14228750536)) (node (lf 14967070927) (lf 1098989370558283850) (lf 14967070927) (lf 14967070927)) (node (lf 3490065) (lf 9224443971639603740686) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 11208302727) (lf 3473693) (lf 1107975676205760534) (lf 11208302727)) (node (lf 11879653543) (lf 9150512885654113337368) (lf 11879653543) (lf 11879653543)) (node (lf 1035941177416278150) (lf 9298140900131284402234) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1827033) (lf 1157559260625666158) (lf 1827033) (lf 1827033))) (node (node (lf 25840603766799) (lf 3195219) (lf 801725403315453978) (lf 25840603766799)) (node (lf 32439284441139) (lf 9371927859933582409756) (lf 32439284441139) (lf 32439284441139)) (node (lf 122609439694991) (lf 1157555955245629448) (lf 122609439694991) (lf 122609439694991)) (node (lf 1144046262788341966) (lf 9224119709167897591816) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 47832447000599) (lf 3539327) (lf 9224317882944665042980) (lf 47832447000599)) (node (lf 3825655861) (lf 9298140884738121613342) (lf 3825655861) (lf 3825655861)) (node (lf 48934106587159) (lf 108862456250390) (lf 48934106587159) (lf 48934106587159)) (node (lf 140204310192311) (lf 738667311950757900) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 34636696870927) (lf 9371657641756916432920) (lf 7748542346939895201862) (lf 34636696870927)) (node (lf 4228341807) (lf 9371783754641110941742) (lf 4228341807) (lf 4228341807)) (node (lf 122610245001371) (lf 91270270517286) (lf 122610245001371) (lf 122610245001371)) (node (lf 9445881521099734106302) (lf 6125057700878335901710) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 40134926082057) (lf 3506473) (lf 1098976173398310934) (lf 40134926082057)) (node (lf 59926403915789) (lf 6862900449926877265948) (lf 59926403915789) (lf 59926403915789)) (node (lf 1646729) (lf 8855419053356566134862) (lf 1646729) (lf 1646729)) (node (lf 958573) (lf 6051171642093026263048) (lf 958573) (lf 958573))) (node (node (lf 113810124955783) (lf 3473761) (lf 9076707896060143026202) (lf 113810124955783)) (node (lf 1482805) (lf 7379472335485979164702) (lf 1482805) (lf 1482805)) (node (lf 5436448785) (lf 891801246301208588) (lf 5436448785) (lf 5436448785)) (node (lf 16577880275) (lf 8781559980984648679432) (lf 16577880275) (lf 16577880275))) (node (node (lf 17044376608779) (lf 9150296708473952649232) (lf 891803992932794406) (lf 17044376608779)) (node (lf 12416524441) (lf 7896017203845363302440) (lf 12416524441) (lf 12416524441)) (node (lf 9076798002144061571270) (lf 738678859909857306) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130777) (lf 9002812825677532119052) (lf 16712130777) (lf 16712130777))) (node (node (lf 8191210140627843104910) (lf 6420241640352802766872) (lf 9076870049835984470086) (lf 8191210140627843104910)) (node (lf 12819226783) (lf 9372080992216517935150) (lf 12819226783) (lf 12819226783)) (node (lf 6241820749) (lf 141299190431794) (lf 6241820749) (lf 6241820749)) (node (lf 3219847) (lf 7453286324582622838798) (lf 3219847) (lf 3219847)))) (node (node (node (lf 900812294652502150) (lf 3522871) (lf 1108000964973576214) (lf 900812294652502150)) (node (lf 11142328850567662002190) (lf 7379454319987958022172) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 12249052440094493458444) (lf 9372062999808240975958) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16712081609) (lf 74774038626312) (lf 16712081609) (lf 16712081609))) (node (node (lf 82209907429036952849072136) (lf 3539313) (lf 7453232293481722200100) (lf 82209907429036952849072136)) (node (lf 16443187381) (lf 7896026205547059920926) (lf 16443187381) (lf 16443187381)) (node (lf 1522266157846528083) (lf 725164211931660302) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 7852433461) (lf 9224479997138087886856) (lf 7852433461) (lf 7852433461))) (node (node (lf 102815008792731) (lf 8043708236831480463376) (lf 1107976775717978150) (lf 102815008792731)) (node (lf 12819325107) (lf 7527172394363048755240) (lf 12819325107) (lf 12819325107)) (node (lf 8120901657) (lf 1157555956453589018) (lf 8120901657) (lf 8120901657)) (node (lf 1144052860663316666) (lf 9076743917160580661260) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 10773132750418941878276) (lf 6715425574329711493144) (lf 9076897073632771997770) (lf 10773132750418941878276)) (node (lf 1548473) (lf 8855364996966898057270) (lf 1548473) (lf 1548473)) (node (lf 1826911) (lf 1157559257941311558) (lf 1826911) (lf 1826911)) (node (lf 3211529) (lf 9224281842053018107918) (lf 3211529) (lf 3211529)))) (node (node (node (lf 80999653353768227677749252) (lf 3342663) (lf 8781388854094412939290) (lf 80999653353768227677749252)) (node (lf 7583703087) (lf 7600896313666168111132) (lf 7583703087) (lf 7583703087)) (node (lf 43435743043599) (lf 1157503178686709768) (lf 43435743043599) (lf 43435743043599)) (node (lf 69826572574799) (lf 6567779555349635563528) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12147957907) (lf 3244411) (lf 7748524313849688014884) (lf 12147957907)) (node (lf 65425170161687) (lf 7896107270340352737310) (lf 65425170161687) (lf 65425170161687)) (node (lf 12544308438262711230546) (lf 1071945231530573838) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 66528440148023) (lf 1107962482066112524) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 51131384569883) (lf 9371648634557661675544) (lf 9076707909254282559538) (lf 51131384569883)) (node (lf 8389107765) (lf 9372062974519473537064) (lf 8389107765) (lf 8389107765)) (node (lf 67626341195803) (lf 945846092506480676) (lf 67626341195803) (lf 67626341195803)) (node (lf 1153060609606779068) (lf 78072573509646) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 100617059360903) (lf 7600896311467144855576) (lf 1126035154961088620) (lf 100617059360903)) (node (lf 1736908) (lf 9298276005921082507318) (lf 1736908) (lf 1736908)) (node (lf 17114587351) (lf 1157562556744679498) (lf 17114587351) (lf 17114587351)) (node (lf 3277079) (lf 738675003700232214) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 13356032135) (lf 3408159) (lf 909818389160312854) (lf 13356032135)) (node (lf 11879653541) (lf 8043744270026546003992) (lf 11879653541) (lf 11879653541)) (node (lf 44535120453641) (lf 9372081006510169096264) (lf 44535120453641) (lf 44535120453641)) (node (lf 1810649) (lf 1157562559563251828) (lf 1810649) (lf 1810649))) (node (node (lf 43432789794827) (lf 3342675) (lf 9224173762259030786074) (lf 43432789794827)) (node (lf 168229171789875) (lf 6641584558137745408030) (lf 168229171789875) (lf 168229171789875)) (node (lf 131405532684431) (lf 725157614727577612) (lf 131405532684431) (lf 131405532684431)) (node (lf 1144045712428351662) (lf 801715507710803976) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1252047979033067543) (lf 6715317483540607893520) (lf 9003083054849314373668) (lf 1252047979033067543)) (node (lf 3825639449) (lf 7379472340983537303592) (lf 3825639449) (lf 3825639449)) (node (lf 65426781003847) (lf 115459526115350) (lf 65426781003847) (lf 65426781003847)) (node (lf 9150697582724241866934) (lf 9224110704167666089996) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 52228882882575) (lf 6715371531134182948888) (lf 9076707920249398837318) (lf 52228882882575)) (node (lf 4228309023) (lf 9150512897748741242926) (lf 4228309023) (lf 4228309023)) (node (lf 138003407855771) (lf 1157559255793827878) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105473) (lf 7748371179367729233934) (lf 2105473) (lf 2105473)))) (node (node (node (lf 9740205152083657170948) (lf 3440941) (lf 945864778902454294) (lf 9740205152083657170948)) (node (lf 11879686285) (lf 7822131141761518780444) (lf 11879686285) (lf 11879686285)) (node (lf 1486237360290627659) (lf 9372026966613175435342) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 2023655) (lf 7748272096877392019464) (lf 2023655) (lf 2023655))) (node (node (lf 927828394321764486) (lf 3178861) (lf 9076743924857162055706) (lf 927828394321764486)) (node (lf 64325524299827) (lf 7379481342685233922078) (lf 64325524299827) (lf 64325524299827)) (node (lf 14027448525) (lf 909804099200434188) (lf 14027448525) (lf 14027448525)) (node (lf 16309182643) (lf 8781596009781667708936) (lf 16309182643) (lf 16309182643))) (node (node (lf 50029725442059) (lf 7895990169053459496976) (lf 909818391442309158) (lf 50029725442059)) (node (lf 33539064487963) (lf 7379517376979811090472) (lf 33539064487963) (lf 33539064487963)) (node (lf 1108007568621101254) (lf 1157516374034399258) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 69827377979483) (lf 7748524300655548481548) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 270365) (lf 6641611576436974796824) (lf 945866979670638666) (lf 270365)) (node (lf 516153) (lf 9298086853637220974644) (lf 516153) (lf 516153)) (node (lf 6241755165) (lf 1157560356110778418) (lf 6241755165) (lf 6241755165)) (node (lf 3285391) (lf 9002812826777043746830) (lf 3285391) (lf 3285391)))) (node (node (node (lf 5033271307) (lf 3375425) (lf 137447141638166) (lf 5033271307)) (node (lf 131403519221927) (lf 9150341751067296202780) (lf 131403519221927) (lf 131403519221927)) (node (lf 14832738507) (lf 9298276037806919712880) (lf 14832738507) (lf 14832738507)) (node (lf 136355549855944) (lf 6051225685288554807304) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 114908697059469) (lf 3309943) (lf 9002758795676143108132) (lf 114908697059469)) (node (lf 9002857885867424759972) (lf 7379535385880762466334) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 120410953392339) (lf 747686058359308302) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104933028053) (lf 6567680478356856487948) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 102815008776339) (lf 9372026932528314974224) (lf 9224471006431507546150) (lf 102815008776339)) (node (lf 12550824091) (lf 8043681228427855724584) (lf 12550824091) (lf 12550824091)) (node (lf 14564384921) (lf 1157560354500165658) (lf 14564384921) (lf 14564384921)) (node (lf 68727732084845) (lf 1107962482066817036) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12080971941) (lf 6863008534118911098904) (lf 1098993765584830546) (lf 12080971941)) (node (lf 1515697) (lf 9371900852629469298742) (lf 1515697) (lf 1515697)) (node (lf 6376087583) (lf 1157562556476244038) (lf 6376087583) (lf 6376087583)) (node (lf 3195149) (lf 9076743918260092289038) (lf 3195149) (lf 3195149)))) (node (node (node (lf 95118293082253) (lf 3539273) (lf 6567788572444494970906) (lf 95118293082253)) (node (lf 7583703081) (lf 8855274910680699322396) (lf 7583703081) (lf 7583703081)) (node (lf 61028197523471) (lf 738678858701897736) (lf 61028197523471) (lf 61028197523471)) (node (lf 1648386740367253550) (lf 738665112927502344) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 14295670931) (lf 3375485) (lf 9076689887159191650340) (lf 14295670931)) (node (lf 101717107957927) (lf 7600977379558972555294) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832804051) (lf 1107974028549603342) (lf 14832804051) (lf 14832804051)) (node (lf 1684412239320891446) (lf 6567734521552385032204) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 85837127663781805736280076) (lf 6641539518842936737816) (lf 9002956961756329164850) (lf 85837127663781805736280076)) (node (lf 12685107381) (lf 7600977387255553949740) (lf 12685107381) (lf 12685107381)) (node (lf 67626072629275) (lf 1107975679092113444) (lf 67626072629275) (lf 67626072629275)) (node (lf 69827243728959) (lf 1125977980355657742) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 1035923583082487942) (lf 7822320290746845429784) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 179225630408775) (lf 9371864826031473524794) (lf 179225630408775) (lf 179225630408775)) (node (lf 17114587295) (lf 1098993768604794962) (lf 17114587295) (lf 17114587295)) (node (lf 3408153) (lf 909811792090447894) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 17314168836) (lf 3195163) (lf 801730896981164054) (lf 17314168836)) (node (lf 22542605918217) (lf 9298059816646293913624) (lf 22542605918217) (lf 22542605918217)) (node (lf 113812943986823) (lf 8043735281518988918842) (lf 113812943986823) (lf 113812943986823)) (node (lf 761945) (lf 1157562557281550418) (lf 761945) (lf 761945))) (node (node (lf 112160656195725) (lf 3293515) (lf 8781397861293667696666) (lf 112160656195725)) (node (lf 16174686383) (lf 7600977378459460927516) (lf 16174686383) (lf 16174686383)) (node (lf 114912858300559) (lf 1157533965012746248) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203907735759) (lf 6567788562548890320904) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 98966516727954) (lf 3506557) (lf 9002920925262728740900) (lf 98966516727954)) (node (lf 855785096552530086) (lf 9150512888952648220702) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 16443449557) (lf 141297579147286) (lf 16443449557) (lf 16443449557)) (node (lf 140204444672183) (lf 9002704739286475030540) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 12684861581) (lf 7600770210677578252312) (lf 1107983372787744818) (lf 12684861581)) (node (lf 12685058205) (lf 9372080991117006307372) (lf 12685058205) (lf 12685058205)) (node (lf 138003542139091) (lf 1157522971909570598) (lf 138003542139091) (lf 138003542139091)) (node (lf 115457138711704186097745982) (lf 7453178238191565750286) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 40133315338245) (lf 3211559) (lf 1107976775717404694) (lf 40133315338245)) (node (lf 6789194545579406164104) (lf 9372062965723380514840) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1646791) (lf 9372062994310682837068) (lf 1646791) (lf 1646791)) (node (lf 2105561) (lf 5682227753418909384712) (lf 2105561) (lf 2105561))) (node (node (lf 9961593105863934074890) (lf 3359063) (lf 9002902905366661087258) (lf 9961593105863934074890)) (node (lf 102816619585683) (lf 7600815249972386922526) (lf 102816619585683) (lf 102816619585683)) (node (lf 8781650092566125297806) (lf 1157509776025010188) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194321) (lf 7748524298456525225992) (lf 16175194321) (lf 16175194321))) (node (node (lf 10330573028833030774806) (lf 6715326490739862650896) (lf 9224480012531250675748) (lf 10330573028833030774806)) (node (lf 12416639157) (lf 7600842277067709333544) (lf 12416639157) (lf 12416639157)) (node (lf 103367511432038939215151174) (lf 141303216979990) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13872528070710259515448) (lf 747674511205515276) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 105014032031887) (lf 7822176175558769311768) (lf 9076743949046417866822) (lf 105014032031887)) (node (lf 12819325111) (lf 9371909855430677545006) (lf 12819325111) (lf 12819325111)) (node (lf 9224371956933029609626) (lf 891810593559330866) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105599) (lf 9224110705267177717774) (lf 2105599) (lf 2105599)))) (node (node (node (lf 110511187370119) (lf 3227955) (lf 111057922768918) (lf 110511187370119)) (node (lf 103915460010125) (lf 9297870667660967264284) (lf 103915460010125) (lf 103915460010125)) (node (lf 120410416455883) (lf 9372026969911710318676) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911015) (lf 693629111150755848) (lf 16040911015) (lf 16040911015))) (node (node (lf 9346855575561) (lf 3342703) (lf 9003083049351756234778) (lf 9346855575561)) (node (lf 12416622771) (lf 9150368773764572102686) (lf 12416622771) (lf 12416622771)) (node (lf 16174948557) (lf 1157559254048997388) (lf 16174948557) (lf 16174948557)) (node (lf 68727597867061) (lf 1107960283043561480) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 50031738707979) (lf 9371729694952907980816) (lf 945847188461338662) (lf 50031738707979)) (node (lf 11585104751533025091634) (lf 9150404808059149271080) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 8120901719) (lf 909815645750247450) (lf 8120901719) (lf 8120901719)) (node (lf 1702429936701104186) (lf 909804097791148044) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 1319065) (lf 7600842268271616311320) (lf 1071967769371443274) (lf 1319065)) (node (lf 466993) (lf 8043618185729653817398) (lf 466993) (lf 466993)) (node (lf 14832853149) (lf 1157540566243360838) (lf 14832853149) (lf 14832853149)) (node (lf 3416479) (lf 9002902898769591320590) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1155085) (lf 3522881) (lf 1126034055449444374) (lf 1155085)) (node (lf 16040583343) (lf 8043564128240474112028) (lf 16040583343) (lf 16040583343)) (node (lf 990906280989769868) (lf 17247862817) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 8389533805) (lf 7748326140072920563720) (lf 8389533805) (lf 8389533805))) (node (node (lf 1269907) (lf 3449251) (lf 7748434241857140441124) (lf 1269907)) (node (lf 34638307680295) (lf 8043618172535514284062) (lf 34638307680295) (lf 34638307680295)) (node (lf 981902380739747986) (lf 1157533965415399438) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1135043461982863540) (lf 9076437672385918910476) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 981871590655615122) (lf 6420169582758764707864) (lf 8781541989675883348018) (lf 981871590655615122)) (node (lf 1548349) (lf 7896134297435675148328) (lf 1548349) (lf 1548349)) (node (lf 14564270233) (lf 801730902282879012) (lf 14564270233) (lf 14564270233)) (node (lf 68727329366077) (lf 9076897039547911536652) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 161631296618535) (lf 7896026202248525037592) (lf 9076897078030818508882) (lf 161631296618535)) (node (lf 2105505) (lf 9371909859828724056118) (lf 2105505) (lf 2105505)) (node (lf 6375989279) (lf 1071967769371164705) (lf 6375989279) (lf 6375989279)) (node (lf 3408145) (lf 1125977980356362254) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 2483101701) (lf 3375389) (lf 90167201529878) (lf 2483101701)) (node (lf 101716168335525) (lf 7822347312344609701912) (lf 101716168335525) (lf 101716168335525)) (node (lf 127008023044231) (lf 9371909862027747311674) (lf 127008023044231) (lf 127008023044231)) (node (lf 729121) (lf 141303753916524) (lf 729121) (lf 729121))) (node (node (lf 1171471) (lf 3457357) (lf 7305712378589747757082) (lf 1171471)) (node (lf 11879653521) (lf 8855419025868775440412) (lf 11879653521) (lf 11879653521)) (node (lf 131405532717255) (lf 88519813726216) (lf 131405532717255) (lf 131405532717255)) (node (lf 140203773452463) (lf 8781397851398063046664) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 116560313417880) (lf 3441023) (lf 8781596025174830497828) (lf 116560313417880)) (node (lf 1107989974287311014) (lf 9371909846634584522782) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 2007253) (lf 141298384551958) (lf 2007253) (lf 2007253)) (node (lf 135805995245751) (lf 7305649320498383061004) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 17044242358287) (lf 8855148807692109463576) (lf 9224443991430813040690) (lf 17044242358287)) (node (lf 16980091037) (lf 9371765740242601426990) (lf 16980091037) (lf 16980091037)) (node (lf 138003676356819) (lf 1157536166049300518) (lf 138003676356819) (lf 138003676356819)) (node (lf 140204310388959) (lf 9002704740385986658318) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 22541666230281) (lf 3326247) (lf 945853783786012694) (lf 22541666230281)) (node (lf 1523884) (lf 6420178592157042720796) (lf 1523884) (lf 1523884)) (node (lf 14027399305) (lf 9150548944137946316878) (lf 14027399305) (lf 14027399305)) (node (lf 9445732885817342951584) (lf 630578721870413832) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 113809185431687) (lf 3375457) (lf 909811794372542490) (lf 113809185431687)) (node (lf 1089971177462849682) (lf 9150341752166807830558) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 5436465169) (lf 747686058225090572) (lf 5436465169) (lf 5436465169)) (node (lf 16443662547) (lf 9076689871766028861448) (lf 16443662547) (lf 16443662547))) (node (node (lf 14563877001) (lf 7895918111459421437968) (lf 801732000385220646) (lf 14563877001)) (node (lf 12416622761) (lf 7379508369780556333096) (lf 12416622761) (lf 12416622761)) (node (lf 135804653068499) (lf 141303753916438) (lf 135804653068499) (lf 135804653068499)) (node (lf 16712130805) (lf 9224119711366920847372) (lf 16712130805) (lf 16712130805))) (node (node (lf 855771900802187406) (lf 9150341748868272947224) (lf 1107994367904022598) (lf 855771900802187406)) (node (lf 12819292335) (lf 9372026949020989390894) (lf 12819292335) (lf 12819292335)) (node (lf 6241869909) (lf 945853789087875122) (lf 6241869909) (lf 6241869909)) (node (lf 3162371) (lf 9002758783581515202574) (lf 3162371) (lf 3162371)))) (node (node (node (lf 756688309946753158) (lf 3391797) (lf 115455969345558) (lf 756688309946753158)) (node (lf 34637770711055) (lf 6641584557038233780252) (lf 34637770711055) (lf 34637770711055)) (node (lf 14631420107) (lf 9150666042126304673878) (lf 14631420107) (lf 14631420107)) (node (lf 16175128777) (lf 891787497707847688) (lf 16175128777) (lf 16175128777))) (node (node (lf 82208726765350394861289480) (lf 3457393) (lf 9224480007033692536858) (lf 82208726765350394861289480)) (node (lf 16443154611) (lf 7379508364282998194206) (lf 16443154611) (lf 16443154611)) (node (lf 1728595) (lf 1157562552583929868) (lf 1728595) (lf 1728595)) (node (lf 8389566549) (lf 9224443968341068857352) (lf 8389566549) (lf 8389566549))) (node (node (lf 10404369013426366930954) (lf 8043618164838932889616) (lf 9224317884044176670758) (lf 10404369013426366930954)) (node (lf 138001394393267) (lf 7822257249148155150376) (lf 138001394393267) (lf 138001394393267)) (node (lf 5973385241) (lf 88521021685786) (lf 5973385241) (lf 5973385241)) (node (lf 138005018534075) (lf 945832894810177548) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 3557105701) (lf 9150368770466037219352) (lf 9003083075740035301450) (lf 3557105701)) (node (lf 1564849) (lf 9371864823832450269238) (lf 1564849) (lf 1564849)) (node (lf 16980353229) (lf 1071965571623272518) (lf 16980353229) (lf 16980353229)) (node (lf 3547567) (lf 8781559984283183562766) (lf 3547567) (lf 3547567)))) (node (node (node (lf 24740957921293) (lf 3227975) (lf 7453223280784909303834) (lf 24740957921293)) (node (lf 131403384938639) (lf 9150404801462079504412) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028331806791) (lf 725156514947497992) (lf 61028331806791) (lf 61028331806791)) (node (lf 68726792233005) (lf 9076491713382424199176) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14161240211) (lf 3187075) (lf 9076599815166644076580) (lf 14161240211)) (node (lf 65424633258007) (lf 9371783745845017919518) (lf 65424633258007) (lf 65424633258007)) (node (lf 1744981) (lf 1157540562485264398) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 945832893064855564) (lf 2023543) (lf 2023543))) (node (node (lf 1286173) (lf 7600761203478323494936) (lf 909824988512075826) (lf 1286173)) (node (lf 8389107771) (lf 9150548923247225389096) (lf 8389107771) (lf 8389107771)) (node (lf 67626206978075) (lf 909817295487451172) (lf 67626206978075) (lf 67626206978075)) (node (lf 114852675792886373586534460) (lf 747675606019391502) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 96218610196615) (lf 9297978751853001097240) (lf 1126030756914511980) (lf 96218610196615)) (node (lf 14228750536) (lf 9150666024534118629430) (lf 14228750536) (lf 14228750536)) (node (lf 17114587355) (lf 1107996569813041226) (lf 17114587355) (lf 17114587355)) (node (lf 3522833) (lf 9076897040647423164430) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 13355786375) (lf 3490077) (lf 1125990074983677974) (lf 13355786375)) (node (lf 12416524455) (lf 9298086838244058185752) (lf 12416524455) (lf 12416524455)) (node (lf 1035945575462789254) (lf 9371927876426256826426) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1827025) (lf 1157560360137310318) (lf 1827025) (lf 1827025))) (node (node (lf 43432789811215) (lf 3227987) (lf 8781451904489196240922) (lf 43432789811215)) (node (lf 1378133375436881971) (lf 9372026939125384740892) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 131405532717199) (lf 1157559253780561928) (lf 131405532717199) (lf 131405532717199)) (node (lf 1144046262788341934) (lf 7305712368694143107080) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 47832447049751) (lf 6715299469142098378768) (lf 1071946878650515492) (lf 47832447049751)) (node (lf 3825655833) (lf 9371927861033094037534) (lf 3825655833) (lf 3825655833)) (node (lf 48934106488855) (lf 141300532297750) (lf 48934106488855) (lf 48934106488855)) (node (lf 9372063017957968363734) (lf 8781388846397831544844) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 52228882915343) (lf 6346436649659320827928) (lf 909835983628353606) (lf 52228882915343)) (node (lf 4228341791) (lf 7600977388355065577518) (lf 4228341791) (lf 4228341791)) (node (lf 138003676356763) (lf 141298385125414) (lf 138003676356763) (lf 138003676356763)) (node (lf 9445881521099733975230) (lf 6567779558648170446862) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 9740061028098951421956) (lf 3522857) (lf 1107983372787269654) (lf 9740061028098951421956)) (node (lf 11068316686594672459788) (lf 7379409283991684235292) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1663051) (lf 9150566958536455831630) (lf 1663051) (lf 1663051)) (node (lf 892965) (lf 6567680476157833232392) (lf 892965) (lf 892965))) (node (node (lf 113811198697607) (lf 3490145) (lf 945840591391571994) (lf 113811198697607)) (node (lf 31339638579237) (lf 7895981169550786134046) (lf 31339638579237) (lf 31339638579237)) (node (lf 7583965257) (lf 1157533965281181708) (lf 7583965257) (lf 7583965257)) (node (lf 16577880243) (lf 9002920909869565952008) (lf 16577880243) (lf 16577880243))) (node (node (lf 32437673631771) (lf 9297870661063897497616) (lf 9002902911963730853926) (lf 32437673631771)) (node (lf 16711622825) (lf 8043591156435308150824) (lf 16711622825) (lf 16711622825)) (node (lf 999917878962176198) (lf 738675009941438490) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 16712114393) (lf 9076599801972504543244) (lf 16712114393) (lf 16712114393))) (node (node (lf 999903581619609742) (lf 7379472332187444281368) (lf 9224444002425929318470) (lf 999903581619609742)) (node (lf 17114325167) (lf 9371765743541136310324) (lf 17114325167) (lf 17114325167)) (node (lf 8389369941) (lf 1157555958064201778) (lf 8389369941) (lf 8389369941)) (node (lf 3227907) (lf 7748434229762512535566) (lf 3227907) (lf 3227907)))) (node (node (node (lf 900812294652559497) (lf 3359035) (lf 130849266565142) (lf 900812294652559497)) (node (lf 11879702695) (lf 7600815248872875294748) (lf 11879702695) (lf 11879702695)) (node (lf 12249124504285802504204) (lf 9372081014206750490710) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 16712081577) (lf 1071931485487022088) (lf 16712081577) (lf 16712081577))) (node (node (lf 82209907429036952849055752) (lf 3211639) (lf 7748380198661611896868) (lf 82209907429036952849055752)) (node (lf 12685058213) (lf 8043600158137004769310) (lf 12685058213) (lf 12685058213)) (node (lf 185823237144659) (lf 1157509776159227918) (lf 185823237144659) (lf 185823237144659)) (node (lf 136905641320661) (lf 5682236762817187397644) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 120407194837147) (lf 9150512881256066826256) (lf 1125991174495895590) (lf 120407194837147)) (node (lf 138001528610995) (lf 7600959370658021179432) (lf 138001528610995) (lf 138001528610995)) (node (lf 14564384981) (lf 1098966830100152346) (lf 14564384981) (lf 14564384981)) (node (lf 1135045111048782010) (lf 9224317869750525509644) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 99517413531813) (lf 7379508360984463310872) (lf 9224471026222716846154) (lf 99517413531813)) (node (lf 1548465) (lf 9150512902146787754038) (lf 1548465) (lf 1548465)) (node (lf 6376087639) (lf 1107994370789785670) (lf 6376087639) (lf 6376087639)) (node (lf 3293449) (lf 945833994321805326) (lf 3293449) (lf 3293449)))) (node (node (node (lf 81000833945388945089052676) (lf 3424585) (lf 9002749782979330211866) (lf 81000833945388945089052676)) (node (lf 3288702993) (lf 7822257242551085383708) (lf 3288702993) (lf 3288702993)) (node (lf 61028197556239) (lf 88519813021704) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826572574767) (lf 7305649318299359805448) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14295441555) (lf 3277179) (lf 891802893421166628) (lf 14295441555)) (node (lf 65424633159703) (lf 8043681222930297585694) (lf 65424633159703) (lf 65424633159703)) (node (lf 1531287651155091538) (lf 1157555955648282638) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 69826975031351) (lf 1125976880844029964) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10478020867438799962124) (lf 6198817661073102192664) (lf 9224281861844227407922) (lf 10478020867438799962124)) (node (lf 4094009373) (lf 9372080988917983051816) (lf 4094009373) (lf 4094009373)) (node (lf 67626072694859) (lf 141298250907684) (lf 67626072694859) (lf 67626072694859)) (node (lf 1153060609204125884) (lf 1071934784021905422) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 127005338427527) (lf 7896044216647034552344) (lf 9076897093423981297774) (lf 127005338427527)) (node (lf 1630279) (lf 9372062982216054931510) (lf 1630279) (lf 1630279)) (node (lf 14967038111) (lf 115459526328402) (lf 14967038111) (lf 14967038111)) (node (lf 3293463) (lf 747682203089190934) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 891803995215036551) (lf 3440927) (lf 945847186716147734) (lf 891803995215036551)) (node (lf 101716168319113) (lf 9150548914451132366872) (lf 101716168319113) (lf 101716168319113)) (node (lf 12101460473106039095304) (lf 8043708269816829296716) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1810641) (lf 1126035157578367094) (lf 1810641) (lf 1810641))) (node (node (lf 43433863536651) (lf 3391829) (lf 7453376403172240179226) (lf 43433863536651)) (node (lf 168229171806259) (lf 6715371534432717832222) (lf 168229171806259) (lf 168229171806259)) (node (lf 131406606491791) (lf 1157503178955145228) (lf 131406606491791) (lf 131406606491791)) (node (lf 1974385) (lf 8781451894593591590920) (lf 1974385) (lf 1974385))) (node (node (lf 1252047979033116695) (lf 6862891436130552741904) (lf 9076870031144286797860) (lf 1252047979033116695)) (node (lf 8120639541) (lf 7600833269868454576168) (lf 8120639541) (lf 8120639541)) (node (lf 47834326425623) (lf 141301337702422) (lf 47834326425623) (lf 47834326425623)) (node (lf 9372063017957162926262) (lf 6567788564747913576460) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 52231030431767) (lf 6862945483724127797272) (lf 9224281872839343685702) (lf 52231030431767)) (node (lf 8523341879) (lf 9298086850338686091310) (lf 8523341879) (lf 8523341879)) (node (lf 138003407790235) (lf 1107976778603741222) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056895) (lf 738668411462385678) (lf 1056895) (lf 1056895)))) (node (node (node (lf 84122371432583) (lf 3457325) (lf 108858899480598) (lf 84122371432583)) (node (lf 12684992677) (lf 7895918118056491204636) (lf 12684992677) (lf 12684992677)) (node (lf 12175256455500821782538) (lf 9298276019115222040654) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1892551) (lf 639585921125171208) (lf 1892551) (lf 1892551))) (node (node (lf 927837190414786694) (lf 3211631) (lf 1071941381092376602) (lf 927837190414786694)) (node (lf 64324987412517) (lf 7600842271570151194654) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027448521) (lf 945844441829752844) (lf 14027448521) (lf 14027448521)) (node (lf 9224480056519836713138) (lf 9002956938666584981512) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 50031738724379) (lf 8043564121643404345360) (lf 8781559997477323096102) (lf 50031738724379)) (node (lf 67624059232283) (lf 7600878305864728363048) (lf 67624059232283) (lf 67624059232283)) (node (lf 1108007568553951430) (lf 801729254693158938) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 69827377979451) (lf 891789699281633292) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 270361) (lf 6715398552731947221016) (lf 8781596046065551425610) (lf 270361)) (node (lf 516145) (lf 8043744285419708792884) (lf 516145) (lf 516145)) (node (lf 8389369885) (lf 1157562555134066738) (lf 8389369885) (lf 8389369885)) (node (lf 3293443) (lf 9076599803072016171022) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1812062219) (lf 3408193) (lf 1099009158747635734) (lf 1812062219)) (node (lf 12819226791) (lf 9297915703657241051164) (lf 12819226791) (lf 12819226791)) (node (lf 13758980237) (lf 9372063014101892137072) (lf 13758980237) (lf 13758980237)) (node (lf 136355549855912) (lf 6125012661583527231496) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 97316511015049) (lf 3342711) (lf 9076545771971115532324) (lf 97316511015049)) (node (lf 1499191) (lf 7527109338470707314718) (lf 1499191) (lf 1499191)) (node (lf 133605361377491) (lf 1157516373229092878) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104933028021) (lf 7305550241306580729868) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 120407194820755) (lf 9298275985030361579536) (lf 9224480013630762303526) (lf 120407194820755)) (node (lf 16845856947) (lf 9150485872852442087464) (lf 16845856947) (lf 16845856947)) (node (lf 14564368585) (lf 1125988427864424474) (lf 14564368585) (lf 14564368585)) (node (lf 68727732084829) (lf 1125976880844734476) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 12081004709) (lf 7379517368183718068248) (lf 1108000964973789266) (lf 12081004709)) (node (lf 1515681) (lf 8043744286519220420662) (lf 1515681) (lf 1515681)) (node (lf 6376054863) (lf 945866983227408458) (lf 6376054863) (lf 6376054863)) (node (lf 3244301) (lf 9224317870850037137422) (lf 3244301) (lf 3244301)))) (node (node (node (lf 112710479126669) (lf 3162443) (lf 7305658335394219212826) (lf 112710479126669)) (node (lf 7583703057) (lf 9150422815860589019164) (lf 7583703057) (lf 7583703057)) (node (lf 61029271330831) (lf 747686057956655112) (lf 61029271330831) (lf 61029271330831)) (node (lf 1648379043718479918) (lf 8781388844198808289288) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 12147990681) (lf 3391869) (lf 9224263839749136498724) (lf 12147990681)) (node (lf 135802102669479) (lf 7896125284738862252062) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832804051) (lf 1157560353694859278) (lf 14832804051) (lf 14832804051)) (node (lf 1684415537855774774) (lf 7305604284502109274124) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 10478164998020239958028) (lf 6715326495137909162008) (lf 9076743938051301589042) (lf 10478164998020239958028)) (node (lf 12685107373) (lf 9371864818334892130348) (lf 12685107373) (lf 12685107373)) (node (lf 104576584825608357357961290) (lf 1157560355171254308) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 69827243663423) (lf 6051225688587089690638) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 1035927981128999046) (lf 7896107267041817853976) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 179226167279687) (lf 7896134307331279798330) (lf 179226167279687) (lf 179226167279687)) (node (lf 778333) (lf 1157559258746617938) (lf 778333) (lf 778333)) (node (lf 3424537) (lf 945840589646282774) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 1204359) (lf 3244315) (lf 891802890870751254) (lf 1204359)) (node (lf 10920724719606218145800) (lf 9371846792941266337816) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 118210990497927) (lf 8043744288718243676218) (lf 118210990497927) (lf 118210990497927)) (node (lf 761937) (lf 141303216980076) (lf 761937) (lf 761937))) (node (node (lf 112161729937549) (lf 3342667) (lf 9002758790178584969242) (lf 112161729937549)) (node (lf 11879686313) (lf 9371864809538799108124) (lf 11879686313) (lf 11879686313)) (node (lf 131405666967751) (lf 909815644542287880) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203907735727) (lf 7305658325498614562824) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 116558702772370) (lf 3539325) (lf 9076707901557701165092) (lf 116558702772370)) (node (lf 9076653869361651925158) (lf 9371873817837565493278) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777877) (lf 90170758299670) (lf 1777877) (lf 1777877)) (node (lf 136905775308983) (lf 9076491715581447454732) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 14832345229) (lf 7822131139562495524888) (lf 1125997771565662258) (lf 14832345229)) (node (lf 16980091061) (lf 7600878309163263246382) (lf 16980091061) (lf 16980091061)) (node (lf 138003542139083) (lf 891803996489564198) (lf 138003542139083) (lf 138003542139083)) (node (lf 115457138711701987074490430) (lf 7748326143371455447054) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 22541666164741) (lf 3227943) (lf 1125991174495322134) (lf 22541666164741)) (node (lf 12550791341) (lf 9372080980121890029592) (lf 12550791341) (lf 12550791341)) (node (lf 13490512009) (lf 9372081008709192351820) (lf 13490512009) (lf 13490512009)) (node (lf 1777825) (lf 6567671468958578475016) (lf 1777825) (lf 1777825))) (node (node (lf 9961593105864873598986) (lf 3359067) (lf 9076689881661633511450) (lf 9961593105864873598986)) (node (lf 133603213631667) (lf 7822176178857304195102) (lf 133603213631667) (lf 133603213631667)) (node (lf 8781650092566125265038) (lf 738678858970333196) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1153054011731607728) (lf 891787500258377736) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 84628054252200188107210760) (lf 6862900443329807499280) (lf 7305712385186817523750) (lf 84628054252200188107210760)) (node (lf 12416639145) (lf 7895990182247599030312) (lf 12416639145) (lf 12416639145)) (node (lf 119311441748167) (lf 134151224066070) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955258445950812216) (lf 8781397853597086302220) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 122606218076303) (lf 7895963151853741735960) (lf 9224317901636362715206) (lf 122606218076303)) (node (lf 12819325103) (lf 8855419035764380090414) (lf 12819325103) (lf 12819325103)) (node (lf 9224362949183415074970) (lf 1157533967831318578) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2105597) (lf 7453232281387094294542) (lf 2105597) (lf 2105597)))) (node (node (node (lf 110512261111943) (lf 3277107) (lf 1071967769371164694) (lf 110512261111943)) (node (lf 846773498580074636) (lf 9371657643955939688476) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 119860593524939) (lf 9150566962934502342742) (lf 119860593524939) (lf 119860593524939)) (node (lf 16577781959) (lf 738665108095549448) (lf 16577781959) (lf 16577781959))) (node (node (lf 26939175854089) (lf 3375473) (lf 9076870025646728658970) (lf 26939175854089)) (node (lf 12685058227) (lf 9297942726354516951070) (lf 12685058227) (lf 12685058227)) (node (lf 14027432081) (lf 1107974028415385612) (lf 14027432081) (lf 14027432081)) (node (lf 8121131093) (lf 1125974681821478920) (lf 8121131093) (lf 8121131093))) (node (node (lf 10404224882845128286218) (lf 7527091316375616405520) (lf 8781596026274342125606) (lf 10404224882845128286218)) (node (lf 94905178124558541550665754) (lf 9371765736944066543656) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973401625) (lf 1157536165243994138) (lf 5973401625) (lf 5973401625)) (node (lf 1702428837122097210) (lf 9002920912068589207564) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 1319057) (lf 7822203197156533583896) (lf 1098989367538319434) (lf 1319057)) (node (lf 96718788214909369626001440) (lf 9297996782744185028662) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832804045) (lf 108862456561734) (lf 14832804045) (lf 14832804045)) (node (lf 3449251) (lf 9076689875064563744782) (lf 3449251) (lf 3449251)))) (node (node (node (lf 15944059559947) (lf 3547567) (lf 6125057707475405668378) (lf 15944059559947)) (node (lf 16040452239) (lf 6863008536317934354460) (lf 16040452239) (lf 16040452239)) (node (lf 1695823) (lf 141303216980001) (lf 1695823) (lf 1695823)) (node (lf 68727060930637) (lf 693629116653715464) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1466515) (lf 3473785) (lf 801730900873592868) (lf 1466515)) (node (lf 34638307680279) (lf 8855274911780210950174) (lf 34638307680279) (lf 34638307680279)) (node (lf 1089988771796639890) (lf 909815644944941070) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 1117027414004367540) (lf 738667307118805004) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 981886983952629915) (lf 6715317487938654404632) (lf 9002902918560800620594) (lf 981886983952629915)) (node (lf 4094124085) (lf 9150512894450206359592) (lf 4094124085) (lf 4094124085)) (node (lf 16711884953) (lf 891802896977936420) (lf 16711884953) (lf 16711884953)) (node (lf 68727329235005) (lf 9224470992137856385036) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 161631833489447) (lf 8043600154838469885976) (lf 9224471030620763357266) (lf 161631833489447)) (node (lf 9445588753034933305504) (lf 9150566945342316298294) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8523603999) (lf 1071967772794011722) (lf 8523603999) (lf 8523603999)) (node (lf 3440913) (lf 9003083042754686468110) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 2483134469) (lf 3391773) (lf 1071946878649925654) (lf 2483134469)) (node (lf 92919941079177) (lf 7896134288639582126104) (lf 92919941079177) (lf 92919941079177)) (node (lf 1035945575865450695) (lf 8855419042361449857082) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 106390194915959185433296928) (lf 137449758998636) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 25839664226315) (lf 3490125) (lf 7453286331179692605466) (lf 25839664226315)) (node (lf 16174686377) (lf 9150566931048665137180) (lf 16174686377) (lf 16174686377)) (node (lf 113813078204559) (lf 141296371859464) (lf 113813078204559) (lf 113813078204559)) (node (lf 131407143362735) (lf 9002758780282980319240) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 30238650343447) (lf 3473791) (lf 9002956954059747770404) (lf 30238650343447)) (node (lf 1107989974220161190) (lf 8855419026968287068190) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1761367) (lf 97867339808790) (lf 1761367) (lf 1761367)) (node (lf 140204310323415) (lf 7453223273088327909388) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 34636696870935) (lf 9150296712871999160344) (lf 9076897060438632464434) (lf 34636696870935)) (node (lf 1564735) (lf 8043618181331607306286) (lf 1564735) (lf 1564735)) (node (lf 122610245066907) (lf 945847192018108454) (lf 122610245066907) (lf 122610245066907)) (node (lf 140204310388927) (lf 9076491716680959082510) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 40133852274697) (lf 3424553) (lf 97863783038998) (lf 40133852274697)) (node (lf 1523886) (lf 6641539521041959993372) (lf 1523886) (lf 1523886)) (node (lf 1777865) (lf 9298122896727891165262) (lf 1777865) (lf 1777865)) (node (lf 1990887) (lf 9002641686692668473352) (lf 1990887) (lf 1990887))) (node (node (lf 113811198713999) (lf 3408225) (lf 8781559990880253329434) (lf 113811198713999)) (node (lf 1089973376486105234) (lf 9297915704756752678942) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 5436448841) (lf 1157516373094875148) (lf 5436448841) (lf 5436448841)) (node (lf 16443662515) (lf 7748542312855034740744) (lf 16443662515) (lf 16443662515))) (node (node (lf 972878685320454280) (lf 8043492064049366286352) (lf 9002812839971183280166) (lf 972878685320454280)) (node (lf 12416622745) (lf 7600869298665473605672) (lf 12416622745) (lf 12416622745)) (node (lf 135804116164807) (lf 137449758998550) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775554777) (lf 7748434228663000907788) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 999887088878043278) (lf 9297915701458217795608) (lf 1126008766681940038) (lf 999887088878043278)) (node (lf 12819292319) (lf 9298276001523035996206) (lf 12819292319) (lf 12819292319)) (node (lf 8389369947) (lf 1157540564901183538) (lf 8389369947) (lf 8389369947)) (node (lf 3187075) (lf 9076545759876487626766) (lf 3187075) (lf 3187075)))) (node (node (node (lf 900803498022609030) (lf 3424565) (lf 1071972167417741334) (lf 900803498022609030)) (node (lf 61026049777679) (lf 6715371533333206204444) (lf 61026049777679) (lf 61026049777679)) (node (lf 1679437) (lf 9372026971011221946454) (lf 1679437) (lf 1679437)) (node (lf 16711999689) (lf 909801896485765128) (lf 16711999689) (lf 16711999689))) (node (node (lf 82209907356971112272592904) (lf 3482023) (lf 6567788577942053109796) (lf 82209907356971112272592904)) (node (lf 12416622757) (lf 8043591150937750011934) (lf 12416622757) (lf 12416622757)) (node (lf 50033618231379) (lf 88520215674894) (lf 50033618231379) (lf 50033618231379)) (node (lf 8389566517) (lf 9076897037348888281096) (lf 8389566517) (lf 8389566517))) (node (node (lf 10404369013426501148682) (lf 7600977371862391160848) (lf 1071947978162143270) (lf 10404369013426501148682)) (node (lf 12685107355) (lf 7896044225443127574568) (lf 12685107355) (lf 12685107355)) (node (lf 8120901705) (lf 141297579819034) (lf 8120901705) (lf 8120901705)) (node (lf 1144052860663513306) (lf 8781596011980690964492) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 2751766533) (lf 9297942723055982067736) (lf 9076870052035007725642) (lf 2751766533)) (node (lf 1564833) (lf 7896134305132256542774) (lf 1564833) (lf 1564833)) (node (lf 14832738461) (lf 1157555959406379078) (lf 14832738461) (lf 14832738461)) (node (lf 3383707) (lf 9002920913168100835342) (lf 3383707) (lf 3383707)))) (node (node (node (lf 42333143965709) (lf 3260743) (lf 7748371185964799000602) (lf 42333143965709)) (node (lf 8781505959783715618958) (lf 9371765730346996776988) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535523106831) (lf 1157502079175065608) (lf 44535523106831) (lf 44535523106831)) (node (lf 13429788193594314162220) (lf 9224065665972369047560) (lf 13429788193594314162220) (lf 13429788193594314162220))) (node (node (lf 14161436819) (lf 3195259) (lf 9224173767756588924964) (lf 14161436819)) (node (lf 34638307581975) (lf 7527172388865490616350) (lf 34638307581975) (lf 34638307581975)) (node (lf 64327672045651) (lf 88520216379406) (lf 64327672045651) (lf 64327672045651)) (node (lf 69827109511255) (lf 76973061881868) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 33537051025421) (lf 7895909108658213191704) (lf 8781560004074392862770) (lf 33537051025421)) (node (lf 4094074925) (lf 9371909852132142661672) (lf 4094074925) (lf 4094074925)) (node (lf 52232909905995) (lf 909817293339967524) (lf 52232909905995) (lf 52232909905995)) (node (lf 1153060609606975676) (lf 891790796242731022) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 100616656707719) (lf 9371765728147973521432) (lf 1108019656671527020) (lf 100616656707719)) (node (lf 1671368) (lf 9298239977124063477814) (lf 1671368) (lf 1671368)) (node (lf 14967070879) (lf 1157560357721391178) (lf 14967070879) (lf 14967070879)) (node (lf 3211543) (lf 9224470993237368012814) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 11208351879) (lf 3522845) (lf 801731996492808214) (lf 11208351879)) (node (lf 11342766217) (lf 9371873814539030609944) (lf 11342766217) (lf 11342766217)) (node (lf 1035945575865442438) (lf 9372026955618059157562) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 2105567) (lf 1157562559160598638) (lf 2105567) (lf 2105567))) (node (node (lf 43433863553039) (lf 3277139) (lf 9002812833374113513498) (lf 43433863553039)) (node (lf 1378133375436881971) (lf 6346436652957855711262) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 131406606491847) (lf 1107974028146950152) (lf 131406606491847) (lf 131406606491847)) (node (lf 1080995317645164718) (lf 7453286321284087955464) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1252030385236410391) (lf 7895891089861657165840) (lf 1107975676206350372) (lf 1252030385236410391)) (node (lf 8120639543) (lf 9372026940224896368670) (lf 8120639543) (lf 8120639543)) (node (lf 52232641470535) (lf 111061479538710) (lf 52232641470535) (lf 52232641470535)) (node (lf 9372063017957968363702) (lf 9002749775282748817420) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 52231030431771) (lf 6420223625954293252120) (lf 8781560015069509140550) (lf 52231030431771)) (node (lf 8523341883) (lf 7896134300734210031662) (lf 8523341883) (lf 8523341883)) (node (lf 138003407855819) (lf 1071947981584711718) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445881521099197104318) (lf 7305649321597894688782) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 9740205143287027277828) (lf 3375405) (lf 1125997771565187094) (lf 9740205143287027277828)) (node (lf 90673421238059478307602444) (lf 7526983236581629083676) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 50033081294923) (lf 9298140911126400680014) (lf 50033081294923) (lf 50033081294923)) (node (lf 958501) (lf 7305550239107557474312) (lf 958501) (lf 958501))) (node (node (lf 113811198828687) (lf 3514795) (lf 8781596019677272358938) (lf 113811198828687)) (node (lf 64325255864371) (lf 8043555122140730982430) (lf 64325255864371) (lf 64325255864371)) (node (lf 5436416017) (lf 909804095509110796) (lf 5436416017) (lf 5436416017)) (node (lf 16846315731) (lf 9076707886164538376200) (lf 16846315731) (lf 16846315731))) (node (node (lf 50029859676187) (lf 9371657637358869921808) (lf 9076689888258703278118) (lf 50029859676187)) (node (lf 16711622809) (lf 9150395800859894513704) (lf 16711622809) (lf 16711622809)) (node (lf 1108007568621101266) (lf 1157515274522755098) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 9445854497302812229816) (lf 9224173754562449391628) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1318945) (lf 7600833261072361553944) (lf 9076897071433748742214) (lf 1318945)) (node (lf 17114325151) (lf 8043618184630142189620) (lf 17114325151) (lf 17114325151)) (node (lf 6241820701) (lf 1157559256599134258) (lf 6241820701) (lf 6241820701)) (node (lf 3252619) (lf 801718806245687310) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1006739467) (lf 3506491) (lf 134148204101654) (lf 1006739467)) (node (lf 11879702671) (lf 7895963154052764991516) (lf 11879702671) (lf 11879702671)) (node (lf 14027432139) (lf 9372026973210245202010) (lf 14027432139) (lf 14027432139)) (node (lf 16174882985) (lf 1098953083653898248) (lf 16174882985) (lf 16174882985))) (node (node (lf 79724190736521) (lf 3252619) (lf 747687705345048612) (lf 79724190736521)) (node (lf 16443220149) (lf 9150404802561591132190) (lf 16443220149) (lf 16443220149)) (node (lf 185823505580115) (lf 738678859104550926) (lf 185823505580115) (lf 185823505580115)) (node (lf 139104664576213) (lf 6051171644292049518604) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 102814874558611) (lf 9371873810140984098832) (lf 9003083055948826001446) (lf 102814874558611)) (node (lf 12819325083) (lf 7822320299542938452008) (lf 12819325083) (lf 12819325083)) (node (lf 14564384969) (lf 1157559254988521498) (lf 14564384969) (lf 14564384969)) (node (lf 1144052310303523002) (lf 1071933684510982156) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 98967590600869) (lf 7600869289869380583448) (lf 9224480033421971603530) (lf 98967590600869)) (node (lf 1548449) (lf 9298086854736732602422) (lf 1548449) (lf 1548449)) (node (lf 6376087631) (lf 1157560357452955718) (lf 6376087631) (lf 6376087631)) (node (lf 3391755) (lf 8781596013080202592270) (lf 3391755) (lf 3391755)))) (node (node (node (lf 81000834017446539126980612) (lf 3457353) (lf 9076536759274302636058) (lf 81000834017446539126980612)) (node (lf 7583703085) (lf 7896044218846057807900) (lf 7583703085) (lf 7583703085)) (node (lf 61029271330887) (lf 141296371154952) (lf 61029271330887) (lf 61029271330887)) (node (lf 62129856700463) (lf 7453223270889304653832) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 12147990675) (lf 3309947) (lf 8781541981979301953572) (lf 12147990675)) (node (lf 93696104730989123407855638) (lf 9150485867354883948574) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1531287651155116117) (lf 1098966829294845966) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 1684415537923154006) (lf 6051225687487578062860) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 10478164982626875817996) (lf 6346391613663047041048) (lf 945853785531105330) (lf 10478164982626875817996)) (node (lf 8389107757) (lf 9371765739143089799212) (lf 8389107757) (lf 8389107757)) (node (lf 50033349713947) (lf 1157555957124677668) (lf 50033349713947) (lf 50033349713947)) (node (lf 2089087) (lf 1098956382188781582) (lf 2089087) (lf 2089087))) (node (node (lf 819750800968704134) (lf 8043618169236979400728) (lf 9224471046013926146158) (lf 819750800968704134)) (node (lf 1468220762757857351) (lf 9372080996614564446262) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 17114587343) (lf 141301337915474) (lf 17114587343) (lf 17114587343)) (node (lf 3326231) (lf 801725399422943254) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1122313) (lf 3490079) (lf 91266713174038) (lf 1122313)) (node (lf 12416524453) (lf 9371909843336049639448) (lf 12416524453) (lf 12416524453)) (node (lf 1477229061658451976) (lf 9371900864724097204300) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 2105565) (lf 1157562559697469558) (lf 2105565) (lf 2105565))) (node (node (lf 43433863667727) (lf 3424597) (lf 7748524308352129875994) (lf 43433863667727)) (node (lf 102816619602099) (lf 6862945487022662680606) (lf 102816619602099) (lf 102816619602099)) (node (lf 8781650092566125297862) (lf 88520081457164) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13577380161132323242064) (lf 9002812823478508863496) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1253401) (lf 8043483056850111528976) (lf 9224443983734231646244) (lf 1253401)) (node (lf 3825541145) (lf 6641611585233067819048) (lf 3825541145) (lf 3825541145)) (node (lf 65426781003799) (lf 10805411862) (lf 65426781003799) (lf 65426781003799)) (node (lf 9372058511608756486326) (lf 7305658327697637818380) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 86441664369572614550798358) (lf 7379454317788934766616) (lf 945864780647383110) (lf 86441664369572614550798358)) (node (lf 4228243487) (lf 9371873826633658515502) (lf 4228243487) (lf 4228243487)) (node (lf 9224371956933029675210) (lf 1157560355305472038) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056893) (lf 8781388847497343172622) (lf 1056893) (lf 1056893)))) (node (node (node (lf 92918464454791) (lf 3506477) (lf 1071965570347876374) (lf 92918464454791)) (node (lf 11611185293) (lf 8043492070646436053020) (lf 11611185293) (lf 11611185293)) (node (lf 1486230763086635018) (lf 9372062995410194464846) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 1892519) (lf 8781289765007005958152) (lf 1892519) (lf 1892519))) (node (node (lf 927837191354318991) (lf 3244399) (lf 1098962979259252762) (lf 927837191354318991)) (node (lf 11363464596172608782372) (lf 7895990176750040891422) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 16174948559) (lf 1157540562351046668) (lf 16174948559) (lf 16174948559)) (node (lf 2007157) (lf 9076743914961557405704) (lf 2007157) (lf 2007157))) (node (node (lf 32437673615371) (lf 8855220860888101011472) (lf 9002920926362240368678) (lf 32437673615371)) (node (lf 67624193450011) (lf 7822239234749645635624) (lf 67624193450011) (lf 67624193450011)) (node (lf 1777753) (lf 1157522971104264218) (lf 1777753) (lf 1777753)) (node (lf 68727731871803) (lf 9002902897670079692812) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 270353) (lf 6862972505321892069400) (lf 9002956974950468698186) (lf 270353)) (node (lf 499769) (lf 9298122882434240004148) (lf 499769) (lf 499769)) (node (lf 14832853205) (lf 909835987185123398) (lf 14832853205) (lf 14832853205)) (node (lf 3318163) (lf 7453376396575170412558) (lf 3318163) (lf 3318163)))) (node (node (node (lf 5033287691) (lf 3440961) (lf 1108016358136594454) (lf 5033287691)) (node (lf 11745419407) (lf 8043555121041219354652) (lf 11745419407) (lf 11745419407)) (node (lf 121509793849485) (lf 9372081028500401651824) (lf 121509793849485) (lf 121509793849485)) (node (lf 131956832010408) (lf 6567734519353361776648) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 7674638256168252850316) (lf 3375481) (lf 9224119724561060380708) (lf 7674638256168252850316)) (node (lf 31339772796951) (lf 7600896314765679738910) (lf 31339772796951) (lf 31339772796951)) (node (lf 120410953375891) (lf 801729253887852558) (lf 120410953375891) (lf 120410953375891)) (node (lf 136905641074869) (lf 7453124193896525578252) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 120409073901723) (lf 9372080975723843518480) (lf 7453376416366379712562) (lf 120409073901723)) (node (lf 138001260109979) (lf 9298059825442386935848) (lf 138001260109979) (lf 138001260109979)) (node (lf 16711885013) (lf 1157562553523453978) (lf 16711885013) (lf 16711885013)) (node (lf 68727732084797) (lf 9003083041655174840332) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1368103) (lf 7527091320773662916632) (lf 1126015363751706706) (lf 1368103)) (node (lf 2105529) (lf 8855401025763917086774) (lf 2105529) (lf 2105529)) (node (lf 8523604055) (lf 1157540566511796298) (lf 8523604055) (lf 8523604055)) (node (lf 3326221) (lf 1071934784022609934) (lf 3326221) (lf 3326221)))) (node (node (node (lf 112711552868493) (lf 3195211) (lf 7453232287984164061210) (lf 112711552868493)) (node (lf 11879702701) (lf 9297996768450533867548) (lf 11879702701) (lf 11879702701)) (node (lf 100949364644900102929465414) (lf 1157516372826439688) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13503584177088541343790) (lf 9002749773083725561864) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 14295474329) (lf 3416479) (lf 7748542328248197529636) (lf 14295474329)) (node (lf 105015642841255) (lf 9371864810638310735902) (lf 105015642841255) (lf 105015642841255)) (node (lf 16443416787) (lf 1125988427059118094) (lf 16443416787) (lf 16443416787)) (node (lf 140204444672243) (lf 7748326142271943819276) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 10537361549) (lf 6862900447727854010392) (lf 9224317890641246437426) (lf 10537361549)) (node (lf 12685107357) (lf 9298140892434703007788) (lf 12685107357) (lf 12685107357)) (node (lf 104576584825608357357961242) (lf 1125990077601628196) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 69826975227999) (lf 6125012664882062114830) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1035927981531652230) (lf 8043681219631762702360) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 179226167328839) (lf 8043708259921224646714) (lf 179226167328839) (lf 179226167328839)) (node (lf 778329) (lf 1108000967859552338) (lf 778329) (lf 778329)) (node (lf 3473689) (lf 84669643309078) (lf 3473689) (lf 3473689)))))) (node (node (node (node (node (lf 1196166) (lf 3277083) (lf 909817289648668694) (lf 1196166)) (node (lf 10920724719606218129416) (lf 7600977376260437671960) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 127007083520135) (lf 9150548933142830039098) (lf 127007083520135) (lf 127007083520135)) (node (lf 1056861) (lf 134151224066156) (lf 1056861) (lf 1056861))) (node (node (lf 112161730035853) (lf 3375437) (lf 9076545766473557393434) (lf 112161730035853)) (node (lf 11879686289) (lf 8043708243428550230044) (lf 11879686289) (lf 11879686289)) (node (lf 114912858267791) (lf 945844441561317384) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507191861423) (lf 7748380183268449107976) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 116560313385106) (lf 3359103) (lf 9224281854147646013476) (lf 116560313385106)) (node (lf 1107989974287311026) (lf 8043735266125826129950) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 16443482325) (lf 141298250317846) (lf 16443482325) (lf 16443482325)) (node (lf 140204310421719) (lf 6125057699778824273932) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 8117414157133615939724) (lf 7895918115857467949080) (lf 9003083062545895768114) (lf 8117414157133615939724)) (node (lf 12684992669) (lf 7896026214343152943150) (lf 12684992669) (lf 12684992669)) (node (lf 121510733373595) (lf 1157533967026012198) (lf 121510733373595) (lf 121510733373595)) (node (lf 140204578889967) (lf 693632415188598798) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 40133852209157) (lf 3260711) (lf 891810587452260374) (lf 40133852209157)) (node (lf 12483674284) (lf 6198817663272125448220) (lf 12483674284) (lf 12483674284)) (node (lf 13490512009) (lf 8043744299713359953998) (lf 13490512009) (lf 13490512009)) (node (lf 2105553) (lf 7305541231908302716936) (lf 2105553) (lf 2105553))) (node (node (lf 87420906365063) (lf 3391835) (lf 9224263834251578359834) (lf 87420906365063)) (node (lf 837769598330101906) (lf 7895963155152276619294) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 8781650092016033906830) (lf 738667313360044044) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577896691) (lf 8781541966586139164680) (lf 16577896691) (lf 16577896691))) (node (node (lf 10330573028833030774792) (lf 7526983229984559317008) (lf 7453286337776762372134) (lf 10330573028833030774792)) (node (lf 12416639129) (lf 9150368779262130241576) (lf 12416639129) (lf 12416639129)) (node (lf 135804250415303) (lf 141303619682326) (lf 135804250415303) (lf 135804250415303)) (node (lf 13872528070710259286072) (lf 9002758782482003574796) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 122608365592731) (lf 8043537104443686584344) (lf 1071965570348187718) (lf 122608365592731)) (node (lf 12819325087) (lf 9371927869829187059758) (lf 12819325087) (lf 12819325087)) (node (lf 9224371956382669815962) (lf 909824992068845618) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105593) (lf 7748380186566983991310) (lf 2105593) (lf 2105593)))) (node (node (node (lf 110512261177481) (lf 3309875) (lf 1098989367538040854) (lf 110512261177481)) (node (lf 1433647) (lf 6346436651858344083484) (lf 1433647) (lf 1433647)) (node (lf 13826097355) (lf 9298140915524447191126) (lf 13826097355) (lf 13826097355)) (node (lf 16577781927) (lf 747672307484508168) (lf 16577781927) (lf 16577781927))) (node (node (lf 44531361898505) (lf 3408241) (lf 9076897047244492931098) (lf 44531361898505)) (node (lf 12148170917) (lf 9371729702649489375262) (lf 12148170917) (lf 12148170917)) (node (lf 16174948553) (lf 1157560353560641548) (lf 16174948553) (lf 16174948553)) (node (lf 8121131061) (lf 9003083039456151584776) (lf 8121131061) (lf 8121131061))) (node (node (lf 10404368998033204142090) (lf 7896026197850478526480) (lf 9002956955159259398182) (lf 10404368998033204142090)) (node (lf 11585104751533025091610) (lf 7379535391378320605224) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 5973385289) (lf 945844442769276954) (lf 5973385289) (lf 5973385289)) (node (lf 1702429936633724986) (lf 9076707888363561631756) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 1351717) (lf 7895990173451506008088) (lf 1107996566927278154) (lf 1351717)) (node (lf 1564861) (lf 9371846809433940754486) (lf 1564861) (lf 1564861)) (node (lf 16980353237) (lf 141300532609094) (lf 16980353237) (lf 16980353237)) (node (lf 3482023) (lf 7748542316153569624078) (lf 3482023) (lf 3482023)))) (node (node (node (lf 42333143932939) (lf 3162439) (lf 6567779565245240213530) (lf 42333143932939)) (node (lf 105015105872015) (lf 7896026204447548293148) (lf 105015105872015) (lf 105015105872015)) (node (lf 44535523139655) (lf 141303619682337) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727060930605) (lf 8781343808202534502408) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1728659) (lf 3506553) (lf 8781451909986754379812) (lf 1728659)) (node (lf 30239992635415) (lf 9150422816960100646942) (lf 30239992635415) (lf 30239992635415)) (node (lf 1089990970819895442) (lf 1157536164438687758) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 1135041812513849524) (lf 747674506507763724) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 981886983818403986) (lf 6862891440528599253016) (lf 9076689894855773044786) (lf 981886983818403986)) (node (lf 4094124077) (lf 7896161319033439420456) (lf 4094124077) (lf 4094124077)) (node (lf 1794139) (lf 1157533966891794468) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658288700) (lf 9224479999337111142412) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 161631833538599) (lf 8855256894083166552088) (lf 1099009158747635820) (lf 161631833538599)) (node (lf 14295867593) (lf 9298140897932261146678) (lf 14295867593) (lf 14295867593)) (node (lf 14967070935) (lf 1157555959674814538) (lf 14967070935) (lf 14967070935)) (node (lf 3457297) (lf 9076870019049658892302) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 9597689991) (lf 3440925) (lf 1098968476816801814) (lf 9597689991)) (node (lf 11342766245) (lf 8043708241229526974488) (lf 11342766245) (lf 11342766245)) (node (lf 963883583378350214) (lf 9150566947541339553850) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1827037) (lf 141304022384748) (lf 1827037) (lf 1827037))) (node (node (lf 43431850270731) (lf 3359055) (lf 7748434236359582302234) (lf 43431850270731)) (node (lf 1466419) (lf 9298140883638609985564) (lf 1466419) (lf 1466419)) (node (lf 131406606491851) (lf 1071945231127920648) (lf 131406606491851) (lf 131406606491851)) (node (lf 140203773255855) (lf 9076545756577952743432) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 47830836387863) (lf 3506559) (lf 9076743930354720194596) (lf 47830836387863)) (node (lf 1515577) (lf 9150566932148176764958) (lf 1515577) (lf 1515577)) (node (lf 48934106587207) (lf 141299189956630) (lf 48934106587207) (lf 48934106587207)) (node (lf 140204310323383) (lf 7748371178268217606156) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 52228882915351) (lf 9297870665461944008728) (lf 9224471013028577312818) (lf 52228882915351)) (node (lf 4228341815) (lf 9297996778346138517550) (lf 4228341815) (lf 4228341815)) (node (lf 138003676356811) (lf 1157540564095877158) (lf 138003676356811) (lf 138003676356811)) (node (lf 9445881521099734106334) (lf 9224065669270903930894) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 40134926016521) (lf 3457321) (lf 1071954575231434774) (lf 40134926016521)) (node (lf 1417261) (lf 6715326497336932417564) (lf 1417261) (lf 1417261)) (node (lf 14564270217) (lf 9371909873022863589454) (lf 14564270217) (lf 14564270217)) (node (lf 1982694) (lf 9076428662987640897544) (lf 1982694) (lf 1982694))) (node (node (lf 96217938911367) (lf 3440993) (lf 9002920919765170602010) (lf 96217938911367)) (node (lf 1089973376620322962) (lf 6862963501421172195358) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 7583965261) (lf 801729253753634828) (lf 7583965261) (lf 7583965261)) (node (lf 16846348531) (lf 909801898767892488) (lf 16846348531) (lf 16846348531))) (node (node (lf 1269787) (lf 8855148803294062952464) (lf 7748524314949199642662) (lf 1269787)) (node (lf 16711622837) (lf 7822230227550390878248) (lf 16711622837) (lf 16711622837)) (node (lf 135804653068487) (lf 141304022384662) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905775554745) (lf 801717706734059532) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 999903581619609754) (lf 9371702677753190219800) (lf 9003083073541012045894) (lf 999903581619609754)) (node (lf 17114325175) (lf 9372062977818008420398) (lf 17114325175) (lf 17114325175)) (node (lf 6241869853) (lf 97867340283954) (lf 6241869853) (lf 6241869853)) (node (lf 3195139) (lf 7305712371992677990414) (lf 3195139) (lf 3195139)))) (node (node (node (lf 900812294115631238) (lf 3359031) (lf 1098993765584617494) (lf 900812294115631238)) (node (lf 11142328850567662002214) (lf 6862945485923151052828) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 59928551710733) (lf 9298276023513268551766) (lf 59928551710733) (lf 59928551710733)) (node (lf 15503794345) (lf 945830694041600008) (lf 15503794345) (lf 15503794345))) (node (node (lf 82209907429036952849072140) (lf 3506545) (lf 7305658340891777351716) (lf 82209907429036952849072140)) (node (lf 134702591025317) (lf 7600878300367170224158) (lf 134702591025317) (lf 134702591025317)) (node (lf 1522266157846528083) (lf 141296773808142) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 68727329169461) (lf 9224470989938833129480) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 87421711769747) (lf 9371864802941729341456) (lf 1098969576329019430) (lf 87421711769747)) (node (lf 16845873339) (lf 8043618178033072422952) (lf 16845873339) (lf 16845873339)) (node (lf 5973286937) (lf 1071945232335880218) (lf 5973286937) (lf 5973286937)) (node (lf 1144052860663513274) (lf 9002956940865608237068) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 3557072901) (lf 9371729699350954491928) (lf 9224444004624952574026) (lf 3557072901)) (node (lf 2105535) (lf 8043708257722201391158) (lf 2105535) (lf 2105535)) (node (lf 16980353181) (lf 1098987171535028294) (lf 16980353181) (lf 16980353181)) (node (lf 3178761) (lf 9076707889463073259534) (lf 3178761) (lf 3178761)))) (node (node (node (lf 42334217707533) (lf 3293511) (lf 738675008532152346) (lf 42334217707533)) (node (lf 3288719377) (lf 7379535384781250838556) (lf 3288719377) (lf 3288719377)) (node (lf 61028197556295) (lf 725157614459142152) (lf 61028197556295) (lf 61028197556295)) (node (lf 1957999) (lf 6125057697579801018376) (lf 1957999) (lf 1957999))) (node (node (lf 10537345171) (lf 3219847) (lf 7453376408669798318116) (lf 10537345171)) (node (lf 65425170161703) (lf 7822320294045380313118) (lf 65425170161703) (lf 65425170161703)) (node (lf 1531274456747122770) (lf 141296774512654) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 69827109511223) (lf 1098955282677153804) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 51129237069837) (lf 8043483061248158040088) (lf 9002920932959310135346) (lf 51129237069837)) (node (lf 4094074909) (lf 9372026945722454507560) (lf 4094074909) (lf 4094074909)) (node (lf 52232909905947) (lf 1157536165915082788) (lf 52232909905947) (lf 52232909905947)) (node (lf 9445872513900345000124) (lf 909805195020648462) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 127004935774343) (lf 7379535382582227583000) (lf 1126034055449444460) (lf 127004935774343)) (node (lf 1736904) (lf 9372026953419035902006) (lf 1736904) (lf 1736904)) (node (lf 14967038159) (lf 1126010968322555978) (lf 14967038159) (lf 14967038159)) (node (lf 3227927) (lf 9224480000436622770190) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 13355835527) (lf 3359007) (lf 891803990382395414) (lf 13355835527)) (node (lf 97318121808009) (lf 7896161310237346398232) (lf 97318121808009) (lf 97318121808009)) (node (lf 1646665) (lf 9372026963314640552008) (lf 1646665) (lf 1646665)) (node (lf 1826977) (lf 1157560360539963508) (lf 1826977) (lf 1826977))) (node (node (lf 25840603750411) (lf 3293523) (lf 9076599809669085937690) (lf 25840603750411)) (node (lf 168228903354419) (lf 6420223629252828135454) (lf 168228903354419) (lf 168228903354419)) (node (lf 122609439662223) (lf 1125988426656464904) (lf 122609439662223) (lf 122609439662223)) (node (lf 1144046262788145326) (lf 7748434226463977652232) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 1252047977422454807) (lf 5829873768000938803216) (lf 1125990074984267812) (lf 1252047977422454807)) (node (lf 3825639465) (lf 9372080983420424912926) (lf 3825639465) (lf 3825639465)) (node (lf 52232641470487) (lf 141300800765974) (lf 52232641470487) (lf 52232641470487)) (node (lf 9372063017957968232630) (lf 9076536751577721241612) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 34636696838159) (lf 6641584554839210524696) (lf 9002920943954426413126) (lf 34636696838159)) (node (lf 4228309039) (lf 8043708253324154880046) (lf 4228309039) (lf 4228309039)) (node (lf 120410684874907) (lf 1157555957258895398) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445881518900173848766) (lf 7453223274187839537166) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 9740205152083120300036) (lf 3391789) (lf 909835981346619414) (lf 9740205152083120300036)) (node (lf 11879686309) (lf 7600770212876601507868) (lf 11879686309) (lf 11879686309)) (node (lf 50033081278475) (lf 9371927887421373104206) (lf 50033081278475) (lf 50033081278475)) (node (lf 1958119) (lf 7453124191697502322696) (lf 1958119) (lf 1958119))) (node (node (lf 783713206245908614) (lf 3539297) (lf 9002956948562189631514) (lf 783713206245908614)) (node (lf 33538661834789) (lf 6862972508620426952734) (lf 33538661834789) (lf 33538661834789)) (node (lf 7583965201) (lf 909815644810723340) (lf 7583965201) (lf 7583965201)) (node (lf 16846315699) (lf 945830695786921992) (lf 16846315699) (lf 16846315699))) (node (node (lf 32437539397643) (lf 6715371526736136437776) (lf 7748542329347709157414) (lf 32437539397643)) (node (lf 1531963) (lf 9371756729744811786280) (lf 1531963) (lf 1531963)) (node (lf 1108004270019068102) (lf 747686059164614682) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2056315) (lf 7453376395475658784780) (lf 2056315) (lf 2056315))) (node (node (lf 270367) (lf 7895981166252251250712) (lf 9224471024023693590598) (lf 270367)) (node (lf 9371806279240076607646) (lf 9371864822732938641460) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8389369933) (lf 1107983375673507890) (lf 8389369933) (lf 8389369933)) (node (lf 3260675) (lf 8781451897892126474254) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1812045835) (lf 3350935) (lf 135247849947158) (lf 1812045835)) (node (lf 16040468655) (lf 8043537106642709839900) (lf 16040468655) (lf 16040468655)) (node (lf 114912724082829) (lf 9372063002007264231514) (lf 114912724082829) (lf 114912724082829)) (node (lf 16711753897) (lf 1107960283042856968) (lf 16711753897) (lf 16711753897))) (node (node (lf 97316511015053) (lf 3277175) (lf 8781397866791225835556) (lf 97316511015053)) (node (lf 16443154597) (lf 9371765731446508404766) (lf 16443154597) (lf 16443154597)) (node (lf 185823505596499) (lf 1157515273717448718) (lf 185823505596499) (lf 185823505596499)) (node (lf 139104664576181) (lf 6124958620587021942796) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 120409073885339) (lf 8043744265628499492880) (lf 9076897053841562697766) (lf 120409073885339)) (node (lf 16845889723) (lf 7896107275837910876200) (lf 16845889723) (lf 16845889723)) (node (lf 16711885015) (lf 1107974029354909722) (lf 16711885015) (lf 16711885015)) (node (lf 2072701) (lf 1098955282677858316) (lf 2072701) (lf 2072701))) (node (node (lf 11544101029) (lf 7896017195049270280216) (lf 1071972167417954386) (lf 11544101029)) (node (lf 2105533) (lf 9371873831031705026614) (lf 2105533) (lf 2105533)) (node (lf 8523604059) (lf 1126008769299300422) (lf 8523604059) (lf 8523604059)) (node (lf 3178765) (lf 9002956941965119864846) (lf 3178765) (lf 3178765)))) (node (node (node (lf 81000834017453136196747268) (lf 3490121) (lf 9224110711864247484442) (lf 81000834017453136196747268)) (node (lf 3288670225) (lf 8043618171436002656284) (lf 3288670225) (lf 3288670225)) (node (lf 52232104501263) (lf 725164211529007112) (lf 52232104501263) (lf 52232104501263)) (node (lf 69826438094895) (lf 7748371176069194350600) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 14295474323) (lf 3342715) (lf 9002902910864219226148) (lf 14295474323)) (node (lf 93696104730989123407757334) (lf 9298059819944828796958) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564368595) (lf 1157559254183215118) (lf 14564368595) (lf 14564368595)) (node (lf 1684415537923153974) (lf 6125012663782550487052) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 10478164998020239958042) (lf 6420178589958019465240) (lf 8781596032871411892274) (lf 10478164998020239958042)) (node (lf 8389107741) (lf 8043618180232095678508) (lf 8389107741) (lf 8389107741)) (node (lf 67626072694811) (lf 1157559255659610148) (lf 67626072694811) (lf 67626072694811)) (node (lf 69827243729007) (lf 1107963581577740302) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1035927981531660455) (lf 7600959361861928157208) (lf 9224480056511715786868) (lf 1035927981531660455)) (node (lf 1468220762757857351) (lf 8043681238323460374586) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14966972575) (lf 1157555960211685458) (lf 14966972575) (lf 14966972575)) (node (lf 3375385) (lf 891797393312530454) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 13745036271621) (lf 3195173) (lf 1071947978161569814) (lf 13745036271621)) (node (lf 11342749833) (lf 9298140881439586730008) (lf 11342749833) (lf 11342749833)) (node (lf 14027399367) (lf 9372026965513663807564) (lf 14027399367) (lf 14027399367)) (node (lf 1810593) (lf 5239505895649074839560) (lf 1810593) (lf 1810593))) (node (node (lf 9961448981879765196810) (lf 3490133) (lf 891797395863027738) (lf 9961448981879765196810)) (node (lf 133602945179827) (lf 7379454321087469649950) (lf 133602945179827) (lf 133602945179827)) (node (lf 8191291231262545068174) (lf 725164211797442572) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577380161132323012656) (lf 9076599799773481287688) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 31337759301641) (lf 6420178585559972954128) (lf 9076897052742051069988) (lf 31337759301641)) (node (lf 8120639529) (lf 6715398561528040243240) (lf 8120639529) (lf 8120639529)) (node (lf 65427317907479) (lf 17247862806) (lf 65427317907479) (lf 65427317907479)) (node (lf 66528440393817) (lf 7453232280287582666764) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 86441664369572614550798350) (lf 7527028270378879615000) (lf 8781596043866528170054) (lf 86441664369572614550798350)) (node (lf 8523341871) (lf 9371900848231422787630) (lf 8523341871) (lf 8523341871)) (node (lf 8191345281055680184474) (lf 1125991177113255974) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056889) (lf 9002749776382260445198) (lf 1056889) (lf 1056889)))) (node (node (node (lf 110510650499207) (lf 3359023) (lf 1098987168514752534) (lf 110510650499207)) (node (lf 12684992653) (lf 8855148809891132719132) (lf 12684992653) (lf 12684992653)) (node (lf 1486237360156401674) (lf 9372081009808703979598) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 16577847527) (lf 9002650693891923230728) (lf 16577847527) (lf 16577847527))) (node (node (lf 927837191354310790) (lf 3285391) (lf 1107970178648211482) (lf 927837191354310790)) (node (lf 11363716799950966136882) (lf 8043564129339985739806) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14027448465) (lf 141296640294924) (lf 14027448465) (lf 14027448465)) (node (lf 8389599349) (lf 1071931485487726600) (lf 8389599349) (lf 8389599349))) (node (node (lf 50029859659787) (lf 9150368766067990708240) (lf 9076707902657212792870) (lf 50029859659787)) (node (lf 67623924949019) (lf 7896026211044618059816) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973401685) (lf 891801247240732698) (lf 5973401685) (lf 5973401685)) (node (lf 69827243499579) (lf 9076689873965052117004) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1319071) (lf 7379481339386699038744) (lf 9076743951245441122378) (lf 1319071)) (node (lf 499761) (lf 9298239976024551850036) (lf 499761) (lf 499761)) (node (lf 14832853197) (lf 1157536168196784198) (lf 14832853197) (lf 14832853197)) (node (lf 3326211) (lf 7748524301755060109326) (lf 3326211) (lf 3326211)))) (node (node (node (lf 5033385995) (lf 3473729) (lf 1126030756914511894) (lf 5033385995)) (node (lf 16040452263) (lf 6715398554930970476572) (lf 16040452263) (lf 16040452263)) (node (lf 14027432077) (lf 9372081032898448162936) (lf 14027432077) (lf 14027432077)) (node (lf 136354878521512) (lf 7305604282303086018568) (lf 136354878521512) (lf 136354878521512))) (node (node (lf 7674638256168252850312) (lf 3408249) (lf 7305712384087305895972) (lf 7674638256168252850312)) (node (lf 31339772698647) (lf 7822257243650597011486) (lf 31339772698647) (lf 31339772698647)) (node (lf 133605361344659) (lf 1157522970298957838) (lf 133605361344659) (lf 133605361344659)) (node (lf 139104664330421) (lf 639588120148426764) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 120409073868947) (lf 5829873772398985314328) (lf 7748524321546269409330) (lf 120409073868947)) (node (lf 16845856923) (lf 9371864816135868874792) (lf 16845856923) (lf 16845856923)) (node (lf 14564368537) (lf 747687708901818404) (lf 14564368537) (lf 14564368537)) (node (lf 68727732019293) (lf 9076870017950147264524) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 30239724216359) (lf 7600878297068635340824) (lf 9003083080138081812562) (lf 30239724216359)) (node (lf 1450145) (lf 9150548930943806783542) (lf 1450145) (lf 1450145)) (node (lf 6376054815) (lf 111061479817290) (lf 6376054815) (lf 6376054815)) (node (lf 3211535) (lf 1098956382189486094) (lf 3211535) (lf 3211535)))) (node (node (node (lf 112711552966797) (lf 3244363) (lf 7748380193164053757978) (lf 112711552966797)) (node (lf 11879702697) (lf 9371783744745506291740) (lf 11879702697) (lf 11879702697)) (node (lf 100948774286038799349235726) (lf 801729253485199368) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1648386740299874350) (lf 9076536749378697986056) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 14295670937) (lf 3441021) (lf 909817291930681380) (lf 14295670937)) (node (lf 135801968418983) (lf 7896134291938117009438) (lf 135801968418983) (lf 135801968418983)) (node (lf 1745107) (lf 1157562552718147598) (lf 1745107) (lf 1745107)) (node (lf 136905775538391) (lf 693631315676971020) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 12684861595) (lf 7379409281792660979736) (lf 1071954575231909938) (lf 12684861595)) (node (lf 16980091067) (lf 9372026947921477763116) (lf 16980091067) (lf 16980091067)) (node (lf 104576584825608357357895706) (lf 1157562554194542628) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 115457138711704186634747966) (lf 6567734522651896659982) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1384489) (lf 8855337958876459368472) (lf 1384489) (lf 1384489)) (node (lf 118211393167559) (lf 9298086856935755857978) (lf 118211393167559) (lf 118211393167559)) (node (lf 778321) (lf 1157560358258262098) (lf 778321) (lf 778321)) (node (lf 3490073) (lf 1098962979258581014) (lf 3490073) (lf 3490073)))))))
set_option maxRecDepth 524288 in
private def p42481 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x79295ac2df05da0f12959c6b30c5d4ac607280068e5f0a9c15786b30d6e0b1c891472d9e6632bc7988f090d4e142c16b86e502161cb4397812ca55f116c04152ad85ae076a955c4d50a454aa63f887b9104e078a953c84b109a1f0c3e2885b101e0f14952c60702f54a8e0f081152543209c94fc8bf0fe14a7630a83e3079e056c0d7529b8c3a185407680e90b414a662bb9200a52f189c1f183e100fa0372925c6b1249502b63d287a3015a4a5635b929386b61d3a948d27b07f14a3e454886e8f8320ac26b87c111314a3600780b8a51748cc402528980061eee3de87baa50f485c1fc52858f8220aa940c82b07fa482e3e08870815b02b40ee920b0d5e18fc925526790d20ff2924c8ef0fbd491e92381e6a41702b43d487a32416499c05687a90f4a1e8c23292490ea21d3419b862d0d521ad43498247044a099493e92811bfe35646ea8cfb1c2e122c02d8ded0aea110443f87b510860a6491e82b103b635ea940c2e914d621043d8882303cd49f63d487a70cb2196c20b81ff07f2078c93dc86f115220a2924c46524ce07741e783dd060a02b43d487a70ace49ec2ca848b0886492493e8dff25021ec443483f9082e4a0e31b8658a503224426a927f89d60fc293ec7a90f4e1e943d182e924fa1ec4420829b066e1d3c3168693048e079c41487bd10de47fe8ff83f8a4fb1ea43d3882310d207941fc81ff082e1982924c0ad0f521e9c6e18dd505d2492453588410f6218dc32d882324b949263d287a3066e1d3c354822d1ba2091c92481e70f72209a93dc0ad0c3a185492d859ea4f30fe493bc8690f6221f42205267815a499c93ac6a924ad498e5f283fca4b71ad492bc6370c5d482e31b8690a40314646f0c3fd17d3135c5f2c86915ab23bc448440b91aa21fa056c7a50f4602b43a8874d0c5a1aa435786b50d6e480419b840b112e1ef44238ad50c62382c5358db095ab36d470b8a6b85d20a6a205c40b14d636d41748e1694d7496c174925688170cdc20583cf03ba0f74182925914d6134c5f28ad524b52f969318e0895ab0a6c42087b111a61b1437c4a6b87ae077430e83e31bc21124225845b030e2b54535920b1aa92b563d387a317ca1bb45f44a6b8f521e9c1f083cf24ea1bb45f58a6b0ce604d45c48ad5016a09b293ac7a30c2a0f8c1e78a6d026a49ce0d78ad69bc31ea43d287a324e649943768be917de2f5c5fa8675171608945ba86671bc215d46a652738a1a189c30a849d0946005c938440b83ba0f3c1ee83051b6637dc7088e1305d20a6c42088470f621ef446988970816147469152718846104a205cdf71c261ea43d387a50c46185437c84d30d822f8432c84230a6102b6056840b0c5e1aa435b9266a4df1adc317526988b60fc2205c7a50f4618b43a7835b015a102c933cdb524b718c46d8440b8f4a18b43d3850b0dc102b620585670f4a1e8c92d862d0e9e0cdc056926924da37ec93382e90c7237fa933c62d0f4a1e9c37182b1051e0a4c42087b1104621a431c926697a319dc3398bd0a4cf07741ee83cf060a499a936c62d0f4e1e9493684d709aa13ac37086391c2e146431d8dd0a4db18b43d387a5112e1ef4423829b05320ba415886e30c72385a934c7a70f4a37dc70886e10dc613ac91fc2b1184102b619b856724d202b431c863b1c26373462cc2e90a32495261dc6c30d82308614c925309a92e064548896815b187430a859f066e49a42b380ad108e1ef444b8b8109a901be0378cbe970313ac3d487a70f4a1e8c36286cb18b2317c3388c3b12b7110c1f840ad879e0cdc30e86150b3e07743d487a70f4a1e8c1f08299247a1b343638c5918be19cc3388bad1876089413680ad08862e044ad8c2100de19a465f923f1ae549ae45f8894a4d337dc31c828f03ba0f741e783051bfe0ba414d88410f62208c43492678f521e9c3d1863b1b8607940f381ff0cc2105c1fc86750cee2fba92dc40b0c5e1aa4357925b240149963d487a70f462fcc5f5867117a5497e2118658a4b7496c92f8e0903ba0a3c1e783dd060a498e70b87a90f4e1e9431186150cb2108c2988dd10a3249865ee866317c1497e92d81dd051e0f3c1ee83050ace1ea43d392490f72209c32d925d83fe0792924c7a70f4a211444a82972492135292dc2e924b3385c92bc6311c15495626b829b24a7225c4548846a4a309340f3440b8d6a102c317524f91de2102926ce1308de3752925c7a70f460f741e783030e29492636486cf17e1491e41187b110820a6a205c6b509fe188c30a80e709ca001c20586390a7149168fe8840a4870b9c695523b81ce48ea920c44d245d48fe1f083cf047a02140ed8229010e09b405480f5000d48f615d82988faf23ac3eb523b89fe042290ac7a70f4a485291cc8bf108948de21f9235800621fc919c8d50f6548c601f80dea45f13fc1f8522da3fa078a915c6391c2548a63798baea44f1bc461e52258f4e1e9416486e2a4471104441c8a91105488602f8440a43f005c003521d88de486e220921987fa485e906887ca42b13f437052138c6238425d3d2071ba12e963d487a3174a2e9c3388440a4230b2c371520f801e001a906c8ef10d1482e3188d4ca41335446f385751bed481e3188dc6a40b30dc3398c30a40714cc38952019bf618c46fa51ff882e19628fec8ef104547ee23783fca3f31ea43d1825f0d25) (q (ReplayFast.packedGroup 6 0xb7e00e800b001205ac010801f0316148c0b882df03ba022c433857b049a001c00d88871ebe190431748878c8a18ba2bdc01d001600240b585230af6219e3598cc51e2e0b1c084810303b2157c198812c8af7000495182db055e0cdc95e42ed86ee4b0a16fc1710042007c0c585230ace0b7c2bb857901ca07740458009003a0004176844b000e119400d848b0af6093496747ad814a1e1641285fb91aa1f822bdcf5f0bf63d32176cf470bf63d0216fc56702e2062c04582df0aea00240728021003e148c0ee800b003a0bb41ad847b0e5e091c16d92a285db3d9c2fd8f5285bf0024010801f0316148c176857b05be1d0e123847a8af73d847b385138d66208216fc18b05be008400092ce85bf007c01080090016119404a92a305b60b7a176c021003e00240058001049a078c951882505b61ed43f080a508ca0b7e2258f491e1a1adc072886682e3008400f818b0a4605ac01180c5037a0304045817105da091c126824b012a144c3d6874300120004963844106d221f444087b10f721fb44798117022a0b7c2bd92c30f9a1d04483879b0bba1e123a1c28f003e06f400087430881144628b85110c191d0e004800110fa22043d887b90fda201c3a147ad8ace15d42bc87ac90cf0b1c15548218c7e18ba3d6c021003e148c0ee80c1001600743d680808fe321a43d8887d08791eb611e80e508f6444489185fb8d62001c00d852d09d1144e123828f02d6002c95585130102020c117844d0bf60fe4410466d89fe13922fdc0090002219c434886d0f5a1ec43dc88b910061fc40a6811506d20b7c2fd92c30f4219b2410c081010608f4443845b2202441432092b28e87053408a8369068615ec303c90910a5148e17992b68a27159c0b5800b0a2615dc0408083047a116c88290fd0d660394965451382d6002c0408083047a116c883847b86b608b2176c02103160004967847b0042007c0c592a305e60b6c0b8816b0182002c17692ab08e611c42bc81e3104e1ee43f881170a1a020411e90f3222a444c88b86b30c8a144a23ec0e725950bb601082ed11721eb441042ed88ca148c1bb83c108f604ec0058009037a0314010801f03164a8c30382f305b605c40b580c105da11cc21a84710aea15e4336869b03c6209c3dc87f1022e143423e46018c6e144e3c3871c88fb020411e847d0c7643d431f90f888fb11f4397800501da1054878447d86b6089434a911c85db16bc0058009037a0314010801f2546181c17682f305b605ac0f184650ace007c06280c7037a0304004800b1046209c3d887b911da1fc408b850d0a2611f40408083089a19b43388743047a180422591050c8a43ba300c23d0c02221e22d90ee8c031054002872f06b6112c883447d8baa11f444787cd110e2314968869f0cd9148e23d85af001600240de80c50042007c0c592a30c0e0bb416f816b258615ec0bd87cd101a204445187c30f8e216c44592b50042062c00092cf0f4218243008021003e062c95182f3018e0304004800b25a220843d688b90cda4aac29192a9022d148e23885750a45208641081e2a5a310d4228447b8042062c000847b259f0294966c7e10f6a20940f152ab8102020c11e845b21fd11ee010818b000211ec1b492bc88f700840c5817100024af400481bd018a008400f92a30af61f3448388a310a60b7c17692c305e60a3c1a192cd08f611e40f18823104e1ec43dc889111da1fc43a081170f360f1442d87c3101a05ec30185b525554b3695182ed05e64b243a0922d11d94b263cd85e10f094af695e814ca58b1e6c3c2457b901621642bd52c38f3a16ec1e2817b10b64ae647e880ca54b1e8434f8837878a232c466885e8c0f0dcc119883710761f0c3e3885b102215ee95292b482e3062c00f8021018a181c0b8824d049602542bd8d6385ce4ada2bdc16b0046007c01081bd0182358c1bb92b70016030496292b90046000417992c907f2020404192c3089a10f443d87ad117219b4318869b047a437c874857b21d54b2e27f84e6a593000443487b110fa10f42268082a58f00040a688070f724b064408440a5730204041823d08b643826b1c00b02d6358c95b85fb80120bcc95a885910b61f343e188531146241c406817b0bf6180c2d785b50b761e1400092b907f24b041a1814d100620143d887b50fda224c9558116a5834b0429181170fda1ec44768740a58313543a092bf912623c646a88f0a573000443487b1100623b40a68741068505c60c5816b003e0084060800b00024a8c1738d6325720da41bb8171257e4b040a652c5810208f487252c18042007c95182e705da0bcc0f1800b0182007c06381bd0002208c41288270f621ed43dc88ed0fc21fc405281170a1a11946b1851301024b04961c23d21be191487552c1847a437c2edc423081915ee395925e8a27176c23c851b08e2144c30688ab0f9a2294483857b0f0a1d0a95fc021257b48b44014d639ac64aee11e8080a573008400f818b25460bb4173860702d603140de8009256a216442d885f0f9a1f0c3e38853101a232c0bd85af0b7216ec0f180c5018e03040008821104620943d687b10f6a22e4401887d11da1f840a680a506864ae4957843f22d54ae633687410ce21a7a303c01f004203140de800900160dcc119883710761f0c3e3885b102205ec30392b5256f04543f887b9104e) (ReplayFast.packedGroup 6 0x4c2c1e783c70e6e05ac0e9897510224c1a96fc00900164b7c65492fea5bf05ac004800b0002040c08580e501ce13ac96f92f51e123c3c19f857709aa4c3e0a68893100b235440252f58476076a96fc16b25be4bfa961c01d003e4b6c0c58023001203040de80c700420be4978897f12e64bd41e783c702d64b0c32a8657131626343d0930f01ca03e44c283bd01021af497643bd8a9216d427a889b113a1f0c3e288df101e1ca41de817aa61f1cdc0b59307820a16e61e783c70a12142c2dc876f06ee263a97ac01d003e4b6c011897f02d6030497a816b260e0e0404053078e6e05ac097930f020a49a41f880e501ce11841b09306a61f05ac55653078b4a25f409d8988a5eb007c011897f25d303046bfc10b155b0f9c041435383a6020217cc171031604bc011801f0042031406381bd0116002400582f906a60f241e883dd25b22ab46bf897312fe0cac961c97906de4c1a6bfc005065a0cc419392e5153a2a6c96181d501ca3c1c7848d7f03f52ab60b592e907ba0f440b5832d06620c9c19a92e5153a2aac54d8a9902124b0c0ea85090a163c54361877315594b0e0ec8f191e0e0d6c1128f0903ee35fe17586471e2d0d4e17c817102d6062c011801f0042031406381bd0012002c00e92db1afe0f1c1e78353258625cc4bf930f12ea4bd4408c37301ca03e44c285b502f6203c40887c50f8e227441d823526220b6432b86bd131a4c4e2a484f4a6230b5c1f88655259e262c333898ea61f4c440e98f19261e3c1a988c18b25864c2c4bf530f86ae4c3612d822ca61725e41b783cf078e4c1e0b5810b0b7314241f3850b130216e40bd88110f8e222c2298773131e1994981c65513150d4e00e800b001206f406380c50042007c011817105f24b6c6bf83c702d6062c978897312fe4c0c081835302d6040c08293072613142c16c5307841e25d41f386551302262c3348f2286a70b1c78c83531e0d4c0e00f801d25b6062c010800b001206f4063802305f203140b88d7f25e225cc0b5930303a63c64783810506a6142c9765303803a4bc40b5810286a70d4c17e86b7055d35fe0c58d7f258625cc98192ffa5fe25d2982c8110f8e20ec11952f592ea076c08583e70caa4bd297fc37312fe08cc41d87c7102205ec2da85b925fe2612981d2c312fe05ac654897906de4b7c1c4898f0f3a16ec0bd88130f92240c3b386c32603195c4c652df99524b7c14283e51956083c65252df92f21e943d3898f131a042c361850b198535fe0b58d7f12e64b7c4ba837312fe05ac082823310761f1c408817b0b724bfe1f38980a5eb26044c586691e214b7e0818ca9850a0e040e98ca9194a0f926bfc16b1ac64b7c29e855f0ac615942ac8ab115e22bbc57a83730b6a1e7c0bd880d101e1f0c3e288ad113a144427742f982d6062c0978023003e008406281bd0182022c004800b003a0be497a8081010635fc18783c907a20f7496c92ff12e60cac192897912f60dbc97192d3044a25dc1cb82ed254e263c16086bd259d4b8e1b792e2a5ff0c3c1968331064e0cd49728a9d15562a6c54c822506de2a5c1cb80f3254e2a9436482c09aff03040b58083010200140de808b25b635fc1e592c312e608f4111825b0c7a07f497dc3a304594b0e6b192fb01e2158c1b78aca9aff05ac0978239047e08f496182230c7a4bf44bf8d7d0c5e1aa497683e7021535f66be8d7f07c94bf60e18d630c460f9297dcd6301e203cc2b1856515962bbc57a831b0b6a1b2497bc17b0582203c471884ca5eb05ac0c5812f0046007c01080c50182022c004801d01064bd41e492d925ee4ba297cc6af0c5d4bde0b5832d06622a7c1f38108a5eb05ac0608081047a08fc11c8083025e06f404592db25ee0e341e792f112e625fc00382230cae07b40f7898d12f60c5417692f5131d4bde0b592c3044618f496f897f000e195c0f681eb131a25ec9558315072e0bb44c787a525eb172c967877125e71aa431752db825e022c0df81ab025e4b5c09d92daa5e3358c2af92ef8ac60fba976c1d325d70e0416c52e992e64b9e1958102a5cb0da4187832d06620c9c54c8a9b25c70a441c792a705794b86324862ea5bf070c6b186230abe158c0848a9f25bb0e0414283e4a5b70f3404581ad076218442f685f71ac6272404a8a0ea5b306fc0d552d7879a022c0d683a7076218442fb8d6325ab27c404a89bca5a72a74198897ca5a3204c1e287c910c14b3e2e58772a59726b47a48b5ca5874b0c0d583e512e6188c6b152c3837e070c4b952bd8c6244aa95bc63d0c5d4ad6318916e9ecf040c7b38108a5572ae47a4897685f305c40b5818b003e03040408083047208fc11e80e500160be435686b71adf4484318911685f31134005800125560b6c08a87ed0f6221f422d82f9087e159c2ba8d6f259644426b7c35b0ea60ab43d285cb05961dca17cd0d11ade35ac17c52ab855e0aac1a8835b1afa35fc9554ad595aa1fb2955c2c307c94aa6881863121fd3d9e2af8d629ebf0b1c08142f985f23d7a7b0c64303ed3d7e17e83e49e93070c2b1812c9ac7070c09648ed837e0e9c0d547df8fbe23bc43e48a38c8e1914396c01b000d148e3e081e285bf2b54411417185be05c4010801f031600246b18523001600740b588a30e5922e62058892914700243188f2e90cf17ec43542df81ca0b7a2bdd1fd10f9))) (q (ReplayFast.packedGroup 6 0x93e0608233003a002c004801f004606f406380c5004204bc0c5817105f206ac4af883b078e13cc98d80848467062c00f801d001600240de80c7018a0084011812f02e20be40d5895f12e620ec1e384f3263625d4080898501ea0e344bf808b0982001c1e0931d1306100c41c81dd03de07b40f592ab263e0cdc1db82330bea20d425287cd0cde20fc127531f800225f40a283a9100626443d8879b0fda045c2ee931f09821294992c6550d254c761c6897f037a025495583ab076625ec4c886550cae262c4c68671062a4a921e0c01d001600240de80c7018a008400f8023025e062c0b882f90356257c27980f510760f1c0e085cd030e001c98d8975020226144bf808b00020f041b3897d028a0ea41d2880313224aac3d880950fda260c08b84030bba4c7498fc5e9131216ac277531d8982116c24f531b820204bc98ac3f1260f07042e6807f030d13ce00e800b001206f406380c50042007c011812f031605c417c81ab12fe20ec4bc9319255602544c183cf078e257c0e08973018213cc4ba836d0caa262c98392e5030e17242e68985107a2602279c83b078e062c00f801d001600240de80c7018a0084011812f02e20be40d5895f03824c544c2931f030e16a42e185cd0b9e26244c0898f26361e74367931d0e7a1d9c47f89010f8a1f1c44e888b09e615d4228531f8316007c0d5801d001600240de80c7018a0084011812f02e20be498a898512fe20ec98c92ab012a260c25d83cf12be0704000818500fe26042d8931b263a0cdc98f8991076e1e6c16d81150fda1ec440181470bae13bc4c385550bde18aa277c53f099a18342779323915a4c8647e889aa63f12ec1e7838d075e17d44bd862b0b7215843cf898ca63b0e34000897d028a0e8c1d4880312f626443d883110f361fb41e2811710c214fc2ee88b38f9222cc3065319874a4c644be531b8b6220ec1c681ab003a002c00481bd018e0314010801f004604bc0c5817105f200041e0836512fa05141d183a9074a200c4bd899125561ec404a87ed022e14fc2ee86f30c1a22ac45687cd0f86241c444878108a215e4963531590760f3c0c5801f003a002c00481bd018e03140108023025e05c417c81ab12be07044bf8973011617242ad80f7000e4c5419b9319255602544c184bb107218ac0f685f5076d4c661c683ab076625ec4c893178f3616e298ac01d001600240de80c7018a008400f8023025e062c0b882f9035625fc41d8973011600044be814507460ea41d2880312f6264495587b1012a1fb44c18117080620e428686f303de195c10784ff0e364c4687c851b221d20ee0c5801f003a002c00481bd018e03140108023025e05c417c81ab12be20ec1c181c112fe25cc04580f5020226149858975046a0f9413f92ab012a4c444c1483d8b6219a441e5311800e084441cc403003508d63d287a70f52263c4c6898b0b660dd436085490cce13d411a889d11c620e2985cca900fe0fc241dc18b003e00740058009037a031c0628021004604bc0b882f9035625e44bf897312be20ec1b183870716060c4ba898f111a26041f3898503b61b3c78a86570dd14b7e29e85550ac2156c4c3898d130a0c6c36485b30a3d22362db866b107b08d4229883d116a223241dc1bd018a007c0c58171003a002c00480c70042008c09782f9035625e496f895f038225fc4b980c107ca0a14146827f12ea262c955836d0f4202544c1930725ca061c2d485c90b9a173c4c28981131e1b3c33582350ed620ec4668900a5cb07040c292e4a60f1e841b68009001600042e885e90bea17bc4c48991130e0e7c3399307022a1fb43d88803028a1cfc119878325ea20d2983c3110de64b161e292c525ff216497ac909120d4b9625d89790c5614f42aa85610ab6261c4c68107130a0c6c07386c90a3e02142d589890886167a96fc00b00021e643d187a50f4e26444c7898d06e21b0c18d82c110961f0c42d83c5072a0e6c0a2811510064b6e47787eca5af1e643d187a50f4e26444c7898d073e4a9e1b8831b194f1b0c65341ab803a002c00481bd018e0314010801f004604bc0c5817105f2022c0df81ab035a0e9c1d683b1076a4b5c1c683c70c1e17dc4b1818715962bb43cd85b9254e25aa961c9bf012a27da953c10107e201fc1134af78dde1bcc50d4af5a22215d48834af183a6089a2dcc36506220a441e285b905792bbe47e884a95db273c04a8a14959726ec04a89de9563083c211872c92d726e404a89d492c7258c04a896a85f3022c0e18d630a7a184430c86230abe158c2b28559035a2a7c5788aef15ea28cc3cf80fb15961b2418d82f90a3e16c42d98aed15ee0e2c1f28187071a01fc558836d194f0b041e285b9909623f442d451f8f3e13d444d87c3115a237c306851f0e490be61428ab106da0b0442687c5107208ca0b8c18b025e007c01080c5037a022c004800b05f21cdc0b8830f07920f4496c85b912e60cac192897912f60dbc97192d306c20a3c15e884d254e1f141cb883912ee08cc408c22512e916e61e883c9061e0cb4198832725ca2a7454d8a9906c20dbc14782bd109a4a9c3e2839710722a5c11983bd844a2a520b8c2f902e2062c011801f0042031406381bd003a4b6c9788973258625fc39b816b0012002c96f83c72616204465385b90cae04144c2898d01ca0ef435e82d89023) (q (ReplayFast.packedGroup 6 0x29545118181000e07ac00d826d080e19543484181837a25ac56584f325a905fe04581bf079206cc2fc85f30bda183c2e883dd07a206f40bf8961135e269c4d2879b0b5e06ac0ba89a3101620343e687c3114a22b430685110a8615f44d587370e7229644d6417f81160f2496c80e325cd054e27781bf0046007c010808b003a05fc1d683b105ba054c4ce8995012a26842fb84bb035a053c5a68007094a3d8400d415385ba05fc1da83b1075a0e9c1e783c7071a13bc0df8023003e031406381bd0116002c00e83450bee06b40a7815303de28144f789bf13b629544fe879b0e7e175c0c089ff0c5614f45768a010dde0c543978781120e1f3442c88dd078a1c941b386bd25da26ca576c55d0aae27e40d589fa93ff175c3cd84bd13fe19cc3c189070f9a231434f41ef89762d342528007107207bc992434585ba05fc1da83b1075a0e9c27781710046007c06281bd0116002c00e8acb25862bb496a879b09e625ac1a285f3034e195c57b871701ea287e5589074868b007c277817f0762002c0de80c5074e4b541d68acb076a2bb43cd84f312d6008c96182dd079e06fc0458009035a0d142aa856115ee1c5c0be8af11e2d0d161a284c1143d228e38b88a30e2a1ac400384050a65287e08083f0868b060431542dd82fe0ed41d883ad074e0f3c1c684ef037e05c4011801f004203140de8009143e26744b089af133626644ca879b06d202540b989a1101620342fb84bb0f9a1f0c429885b078a0c5416e89ab068a158439f873b0c56269c2e089ac943f05fc1da83ad074e0f3c1e3838d09de06fc0b88023003e03140de808b0012287c98192d10bee4b8c0d652d1876a0ec41d683a7071a4b42981c969140a27bc4ed879b06d205cc405880d0f9a1f0c429885b078a0c5416e8a01068a1cdc39f873b13fa280c36d85c10edd4b8e97180e326054c1628e82eb13c54c0e2ad8104a5c712ec31580e302ce16f408252d1837a2b2c9618aed25aa258c3cd836902e620343e1885b078a0c54927c657142202544e54a1f82fe0ec41d683a709de007c062808b0012002c50f85f7249d295652a8a04a49f06fc5a581ac96e3108424f4b4d8806001a5a5c0e302052cde34984a494b7108c24f4a1f837a2b2c96a896312d60c44971417f89de06fc011801f0042031406381bd01160024005801d25b206cc30786150bda17cc2fb85f914b6053c0a8817f143e26bc4d389a50f3606ac08089a2943f0e0c1f2808b04fe4b0c50f8657166e0a7c59a821106152cd64518712943f09fc96a8aed07062b2c32b8af70e5e05f450f87178e2e18b438d4a1f9e663c5c17382091e511cbe157872f0d5a1adc39f873b0ede287a0bfc1bd02fe265c4d789a11336001c3cd809509e626544cc81f106060c2c597c6b3055905fe59a81bd02fe09fc4b592d509e62b2c5978b37860607b40034b2f855a1acc00381ed061505fe0bf83e494b7022c0df81b30bf217cc2f686150c1e17442778171003e008406381bd0012296c5978961135e269c4d2879b0b5e06ac0ba89a3101620343e687c3114a22b430685110a8615f44d587370e7e1ce436e899b135a0de43b74b358f36288c32b8a04965f002c00480c5003e05c42778a5b165e022c96c81bf036617b40718166965f022c0df81b30bee18540de837907ca0a1413f8963165e2cce1b9930502e52cbe4d880951369296e04592d901c6296a511c79b0f3e288a550c7cb116d296e277810294b31b643b74a558f3620d2526c1e9060520d64ed89d309e627ba277c1bf0312008406280c7037a022c005801d25e20c3c1e483d107ba0cb41988327066a4b640d985d10c1e17b42f985f70bf2038c41a84ef02a203f45238a4b09e62d0459f81ab1679292e5a68b4f03562d2a523cb33165e06ac59844ef804220d42778166906b1e6c3cf8b7089df0cdc0b8801f0042031406381bd0012002c2778835148e05cc52a8a4b149a29642a182330d861af452d835f0edd291e005880d101e1f0c3e2885b109a0f1452382bd05ca045414d8a95a49e1fb2523cb3707362ca241ac83514960db41128a46907b1c9c41dc7c511c120d61b78b33166a2cc42d78543100705d4306880d11fa22b2277c1bd09de200c1b78173101a203c3e187c510b621341e282bd05ca2d141cf8b1e9007294c04a8a4889df2c7404a8b2c835716ac0d543c1a5a205ca127c5a90b8617244c489850357174c2774171837a031c0628021003e062c0b881ab011604bc1e492d9049e25cc199898d0002002c1958979064a25ec3cf84f3028a200c3d887ed022e150c4af83dd07a20c3c1e082330d7a1b243618985131e17243b944f3871e16e21e0c1bd018e0314010801f0046062c0b881ab011604bc1e492d9049e25cc199898d065625e44bf895f07a20c3c00e800106da0d944ba92d3028a4c1c40189810f621fb408b854305f2261436485b10a3d0be604580f7000e08944bb80951306084c41c424f87a20c3c097800b00020cb41988327066a289c54d8a99155603f455286c90a9208cc1b68365152a0514983880315421ec42d887ed0a3e045a119c79f0582212c3e1885b11be0f141788724835713cc41d83c70316007c00e800b001206f406380c50042008c097817105f206ac4af81c112fe25cc0808985263625d4119898107820dd4127898f0b9e061a1e0c83d2605) (ReplayFast.packedGroup 6 0xb964bc81c125ae195c4c6879f063612ec4c3854305ca2614364851f035616a44b8898885cb26344bd89870de212ec0e085c90c5617d438b80f7143e0af60be8ab11e2d05d67a480fd07dd05461b3859e822b053c0b88023003e008406281bd00120454187815102ea267454f8a51065a0cd40cb8b2b0afa2d6a0bac30f06560cc419989d312fe25a43f68a0082a30454187814f02e2007c01080c5018e06f4004800b02ea05444b989610122065c4ca817307820da41b9899b044a264a0b9c79f0f4226ac32889a882a30f741ed830f037a03040458563065a0c9c19a839702e6065c04982bd02a2038c397816282a305440ec8ef482a30f741ed8151010612ec1f3846103b21cbc084862b1a66039c2fa85ef20da1c5c5258a4720ea16e428e8b3e82a308940a842bd965a2d942be8a5282e7289c54c8aab15360dbc3cf8173101a203c3e187c510b621341e282e505790e5e0de83970122065c58e8a490afa2c9a1cbca2715322aac54d8a9706de1e7c1cb83c08fdb065c2bec36f0f3e0f02277c095012625da0bac11506620c9419583dd07b20f441e4814f02e2007c01080c1011600240058b4b0206042c00280e507ce020c77a8ef90afa082c284850b048e3bdc13687ed05ce1a1c4f389dd1dfe1dcc33289ea822b053c0b88023003e008406381bd0012007408a8175133a2a7c5288d63033214f42af856516aa2d6c2da879f100505d608a814f02e2007c01081bd0182022c004800b003a3d244b98091032e0664049899502ea26820f7c3a507c905d67a4896112e607bc0ba80e3020a156c4b98007169a058c41c81f10bd2266427f81130a6626920bacc9f19463bd465081d903ae1cbc16982c704fa269c1f28ef90b5e0ecc1d283ab02ea26bc4cd899910161cfc17587cd120e1e020f7cf4913de13bc07181ee93df12ec1e683cf0756266408989a50aaa17bc1ff862b093e142493444ef89763d244b08d7f09de266c1b4817310161f3448389ef01ce0204041827d0702118422d87b10b3e128c4d3866f0d0e1a3c4d489af0f421cfc3c149ef9e9207ba277c225010107be5568104822b053c0b88023003e03140de80c10012002c0f7811509de25fc0488197137e25a40718b4b13de27f41e383cf07660e941d5930293fb2ccc65489b293df02041128160938721a41fd49718bd218aa1a9c35307191cbe25d85e905da26ec31584430ab60fc2277c4ef022a07bc0a7801d0e5d258e13f8ab1000e07ac111472f81c60584071810501161cba3d8c6150c2e0f92397c0e306f2193c2858ab10c5e0a8416c44ef822a07bc5a544078bd212ec1e783cd0b7e110c3974353812a024c95542ed8b7a16fc1f842698886127a08ac1ef029e05c4011801f018a06f40608009001613bc08a897f0122065c4df826901f20fba134c151056a274c4b480e504d2042a15ac3b3074a0eac52a426986de05cc40687c310b62934284850b13b60c4417683c514061e641c48772822b0ad4158835309de00140f7814f02e2007c01080c10116002400e80e501ce101c1348ef91dfa04542be83b31dfa195c21684230f6217bc299457d92c61442134c4bb0796020404181d30446193c32a842308b627bc25082690d25101e27780e701ca0ad41588353000a07bc0a78171003e0084004800b003a101c77a8ef91dfa04544b882470af925c6565896385ce0bac77b8f050c8e07f2203c3cb0182020404181d30446108c22d906920d611c412d838d930602444e142b990b60f1215ac353079e0f341c684ef03de05c400f8021018a06f400480e501ce042c2ad840719423be477e85090a163c0c32b8963097618ac2e885e90bea17bc3d883a3022a0ad415c83c510b2216c3e687c3120e20340b9896d12e225bc4b3851d0e7e1e024b1c1710012101c0f784ef01ca3be4650800b1dea0d4c00f8021018a258c12383ab0afb1fb41078ef6880f07bc974435389de07bc0a78171003e0304004800b13fa0d4c20380811dea327c0728ef905a615f41f243539a6a0d4c65149fd801600240b880c102a20a140f7810b07ce020c64f8ca31dea08ec1f244ef83de053c0b88023003e03140de8009001613bc1c683c7079e27f44bf8091137e0ecc1d283ab260629523f6c2e72546024c4ef47b18e2e4c14782411585b60a5c42087b10fda208c08c81150a3a024478281e106023bda4fec1ef02e2022c004800b003a27f45588ef493fb04140608aac93df12ec2fa8a5a92d7044c4ef4963871a06f44b1896b06de05cc40687c310b60f1418d924e89df07bc0b88023003e03140de8009001613bc4b48103166626cc0e98d35080d13be0f7814f02e2007c004800b09de040a4ddc4bb0e5f2dc431544ef818204142778c9f19463bd416982c707ca3be42bec27f04123bdc18182e70a2325ec04889ba89df13bc2888d3489df101c277451183a613be1f38088880f074c69892dc86cf138c27286b50b4507be00e92f08303038c0b0417f8446054e31e81fc82a302040ed8ef4829f05c4011801f0042031406381bd01160024005801d037e13bc0a9830f07924b640d985d10bda17cc2fb85f902fe05440a78181135e269c4d2899b0f360e5439f81ef06520c8c4d589970dda0d941a2c78105bb4bfc1e241ef935e1e6c4d281ab134626642798101132d06061ec83c9037a022c19583250666)))) (q (q (ReplayFast.packedGroup 6 0x1b24119836d044a2c620f6c335064e0cc419683dd061e158c07e83630976093c1b381ed16622dac5b38b690f3e152436485ab12c10d9e0898b4116522cf45a185ab0a921b2428f4363861e2d945968b3b16c21e7c2a486c909e608cc5a4836d044a2c6a0eac335064e0cc4196830f15322a6c555879f09e603f49698aa50a921b24119836d077905d60ba8a9f01222c820bac175037a158c07e81d501222c7c08981ed1649075625d824f15562a9455481ed0f3e06ac553417582ea02440498b2282eb2a5c04a8aa282a304540a781710046007c01080c5018e06f40458009001600740ba815112e6267404881970332024c4ca89a103aa0d8c3cc87a50f4e4b2c4d5810112c6268a1b1c173020208d42aa89a50226266407a8007056b07c441c41d5932e07543cc87a50f4e4b2c95389aa83ab265c4ce84bb038205cc0ea89a3046a14f430885550ac226944d5811303560c6c3648999134e147c1d585b30b6226b44cf838b08860f9424f84a308020964317830b0d660c0a11ac9a30976093c0f689a7035626920eac99d0ab607520f6c4bb038217bc1b3862a83ab267425d81c10b9218ac2f789a5022626641d581ed07ca09f40ea823502fa13fc78784230a363c2a11ac4ff20da146c211906883db26741b183870716264c965888d07ce267a0a8c1c1037a022c6b18f4901f603f4077853d0c22186431086230aca156454f8b2b16aa2d6c5ab809101261b243cf831b022606ac5908b530a3e2ce45ac85b30b620eac5ae8b510716110c1f284a302a209f4347825902fa075418583031e2a1ab459a4175822a07040a78023003e031406381bd0116002c00e817503da25fc04881970332024c4df89f704fe08d41c182b507ca0eac4ed811313f603d4003840788120d4e0f5801a856b1e643d287a714062804080896313f108d613f81c113a60ad411a83e50f321e943d38a03254e280211ac37d03df0e1c11541ed803a002c00480c7018a007c011814f022a05d40b8808b03de08d42be8555080e02440458353138e044c28880f503d915f60498199032e06f404587ed0afa1e643d287a7020216e44838a111426282c4b1c54912c516e62dc87a70f461c5c4b889e3143a2bdc4d449718f4e1e8c08989ed13d203d4376899b143d25a64f08113142d15f613f838303820f941d983a50756195c5118969120e28544f889df14221bbc18a8101141615242be8a0f0b86179c31584c1140e16c441ec60d107a22ba4b4c383038209fc1f283b3074a0eac32b8a2312d212ec127810112d6278c50d8a1d13e6285c50c854915ee15f24b5c11313c206ac4f247ed833202440de808b06a60f044e38101138a14fc3f687990f4a1e9c4e689cb12c71b042d989618c1a4c8c27a47ed8976093c4e481ab0f3e195c4e542358116101c11a457d8f3616ac39f83118c1a0c443c0440781ea258a188d2f5115508d60de808b06a608d431185550ac2156c4c3898d130a1e7c0d5898903821cba11ac4bb0782261c32b898d0f3e04044c281ab1312093c1e78235261625d20f6cb4d000e07b400d424f838225c20f7c01d0016002406380c5003e008c0a7811502ea05c40de808b049e065c0cc80930afa1fb429e86230aaa15842ad896112d216e413f81c1080e278c50d8a1706221e7c36484f3046627cc1b181ee880f09fc0e0811313d227843cf831b13021b240d583e50a3e27942d8840713b925a650685b912d51fb613f89690fda12ec32b89070b7207044c589e314361e7c27989f306fa0e941f287a30e2e287437789a89317044c4f4898113161e8c4f687170dda26a66ac899b82fa331a4c5c1c107ca0ecc1d289ed13b21bb41a289e512e3170c4b8498186361e7c1b1838b078a27ac42d86c30f8625de42582c08fdb09fc0e085b913be0c444bb865714221e7c27989f106fa0f943d287ed142525de1d983a5142a4c5c4f8496993aa241c4b0c9d7022627442dcc3ab0b71241e2f783ff0a6614e4401c6b10fdf18e4317457d812207040de808b06a626e42be853d0c22186431185550ac2156c4e389cb138a1e7c18d86c90356147c4e485b11382174622189ba8afb12ec0488199032e06f4045865713961e7c18d83c1138e044c28885d10afa1e944e687ed86e2329a2bec1c10afa18aa2e8c5c30b9227240d589c48afb150c18d879f0bd217d44e489cf0dda0d144de857d050a26c41b683c5107a21721a2c31b0f3e0d121e0c4bb0bde0ffc29c8397094a18e43d187a90d25093e00e800b0012031c062801f0046053c08a817502e206f40458979049e091c13f93190b7225ec98081150382053c00f80c5037a002c000879f063613cc1e0897d014a0df43f083e50f6a1e943f7898f022e0dc43618543046516e613f81e9149a09b4289830a87830c6c3cf81c109e625f41be83e50f461e943d48991131e262c1cd86ef06e219c416e92c8849f06f4060808b06a64aac4bc92d70382195c4c6831b049e14f430886190aaa156c96f8987020e26144c780e30d920e2c0c3851f25ca16c4172d3071301093e0e0897925ae195c4c6879f09760e5c4c382e50782093c31543c186361e7c2e885e90bea26244c886ed073e0f042be897d068b0d9439f83448afb07041be83a307c90f061cf831b0f3e0a14146897513160db433992c4872f12ec0e085ef0c5617241b3c5cd07e1) (q (ReplayFast.packedGroup 6 0x153425983e107ae09140e381d3083a2d1443c8279040e1f2c41945638f461e9c5f9819313da0c8420087a917de0db45e3854d09661e945fa87991c121ca433288e517961f1c43a841d09df1e8c0c989ed06da2f1c00e802d078225220c9c4af0f461e9c5f9836d178e15343d28bf50f320f841eb856309de03fc07e8bb314da0dc418d87290326237c12287c3038e25da277c4af0f461e9c5f987a509de2fd22b1c401095e1e8c3d48bef0f4e2fcc3d28bf516ea199c70484ef8d8603fc5d94401895e1e8c3d48bef0f4e0db45e384b30f4a2fd43cc86bd0cb218b4371840116ea09d433383750d42231c3e188fb0ed616ec0808a6c88031e9c3d287a906da196431686e30c7a198435e84af0f460f841ee83d7029e074c00e82450802018c3d187a917de1e9c5f9836d178e1534259879906421ca447087c5032606ec3f28a6d00f2252413d80d28327018c3d187a917de1e9c5f9836d178e15343d28bf50f3213bc0c98665129201f45e544af86da0fba229c7a90f4e1e9437083bf8c5a19621b6c56307e21e8c3d48bef0ac62f2c25787a517ea19942db87a717e61e641df836d129209ec35088c70f862224229806d14da04042858bb30d8638221b6c7a30f522fbc3d28bf50ac62f2c332836d003a189c1f183e101be02a40558b8b17ae1a5c33a8e04877f1e8c3d48bef0ac62f2c25787a517ea19942db87a717e61e642dc806308a6222444587c30f8e231c48086a1077e1dac3618bb30f9f03e400345b98f46158c5e5836d003a189c1f183e101c216e44a441938f4a1e8c5fa83770b761ea45f784b704f606f43d38bf30f320f8c39488df11c21f0c3e2880d0fca22bc0bc80cf0c1a04bc0c9808b018e2b5a2b1c7a30f4a2fd42b187a717e61e641f38bd90d8215242d985d18e52237c3e1889b09e916e63d187a917de1e945fa8665197e01b4536857d86c6001a0cdc7a50f462fd43cc861507c60f3c2dd83770c1a05e41e2819b025e49ca1b6c5630afa0db22b1c7a30f4e2fcc31183dd064216e46b189ec86db1e8c3d38bf317b215243d28bf50d821ea45f785630cca2f2c3338b750f320f841eb872911c21f143f284310782324c4a4827b0dd21b8429e862d06da091229ec06300fa25240de853c8b730c7c1908b45009227b22d4c52117c515f63d187a917de1e945fa83e7179619942b1c431191914f625b80d28a3f15e46ee451184f612dc35044f386e21daa277c3770b761ca43b588df080f23f447d440181fe27b21e0c62707c60f8403e80e0877b1b042a485b30e5213c499088de872f1aac90a438d8c9e18ba1c5c7cb10010db60e9865a86cf16ec0bd43638c3a0f8c1eb80e3030d0d761eb83cf015a0d82119c6b504650d4e35b835d01d20aba1a2c05d08790c3e6ec846f1c290be6356922485cb135c15ec003112a22fc3db42b58c7e1a42127c0e3000d08d600180390f5623ac3e742338f4a1e8c3a68599015907b66e38d9307c20f741eb83cf001e02a468f8c8d25fa188c30a83dd079e1bac29082f30a720c2c4f181e7128e00b40eac82b0357482c1fd417585ce491a0b9c0eb000d05c62b984d482a31e8c2fa862a829f0a140e98222822b18543d18b36818f0f3c30a81b0818b008c00f8021018a031c0de808b0012002c00e8171029e04540e08151061e0f740ba81d512e626740488093132a26840b981ed134608d429e86110c3215542b089a51356044c0d58999134e0c8c4cb86c90a3e16c42e8899e83db12ec1ee81c10b92156c31585ef134a044c4cc82b501ee001a0eac17507a20c3c0de80c101160cac192833303aa0b940cb81990126093c4ed89f713a62804089879f13f620d42038155057a27e42a486c904660db41b889b314064c1c2e781ec857b17bc1ee81c10b92154c0f684b90c5505560aa800683db0f440e081ed030d093e199832506560f74187824f057a0be41a2896913c6275c50d85490d9208cc1b689b706ca08944f943458aaa241a17cc333064a0cac18789d513be2844505879f0a921b24279823313e20db411289b4857b0704286811312d2277c4e889e90a921b2428f879f0b5216c44b589dd0bd21742127c333064a0cac1ee81c10b92156c12782f90976241c31589e313ae286c2fa879f0e2e287427986ef057a27ca17cca0d01ee0be4003424f8ab61724199832506560f740e0850d0226277c4e889e90976093c31589e50bea1c5c4f686ed068a276415ec0f7057a05f478b8b4d000e082c00d42e586660c94195830f037a25fc4bc897b131a1e7c27992d305ca26142a486c904660db440842e58666263404580f705ca150c003898705f310141a942e58b920ccc4c6832512f60cac4bc83dd07a20c3c0de80c1057a0be44ba836d06be08cc35e86c30ede263a15ec5c907a207040c383e703db089404241d5864a05d404584ef0a220e340ea8091022626fc4e38555078107560ba84ef071a0c94288833306560f741e8830f037a25fc4bc898d0f3e13cc96981d5130a1524364823306da25d40f68555130e06ac28f89890b62055c17241ed89760e5c1278987035626220eac4ef071a12ec192851106660f740e0808b0b92156c31583970bea261c4c887170de603dc15e832b20ea0be40ed417587ba0c3c0de832d06620c9c19a817503aa066404981ed16562ce45ad879f09e62d1c07e8b550a92) (ReplayFast.packedGroup 6 0x355467b818b1a4d213e3d287a30f5231743d38c5b0d821b0c62180ff178103c6484884e81df0f841ee83d7079e4bf403187a90f4e03bc4a4800681df0f8c3d287a30f5231743d38c5b0f32187430a83cf01c6039c07980f101de06bc6218bc10dd22a4c58a85b30d820dc463389751aaa204c09a87c918aa240c4c6c5a10e6e1d9a4c5cdd11a4e1ea43d186230c2a37ec29989858a3631324c0c3210e4a049c473897f916a1ffa4bcc5bb0c1925de00a800692eb0ddc0bd497181ce1392279c6c309e51f8e6da8d9907ba0f3c3f18d2692d7366469383dd079e0c2c70b82f303251f8e18187e292d3205c45549638c4e0f8c1f080ab01b91f9e3fd88e3115d1f1e3e387e6929f188c30a83e307ba0f3c6b1800f0365252602180410cc1205e4848816920f188c30a80e70a6523ae37d884111a723bc46948c989a6494c14b488d85d6064a445c82710f348e414b46699b8e37d428c8e0a88a71ea43d287a308a619a462e42758f4e1e9413a4875800e038c2d040fd81c2256207dc7a70f4a03f407d86e890b71bc462648538f4e1e943d18c5f0de2314a334c669170520e600282d7020601040ec44538f521e8c229483587c20f741eb83cf00224bf2419cdb924863672335c7a90f4e1982229c6650cd62dfa07ac7a70f4a03dc07a86e886cf1ea43d387a508a6196408083669023142c1f847eb87ba0f3c18347cb86c208b217cc6c306e20afc394884b11fa237a0ccc7a90f46307c3d28c250cc60fc40cc82f90f4e1e8c61187a5184a1d945db86c30a1638223b2c3dd07ae4c22257c43107d90d063d487a70c7a085432d4199a5620d042578015033112be64682f91ae61e8c1f083dd102106663d487a3183e189c1f083e301be253c13d8799096e1a8446587c71162217c46487c511c233bc63187a718461e94612861507ba0f5c1e78d1f25fa06cc5048afd0aa20c840cc81970e5218343b283c48683022403187a70f4a00742578e0904eb1ab4908408985f21e8c3d28c250f52307c3cc861d0c2a0f8c1f083d7079e09145bd82750cce0dd463187cb129e022425b8a850d42061c1b188c5119e04bc00387cd0f92214c3f48833003a003c3f580d11a3e06cc147835915fa2fe40cb834090670be43d487a3183e1e9461283d707c209145bd86670f96253c0448a8506c6001c65f8d7307ba32340618cef002a20461118d9304062d7a3f5cdb107ba0f3c0088d930606347c3f1c2e703251f2e17c87a90f46307c3d28c2507ae0f841228b7b0cce189c30a83e3079e038406e800f000e0d8c54280e301ca35340d78afd02662fe41ae8d930c7a085434ec25d03f1158e3e587ea85f30be42b143678c5a1b8a17cc2f90f461e9c61187a5184a0d9c36186c1176e30740e98101010d0d9e17c8063038e1e9c3d18c230f4a30941b3894f0d3a2a1404385bb06ee074c5db831b03724bda34ec2f90f461e9461287a9183e01e45bd8667255a38221b3c7a30f4a30943d48c1f06ce074c5bd866705ae38221b3c7a90f46307c25b827b037a0be403181c70f4e308c3d28c250f322edc1b8831b0d3a2824160884b109a1f0c3e287e310b6203c06783c510220d9c542481181161e9c3d287a307c605f407e80c70dd22bf40c88d5490031e643f6c8df0e511a763d387a31846154418d87a5184a0dc43d48c1f096e09ec0de82f900c6071c3cc861507c60f3c160884b0f861f8c3fc885b019e048c1e2808b032e06cc57e45b985822bbc3fc42f98f4e1e8c61187a5184a1ea460f82f9176e1a742b181d30b722dec54286671c1204043608c1c8ac71e8c3d38c230f4a309435f87a90f4e196c3d1869d05f22edc2b182c71b691a763d182f905ae2eda2dcc7a305f22edc3d28c250f52307c31383e307c2074c10f8b7b01c202244a7453d8f521e9c31e820f0cb50be63d387a318461e9461287a907ba0f3c15886c30b72382417c86e31b6218b4353865b1c16083c29e8d928b731e8c3d28c250f52198c60f4563851e0f741e7863d0c72366470b853d860a13be1748192895f1e9c3d18c230f4a309436186c1176e307408080ff150a28240dc85bb06ee05ec2a88321024e100640688fd0ff10db63e388ca811305ac117866700d6022465f419b8c721c520c9c7a90f4e1e943d1879917ea2fbc5f9836d178e12cc2a6819313da06ec19084ef16ea09d433386a111921f143fd81270336018c3d1819313da0db45e3862707c60f8400e802d01c225220cdc7a30f522fbc1b68bc709661e9c5f987a517ea13bc5ba86670f3209d435088cb0f8e22c442f88c90f8a1fec46387c3101a100470486c31766064c4f68321037612bc2a681010246066c53644ef8f46064c4f684af0f4e2fcc1b68bc70f4a2fd431383e307c20f741eb85630d862ecc2778bcb0b72091407c81010a7a001c041801d0062037c5a28015029d16e63d487a703a6198229ec7a30f522fbc3d28bf50cca32343d38bf306da2f1c0c989ed06421534259879907c20f3c29e86a10d3a09c413c827b0cde2e2c5a28949042a0354136453d837623243e287fb024d13be3d187a717e6064c4f6832103760db45e3854d0f522fbc25984ef0b72018c03f807d14da252413d853d0fc61f943f387c30f8a1f1c40687fb10be22c40cd81248b7313bc3d187a717e61e945fa85630d862ecc0c989ed06421ea45f7836d178e))) (q (ReplayFast.packedGroup 6 0x12c6231845303310dc60bc821f0cd50b06361831b058105e603d87c3101a1e943d187a918ba16ec0dc803f0f4e316c31383e307c203844ac83710d862f044ba806b16fe074c33587a30f5201ec3e1831502f2310a1b8c7a90f4601ec3e18315188623ec40687a518ba0ddc2dd879906e21d9a228c02b16dd0dc639b87a30f521e9462e83770b7606e430e861502ee04bc28584ff0b4237ec2bb8c54862b1e8c3d4889b0f4a31742dd87a718b61b0498942bf8f461ea43d28c5d06ee05ee2dd80f482f314f43d187a90c4e0f841f1803f01c2256403d87c3111220343d28c5d06ee16ec0dc861d0c2a0f9c0cc806d096205e46568451025e02b42198ccb0b46252207ac1b902f501ee3d187a903721e9c62d87f900f628842a88321024501ee3d187a900f62f0446f87a718b61e941ee83cf109e03fc6938c430596152407a831503260c1c35386e081eb0f744278d27079e1e8c3d387a918b61e6439286eb060e064c1cb885a80f71fe43d187a90f4e316c03d8a2101ea15242a68c43182e03cc1f083dd07ae0f3c97e8043000d03d63d187a90f4e316c18d87a518ba1b0c40040ef989a1bc40c9407b863606e42a88122807f1e943d187a918ba1e9c62d806301de28840dd8551064200fc4c7803f0f4a1e8c3d48c5d0f4e316c3028bc10d8601ec00380f51a4d00fe3d287a30f5231743d38c5b0c0a2f0436187ed162a03bc51083210aa2018c3cc83dd079e04340c9803f060e1bac39288df0f8620341b88a9302fa0afa1b8c1bb0b7625d215fc7a30f4e1ea462d80ef14420c842a887990f4a31743028bc10d861fb458a810d03260f741e7803f060e1bac39288df0f8623ec425837100f60f5c15f800701ea03dc6aa8c430b661d9c39b833f0f7900fe3d487a301de28843f68b15021e313401f807b0c4618543b28535133703b400347658f4e1e8c32382ff0d661c52302c03f00f614f43b28605000d1d961658764905f233441749978f4a1e8c3d48c5d0b7616cc549810118851d961ee8765007e0f5c29e82d88ecb0b5c3d187a90fda2c540778a210f4e1e941ee83cf0eca0e5c37086a7060e064c086885b8f461e9c3d48c5b0c461854695853510b51fee47187fa8fdb01ec00380e30fd9263e54985bb12ea100409148e190ba0f123f6c61507c60f3c0d747bd86c230523dac7c30fd900fe03d87a30f5203bc510803f000e1ea43d1861507c60f741e780e301ca06bc1818b15021a064a302c3dd07ae039416c403f807e03363d487a7019718ec92f403f80f61e8c3d387a918b603bc51083210aa206ec3d28c5d0f3200fc00e8125000e1ffc3e488e70e521b043618c4301f22f0201fc7a30f5218541e783e3007e06cc58a8ccf1a26342c31383e101be18144ac824704da024c31b927c807f342c68980cb048e033401f823d04ca075c69181ff03c620943da88bd0cf10336045807b0f461e9c3d48c5b01de288419085510376018c00e80d5024a2564025804d0ff607fc20b87c503c61f9441480cd0f7a12ac43783f881971e8c3d48bab0c0a022c3d187a70f52316c0778a21064215440dd8063003a035409289590ff609bc3e287e50195181601f823d045100fe63a8d0b0f521e8c1f083dd0446341c1018b6e807b1e9c3d4862707c60f8406f803f007a19822dbc7a90f4e4a0a202c7a90f460f841e781eb0d2209b21bac0050f521e8c3d3861507c60f3c00b81b3162a18ec2028659189a2d340878c390126333a17cc27700561e8c3d387a918b60c842a881bb0f321fec41688e1024a0be4102872703ba1bac4c942f9800a1ea43d1861507c60f3c5a68017187231c40d980931629065e31b865a80f71e8c3d487a518ba0f5c03d837706e20dd45498bc116fe05f4080931480f71e8c3d387a918b603bc51083210aa2018c3d28c5d0f320f8c17c86050b7616cc2db8a93188606640be810100fe01ec5e08b7f12b21b0c1398367018e2c540cb8728913f06ec09380d3077b1fec47187e4832f06ec47088e70f8a1f243f2885d0ffe033c1e2819702450d9e3d287a30f5231743d38c5b02022f043618a21001e0f9c60b8367005a324a17cc7a30f4e1ea462d80ef14420c842a88799113e005c00a82f90e4e1ca437586bd1326263a17cc7a30f4e1ea462d80ef14420c842a881bb00c61e9462e87990c4618541f183dd079e237c47387c30f9220343ff897502462a4c0be81af162a043c0868c4d032614cc18184cb051e0ef417c8995988604045e049938f521e8c311861507ba0f3c29c830b132331340888192913f1e8c3d480ef1442188c30a83e3079e06cc58a889f1322043c62684050a6614e4358921509fe001407787a50f461ea462e87a718b6310c08286c102fa35540c58cf693231e8c3d387a918b603bc51083210aa206ec03187a518ba1e6430e86151a2e048c4c787f90d7a1f0c40688fb12ea1d9c549873702fa168c68189498af2315244fc45b129110263e4889e880b1ea43d1862707c60f842048013080a30e406f8c1712b200b40498c7092931e8c3d48615079e0f8c0d98b1501de2884408898f021e31342238409129211224c7c7a30f4e1ea462d80ef14420c842a881bb00c61e9462e8d2702461b0436187f918862f043e18101101a25d454949498f461ea430a83cf07c606cc58a87a518ba1e9c62d86230a6613642cb8c430d82) (q (ReplayFast.packedGroup 6 0x2dbc037836307ba001c00a83670fc6088c16381068163188c1ee8d6280df1e8c3d4862707c20f8c01f80e112b2022431183dd1022324c0378b6f0056358c51040898f461ea403d8a930f4a31743d38c5b0d821b0c4ca406f8f461ea431383e107c600fc070895900de20443d28c5d0f4e316c0588bc10d86324c66180c319ee00fc3d187a900f62a4c4088363000e0fc427f8017131501be0cc803f0f521e8c5bf845300dd01ee01f87a50f461ea462e87a718b6189c1f183e107ba0f5c1e7808901c24bf44ac8a2100f606640368c6d00562dbc4088cc30d862f040588453197d02c61f083d703a6091203dc627007e01ec30e846281131e8c3d4801d0162310c07c8a210f4a31742dd837701921e9c62d8551011103e6064807b0f4a1e8c3d48c5d06ee16ec0dc803f0f4e316c3cc86270c3a0f841eb884f01fe2f040bb880f10261f143e4884d12060b043b581c7048a12c2064c07b0f521e8c30e861507c60f3c09781af162a04d462a84ff0b3d02c603d87a50f461ea462e83770b761e9c62d87990c3a18541f183cf0d821524058812f035e2c5409a8c550b46167c39b84cb0ece23fc3e281aa81631e8c3d387a918b615243d28c5d0d820ddc2dd81b902ee0a4c407407b8192038c03d408983720c84093840102ed01ee3d187a70f52316c03d8c430a921e9462e86c10112032409783770b7606e40b5879902ee001c082880d00821f0c5b788df063e1ca203dc08901921ea43d180b118aa165c03d80e30f521e8c311861507c60f3c003800f002606cc2998b15189a043c510884f0a16262a044c0c90f521e8c0588c550b3601ec1f083dd07ae0f3c97e8a2101124a6c94e8b15021a043c0c98c4d060e03e415f40898f521e8c064812f05f2310c04487a718b60f841e783d707ba01ec97e8a21064215440588c550b2e166c3d28c5d06ee16ec0dc87990c4618540bb880d0f86237c39487270d7a1b0c3758bc10d7614d414f899085f31e8c3d387a918b60f841e783d707ba4bf451083210aa21e9462e87990d821ed418a40898f461ea41f083cf07ae0f7403d92fd1442189c1f1803f01c2256406480b118aa165c3118615000e0dc4044802b16de0dd4327853305f231340878b1481131e8c3d4862707c20f8c01f80e112b231b403683e701110dc63d187a907c20f3c1eb83dd25fa288431383e3007e03844ac86230c2a305c0168375191214cc4c28c828163159c05842f98c2a0f3c1f181b30f521e9c3d18623129e005c00a8a210a661c4c4c940b1819205ac30a83e3079e112c0718163036602c400340f987ba0f3c1818647060d0326219803f0f521e8c30a83e3079e06bc58a80f918aa04d42ec8ca305f2032451040fd853a0d82064c7a30f4e1ea462d83210aa21e9462e83770b7606e401f87990c4e0f8c1f08177101a1f0c3fc88ad024e183400e80c901f90be63d187a9079e18541f181af162a176409a87a518ba0ddc2dd81b907ae213c0bb8d5510161f34452857f0e6e1cf460a827506c103e63d287a30f5231741bb85bb037203e417c8a21109e05dc6aa88130f92240c27942f981f21e8c3d483cf0c2a01ec1f181af162a1e9462e87a718b6188c30e810f021a31340c982f906e2310c26c85a10a6a1c2c3a74371864215441bb85bb03721e9c3d2879907ba0f3c27586c11aaa05dc37482cb101a114418342f980f61e8c3d483cf0c2a0f8c0d78b15021a043c3d38c5b0aa203e42b387a518ba0ddc2dd81b9066e0be462186c11aaa05dc37482cb101e34f43e292550357227427840f981f206ac00342f98f461ea41e7861500f60f8c0d78b150c46043c0868c4d0326136417c853481f31e8c3d483cf0c2a01ec1f181af162a04cc60a87a518ba0ddc2dd87a718b61e6431183d701ca0d8439b859506e2310c07c80f317822884361831b0aa2043c3b38c4d11f614d4228c7c30dd6237c39243718f4a1e8c3d48c5d06ee16ec3d38c5b0f321b042a4876711fe0a4e3e2889d09e906ae3d187a9079e185403d83e3035e2c540c5803f07c20f741eb829303560664223896312b201b464d800f002a4bf4636822308a228820d5c4330f521e8c22181ab18710a4e03d818b02d6188c1ee83710526358c427883919ed0a4e3d487a300f604c431383e107c600fc06e89590316326c03480030f6e1ee44228005026605ac5108103021a0ac4163829319bd0dc63d487a307c20f741eb83cf001e005c00a92fd1442043c0868993189a064c17cc639057f1c2c31741ab8f461ea41e7861500f60f8c0d78b1502663054098818f031600fc31383e107ba0f5c15f88f911f623fc3e687c30f8a223c45681ab001e005407092fd044625645108b6f05f219aa0d5c7a50f461ea462e85bb037200fc3d38c5b0f32189c1f183e101ba326c66b8959001a12ac001860d08fe1efc2a1854d03550afe3d187a9079e185403d83e3035e2c5401f87a518ba1e9c62d83e107ae0afc1228b7f09e60dc45e086c31aee08c466144f386ee16ec3cc861d0c2a1af41cb898c86e31e8c3d4862307ba0f5c16c829d032604345108d6301fe010c1f742bf80f61e943d187a918ba0ddc2dd87a718b61e641ee83d709e61dac5e086bd05b20a744278193021a28820bcc0b1018d01ee03d87c3101a0afc68f87a30f5200fc1eb83e102f209145bf82311a0d05e60bc843106e1) (ReplayFast.packedGroup 6 0x33ec66f84ef8eee13ba3ffce1d1bb21ea431186150a7234bc29082eb17b91fe661d926c8fdb0ff43f4c00310d223bc3d747e791de270a3f1c83305d20bcc68747cd9bda36fc3d186230c2a345c29c852117451f263bb867e8f8b0c3c6dd87c39bb2188c30a85391a5e14841758bcc88a71e9c3d184528f7b1ddc44647b9985e19cc614445388a61ee437786ed170d1ee63d187a708a6064c3788ba28f6b23bc45d476fa502079a3b4ce17072e37fa3b2cc470e763122385c62d07ba0f3c18582ae8dbf14341fe46d58f4a064c5e1873917891a8639f873d00891a5e33a8c370e7630d233ac7a50f462ff4600873917fd19ae338893d01262b02302cb770e762df22e8c6770cea00fa2e3cd510af238522dbc5b3125a027449d45b38126025455f457d8f4e1e8c02286bf187915260c580a5000648cc3f0417987c605e22a1c1b9063a049a279c6d50c5d13c614380dc896719ec21e8883118112c62f5879688a72e249148ba0808301040964269897209a2228c4c10b7e18aa20dc7a10d3d101636f85c70edd100e3d2832f0db61cd21b3c3770ed10d8e307861308c50be62aa85ef097618aa160c60d12d2068214fc1b90f3a25e20d8c003251605120cdc6ab01ce140427341158642154430687e70245011608a8045000d065e0ea81e4808b0f8c1ee80450c46003c0968015019a1ea43d3861507c20f3c0cb819b061618e4359865b06c6088c29982c709fe041a0cdc7a30f4a0f8c1ee80450c46003c0968a25019a1e9c5fa82f90f4e1e8c31186150a6614e435c819a832f1e8c3d283e307ba0114311800f025a289400a80cd0f4e317c30a83cf06062fd40cb811118a614cc29c86392495065e2a8832103761e640918d0f1a161ffc17488b511ce1c9a08ac0cd0f4a1e8c3d487a707c618541ee83d7079e039407380e3120e06bc58b829f0c720d8c38b865b0d5e29343e540fb84ba08b2022c0cd0089021618f8206808b06c43d487a30f4a189c1f083e3022a037c4ae80fb0f4e065c31e865b0c4618541ee84a5010a07a4022890701ca04b438b82c1144901160228006836303ec0cb863d23f1065e3d187a50c4e0f841f1811501be25743d487a707ba0d9c111819681f71e8c3d283e3008a18541e7853d000e093c0d880fa822b10c408a437181ce001a1b3c6270c2a0f841e7836681f703ec58b41158f4a1e8c30a83cf07c606cc58b80450f521e9c3308215000e03ee3d387a307ba0f3c07380e5120e0c0c38b829e808b1e943d18615079e0f8c07d81b3162e06dc0088013003a00fc3d38045183212cc3d487990c4e0f8401e866112ba010413d8a25022a1a7c3378367894a09b404241158f4a1e8c3d38c5f0642153401f84b30f32188c30a88cb119e233445a88e50ffa21dc393812508361bac290836681f71e943d1804518320f8c31386230c2a0f841ee83cf01be257407d8019025a06cc5128b17005a31c404885b704da2ec207dc7a30f4a189c1f083e301be257402287a90f4e18541e786610b6e129404281eb04d902163d287a3187e00fc5d88675080901163d487a50f46189c30a845312ba03ec2328403093e11440228637010a0452022c0fb08a219bc201803f0f461e94229895d096e09ec0de87a718be1e641f186230c2a0f3c00e8045008606cc5b98a25162e0c7c2a8869f1196233447287fd0e4e04943758370810b091c22987a90f4e0f841ee865b03d6088c258808509e249f463e80c3195913c664180c31965021611e845b010912c6671927d19b510163d287a3187e1ea45d88697012a33ca07dc7a50f4630fc25880fb08a625743d483e30c4618541ee83cf025a06cc5128b17012631c4679802b0d2e2dcc3278404896303ec01f84a90f461e94229895d04f606f43cc83e30c2a0f3c00e81b3162e024c34f80d1119e11fe45a87e888a70f8c31383e1246103ee00287a50f4600fc3d386230c2a0f841e7866f0cea2ec4136883503e2004400c8a2517ea228c07d44518c4e185420184a4880309ec25b80ce86eb0f8c31383e101c2003c06e4371821e0d9e29c8c5286c71e9c3d186390e250b063d287a307ba0f3c16040fb8a7203ea160c30705810c56074800685f31c5c07d42c181f62fd215fc6a70fdd0a7e3d287a30f4e317c311861507ba0f3c29a830718a6064c37881131a550a4e21283ec81f71e943d1885301f6314a0d5c8b5102506666dc92551bfd05de353862e81f70444695407b80f62a4453f8141148901ee03d8aeb026a304a07cc7a50f461aa43a740ef8c7618ba064c31f011320dc350407b827604cc589406f88460fba01fc7a90f4600fc03d8a9306c601bc04480b18026001a044c03f0f461ea403d8a9306c6001c3d187a70f52316c03d8a93011202c407d8a21037601bc00e87990aa2260437586230c2a0f741e78011061614e407740b180de022430e803f07ae0f8c3d187a900f62a4c0c383630c4e18541f083cf0162003c008801301ba33dc3f1898b0366256458a80931872127c1ac859702d102c601f87a30f5201ec2be8a9280df022401f80b100de330a058c7a50f4e02c428586e881631ea43d1807b1526040462189970f4e316c07d8a210642154404487990ba101be3d187a90c4e0f841f1803f01c225640448c93018633dc3d187a90c4e0f841f1803f01c225640448c9300f62a4c0588a210056))))) (q (q (q (ReplayFast.packedGroup 6 0x25e62bb8b0886eb18f41ba484f909e30ba4b4c8391c25258e04a809d1255252630a861d0b42188c29887a90f4e1e8c12387f91146147c6198c31186e1bb43398e128ff31ee44b18e1486eb18e403c808b079e0f8431b826d0c2a189c252837507ba0c1431185310f4e1e943d1822d066e252444d89591112253c4518479049a114c5ce8b99173636e43fc8dfe929301e404583cf07c218dc136822d06ea0d7c4a4835d1175256604583cf07c209b430a8627094a188c298889b111211e43dc48a39bb2228c70e494f92b236724a4c3750c5a1e943d1874d06be159c1ae8d87129e36721bac63906e922ee6c384791b2d204e4a488131b990dd61ba8dd500f2022c313861d0c2a0f841e7893d1c3a18dc252826d045a0d642d0844b1175258e3d287a30c3a18546178c2d0eca1cec2d0835917f525763708e1092b3361c28c8d8e929f48046c7494988e611e46df493d8c5a1e943d1929292770bcc68d92991a0523ee6c382f31a2523364a3809115a10dd603c808b07c20f3c1ba88bd8c6e09b2451c5191c0522766d082f31a5d0dd61ee83cf06160dd2447c6150c4e022c2528e151b9a379c41c887f88e21d9241ccdcd0a3237da1bac6150c3a11ec11683590b42188c298807908a620e4337824d1b0e0dd46d048398c2a187423d822d06b2168403c808b0c4e18dc2528e151b9a112c0bc881388e2379a03cc63d0c7601e228fc8130a3e3522409c5770ae63512064cdf71c26365c311861507ba0f3c18585350192348a400c0eb0b391b564008cfe82af1b5435087a503261b5439d8be680f301e431c87a30c5a1e943a7835b06be02b46c18d391b0e1d342b383371b3a18dc0ab8d971b06361c6c5846f00be110443f88d510861f8c14d41578b2a363c28c87e324a901e60ab889d0c7201e23e2c6730ce21dba3b2c7a50f4630b46178739184d1c2e94881e68de31e943d187650d42302c39c8c088cdb37dc28d8d228783223c1fe427591aa22f20f6c575184d01e6072807881930bcc28e8bda80f301e41ac870a80f301e413286230c2a19b429887a30c3a16840648dcd1bb237546e18d410eee15dc41c8c488193185430e866d0b4201e4064844b03bf02cc00340c98cda01e413288a30c2a18742d082470c4614c4313849d0192001c0f68275119a484a064ce131bda37fc23785731026309a03cc6230c2a19b4298862d0f4e1e943d1861d045a0d642d0863700f237346ec8dd51b8635043bb8577008a312462b86f103260a7437186bf1ba101e6336822d06b218dc30a861d0b4208a43118531114601e4225846501920dd40bc8777000e18b43d183dd079e003c18588130556114c0c9814f03be2db21bac7a30f8a365a0bccdf725323542064c44b07c6188c1ee83cf1ab237fc2bb8007001e05e418588131a5604b45848bdb021a286203cc6230c2a14c431683e30c4e0f741e7849d1176001c007830b035e204c1558453017a053c1ba80790782032447d8d970ba21ee247dc1df05e62d8c2e88d2291771ea43d18e131bda37fc23785731175228e30a861d0b4218b43d387a51c3a380c28c88fb089611941fe886911de224426984eb114523ee47d830f1be1241e91a844091ff363c94c8d3891f738747018d5d1be223e62ba9200919b091c3bb804512d61d640f6466d8c5a03b433686230c2a14e2451c6e11145232e02f85790881227631c889c917748145cb47658f4a1e8c3b28c04913b33fc67d863719e61ddc022803f0cc633ba0abc63902ad216e0f387bb80061eec414415790b61ea43d286230c2a0f741e783050c6e226c0ab853111121f8c409819317c22f7444e87770ce219cc3b78da0913b0f3c1ee83050326226c31186150a62222470e8d9d1b7237fc44e81930f521e9c3d282470ce608b45f68beb066e1fe639c87f891130f3c1ee83050f4a38546cb8e131b6637dc174851903262f8439d873924a91f166c78d390eee14642bb8c4882af226c1e783dd060a189c311861502ae091c44480eb0a721f8c4058193093a21dc45287770f8a37c2452c3cf07ba0c143f181930f4a38546cb8db309522f8444ec73b248d21de1e783dd060a1f8c0c987a51c3a384c6ce8db91bda11bc43b873b17a922260ab8247079e0f741828889113a1f8c31687a70f4a064c3bb8da11b76079c41188ef10820a5c15886e3114738643188e0e913b1f8c419489b879e0f741828dcd1bb237546c384ef1b49223e435888d8eee235445e867e906738746ce8db910663562444ce151b2e384c6d98d51108b0ba4419c33f248d055e1e783dd060a18b431386230c2a0f841eb8229045a0d8407585390fc6202c274849d02ba055c05e80bf06ea003c11e807d0446032441984a91b9920ce3138615093a064c3d4926517a21bb441944a99c26148469140c983261ea43d387a50f322f845e68b8717be2f745688a6717922cfc254839f04e206dc1bb8665019120de40988451ba9204e41b881290b718e442d48778f5221da3dcc7a90f461ee45ca4877a48e2f440c9485b99fe18dc4004853848e491a427cbcd109b1bbc615484b8f521e9c62586ef17b921166e188398a3a344a41bc5190a42346a41ac51b0fd920ce5c2924d1bd91f8e3f18d0b10660bac6c148139bfe146c695480f8e8e4afc26b480d9152225c26b480b8c5a165c2744801879e0f741828cf319b6) (q (ReplayFast.packedGroup 6 0x1e8c1af89810ea10e6e01e87a30f521a4c06386910c2a091c23287a70c460a541ac80e90456196c317927d03fe1ab435c8dd51bb237446e1853103c620a441588a910ae225c46d839b054e0b6c26786310cd1133e3d286f10df2159c26786c90d822ef21cdc1d30c6a359a1aec1ff03c5031e3d1803d0f521a4430a8693048e11948fc87a70f4a18741eb83cf018e0e6c92582bf06ba360c69c8d8f1b32136435783611b421684335435d8f4e1e9430e8615015a0d742d0864f1bb236946a08dd11b8619ae19f8577181e30ec608464f807a49f21cdc03d0f461ea434982650d22091c23291f90f4e0e6c66d8d871a72016c32c841707f221ac46a87e1131e02921cdc0c7007a1e8c3d48693048e1a44232927d015a0e6a2e3c57709a9136601e862e873737546ec8da5108a3502063c03d018e0dd635c862e86371eb40f3429f8a420ff2063c03d0f4e1e8c3118615018e09263599202818f1e8c01e87a90d221a4c132829507c6031c123846523f20a7c31186150a6218742d08837049237fc70e8d2b1ab2062c4bc429f99c6334c6758cff253233ea14ac7a50f464a52124c83707ba0f3c18586230c2a14cc124823311fe3682124cd411a2623ec0c58ad084671dbc49d889c80f315dc26b403d8c7618f4124837500f2022c313861507c20f3c31b84a504da08b401e881311760bbc1ae403d80f2022c1e783e10c6e09b411686150c4e1294124837507c618e414a80eb05de0d7c44d8233036600f2119c63900f2022c1e783e104da08cc0ff87a50f461ecc6ce8ded1c3a2e745cd81e300ba1ce4415844110ae221201ec3cf04920f7431c830508a60ff443788a910520f3c12483dd0c720c1403c808b07c209b4170823303fe1ea43d387a3007a1d7439186ef17a207946cb403d80f2022c01e8006852b0f3c12483dd0c720c1403c808b07c218dc136822d0c2a189c252835d1b0e367437184532431092e5688093128d092631e863b0c6e18543138079011612941e783e104da0f8c1eb8229045a0d6406382490496204c2239297260e0a7c31c829508f2375214fc7a700f2022c1e783e104da0c6c11986150c4e1294409844b06ea18b43d487a50f46193c14f80931286250433586ed1272136435f895c853f1e9c18d87a90f4a1e8c3cc891f158e2b045628ab9145612dc13d85e10cd6153414f869f06da22c218dcac3012624fa125c24900f2022c31b83cf07c209b430a8627094a0dd426587a70f4a2e645cd824b0c721afc3b4424b849201e40458637079e0f84136839a84930f8c03c808b0c6e0f3c1f0826d045a0d6406382290c2a189c25287a90f4e1e943d183d70b8e204c45d8095013a1744223824b049231946e69297260e11b44998917125e24d44988377052a1bbc491829d254a0c6c49045c780f218dc2e386390f6736741268e128b8f0f3c1ee86eb0616171a3aecb0501222552391cb030122254a2e3c079011618dc1e783e104da08a430a8627094a24f430e822d06b21bac2e385a3088e4a5c1f180c70c4614e422987a70f4623344268c2e8b8f0dd4076862d0c46185429c84e888a71e9c3d18453244e064a229c6ed0de62f4a1cdc6150c4e01e404584a507ba0f3c375830b05c108ce31e8232863f1ecc001423380f2022c1f083cf117a08ca13cc9910edd08ce31d82790b8e114c13c822d06ea01e404587a90f4e1e943d186270c2a08cc18f835d0c6e12941778813173a2e6c31c86611baa38746f684170e72017493c431f80f2114c13c822d01161ea43d387a50f461e641f186270c2a0a3c1ac80c70c6e129431c8661052a37546ac841708f22e745cc8b9b16462aec385839b063e062c17a885110ca1afc474872288a709e422985c78c723672229c27900f2093414ac637245509e631d82950dd601e404587a30c4e18541ee83cf04f218dc2528d9711762e741708777060a24f46d04279852a1bac116837500f2022c313861507ba0f3c13c830506ba18dc25282e110260bbe2cb844a84f30a54375822d0f521e9c1ee83cf06b218dc3308417061618543138079011612941ba82330c5a1e9c3d287a308a609e4170881308f2112c6ec84d90eee1b840228baf173e1b046e842e190162e1213cc4530a1a18543138079011612941ba82330c5a1e9c3d287a318ca373470a83fb10d221bc47788a910fa20a42e381e703c6112c17782e109b21b84708880b08da09e437780450d822e7a13cc7a90f4e1e945d48bad04f21d72405c7a70f462e743778b98852b08b41ba807901161ea43d386270c2a18dc31d8661094a105c4c682951b0e365c45d83f910d223bc43e86e306be36843bb857d072e3662371c0790c5a1e943d183d7079e0d8469c874d1316016c2b384411b150a5637583cf07ba0c143d387a90cc2105c31d8637066e0dd403c862d0f4a08cc126835d113636cc174880b0a1a0fec43488ef10820a5415886e303b2384415d8d749017064c1ba80eb0c2a189c03c808b094a1e9c4058813179a26463768bd2931f062c685498d845a0d643d387a90cc218ec30a86370dd6188c29c898c8ebb1d7495245c79aa2016c4098de70b8e11024c6c07901160dd4076893d0c2a189c252862d0c3a13a427285a307ce111a4c5c3750c5a1e943d185950e9926161fe86f910da235e45f88d691e722fc47943758c760dd24c0c59b0159) (ReplayFast.packedGroup 6 0xf3c1ee83050c46185429880c70f521e9c3d288370fc6064c5ef8be117ba057c2b389811b2e36746c786712401057e3d287a30ea21d341af86a9015a1afc6cc40c9807e0a5439b803d0f521e9c44b86590cb6105c0ff88370fc6065a01fc0c70f521e94313861507ba0f5c0648dcd1bb200fc1248da502f214f46b3815f094a0afc6e882d91b8e0aec3ac8045177e19c45dc415f82f2057c01f417982f200fe06480c71bb237346ea8777007e01143318dc68193031c3138615019206640af84a503be111c29e8249007a1ea43d387a30c4618541f083dd07ae0f3c29987170cb6293422d82450451077e30e86150b3a189c06380c90332057c2528249007a1ea43d387a30c460f741e785330e2e196432d8417149a077c70a8e031a5e214428d87b883bf1e9c3d186230c2a14cc38b8627094a09240f688510f7219d41fc833710d223bc42081df1b5a146c68741ed9bce33cc336887e82bf14f412480c70c4e18541f083d7079e097400a80fb04520d840f6849d048a116c003815f089107b600a88cd02b2001a0efc2db05350666064817984920e6a064c0c70c4e18541ee83cf02f2129406481df03320c1c0f68e151b76387467f84790f8507b6063853d0c2a189c25281ed0c4614c41ee83cf060e20dc3f5884d08f2337c67d87bd199d07b66ba86331c09066630a8627018e1294311853107ba0f3c0cc885103da3874183845283db031c0cc861d0c2a16743118531106e17420efc0c90a7a185431380c702f212941f1861d07c20f5c1e781df088e112c2d0929b06b208ac122807f036605820efc615018e0f8c30e83cf0b3a066437881ed06b203a40d981688333187430a859d0c4614c4709888f19e5032630a80c702f2188c29880c911121b544ac8479129e093432740c982f2031c1e783e104da185431384a50c3a032422587ad045903260bc80c7079e0f8413686150c4e129431185310192385445188510f71032628f80c882f300f40bc80150ffe03ec3e682a3000d05e631186150a62031c3d483dd079e05e44448305033236846dd8e1d11460ba40c987c517b906660bc80c70c4618542988889079e0f7418286230c2a14c43d287e3106e064c5f087770e761ce40cc4179861e185401e87a90f4e18741ee83cf02f2112c2d0929b06b208ac185865b054e053c007887482f3188c30a853108ca05e40ef84ef1146368470e87a907ba0f3c185889d0dc608ca0efc35901d2077c11644ef82f218543118531106e1f8401e862f0d5a13bc3bb925889df011435f896a82f3031c01e8d971c2a384c0bc8359045a091c93e430f818e189c30a849d061e03ec46687cd07c618541e788fa861f187430a859d0c4e031c24e86230a620f741e7830f11120c1427782799b4236ec70e82e904f113be1e783dd060a208c38d846f1bda13bc6d4471b8c46185429888370ec90c3e30e86150b3a189c063849d0c4614c4064851f114637c40f6830f06b21c6c3fc451f8c3a18542ce8627018e127431185311046147c48f846f0cea0d6447f491f9bda14646ee48ff8c4e031c30a849d007a252493e40c98c3a18542ce80c71c2a37dc6f38573019123ee1ac81ae919b097400a80be917b112c0ae80be849300f43d387a30c46185412448bb8e9618ba41cc6150c3a167c311853107ba0f3c183883708a6309c6ff8ded0aea35620f6c6270c2a12746f8830f0c2a18742cf86230a6237c470188a303da3572391c0c71c260a543d287a3107237dc3e68cf3102637842b387232411225e31380c70c2a127401e862307ba0f3c6cb8d9d1b1636842378295060a114c298884f8d6a18ba229c4530f4e1e8c42744df807a137c317486f807a0dd2422c7a3185e1ddc6f68cfb00ba2112428c81308de339a426c7a50f4630b45fd873b185d136e26d862e908b1d941fe856724ed1fae31186150a62031c31383370f9a129422585670fd61ddc6ff8cfb105711e46f047eb8f4630bc23c880f19d51f3601e87eb0ffd174631380c70c2a12743b288130ba211bc6738ded04ba1ddc3e648238c3a185439b859d0c4614c44a78d8b08de1d92405c7b700051ffe12e801503f91bc631186150a62031c313849d106e147e30e86150e6e16743d187650de211bc1ac8ded0a3e1ddc62447e18e6e1e9c3d287a30c3a18546278c510e761ce46038c450f5b0d642d046a184ba005431782a503f91a5e0c98e1d1a5e1ffc29087c484f3064c70a87a90f4e189c30a849d1be22f4418782788ceb19d435087a50f461a5a3b4cdb305d2384a38dc0e90ddf05a405780068dc7064c3398bdc8cd3030c05140c7807a47e406386e3057e19a2371c7a3007a1ea434884650d26091c063864f057e2e9a364d20d10810e6e01e87a70f46188c30a83dd079e0c0c299871a818f00f48fc839b0d9200f48fc839b1b0e1e8c3d480c70d2211943d28d8f129e0ff443488ef1082224437184d709a6159c27586ef0e470d7c3a846ef9b0600f43d387a51b421a8414c82b10dd21aec31746e3807a47e41cd862f0d5a19a2364c03d0c5e1aac334cd930c6236621cdc0c70c4e1e8c01e87a90d2218543498265093e091c23291f907ba0f3c1cd8305099e193c6ea8dd91b4a0ba40f38829104622a44778897108219a42cb81570cd70cdc923466985d2064c3d387a51b8629ac350873b09ae1bb45f844cf8f4a))) (q (ReplayFast.packedGroup 6 0x19823c8c5750f2120b615e84d290470064403481d884a0fba40ac41f0821204e31d84230821202625c83ec900f18ec93843f588de0fd23fcc00b25111fd617981e68fe722443f5d2db02351f9e22687ae8fc705f40b047e18c460f123eec56708811f6e46b87228fab11943c947d38c4621523e8c50b07dd1f3631890d88f970fbc1f685530b8a18aa3e2c2bb052d1f0e26987bf882e1ef627583ee8f7313543dbc44d24fd1ece238921908791ebe1f683f1082e13ac3d6c3fb0f572f9426947a9a512211c14b47a789d6134a3d2c325060d1e8e26280de8f330b4c0ed479791be101c3364075818601d23cac5190a3a40123c9c7750d311e4622088b90e4d1e3e1c483ce8f07030c004831f09e201d23c0c8b3121d1dfe19b87228ef303a415647738d920fea3b8c43d0edb105c3b5c44d07d91da63f384a08ecf038c0be81668ecb1094009804c8e6b113c21e47298c3a2212393c57509ad1c9623883fc8e471bec26b87750ace1d5238dc5bf10e904560dd81148a87152c2a14041866201021b3c79d06cd1bc60dc89748ddb0cac96e46e38f3e1ca236ac79f0e4d1a963cd87808d3f1e6c3c146978f361dfa33ac79f0e49034e0de80d2819f06f406741278376049a091c1bb024504960dd81248cdb1e743b3464f8f3a1daa313c8651029188e45a881c894f215c253461d90ae212230ac8570fe9183642b87dc8ba322a4404457d91521fca2a4c8a90fa514f6471887280c323f4030451f91fa229a288c8bf100d13c646a87da89df23bc3e844df916e183226dc8b10c191366457860c899f22b430644b1915618321e2c861078912a642f83c480c31f5403040038f56000a253c7bf000512863d78002833b06dc0ce419f836e067a068c1bd01a106860db81a084d317a413444678f4612c2202c7a50809114e0e284f0880306f420043e38f4214420a7c32b029d0f863d292ce87bb0cac97640e1838a038206fc1c501bd03760e280dc830f07040c341b3837e06ca0d7c1bf035d0f5e3d486a4879f1e943b9439b8f461e5a1cbc7a70e6906b60df81ac86eb1e8c3ca43418f461e4a187c7a30f210b863d1878e85471e943b842958f4a1db213cc387260d09c610283c510ba0926471882c83db0f143068aa110c5077e31991b8833321641e24193878a219443141798c82126400b841482af13ac2b384d4825b1104064c8b909ad031e28c85731bc101162538613094100fe02d8548807b00fc022803d015b1ac43174045807e00f4427803f018e02b46e68dd91baa1ddc02283971ba21d646e340ad815a04b401f86150c4e031c06484a5088e0f8429e83d702ae0f3c177836102be08aa096c15707ba0f3c18380ad0c2a189c06380c9094a00f43d487a707c6188c1e78539036605e442884531c3a33ec6f68d2b108a01740968567088221f4477886923fd04b61f1862307ba06640888113068204b44c141798c2a189c2528e1319e6204c2294157807e188c30a86b909fe14e44b840c9815a00f41ee83cf0ffe0c1c0568015133600fa056c03f018e00f40568375113502b601f80c70c4e18541f083d7079e03240568157094a09b417787ca82af032401f803d02ae112c26d803f019202b40bc815705de0f5c1e78361045a091c3f183cf07ba0c140c9926510661bb422986711095055e1e780ad019200fc1eb81570b2e0d8411680b309be001a0abc6230c2a14e4064803f089202b401e87a90f4e0f5c1e7815706c203ac27183e70cb1055e0bc80ad079e0f7418287e302ae36ec34b8da082f3031c6cb80ad03be00f43d487a70cb2196c20b81ff0952065a064c627018e185424e803f007a0f841e780c904da02b436a881302f2092426d80c70c4e185424e83cf07ba032405683050daa204c0f64249879e0f7418287a50f4606640ef81ed0a1a0ff443488ef10fa09246f687b300ba2e745d287391735092601e82e10eee09342be8d9904671aac31741ed807a114c6ce87b324f9077e3b48d9683331e940c98bd50e722f3a0bcc3cf07ba0c1413c40c98c4e031c30a849d0c4602b429c80c91bce384c70a83cf07ba0c146cb876903261de4045879908a622942548467109609c434f8251118a03e6484883e81930f3c1ee830510ee1f8c229819308de1ddc6f840ad90de00fe01f80ad0d5e1362056c03f015a00f490392f31ba102b6056853d01f205e4064847919ae18cc67740c9819200fc30a8627018e05e4252844b015a00f40cc88bb007a1ea43d3822d03d2196a0ccc1790c2a032431380c7094a112c2b386230a62114c6ff88371bc105e6064803f015a00f412e80fb045222ec29e83e107ae11240afc45b048903e6064803f052a02b429e80c70f521e9c31386151b6637dc4b48d7501f21294679844b0ace166c26b8d511122225402d88ef117e21a43db83fb0006105c0058661042a324207cc03d0ffe03ec16d833724aa0a6c2b38841089623bc2329266819302b429e86230c2a14c401f8295018e00f43d487a70c4e187424e87cd019221440bc859f06be03e4116865b03d2114c0af4179818e02b401f82950f9a032442886270c2a12743d287a30ea20d7c41c415f9c2e18d46bd40c9815a1c8c01f40ad8c461854298803f052a031c31383dd079e0c140648dcd1b4a37546c382e9015a064c267849d08a6499433886ed10950326064803f052a) (q (ReplayFast.packedGroup 6 0x111a565c64725f12b1e2498446958b146c2694ac389d60412141c4c305052b060fd83ab064600f255dc23d04552ab65568ab9957211cc23c915c957345b42389162956b17041514aab846e2aaa558c22b045a08ec11b8aaf84b60f92556cfb71f5e11bc7d8432f841e0cbc0ec4aab847618f4107822503ee0e8c0ec832307c9272e11e89ca86530ca41f24a6d8c724be24e5c2290456272c5364a978b962a5a552c3b3075208b2551c5610aba0fba550c3ab25f52a7e1d984d895331d443aa86a9079d2a5e4e882a315270dfc1154a91875e0d0253fc44707e211241f6855b0bd216f425d862a9453179c5144a6d847a25d452c8a6d03b521262b9884892a7254c336489b845608a40eb81db14b60de453f48158c76087c009889b03ae013c40a849908a529b61bc8a6c950b0d7c0b34a7f874a29b613f83e494b7076c19581d68437086c0ec4a59847a25d419581da94ab001442b84e70aa614e2529c0150c8609ac0fe4a51841e075a526c0190829292e2b984d689b317d426c493d8c9224f2096c5730259285e12e80150c86285c07d4a498c7a4bca523c22d06f608a2144c253051208a2522c6430d3128a62aa8450944b11cc2204a2381c605a2510c25f129d0d3e1a7822a943f1164210862a9437192400c822d142f07e411483a3142b0c945044a13845a28241144a118be606ca507c25f0c86282c4f68a0d874e06ca505c5f70bf21a62504c28506f60f92503c32507c92816107863d0cbd207e00a881e94073414639820d838a070c008820c940306fc0e0835902c10836106804a93ff07140df881e93f707040e180e51ebd207e12e80b683a3074466e805513f632ba0e8c1c5037e070440f80b7017a0744002801708ca343495d8da3195e015c02c8d3b1b4e058c2b3859713fa36aa40fc1c5037e070411289ff017200140b0881f1a764aec02b8cae93ff08940e281bf0382119440f92bb195e015c02c8d3b1b4e05942cb848d0ace36ac6d18d0d13fb146c6f049fb847a207a0e8c22f038a06fc05e846503a1207e6b086331b5d07466b0800107b607140df81c107be070c05b8005002e003c00a8d0d1b4631fc1118d81040627e440f81d10562040a4fcc1bf038648348fe83fd03ca0444089897293ef07040e180e5020927ce14e816093e307140df81c3141a2454049898693df1ae427249ed84be08b24f5c11b07fa27a630a887093cf154c2f7862a93c318fc3c3871293b7165422449d98d6e0ab20aec3a70bda05740d742a985920aa24ebc2e70f7607924eac0e1123f0a04114460b8c061824305873b072a247a4e9c22d04520dec143824493a30e24151464b8546192c4e7d2f3079d1b5e36b862e825704ac217804c939b1abc41049cb84520e9411549c98b7e171427344fb810e020c14380de830b18640c284fb11c70424082832d1ac500f601e88e28f9700f43e54525807a14922c1c03d0b05114601e845085f300f417c472f807a1cba376c03d0dd918ae01e862a87cb00f41f246f38de619fa4e3c567138b119422549c3849a491a4e0c9a7162126fe09a8a7c937b2e3c5c8873917192436486841a9377116c25749b9891a112a188c5e507420c424b6ca3b021a25b24dbca2f021e25924dad2f50d3d26ce28684d6936303ac2cc8162935f28a455a813b155d26b61af822a935715e493b49a98a420bcc0cb483f85ce0a5a066c337107d00f6066803c934f30440998a8e934703a40b449a1a4d613524cfc17d01c604224cec189132f091c05f49958eee203a4c9c00f02e526460088006931f116c223498d882e26024c5c76303d926062389287068925e600c841292eb08f40eb46f58eee1bd24b5c2e90edd22de0ff88b692d3062c052495d849a078a4acc0130825255607684e892a7101c267494f86be08b203ac05500e91e0e02a878292930d64116490d86da243226cc68f07350f0e0de84db09b21f1c3fd80d10786049a4a1c1870706041a1bec5c906fa061a4a0c5bd0b4524fe35b80e5058e0ab2141c28307ad24f600c81fc92771fa41fc4939882e197249ac0bf017224ce14080e0926311bc21e407780ee24be3068884924319dc37d491f8cda101c15c489b843e109c44d81d708220a2442549098b3203ac42b48ff85d60a6a47ec80b0a22051a47dc1af017d23be16b81d891c70e0413e83e491bf32f465d83e491ab35246a383e4918b0ba414b48bf8c62354a45dc28907ad22de15881d8916b18c48d048b191ae209a457c2c903b1229e31e88a6915b1d8c2d681ec91571474179811a915314641fd48a7841e07e216ec2dd0d3d229627584d4859f087416781d891471314229489d81c6420a44dc21f084e197244bc44d07e1225600c80171f21223e07682ae9113006400b8fa682ff05fc0fa487f88de0a7a43bc43107dd21d691c880a8a4b1ad427384e50a4a160a439c7530e9e0ebc233486f8eaa1d341bf83ce90d30e141e7486586520e5a40ac4851029218e07682ac8ee311c43b8430d89c214341f7841707f50c2618683c906111dc63b883f890c318c4807485f8c62443242ec42307d90cce19983968b17155429c45838b06162c315485989fa0fc242bc6b509d1035e06b808090ab084c0fc485188de1fc48fd484d89860f5a425c4bd07ad212622088459172135241fd239053520e63188f9e906f18c487b4833872e) (ReplayFast.packedGroup 6 0x260e02a824d248e0b9c64e4915922a015402d8c9e922b326402b8cd08d2b1e1c15a41758c86097c34a408d838a070404692af02e919ae0df81c317c62c2c0868a1c8bb7147492a4531837e070c4c1811115fd05d60e881c5037e159c0ba81d10996189430b83db038a06fc1e6853100aa016c6628c9f140232bc29a8307193a14741758b168a63074464c805719a2280466e8cf90996189430b83db038a07041e68535199a0c1c28e82eb1635148e31d85da82eb207c5928b1f017a091c291808f079a0f6c18584cb0c4a185c298817509ae224490691fd0cd6366c6628d291652079a335c1c503860fec3358c73005e00c448a466b838a1fd46558c7b165200bc4a34523879a0f6c18584cb0c4a185c29881c5038232c46e98d111b0a14741798b1a82eb132c31286170a6205d46e98d111b0a14742914175879a0f6c18581c5011e135c448920d25b647f40f18cab1a1231ec59483fb128e00b408c408f8a32146c694408d857e18e4317856703a2187c30b84cb0d5e16844fc86b3011e18e40df81c1164a2cac0ba8c99193a02345968813000a00640b0866b19552cb61738b2d195505d602a8ccd02ea0b9c66c8b2d8032204a0bac1750a1a176a0bac1bf03822cc492a408f8d66132c3128617037e07040ba88cd16562c54299808f00aa333428d84d7113218745968b29838a06fc0e081c31651023e58a8c99193a132c3128617038a06fc0e1851b0a66135c4f888990c3a2ccc576810d011e2bfa599c1bf03822cb6598829a962b32c402a8ce082eb1acc0e281bf03822c546588d851b46015467080bd0172091c00281611a220cdc0ba4b158d66132c3128617038a06fc0e081c3162a32ac6c0805519b202e400281610a66342419b851b1652495258ac6b3037e070458a8b2d16630cdc0c04b2d8d662cac596808d199a24a628d82e724a902360e281bf012e026c0468928965b1acc595924705ce327402a8ccc965732bc02a8cdc964f105c0ff865e962b132c3128617038a06fc0e081c3017a02e4123800502c214cc58a8b270a36135c44891fd03ce2ca64b6806515d92c9e6928b138c6234720e8cb1303a22c8e6fc86311be5074640181d0963f07140df928c96270afc0e845a9838a06fc59141d19626074430b83db038a06fc1ea83df079a2c7c02d80571932237c592881f0b2a33241a085a919822c8e1328493017916a66558cb1198a189430b83db079a1ddc64e830b0a720bcc2d44b1f962607440e281bf1086015458c8b25103e2c8c2cb8d371a7e355c312861707b607140e083cd061614e468082f3163d2c8e6a38dc1140236ac6fe83db079a363418282e916452c960e281bf002e123405c4b239bfa189430b81c503820fcc2988d19163f148458dc94700ca299a58ccce90b2e334258bc24b179928060748a00962707444fcc1c503824aba421c3db07aa0f7c1e688df0b2e327a0e8c1d1038a07044218ce500aa2c6a421c1d100b2017464c81c503824aec66a863319d907461ed81c5037e07041ea83df079a159c4fc8b1304ca08b405b80bd04520cdc0028015002e1194041884300b2017c6588c9d1956237c64f8a0103a20b9c14d8841015a483414f8cc4908707140df80b7000a08b419b8ddb163e253c5008842962727e430b81c5037e07043148b13093a02f405c88cd048e00140418b171b1232dc68a80571632350a58bc1bf0382016402f8c9f02c2280458a4b1393f20f6c0e281bf03820f541ef83cd002e02dc4ff8247162e016402f8b1d1956237c64f80eb193a0584500833716252c760e281c1010527e60e281bf13f202e423280b7048e11342b389ff162e2c7459181c503824aec6b886331be52c8e0e2805f037e27fc05c8465089a159c21c887d23fa2c8c0b98d36964707140df80b7048e07040f3800701da03ac04081d105ce3402590cc730406341258ec05f00b20f6c1ea83df079a32ac46f8c9f01d6327421c8a0110fa32bc8fe82e703cd2c5e12381bf0382376c6c48d15162e32dc02b8d4301d62c660b08a01066e05d46d34b17838a070458c49f9889a07140e08567002a003c00b8b17164208b41328b1d07b607140e083df00b2017c6808c9f1a6e31dc69f8d4f257611bc1118d310872080c4fc887c96430f6c0e281bf03820f7c58f805900be340464f8d3718ee34fc04092bb044a088c69880bd040611944fc887d08712c7e0e281c1163b350c02b8b1b996e2c6695d8d6b0c66377a58bc44d000a07040df8161066e005c00a8617038a18a430f856714020d7c2ce884300b22c5405e8465093a10e44408229015a48e40e88b1705362c641738d84962b0cdc0e281c1048e08940408b149633185c3148465093a10e443e8881241a48e414d80ad162e0b9c14f8d9a962f34245358d28815b18fc0564843879a0f6c00a8303002e185c0e281bf0c5236246de8d151bde369c17392470536091c4208843017a48344788465093a0ff414f87470a1a37ac3ba863f0d621c7258acc9d19562c4e0ba8cae960b1fec4704b0386ee19b257ec72b0cbd21d643a829a95ef119405c4327864e07ea578c2c703b12bbe213801308212bb6495810d122914ee23887ec877b09ec25b841a824b0c842a88125077a034229bc53b0c2214da575c091073a068233ac3210ce9090e22d83ec8483090412183e4880b0e142024ad7891a)))) (q (q (ReplayFast.packedGroup 6 0x2c441b3866d0d86199c35e8acd135e0f7414783428c0b00b40934393837e1e843cf8b0d0ca62c3a139c6db0db2042a128c02b04ee2c1409340f1838203c4547861f07aa0a8c1e786a90eaa03e630b83cd057e2d02078c1bf038228f41c981c5123a0ffc314875706d603c454683210aa21a5c3a880f904e609bc13d8a5d14c62a2c34288ba81f31d5c3a8855106421e740e081c5123a06fc51e8617036a0f340c9819911d2234407c86d50dd60e6c3378605254a2a2c3418685150e298c04982508d2f07040df80d10c2e0f347068697068201ec0df81c1147a17943ce81c5123a06d435f8a8b04f612dc0c981ed11d21d8437146bf837e070451e85e50f3a071448e81b50c520f7c1eb866f0d3e242c48789111076064c371826f0ec2298c459868709562a1a34bc79d0382071448e80d1037e06d431486eb0daa237447492f5032609cc137827b14ba298c54588bb0d0a19bc34b807a81e31d5c1ff80f10ea203440e081c5123a06fc51e833d192e00b40158a810cae295a19ec33d0bbf10c40e281c300990cf60078cfd031634b217ac0530056325a078c7570c4a185c1ed83cd01e20d041cb86a90ea503c63ab81bf038228f41ff80d10dfa1c0c534810d0ea634b2068c617079a1cdc068834106ea18fc07886fd0c5d03c6068861f07aa1cdc15181bf038203c417a814102761cf452142f58e6e185c1e683410dd60dd40e281c10ad60bd419e8135123612dc2558a790d0629c217ac2f5067515c60e281bf124a09ec572456b837e0704573813514f5136e0df81c1137d0cf60e281bf124a12dc2558ae50d062b7219dc1bf0382070c4b3813512f90bd62b8856b04e306d41e140f18e6e185c1e680d106821bac1ba861f07aa0a8c0df81c104e20cfc19d833d09b603c45468133161d03c61ff86eb038a06d40e0879f0642154436a88dd11ca23a4078836d03261afc1e187390266178c2ef818f123a2a1c54482f504de1a3c3888a5e8e7319bc0e281bf125a0ef41378b0d0d0a2afa35fc66f038a06fc3028133125a0ef42558b0d0d062c02302c66f038a070448e83bd09562a2c3418a8689b7187c1ea8737054606fc0e084a9151e1d6c3af82bf1c0d12a609985bb16210ffe0df81c103862624099896e87871e7c1908551107909c633781c5037e06d40e081c315c6252c6088a7713ea303c3ce85bb0642154436a88e511ce0db41de8c0d0d062ff42f184ab1165034630f83d50e6e0a8c0e281bf038218a40e1807b0f361cec39c8ae31296304453b89f50bca16ec068827104e609ec13b826f0c0a30345a789bd1176194c32a8687181e2fdc5fe8551005a12d404983c284e3070453b861f07aa1cdc1518c110b760ddc0df8ae30bca0e840e189f5038a252c3cd81b504e2064c47483ff181a12a4607865117ee12d42a781ec8953187c1ea8737054630440e189f50aa21afc37143ff836a064c46881c5077a252a138c1bf15c617940e189f5038a252c3cd81b5063a0c845a78c0f0ca6303425b865708362fdc467854f1165034630f83d50e6e0a8c0df81c100f61cec39c8a77182216ec1bb8ae30bca0e840e189f5038a252c3cd8617036a18a41ef866f07ae3034339827b096e19c44de8bfd04e21274251808b07fe136c25881ed0f8e205c068811f03410ffe2a2854f180a0ffc5fb42f781a21f1c25442718c3e0f5439b82a30e761ce431483df0cde0f5c6068671038a252c13d86730eee06fc57181c114ee30441bb85e50742070c4fa879b036a0f343f0826d03ba09c45a781e917860434189819901e20bda138c27b00560c7413847e18cde07144a5862907be0f5c606827b038229dc1bb81c313ea06fc57181b501162c9412e87e10cc637146c8876f021e34723f0c10d06261f840d0473b837e070439f873b13811ce60df81c10e7226fe4df8ae88fe3116c4c7844915ae1cbc1f643f588de0fbc1f88417089a1fc41fa4b4587661a2c136864707352d0e13e824496830d0493a839a967b17cc0d74b3b850e0382283c05b094d140e28185070c552ce6132822c8f23017c3c84b3780f215dc9874b35889212e42254b338b7e118a598c13b053125662128958965b11cc4834b2b910a1102503c359058e0a9c4a4822b03b209f41d5823b140d2c6e1ac822a962f17e41a04a1d84c209541f24a1581d20ab419182ae93cf116c22249dd8746076c50a81d89357017c23789ab23f5108621083ee939312e435a89c90d6a215c4f384e6934313dc1f7492789aa4afc3a247d3878e0d5c5528a98868f005c05c41d187260d1c3e9819e80cf187c0e081bf0c2e074426580670b3e16741af8180811b18ec211865c80cf019c0e88567011a119449384eb08860fb420b83f9134221b24c1c1e70536256e12383370459249e4ad808c80cf019c4938945122a2c5400c824e928b07140df881e924f02342218b1c80cf023422181c50382251456b806719b201540418caa80cf02342218ad707be0f34245826d03a20f6c0e281bf0382070c2b38b1d122a28041168b2b066e0c0c4c18c99199a0b9c92a89dd136e043c0338065124d27760e081c313ba019c4b2498380aa260c6604945811a110c58e8d85011a110c0e883db038a06fc0e083cd0386159c65880571a7e28046d18a1d02c20cdc18189451a212876658805701c634fa4a2c2e724aa26dc03380651289) (q (ReplayFast.packedGroup 6 0x3e60df81c1012601ec3cd80f1038a021409a891b0bb20cec068862907be070c1eb866f022a1a7c26d87511216243c48885ad1c1a20ec07c856b0ca6194417a8a4e81f307140e0891b036a0c842a886e311661d8c255819314e209bc3438a60812703c40e281c1010a04d448d85d901a218941ed81bf036a18a41ef809314f20f5c2f086810d0604545308a71017a063426d826f012212ac6768cfd0f3a1e1c93a8cf9072e33d42b5871f0e42262a049c1c1010a04d419d80d10c4a185c1ed83cd012603e42b586fd14ca0434696878705ed03e633781c5038204d448d84b704f61e842ec833b036a154407c81c10b5a045453e4093810a04d40e0809314c203c40e2891b0bb20cec30b83d50c3e0f341cd81250dd615ac2a8818f0b5a29f41e786bd031a19d4386870f11ba29d4532881702262baa049c0f1010a176409a833b0c2e07041ea861f07be0f34049839b0dd604942b58551031e16b453e83cf0d7a063433a870d168a1c3c46e8a750116299440b81130341063e042833b038a070409a891b096e176413841258c2e0f341cd81c5038204d448d84b704f61e842ec833b036a0f5430f86fd06da299453a810d062634742a2872b079e349445684da812707140e08135123612dc3d085d9067606d4337868b0d1e29c4049818d024a15ac37e836d14ca29d40868545058104962a88124831b07041ea861f0b5a16ac53e8a7302db13cc1e74125838a070448d84b704f61e840da80f99166233c20d40f1838a07040428135123604fc19d80d1037e0eec1d08191031a0e741cc807b14c229942f086fd14f215ac25b81250056007c9448a4f10521b540f481e10d0a367c3c38304810b06fc0e0808515c603e460680f107420e7403d85e1171903c60e0808514ee06fc571862907be03e460683d7022a269c1bb85bb0cde070c4fa80f1181e15441908251038a252c06881b502da01ec2f2869f121e24444598193095609bc5fe8687171905b631483df07ae07144a581bf15c606d42f08683171a2ff413785e3095607b2091c7970dc504561ea861f054649d41e740f9838602144fa80f1181e15441908251038229dc0e2894b037e2b8c0da83d50c3e09ec25b8115134e0a8c1e786a901f2048c1b7837302da2ed45bb889f003a00ac5a792b7029d03e60df8ae303820e8407c807a8247063c25b827b03da0f140b7847f12fe10040c58122831f09ec0c7411584f615441908377022a063e0ca818f078a25fc091411586ee16ec25b827b0aa20c840f6818d022903c61288085038627d40e08a77038a252c0df8ae301a218941ed81b507aa187c1c980f1063a0c4c18c8b4f17862ed432986fd181a01ec25b85e504ee0f3c1cb8657134e1bac5fb85bb0a9e0c4213bc1c313ea070453b81bf15c606d435e86dd0db6300c4d385b50a96254a128c085037e2b8c06881c107aa18a430f83df0f421e6c3ce8c69181a01ec4d383d70d02273a078c08507720e4c07881c313ea070453b81c5129606fc57180d1036a0f5430f83df078a0ae4470847f12fe09dc203824917ee0e3c5a7802b0a86300c12883cf134e19442dd8367040e30340e384b70cce034c5bb806304890e3e04283b9072603c41c743b9837e2b8c0e083a1073201ec37e8bc2872707040428a77037e2b8c1ea861f06de0ddc5da8403134d0e3e0e189f5038a252c0da83c504ee195c5fb427792fe153c30242518d7a1b644d385bb0cd903c60e2894b04ee09ec5a786531819021606881c5037e06d40e083ff01e204cc1b4892d010a17f430486030a9615142a78551160e2c245798b0f04a20db403d838f0726064c13b827b155219545864393837e0c7432b8aa8871f18941ed81bf1222241435286eb072e1af436c869686db189430b83db079a1c0417bcb41072d09460df81c1071e0e5456986fd00f502160df80f102660714496836907fe06d40e0836d155200ac13b831d072601ec17b8b0d0f4212dc128838f15a61bf4587889f063a09dc01581bf03820f541ef806300d626bc09382450ffa071c417808484a30c7412842f7838a06fc49681b50c520f7c1eb86830bc22c0405e8abf095616cc1c88c6105ed0e4e1ff831d038a06fc099892d06d206d43cd839504a10db60df80f10266071449683ff01a206d40e083d50c3e0e4c1ee83b906260c8418c8ad3161e2b343298b0d096e1bf403d836d0dd61c1458485dd0d4a243c45984a908071b6c1e7436d837e070409986fd00f6071449684b706d218940da840310ca12a458887510d7a386c336890112060db4459877d07791bf63128617079a1c0c5a0886487bb03c409981bf01a207041ee8391071e0e5455f8ad300f607a42f08b0d0daa2c4434286fd060b185c1ed83cd06820c1435b87528dfb1e1c3318e0c8d0b185c1e686848dab0f5430f86bf81f20f3a342c39b06ea1abc3a945e18c520f7c34283d687bb03c40998393038a06fc49680d1036a07041ea86290c3e0f7c1ee826f04f62afc58683d70caa19bc343868515e62c0403d8a99096a1784151869f09521e021eec0f102660e4c0e281bf125a0da41ff81b511c21fec3028af307ba195c58746978cda2c421eec0f1026606fc1ff81c5125a06d41c9836911c21fec3028af30caa2c340cc86070326241447483d50c3e0f741e786bd0dc50f760788369026603440df81c10952) (ReplayFast.packedGroup 6 0x9b45928d3f019e18bc06980f1082e0fbc27584fd11aa18e46ab851901f31eac1fe40f1819e1c2c16d82a91a760ba431c8d5681a707140e083d507be4abc12240d1845a091c2258465037e07040b2807b1a961a34245825f1a7e34dc31788bf019f0f6c1ea83df079a1a9c35586ad1aae235469d80b38a3225aa049d2bb010b18cc698407b838a06fc0e080d1010a024c0a0813b122e02cc51f827b096e033c069866f01e201ec1ca812481e3034c33780cf038202140498141038a06fc09d8917016628fc25b87a1036a0f5430f80f10c6e0ef446788b30b5a16ac521816d1471034e30b83cd01f2034c15f839a81a703e435e80d3019e07040428093028207140df813b122e02cc51f84b704f61e840e1895f01a206d41ea861f00f62a641ca82a3148616b41b5866d1206241431e863b1166064c6cf8dd70a8a153c18e8313032d03e606980cf038202140498141038a06fc09d8917016628fc25b827b0f42070c4af80d10c4a0f6c1ea861f079e03e4521807b0b5a0dac1ca81150aa218e41cb8a4081a7033c0e08085012605040e281bf0276245c0598a3f096e09ec3d081c312be03441ea861f01a60f3c52185ad06d603e403d8751072a38343328a35022a152c2a78a3907ce28ca08ac1bf038607044af8625036a12c40f692f506260c843528a2f14821bac43240f98c3e0f541e7868481e307040df81c312be15142a88a3b06da2902069c0cf038202140498141038a06fc09d8917016628fc25b827b0f42070c4af80d1036a1af40698a430b5a0dac33689031166152c2a28551147228ec52086dd06da28b403d83190c15034e30f83d525e60a8a067c085012605040e081bf0276185c1e685d30bae28ec03d812303820214049813b028206fc2ea8a370bae01ec1ea861f0d12033c1b58365148628b436b83ce819f024c0428141027606fc0e085d700f6175451b868f14560e4433781c312be174c51d836d14820c840e28917016628fc25b827b036a4a92059c085012604ec0a081bf038218a41ef83d70166175c2ea807b0d0628da059c0850126050409d80cf016606fc0e0862907be0f5c08a8a4306d616b43ce81c5122e070c4af80d10c4a0f6c0da88b309be240c1c5866d0d7a034c519802d01e22904329839700a6325c3c3875081e306fc0e181c112be0c8409340d3819e06fc0e081c5122e070c4af86510caa290451383210056049a067c1bf038607044af854f0aa228cc3288a408167024c0df8085028204ec0e0862907be0f5c08a8a4306d61e7433781c5122e070c4af80d1036a17fc25584b5146e28cc07886870ca201ec5158a41072a09bc19082dc8127021406881c5037e06d40e083d50c52187c1ef833b012628c449280d3016615ac19080cf0bfe12dc25584b515ca2b7456c83d701e21a1c325866f00f62adc26d839f04de0ddc16e40cf810a0cec059856b0aa20c8406981bf0382024c51885af038a24940da80cf00f6175c26f838b01f218140bd8ad90056195454e40f9810a0cec059856b0aa206d40df81c1012628c42d780d3019e01ec2eb88b3119e239c19081c5124a2b94371863107c5033e042833b016615ac0df81c1012628c42d78617036a0f3407c80cf07361bac1e140cf81a6021419d80b30ad615440df81c1012628c42d781b501f2137c1c585631166239c19081c5124a064456e818f0bc2045455b86e309b609bc04a86c10c0a033c56f818d15b1063e0df80930cde034c042833b016615ac2a881c1146216bc0da80f91166233c0c741918cde034c042833b016615ac2a881bf0382024c51885af036a03e445988cf01e2063e5728571083505ee1c5812682470e6c38687070c5d03e604981bf010a175456e80f10ba62b8430b83d50c3e0f3407c839b06ea1c1c15f83cf0ea503e604981bf15ca021419d80b30ad6154419081c1146216bc0e2892501a219bc31b8115077a136c46788c706ee06ac203812306ce1b0436186650cce2b7c5648adb02f626ba078c62907be1a0c1eb40b381a606fc0498085038203e405980f10ba6175c570836d00f5034e0df809303820f5430f879b0f3a01ec35f8ae8816706fc04981c1010a0cec068854b0a8a153c56f8ae115b20db403d818d0ca215c40df8ae506da03e40e2892507aa187c1ef83cd0386195c54e802b063a034c3f2847f0492233c102841b03ba19bc3398671156e2b7413680b31532012c64b418d837e071449281c1146201b41f38ada81f306fc0e28925096e12d4572865115b103c604281bf0382024c51885af038a249419d81b51166133c26f890310624ae41c580f115ca194c3288a9d15b20c7430240f1810a06fc0e08093146216bc0e289250676034431283db07aa187c34d827b01e21af41e7839709b618e41b386650cce2b6c4d780f915be05ec56483190c0a0f9c56c417b837e07045188377031a018c0bd418d87aa0f7c12281d307ce197207cc1bf038a24940e08a3107aa0f7c36786f11592018c12281c703a62a74015831d040d03c60df81c114620f5430f81c316062ba413983ce8127024c30f83d501e22a6415140f1838a07040428135123603e453c84b704f606fc049807b0f3603c42ec833b01a206d426d87510b5a38340c6856b064215440f688b30ec6239c371418d838a070448d833d192e00b40158a6f0cae293a092c90d0d3d))) (q (ReplayFast.packedGroup 6 0x430a208c411073a105250bc577067e22ce02d818b1166202a503c0e3211127d607290cc93df039481949e181ca45b24eac0e5205d27460729188939736244e58f1e939f224444c91fd0c3a079445b88c493932e0438749c7a18a03a48c449c181ca038c84949bf81ca43aa4ded29f023523862b388e0935f235c049479984761e624d3c0e320f1268e112807a9343016477b498b8a3a169447f498986c201ea4bfd0db0d4e43621b6c25f06d925f67d192f91f4125e6353872b0dc90e76592848d073a2b5a4b7c0571db1259e072902892ab07fc9164953847a076a4a8c0e320ed252e07190708e271cac389494181ca038c833458781ca4382213c579087d0e3e10f842712ea0e3a222c3e5143a0d5411343b9877218ac2c38444914f229c10781d91582075a492c2f303c924760c592c69237272c11e8456922327fc12e836c86bb0d740eb490d85ce216a485d10f01d641d2482c465089a111a480c0e7207123ae7fe80e9205923a67f880e92005239e0718ffe91cb038c7f848e1889a112246ec337053522b6944886491430b9c3d44179915a05e2313c0e3216903d607a86271141125e3dd895c890f125c243862a85ab0b5437448d588e6467a380c701053523462cd84488cfb1dd433e48cf856205ac266810b023a045a1f1ca9f0b360f8a259c4730965231e07290de917f038c072908a917b044c14d48b38a220532456c0051672099424c8159017d22960719068913f08a419b8852911f2e0446c486585ce1c3a431c2e724a105e60028499167205e413280bf074e2cf233ac005092619d241fc2eb012520f6118878290630394073916889b7017c26d482f80be11c42838b2a8ebf039c3af481588e2486a3fec0e501c642323fdd00901d63fc23f5c35704591f96073901a8fc3038c7f947c781c642023d9c465017d1afe35f829a8f63146c39347ab81ce038c83f47a38236050414d474d81ce1d323cec0e720111e5e073904a8f034a1c21e47798a0e11c444283448ee32214498476384ca1a623b0cf5700ae42f236cc18b0db11d7e072902a8e9b038c7fd473d8bee06ba39dc4650dbd1ce63c387548e4301547bd471f8c062f9456247119672099424988bc8e1f20a442389828e1b01549444707850a0912382c88b03c91c0e92480a08e0305342e888468dfb165422546f18a420bac4f546db88f2093401f46d98a42046a36bc24703c51b562cd844a8d1b016c324818b0d191b0e02d92888d83039480146758cea112a34bc2e70d2d1afe3f588408d4b192408d809d03cd1a7619f8b368d2f046c94f92db10da224420d468f81ca40c2346c86701411a2e17d81fc8627045c08d8313024d1a26438889908351a1617481968d070b6c08d46818a362fa43014675967209940ae80be8ce71dd417b46719122495496d866d827a046a333c2eb11d5056e002844302b602e2332c35b0455194e2ba805f0731192e17f87fe8c93146c1fe460b8a36498c5624609876206ba302c2bd158913462ba84a911321342301c51b07f5180612f81fc8bff14641fe45fd8c1e186429945e587ca1ec431285328bc317a44a045dd82fa04122ebc44b088e179c2df85a08bab02043d1808687070b641c181048ba70cb42ac8d6288af07040e28080829705ac0a5438187060e0422b83d307060e0406f80808b77084c0fb45b384220f922d7c38106f208aa2d6c32d0209169e3ac87448b4b494c2694571875600f222bc087098a02021dcc457077115ae3c3874c8ac717b40d64551802205ca2a5c46f1f9115161d881b28a87070c0e081028a770b6c0fb44f384be291a26fc57509a9136e2ba843e842b085402844d99106488225bc5bd0b8a1122255c2bb107d12a602f84a688ff0aec462441b87fa101e4e384d6880716544ed89c908950ca618e834f06520c12200c57500be48da1ffc3590ef10f8e1af875487bb017c3b443c58eea1d1a1e1c95b03cd0ef65f283f8869f08fc1a743bb867e15dc92a43b988ba18aa1cfc5a100f50e76514844a847308e412b822887330af426a41bd80ba1dc2044c1bd01110e4e02e853a8723005c52a438f902a0b02188c1b706210e2e20f8a1e86ef01743d94249897209221b9c0e9140d01d6004807486df2cec4ea436d943624f21b3c0150d390cf635c8954867710b44d04321942e294a18ec6af0c010c1635789e085ef097c52242f586b2268a020c1c300810b763248a4c858318ec57742b9876a2c5a154c64912f109ee07689ee84ef172c4e842738d72223a138c6b910c509be0fd81fd04160824557425184be3f92124c4bb07d9081e27e83ee840b11e4126876e83db169c30785a483d314841fd41e184ea20920dac6ad0dc906ae22a83ed034312ec22341958bd60dd20c9c2650179022613d84b70111064628c818f80be15d4172418da48a07920bdc8a5020905b628d8790824b14643d741238c8e18ba08ac7530ea21abc26c40f1838a06fc580895101222e5a069c63f02ed0346249844a819f039415740938eee1bea042c21f03ad01ee0df81c102ca01ec6a580850c6220446a94085837e07040b2807b1a9602140e286290c3e024c23140c9819210fa042c1bf0382059403d8d4b0896112406888bf1a9608ac11680cf1a6e09746688085089a08bc11e820d193e1e0c63b40cf87be08b4123846504560f6c1ea83cd03ba) (q (ReplayFast.packedGroup 6 0x1a44fc8c6a96eb27ec6b2403796ea00da5d1ccb1001a35925d0c63319152e7e0e281c10012002c66292bb1af107560ea81e6973b1eec0f14b9b88e629e25ccc26509392e5e31b926e95f30a742a140918122025457c4b9589d627da5c8c543261204125b9cb731b112e3e35a92b6971b06fc0e08162971707040e184ff02092e2696680a2958707040e182b1158630825c3c639170b4be41cf4b8388de1e025bfc63925e51f663ec8074873f185c1cf4b7d8a3614846fe4aff8c2e18a424f81bf16e227c45e6810d15fd2dee06287ec96ef083c31e81f696eb13bc250493785ce0bcc6db4025838a070c0108937003e2662010c1c503860094010891296e711c466c4b7196e236f45b78dc896e311c423c8de4959f0b9c6db449981c6058a1a3c1c5037e12641a345b79b1236342ba8d368a6306fc2988ace81e307140df85b701e12dbe237847319c12db60e281bf08ca11cc05c8c6e96d7185c0df81c10c3e058c0b0835f0b3905fe1ed83df02fd057e1ea83df02bd2da623c83fc951733646848d371b0236345458d9a8ad71abc2b54b6787aa0f7c1224b1987b60f541ef83cd1aca34c46bc8d7d253235c2421c12f01d62c644218783190d2d9610f805296c7159c19b807a96c302dc05e801709392d7e28285090c552d765c08ac4836b142c0da4a81867a2d3c2a985ef0a71157e0fd827f03f915662ac855f09c9276610781d885170a2c07041d383a61b9a1a5c34b13b115fe28f909b1502464228fc51f234a15e484e451f8aea15cc85344cf899e147c2bf41478aea051a5adc387044d085e11b821703ad28e63868a3896b3147426947bd8f7a2b122b8c3230cca15c423d470583b6075c15881ff0e09172608181070b92061a0bcc179000d1a1628c868496af1ab4156425984b208440fb414d80b60532598cb3109a9095e131825696ab190c144869296a72bd483b906d0ae641aa57acaf50af215dc87e47958f2a146c87c46a18d4203ea5a8c351261928f651e914b20fe15e489b4a3d947a15dc2b9907c947b28f48444b4f8d7203b42734b47968e07b25a6cf9f201e062c83941ef83de05825a4c2ed0b412d1e2d085bf088d0c5e31b86988413082418b473d816e1cf405d419986ca06620fac01503e92d1635982ae8b9f173c0c34317846e075a0ccc31703312d063558005161a139259ec6ab09cd2cd614b8841241a07a2055c083097e02ac27d4b2d8d5613f42724b2b8b7a154c2f3862a961b2c341f747418ae61d020a8cb3502a2112a58bc6dd0cbd2c4639388b909b52c3e514845905f2112a586c3f11452139a583c5771165297602a8a5c95d709f457546698bf619a2578c21f15e10f8e1f186d4960b132459d4b0382fa175240acfdd00aa3d52208c63b08211e8602e881481131e8404443918d6a0e42188c79b062108560088214830b039c0c2464b8c8e192a300c6430c01256631d895886432514190404f81aa003c0274aeb82d20ec41364adb865a0b624ffc567066e24460c48168919f159c0b447a58232233c14b46bf84be190c0fc468b8ffe0d9c07d85b307461e9212bc25707c919c600c89108b67191c00a825d13fe1a2c57541b180b6202c91c929f09d6062c0d844c7898e22ea133c63d06ce00544ff8267042616ca09fc51b05ce2b6c3388143027e1afa56dc2e70a36202c1728adb10e9233e158811d020d19b6336829a836322cc0d888cf05312b7e00a863d15bd2bce28e8a6f14d2211c47f8af302864b6c44884d69603256c47f4af3915604f45344aef9ac618640c34aeb86ce09741338a1295d31cac1824ae7843e0762208c48d002e1042530ca6112712b96072902695c711bc47c4ae188ca03e2148c86d10e248e494288c5052229aa49cd20d23fa0fe449c81e295bf27fc12e80fb06ce08a41ab821314112b7685280e922cd2b6e94f814102352b660729170880f129c3f68899080d19c628d867109ad16e607291668b4b14642d284d3112222648fe861d05222312093c5b9024d2b56173829705360a46158829124ba07622d2c5190b4a29aa569c0551dc9099e180826703f90a36261828c959b15cc23789fc9593038c77b4ac18cbe0a3614683d6956f146417489c909a52abe02f82bd0f612aa628c8994953f1e4c3a348a78c7a229a54ec6a70e561b82546c00509e6097c321822d151a07f2547c6a70245176e17585da951b0e8c1b04a8b85d614744de4a878d661fba540c5772335119e552846687c70f8c4a74a7d90522572537ca6f251129ee0ff8afc94f315d491040df8516037a53bcad509a529d6356862e913f227c115493983fe24e2539c33714d529be28e8a6e94e30ed41cd4a6f8afa2e04455813f09ad29a628e82eb10162996172929f2472046c0a088fe94c70bac28e88c894c31a6c33d4a5f80b629763dd925094af038c77f4a5585d249424e7c51d09a60b9c4e749a38b3e268a529c05f00b63f1a527c6351d7529360718d46829b062c0a648458aea211426d487585ce21d2522d0af00ba3e2a521c0e321750e7e1e6861f07aa0d841cf4a418ae628fe02e8b2c947b15d48a04a399052079251bc5f106e928d617382eb229128c60729126945f03947d849a781ca269a516c0e501c63dfa515c0e3216d189e0738626944f039c07190b8943f039c8264a1b81ce41424dec05b031626f4405441581c6) (ReplayFast.packedGroup 6 0x71c3c18a0285bb19bc0998ccd06ea327439a8b131a4a0b7468884790d0d0b760998ccd06ea327439a8b131a4a189430b81c507be0f340e1831f0bf61d9463980c30f06028c1178465045209b49708a8f05ba1aac29a4133838a06fc40f80911a2a2c946888375193a04cc39acb131a4a07040e1800d1a0a0b5c285810a826707140e18735001e2c7c099804c8e6b4a244148d09162634940e281bf0e6a119405e8247173a079c0ff8b21115e0afc3e0473596263494343c93b0fda105c15f8207011d0dd604889f91a2904c6314861f08c502462198617038a06fc0e086290c3e244c66681311a22127c23883751a5a1a1c39a85a30b3a03ac0b0875d193a118c4a68a83012201ac5c9822516f11d760e08d1d038a4aec3198d048e6b18a430f875d00f50dd60df81c106ea1cd40c08d008e6b0dd403d84330c2e187c09787350b3d0dd64898ccd0262344423884330c2e18a424f861f06be34041ba87350b3e1d760788c1b044a115c2314735922633340988d11162634944c08417040d0dd65898d250ace15d439a413182621a1c6968b130c823492098c433122604c45898d25087e21f444087b524720dd4320c63b25e50dd62198b131a4a0dd4002863b0c5e29d43558b6b073d0dd66968ccd08662c4c69286170c520f343208d2109460dd444384730eba34a2443c6a7110d1d760e281bf0eee1d743e446419626349430b83db0c3e0f3406986411a5218bc35686ab1a1a0c1c2ce860100f629cc6844913962634940e281bf004234b43438913002e0d1c05c80b71a421194123843910fa1ed43e482bf1a51244e01081c51a3a10cc5898d250c2e0704314861f13ca244c2ce863309fa0fc468292bb08c5244e03d8b131a4a0f541e68005171a0d8416585428e6b066c68c46878ace15e42b98d011a3203ac5c644d981ce2e2a1c8c16102c60cdc2b38ac284e708c468e414f81d6165c5c6413388ca105c49d4131999a017468a402b8c764bcc31283db14da0e5c31d802b082600142068959055200841ed81c107be0f3432c865f1ece053c114868704d900ae31d86250c2e00aa010c021001e177a067cd110f82023c3b740218042005c31d86250c2e201c015ca6d109e14d2011c0590e69008653684d9004207140df881f0c4a185c29c80231052211c46c81310056033c49b8d8105d6366a067c1c5037e207c1ed83cd0616033a015c131038a06fc40f83db079a0c2c39b802b019f1adc1ad80ce805707140df881f07b60f34185808b038200ac19b822d1672091c0f38d811b36365429086fb052e2b44533877d06ca04cc0e8402b87b60f34185802b053636da015c1c50386148447f894713c6360401581e4826307140df881f1a52342409881e7048e11ec1168a731a1904c60e281bf103e0f6c1e6830b12261f0435b835b04e601ec1578d190ace001457b8de0804707140df881f07b60f3418584d9251e0e4448983fd07f6119405c800500461f04017c6b706b60aba011c3db038a06fc0e083df03862bb44b68023005a00bc4c389a504464a2495d806700ca04c45c68c9e92270f6c1e6830b011e09cc3e0852110a72b3c6cd47c19a5234241748d0c84e70d6c1394391a51e07140df881f07b60f341858391038a070c4a389e3005a0fea1c8d28f038a06fc40f83db079a0c2c0e0808f13621b7c1c883f908ca02e40028b8a811f023c5be8d188dbf34042908d56872307140df81c103860e44489896512f6008c0989288872307140df81c1004e00b494489190262248a010c4d9038a06fc40f861707b60f346c28d110dbe0c0c6d182e70f8201ec19b835f1a7e29b46e988ff248e2104423824723fa02dc0f28391004229bc6e047c18f8213644298827247220a45c08d11038a06fc40f8d850dbe368c17383db03820a5c1588b0113ca00147b34b018ace34442ca8dc10a3a135a429c0671a2207140df881f1b0a1b7c6d182e707b60f341818a6d1ba6214c0f2884700424a22429cb010fe91b7e68881c5037e207c6c2835b08f601ec12380670dbe20a43fa87c194da374a36fc7f916e913660e281bf103e070463d87c1136231dc36f835b08f603b403d8b450ace1654642885309b2320236fcc73037e07043e089b118ee071440f8c7b0c2e0f6c31483cd060631fc17386df0ace165464288531902136405e8465093a2db41fe886b081648825b6cc730a1a148418e8c9489b307140df881f18f6091c13281e7191e20a423784d893cb185c0e281bf0c5202e45cc80b690a707140df8017017202dc232824703ce15ec91046df98e607140df881f18f631fc17387c100f60cdc14d8841241a47f436f8c81002e214c05b46df838a06fc0f38247016e02f400284650dbe215a3e0cc73038a06fc40f8c7b07b60f340e18c870f8201ec19b835b06be0c0c63f8c7705ce0a6c30e89e5190a2c94640851b0d11279614d88471702017c2ba87270e02043c4f247c1838a06fc40f8c7b18e6159c03387c11402166c4a78c7f190a2dac1328005191e2db491188648f83159c64381c5037e207c63d8c730c2e0f6c1ea861f07be0f342cf8b25190217943e0833706b624a463f47c198e62c94640851b038a06fc40f8c7b00ce159c1168247174a119405c8005168a1f040f34b4598e60b6c17982e7192a2d1463f4ba598e607140df81c103861dbc3f68aed12da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x79a099c08f004a189430b802b0a720a841a3807b066e007c1ed81c5037e0f341ad80210c5e0c1c48a81b116fa1fb42508443049648340998725126e190c6c441b1811e00ac012801f1ba6368c6e08d3f19c206c44c54457803e023c5be8768868f1ad427042a9845a2d0c115402b85520f541e6834700f60d84211802a8887009400f808f19ba33e46688a6919d10d1e30b861f068e168c2cf86b501dd0d1e31d83470c2e189401285950a6a0dd621183ed088610321a3c2a909b20e7a154c9fb004a13641a386170c4a14d40e181c50eca0f6c1ef83cd0616088c31d8423100e0aa432f80050d5a01bc36e82aa868f185c312802509b214d4411429d80422452012ca87004905fe047851b038a0704957844b199211942bb8de081e315cc21f4095803e02543e1805f19c902566a1805d19a1009626c8b86803f00941e6809507b6007c183864709b203c40718b84803f00941ba801f0382071495786170c3e03c40028457053a05fc26c80e313450a760e28025037e007c0e092af01e2207c46f80050c020254312861707b60f541ef83cd03861d9409985e50a7213742a88acb131104ce5b886170c52128c04781c30a622bfc089813281e302541ba83db03820f540e18b90812b00941ba81c1038a007c9578617037e18a4500834700f6207c1ad845711be089414e893d093e03c426c80e513222d4c0058094853b28041a3829d00f50d1e00f81c1038a4abc150c6170c3e13642cf4133821e277a012c01f08ae04cc045837503820714957808f0c4a185c1ed83d50c52187c0e184d90722167c03d82250c8a009404a87650bbe127c299800501e2150c082850b05b20d6c15092570fde15fc5be8afe804b185c30f81c1038a007c957839109b2167c03d864506ea0f6c1ef801d04460d1c012464587b60f34181829d853a03942a140958c2e187c0e081c5003e4abc2cf807b066e023c0df8c85190e31dc0c58575157e24b404a92c6868f23f400f86170c3e07040e292af072213642cf807b0266022c04782e705e60d1c07280070a86006c150862f0c8a2e7c64a48fd86ea357c0058c7a868f0dd46b0800b18fd04ce099834711bf0dd426c8ce9011e070c0e28cd5001631bc3b28ce10a36070400f92af19ca2c742268391162233421c8c4d901c62daa1a3c01f03820714957834713ca00141c884d916d50e4600f81c1038a4abc1ba834704ca23f40df80bd08ca2ce4010861707aa187c1e685a306c20e442898b1900162e821c8c513150104ce00f81c1038a4abc30b861f0722115c01088df044a01ec09985a291bf185c0e281bf0c522d821c8c375003e07040e292af163a1134000808f038633546728cf1001613646378ce90eca33845b78649242e24c21bac1c1038a4aec00fc08f0c4a185c1ed81c5037e07041ea81c3003e0e44006800918f213643b285df10ee35c45d18533000a003c28583750a36150c66a892303160b644a389f31a610e4600f808f0c4a185c1ed81c5037e0f541ef83cd038632940058c6b09b21d942ef8877002210c446f8ba30a66003c2758cab00a6146c64c81ff0c162b144b1922d1121007e1ed81bf03820f541ef83cd038613644fd8919195e237c00f87d1129a18e45c280e307222d2a4a6c3ef09d6023c31283db198a0e5c4e78a051955007e26c891913f6023c211801f129a327c1cf818b004232624a6c3cd07b613641ea83df1232237c04784231962105c0e081c301c6244c082491992ae27ec26c808f0c4a185c0048c8712b618e448c8b8508462534640853306ea146c491894692b700246438c7f011e189430b83db079a0c1c29a8c950a3a0bac4a3491987de13ac4fd84d912ae06fc0e081c30c722e140718b4b0562058c0b08567066e24624abc1c5038610c45b2494d83860704071810509d62d2c15889fb09b20f6c1e682db060608346438c7f052e211c5c084d50ace2e324a3c1c50382299c03489469247023c0e281bf0382070c089896d00d22bb248ccc87184231fa489c4eb0e3d0dd604786250c2e0fcc28d85331225007e1e683db07aa0f7c46f808f0c4a185c2998cb10a36071c04783db038a06fc1e681c31256261c00f8c6b06ea0834657830319560b9c5684913838a06fc0e0892b00d228ea154c63b0c4a185c1ed83df072e14d432f89590552088a335c7770cd523f60e281bf001e02da058c0e301610196047851b038a070423284430fda2a240328956910f023c4058511110d00fe459895b007d22be15887a8910f062c0a28b6304e52006672857919f91f0e04787c31bb61f0470047c3811e22cc58385751bdd1f062bc88b28e6b146c17246878c2e187c2d084488cd31474172437593f63292139c18b11f904ce30b81bf0382187c03d880102c1033e3bb8be2812319a418f408f962634942858897162634940e281bf0382024468a8375193a023c033805500ae112c6668d01103e2804232848d029e058c6848005016e091c15f80ce811f0dd464e813304e6023a16ec4310fa10b2612f822882672c4c69282dd1a423414069808f045e29445898d2503b60b246868d090f821c12047cb131a4a0b7469080d31a5204cc6668375193a1cd40e281c30d0e31cc3b28d11094e21c444c84d91a32023c3aec7c311511a1e1ba878319390b760998ccd06ea327416e8247049a3424114822f16ce) (q (ReplayFast.packedGroup 6 0x54600f815087ab007c5a043cd803e15c21dcc01f16550e7e00f8b0e8723007c453436d803e0db21c5c01f07710dde00f844486eb007c2434373803e100a194c01f06510d1e00f850284df007c1374343803e1fc219ec01f06e5090600f82408627007c55842f9803e2872178c01f14510a8600f89dc853b007c555424b803e284a10ac01f1411083600f889a838b007c1c541c3803e29fa01ec01f0079070600f87ca837f007c29241b1803e160a0c9c01f08a105ee00f82f882bf007c397415b803e1bb20a7c01f0c5504ee00f83e48263007c09c81310a4504e620f845507d904ce00f8017081e04c6595844a81bb15cc064408f8fea0b7c269407b915626743fa406b81e60852033c07d167500ae02e84711275009606e8453123d00868a9863122b1007e0e081c5003e4abc012401f826604c4047802b00ce007c9448847105204cc2268021038a06fc0e0814f02720cdc03d81610ace03a40ad806b027608ac117815f10862b541068d8c827300840a7808f00ce007c09c817b1b1a280443a8daa82f705ec015417f88ca19220bdc08f0a3605ea09cc021029e023c0158067003e4a244238a0102722a3c0bf8dab11fe37f20bfc021029e023c5be817b803e019c20341398042053c0df81c1164604e409d40658c8e4aca015c02b00ca0082099c021026600ac032c56700c904ce0e281bf0266207c0108a0109b2019c00f808f07e605ec2b3806b027622b46c6417b80422e34224800513c904ee047851b00ce007c1724133804213640998433072104ce01081bf038204cc01581398ace1262099c067003e023c94484a7108e226409985670892376c1f8851b0f4d04ce1f980211402185c3148025088e1194252813300d7019c0478dab0a3601aa099c01f00ce1fb4010808f0382070c28d813305622d2a099c067003e023c14c88a1066e27b46c6402b80ce007c253802b0266226401081c103861364071817b1b8104ce012850d026504d628685228267201c01081c10a1a06fc00281630c760dd204ac017100d00ae0108025029e070400f81c31402019c035802b115e2d2a035c01f05ca36aa015c021004a053c0158067003e023c17282e71b1a00640128021029e04bc0e081c3149a2d2c3e7810480cf0084033806581c62e32015c025004228040a781c1038a4abc04783db07aa0f7c1e685e5196200ac5948067162a25141818bda8057007c1728dc0804b0e44010c01f011e189430b83d50c3e0f34012802b0a72008403285a300f60d8419e806b1ba634fc6de857f1b82017c334406b811e185c30f802100ca168c0128625005614e41e683d500f60d8419e8337003e07140df8b7d00d6356c6ab8d431a8e15cc063899505ca11946a78193012901ae30b861f004201942d180250c4a00ac29c83cd07aa01ec1b0833d011e2df40df81c300d62864584810d01ca2be45ed406b80ca00ac30b861f0042168c01286250a720f341ea807b06c20cf419b801f0f86023c5be83db038a06fc0e081c31002207c185806b00db25b4533406b80ca00ac30b861f0042168c01286250a720f341ea807b06c20cf419b801f0f8620044f2800f038a06fc40f85b707b60c2c0478b7d038604e409a845715a2261c495802d05e63252032c4d9004a07040e292af00d633140158dd31aae008470d86250c2e14e400f861f0b4237f4343844b0aee0192035c02100d6136428589f7073d01ae015806b1b9e18c46e2406b811e01ac00f852100da1fb423280210c2e112c26c8b4680db07040e292af004200943128617005614e41ea83cd00ce015c03d836102fe0cf465d406b838207149578617079a009401083410c4a00ac29c808f07b606fc6ad8d3f0dbe01ac48a881f0b520c2c3358d4e80d700940158d3f0dbe007c26c806a804313640998025004200ac69f86df03820714957829d003e01ae2038d468043008401286250c2e00ac29c813303820714957829d027601ac036808f003e141c44c84d91b82147453484d3172a368a036c08f03161cdc00f8521110e12843f68769137a4b6c23282f105d6112c2b388b306d206fc0e2892b0386261c016854f011e0c4c3fb8607068501ae047813b031607040e28133255e0a7401286250c2e00ac29c801f037e374c662888709b22df44de892b00da030c0358afb192a2acc0af89fb041a214a09dc08f0382071409992af053a0094015801f19c233e429084a70fda119437e868919d104ce012802b003e023c0998b1d089a0084125813b19c2339467c8ced0a4212a41ee840110e2105c67482070c6206c209dc24b0056009400f8507110a04ec6f58dd308e20d1209dc01f011e00ac125805b09424b6c9448847110e141c44288710c2e18a424f80250c4a14e41508dbd080210fc6e0856702760cf447f8da28543023c00f81c5037e070c36c852103d20a7c1798aed072627c420b8b73005a3214008804c849700ac012808f1aae34fc6a18cd10a420dda099c4d9026506c604785211bd21c9467a4133853a04cc275802b004a007c04781b11ba6370469f8dbd0a3a13420d8c025011e2df400f84a11016483493581b109a61c940108ce88363134c6ed41338056009431286170a72007c04783db0c520f34150807b066e0d1c099862d0d6e1d241838021093e24540d88b7d08864a2457f88290d32097c1238a8b126e) (ReplayFast.packedGroup 6 0x9ac5048f9292fb227407b88910c86097c4be4a098316031404f497d8a36285400592db241a00140fe82db0232046c1dd80270312062c1fb8465017e25f207bc0e31122146c00580f701ca22748338a1520ea2734546489d800a0e4207bc8910a36227407180f6913b47f496d920d000a0fec1fe8029004e11940f281e3022e0b9c1238189013a02fc51640f78012002c564891b20c9021e0058891113218748fe8005010e27044a5839115aa2272043c8910a36002404380e514122842043c0e5000a224428d800b001203dc449840b003a0e448738087142b4b6c90683fb05d6284e013811881ef0e447894087800a021c226845b09b60e448804087800a0fb41f880f70106021c26484fb0722446c11f826694233c943d7844d08b62c4489d4a09a3fa4b6c906800507f60ff4014802708ca07940f1811705ce091c0c4818b017e3eda501c44f00b215cc91b4a018bde17c434c49fb8c663ea24fcc47908e2470a4fbd11321fe11bc879454b8a963f724f9c6351c7d12e631a9196894b12e425285278a4e053a4f8c8751ecd16a62d489f1226a146c8a449f18a3a148489745b785d20bcc2db49eda0a20ba481549b78c6640724afc63523a1215e31991c68b1b18cc8a845858362215a089c3b3074a1d3a088c7530bd61d3a036c06d136e044c088895e890317a42c28481029d139e273858d029d277e218887715ce087c4ef49e78bce14e430c85a2879b0d644a483cd045527962ba8a3e85f70c0417d813a8ba7174c27249e3898622ea25dc3f107da12ec1ed49df81fe014a4eec35f090d273e16b8108936b09944d8c22900ce02ea4d2c359054d268e00780d50e7926762c889e693330024944408182fa02024cac2e903c9263631d84230cb2157403749898a420bcc1024987891212041ed889b038a0fc24c0c22b0ea2172c3c746098172182405d497b86be253c0038169015e0e524b9c2310f37113c03a4395876228420ccc79b072a26d40cc49718b960a8a0c9c1930b1e0d8a4b2c6130c4214ca4b1c455029d256e2c783da900f263c12192690976201a4acc4790c150cd60758334869713f459e42c5858a0d2a274c17d0205139e27484e70a5314a427c814e8543039416382a08dcb18b4372408f8a3a023a4abc4bb099202e24a6c483088d251e27f806e928b00642294943898607023efc6b9003d1ef635a801e837313fc1f740a18fbe02820dbc603082e1ef20a3c1b9036e051a49ec45507b5125626283ec890b125424249378a3a29dc455492d8c7229ea1c0c51909a50aae1638b2e85430a8415542d987020b62495ce790c6239f2491c2d713b1247e23c86ec8fe73a943188ea88e070174512455385d614743f984d68a5b015406187030941149635b82ae85870b0c29241f583ea06ca209c5e90972053a170c2e10bd617c427142c1846e2a9409d42938ac20e5a13fc27f07b20f2c125424992b221dc14982c10aa617142f78249029d0dd6211863b0a5a1ac4209840d000a01bc1ba84e88f4b4a7c91c87a48e2718e4389491986ca074248ac4eb089a211247ec44d1621201e1a383e70b1e1122035c43110ee01ac4c8432388e20fe2157c35b055b0ab419182ae88a7201c409842308a51b9e14f86c98d9223fa2e7c005066b13fc224833507dd0dfe02d818b0a362cda19ac3e7073e138a0aac6ad0dca1b9c3e880e5020e2d5c084833506fe173c021815486470c8c116822b154200f246fc1d900a203fc1f748af8fa619aa453ca5b04ae08a244dc3ed07de12e41ed43838706041a443c17d0ece487c506816290eb0f4c1ec82d890a70d7c59c48438b362a1206cc0d9010520ae4a181048ba7174c08240ab82fa02aa40fc0570012202a134c26907e11bb614f852110da235c41f43ff854e056c11543cd81d20ab450a803c86a71adc1a983cd07fd0ed61da86ec81fb0de41d180fc90130d841d282289003017448347f7852a0e2454947f189f20fc23e5c633213d1f0e31990bc8f4f18cc77f47658c6a459210ac3a304291d762f5859c8e732d0c4a7437b86f60d5c09d472f8d5614044b84721885a0fba2b2c3350aca358a376c5f9035d010e0218f4880cf131403346df8aca0cd41cb410f8dbe043c4d281131331043e086810f167d1b7e553897302222a6a367c379074a04ea343d23924d623cc14c84d50d9e1d12335c6d5129e166c1af81148ccf111c322c15f089118ae22d81c28c5313dc97744bf85e6148408c43d589fa0f52145c4bf0515189628c882a8c3f015c3904617816a08b452383608c0f199c47f45e588f209345c445e19d063a3415d8e6e8bbf39ec74d82bb1d8d16de8138519205516b68199011057641822d4d0172046146480d45a18c6a3faa2c1c3db07dd1216242814e8ae310b40a745518406002c5ce45438b0a112229ad0af216e15cc86445318b5a0b6200fc0e709fe007a1bac5e90b7a13dc1ba814f02be2022292c359045a00f458d450385ce13760f392a1023513661ac82ae83df0d340f744d18a322104423920d17021d7224cd269131e13ac57044878d5e1ce222bc42907d9114e2f783ed09720702228c4e50bc213a2222c6ab09fa007a195c3d106561722221d0ab0c6641aa201c05d08e204b200fc01f09c90f961f883ef089a26321efc00501750f7694081e2803f007c5864257803e095a1edc01f16bd))) (q (ReplayFast.packedGroup 6 0x1b841c2897880c31c642f88714806b04ec12080338432075a018c00508a500b6448920d02fe226404384a71122146c96d8031005a045c0c48033086600d407b8136806b226404385070066224496d851b006200b408b8119003a00d409f82eb0312038c002898f00da3b7c76b8ee30c660e4415f8631169900d6448851b003a039401892db005a045c0c480610067224496d851b006200b408b818902320b6c0728087241a47f444c801d000a04342548507006628bc08f80bf024228c412383fb03c60ff420b8203051500ce44892db0a3600c401681171132021c253810d027a141c254818902320b6c906861d09de0074002813f0532047c7d280b90242030489d80350066105c1fe81cb0501043644892db0a3600c401681170312046407280e31132021c253920d003a043407b82e700ba47ec49a89c0821b062444c84a70a36224490685f3033d00c607280e31132021c25388910a364b6c935801d00c6207c02a8059006242347c1806d0312046c16d82eb05ce42c41da907c8063226404384a700b249ac40f851b112200c42b180f68063226404384a700aa49ac40f806301c600742b1806d00623df2036c00500d900c600288cd1f0e0e443198f7a805b226404384a71122146c1358031086600b407b80e309320014086413781c600144c7810d9592295c1c886331de903de906801d07f6060c1fe841705ce1ecc07b406d817e02e43fe8495126500b644c80870a0e00c4135811d01ca038c253851b0c3a224c4028891241a00741f984cb0896111c2b3806103760434036860302920a64016816b0562042c09b8aed098a263c1b7413792ca0ee2036c10d05b6047400e8337026e08ac0338279122e01b401682f1146506ee44c861d11224b6c3364061888e263c22a800506de02e476c403184d6038c44c8087094e2244906851b25b60184018811b0306067c28385fc833f146c0cf88cd0f9e3e0c7c691fb0c7207e47c4419f800a41f402e91fb1efa06ec8414183a41a161c1fd4121800a06ea018c26b01ca038c44c8087094e2244906851b003a001416d8031024201748fd8183033e24d47be81bb84ca02fa0cfd09305ce420a0c1c8cd0c023e22090c2db01ca038c00e8005211a0b9c83e8601023e2da485640318a36224490680871132129c030810d05b609ac8fe801d000a12a4283811f02420fec1738031145e265c0f1412181c6132c0028fa5227e02fc31c92f904c2099451e81ed161228dc3b187ee823f001431e88cd03fa157c0fd8edd04b6084c09d823f03061752030c26b023e04840dd80e501c6021c448920d0a3647f41fd83fd083200c449284cb07e61bac29b8899094e146c44888d325b648342f9811b0df21bec04c85e30f3e0e842fe819f1032206c40b862300c220ec258890f23f610dc37184ed0d3e1cdc3ad86c703da311c5dd8405188117f630e84a9027a0a6c2fe45f39122483444c82db05d617cc25485070bfb28c44668a2e84d703940718899010e2244906851b25b6062408d82db04d60bcc17585630be612a42838a3110aa28ba2f9c005211a269c8fd86011381158e071844b0bda158c0ae81af04c208b21dac6470ffd09ae28d889125b6062408d82db01c6021c002826b076a18f40a983b10ffe4b621dac51b11224b6c0c4811b05b6038c44c84a7076a421c79484a9131e44fa1dac0e3076a0fcc26586390be61abc265871b0ec517ce38e87150bfa25942f98557029d1d8e97c80e311321874448920d0d4e255c02f805d23f63df43b1908292af038c83e8a312282272c89e833f247a434238dc0050e3509ae28d889125b6062408d80e51132021c25391fd241a0fec17383fd082e00c43d981e3048e255c135471b8896111c2f6871a84d700141f680e3076a039400e83f30d3226c413549578c6e18e44e88f3323f6090c56c4935800a0fec1738417145a26d41f648558c7a1ffa3fec00512ae24d20fcc0050c02097c16481f910aa085411647cf813219223d9d1fd25b6026404d81170062078a2c3d1fd25b6046401881e481ef0fb40028a2d0ffa02fc05c824308aa24ca043c89125b6146c90680f7010e180c01381170312105c1fe847923f60024005801d0b0e25f4140c47908ca0fcc00283ef07da1f443e787b3017e02e414084c500ce03840ed824313ee282631891028f6700143d982431dae0e4476a47b39f2e0e447d245878012002c0728417003a0a2e23283f3000a0fbc1f687cf04d602fc05c84c5126601f412181db0b0d09ae55682431db103de0048891241a146c8fe92db000a03dc13587b3051628241fd83fd082e00a4013846503c6045c1238189031602fc1f783ed09d611340728ed90c5621147d84a0981ca246c78d428b8f6609ac07b80090002224428d801d142a25f4504833f05160dfc48d8ed68517226430e833f05320ac40ec81db0d3a06240028265017e02dc11e828a9413246c7948a6d1e551ece13580f70016000428d88910f6628544be90db139a437419f869d03120dfc7c88265000a02fc2328493025a43424bed2db241a0fec1738a128f67002c8fe92db241a00144fa83fb07fa00a4013846503c6045c123809d031202fc1fbc0e51f2509ae07b800b1122483428d92db2492001432180e5113a25f413581fd05b6046408d80270312062c1fb87b31f2509ae0058001048e) (q (ReplayFast.packedGroup 6 0x65e28d81968b4b16943fe87ad20fa42c440e908d0522092484d481d8ffa2bc42d247fd8ffa41aa165c50b0596041a3fec5a510ee142c3cf45a5a16220743fe42918522169240ec7b30aca2074846483b8a16042c1f8481da0fa1eb440e81ff132a20a49478b810b4a426c03784eb16b23fe240ed07d0f5a076415888c5108248342d2909b084601bc31d8b168b4b169440cc7bf1151205e41687bf0ed11ff6730906b20fa080c3d690b10ffa42344ca88272472231415d90af0fa2105c342842321351ff6835879f0acb03940cf82cb0a1615922e1c2eb1669168e2e185a28f9f18b400f47ad8f5a1ece857863121550fee90691fd07f62c9c0f247ada1521e86355801e8f3f18d4857442f80a21b7c32f421b859a086a215c42f08551e16226841717051d8e20b81e88ebb1ad423184fd09ee0544437475b85d20b9c824473985ce1c6e94081e48e273e3423890b08e1318cc75246fd8c6a4252371c51d000a483496d91fd07fa119403d46cd8d9a1b4449346e18d0e4b022c2c57308460fb40378529889a13ac21f88b902e113e6061807087130e2455a844889cf0f4c1364451867e0a6219cc4830671103627c85290b0a139c228840c89c718b437286e30dc10e162df85c509c505760ae844a854709dc151838503b51b8e1c282a28d9f13fc07384e2883f13f435584e0873b2a8c34f4133883e0fba070c139002e26e4246839d0266179c2cd898f103a0382293c52f0a4d1a7e31d84230651052e0a58108885710ac0a74677a04e3ebc0c5908a8c132d0c11645ab90b20e7c10340e18c12038449983cb11f5120622c896287d3111c2408448834306841f444cf8b56133a336c61d11fd196628d87a0884b10943e846238e122a422fec6331e9507e62c481f88bf3030c7a745f385e61fd445886fa8917108c1f7848b0261179602a80c30bc917c6285819f01ca0b2c90785658aca041a2f1c38700fe1ce413c45d390d6224c0db45c185d21c3a2cbc5070d11161e28c8724807b0954130803d0d9e08aa2c0c05b1dad157e02f805d1da5036e09d82f9001e036c39e40cd848e21b4066822c8ab70174944455583d20bcc4f486d88a9f062c4f5415585960552296c471018d13be28c868889d313fc1f244dd849a218c3c28494808f011c58244d980fa228a25bc389168512ce196803c8963263c24184b088cf155429943f781a22b1c2498b3904ca0574114831980ce02f2055c0ab049d0276116844b066e159c0a64097812e137408d89eb253e026c4054097812e21c41fe809d0132216a04bd285094e025c0f342b9857205840b485c30eb9049e0d581270486116c4c784b10c89049e259812708ce00c41fb8f0b063240144638639086243e4739800915e50fde26c84eb07e2116425984170356049c23386390c7a10b40a783f720021b0427484b711524a3c38743f78c0621b491c929f0a361a042b3844b092213bc4fa89bf05e61b641fb44ef89521e8a26cc4b3082e049c233803109b213bc38f84b689df14643d644d99e16401431c843100ae1e547398009105912ce093846700620fbc27584b309b213bc18c863921f213b480244ef8a5a13bc31b852d0a3203e423c863d21ad14b631b86392236256425b44ef8a3203e423c84ed0c6e4032276c18b126d13667cd86310fa23e7a259c3ef09d612cc26c812707de13ac27484ed0922226a276c44b0ace272426a44e985ce0ba425b44d98c7a435431887d121b112ce25980e50c7a433225bc639202112ce09380310c72231c4df80050a321a2407c8615250a119403d86c0824f039c09384b2896349a4121898f096e156c19cc491029d049e09380e70c7a434a18cc63d219d049e018812701ce43c2093c12706320ba40f3824701ce18dc885870f045a4a3c19b879d0a4212c414f4127824e0c6631c84d8824f119c31b8827247229ac19f8829251e1e7414f812708ca442c37e911c824f209c91c8a6b06720ba414b88d7105215f494781e9097e148414f854f06321bec37c811b0cee04f448686c7004e049a233c4e901ce119a274c03101c641a431c863d20ea419428c868909a24a144a083c385d20f0c53544678c5a00c43fd90f120da495c3f7863d01d214dc885890b21a6438c184852105e60f8c88886ed0eee11945f1846708951366073910e8967039487144b18cee181a19ac33501f6119419b86e689530b9c17590da835b282c0d6449580b625a2213c00b001a389220ccf7d00be3e92193c331064d104e2ba857722e510162be83a08773147439343b581ce28aa1d7c18b0aa50eb654a88fe87431474175811a84df0bec137410b820e042c071827881ff03fc1668f4907dd0a3632f828d0cb10cd622588cd02ba03ea194cac10cb10c961ec83d1048a202411542f18ba604220fcc581029d065639581f90e320ebc0ca42c580ba093425941af875a06ba160c0e302fa0b040b185f70a450b060718886855717041e7427380b609ca145c59912f50a06004852c84d708ec1604133891a04ca0bcc01702f1096611c8328828f017c0a3425380be109a0aac50b02a9090607282aa842b038c27441fd8b2e0cd20fdc0e9134907e63538712837703a426c41b584a62d520cfc2cb036905fe31e82588293190c0fc4137864a085208fc0e5058904362df841281ef17e453840c18642283a043c72b0d4e) (ReplayFast.packedGroup 6 0xe02474c6331f6922ae3198f58914718cc797475d88aa17142ca875c911b0034437c6331dbd21562758876907724343fa917a90271464172439b873612241f4840f0735125e3198e2a891b015c456440f8c42122c1ce43e989020fa20e2c05b092d04c60378987026103864dc858f091a2b5c00b80e1038a103a25dc45b131e11242c784ba8a87116c2a1439b87364bcc3fec6350c6646a21cdc7fd073600342b847cf8c7218dc8d8439b873618dc3e74543929a150a1cdc7fd0736015c2b8c6331e750e6e3fe866f0c5a18e41cd863322c222b481d45438892150c1f6858f0ae1200631a8ea88fff039429247fd8c6a18cc40391a88c8b090c22d8645131d1f6e7d78e9300b60c823e7c633234d1f2631991608eff18cc7e04677a2ce19dc45590268ce3036c17c87ea89131224332c58f089516ae3198fd287370d6c332847b096e0e6a2d1d2890b8114d6319919c883f16ac20f452b81ce0dca28fc6351fad0d9e31a91788643080c3fc8a7c855f18cc8ba427ba48a1f12138c2650451089e02c800d120d084617987f5104e081e316926b0fb5056e513887f0e99011e023862d038218f431c86370c7608440ad87fd0382011c316863d0c7218dc31d821102b6089c42c86370c76081a113c63910b218ec11387cb0c6e070431990bb0c6642cc28c91fb10e24a143e1850b10ee3994848823f84062652113c63b0c6e18e43e58633217642fc0e0847b044e091c43892850fea3ff20add06520ea41b4834907102b614648fd886d247249ac46b823f20ce0ba43bf8a6a847f0a3c1ad82af11d20bcc3914213849a1f22108c7cf008d056e83b907520da41a44589070808f011c3388855038208444a2815b06420afc10988a3038218d47ff90b70a6a19647c54213a0ee41b47f890690e763dea0adc67104222154023894500d6070411f815b042609c20add07720da056c7f8423f847e021c3e1423fa0ee41b42d190688423011c338890b1245056e446907080c31a9c0304047808e0a3c3388855038201ac400815b047e084428f827b04be291c116833706c20e8c1d481f70d2619541f784eb06ce3fdc4c5909c84f709c4319827b08e2430406390b50dda3fea28fc1c1214a432c85c8e6b0ae6002c29543678c663e1c860852d21650bf602e84710f0109ee7c78f8911623e12138ce5f2142147c7c0800b147d08fe11f815b1002070431a863304e213f47c383e5213d09c685184e91f1508fe0ad8801038241a42748f7a840f18cc86090bb216622c484f415b90aa011c147868a808f2154338894500d60704023815b20ce426484b908b1efe14b402e820682b7215433881c102b6084411f8270844f11bc11391fa84e318d48638a4511f642da11fc6ad24ae1f2c109c6330425089e14f85191ff5084e48790b2842341dc83a90691ef614b4836415b8ce209ec491404790aa19c44a2806b03820d9c3ff825d0642084c108815b04e2011c84c90972116424c458908e808f097400a82fd02761cf41a48227047e011c03383ec84e321bc00a899a82b741dc83a906720e241a417e88b1027641b41a4827102b6089a338c855159619c441d8855109e204c0e048238a320e4a409d2f300d62b7c31a90c7216e428c7c58e690a32002c1c9439b82261d3c088839a8ce3215456592f310aa19c4251c0190666208c40984bd0bde0db425140618e5601823c0c50b0fa20fc420b844d0f01258e23780f909d60fd2103d08f21163fd472e852100161bf410384170ed123ee03588fa92af1db4340427b89fa09ea49ac51d149523ee31a90a31cd2146400588169003251442a473b8a36100a389c573120d168e19088fb20e114ae0e08f8d0e262002272c22f0f050c768fe920d0f0e07940f182db048e0c7439d8698878b0cdc1e2447d8d6213fc23e84e505e214ac2d1452990ee14a4257486f8c66424242ac86f10aa05dc3e140879022142c0438971153921be42a82bf10dd24ce226881092471f0c4374917802e114a487d0c121762b347fe490b89fa021c54e897107e123ee5668ff08ee3129c3b848c78c3a12aa2b5c5670ad5012e110804a87f70b6c1fd48878f6a298242ac8550ffa419242ac85510b241d242ac855110e231c47d87c3038222e448585730fa2105c319909f0a322fa4454490ba14e242c16e8e6c921742641018685082e1f4247dc8870f86234e3e884310ac9231e44387c30f4206fa451c6352145221e42a888720ee07042b9886f1146419c45c90690a5a31644588f7b066e2ce483848b988461f42437c86f20e50cce046925f131a0cca458c46f018d228e83b81c11162228c83448b18a5a17c47bd48a384921592446cacd20d1221e83788870c6241ca443c7a120d921be318906e90b720a43fa48598c6642fa42ac83b25e61f0a1eec51907b91f0e31a87c28f77080c00580590f7626520dfc633216504ce09981be907741bc38cc6310e3120960e587a884f72d3c4f3827a903b016494447fd8c6642023d9c88d10491e9615d88c88e334bcc839464789d61e9443641c183821eca221c2d7255a1f447a4883a854313ac3d241c18542248c22140618c8e1c64030896508ce07023cfc9af10d9169625784310c72278c32e404985ae4ab43e8804910750a862d2879f0f660b5c285897884831acc15082408f5b146c17388c88f3f41ac2d282bf0f3d)))) (q (q (ReplayFast.packedGroup 6 0x66400580b5095a13845368541049201bc3208ec91d3613ac72985df14c5150675384310fa2150431891ae8a833afc12491a689c32e6c43e91fd039a2572256c00b0c660c168c982491d5d06660cc85ab14da0c12188c63924dd0c1629284e1016a06641828a530622294c405923924ae1aa431991d922ea11fc8ed4311894247f41c98737062216dc126897086230e4c01585410942492425388c3110a11c48f0824d0ee21c0c052867f095a15a418845b787e616dc0f3431d849a11c490691fd0f6a1c943799250860b294c34a91691016128491c91fd078646fc35786390c6a46f433e91bb060a24b418e472b8c722bf234ac63511a646f20ccc4e1033202d440d805f094e221444c869514f211bc31a86330e4e3f7c7ee850d15d11a5640d805f0aea204c1fdc6331fc1066605a84e1105e14940cc83fb027e15be31a9046860b105c49d876908ca143434a865106090fee319916a8333016c25086a9033218e4395867d0f961e1c18287150a1a0fea0ccc7370ade49d40cc48878786215a0ccd1cd22da378c0cc467d8c721b0c460805b094211e41268a5f0fda24e416d850d0d3619f438e46db903245c22b7c50710e211e436d85ff2091066636188d9108e20a402d8519102615bc0cc482f8aea20ba3f7c479049a221a270c7ef09c216aa3f7c0b509c214944ad87ef0c82243e319890e8fdf457c31a855b234220a442386a907861fbc8d1495ba322190431a91bc921f18d48ec44e189c21dfc32088598c6618d47ef44e180b6129c44280b509c221645cd85250c8218cc9448847105218d48c091e7078627348f64859816a1904421c6330c6a4712270c05b2512138441cc65309d60fc4200c44d08011386423882909c2457453683c32331206e3198fc88f9718cc8e1475d8c663aba332c6351f9917f632984eb00dd165631a916e847f45948da823f1d5113865cb919509c2297a100c44f080106661748a55132a29ac46286fb04020662270c2db005d05ee3208f4481c31ad42ca89db08961d7422c84e102f60fba05ac0b501c2150e35a848906e514f62168242897749d4241d10d081f18c488440e181c2150c32280e08327003c1fb40e181c202d478784831f32064c00486651ced064e05a80e1091a41b42078f0f00ae168c0c9448381c202d4246906d081e0fa453690f1221e17f4804419394da443a05ac0b50326116c468407f8b36234436a807f091906fe5368f508327123405ac19301c214ac0df407f86be253c4d680b500fe059220ec8d1108601fc4d640e189760382202c41d0a7a206a070c48d080a120c3ff80e120cd1a9628d866b85ce1a243878615250a4a3c35240e1880a120c07085c114da41d2070c483080a19ac070848d20d119ae246840509061ffc7bd90691dea419c02a866b0012092472c466b915a3fc2241c7cb0cd6234436a84910902120c1ed87208ccb21dc25785c50a0a0ce433284808f9720e43e5840514da18cc84885c1217d20e633584050be21f0a3e5c66b01c210143e5466b891a19aa3dfc2e70a361dba335c8390cd610143df85c114da3c1241cc48d107219ac20285c114da216241cc48d001a19ac20287ff1efe01542538a6d09de425a335c66b080a12340988efb1f02003402a85a30c6a429415f90a28cd719ac246c8d108b2166c4a789ad0fa61232335c1310cd51efe3ff8ef88cd710143ff908a896f0b9c52e448d896e19aa202c4cb080a150c53684cb081e12340c985c107e6404498888650f5e4a3c22a895a891b132c2028193091a038478580091ce643cc907863121ee1a5e09392f2891b1014207819301c23c2c24690048cdf20e47cd4405880a103c33781931ed20b9c28d8689250a18744c1466f94da101420781930cdd15562aa87bf09d919be34b85c120211826116822b04fa09b41e386088b83106c2e04405881e19140c989970cde26344cd818b121e10142e0466f83262694173866f049a3e5476a8009049238c24d2c19313370fa4802466f8cde0774923889f066e182411683c709cd265e0c9897b115a064c4bd85a314da40424c6cf9509163e72487c90f0d5e2634245911a931b43e44e690f492f7015c02d8ed4921f03bc487440f832625ec3ff90e3081e116c4c7844908ca159c4fe9002881f064c3ff90e312f6103c0c990e51e12064c4c686a90c6243a24c6c193131a39c4244920e92b719243018465082e112c4ad83ee931b064c02b8009094e13bc4c5ca6d21d5106e5c0928f0a32106a4bec0091e2d25ee207819312f6104486f497b832649bc0938524921f29b487c440f8c8a103a485ca6d2235103e20781930ffe438c7c98f0900b629b487584ef094e0024738887709d613b48014489824e18ba207c1930ffe437c1f4c489081e0fa2455d0f70fd318c487945fd85ce17042be86d8899b413c15f90508327064c2a1864503250e6e30e81e503920a5a0a5c4eb099a052a0c9c193073614ac2fe439b83260e6c3f4894d14da22aa3f4c7ff1145064e1cd8057121600343f487ff055e18d42d1819314da478a485c39b00ae0034253890a8fd31fa448749718c66475a4b4cf33057e3cc24b2c0e5241d25362e08923a51e2e0440c490f8b2a1ad44ed875d0619242e2778635001a29b40c988fb8c6647b20c9c50b10221f4439084170326271449d46978a36062c34b48199032) (q (ReplayFast.packedGroup 6 0x38dc7e68fcf040609ea0bdc5ab08e20ba40f3831b10520624441835f0fba05a204bc0b5003a011c097817b012e0a3c0ce82e300ba156c1c988290a1a2424536894f048e20ec82842e3816a007402381dd14da0ebc8df419d85d206742ad842e833b0ba430482e91052209c38692390f8a0a5c15887bd1e820c148de40978cfa025c357805d08e200ac2ad8393094220a42878515249216ac2a881e7014a028c171819d096a1012357ca6d10ad19f6491867785d210be414860882f705ec09780b5003a011c2ad88290cee19f4124863b0c6a10bc97c92f31d9919f602e84a7110a156c4148635085e29b475591b5095e4bcc22684f70f9d0c16285899e82f702d400e8047025e0c1402a817b0f7a09f47a0417b816a05ec206863b25f24bcc4af417b8cee20a44138b812472231423f8a6b05620cdc33e815702f519f60ab8f36860b4a244148633085e0c1233bc2e90c13079c2d5c247129d166697c8fd88967190477043b18ece1f8c0ab85670762135425984eb0bb9055e4cf81570ecd13760c488ce85170a2c484409785ce025a217c2030dae253a1d7c59924b60c4213ec35f129e1d9c3f185930a8904be09783af04f90dd63198374875f18cc93a837484fb02d400e804703ba0d7c4a789ad0c1209f413683b10fc50e6e3198e9886eb18d48c0431d8c6a3ee2188c35f129e2bac4d6418d8c6618d48f3412f816a00741a98046812f146c04b411f904e48e40e78296803b047c073811f016a0074097818d062216ac18e856506ea0b9c3d88891113247f41cd437594da3dda18ec57500be0dd41d7831d172e27347dd43afa43a146c53689ee86eb15d402f8519243a0c7493a8b970f590c760728fb68623063409785ab00be129c4428575102618cc1028fdd24ea27342d0420588de29e20c6c12f1f8e06340058a2f1c6e21dc7b784eb16ba21920c6c18d1f6204fc7b741ad89a223120c6cf6f0e8606341888fce831b29bc42d412f800a016c07283af001604bc23886f3031a06b40c584dd05ce1e1c18d8247040a49d431b89cd1d7a10c4217822d04420d5c125420594da47820d6c1ad143e49d43a741ad863a29b450d418d8de611c43af818b057629b48bd412f875e002c0728005025e45a4756843110ee41043e880f305ce46f402884ab03fe0632097c3af001603941f9812f03ba0dd410292750c6e273433b818b0a360b9c29b83090a062b4412381ac8cef411c82484d108fd1556319904286eb3a541ba896710ee27340c584eb126e45c21d7c3af00b613b625384e1910a21c40de43af80b64a24423882901ca0ebc8b483c3237e1abc33e89cd23750ebe02d9289108e20a425380e514da221c44c88710db50dd64f0883112ce11e43b4401d823e02d41ba801d09c200c400583ae89c300c441c8fbe875f3efc2b48e34803b047c05a837509da0ebc018801c8803129c4428a78803b017c00584a125b61fe400e840110721f2a200c12f22be1ed44e68676875f13b408f80b506ea00c420087db075e155475143af8aea13842b48ea7139a3aac1d78e4a8fb73a4c2b4915e880300c402f84a7110a156c20087cb1736194c27588771d4e49d440047cb908e20a453683c3234513de239834488033a4c8af8401095d13b6072811e86eb00141ba84531f790dd602d84ed003a00c41ba44ed800a114c8c88ea1206e21dc27584ed081b29b48cc427b85d209ec4ca43759d420c8431a919524ea465a099c63b0d6a0dd4211813309fa13dc199840d098621723dac7db22c51e96942861d0785150625091fd05d220944ca431d88e20ba402d824d248e0c6c18e814110fa1c0a26ec47309b912b62b3803e8577148417989ea83330f4c43a85c8823f1ef415d85ab0576066400580b5023e12b471b85411c6a15945368e408acb14640e48726895b047c15d80b5095a15a47b7851b05ce10c443b87d109d61e947e6411f85760664005811f1c6615944f9411f857610c43e8811f0f5b3ee43188fb4823f2e5c08f419f833e1f4432692f2895b15a415d80b504923ef215dc199001612b415d86b78c663ada15dc6b7095a02d42aa843114da1f4415d87ad0c6a478a3d6c4710e9e1e1e0c586f08e9f18d482742bba37a46fc15d82e9052e410442092db0db1155631a85548d6f12b40cc800b0d6e149474b46b7895a10c43e886b7172e0d9a35bc4310fa20d9c08fc877095e171421887d114da1adc1ad802f023e0f3c4394555849210c43e891a0895b066425685550de711c42ba84e12402196437989cd24ea418431890568de711c42ba920114da41722aac0b503321554005875c8aab066425680b50aaa1bcc3a7925710ee49d435784eb23a2412415d87ac8e9f0664256874f0aa91bce05a8205840a1bcc0c5851b05ce140c08d824725b608b442088dc8de729b482442058016146417481c9040a134c42a8eb08aab02d42aa85250de5155605a84ad0f0e2e5c2aa90288f0f0fcc292916d157240a43b4c24d092a219c324474f8a32072442a84d28de729b48b845b78c6a3aca256c4ad0a8212b42db81988d2b095c2efc7eb027516de00587090ad312bc48a88768393226430e889123fa26540e488c485571e1c357848705561d3a2a0c85d122a01ba256c4ad0332002c05a92570d5e1504124806f1d6a13ac2768e4c8a833a848cc887709d613b481b44ad8a4a) (ReplayFast.packedGroup 6 0x2c01885691c9502e604a807b00fa03b405c817b0e9902e605c80ed012a29b403d807d003a02d417381bf008e0d7c4a78b39048e079c414928f02b6189a0dfc05f115905ee536805f09424a248fe88470786286a05cc0ed012a01ec03e80b502f6038c023805f006229b44eb86352512150410187cb1d5602e48da417b80622402076c095016a075441c807c817313f443b407b812a039c05c807b055d035623787808173039404a408f88de24c43b683f880f701f404a801d016a29b406a80b900f6146c076804701d20d7c4a78b39048e05ec43b84eb01f2023c23789c681db29b42ba81bf0c6e099459c862f0e921a6423289fc80f702e404a807d003a01ec01888be80f729b4018807a817302e406ac09514da01f400e80b524ea035407681d5037f146c2ba805f243a27440d8c6e311221ec2076c0d5012a19049798a6d00fa007405a807b008e2b741af81b1129d01ee002807b0b71035604a864114da01f457280d50c6623aa06ad2750aea27bc4ea846f240102e604a86350d1d01ee28e87270f22224423292db23fa01ea03ec095003a02d406a8a6d01da257c00282e9006212e4387889f251e15f42b78521053e07a408d8465082e06241f683ef017213142e2807d08c503b604a80b501aa06fc31a916f01da46f20dfca6d12be00c40df85190c6a45bc937835b08f6072482341bfa2ba40dc937835b08f606c628e81c881ab025405a81bf14da035407391be81ab084405a81bf01aa1aa4174870f251e077c27e833b07de0c3421481b0842302d404a8641037e039c8c841bf81aa025405a81bf25e629b442b81ad835a2adc15884eb0dca19341f741d581c6011a0dfc0310265035605a8095106202d40df92f30c66035428c916b06b611ec1238211208507261238210837f025405a803101ca457204ac01d012a0d7c4a7828b1672091c0ea920f039208fc13d800714da02bc3f181bf05c6080c00581e30c6a20a440e8f4e85c73ae475e8e4f08de0b8a0dfc635037e154402c8f6301663d7213dc23f0392007404a920f03aa253c1af8917000e29b405787e30c6a1c248da87bb1e7908fe0e4801d012a07544a7824705160d7c1a980b5047e001c53680af0eb605a40f385671052209c9478b81247209ec8de84ab208109ee26b82971032146c2d6423f803a02d448b813283ab02544a7801d06be2ce41a980b50392075400380af0fc605a42b385950c6a461c798846f044d075600e809503920d4c48b8764839302544d6894f003a0d7c0038811015e178c0b041bf9d9a3b1c059c46f016505ee31a8e9d230e4634101846f07b9055e28d8816812b007404a81570f7a002c90786b682af1ef400e920f0a4a025405a804714da077c02f92891052211c0ab863507863af4266820313ad055e74b917b2056080c49241338c66464a06aca6d238d025e31a8e54812b02d4023801d012e0254000800b01aa15d409985650ad229b472b851b1252487419b8b391d9104ce48b800b0ad2392c13d812983920ee206ac095012e02d400e800b01aa483c5368eb51c9a072417485190702191c40c404b801e012a04ac097016a011c09481330aea017c04a84a710262214319820502ae273431a91ec82af29b431a91f2812b007402f828f0ca6063c94484eb0a1a20a443b80950c6a29b411f4133a4ea02d402381290aea017c09984a710262214319820516fe47a2099c0b5008e04a404b805f251220a4423864114da0f0c31991aa8253025c05a8047025204fc2aa4129803a02d490f840d15e640da06ad21f241e3a8204bc4cb016a011c00e81dd012e0004005852501aa15d448b920f14da1f6c72483090a6e3a7c28d82f3243a2f6c74d8b390e96495a06ad20f1d29025e05a8047003a035402f85750a4a487c0998a6d012d03562929029241e29b474a9171040629bc414892480970d3c06a86710252012a099c81314da2abc8194097a04e19a48b3401d816a007402380e3016a0074023827d012d04be3198e3a812f04bc4468096825f025c09780b5003a011c0998157001a000413e81d5051605ec0df42e38a4225aa0eac28b1e81055e13e800d02ae11c40ea894f14da091c3df8ef083ab17fc947867682af003439b8cb9196a253c53682471e8e0724174851901660e0426b81d508da11dc2a384ce8267055c09942c18f7a3a8a099c0970016003405a801d008e0b04171813304fa38a2171c28b1d450b0604b800d016a0074023824904fa06763de8f3882af025c005800d016a00740238157033a09ec31d827d25f238ba13dca6d1d550676124827d14da3cfa0abc12f012e002c00680b5003a011c0e48157033a01bc27584d309aa2d642868567058238820cece2706be253c1d889ac82af21dc12484eb16b209f4774409782ae025c09780b5003a011c0ce863305163f4a0cec0b5003a011c0ce827b0c6629b47f0427b85d214642a08633040e080c0e58e3b10aa2322103c1e50e3620a421b880c833b0d7c4a78a6d048e3f3c174851903ce18d44138fcd040e4bca0abc097025e02d400e804702ae067409982490c7638e497982031fae09ec2cc419d85163efa0abc0b5025e025c0ce801d008e055c171863b25f24bcc2d042e394da3f120abc54100b216ac17481e7248e20a44138337170248e423f88c50562055c2598eda833b3ef4124864114da))) (q (ReplayFast.packedGroup 6 0x256427592691e2e1b6c2bd46d78a361a2430e861511fe106c1d0833711b20624116822b107e41dc24c81ef16851a2e14786258c7a1a2a264c4c90c4a1b5c3af80470eb640223afc625201240444a782470167400405990068daf132480486250dae011c3add01115c6401a3a7c46f02511b5e312835f01f640243a7800120221b5c803474fa022401c4118f688c4b17044c88625000e005480490111c8a3da428c805b0e0200243228ee48e9b091c11782288c4b3fc420ec41d09191326264871a8abf189437144c989921704003801520124044809855f1ed11d2e28c8689094e015c78c87498aee0cfc55444c989921c6a3a1c8490b8f13ac1f244c98b8e3fc426485c18b824022264c99112ee391400484c91dc9171e2e3871ba012404480988b1200d1b8e3718f968b8f402438d8ff10b8e170239ccf9100aa3c1a2e3c9910b8e3da42648ad28b8340442e0900086534adc31e83290d751cce223844b0b22120238dc4a70d121464808440d8a421032109c33f0299078652a81e104251c167b48fa31f261bb47d043c18a420f02052c91101491c0623c87ec89f7146427d46598aea196206ec51b0ae6255c06e46f3801220e2372c05f0ced1b8e4588fa28dc31e0424146db92fa39fa36bc51912c51abe31d90028d1f020405381d48cfb129c4388885011d19de27f83f10f0a0fba16cc27b065a0b62048c009012119c62b480468c9b003c127463b8a36258a313c631082e1f4488146098bf64924435887d0379181e12381528bc315cc37045dd8d0e22022e5d23908a1171e00a824e81db146c07645b98672112a15ec2bd0b8d16b628c88168b57146449083fc880f002420345a18a32101a193c4ff0422039c0fe863d00d606e419d9269085220ac0fc85cf064d166627592688af711e402a8834865318842168733065115be28c80928acb43a431890e48abf11e494c45478c62435229ec55f22290e2e430900a8157116c4dd853d0486132405584290a8e0e2a2afc631223d15561219269082e244a2a8c631057e44622a3c4911339147e78886311e2913ee23c824d0781084e23c82128993116c0be92af09f613241f641fb85b607ea28ac50b24d1143e223882b0c521202273c2f30db1133623c805b127510f6889863122310fee22d922e839f1f3486a4019839e006425a843d001604d402e8453002e0fea09ac4a71132221442e806f089a13ac09a443d8062092421e805d243e390221ec01d0492161476841cf8032007425a81cf087a080c4ca88291702114c00b806f09d62d640b88f78887b00640e7824908a6005c09741cf80ba073a00cc01904922514747800b096a114c00b885d00de3eb422684eb09cd04d626981350879006626684530032005c00584b500de13ac42e844d0846139c31a87d11f55139e02e84a7105a2214286834508ca148a266c4b50492114c00c8e47051e108c03787d109d6178453144b99132292a25ac94706da01bc285848286db108c1b68947097205e492b84b5099a034c28f44cd803a0a3c26644b589720db44a3805d096a002c101863509ce034c4eb904e89cf495c211836d003a0a3c4a384cd8fa21aea25ac05d049212d225cc4b9128e00c43198007002e3f4a25cc94706da092402e84b504061fe431a83211052477c4ca82bf23c112d64a381cf1d7a0afc52741cf839e15021b6c947084612d41b686350fa2451a25ac947096a222422944a38c762b7c5658641094512d64a38945228a11cc25a805d0846002c25388850ed60d1225ac249128e251474344b38c66450a255c0590502137448342a185d6147440582a11059129652a857b09ed11fe17c822c88fb11cc424447b947222dc3d444778c6644e2236ca3513da406a1d7c05f05d60eba21bd0cd085f18cc895441985ce227a206c7770c0d1016318901c874b08a411583a509ce2022193c3271ac50d6e1ad893e880300241c4413588ca04d21eec2930cb50f3687090d110c644021e1c3c30016003470f43c39c62002476a43b99c8e002477343b19cb6002477b41cf85d207340e7888b13290ebe0c5833f0af21c021cec23d0e090e264eb81ff03b20ac44504381859a0762199c0591da90cae239824d0f662952178c43305e10c6e17589bc861b18c48104305872e0a32178c05d08310b8e073847c832b18e40ca427d81c609f213bc27707110b7e33383ec85a318841ce42c18bde1292151c33106550a2e31d833284f7038c2ee41a188aa068211fc5cb0545012602488ee842311643f841df80b2157a0eac0e30fc500760e3801c839345bc3539170837f039c178419d8846250c42e417b83760f341d589488253017c200411f9cee002478740ed87ea13ac30540b981ce483a04ac2d1008501f628d82e708de47ec39c886d039621e203dc51d124a0b7c393404b86be011a00ec01d012a01f403d80b90002003400580ed0252038c08f8a6d01ce05ec025863704ca2ce492b87490d321194432928f0c660a7c8ed404b9d72012c7a6417b90ca056e9478883011d04a63198796823f038c01882c100960672076c07b00fa025405a80ed023e21945c087b103a9047e076807b01720254536807d016a075400585650ad2395a076c07b017201f404a80b501da0b9c0948047129e091c08f81e68253002c53680310ad204a475540ed817201f404a80b503aa) (q (ReplayFast.packedGroup 6 0x1fd433c830f18a6198c86a4243a1da43340fac2f30add07c605d81f1132225dc3ad41f1932202ec28d849903e2146c24c841b11b218f43508a750dc619bc30586f90d8a18c437a911683e326447388f09080e01544bb8f92817702ec0d7c2bf0c7205ee9598564817702ec0bd90eb222a18c4469911e835b01e424c926b103e3c5a0bdc5192026400c80587770aee18c4407900f066e1ab4156415b9d023c6402b840682b30f4c5a1413d92922d0c58d40cfa1da445c0bd86310d5a448205dd00320163fc40bd86ad10c102de356817a8167146c36b4027804e02dc05d80b321fa29b40f887fb00be443c06790d305d2056c38740cfa21218c431e92f3221902ce05d80b30ba6146c3d7840b04ea1134067846f040a10e4023856706be253c123867f024f1dd44c086a90ea902ce05980cf021f11bc2ba820510fa2204906926b09aa13ac1f7841707f1033e87f8a6d220a18c488192f30c7a06b486840b3808e402c4a7824714da404405986310c7a4bcc80740bb8176033c88890fd08de038c0238b5324420cfc02f89ab120e220496392391179033e05d85d30816038c0238b53040a1a0431390fe8177402c09e871a816f009c05b8a6d016e133c05d80cf016e122435386e30581033e05b84cf016e16cc05d851b04aa1a24942861d019e43541738982819f146c34492850dd618c4244897f05ce10640f281ff0b4902ee30180b7819e02d405b807f05be116c24680bb021e1e7205dc0cf016e01fc16f845b091a049c05d415185d61b62093c51b0d12187430a8a490a7a0bac1d0866f052e2d343688958817701fc16f84591492049c2408f690b1e11e40a88981066e14f428c84c9201d01fe258807e816f02d486a86970f9901fe03f800504ba03ec11489d3148e02dc05d8357048a124413f81af03e9033e0ac80cf0486443c888891f1f31090e16f845b0a361a2430e824309520f4c14d83370551090e16f845b051e049c035875b04861c14376878712a1033e1f981590a6e0a3c258814109521d7c14783090952146c34492850c3a0a6c19b822d048e09840f3830f21b6033c86e41598f3a05642e0428d874a2d0c133c245045a0f2c1b0415982b20b7c22d828f065201ac121901311ca4a64808424388ca11e43998fa107861d2c7bd41278e4210b4093855d0519056614784b10b820506002825d01f6274c05b83df02b20e9c30b402784ce0f340138f9921fa017423c86e121f9009e13383cd0282009c7cc847908d60f4c86982e7049a10644e1870b066e105c1168243168511ae5478482879b099c0a08027051e11ac15c864913fa21b4438856724d64a1439f8acb0622011c3d883cd1f2d1cfe15c864910e24a143988f97079a1cc454792a88e632b3431d805d1f451c660048f0c88d729b423582c18c1613ac15f88770dc627f42b3866f0892116422582c10fee182c28d86450d8e054437c863109921b2c88b873f18a51be678a8e7d001215ea371c4790cdd099e0a0802714da133c90782550df227f457a8b530c9221b491c89fd0ace146c04582670dc62b342b690dd05ce27ac14d8919052d1b8e73a86e321a11be6237920f1cea1b8c4bb90d08dc7146c17381831082224414b8ac505621b4427589792205099e12e8267069a2d6c0b3425584aa119424889fd0ace112424086c7885a1b1a12ac5b3051e263c223844b08aa159c1b78681082e1b8c1928b470bda02f412a828304461bbe31c865c8dc7111c39986c78c721cc4146468b8ae61532301c13d201516ae23786310f02403a2a6c0590012241a26ec6190c2216720a0c02714da0502267c2bf090505060a0802687a70f1c1e9826d148d132634480f90c3a1b4414c447580aa0242235c4791f3618c415f8f9e8283402c3188087201d04f631882bf201d009e2648027027a05040f8c737221e43f4175852108de21fc4c289eb0dce21ac4368337081648e446b82970df61b1c1b287750efa443435487550ace488438181d08283146c0a0910508de18ec3c889fd00ba011c2b38fa106be1bbc4a741418a361cdc17581f108de11d423582b91ada35a490789771cea43443d2818310e2226446d88410c0616ac56284d70df223fc2a685030282133a0f8c9fd0de21b9c0a0833703e2011a15cc46f08f23e5a0f8c9fd09ba1bc209ec13d2222443c87e846f0dd904f61f98537051e146c0f582eb027a0c240f88b5303da2f6a0f8c28f061207ac28d81f1220e437423789fd057627fc37341f185d60fcc29b8777081a2f8c19b82b883d7448c5669104827b04f44bb86e2827b11e4376910700ba18ea013c4c90d1602d420e8027021f443c869906d066a3e6423c8786804f107405a851b0d12185430e810f0952436c832811b02320a6c36c87a3027a3e443408669241e009c737410f8a361a2420e8991021e41d473f8007002a3e8423c868d018a141a087c9910a361a2430e861507e614dc17583a111fe0cd408c8189066e04741168719000e1b643d1813d03d607c471886810cd200a40874719883a001c83781f30e311a2e34584c88daf20fc20d88d88d171a2c25486d70ebf444488790d30a42024c3d288da8daf12a428d8689250a187414d8337045a091c0f390dd21b60eec36b468b8d16444488786ed066a11e47cc468b9322146c34486150d161d6c17586d707761b647d1475b9f42) (ReplayFast.packedGroup 6 0x16e20f3c5190e45074647885a68377002c41c41af92ee039431240f581ea13d20d6c6350c6647ba013c02721e1068631991ac832b104c409917082bb11bc41a415987ba19720a9c6350c664152049c2f30a3a01e4447809282830fa4251412b8d8a1bda08cc0550b4503ee15f90f881231124225844d08b6119478580550f061d3404840cd804e1f7c00a40bb89fe0b6491d4015804e039c00a8027088a10f2054c0270a860054013809d087902061e9828c80d302a4040402f8a4220fa00ac0270f7a00bc0138015000219da00ac027100600540668027013a07f42b2809d0dc601a4833907720ea1bb47f84069813a35bc19f838b081a14f2017c02f0f7a009a017c02f1006009a017c0690866009c01780bb01d619f402e84450cdd03de02e833281771b94023402f88de009c31280bb08de1e841c584a901ee00bc290853c8177433487690eb0176400a07bd0dd0dda436a034c027100601a2067c4ff000e08442e782690b12263c2874069802a01a4066d0e1220e441415c86ed200d01a601381fd013a01a42b2409d89fa1aac20f821107de06843178589029e1584271406980d21b8c29e86ed071501a6891907720263e8c290831a802b009c00a806921fe009c31887a1220501a603490ed21d61ddc80180bb0a4217cc2328247131e08b44e9815d017901a607383f3013a44543188069223d02761f982e90f4a236c0348d6f012614841c5406989fa1aac1a58b2d042218bc2c485390aae138a00ac0150c4a433200ac02700d2434400a837080d3189486e90db00d2419419f840d200101a6177900108ca1bb2030c27d008d013e4bd861f1de900be23791fb019a1dba013c02f01ca00bc013910b21ce0184880900d0a36013c7ce84710806447448587871295013e01390e7201a0184880910b005e01a486b82e7013a446c536851b2202447406e8573149601641038681005a3c4c0ff8417009e39ea04ec1b1129501a6013910b21ce403428d8061005e027456580691295027680690e722360bac268829b066e03ea034d1010e4e224c205857500be4474220869d08ca06244664061805e009c885900d00d2435c0308f9d01ee045c0c5894a80d3146c05a82e7223a0eec4a5402f804e442c034809d2202403428d80cf1f3a11c402e812d223a00bc1a982db0a9e41c2067c525241e447473d80cf2236154488940cf8a36292c44892db018e119406790d705e6060a067c01504ba23340a981890d0502760348027221602747ce900d0a36033c86b8645150e1a2488d8615250a139c0ac9070819f444c31891190d5a4ada04ec027221601a480680cf0a36435c54386892236444c30a84bf0c620474165911880d3009c88590e700d24404806851b013a3e742388403223a04ac88d8acb21ae0b9c08c8724825711c428d82eb0b0e0466323860a813b403428d90e70116483c73d897721ae0b9c0c1884111220a6c14b87b11496135c1b29071223a15b40e8894f048e140a034c0272216439c0348f9d201a146c04e866b21ad045e27786150741027604e80f7a2362a3c21e409d8a360bac20d84ef2226211c30a8631052e046488c82b1023a142c083407f8f06113416f4069804e439c885920f201a018486b894d223602d412a4061a01a0cd42d9911a804f009c03080e521c601a4870846f0d821924435840b040a2502034d0e3000a1b0428d807f1f260b7c23c845908b611543248f09004a21ac436857b0bf6201494f926b00122504738818b0d1a125403c812b13d6045c034824721da053c08e8229013a178c2f785f712d901fe03f84b121ca43b40a090cd01ee18c424490eb0d4e43a203fc0b500fe433207bc2f3083623642b74061804e018407b852521c503de01380610a4a009c03080f721c206547c9805d0d5d065603080f721c211bc80186af0c92017c4388047250a253c4bb8247219a1fd44c540f7816a10748669067132239c4801851b01ee3e4c23c868d00b62dea07bc0b512ee433205dc52105e61e7c14f406180c2438c05d80f71f3206548698989150e443a0cacb5100ca3e6423c911107e6443c29b830f0a421ddc1e08247045a2524476906d03162c2a07bc06121c617c424140cf8c7a1a8205dd00900c302ec03080f7150e033c05d806101ee07ac0ca846f159a23e490090dd008e159c15d818905e9065628d910721a20bcc049892311b1033e05d806101ee033c32586b305fe0ae40dd8b5313f903de8768acd21c1033e03080bb019e25dc1f9853703d6146c39880450572157c883856716a61ddc17a80f7185d018605d8061035a400c8099007200215cc0d78f692026401c9078e45201611bc2b986b30b5637842a6805f0a1a3b94023835903ce1b1c230845f029e06943188169032a403a0f3c3f107da13ac20b83bd02e106be381887d0c721fba0d6c0bb0e35056e883911700463c62030c0bb07e61c6c80182ff00c20e2a067d0ed21d622c487040bb835e02ec28d83f30a6e1a2494281f10932033c875912321b6056483a81ad0aee39fc4fe920f08f23e820acc9491636091c5a181e70b5e07ea067c51b09321a24942841b1182236412180cf04c20564907887709d625647d181f51f21056628d849902b615bc03c82f324d63c1c40f8e6e819f252458d80cf02b1098683b81f520c9033e4a48b1b019e091c13082770eee))))) (q (q (q (ReplayFast.packedGroup 6 0x20d4473402b8056018402d805f10350186015805700b61914437402b802a00ac0488061011e0dc419f880b094e48e4935888505360b6c3008fcb03f63f52047c06106e2023c28583f1089a1f4420b873717063f1c04387491f9d018619f92890a0e211c4428451053648f404482b3056e0b6c3008061239606443d091ba8323285c8224091805600541f98091020600540c7c6331fa6055c7b8409187e60244081c0e7019d0186250924925120182048c635012201fc32282df089a040c0c78f4d107a475a0c7c5070aee285c27781f1151e4172081ceb9142e394a048c33f2512211c14d82db08a20adc15984a12492018646086330c0e0182015c015012200ac0818fd1101648e40c78fdb0cee3fa4300816f05b61f147f6418f955e3de2081c02b012200543de8103149219940c789cd0c6a3f5c0c88fea831f3f540c7851915963f9a081ca49011f199431a874f1fad00ae04880150056023c1b8810282df190c11941038a0e21c408187d10a16105c1f8844d0ef205368e791c101a622a48ea41038c6a474c41791e4811f133420b81b9099a105c3e8863523a627948f2402b802a023c1b8863500fe141c4388acb02061f4420b802b237622a48e64103a396477c557905a811f00541b88635099a105c283888510e21f441f7808f208e46f42758604812300540818091094e18d47f683711fb613bc5478fee812314ac5658635094e0242081c07f002a18d4081863323d6133420b83710c8a1f447b290630af64792081c6350a0e14ac5658091949218cc8ec84ef23d9022623888ca80c311e433d867f01461dec044403f88f211d200ac06b00c22514739814d049e00fc8788015001202ec785401580c2251486f8f951ce60244877814d049e001402e855b0006211c3eb816f002a190c12f82c9045a08bc19b835505360a6416d82b103ee092c198821502063c2c0b584f882df01844a28f95012243bc01f90f100ba0c7c205924109ed00fe0308945007e3e54739809121de053412790fb02ca00247858141115505962b9805d1482241c2ad816f00290536030803f128a43ec04890ef21be3e54834833f0af240140c587c1029a4b1c2e8846508e623d400a86730e8d02464a28061012243c40fe8061128a02448788165000a033a0b2c061128a02441b890f0812301844a28e7321be00fc0b29069049e00148028f9521f6024432285670b223c2c02a80090cd2202c87c8a8f21ee1a1c19b822b045a2d0c2a281ee82cb39cc7ca90fb0c8a3c2c8028009142d027e2b380030fae128492480c308ea027c21a818900e605ac0b241bf82d6058a0d0c27b15b6267a0b7c8f508ca097c17b83c5045901864a280610f91050628587d1133e025413d4061928a01843bf41378176093a099c023125e25ca030c061128a1e843fe40c58d5614040df40bb82fa0f5405d406180d6018203fc25f0d7e180416481370459018603f8945007e068431a8633026601840058ea480c30174030919d0ab623d42538885113215cc5258171120e10fc29f84650b620bdc27a877508121d043a3890306d6193a030c05d094e22140628061234224cc1a240c580ba129c4428573148210fc49991ae80ff031428a807e814b016c18f88050aee02940a582e4824f0f644f840c5928a1ff203fc06b128a01fc2b840a187b20c1c0bf407f928a01fc31987fd04d2467203fc63300aa03144a287fd057e3a943fc88d901420b24117807e814325148d591a7014240ea062c945007e0682052c05b0579028628e883e806f01540618036807f00fc4a280a114924592050c63521bd00fe01f80a100623e5456590f901ce229480290f10f2a062c175811b0aa64b6c2be85670aea210446c90ef11fe1bec16f8337024d028601f803114921ff201fc03f028202845c790f0814305040b7806b21de401405090f504be253c1169069066e15d42ed89cd21f102867ca90ef1ce6401402e8473014a00240628f0b04fa41a453c818b014102964f28047129e0d7c12380a482df05047ca8373083a43c44c890691ce602442b390050316154c56590f8814b017418f85fb147e11cc2b380a481eb1c6473a406191aa3efa01fc945007e2e3c035863500c23efc76d8e351f8609f400588071f0220e47de406180d6018420e816f100e03d40058ea882df292479e40f5900e263c22d90a3207e1194256844880c301ac03080f500161c22030c05d00b6018479b40f58a6a05bc0f9827d008e194c0c785750a7e03d481f8147055103d613988b30b6a0da407a41f39dd23cf41508a8f1e7d051e32192f2807f25145c7853500d600fc31a814714923f0a0a3c00d028e18d40b7841d1492428c754903f2352062c41e8905050105be81b919705422a3c8cc414780aa015c13b8fbc807f2e3c29a806b001a080431a877f086600fc023894f048e097c0f992f31d5246bc2398474807f016418f840b100a194c0c7814717360ab429f8575007e09cc459851708d205bc19b8961045a097c6e54201971e18d4219824f008e14d4006863d25e608048d442ada07e49d4154c9e5207909de20e8f8084eb1b9c8094015802a43d2134c6ab256d02a605490de84c3033412ec643109d0956006800b1c4d090e006800b1c51081631a88fa83f7136c2ba87b881db03b40a941f588de008a0f8cec720b6002c39a41eb8b1e) (q (ReplayFast.packedGroup 6 0x5402e802b063e102c0474115802a11c402e802b063e102c219871302b501c600a804f00ba00ac18f840b00e23c3c047c023221101c60278015005603342198a21105e011a027c02b009e023c88390fd1e1a39d4061801500aa0c7c278802b019a052406082c9200e08bc50b873500e2011c2b381be820f0054015807f0199023e00a802b019a190c04780551e1e097c04c84f30592187427782451e2e06d414280ed8f1607dc3119256811f00ac00a808f01990356390844b091e1202027c0150056033402790fd1e1a01542d689cd2209013e00a802b019a013c047d289108e0262027c02b011e013a04cc64304be13cc164822d048a0cdc13f853b0535025e28d8078804711c4011408f812e023a015c06b0056002c04c812e819f05f40a4807f018213cc0a08163034216f42ce85eb0bd20bda04cc015013211c4015800b000202963c0805a813300ac030c00d0016016c31980611d5d00ae04c802b11d10226321825f09e608e41168355014900ae04487a1002a00ac04c8089049e050406780551145033e319917502ae40b2052c2fb014316ec09d409981121e84050809901120054052863301663f4c7f1825f057e15cc1168fe11ee20cdc2ed40b38c663f4c7ee8fe3159a3dc2052ca490111028604487a1013202243198a491f9200ac31980150c8a2a3c7e980a51fba097c27982c9045a0d5405040a5951e18cc7f08fe301663dc204bc6a9012d026604487a1002a022417e8099011200540158633019e097c069822d06aa02948dc40cf949218cc54791db23ba475c23c86ed2095026600a808905fa026204dc0550e01026600a802b0112292431983f30136030412f80d3045a0cdc1aa8537014a471c82185ad0d920262052c2c909e61914050c0a10489026e04d80870c66470c821851b08f2192443688d7239220fc8e3409b8c661914547809b00aa20547ad8f5901663bb204dc633094e13bc344851b20ad026628c85ff0136026455e409782460f8a044c859012e005427480891085025e42c86350112005404b8633035a054c487873b2389025e319890f159647144118204812301742388712811f1234468845d0daa166c1a7894f06be1f4c1e78114811300ac0fe8859121e18d400a86330c8a3d5c02a84a70d12146c82a405b8c6a023a015c02b00b6002c1cd405b8056016c044809104d2423a048c0890056016c00a80471efe2a3c84b851909de126425380551df1022601586fd00b700ac00a805b011202447d8805f012e3ecc1ea807f0cfa3eda04bc05f0aea204c5478fba8123022400a802b013a3ecc5478fbb0a3213bc24c896f094d0226015831c80b700ac00a8091012e1e84283888500b60224524882f22f9016e02d83f322d2029455c814701a60652052d16900b620d481440978122025c0158015014a18d4283888522de461c044925b231d029600a863500b619f48b7409780560d9c00a802b0a0e221402d8097014a033c4e684130e6a40a40449034819f221400a916d01122b2c8c540a580b6141c4388899103222148b884710aea194c3db843a812f1d3c2ca4091812200ac00a809d151e18cc8ba809723050276295809c812f14642cb409180560dd2030c5151c5500ae030800b025e0294030800b0f42025c00a802b00c2024402380a5019e00140c587a109fe002c006800101aa03b412f84f3045a0cdc91e88470ba205140b58531247503b675884710f0e200c76440d583161e847168ec71d66061412f82c908e208b43c78787066e3b34963856b05c5033e3d0800b0dca16da052c0150122011c030802b0016029406780ed04be0b2427981070459033e00586351d76395432c8eb2814b002c00084790c6a023c3c0875c812300ac002801507e6033c030800b001a00540488e631c86155471140918016003400a80a5031602442858a8f24d2090c08b8e2e812318d404840a58c8a3882048c6451c59023e3198ec080c301840488061002a023c05280d50c6a1e847e68f7504a2017c116880b066e48e447f88031fd503563d086e50cc90296047802b000a00541f980ce811f0184015801501aa02940c7825f059213cc1168635011e041e00287d10a16051c1f8836104f20f24021810481ab018400a80a50c6a023c31981071f8e294c06a41078e9e3f22052c061005600140f9885880c300ac0028061008e07cc3e140618056001400a83f300c2033c27f87a10c6a18cc1f291c480c3005436188470056141c438805b00c200140c881bd0fa2142c20b83e51492053419f84510562072c08380a5023a08d475641bd8a0e2214438805b0c6a06f48de8157208d06460158005002a06440f9c7d10a16199c934845914920c94021882a8323016c487815702a5018600a84790322011c3e187d10a16105c93480611275064623c805b099a105c3e881b90c6a18cc8ec883520a9063e7b98fd5155e3f2a047cfcd1fae2abc7ba406180aa1e9a015c0150056002c047806100fe38f2030c0150056023c030804706e2002c03f80ed9d623ae432c8e52811f0184005800106e203b471b846f011d03b623c800b0002023e35b875d0f0203b2030c00b001a191424b402b802a00ac0238061011e02463198f86811f015432287a680c30fcc081818f00fe001c32282df0c6a11340308a431cce20f4780406188f224ec20b87d1076a) (ReplayFast.packedGroup 6 0xaaa08fc0111156022405a811f255101c60388e70823f022408f812300ba2174536812f089a0a2c34d82c4824702d4091412f84923c4c73d812d801204d2091c06f0a1221744e6828b0d46118a08fc089016a2174037844d09d609f44228046822f15cc29440f78a4e148a044cd6f01ee022408ac05d0b09041e239854c82072174037828b06c6130c1ed40f9889a139207bd2a902620226455801180460004044801121a6033407b810321c503de06680d3221e0ba4387928f0fa2105c0f4900880230004008808901f2033406980f6820718dc53a40f980020044044810321b6434428c800109323c1c39c85a1001203ae16e8e6e8023022401180eb002a004415f8471086603e4296920121da02dc5a94011857e004407cc05d08e21d0c89140118022161a027c05d009d03ae04480f9016a033407580b50d52033408191050a320ba431b870f0f4a227c9478b8111b617fc0f386fb08ca08943c940158d520052081c0d3019903e60448087019a03e492b86ad21c243ac04480cd24ae1ab43228f0900aa146420382dd1ce103e6044808701f2253488240f9929a1a94808404b8ace15d402584868113008c24180010112073a07bc08f21b503d64e680cc81db0334075cb9721c1022604480b5019a2734954808f0a7902ee308848f0e6502ce16f893d07dd022600081cf0112029405980cd07160b9c28d870f170203b2059c0a5255201740278d6e814b008c2414089819a022431f817a8143115422c809987b61c840a740898002073c29e8023019a022492b86bb0c8a120c05080990a3218c483786890c2a139c8054099813241ca050c0e500020d644a48b1b04c62d0c16183d106160a9a04cc5190d121854273900e8113008c954853d0112103c2968d6e81134434296912080471e840118947115501ae00484311ce5008e011894700cb07f4081402389d243fc066863122061aac92b4015a4ae0332008c7a510e100060118001019a00444a288d31155000600887df002a0194035800b025e002c000806108e20292032c065002218f453a890e80cb00440328023002a004431e926f011202640508fef1fce3f3c5668f76814318cc8e3805d08e220d431990568133005404480110c7a49bc04c863301663f2204cc015011218d43198519072618f40088a7523890226008863d14ea081442c86450a321a2425386350c6601547ab402b8bda06ca011c0110c86097c92b84f3045a0d44152817f0141005631e8945002229d43fe40118056008c0088015019a05bc2b2407180123c22008c0230056438c08380111ce2400c7c98015019a01c40048f090112438408b86591442419a044c02b0046041c0088e7100e200243228f0880e30054015802321c6400c28d8f9300e20e4c8704071802a00ac01181072006146c06682c9045e00447388f930c8a3c2402a878311c20b92011c023005603d40448001004600ac0388f97002a3e647b4809901ba3e8a04cc02b00460262044c0230056041c7b48011011201c47cb8015019a097c116833701d6017c07b80bb008d03ae0669289108e23fc07540898056008c7cc802b00e2008c7cb8015155e011c066825f144208b47d183370ae61cd42ed80f701123e8207ac7a10cdd03ae0568fa08133005406681470cdd01c60118015005603340388f9904ba191404c4071802a00ac066825f045a0cdc0118f6900e23e84547866e819f441480380c18a421dcc47f40718cda13ba011c06b0045013e2388742804700ac0388023009e0054066825f09e608b409b80150056033412f864306c20e8c1d481f70d2619540dc4023804600ac038804f01d6005406680c104be07bc164822d048a0d5414481b502ea17d40568340804700540678047005601c4027802309d203d2011c0150056033412f86430d86141c423888500460cfc14d82db09e60b2438381f680473c648838023222d033e193804e8133005401580cd03fa097c2798267059101c6027801500560982027c04f00e203e404c8645002a00ac87e8471019a097c1169009019e0cdc0238b531239026607c8071009e045404c408f88e2023a04cc001002a00ac066825f045a0cdc04c811f08e2048c5478117202617848074117819a196408b4123a246404428d812c823f033412f822d066e441c803837f022d0266066825f045a0cdc375809908e214b413a4099819a097c11683370132045e0678046822b191402740f9809e03e401586452012005401590fd08e2033451089cd008e1e1c88740f9802a013c322802b019a288412f89cd008e08b419b809908e215d4900816d202102668829007075a0542038c04f00e2191400a802b013101c602780710c8a005401580cd04be08b419b80f9022a03341f9882f02ca011c0449122822b43fc8828a8f141103e628c8393200e134447f4071809e00ac00a80710c8a026687e805d09d901c60278645002a00ac0668a2104be2734023822d0d8620bc19b8847220a23fc803404f802a00ac027811f00e2026407a80f900123c64201851b1dc903e674084030a363912076c4d709a6159c27580d581aa112204cc02b002a0334321825f013213cc164861d048a13bc0da828501da1b6a038c071009d023e28c85c701f101c600a802b019a051c03880090a3d01c600a802b019a051c495404f8056013c03881151e1e))) (q (ReplayFast.packedGroup 6 0xd601a80a9036a056c07f816f0c62413c75d82e7073a3d3c0aac059080102a6067803581fe00d40aa80a902ae056e10f8431001e237a0abc15701f24ad431890471d66146c17381831082224456a927b036d055e0ad81570c62246c0ae80dd00b2017c781415b8f3201ac0d781570c62056c0ae80dd159a01647ae415d9dde063c72a415b92ea08f410c837682af0594318903f1d520b9c0c7839d1e7902a601a818b015105561c7891700de040431889171f9a3b840a2c0590b0902a605486311c7e063c48d8ee0814b18c47e1403581fe0514052815b02aa00d40ab851b0c6243243f38b1082af18c4831403580d61e6407181af006a483c31890631d9e3d948fa8059001205720a2c917014903fe3cc82c703b608dc19e80e503b2254c151813b06a20a9c1d5822c806b038c907806b02fa3d9c15882d301fe00d413d81a309d607540b183370ace30840ab40cf8c623f5a054c6311f9902963188fec804f00440ba80a5019e02a40608026815300442f888110fa207740608a97073e0334054900505ce10644f1808706121e5493040cf802202940ba80c1019a20da060c3f70cea483a052c17502fe00442f887d1082e021c052802721e24024871910f16720cdc06040a5802206540a280cd16720cdc05280cf21c102962b98681202202948014145a1de401486f814521f1065687d90ed129a448a0bfc85f141200440a3857302fe03341328b390c6e0cdc318900f030b146c4fe87d5101d05fe41b8175922e004207cc631232d023601f83ed07e21424215403f88b2115421585828047022c00881dd02f6062c01180f9007e023435d925702fe070c106844d08b608bc0ba8631030a46848f191df03c245e20c2c631030a06fc0e4824d03c211e47b184751d9906168b2918d09f606ca0bac17b03ba022c01f808d02e905fe0da863123a2465c148916e807f05ec035806f10ba00fc282845509160e5c34f40f982f6022c0c581dd086600fc04686bb24ae05fc0ca84e101f218c494291e323be29548bc40f98116062c0278194811b062c072872c807f062c0bd806f10ba0a2c28484c30202118a011c08b0022062c0bd863901f2008c0468185007e06f448d81b503860834226822f0c6246848ef8ebb1e9e1fbc3ec41bd832206d201fc08b002205ec0de808b0022062c318891b007e070c106844d045e06fc12681c90d4a11e477784751ca9072e2c8835502d1072679e87831d5106fe76387831eb900fe8e591971d663d14126803e837b1e6431c806b1236095c0c881af038215dc19f88a7046e04ec3c686990d2612f424f836307da0fc432a84eb247e07620c2c63904821bac045818b037a06140d941bd8c6245bc8b28e9d038608343f7844d08b608bc3ec8968836718c48c3418584821bac41081910c620722046c02302f618e4045818b00d6108c037885d01ee13ac28285090f320614080836308c6226c2618523011a14340ff81b309a606d631891bc83672264942895d036504064ba8953047a086408085d4836718c48e5402381f205ec1208022835f095c453822d014708dc1aa813a8047022c0c58023032a11c4304863109c21834942804f1d761e6402e81af23be09341ae80a3047a17e20d7c91b114e3d3c117879a832b22d43188ea9031e246c79e418f8012280a011c05d0116062c0c7858500460b9c3188389073a3aec0048f4e804718c4011418f80ba16140b740f9831e03e4045818b02f618c476740f982f6246c31891d31eca070c07c820c832301ac3cc825703860834050826b091e0c5a0c7c24102fd062e257808509b2277a0c2c257090a229c135869882ff01740bd817f0c6247948db847107ca13ac305906282a308f40a8417f82f60e3c0ab863123ca3b3c831813505ce00241ce8f6482f7142c3e888ef10220b5c32b823f0dd105d60ab8631236e47dc14891e482df18c48bc41658c6245920adc631236d055e318918e82ab18c48e940f780de142409c898701ed05460eb821916050536147846c80e3109c038405b80b624aa01bc009006d052642c866e828f06b46b7411f840a14f200cc1c7003103ee4a38888816f033487a40898002434a035c21d070100060d780008047251c82740118022008c03587a11f3101ae008806b01123e54066927500450226011864100d701ac0088fa30112008a052c5190f4a12e2044c0cd000200447c887d101a6105c7d08519115221b4438926b00f23dec05b87a51f2501ae0088f951172008e33780118046004403590f111720294035c06b0002022407d80110c82433a044c011000201ac8678089023e434409bc48b1022142c1a1842102aa051a08fc00100d6022486e80110ae6017421990cf102210942268e6f087e22044428511094e0024783812f008e234c8008213219903ee0358001039d01ae09b811f002201ac0a490f5033e437c05a90ef1022113425280fa8293004409b811f24ea01ae87d814921ea05340a8806b21dd054687d88d321be0cac04390f8829b234c86f8a4121de0934408845b1e1601544869004829343ec46990df029243bc0a6806b90221f4422d806b1e1505360a490ef1022034c22d90f902323c2a0a4c57300ba2044069844d21f210fc17488830e1d051e00083d3130e116c399828c828b1e9444c8934826f22e408f412f8282093a091c34f06be) (q (ReplayFast.packedGroup 6 0x1f5c44c83ef12ba01cc275917f166242ea030ce3b1d4a3abc02a8584804f00fc01391c91d8a47ac0ef80090ee1009e013822f03ae07fc030804f03823abc8e18009038901867e4854b0d1638ea029d043009e3dc201fcf431eae3cbc7ad8eff09b615cc19f85dc8067003c3cc806b01fe00bc09d8025123618dc92b81af04ae1aec065878d0d261a64351849f06c617bc1f686550ca2076438b80fd045900be11b8032804b003c1068237045e070c22d844d0f32071c011806b032203fc09880a9031604ec0128fd31e961e0c75b4025804a00bc79d8fc10f063a92017c02f004e024a017c0e3034e072a013c0271fbe3ed471d8f87067e15dc343881e804f1e0c7608ebf1d3239940f0833f0aee3b0c366863905321fbc42040259d8a3d6c3c18fe2801f00bc01f850b0fa22044469926900a6009c017800f007e234c09b8535055e021c01c80250c66475c8ee8fd303c2476a01fc179001f00bc013800f0a161f4440888d324d200fc029c45908621c84050833900a2112c19285ed1e9201b4415403f826e0b743e884170a1649a4469843303ba021c01c8721004a02043998465007e0954319877f22c23cec08c91aa807f18cc03081951276015440a8f2f1eb207847ad402590222a5c285926911a61f4424780bb0c6e112c19285eb0d321a4412b865105a9003e0178053096200bc029802503ba003c01f80a900a318442488732807f0304192807d08aa02841b786110922358c22585ed00da02f41c1819905060f9c11186ef1065003e0178053241e003c071807d007e124422585630ace02fc123843110ee13ac07984d500a225544484053805e19140178053004a009c0ee810b010202c4059410b804e00bc012848b01671ff442c83750d4a054a049cf2f1dbe1a947764053805e009c322805302621ff43198635031a216402d815d1ead014e01780250c8a009c029832503ba495c31b80390d761e2c247844b0bae0ad434c8567048e098c04984eb09aa22448fe81e30406016a049c3ef0ca20c0c38b4053817600e605082de804b00bc01381dd01ca009401c920f07a6191409e8a87012500e6012802f01ca001c0138a87007212c40298093835a1f0c0c681530126081203ec449088e12445a44053929204f405781ee807307741e98645027a18cc31a818d10b2016c3b08320804b00bc0ee803901ca483c31b8431095e2a1c31580b308aa123c012844b0bd61a64131805304420c2c12b834907fd014e32f86df00a500e601781dd0916039400383f7003500be01781170a16009c01c807d10ee3ab203ec7d1082e142c101808700de46fc08e91908073142c43b88b90fa2204420b88d30a16021c01c403d807a08a2017c1170a1621dc0858027022e01f4408844d0fa2105c469850b028e01bc319919d08de2e0c1fc805f00b221b402388d7049e05047a98f2d1dd6021c0178f50828f1f4420b88d31d7245dc826820306da467c4d4808723c101f62858877028e01f43e88417102211342b9813f11a618cc043817e80fb051c408844d0fa2105c46988b90c6646b45c1805f00b2011c12781411e6a01f477941478fa2105c469850b028e15cc45c8633234e1a04729902f0406021c342905c828f462c765905f05ce080c0378197236504fe23783f9242e10e208fc3e51fc5045e08f81790216009c0ab813f049218d40a3811702ea483c071867082eb18d40c18acd02e9060e7ba804f207d045e08b8569082a483a09fc6330c6a051c09f818d10b2245c0a98acd2351055e085802701ca055c9078635028e045c1248182822f3f9402e811682af0394085802702ae487c0a3818d0307054c56687fc82af042c0138147029204fe2b9863500ba04fc3818885250a25740e68a40827f15cc0f88585235d047e4218026823b26a4820410b8216047c3e884170a1601bc04380270a6a21dc01386b7004e080c31991db1352412a085c11f0fa2105c285887700de495c35680871022009c09f8039807218cc0ab40399d4246648ae820300160ba44ca8829104e152491c8039118a047444f82b1021504fe08f87d1082e142c43b92570d5a021c0138183031e15cc34086331ca2415c09f902c832b3ed471d813f1fc1063e3e884170a1621dc92b86ad010e18cc7629185027e47c20c1c11f24ae1ab404380270c6605fe285887700de3a948d591610016150441c8059008e04bc79d411f823e05e64878026823f009c421802702f2047c0a3857302fe2ce419b815312520dd20bfc04f029105e60bc802682eb21dc275811702e2017444c8faf1eda231c7e140cb80de141428484850a4614bc37f819d0195047e421817f0a260394003817502a606b408f800f0a360374179805b0406081a0bfc6330c6a47140bcc7fd035a16140bc805d029105d631a8633035a052408f852d238905be328871682bb080c2f241579d5e45ac8e3813f84061a12067c2e70306210444882970da22b12054c0a107da0fc421483da806b002423d402780460044013841101820334879402782ea009c0118011221243fc80590f30ae603342e989fd04ca2ce431b88f108ca0cdc54f4027a22e008e011802702f600d403581c3041a1e640508237027602a417c84910352056c18c40a9831605ec07f80350262033c0e1845b03ba05ec3188fc31c7e3ee4770800900363dd4127813f1f15) (ReplayFast.packedGroup 6 0x87c5738877086222ec36e8660807b00bc00ac03d0476005201ec03d03b5028e2f681208067083411d81c300a200cc050c481043a2a8c21686608127064c38840818b3622ba03ec33f0b4d01ee002852480e7056c0c5407186b203a40b3406d802e0c52030c48100b70d1c390405390962134223401d8a024ab4477819b003a1aac0e98387156900e60728025858e254c19e8799007200942e44039859a0a8c0ec4037847a05f406b879914b20dda01ac23b069a08aa019c2f9045a028c114402595de3d9a00ec0e70a02273a00ac37b08fd003e3cc8217043604ea001c0030f7a000c00e800f0022005448b90f10066437c0cf802521ed00ce00180b5003a004448b90ef14da401487c82e70f2a1e9438788990afa1c9c26b811b008e22942b3818906be05a2012c003003a1fa2007c003001e01941ad801514da00cc029400f80060194012800f0067246c1f481028053183c011400f804a000c03280150066062c007891b00520ba401b803900ba1fcc01a8f3b0c623cf201cc0a51f8100a68da8631235500965368002802b0094001801d002a00e405a80cd01da016c4e6826516721ffc875894f06ae438c8018047134615d4557807b1ce200a4340405b80720054001801d016a03b40668025139a09943ff900321d6253c8718047155e06c49078070804718440f540158006007400a80cd0976016c0128003002a007406680b504ca2ce44a78337008e253488280232021016e001801d01ea005648d8014807f117c06c40158006007401f8065002900fe0128003003a00fc01c8853019900fe14780250006007401c80cd04ca2ce41148a4706ae09141ec828701b61cf4002812703320df413c8f4907d500e6012800300671e64035802f05f2177a012c003003a0044032802501c6000c00e801103ba01ac5368799129e06bc017826d06220bb42c983cf0132044c310842908ae18b418240258006009400e891b00210096001801d002201ac3cc800f00ca00cc01c8429004a0fc4275850907b60074008802f02761e2453682930852105c1ab83cf153204440af85ed0c5a01841eb865b03fe016c414928f17020fe4191803f08de01b2012c00300ca10a4012403980060074008879900d60194017813b06ae29b400783ef07da14142848397007101b626f8fd480730d8c23183e10b3e00e2032c6a90fa20e34477403380060074008800f0f3229b4035802f02760d5c019861b0c261884214859f072e0fb41f080398ea6130c1df403380060074008800f0f3201ac01983ed07e213ac28483db003a0044017813b0f1229b41498357079e2a64088856702be17b4316803903ae196c45d806184ae1a6201cc41703fe1954348805b007220a202dc1e503c60b6c12383b680734a3c5c083f909aa3f1c23c91ba8067000c00e8011001e00963cc806b005e04ec1ab8b3307c21d441d9822c801f1e6403581c308b2083401c823704d6163c1bd8a988007009448d8003001e009e27f83ef245e200c0738947241e00cc01383630b1500de07c9192801f000c01b81dd001d014e0b29160808b094c3948450807f3e2c3188f86806713fc073821103fa20ac0198f48806f062c0124027837248bc260802680670f444158187065a0422013d22f16661b3a012c0030fbe000c3d084ff01ce251c0ee8803004a0c2401982e1004e033405b90fb21be43dc87c877705d22f643d288db0255009e00188030372105c27f88770f42251c3fe805b040a009c0a94033803e18b440181b9085213fc1f8833b01ce251c1328033070a1b3c04c810d0bd61a62019ca010a71009e10189a8804b000c4a3806509fe1e840088947108600440a483e50ff9003e4a3801b06e1000e007817b001e03fc00140238aea24a2001c00f00061e640e3802300d600bc0ad813b004a009c01991b9209645d475b82e7073a05547a5403382b6245c01980371d4a458481d82e7073a055479d4037806e46148f5905905ce18ec1ce80591eb500de0ad803f123600da01fc05901ba3944829800908de1c4a01bceed159a3d52019d16b238a3abc8c990430a36033a013c79900d60be40ad81c3041a02a40338491035202f2012c79900d600bc09d82f9122e2ce431b9257114e09ac1d186990d761a4c24d889b08ce05ba001c003001e062c07f8025038e008c8dc8fd322ea246c02e8eb71e9600241c4904a800700cc007818b01fe00943cc81c700460a5400189530202054415883f100de0fbc0f6844d008a105c0139193213e3f048d491a70afe11cc42286cb1869009e013811f2391009e0138fc91fba15cc09f402793f2013c1fc916b0382172c4364003804a00cc007879900d603fc017813b0316071c011800301c60d540138037007e47247628fe323d611cc00484aa807f00fc7e481451f8100fe02a803f0b0a01848b591c32086002425b403fa3263a948d38573020d00de7a18edf1eb6045479d4027849e07741f9801a800700cc0078025038e008c001844d07da0fc442e841709d6009c8c991ad1f82469c0ef847c804f1c7c029905880070094019800f031603fc0e38023007e009c00191c91d8a3f8c8f590c100122792001c18b000608bc01b878300c100de7e48fc103be1612001c18b03b60ac40eb81ff00c200240018fc910723e1a001c00900aa00dc061870d0006129c20b8829108e)))) (q (q (ReplayFast.packedGroup 6 0x18d4077403b82fa038c3b381d50bda167430c85bd0b7e09ec041803b11c502164cf827b065a093c05181a125d60de434740818c62012a015c1a101c605f44cf83c706f200aa036c05f1341012e0368019009644cc1248e8d01864364043806d0032012c8998947228e030c86c8081005e09247468085017e4554239809e809700648aa8081005e021405f806d00a24364025914700e6013c0878e8d22b202dc842404b80324554040802f010a02fc02e86768033020401780850032451c4a380b322650066040802f010a02fc02e801900960c7c253840b113202b489982491d1a02e484280b722b203c43db81708173226404081fb005d02de04280bf010200bc1af89ad157608bc7938783089e453a04fc081005e021405f805d120e04a4389908522b20d7c4a78abb048e027c79340ad810200bc04280bf00ba012c253887108e202442c3882f120e45648ab90850ace2772025c081005e00640438e8d049244cc0259157010a02fc4e6804f22b1012e00c804b2266092474680878012246c793404b810200bc042808f017d0066036912d010200bc04280bf21b2012c8ab8019011e44ca025c04b01723c9c043915901ea0f2486c8085017e0204017812304b24214286879108e244cc12480b71d19012e05c8f27010e456407a83c921b202040178871113202b402589b304b102e6043915921b202040178085017e017400680b91d1a09248998471094e089c438804b015902e686c800d010200bc04280bf00ba0c7c2788973229d02b604280bf00da44b4040802f22ae00642c39132810f4364040802f010a02fc02e808722660924746800b0269021e040802f010a02fc201851b204102168108085010e2ce2042c9172266020401780851e4e01648aa914f089e2e0c42884170a360fbc27f9146810f245c8998087210a020401780851e4e01640568e8d0172451c2ba851b0fce0322056c337010e4214040802f010a3c9c02c8917226601b4896800913322abc42380ad228d021e040802f010a3c9c02c89172266021c8a390210c76455459c835f01ba4562043c0851e4e264c746800900da44b4040802f00b226642538847110a021c59c8337204202b647f80ad22ad021e0428f27122e44cc040802f22aa07d48a7408592360402036c085210a0d4c8ac80872266251c8a38081005e01b4062c115017d01b60439133010a01b484240878fbe451c8108085210a0d4c8ac8359010200bc28d8acd149645544488b390a26483405f858722ad021604280c52265021607f90d9010e3a3400587df228e0204017805f010a1d3c8ab851322a9031607f90d9010e3a3400587df228e02042fe802e810f1f7c8a38081005e40849588965002602fc32c91328103020406891328103021c86c81071d1a070c106845b01ae113411b8f270f0602fc0608053006642148108103228e02048ac809724d6070c22d881f1e4d020604390d9010203648a3408194da021c86c9157123601cc79381c307d211640628e8d001244cc040908500ae16b2080c101229d041e8a780730201040e07381fd04220fec27f882b0386001c22a85cf0c5207e206bc22f01ae083486c41018c66436207ec6350a8d00be07e913d0c6244e200ac02f059e005207ec0e908ee434207cc8d300ca49d407b402b82ce00ac0b040f7818603ba07ac34f04721a52077c0cd219d03b63108397140902fe05f89fb002203a6032817a81a303dc09c848b01a102fe05f8fa881c3163c247844a81b70004164825f053a08b206cc91b01c1035e8a782311e4d0346145869f07ae0f641688396819f4214065c631210103163c7886903b5023689886312265019e773800d077240040e1808d001e1164033406f80de405a049c2bf003101be018921f084609244a3901b1ed601bc80c805d026a391c00583b907de0404800406f8272122c80e863100de4082031d01d204a024c80a80630c563b9a049d01d11a60c32031d01b00c603147f9809301763dac02a80cb094e02341dc40cb8916405c277902301a60c32062c48b20360cfc2bb80c5113223dc03c85a70b52034c81040c580c603047b58507001a0ee480080490619030e02881c7000102fe3188faa817b251c25a9136816f002c28340b58c6a021e319914e80a301445368086816318cc8984087810e014204ec2bf22b1021e31a8633010e453a028c1c7000210bc02881c70002027400c8635117244f204ec1c7000218cc8a88633038e00048988633038e00048a6863300a2071c00091390c6618d402881c7000211bc05a808b061202dc2d4809d108e02c4810914705d61bb437886e713fa05b414b85d9123102c629b85a908de204428587d101620fd4260829b179a017c19b849d008e17dc2f48a22816f1e843de90210dda456205ac46f01663ea402e808f0f02451a059c7a109d23eaa058c2eb20390276237928f07f9014609881c70002163402886350c66450c04e914e8153451c80d87630fa1014631a86332262453c28c881100c2116c791800d102e015402b8fa900a24202052c0a51efa015477b40a580ae1602051c17d13260312042c575102501be077806f0da61a7a033c58f0fa5018622a806080b7083411d8237059e04ec0e1845908aa028c17c8085045a019c1d380bd0922016c19c40a387ee483c06884930126028c5a44085810a) (q (ReplayFast.packedGroup 6 0x948a180330c660222002c0050621014e002814a80a300149074041800a041201ec0050211001e0028006806700540128042802b009400a4029841618f4032402580e2000200ac02500b60054319912b004a016c31a88d3009500960028073004a03a402592bd002b04c40288015008244c200ac051002a010480e4015800a005428d83f300a2001c10682370386246c039801b0182014c01980550052028401e405580960064067833f0aee01e4343889311e2169c791881f1d11005602884cb002a00141f98051000e062c00d405180b60a3c06180c1017e122c02b805500a1016e00880c1082203ba028c00d0c6a01440254023804603ba02bc1c7000218ac0334051838e00043d084b3038e0004253828f0186034c02884ef0b1901460e38001016101361d885751d0e00247904049801e3c82018c00506e208442e784ff03fa16244158629090248ba016c00101ed008e1478050804322540458010803b01dc21f40198042454c31990dc800b007453680e3004600142298003010a00c402d84cb003216a40168e85226a41ec1758049005e18ac78e8057103e0024532404980060014229802d010a44c4071907b00463a1401884cb0b522c440dd844f219e246c78e402d803a00142298003010a00b407c804a805b00c40018085003201240168ac5009a18c48a8404d89d60fbc20b805b00321b442e1404980060214024802388621f440428003009618d443b8505095e1714218800501e60134262814f01c601cc00e84530006021401880ef20ca03842b4802e803b00142298003010a018400e8023219e01cc742402381c60214001806f0096008c03980fc80470074042800300de012c011805b0062006472d8e89012e0cfc2bb81d111250076042800300de012c01180310032007401680970c621f1a00ec063010a000c037804b00460014229805b0062038c83d833f0aee44c43438759003a207c493802f0b323c72037c06f01d2018e0118061000a114c00180850062006486780ef005a018a037c0610006021407480ea80470214001806121ba0086035802300410186001808500c201bc8ad8635013901be0308003010a00c400c805b00de01fc56284eb10ee3a44005851b09ae13442d688ff0286281a03fc085000601840378031003200b474884310c6a1f4402540618006021403080b480c70064018851b000602140314061803200c4037851b0006021407280c300c2018e5628a4b09ae13ac017856701a90186072800301860064042805b112649ac402807f005e030403180bf05be018405d848f014a112c3e8880b0ace10c410983b080ff00c400c802d01ca000c06182bf0a36021402d84030ae602fc59c83370bb60b74747406f810a001422980030161019e3198f2280c700c42aa801880b7016c04280e5000610da02dc08500060394020912a809318c4744403b8c623c8a018c0e7006100ae015804a8063000c01d80850092022489787ab00623c8400680570c6a129c0258871057e02a48a4403181ca038c01d8085009203dc01880190c56016c93a82bf03da28f41848537146a16a45ed405b810a02d40444049810a010a01dc0850076000c0218088807702140728003007500c604280e5000644a2011c0490885005600a805a8033008c00280030032021c80c4019810a038c031800300623fcc00c810f203d0066001901d0c6618c405580e90031018e002800300c601fc80e901b0f4218c400c4063800600c407280c3019a00141c887e48063000c042806e804700c40118003014500c60118005000600c2011c005010e18c401180670006012c3d0927500c5019e31980032001008e0028371004500c61c8901c8047001404380310102008c001901b203e409403790230e921f82018c0e5010a000c80a4023800614ac04f80ab038611640d5862b0102001401883910b52407c03780671dce026c05f80230131020600180a70156001431c80ad07220202056d01d0412083411d826e810305dc0404063913a018a055c0012001029e001809e8147000480e409f838e00044db408787220002042c89d0001020e4a384b5225101c610480db00a6294431e820f0cb60a741978312803b1cdc3189133003a44bc03888f5255a0b5c477805f0af21d143ab89531e3a113c42280c909d6074c35385a880e3220c5c081fa80d318c48a64065865e196a022d125008a41ea021d143008318c4074804a807f0194040403b838e44a4061848b017900de1189142805718c48a1400f805605f407180ab006e00fc284803b03aa058c1af8355001e167201dc03701c6001c055802b02fa09f401d8355141a003e3098041257625d400780de808300dc008803f0a16000c00080b4807f038c003827b133e0cb402183ee806f02ac015817d01c6483c020803f02c600dc26e850911c500fe055802b01c6001c020803b069a04bc0be803f00e2069405383db2576068201bc069025e00ac02080ab01c625dc001804b02fa487c0b1859d0bd217ac01b823d062e020a01bc12f01c625dc001804b243e09c401b808280d302ac01580e3000e010401d822500d101060718007129e0d7c05781d4805713fc0b9807112360214015827b0e5e066c07186ab0ab201044cf832d0086179c4a3872b0a7101c60be80e306b201c40ea85ed045a001c05785448107) (ReplayFast.packedGroup 5 0x420c5668ff2801b001c00a802f0ae6129c1cc888509d6225c0784007800e00264698004800f00140748007003e44a4002801307e6005401780890046002c00686371d0e012497980d300a2406c83f801922920ebc05f4007803e0054017800700b23c8448d84b30111001e00f9129000e00f4004800500260fcc00f801b2512008c4238b3901a60cdc0a6829a8013001400983f3003e00540178051203602fc2388023094e034c438829f2291001600f802b0012012c00280cb00260054017810f00d1002600280b500960054017800f001201b4178823d04e1003e008906504e200440288e6f002a00bc31880310de63c1a004c0050096004c00a802f001e00740048839210216b45019087139a006200ec91b0075003e48d804b0076001400a802f001e20e40398e5a801f246c0028013003e0054017800f017e0144744804d0772113c28d80c8801f0014025807300260054017808f08e2246c00f83b11d1e3a240268a79007227344408e83003223cc03e40058096004c00a802f001e0164010801d0009008631d8404800b003c0028009016a00840398e8a803b003c0028009009602d4010820d047606bc318821b1d11001605a800f004200d40198013002a00bc025800f003a02fc0028091003100160098015005e012c007801d017e11c402c80050ace241a00ec007002a00bc02c8013004a00644d6835f129e08bc0578a230302159c0b58735003a113c80e40258ae61cd42024021802a00bc02c801307e603bc008864d10a639bc00c80090ae61cd4800400f801e00ec0254017801e3c6a009c025004e00fc0108633002600dc0254013804a009c01f8021002600540178017017e0174049912b00f6161400c4037804a009c01f86350041004e009844d10ba0092009c015005e009c0128083003e022401f8013002e03ec03d8e8700ba0064005804120fe00dc1a2843f08ca159c17a8949072a148a01bc01f10f61f5c024803700e901061298507110900fe2298024804f00941c78026807b007c0214027803e009c021403380d606ba013c033004e00fc00c4033804a246c00a802f122e02fc02e8e89025a3c8a013c015005e009448b80c4804b023400a87d11022142c2608025001e093c23185cd0082025401e4025803e44bc04688d3224a20442268015005e41ec07c805f108a2c4426d80191102011419f85110562014a00fc947003e1e84046401f803e0054012802e803f007c3d0804b0c6a18c41388027006308f486a401f803e1e84025401f803e01a2012c4e9017d007e00f86b500321ac435c8015005e11bc318912b22a21bb480e4015802a00c41fd8015802a))) (q (q (ReplayFast.packedGroup 3 0x1c00286bd00260fcc00f8015005e007486680ef0c6e214c59c826500320cdc2b990010a36176c407925521b625fc3ba82db0e3a1c5450085570a6500760068009000e004c00a802f018618dc4298b3904ca006419b89b70ae60612006c00501d2001400680190012004c1f992750059003600280e90019006e0038013002a0074017400d801a001c004800500260fcc00a802f005a011c00d801d80a2013c05f401b81a63a3c28c88fd0249003600a802f000e15cc004800500260fcc006800b001e00b402390cd01a60cfc86d85db2001003e0748004801b001c0098015005e024405f800d00be01b4023823d04e2) (ReplayFast.packedGroup 2 0x4c1f980f7000e001493a801b0031001e0078007000a004c1f98015005e007405f8471001a008c008800b1d1e031c00b4011801a004c1f9800f0046034c002400b817e11c402e801100161c4c00bd2750031003600e80091d06003c0088013002a00bc05f8471001a002400b813322550076007800d0012)) (q (ReplayFast.packedGroup 1 0x1410482d30276096c00380db0009001e5288b770602001a000c0010009001e003820f0c7a056426380ed1175001e014832f098e2812002c00f0012) (ReplayFast.packedGroup 0 0x180050002276400082d7059a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42481 : (runProg 6 (evenMask 217) (s42481,get4 s42481 0) p42481).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [63] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 36] [15] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [63] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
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
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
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
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h69 h74 h75 h85 h98 h116 h117 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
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
  have u52 := (R u116 Z2628 116)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s42481 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3439,(R Z7307 u75 75),(R u1 Z4 1)⟩,⟨Z990,Z5018,Z990,Z990⟩,⟨Z1797,Z5731,Z1797,Z1797⟩,⟨(R u48 Z2459 48),Z6650,(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),Z3666,(R Z7418 u118 118),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1235 96),Z5152,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2004,Z5994,Z2004,Z2004⟩,⟨Z2818,Z6805,Z2818,Z2818⟩⟩,⟨⟨(R u74 Z504 74),Z3877,Z7542,(R u74 Z504 74)⟩,⟨Z1404,Z5287,Z1404,Z1404⟩,⟨(R u74 Z2172 74),(R Z6234 u75 75),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3031,Z6942,Z3031,Z3031⟩⟩,⟨⟨(R u74 Z704 74),Z4928,(R Z7724 u118 118),(R u74 Z704 74)⟩,⟨(R u96 Z1556 96),Z5506,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2326,Z6406,Z2326,Z2326⟩,⟨Z3234,Z7073,Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z153,Z3498,(R Z7329 u75 75),Z153⟩,⟨(R u116 Z1035 116),Z5053,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u98 Z1846 98),Z5814,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u112 Z2481 112),(R Z6715 u75 75),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R Z322 u3 3),Z3715,Z7457,(R Z322 u3 3)⟩,⟨Z1287,Z5199,Z1287,Z1287⟩,⟨Z2026,Z6043,Z2026,Z2026⟩,⟨(R Z2866 u52 52),Z6848,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z574,Z4771,Z7565,Z574⟩,⟨(R u32 Z1432 32),Z5330,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2209,(R Z6278 u75 75),Z2209,Z2209⟩,⟨Z3056,Z6964,Z3056,Z3056⟩⟩,⟨⟨Z749,Z4944,Z7779,Z749⟩,⟨(R u32 Z1582 32),Z5574,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2344,Z6448,Z2344,Z2344⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7093,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z175,Z3555,(R Z7370 u75 75),Z175⟩,⟨Z1133,Z5070,Z1133,Z1133⟩,⟨(R (R Z1897 u33 33) u53 53),Z5838,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u113 Z2613 113),Z6746,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z353,Z3824,(R Z7482 u118 118),Z353⟩,⟨(R Z1333 u10 10),Z5231,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u112 Z2067 112),Z6086,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2958,(R Z6875 u118 118),Z2958,Z2958⟩⟩,⟨⟨Z634,Z4824,Z7611,Z634⟩,⟨(R Z1487 u21 21),Z5358,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨(R u48 Z2247 48),Z6316,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R (R Z3126 u53 53) u57 57),Z7009,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4970,Z7802,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1635 32),Z5649,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2377 112),Z6574,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3328,(R Z7140 u118 118),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z218 u21 21),Z3618,(R Z7395 u75 75),(R Z218 u21 21)⟩,⟨(R u85 Z1188 85),Z5104,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u98 Z1968 98),Z5883,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u116 (R Z2680 u114 114) 116),Z6785,(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩⟩,⟨⟨Z405,Z3860,Z7514,Z405⟩,⟨Z1369,Z5262,Z1369,Z1369⟩,⟨(R Z2130 u97 97),Z6134,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R Z2993 u114 114),Z6898,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R Z665 u69 69),Z4905,(R Z7700 u118 118),(R Z665 u69 69)⟩,⟨Z1515,Z5390,Z1515,Z1515⟩,⟨(R u112 Z2285 112),Z6358,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3175,Z7033,Z3175,Z3175⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4995,Z7828,(R (R Z957 u3 3) u17 17)⟩,⟨(R u96 Z1656 96),Z5696,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2409 48),(R Z6612 u118 118),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3385,(R Z7165 u118 118),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3447,(R Z7313 u75 75),(R u1 Z36 1)⟩,⟨Z1016,Z5028,Z1016,Z1016⟩,⟨Z1809,Z5741,Z1809,Z1809⟩,⟨(R u48 Z2466 48),(R Z6680 u118 118),(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨(R Z299 u66 66),Z3672,Z7422,(R Z299 u66 66)⟩,⟨(R u96 Z1242 96),Z5178,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2014,Z6004,Z2014,Z2014⟩,⟨Z2830,(R Z6813 u118 118),Z2830,Z2830⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z3881,(R Z7547 u118 118),(R u74 (R Z510 u66 66) 74)⟩,⟨(R Z1410 u75 75),Z5298,(R Z1410 u75 75),(R Z1410 u75 75)⟩,⟨(R u98 (R u74 Z2180 74) 98),(R Z6242 u75 75),(R u98 (R u74 Z2180 74) 98),(R u98 (R u74 Z2180 74) 98)⟩,⟨Z3038,Z6948,Z3038,Z3038⟩⟩,⟨⟨Z724,Z4932,Z7728,Z724⟩,⟨(R u96 Z1560 96),Z5529,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2332,Z6418,Z2332,Z2332⟩,⟨Z3253,Z7078,Z3253,Z3253⟩⟩⟩,⟨⟨⟨Z157,Z3505,(R Z7345 u75 75),Z157⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5058,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u116 (R u98 Z1856 98) 116),Z5824,(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,⟨(R u112 Z2485 112),Z6724,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z332,Z3756,Z7461,Z332⟩,⟨(R Z1302 u81 81),Z5203,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u48 Z2038 48),Z6048,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2924 113),Z6853,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u74 Z605 74),Z4776,Z7581,(R u74 Z605 74)⟩,⟨(R u96 Z1446 96),Z5340,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2226,(R Z6286 u75 75),Z2226,Z2226⟩,⟨(R Z3078 u52 52),Z6969,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z770,Z4948,(R Z7788 u118 118),Z770⟩,⟨(R u96 Z1602 96),Z5581,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2348,Z6504,Z2348,Z2348⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7102 u118 118),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z187,Z3561,(R Z7375 u75 75),Z187⟩,⟨Z1154,Z5074,Z1154,Z1154⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z5856,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R u113 Z2617 113),(R Z6768 u75 75),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z366,Z3828,Z7487,Z366⟩,⟨Z1342,Z5236,Z1342,Z1342⟩,⟨(R u112 Z2074 112),Z6098,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2962,Z6879,Z2962,Z2962⟩⟩,⟨⟨(R Z641 u9 9),Z4848,Z7616,(R Z641 u9 9)⟩,⟨(R u85 Z1497 85),Z5365,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u48 Z2254 48),Z6324,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3144,Z7015,Z3144,Z3144⟩⟩,⟨⟨Z897,Z4974,(R Z7811 u118 118),Z897⟩,⟨(R u96 Z1644 96),Z5674,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2387 112),Z6586,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3337,(R Z7147 u118 118),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z258,Z3644,Z7402,Z258⟩,⟨Z1192,Z5133,Z1192,Z1192⟩,⟨Z1981,Z5951,Z1981,Z1981⟩,⟨Z2750,Z6790,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z449 65),Z3864,Z7519,(R u65 Z449 65)⟩,⟨Z1375,Z5266,Z1375,Z1375⟩,⟨(R Z2135 u97 97),Z6142,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R Z2998 u114 114),(R Z6923 u75 75),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R Z670 u69 69),Z4911,Z7705,(R Z670 u69 69)⟩,⟨(R u32 Z1522 32),Z5403,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2304,Z6369,Z2304,Z2304⟩,⟨Z3182,(R Z7054 u75 75),Z3182,Z3182⟩⟩,⟨⟨Z967,Z4999,(R Z7844 u118 118),Z967⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5701,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u112 Z2429 112),Z6618,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3397,Z7169,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3455,(R Z7318 u75 75),(R u65 Z117 65)⟩,⟨(R u116 Z1022 116),Z5033,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R Z1814 u97 97),Z5745,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u112 Z2473 112),Z6692,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z308,Z3699,(R Z7439 u118 118),Z308⟩,⟨Z1255,Z5186,Z1255,Z1255⟩,⟨Z2018,Z6016,Z2018,Z2018⟩,⟨(R Z2834 u117 117),Z6817,(R Z2834 u117 117),(R Z2834 u117 117)⟩⟩,⟨⟨Z522,Z3886,Z7551,Z522⟩,⟨(R u32 Z1414 32),Z5305,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2193,(R Z6258 u75 75),Z2193,Z2193⟩,⟨Z3044,(R Z6954 u118 118),Z3044,Z3044⟩⟩,⟨⟨Z738,Z4936,Z7769,Z738⟩,⟨(R u32 Z1574 32),Z5541,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2336,(R Z6430 u118 118),Z2336,Z2336⟩,⟨Z3259,Z7082,Z3259,Z3259⟩⟩⟩,⟨⟨⟨Z161,Z3514,(R Z7350 u75 75),Z161⟩,⟨Z1114,Z5062,Z1114,Z1114⟩,⟨(R u116 (R u98 Z1860 98) 116),Z5828,(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,⟨(R u50 (R u49 Z2527 49) 50),Z6734,(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩⟩,⟨⟨Z344,Z3761,Z7466,Z344⟩,⟨Z1307,Z5212,Z1307,Z1307⟩,⟨(R u48 Z2045 48),Z6066,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2933 113),Z6859,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z620,Z4781,(R Z7600 u118 118),Z620⟩,⟨(R u96 Z1456 96),Z5346,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2236,Z6294,Z2236,Z2236⟩,⟨(R u116 Z3086 116),Z6989,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z774,Z4952,Z7792,Z774⟩,⟨(R u96 Z1606 96),Z5586,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2359 48),(R Z6516 u118 118),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3320,Z7120,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3579,(R Z7381 u75 75),(R Z191 u66 66)⟩,⟨(R Z1172 u21 21),Z5078,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R Z1946 u34 34),Z5861,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u116 Z2671 116),(R (R Z6774 u75 75) u118 118),(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z378,Z3832,Z7493,Z378⟩,⟨(R u74 Z1349 74),Z5252,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6110,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u50 Z2966 50),Z6883,(R u50 Z2966 50),(R u50 Z2966 50)⟩⟩,⟨⟨Z647,Z4878,(R Z7625 u118 118),Z647⟩,⟨(R u85 Z1503 85),Z5373,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u48 Z2261 48),Z6336,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3155 u117 117),Z7020,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R Z904 u17 17),Z4979,Z7815,(R Z904 u17 17)⟩,⟨(R u96 Z1648 96),Z5683,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2401,Z6592,Z2401,Z2401⟩,⟨Z3352,Z7151,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z268,Z3651,Z7407,Z268⟩,⟨(R u32 Z1210 32),Z5140,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1990,Z5960,Z1990,Z1990⟩,⟨Z2795,Z6795,Z2795,Z2795⟩⟩,⟨⟨(R u74 Z488 74),Z3869,Z7532,(R u74 Z488 74)⟩,⟨Z1379,Z5271,Z1379,Z1379⟩,⟨(R Z2159 u10 10),Z6154,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3009,(R Z6930 u75 75),Z3009,Z3009⟩⟩,⟨⟨Z681,Z4920,Z7710,Z681⟩,⟨(R u32 Z1532 32),Z5416,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2311,Z6374,Z2311,Z2311⟩,⟨(R Z3208 u118 118),(R (R Z7063 u75 75) u118 118),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z979,Z5004,(R Z7848 u118 118),Z979⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5705,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2433 112),Z6628,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3427,(R Z7293 u75 75),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z3462,(R Z7324 u75 75),(R u65 Z130 65)⟩,⟨(R u116 Z1028 116),Z5042,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1825,Z5788,Z1825,Z1825⟩,⟨(R u112 Z2477 112),Z6708,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z315,Z3706,Z7443,Z315⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5195,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2022,Z6030,Z2022,Z2022⟩,⟨(R Z2839 u117 117),(R Z6834 u118 118),(R Z2839 u117 117),(R Z2839 u117 117)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4756,Z7561,(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1425 32),Z5317,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2203,(R Z6266 u75 75),Z2203,Z2203⟩,⟨Z3049,Z6958,Z3049,Z3049⟩⟩,⟨⟨Z742,Z4940,Z7774,Z742⟩,⟨(R u32 Z1578 32),Z5563,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2340,Z6440,Z2340,Z2340⟩,⟨Z3264,Z7088,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3530,(R Z7363 u75 75),(R Z165 u3 3)⟩,⟨(R u85 Z1124 85),Z5066,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R (R Z1892 u33 33) u53 53),Z5834,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u116 (R u113 Z2603 113) 116),Z6741,(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩⟩,⟨⟨(R Z348 u69 69),Z3810,Z7472,(R Z348 u69 69)⟩,⟨Z1314,Z5225,Z1314,Z1314⟩,⟨(R u112 Z2058 112),Z6071,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2939 113),Z6865,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z627,Z4820,(R Z7607 u118 118),Z627⟩,⟨Z1472,Z5353,Z1472,Z1472⟩,⟨(R Z2240 u75 75),Z6300,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3108,Z7002,Z3108,Z3108⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4966,(R Z7798 u118 118),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1628 32),Z5630,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2363 48),Z6528,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3324,Z7125,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3614,(R (R Z7391 u75 75) u118 118),(R u1 Z201 1)⟩,⟨Z1181,Z5085,Z1181,Z1181⟩,⟨(R u98 Z1955 98),Z5869,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u116 (R Z2675 u114 114) 116),Z6779,(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩⟩,⟨⟨Z383,Z3856,Z7498,Z383⟩,⟨Z1355,Z5258,Z1355,Z1355⟩,⟨Z2110,Z6118,Z2110,Z2110⟩,⟨Z2984,Z6890,Z2984,Z2984⟩⟩,⟨⟨Z656,Z4900,Z7631,Z656⟩,⟨(R u85 Z1509 85),Z5377,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨(R u112 Z2275 112),Z6344,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3163,(R Z7029 u118 118),Z3163,Z3163⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z4991,(R Z7824 u118 118),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1652 96),Z5692,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2405 48),Z6600,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3373,Z7156,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z287,Z3660,Z7412,Z287⟩,⟨(R u32 Z1219 32),Z5144,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1996,Z5974,Z1996,Z1996⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z6801 u118 118),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨(R u74 Z495 74),Z3873,Z7537,(R u74 Z495 74)⟩,⟨Z1388,Z5277,Z1388,Z1388⟩,⟨(R u98 Z2167 98),Z6162,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R (R Z3023 u51 51) u57 57),Z6935,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z695,Z4924,Z7715,Z695⟩,⟨(R u96 Z1546 96),Z5473,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2315,Z6394,Z2315,Z2315⟩,⟨Z3224,(R Z7067 u75 75),Z3224,Z3224⟩⟩,⟨⟨(R Z985 u81 81),Z5014,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5724,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2437 112),Z6642,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3433,(R Z7299 u75 75),Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),Z3443,(R Z7309 u75 75),(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33)⟩,⟨Z992,Z5019,Z992,Z992⟩,⟨Z1798,Z5733,Z1798,Z1798⟩,⟨(R u48 Z2461 48),Z6652,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z3668,Z7419,(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1236 96),Z5157,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2007,Z5996,Z2007,Z2007⟩,⟨Z2821,Z6807,Z2821,Z2821⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z3878,Z7543,(R u74 (R Z506 u66 66) 74)⟩,⟨(R Z1407 u75 75),Z5289,(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨(R u98 Z2176 98),(R Z6236 u75 75),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3032,Z6943,Z3032,Z3032⟩⟩,⟨⟨(R u74 Z714 74),Z4929,(R Z7725 u118 118),(R u74 Z714 74)⟩,⟨(R u96 Z1557 96),Z5508,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2327,Z6408,Z2327,Z2327⟩,⟨Z3235,Z7074,Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z154,Z3500,(R Z7330 u75 75),Z154⟩,⟨Z1036,Z5055,Z1036,Z1036⟩,⟨(R u116 (R u98 Z1847 98) 116),Z5815,(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨(R u112 Z2482 112),Z6716,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R Z323 u3 3),Z3716,Z7458,(R Z323 u3 3)⟩,⟨Z1292,Z5200,Z1292,Z1292⟩,⟨Z2027,Z6044,Z2027,Z2027⟩,⟨(R u116 Z2872 116),Z6849,(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩,⟨⟨(R Z588 u10 10),Z4772,Z7566,(R Z588 u10 10)⟩,⟨(R u96 Z1440 96),Z5332,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2210,(R Z6280 u75 75),Z2210,Z2210⟩,⟨(R Z3074 u52 52),(R Z6966 u118 118),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z764,Z4945,Z7780,Z764⟩,⟨(R u96 Z1599 96),Z5576,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2345,Z6498,Z2345,Z2345⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7094,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z176,Z3557,(R (R Z7372 u75 75) u118 118),Z176⟩,⟨Z1138,Z5071,Z1138,Z1138⟩,⟨Z1899,Z5849,Z1899,Z1899⟩,⟨(R u113 Z2614 113),(R Z6764 u75 75),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z354,Z3825,Z7483,Z354⟩,⟨(R u74 Z1336 74),Z5232,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u112 Z2070 112),Z6092,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2959,(R Z6876 u118 118),Z2959,Z2959⟩⟩,⟨⟨Z638,Z4825,(R Z7613 u118 118),Z638⟩,⟨(R Z1488 u21 21),Z5360,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u48 Z2248 48),Z6318,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z7011 u118 118),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4971,(R Z7808 u118 118),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1636 32),Z5658,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2378 112),Z6576,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3331,Z7142,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z247,Z3619,(R Z7396 u75 75),Z247⟩,⟨(R u85 Z1189 85),Z5110,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R Z1974 u118 118),(R Z5934 u118 118),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u50 Z2745 50),Z6786,(R u50 Z2745 50),(R u50 Z2745 50)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3861,Z7515,(R u74 (R u65 Z437 65) 74)⟩,⟨Z1371,Z5263,Z1371,Z1371⟩,⟨(R Z2131 u97 97),Z6136,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R Z2994 u114 114),Z6899,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R Z666 u69 69),Z4907,Z7701,(R Z666 u69 69)⟩,⟨Z1519,Z5391,Z1519,Z1519⟩,⟨(R u112 Z2286 112),Z6359,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3176,Z7034,Z3176,Z3176⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4996,Z7830,(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1657 96),Z5697,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2410 48),Z6613,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3393,(R Z7166 u118 118),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3451,(R (R Z7315 u75 75) u118 118),(R u1 Z38 1)⟩,⟨Z1017,Z5029,Z1017,Z1017⟩,⟨Z1811,Z5742,Z1811,Z1811⟩,⟨(R u48 Z2467 48),(R Z6684 u118 118),(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z300,Z3675,Z7435,Z300⟩,⟨(R u96 Z1244 96),Z5183,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2015,(R Z6010 u118 118),Z2015,Z2015⟩,⟨Z2831,Z6814,Z2831,Z2831⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z3883,Z7548,(R u74 (R Z511 u66 66) 74)⟩,⟨(R Z1411 u75 75),Z5302,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u98 (R u74 Z2182 74) 98),(R Z6244 u75 75),(R u98 (R u74 Z2182 74) 98),(R u98 (R u74 Z2182 74) 98)⟩,⟨Z3041,Z6950,Z3041,Z3041⟩⟩,⟨⟨Z735,Z4933,Z7729,Z735⟩,⟨(R u96 Z1561 96),Z5531,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2333,Z6420,Z2333,Z2333⟩,⟨Z3254,Z7079,Z3254,Z3254⟩⟩⟩,⟨⟨⟨Z158,Z3506,(R Z7346 u75 75),Z158⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5059,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u98 Z1857 98),Z5825,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u112 Z2487 112),(R Z6726 u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z333,Z3758,(R Z7463 u118 118),Z333⟩,⟨(R Z1304 u81 81),Z5205,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u48 Z2039 48),Z6050,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2927 113),Z6854,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u74 Z606 74),Z4778,(R Z7583 u118 118),(R u74 Z606 74)⟩,⟨(R u96 Z1450 96),Z5342,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2227,(R Z6288 u75 75),Z2227,Z2227⟩,⟨(R u116 Z3080 116),Z6970,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨(R Z771 u75 75),Z4949,(R Z7789 u118 118),(R Z771 u75 75)⟩,⟨(R u96 Z1603 96),Z5583,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2349 48),Z6506,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3317,Z7104,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3564,(R (R Z7378 u75 75) u118 118),(R Z188 u66 66)⟩,⟨Z1165,Z5075,Z1165,Z1165⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z5857,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R u116 Z2660 116),(R Z6770 u75 75),(R u116 Z2660 116),(R u116 Z2660 116)⟩⟩,⟨⟨Z374,Z3829,Z7488,Z374⟩,⟨(R u74 Z1343 74),Z5237,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2083,Z6100,Z2083,Z2083⟩,⟨(R u50 Z2963 50),Z6880,(R u50 Z2963 50),(R u50 Z2963 50)⟩⟩,⟨⟨(R Z643 u9 9),Z4854,Z7617,(R Z643 u9 9)⟩,⟨Z1499,Z5366,Z1499,Z1499⟩,⟨(R u48 Z2255 48),(R Z6330 u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3150,(R Z7017 u118 118),Z3150,Z3150⟩⟩,⟨⟨(R u50 Z898 50),Z4976,Z7812,(R u50 Z898 50)⟩,⟨(R u96 Z1645 96),Z5679,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2388 112),Z6587,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3339,Z7148,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z261,Z3645,Z7403,Z261⟩,⟨Z1193,Z5135,Z1193,Z1193⟩,⟨Z1983,Z5954,Z1983,Z1983⟩,⟨Z2754,Z6791,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z450 65),Z3866,Z7520,(R u65 Z450 65)⟩,⟨Z1376,Z5267,Z1376,Z1376⟩,⟨Z2136,Z6144,Z2136,Z2136⟩,⟨Z2999,(R Z6925 u75 75),Z2999,Z2999⟩⟩,⟨⟨Z671,Z4913,(R Z7707 u118 118),Z671⟩,⟨(R u32 Z1523 32),Z5405,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2305,Z6370,Z2305,Z2305⟩,⟨Z3184,(R Z7055 u75 75),Z3184,Z3184⟩⟩,⟨⟨Z968,Z5000,(R Z7845 u118 118),Z968⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z5702,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R u112 Z2430 112),Z6622,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3399,Z7170,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3456,(R Z7319 u75 75),(R u65 Z118 65)⟩,⟨(R u116 Z1024 116),Z5034,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R Z1815 u97 97),Z5746,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u112 Z2474 112),Z6696,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z309,Z3701,Z7440,Z309⟩,⟨(R (R Z1275 u9 9) u17 17),Z5189,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2019,Z6020,Z2019,Z2019⟩,⟨(R Z2835 u117 117),Z6830,(R Z2835 u117 117),(R Z2835 u117 117)⟩⟩,⟨⟨Z531,Z4739,(R Z7557 u118 118),Z531⟩,⟨(R u32 Z1419 32),Z5306,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2198,(R Z6260 u75 75),Z2198,Z2198⟩,⟨Z3046,Z6955,Z3046,Z3046⟩⟩,⟨⟨Z739,Z4937,(R Z7771 u118 118),Z739⟩,⟨(R u32 Z1575 32),Z5551,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2337,(R Z6432 u118 118),Z2337,Z2337⟩,⟨Z3260,Z7084,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3515,(R Z7351 u75 75),(R Z162 u3 3)⟩,⟨(R Z1116 u21 21),Z5063,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1871,Z5829,Z1871,Z1871⟩,⟨(R u50 (R u49 Z2529 49) 50),Z6737,(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩⟩,⟨⟨Z345,Z3762,(R Z7469 u118 118),Z345⟩,⟨Z1309,Z5216,Z1309,Z1309⟩,⟨(R u48 Z2047 48),Z6068,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2934 113),Z6860,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z621,Z4782,Z7602,Z621⟩,⟨(R u96 Z1457 96),Z5347,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2237 u75 75),Z6295,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R u116 Z3092 116),Z6990,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R Z775 u75 75),Z4956,Z7793,(R Z775 u75 75)⟩,⟨(R u96 Z1607 96),Z5597,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2360 48),Z6520,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3321,Z7121,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3589,(R (R Z7388 u75 75) u118 118),(R Z193 u66 66)⟩,⟨(R u85 Z1175 85),Z5080,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z1950 u34 34),Z5862,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u116 Z2672 116),(R Z6775 u75 75),(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z379,Z3852,Z7494,Z379⟩,⟨(R u74 Z1350 74),Z5253,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6112,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2975,Z6886,Z2975,Z2975⟩⟩,⟨⟨Z648,Z4880,(R Z7626 u118 118),Z648⟩,⟨Z1505,Z5374,Z1505,Z1505⟩,⟨(R u112 Z2269 112),Z6338,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3156 u117 117),Z7021,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z920,Z4981,Z7816,Z920⟩,⟨(R u96 Z1649 96),Z5684,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2402 48),Z6594,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3357,(R Z7153 u118 118),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z269,Z3654,Z7408,Z269⟩,⟨(R u32 Z1215 32),Z5141,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1993,(R Z5966 u75 75),Z1993,Z1993⟩,⟨Z2796,Z6797,Z2796,Z2796⟩⟩,⟨⟨(R u74 Z489 74),Z3870,(R Z7534 u118 118),(R u74 Z489 74)⟩,⟨Z1380,Z5272,Z1380,Z1380⟩,⟨(R (R Z2161 u10 10) u34 34),Z6156,(R (R Z2161 u10 10) u34 34),(R (R Z2161 u10 10) u34 34)⟩,⟨Z3018,(R Z6931 u75 75),Z3018,Z3018⟩⟩,⟨⟨(R Z692 u10 10),Z4921,Z7711,(R Z692 u10 10)⟩,⟨(R u32 Z1533 32),Z5417,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2312,(R Z6384 u118 118),Z2312,Z2312⟩,⟨(R Z3210 u118 118),(R Z7064 u75 75),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z981,Z5006,Z7849,Z981⟩,⟨Z1765,Z5706,Z1765,Z1765⟩,⟨(R u112 Z2434 112),(R Z6634 u118 118),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3428,(R Z7294 u75 75),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R Z139 u75 75),Z3463,(R Z7325 u75 75),(R Z139 u75 75)⟩,⟨Z1029,Z5044,Z1029,Z1029⟩,⟨(R Z1843 u52 52),Z5791,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2478 112),Z6710,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z316,Z3708,Z7453,Z316⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5196,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2023,Z6032,Z2023,Z2023⟩,⟨Z2840,Z6835,Z2840,Z2840⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4757,Z7562,(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1426 32),Z5319,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2204,(R Z6268 u75 75),Z2204,Z2204⟩,⟨Z3050,Z6960,Z3050,Z3050⟩⟩,⟨⟨Z743,Z4941,Z7775,Z743⟩,⟨(R u32 Z1579 32),Z5564,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2341,Z6442,Z2341,Z2341⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7090 u118 118),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z172,Z3531,(R (R Z7365 u75 75) u118 118),Z172⟩,⟨(R u85 Z1126 85),Z5067,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R Z1893 u33 33),Z5835,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u116 (R u113 Z2604 113) 116),(R Z6743 u118 118),(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩⟩,⟨⟨(R Z349 u69 69),Z3820,(R Z7479 u118 118),(R Z349 u69 69)⟩,⟨Z1316,Z5227,Z1316,Z1316⟩,⟨(R u112 Z2061 112),Z6074,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2942,Z6866,Z2942,Z2942⟩⟩,⟨⟨Z628,Z4821,Z7608,Z628⟩,⟨Z1476,Z5355,Z1476,Z1476⟩,⟨(R Z2241 u75 75),Z6306,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3109,(R Z7004 u118 118),Z3109,Z3109⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4967,Z7799,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1629 32),Z5638,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2364 48),Z6532,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3325,Z7126,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3615,(R Z7392 u75 75),(R u1 Z205 1)⟩,⟨(R u85 Z1185 85),Z5086,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u98 Z1957 98),Z5870,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u116 (R Z2676 u114 114) 116),Z6780,(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩⟩,⟨⟨Z385,Z3857,Z7499,Z385⟩,⟨Z1360,Z5259,Z1360,Z1360⟩,⟨Z2121,Z6120,Z2121,Z2121⟩,⟨Z2985,Z6892,Z2985,Z2985⟩⟩,⟨⟨Z657,Z4901,Z7632,Z657⟩,⟨(R u85 Z1510 85),Z5379,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u112 Z2279 112),Z6346,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3164,(R Z7030 u118 118),Z3164,Z3164⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z4992,(R Z7825 u118 118),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1653 96),Z5693,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2406 48),Z6602,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3375,Z7157,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z288,Z3661,Z7414,Z288⟩,⟨(R u32 Z1221 32),Z5145,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1997,Z5978,Z1997,Z1997⟩,⟨(R (R Z2810 u51 51) u53 53),Z6802,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R u74 Z497 74),Z3874,Z7538,(R u74 Z497 74)⟩,⟨Z1395,Z5279,Z1395,Z1395⟩,⟨(R u74 Z2169 74),Z6164,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6937,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z697 u10 10),Z4925,Z7716,(R Z697 u10 10)⟩,⟨(R u96 Z1547 96),Z5480,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2316,Z6396,Z2316,Z2316⟩,⟨Z3226,Z7068,Z3226,Z3226⟩⟩,⟨⟨(R Z986 u81 81),Z5015,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5726,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2456 48),Z6644,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3434,(R Z7300 u75 75),Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3445,(R Z7311 u75 75),(R u65 Z25 65)⟩,⟨(R Z1014 u52 52),Z5020,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1800,Z5738,Z1800,Z1800⟩,⟨(R u48 Z2462 48),(R Z6676 u118 118),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z3670,Z7420,(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1238 96),Z5164,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2009,Z5998,Z2009,Z2009⟩,⟨Z2822,Z6809,Z2822,Z2822⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z3879,Z7544,(R u74 (R Z507 u66 66) 74)⟩,⟨Z1408,Z5291,Z1408,Z1408⟩,⟨(R u98 (R u74 Z2177 74) 98),(R Z6238 u75 75),(R u98 (R u74 Z2177 74) 98),(R u98 (R u74 Z2177 74) 98)⟩,⟨Z3035,Z6944,Z3035,Z3035⟩⟩,⟨⟨(R u74 Z715 74),Z4930,(R Z7726 u118 118),(R u74 Z715 74)⟩,⟨(R u96 Z1558 96),Z5524,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2329,Z6414,Z2329,Z2329⟩,⟨Z3236,Z7075,Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z155,Z3501,(R Z7331 u75 75),Z155⟩,⟨(R u85 Z1070 85),Z5056,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u98 Z1848 98),Z5816,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u112 Z2483 112),Z6720,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R Z326 u3 3),Z3733,Z7459,(R Z326 u3 3)⟩,⟨Z1293,Z5201,Z1293,Z1293⟩,⟨Z2028,Z6046,Z2028,Z2028⟩,⟨(R Z2890 u118 118),(R Z6851 u118 118),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z590,Z4773,Z7579,Z590⟩,⟨(R u96 Z1444 96),Z5334,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2217,(R Z6282 u75 75),Z2217,Z2217⟩,⟨Z3075,Z6967,Z3075,Z3075⟩⟩,⟨⟨Z765,Z4946,Z7781,Z765⟩,⟨(R u96 Z1600 96),Z5577,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2346,Z6500,Z2346,Z2346⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7099,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z177,Z3559,(R Z7373 u75 75),Z177⟩,⟨(R Z1147 u118 118),Z5072,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R (R Z1919 u69 69) u97 97),Z5854,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u113 Z2615 113),(R Z6765 u75 75),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z359,Z3826,Z7484,Z359⟩,⟨(R u74 Z1339 74),Z5233,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u112 Z2071 112),Z6094,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u50 Z2960 50),(R Z6877 u118 118),(R u50 Z2960 50),(R u50 Z2960 50)⟩⟩,⟨⟨(R Z639 u9 9),Z4840,Z7614,(R Z639 u9 9)⟩,⟨Z1489,Z5362,Z1489,Z1489⟩,⟨(R u48 Z2249 48),Z6320,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R Z3130 u53 53) u57 57),Z7013,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4972,(R Z7809 u118 118),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1642 32),Z5661,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2385 112),(R Z6582 u118 118),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3333,Z7143,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z249,Z3620,Z7398,Z249⟩,⟨(R u85 Z1190 85),Z5127,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z1977,Z5938,Z1977,Z1977⟩,⟨Z2748,(R Z6788 u118 118),Z2748,Z2748⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z3862,(R Z7517 u118 118),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1372,Z5264,Z1372,Z1372⟩,⟨(R Z2133 u97 97),Z6138,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R Z2996 u114 114),(R Z6918 u75 75),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R Z668 u69 69),Z4909,Z7702,(R Z668 u69 69)⟩,⟨(R u32 Z1520 32),Z5394,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2287 112),Z6366,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3177,Z7035,Z3177,Z3177⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4997,Z7831,(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1658 96),Z5699,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2411 48),Z6614,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3394,Z7167,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3452,(R Z7316 u75 75),(R u1 Z41 1)⟩,⟨Z1018,Z5030,Z1018,Z1018⟩,⟨(R Z1812 u97 97),Z5743,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u48 Z2471 48),(R Z6686 u118 118),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z303,Z3677,Z7436,Z303⟩,⟨(R u96 Z1245 96),Z5184,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2016,(R Z6012 u118 118),Z2016,Z2016⟩,⟨Z2832,Z6815,Z2832,Z2832⟩⟩,⟨⟨Z518,Z3884,Z7549,Z518⟩,⟨(R Z1412 u75 75),Z5303,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨Z2189,(R Z6250 u75 75),Z2189,Z2189⟩,⟨Z3042,Z6951,Z3042,Z3042⟩⟩,⟨⟨Z736,Z4934,Z7730,Z736⟩,⟨Z1572,Z5537,Z1572,Z1572⟩,⟨Z2334,Z6422,Z2334,Z2334⟩,⟨Z3255,Z7080,Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z159,Z3510,(R (R Z7348 u75 75) u118 118),Z159⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5060,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u116 (R u98 Z1858 98) 116),Z5826,(R u116 (R u98 Z1858 98) 116),(R u116 (R u98 Z1858 98) 116)⟩,⟨(R u113 Z2512 113),Z6728,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z336,Z3759,Z7464,Z336⟩,⟨(R Z1305 u81 81),Z5206,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨(R u48 Z2041 48),Z6052,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2928 113),Z6856,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z616 u75 75),Z4779,Z7585,(R Z616 u75 75)⟩,⟨(R u96 Z1451 96),Z5344,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2229,(R Z6290 u75 75),Z2229,Z2229⟩,⟨Z3081,Z6985,Z3081,Z3081⟩⟩,⟨⟨(R Z772 u75 75),Z4950,(R Z7790 u118 118),(R Z772 u75 75)⟩,⟨(R u96 Z1604 96),Z5584,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2351 48),Z6508,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3318,Z7105,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3566,(R Z7379 u75 75),(R Z189 u66 66)⟩,⟨Z1167,Z5076,Z1167,Z1167⟩,⟨Z1924,Z5859,Z1924,Z1924⟩,⟨(R u116 Z2662 116),(R Z6771 u75 75),(R u116 Z2662 116),(R u116 Z2662 116)⟩⟩,⟨⟨Z375,Z3830,Z7490,Z375⟩,⟨(R u74 Z1347 74),Z5242,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2084,(R Z6106 u75 75),Z2084,Z2084⟩,⟨(R u50 Z2964 50),Z6881,(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨(R Z644 u9 9),Z4868,(R Z7623 u118 118),(R Z644 u9 9)⟩,⟨(R u85 Z1500 85),Z5367,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u48 Z2259 48),(R Z6332 u118 118),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3152 u117 117),Z7018,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R u50 Z899 50),Z4977,Z7813,(R u50 Z899 50)⟩,⟨(R u96 Z1646 96),Z5681,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2389 112),Z6588,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3341,Z7149,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z262,Z3647,Z7404,Z262⟩,⟨Z1199,Z5137,Z1199,Z1199⟩,⟨Z1984,Z5956,Z1984,Z1984⟩,⟨(R Z2758 u53 53),Z6792,(R Z2758 u53 53),(R Z2758 u53 53)⟩⟩,⟨⟨(R u65 Z452 65),Z3867,Z7521,(R u65 Z452 65)⟩,⟨Z1377,Z5268,Z1377,Z1377⟩,⟨Z2142,(R Z6150 u118 118),Z2142,Z2142⟩,⟨Z3005,(R (R Z6927 u75 75) u118 118),Z3005,Z3005⟩⟩,⟨⟨Z679,Z4915,Z7708,Z679⟩,⟨(R u32 Z1530 32),Z5407,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2306,Z6371,Z2306,Z2306⟩,⟨(R Z3206 u118 118),(R Z7059 u75 75),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z970,Z5001,(R Z7846 u118 118),Z970⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z5703,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2431 112),Z6624,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3424,Z7171,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3458,(R Z7321 u75 75),(R u65 Z126 65)⟩,⟨(R u116 Z1025 116),Z5035,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R Z1817 u97 97),Z5749,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u112 Z2475 112),Z6700,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z310,Z3703,Z7441,Z310⟩,⟨(R (R Z1276 u17 17) u57 57),Z5193,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨Z2020,Z6022,Z2020,Z2020⟩,⟨(R Z2836 u117 117),Z6831,(R Z2836 u117 117),(R Z2836 u117 117)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4745,(R Z7559 u118 118),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1420 32),Z5309,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2200,(R Z6262 u75 75),Z2200,Z2200⟩,⟨Z3047,Z6956,Z3047,Z3047⟩⟩,⟨⟨Z740,Z4938,Z7772,Z740⟩,⟨(R u32 Z1576 32),Z5560,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2338,Z6434,Z2338,Z2338⟩,⟨Z3261,Z7086,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3527,(R Z7352 u75 75),(R Z163 u3 3)⟩,⟨Z1121,Z5064,Z1121,Z1121⟩,⟨Z1873,Z5830,Z1873,Z1873⟩,⟨(R u50 (R u49 Z2531 49) 50),Z6739,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩⟩,⟨⟨Z346,Z3763,Z7470,Z346⟩,⟨Z1311,Z5217,Z1311,Z1311⟩,⟨(R u48 Z2048 48),Z6069,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2936 113),Z6861,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z622,Z4783,Z7603,Z622⟩,⟨(R u96 Z1458 96),Z5349,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2238 u75 75),Z6296,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3101,Z6991,Z3101,Z3101⟩⟩,⟨⟨Z777,Z4958,Z7794,Z777⟩,⟨(R u96 Z1608 96),Z5603,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2361 48),Z6524,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3322,(R Z7123 u118 118),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3595,(R (R Z7389 u75 75) u118 118),(R u1 Z195 1)⟩,⟨(R u85 Z1177 85),Z5082,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u98 Z1951 98),Z5865,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u116 Z2673 116),(R Z6776 u75 75),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z380,Z3854,(R Z7496 u118 118),Z380⟩,⟨(R u74 Z1352 74),Z5255,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6114,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2978,Z6887,Z2978,Z2978⟩⟩,⟨⟨Z650,Z4882,Z7627,Z650⟩,⟨(R u85 Z1506 85),Z5375,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u112 Z2273 112),Z6340,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3157 u117 117),(R Z7027 u118 118),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4983,Z7817,(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1650 96),Z5685,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2403 48),Z6596,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3363,Z7154,Z3363,Z3363⟩⟩⟩,⟨⟨⟨Z270,Z3656,Z7409,Z270⟩,⟨(R u32 Z1216 32),Z5142,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1994,(R Z5968 u75 75),Z1994,Z1994⟩,⟨Z2797,Z6798,Z2797,Z2797⟩⟩,⟨⟨(R u74 Z491 74),Z3871,Z7535,(R u74 Z491 74)⟩,⟨Z1383,Z5274,Z1383,Z1383⟩,⟨(R (R Z2162 u10 10) u34 34),Z6158,(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,⟨(R (R Z3020 u51 51) u57 57),Z6932,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R Z693 u10 10),Z4922,(R Z7713 u118 118),(R Z693 u10 10)⟩,⟨(R u32 Z1534 32),Z5453,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2313,Z6388,Z2313,Z2313⟩,⟨Z3211,(R Z7065 u75 75),Z3211,Z3211⟩⟩,⟨⟨(R Z983 u81 81),Z5007,Z7850,(R Z983 u81 81)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5707,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2435 112),(R Z6636 u118 118),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3430,(R Z7296 u75 75),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3465,(R (R Z7327 u75 75) u118 118),Z141⟩,⟨(R u116 Z1030 116),Z5046,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R Z1844 u34 34) u52 52),Z5801,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u112 Z2479 112),Z6712,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z320,Z3710,Z7454,Z320⟩,⟨Z1281,Z5197,Z1281,Z1281⟩,⟨Z2024,(R Z6038 u75 75),Z2024,Z2024⟩,⟨(R Z2861 u52 52),Z6836,(R Z2861 u52 52),(R Z2861 u52 52)⟩⟩,⟨⟨Z565,Z4763,Z7563,Z565⟩,⟨(R u32 Z1430 32),Z5327,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2205,(R (R Z6274 u75 75) u118 118),Z2205,Z2205⟩,⟨Z3051,Z6962,Z3051,Z3051⟩⟩,⟨⟨Z747,Z4942,(R Z7777 u118 118),Z747⟩,⟨(R u32 Z1580 32),Z5565,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2342,Z6444,Z2342,Z2342⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7091,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z173,Z3533,(R Z7366 u75 75),Z173⟩,⟨(R u85 Z1127 85),Z5068,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R (R Z1894 u33 33) u53 53),Z5836,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u116 (R u113 Z2605 113) 116),Z6744,(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩⟩,⟨⟨(R Z350 u69 69),Z3821,(R Z7480 u118 118),(R Z350 u69 69)⟩,⟨(R Z1328 u10 10),Z5229,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u112 Z2064 112),Z6076,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2946,Z6867,Z2946,Z2946⟩⟩,⟨⟨Z632,Z4822,Z7609,Z632⟩,⟨Z1482,Z5356,Z1482,Z1482⟩,⟨Z2242,Z6308,Z2242,Z2242⟩,⟨Z3115,Z7006,Z3115,Z3115⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4968,Z7800,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1632 32),Z5641,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2375 112),Z6570,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3326,Z7137,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3616,(R Z7393 u75 75),(R u1 Z207 1)⟩,⟨(R u85 Z1186 85),Z5097,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1959,Z5871,Z1959,Z1959⟩,⟨(R u116 (R Z2677 u114 114) 116),Z6782,(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩⟩,⟨⟨Z403,Z3858,Z7500,Z403⟩,⟨Z1363,Z5260,Z1363,Z1363⟩,⟨Z2122,Z6126,Z2122,Z2122⟩,⟨Z2988,Z6893,Z2988,Z2988⟩⟩,⟨⟨Z660,Z4903,Z7697,Z660⟩,⟨Z1511,Z5380,Z1511,Z1511⟩,⟨(R u112 Z2280 112),Z6348,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3165,Z7031,Z3165,Z3165⟩⟩,⟨⟨Z936,Z4993,(R Z7826 u118 118),Z936⟩,⟨(R u96 Z1654 96),Z5694,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2407 48),Z6604,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3380,(R Z7163 u118 118),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z289,Z3663,Z7415,Z289⟩,⟨(R u96 Z1229 96),Z5146,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1998,Z5980,Z1998,Z1998⟩,⟨(R Z2812 u51 51),Z6803,(R Z2812 u51 51),(R Z2812 u51 51)⟩⟩,⟨⟨(R u74 Z498 74),Z3875,Z7539,(R u74 Z498 74)⟩,⟨Z1397,Z5284,Z1397,Z1397⟩,⟨(R u98 Z2170 98),Z6166,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3026,Z6939,Z3026,Z3026⟩⟩,⟨⟨(R u74 Z702 74),Z4926,Z7717,(R u74 Z702 74)⟩,⟨(R u96 Z1548 96),Z5501,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2318,Z6398,Z2318,Z2318⟩,⟨Z3228,Z7069,Z3228,Z3228⟩⟩,⟨⟨(R Z988 u81 81),Z5016,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5727,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2457 48),Z6646,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3436,(R (R Z7302 u75 75) u118 118),Z3436,Z3436⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),Z3446,(R Z7312 u75 75),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97)⟩,⟨(R Z1015 u52 52),Z5021,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1801,Z5740,Z1801,Z1801⟩,⟨(R u48 Z2463 48),(R Z6678 u118 118),(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z3671,Z7421,(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1241 96),Z5167,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2010,Z6002,Z2010,Z2010⟩,⟨Z2823,Z6811,Z2823,Z2823⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z3880,Z7545,(R u74 (R Z509 u66 66) 74)⟩,⟨(R Z1409 u75 75),Z5293,(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨(R u98 Z2179 98),(R Z6240 u75 75),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3037,Z6946,Z3037,Z3037⟩⟩,⟨⟨Z721,Z4931,Z7727,Z721⟩,⟨(R u96 Z1559 96),Z5526,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2330,Z6416,Z2330,Z2330⟩,⟨Z3248,(R Z7077 u118 118),Z3248,Z3248⟩⟩⟩,⟨⟨⟨Z156,Z3503,(R Z7344 u75 75),Z156⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5057,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u116 Z1854 116),Z5823,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u112 Z2484 112),Z6722,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z331,Z3735,Z7460,Z331⟩,⟨(R Z1301 u81 81),Z5202,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨Z2029,Z6047,Z2029,Z2029⟩,⟨(R u113 Z2921 113),Z6852,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z591 u10 10),Z4775,Z7580,(R Z591 u10 10)⟩,⟨(R u96 Z1445 96),Z5337,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2223,(R Z6284 u75 75),Z2223,Z2223⟩,⟨(R Z3077 u52 52),Z6968,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z766,Z4947,(R Z7787 u118 118),Z766⟩,⟨(R u96 Z1601 96),Z5580,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2347,Z6502,Z2347,Z2347⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7100,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z186,Z3560,(R Z7374 u75 75),Z186⟩,⟨Z1148,Z5073,Z1148,Z1148⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z5855,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R u113 Z2616 113),(R Z6766 u75 75),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z360,Z3827,Z7486,Z360⟩,⟨(R u74 Z1341 74),Z5234,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u112 Z2073 112),Z6096,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u50 Z2961 50),Z6878,(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨(R Z640 u9 9),Z4843,Z7615,(R Z640 u9 9)⟩,⟨(R Z1490 u21 21),Z5363,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2253 48),Z6322,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R (R Z3131 u53 53) u57 57),Z7014,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z883,Z4973,(R Z7810 u118 118),Z883⟩,⟨(R u96 Z1643 96),Z5671,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2386 112),(R Z6584 u118 118),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3335,Z7145,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z256,Z3642,Z7400,Z256⟩,⟨Z1191,Z5132,Z1191,Z1191⟩,⟨Z1978,Z5942,Z1978,Z1978⟩,⟨Z2749,Z6789,Z2749,Z2749⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3863,Z7518,(R u74 (R u65 Z441 65) 74)⟩,⟨Z1374,Z5265,Z1374,Z1374⟩,⟨(R Z2134 u97 97),Z6140,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R Z2997 u114 114),(R Z6919 u75 75),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R Z669 u69 69),Z4910,Z7703,(R Z669 u69 69)⟩,⟨(R u32 Z1521 32),Z5397,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2295,Z6368,Z2295,Z2295⟩,⟨Z3181,Z7036,Z3181,Z3181⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4998,(R Z7843 u118 118),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u98 Z1749 98),Z5700,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2428 112),Z6616,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3395,Z7168,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3454,(R Z7317 u75 75),(R u65 Z115 65)⟩,⟨(R u116 Z1019 116),Z5031,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R Z1813 u97 97),Z5744,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u112 Z2472 112),(R Z6688 u118 118),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z304,Z3680,Z7437,Z304⟩,⟨Z1254,Z5185,Z1254,Z1254⟩,⟨Z2017,Z6014,Z2017,Z2017⟩,⟨Z2833,Z6816,Z2833,Z2833⟩⟩,⟨⟨Z519,Z3885,Z7550,Z519⟩,⟨Z1413,Z5304,Z1413,Z1413⟩,⟨Z2191,(R Z6252 u75 75),Z2191,Z2191⟩,⟨Z3043,Z6952,Z3043,Z3043⟩⟩,⟨⟨Z737,Z4935,Z7731,Z737⟩,⟨(R u32 Z1573 32),Z5540,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2335,Z6424,Z2335,Z2335⟩,⟨Z3258,Z7081,Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z160,Z3512,(R Z7349 u75 75),Z160⟩,⟨Z1095,Z5061,Z1095,Z1095⟩,⟨(R u98 Z1859 98),Z5827,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),Z6729,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117)⟩⟩,⟨⟨Z343,Z3760,Z7465,Z343⟩,⟨(R Z1306 u81 81),Z5211,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R u48 Z2044 48),Z6058,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2930 113),(R Z6858 u118 118),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z618,Z4780,Z7598,Z618⟩,⟨(R u96 Z1452 96),Z5345,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2232,(R Z6292 u75 75),Z2232,Z2232⟩,⟨Z3082,(R Z6987 u118 118),Z3082,Z3082⟩⟩,⟨⟨(R Z773 u75 75),Z4951,Z7791,(R Z773 u75 75)⟩,⟨(R u96 Z1605 96),Z5585,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2352 48),(R Z6514 u118 118),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3319,Z7119,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3572,(R Z7380 u75 75),(R Z190 u66 66)⟩,⟨(R Z1170 u21 21),Z5077,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z1934,Z5860,Z1934,Z1934⟩,⟨(R u116 Z2664 116),(R Z6772 u75 75),(R u116 Z2664 116),(R u116 Z2664 116)⟩⟩,⟨⟨Z377,Z3831,Z7492,Z377⟩,⟨Z1348,Z5250,Z1348,Z1348⟩,⟨(R (R Z2104 u33 33) u57 57),(R Z6108 u75 75),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z2965,Z6882,Z2965,Z2965⟩⟩,⟨⟨Z645,Z4875,(R Z7624 u118 118),Z645⟩,⟨(R u85 Z1501 85),Z5368,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2260 48),Z6334,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3153 u117 117),Z7019,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R u50 Z903 50),Z4978,Z7814,(R u50 Z903 50)⟩,⟨(R u96 Z1647 96),Z5682,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2390 112),Z6590,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3351,Z7150,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z263,Z3649,(R Z7406 u118 118),Z263⟩,⟨(R u32 Z1209 32),Z5138,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1989,Z5958,Z1989,Z1989⟩,⟨Z2787,Z6793,Z2787,Z2787⟩⟩,⟨⟨(R u74 Z486 74),Z3868,Z7531,(R u74 Z486 74)⟩,⟨Z1378,Z5270,Z1378,Z1378⟩,⟨(R (R Z2158 u10 10) u34 34),(R Z6152 u118 118),(R (R Z2158 u10 10) u34 34),(R (R Z2158 u10 10) u34 34)⟩,⟨Z3006,(R Z6929 u75 75),Z3006,Z3006⟩⟩,⟨⟨Z680,Z4916,Z7709,Z680⟩,⟨(R u32 Z1531 32),Z5414,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2308,Z6372,Z2308,Z2308⟩,⟨Z3207,(R Z7060 u75 75),Z3207,Z3207⟩⟩,⟨⟨Z972,Z5002,(R Z7847 u118 118),Z972⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z5704,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2432 112),Z6626,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3425,Z7172,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3460,(R Z7323 u75 75),(R u65 Z127 65)⟩,⟨Z1027,Z5036,Z1027,Z1027⟩,⟨Z1818,Z5785,Z1818,Z1818⟩,⟨(R u112 Z2476 112),Z6704,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z314,Z3704,Z7442,Z314⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5194,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2021,Z6026,Z2021,Z2021⟩,⟨(R Z2837 u117 117),Z6832,(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4751,(R Z7560 u118 118),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1424 32),Z5312,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2202,(R Z6264 u75 75),Z2202,Z2202⟩,⟨Z3048,Z6957,Z3048,Z3048⟩⟩,⟨⟨Z741,Z4939,Z7773,Z741⟩,⟨(R u32 Z1577 32),Z5561,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2339,Z6436,Z2339,Z2339⟩,⟨Z3262,Z7087,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3528,(R Z7362 u75 75),(R Z164 u3 3)⟩,⟨(R u85 Z1122 85),Z5065,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1886,Z5831,Z1886,Z1886⟩,⟨(R u116 (R u113 Z2602 113) 116),Z6740,(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩⟩,⟨⟨(R Z347 u69 69),Z3764,Z7471,(R Z347 u69 69)⟩,⟨Z1312,Z5224,Z1312,Z1312⟩,⟨(R u48 Z2050 48),Z6070,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2937 113),(R Z6864 u118 118),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z626,Z4787,Z7605,Z626⟩,⟨Z1466,Z5351,Z1466,Z1466⟩,⟨(R Z2239 u75 75),Z6298,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3105,Z7001,Z3105,Z3105⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4960,Z7795,(R u48 (R u32 Z787 32) 48)⟩,⟨Z1624,Z5624,Z1624,Z1624⟩,⟨(R u48 Z2362 48),Z6526,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3323,Z7124,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3613,(R (R Z7390 u75 75) u118 118),(R u1 Z199 1)⟩,⟨(R u85 Z1178 85),Z5083,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z1954,Z5867,Z1954,Z1954⟩,⟨(R u116 Z2674 116),(R Z6777 u75 75),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z382,Z3855,Z7497,Z382⟩,⟨(R u74 Z1353 74),Z5257,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6116,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2979,Z6888,Z2979,Z2979⟩⟩,⟨⟨Z654,Z4889,Z7630,Z654⟩,⟨(R u85 Z1507 85),Z5376,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2274 112),Z6342,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3158,(R Z7028 u118 118),Z3158,Z3158⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z4985,(R Z7823 u118 118),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1651 96),Z5686,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2404 48),Z6598,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3372,Z7155,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z272,Z3658,Z7410,Z272⟩,⟨(R u32 Z1218 32),Z5143,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1995,Z5970,Z1995,Z1995⟩,⟨Z2807,Z6799,Z2807,Z2807⟩⟩,⟨⟨(R u74 Z492 74),Z3872,Z7536,(R u74 Z492 74)⟩,⟨Z1385,Z5275,Z1385,Z1385⟩,⟨(R u98 Z2164 98),Z6160,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R (R Z3021 u51 51) u57 57),Z6933,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R Z694 u10 10),Z4923,Z7714,(R Z694 u10 10)⟩,⟨(R u32 Z1535 32),Z5459,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2314,Z6392,Z2314,Z2314⟩,⟨Z3222,(R Z7066 u75 75),Z3222,Z3222⟩⟩,⟨⟨(R Z984 u81 81),Z5013,Z7852,(R Z984 u81 81)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5712,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2436 112),Z6640,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3432,(R Z7298 u75 75),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨Z152,Z3489,(R Z7328 u75 75),Z152⟩,⟨(R u116 Z1031 116),Z5049,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u98 Z1845 98),Z5813,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u112 Z2480 112),Z6713,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R Z321 u3 3),Z3713,(R Z7456 u118 118),(R Z321 u3 3)⟩,⟨Z1284,Z5198,Z1284,Z1284⟩,⟨Z2025,Z6042,Z2025,Z2025⟩,⟨(R Z2865 u52 52),Z6837,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z573,Z4770,Z7564,Z573⟩,⟨(R u32 Z1431 32),Z5328,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2208,(R (R Z6276 u75 75) u118 118),Z2208,Z2208⟩,⟨Z3055,Z6963,Z3055,Z3055⟩⟩,⟨⟨Z748,Z4943,Z7778,Z748⟩,⟨(R u32 Z1581 32),Z5571,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2343,Z6446,Z2343,Z2343⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7092,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z174,Z3536,(R Z7367 u75 75),Z174⟩,⟨(R u85 Z1129 85),Z5069,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R (R Z1896 u33 33) u53 53),Z5837,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u113 Z2612 113),Z6745,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z352 u69 69),Z3823,(R Z7481 u118 118),(R Z352 u69 69)⟩,⟨(R Z1330 u10 10),Z5230,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u112 Z2065 112),(R Z6084 u118 118),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u50 Z2957 50),(R Z6874 u118 118),(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z633,Z4823,Z7610,Z633⟩,⟨Z1485,Z5357,Z1485,Z1485⟩,⟨(R u48 Z2243 48),Z6314,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3121,Z7007,Z3121,Z3121⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4969,Z7801,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1633 32),Z5648,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2376 112),Z6572,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3327,Z7138,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3617,(R Z7394 u75 75),(R u1 Z212 1)⟩,⟨(R u85 Z1187 85),Z5103,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u98 Z1963 98),Z5872,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u116 (R Z2678 u114 114) 116),Z6784,(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩⟩,⟨⟨Z404,Z3859,Z7513,Z404⟩,⟨Z1368,Z5261,Z1368,Z1368⟩,⟨Z2128,Z6128,Z2128,Z2128⟩,⟨Z2991,(R Z6896 u118 118),Z2991,Z2991⟩⟩,⟨⟨Z663,Z4904,Z7698,Z663⟩,⟨(R u85 Z1512 85),Z5389,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u112 Z2281 112),Z6350,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3166,Z7032,Z3166,Z3166⟩⟩,⟨⟨Z941,Z4994,Z7827,Z941⟩,⟨(R u96 Z1655 96),Z5695,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2408 48),(R Z6610 u118 118),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3384,(R Z7164 u118 118),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z293,Z3665,Z7416,Z293⟩,⟨(R u96 Z1232 96),Z5147,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1999,Z5986,Z1999,Z1999⟩,⟨(R (R Z2813 u51 51) u53 53),Z6804,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R u74 Z501 74),Z3876,(R Z7541 u118 118),(R u74 Z501 74)⟩,⟨Z1401,Z5286,Z1401,Z1401⟩,⟨(R u98 (R u74 Z2171 74) 98),Z6168,(R u98 (R u74 Z2171 74) 98),(R u98 (R u74 Z2171 74) 98)⟩,⟨Z3028,(R Z6941 u118 118),Z3028,Z3028⟩⟩,⟨⟨(R u74 Z703 74),Z4927,(R Z7723 u118 118),(R u74 Z703 74)⟩,⟨(R u96 Z1549 96),Z5505,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2319,Z6400,Z2319,Z2319⟩,⟨Z3233,Z7071,Z3233,Z3233⟩⟩,⟨⟨Z989,Z5017,Z989,Z989⟩,⟨Z1796,Z5730,Z1796,Z1796⟩,⟨(R u48 Z2458 48),Z6648,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3437,(R Z7304 u75 75),Z3437,Z3437⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42481 ok42481)
