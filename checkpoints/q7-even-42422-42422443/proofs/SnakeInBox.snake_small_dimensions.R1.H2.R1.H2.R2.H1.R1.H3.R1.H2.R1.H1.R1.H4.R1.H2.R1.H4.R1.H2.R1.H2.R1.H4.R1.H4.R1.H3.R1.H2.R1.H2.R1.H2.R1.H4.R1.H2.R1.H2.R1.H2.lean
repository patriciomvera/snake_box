import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit033355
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
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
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
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit033355
namespace Q7.Orbit033355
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

end Q7.Orbit033355
namespace Cert033355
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
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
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
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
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
end Cert033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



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
private def s21005 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 783718697226534940) (lf 90117) (lf 90117)) (node (lf 12550856883) (lf 12819136548) (lf 12550856883) (lf 12550856883)) (node (lf 7852564549) (lf 134156257230956) (lf 7852564549) (lf 7852564549)) (lf 3375389)) (node (node (lf 5301985295) (lf 9297933724652820332584) (lf 5301985295) (lf 5301985295)) (node (lf 139101174472891) (lf 1062957271447494724) (lf 139101174472891) (lf 139101174472891)) (lf 139104396091627) (lf 3244381)) (node (node (lf 8191210140627507527822) (lf 1080958476085887020) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14698537163) (lf 97865930522636) (lf 14698537163) (lf 14698537163)) (lf 16980549875) (lf 119857706909724)) (node (node (lf 1044928033423917192) (lf 9150566950839874437184) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 6510272597) (lf 127554489745446) (lf 6510272597) (lf 6510272597)) (lf 139104127525053) (lf 10939531348))) (node (node (node (lf 9597689991) (lf 864786790262095900) (lf 9597689991) (lf 9597689991)) (node (lf 31339772698647) (lf 990883183862710310) (lf 31339772698647) (lf 31339772698647)) (node (lf 16577798375) (lf 9002893916859104002108) (lf 16577798375) (lf 16577798375)) (lf 3244331)) (node (node (lf 9731940489) (lf 864783493069537320) (lf 9731940489) (lf 9731940489)) (node (lf 1581121) (lf 1044956066809110620) (lf 1581121) (lf 1581121)) (lf 7584211023) (lf 3178861)) (node (node (lf 1351843) (lf 963865983540953134) (lf 1351843) (lf 1351843)) (node (lf 1810629) (lf 8707754992490189996044) (lf 1810629) (lf 1810629)) (lf 16577650871) (lf 819749701120606252)) (node (node (lf 129205167022219) (lf 1080981565829988436) (lf 129205167022219) (lf 129205167022219)) (node (lf 9224371956382669815962) (lf 127554758180906) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2105591) (lf 864770297587531792))) (node (node (node (lf 1138699) (lf 105558753935388) (lf 1138699) (lf 1138699)) (node (lf 1531963) (lf 13289119814) (lf 1531963) (lf 1531963)) (node (lf 136905372803303) (lf 8707908158857985982556) (lf 136905372803303) (lf 136905372803303)) (lf 3522875)) (node (node (lf 3959660571) (lf 1134999473396383784) (lf 3959660571) (lf 3959660571)) (node (lf 1663171) (lf 120955406614536) (lf 1663171) (lf 1663171)) (lf 1657395039200723052) (lf 3187075)) (node (node (lf 88859811120682653817520134) (lf 864791190456238134) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893165199) (lf 103365099356196) (lf 13893165199) (lf 13893165199)) (lf 8389615707) (lf 864786796906020910)) (node (node (lf 59927477723149) (lf 1135026961187078234) (lf 59927477723149) (lf 59927477723149)) (node (lf 778331) (lf 13288128568) (lf 778331) (lf 778331)) (lf 8658067553) (lf 9150359758868735950864))) (node (node (node (lf 15944059559941) (lf 131948912312348) (lf 15944059559941) (lf 15944059559941)) (node (lf 9224227824150620029082) (lf 103360468844600) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 16040960235) (lf 3424585)) (node (node (lf 221199) (lf 837764094328520748) (lf 221199) (lf 221199)) (node (lf 7047012421) (lf 6936714439023520940044) (lf 7047012421) (lf 7047012421)) (lf 16443662547) (lf 864780748316999696)) (node (node (lf 22542605918217) (lf 1135009369000935482) (lf 22542605918217) (lf 22542605918217)) (node (lf 5704933445) (lf 8707755005684329529380) (lf 5704933445) (lf 5704933445)) (lf 68727329235005) (lf 1080966176089964602)) (node (node (lf 1433647) (lf 747674510333100044) (lf 1433647) (lf 1433647)) (node (lf 1876163) (lf 115461874925636) (lf 1876163) (lf 1876163)) (lf 3187075) (lf 9150449830861283524624)))) (node (node (node (node (lf 1138823) (lf 92364614205468) (lf 1138823) (lf 1138823)) (node (lf 12685041829) (lf 882795693293994020) (lf 12685041829) (lf 12685041829)) (node (lf 16443580645) (lf 945863679390810168) (lf 16443580645) (lf 16443580645)) (lf 3522845)) (node (node (lf 13892706443) (lf 9150368779262130241576) (lf 13892706443) (lf 13892706443)) (node (lf 12953559213) (lf 1004413780866187334) (lf 12953559213) (lf 12953559213)) (lf 15906726061) (lf 3375457)) (node (node (lf 6509830173) (lf 9298276000423524368428) (lf 6509830173) (lf 6509830173)) (node (lf 14698504331) (lf 108861046964236) (lf 14698504331) (lf 14698504331)) (lf 16980549861) (lf 774711505823563816)) (node (node (lf 1400875) (lf 9150666030031676768320) (lf 1400875) (lf 1400875)) (node (lf 991319) (lf 7453331373773036159014) (lf 991319) (lf 991319)) (lf 9445872513899808129212) (lf 117658683703382))) (node (node (node (lf 11208351879) (lf 1116988373152940060) (lf 11208351879) (lf 11208351879)) (node (lf 65424633159703) (lf 801734198536060970) (lf 65424633159703) (lf 65424633159703)) (node (lf 16040911015) (lf 8560280145480326545468) (lf 16040911015) (lf 16040911015)) (lf 3457325)) (node (node (lf 1237015) (lf 9298023796645367906344) (lf 1237015) (lf 1237015)) (node (lf 11806492703664705601568) (lf 1099005865245966440) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 16175194343) (lf 3285391)) (node (node (lf 1351717) (lf 981880382721572910) (lf 1351717) (lf 1351717)) (node (lf 1810573) (lf 91270471270436) (lf 1810573) (lf 1810573)) (lf 66528306077753) (lf 94568939421740)) (node (node (lf 8633913990596238000266) (lf 1117012562409111636) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 53332555816989) (lf 6936777505910978658346) (lf 53332555816989) (lf 53332555816989)) (lf 2056439) (lf 6346436645261274316816))) (node (node (node (lf 9597722763) (lf 1116998268757737500) (lf 9597722763) (lf 9597722763)) (node (lf 94902964506261946789871642) (lf 14765514844) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 132506789388457) (lf 3440961)) (node (node (lf 14698111115) (lf 7084333445201925619756) (lf 14698111115) (lf 14698111115)) (node (lf 15302435010) (lf 882780298319167496) (lf 15302435010) (lf 15302435010)) (lf 16175194345) (lf 3506557)) (node (node (lf 100616656707719) (lf 1116992771199762486) (lf 100616656707719) (lf 100616656707719)) (node (lf 1974417) (lf 120957285662756) (lf 1974417) (lf 1974417)) (lf 16980599019) (lf 95668451147822)) (node (node (lf 103915460059277) (lf 12818907144) (lf 103915460059277) (lf 103915460059277)) (node (lf 1827031) (lf 15570108472) (lf 1827031) (lf 1827031)) (lf 8658034753) (lf 783705506442493968))) (node (node (node (lf 9887652997285959254020) (lf 1135043453861691420) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 35738222026797) (lf 129749620613176) (lf 35738222026797) (lf 35738222026797)) (lf 16040943819) (lf 3244363)) (node (node (lf 1319067) (lf 7600923344060025405484) (lf 1319067) (lf 1319067)) (node (lf 7047012361) (lf 8707601870102859120652) (lf 7047012361) (lf 7047012361)) (lf 16846315731) (lf 981874338628845584)) (node (node (lf 57727112241161) (lf 9298276008120105762874) (lf 57727112241161) (lf 57727112241161)) (node (lf 64327135158341) (lf 6567806593440074252326) (lf 64327135158341) (lf 64327135158341)) (lf 114852675792889672658288700) (lf 963875884313002048)) (node (node (lf 11142328850567594852366) (lf 9396019212) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1892515) (lf 134153572876356) (lf 1892515) (lf 1892515)) (lf 3293443) (lf 1080943082922999824)))) (node (node (node (node (lf 872488965) (lf 1134999473395925020) (lf 872488965) (lf 872488965)) (node (lf 2007219) (lf 909817291058266148) (lf 2007219) (lf 2007219)) (node (lf 15906676933) (lf 1044943972181000248) (lf 15906676933) (lf 15906676933)) (lf 3195173)) (node (node (lf 1187857) (lf 819747496795750440) (lf 1187857) (lf 1187857)) (node (lf 1135012671898730668) (lf 1062972120894373958) (lf 1135012671898730668) (lf 1135012671898730668)) (lf 16175177901) (lf 3490145)) (node (node (lf 1319057) (lf 9150422825756193669166) (lf 1319057) (lf 1319057)) (node (lf 1810635) (lf 129751768203276) (lf 1810635) (lf 1810635)) (lf 16712130803) (lf 92369916166184)) (node (node (lf 90068884532266470469812234) (lf 113256140800078) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 991329) (lf 8707773021182350671910) (lf 991329) (lf 991329)) (lf 1056879) (lf 1135026963804553306))) (node (node (node (lf 13356032135) (lf 1116992771199516700) (lf 13356032135) (lf 13356032135)) (node (lf 1107989974220161190) (lf 909820589593149482) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9076870068535266164902) (lf 8707755023276515573828) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3506479)) (node (node (lf 12282159239) (lf 1116985074618368040) (lf 12282159239) (lf 12282159239)) (node (lf 1153027620231151776) (lf 7231862342004387381256) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 16040943791) (lf 3482023)) (node (node (lf 10773348921001831055364) (lf 9150666020136072118318) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15906414733) (lf 765702100364902436) (lf 15906414733) (lf 15906414733)) (lf 141303956283625) (lf 107213927219244)) (node (node (lf 24741897609229) (lf 138546787385428) (lf 24741897609229) (lf 24741897609229)) (node (lf 68725987057749) (lf 8707746001783609655338) (lf 68725987057749) (lf 68725987057749)) (lf 2023663) (lf 756683907872915472))) (node (node (node (lf 11476787339) (lf 119852807913500) (lf 11476787339) (lf 11476787339)) (node (lf 103916399648923) (lf 15571083368) (lf 103916399648923) (lf 103916399648923)) (lf 1080992019110461608) (lf 3547567)) (node (node (lf 10478020867438799962124) (lf 9150368781461153497132) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 127008023109831) (lf 7305757404690416893960) (lf 127008023109831) (lf 127008023109831)) (lf 1153054011731837160) (lf 3506559)) (node (node (lf 127005338427527) (lf 864793388674187322) (lf 127005338427527) (lf 127005338427527)) (node (lf 102158438002440724053245970) (lf 1062939679261130788) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16846315707) (lf 837769597188259894)) (node (node (lf 130303739076749) (lf 882780300131205128) (lf 130303739076749) (lf 130303739076749)) (node (lf 942181) (lf 108864268189756) (lf 942181) (lf 942181)) (lf 17249050873) (lf 7084369458605781860368))) (node (node (node (lf 94567664820362) (lf 7084324435803647606824) (lf 94567664820362) (lf 94567664820362)) (node (lf 68723570860077) (lf 909830485197799484) (lf 68723570860077) (lf 68723570860077)) (lf 9224444023324234301610) (lf 3359055)) (node (node (lf 1826977) (lf 9298023798844391161900) (lf 1826977) (lf 1826977)) (node (lf 860169) (lf 93467883945996) (lf 860169) (lf 860169)) (lf 68727329415253) (lf 92369915805724)) (node (node (lf 57728185999369) (lf 963875879145603136) (lf 57728185999369) (lf 57728185999369)) (node (lf 64327672045637) (lf 97867675353126) (lf 64327672045637) (lf 64327672045637)) (lf 139105067245757) (lf 1116998268757737507)) (node (node (lf 1071961176664260774) (lf 891789698409218060) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8929278100447367282850) (lf 120959835799626) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3244301) (lf 981863890047156240)))) (node (node (node (node (lf 4630618117) (lf 94564442800156) (lf 4630618117) (lf 4630618117)) (node (lf 2007205) (lf 1062939679261450276) (lf 2007205) (lf 2007205)) (node (lf 9003074085041038983332) (lf 7305793462074738245692) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3309863)) (node (node (lf 1224996691971784712) (lf 7084387486198430908456) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1581247) (lf 1044946171204460618) (lf 1581247) (lf 1581247)) (lf 16980484269) (lf 3228003)) (node (node (lf 303139) (lf 8855301942174068244526) (lf 303139) (lf 303139)) (node (lf 13624713357) (lf 8117414146134136815628) (lf 13624713357) (lf 13624713357)) (lf 16577880279) (lf 1116985077504344104)) (node (node (lf 102815948431499) (lf 1135020364117311566) (lf 102815948431499) (lf 102815948431499)) (node (lf 104576584825608357357895706) (lf 103365502009386) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1007711) (lf 1135039058432458864))) (node (node (node (lf 9731907719) (lf 102261024309276) (lf 9731907719) (lf 9731907719)) (node (lf 35737953558569) (lf 12617244732) (lf 35737953558569) (lf 35737953558569)) (node (lf 8121098345) (lf 9003002007648207601732) (lf 8121098345) (lf 8121098345)) (lf 3359035)) (node (node (lf 1319049) (lf 981877084186689576) (lf 1319049) (lf 1319049)) (node (lf 614467) (lf 9127264264) (lf 614467) (lf 614467)) (lf 8855513644349823500462) (lf 3309941)) (node (node (lf 15369347237) (lf 837769592691966006) (lf 15369347237) (lf 15369347237)) (node (lf 12322920488879339945998) (lf 8560054952304818077732) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 136905708437736) (lf 1116999921515298860)) (node (node (lf 59926403964941) (lf 981902372954128470) (lf 59926403964941) (lf 59926403964941)) (node (lf 12839492374438441861204) (lf 103366038880306) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 9445859000902036996286) (lf 6715389541134645952528))) (node (node (node (lf 13624500363) (lf 138546787287068) (lf 13624500363) (lf 13624500363)) (node (lf 138001260109995) (lf 16375513183) (lf 138001260109995) (lf 138001260109995)) (lf 1925227) (lf 3293509)) (node (node (lf 10478164998020239958028) (lf 819749695819005996) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1035941177349128326) (lf 8707754990291166740488) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 7986896947) (lf 774708755769425936)) (node (node (lf 8486322021408760414342) (lf 9298023806540972556346) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 119861130453186) (lf 8560172045895129923620) (lf 119861130453186) (lf 119861130453186)) (lf 9298289549712696230074) (lf 1135007172595253302)) (node (node (lf 1062944631225090188) (lf 945830694914506760) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 106994141370981130044981282) (lf 129754989428796) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 17249018049) (lf 837748701971038224))) (node (node (node (lf 3154255887) (lf 8043555127638289121320) (lf 3154255887) (lf 3154255887)) (node (lf 68723839311901) (lf 1004413780731969604) (lf 68723839311901) (lf 68723839311901)) (lf 13429734148749317144620) (lf 3277139)) (node (node (lf 1826971) (lf 1080958476085788716) (lf 1826971) (lf 1826971)) (node (lf 12175256455500754599946) (lf 7231889365801174908940) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 13724918087124272316500) (lf 102265520603164)) (node (node (lf 128104447402121) (lf 1116998268757901376) (lf 128104447402121) (lf 128104447402121)) (node (lf 999917328870719638) (lf 108862791794726) (lf 999917328870719638) (lf 999917328870719638)) (lf 141304224653533) (lf 113260637192270)) (node (node (lf 1466419) (lf 990868890211549196) (lf 1466419) (lf 1466419)) (node (lf 7047258149) (lf 129757136912476) (lf 7047258149) (lf 7047258149)) (lf 3408145) (lf 1134986279256850448))))) (node (node (node (node (node (lf 155653) (lf 819747494782369820) (lf 155653) (lf 155653)) (node (lf 16308953267) (lf 11006631972) (lf 16308953267) (lf 16308953267)) (node (lf 7852564517) (lf 1044938474622779448) (lf 7852564517) (lf 7852564517)) (lf 3391773)) (node (node (lf 9731956875) (lf 6862972514117985091624) (lf 9731956875) (lf 9731956875)) (node (lf 12685107373) (lf 1098986074036666436) (lf 12685107373) (lf 12685107373)) (lf 16175177963) (lf 3277149)) (node (node (lf 1318945) (lf 1116987273641721900) (lf 1318945) (lf 1318945)) (node (lf 15772278987) (lf 9395699724) (lf 15772278987) (lf 15772278987)) (lf 139104933028069) (lf 10939531292)) (node (node (lf 1044928033423917192) (lf 1080969471202164800) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 712789) (lf 129753513033766) (lf 712789) (lf 712789)) (lf 9445872513900345131228) (lf 13087014996))) (node (node (node (lf 10134560903) (lf 95663149137948) (lf 10134560903) (lf 10134560903)) (node (lf 30239992635415) (lf 1062940778773078054) (lf 30239992635415) (lf 30239992635415)) (node (lf 15638257863) (lf 8560181066288524214332) (lf 15638257863) (lf 15638257863)) (lf 3309867)) (node (node (lf 10805715081) (lf 864783493874843688) (lf 10805715081) (lf 10805715081)) (node (lf 11806208975238779568160) (lf 1062970471157170268) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 7584210991) (lf 3244397)) (node (node (lf 1368227) (lf 95663954755630) (lf 1368227) (lf 1368227)) (node (lf 1941701) (lf 9002956940865608237068) (lf 1941701) (lf 1941701)) (lf 9150697582724241866934) (lf 837764099630121004)) (node (node (lf 6862972516324592599178) (lf 1117010363385823316) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1810525) (lf 129753781469226) (lf 1810525) (lf 1810525)) (lf 2105583) (lf 79170474573840))) (node (node (node (lf 2885787659) (lf 981890277923356700) (lf 2885787659) (lf 2885787659)) (node (lf 33539064487979) (lf 13557555274) (lf 33539064487979) (lf 33539064487979)) (node (lf 132506789404841) (lf 9003056064037875679324) (lf 132506789404841) (lf 132506789404841)) (lf 3350935)) (node (node (lf 6107144219) (lf 9150666016837537234984) (lf 6107144219) (lf 6107144219)) (node (lf 1728707) (lf 127552476479496) (lf 1728707) (lf 1728707)) (lf 1657395039200723048) (lf 3375485)) (node (node (lf 100617059377319) (lf 9298023804341949300790) (lf 100617059377319) (lf 100617059377319)) (node (lf 8781650092016033906830) (lf 107763145932836) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8389615675) (lf 927837191689322542)) (node (node (lf 11068532865973856059404) (lf 1135043453861691488) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 778327) (lf 13556596792) (lf 778327) (lf 778327)) (lf 8658067521) (lf 6862972500923845558288))) (node (node (node (lf 24740957921293) (lf 136347495694364) (lf 24740957921293) (lf 24740957921293)) (node (lf 9224227824150619963546) (lf 107758515421240) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 16846266603) (lf 3539273)) (node (node (lf 778267) (lf 837764095133827116) (lf 778267) (lf 778267)) (node (lf 4765294601) (lf 7231862344203410636812) (lf 4765294601) (lf 4765294601)) (lf 16443662515) (lf 927831143100301328)) (node (node (lf 57727112241189) (lf 963872581281824826) (lf 57727112241189) (lf 57727112241189)) (node (lf 7852433491) (lf 8707908128071660404772) (lf 7852433491) (lf 7852433491)) (lf 68726792364093) (lf 1135009371618508858)) (node (node (lf 25841409253391) (lf 860280996711710732) (lf 25841409253391) (lf 25841409253391)) (node (lf 1876131) (lf 120959433146436) (lf 1876131) (lf 1876131)) (lf 3219847) (lf 9298023783451228373008)))) (node (node (node (node (lf 1335431) (lf 981877083783626780) (lf 1335431) (lf 1335431)) (node (lf 1548467) (lf 1004410480049553444) (lf 1548467) (lf 1548467)) (node (lf 15638241477) (lf 990899676335603768) (lf 15638241477) (lf 15638241477)) (lf 3359007)) (node (node (lf 11745222791) (lf 9297942731852075089960) (lf 11745222791) (lf 11745222791)) (node (lf 16980123837) (lf 945864779774967878) (lf 16980123837) (lf 16980123837)) (lf 16175177957) (lf 3408225)) (node (node (lf 4362346513) (lf 6863008546213539004462) (lf 4362346513) (lf 4362346513)) (node (lf 120410416439435) (lf 115458116829196) (lf 120410416439435) (lf 120410416439435)) (lf 1135043461982863588) (lf 819747502097350696)) (node (node (lf 32438747504683) (lf 9298239982621621616704) (lf 32438747504683) (lf 32438747504683)) (node (lf 794709) (lf 8117414160427787976742) (lf 794709) (lf 794709)) (lf 9335178535360133824700) (lf 117660831187030))) (node (node (node (lf 13355835527) (lf 1135002771930857500) (lf 13355835527) (lf 13355835527)) (node (lf 100617327796375) (lf 105014769418282) (lf 100617327796375) (lf 100617327796375)) (node (lf 16577781959) (lf 8707854098070271393852) (lf 16577781959) (lf 16577781959)) (lf 3359023)) (node (node (lf 1237127) (lf 963862685006069800) (lf 1237127) (lf 1237127)) (node (lf 11806492703664705568800) (lf 1099008064269221996) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 16175194319) (lf 3375473)) (node (node (lf 10773096719422698307588) (lf 1080959575597514798) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1941645) (lf 6936723459416915230756) (lf 1941645) (lf 1941645)) (lf 8121131065) (lf 963864889196724268)) (node (node (lf 8633913991695749628042) (lf 1135026961187029076) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 68725718605909) (lf 846770192461004842) (lf 68725718605909) (lf 68725718605909)) (lf 2056431) (lf 6420223621556246741008))) (node (node (node (lf 10403029131) (lf 1135012667535654940) (lf 10403029131) (lf 10403029131)) (node (lf 94905178124558541550665754) (lf 14764728412) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 136904835899561) (lf 3473729)) (node (node (lf 14698373275) (lf 7600842279266732589100) (lf 14698373275) (lf 14698373275)) (node (lf 1630279) (lf 891787497708126216) (lf 1630279) (lf 1630279)) (lf 141303419347177) (lf 3539325)) (node (node (lf 127005875314855) (lf 1135007169977679926) (lf 127005875314855) (lf 127005875314855)) (node (lf 16107815056) (lf 127554355527716) (lf 16107815056) (lf 16107815056)) (lf 16980599003) (lf 1080959579020197934)) (node (node (lf 130304812884139) (lf 9127583752) (lf 130304812884139) (lf 130304812884139)) (node (lf 1827023) (lf 15838576696) (lf 1827023) (lf 1827023)) (lf 8657969249) (lf 9150368766067990708240))) (node (node (node (lf 9731940491) (lf 6420241649148895789096) (lf 9731940491) (lf 9731940491)) (node (lf 35738222026781) (lf 134153237332024) (lf 35738222026781) (lf 35738222026781)) (lf 16040943787) (lf 3260747)) (node (node (lf 1319063) (lf 864785692092792876) (lf 1319063) (lf 1319063)) (node (lf 860229) (lf 6272640659568023879692) (lf 860229) (lf 860229)) (lf 16846315699) (lf 89619862126608)) (node (node (lf 31338833158153) (lf 927847082797678656) (lf 31338833158153) (lf 31338833158153)) (node (lf 6241820741) (lf 765703199876530214) (lf 6241820741) (lf 6241820741)) (lf 114852675792889672121417788) (lf 981890282822516800)) (node (node (lf 11142328850567594819598) (lf 105012756152332) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1990891) (lf 120959567364166) (lf 1990891) (lf 1990891)) (lf 3318163) (lf 1116971880478834704)))) (node (node (node (node (lf 2483101701) (lf 837764092583575580) (lf 2483101701) (lf 2483101701)) (node (lf 1548453) (lf 990882084351082532) (lf 1548453) (lf 1548453)) (node (lf 15906676901) (lf 990907372917112888) (lf 15906676901) (lf 15906676901)) (lf 3227941)) (node (node (lf 10035172900632860393480) (lf 819747497601056808) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 532543) (lf 945866978798223434) (lf 532543) (lf 532543)) (lf 16980484325) (lf 3514795)) (node (node (lf 1581217) (lf 9297996778346138517550) (lf 1581217) (lf 1581217)) (node (lf 1941707) (lf 134149814779916) (lf 1941707) (lf 1941707)) (lf 16712130791) (lf 963862690173468712)) (node (node (lf 102816082665643) (lf 963883576398102606) (lf 102816082665643) (lf 102816082665643)) (node (lf 1794139) (lf 8707854085975643488294) (lf 1794139) (lf 1794139)) (lf 1056863) (lf 131952334995552))) (node (node (node (lf 7305658333200028598407) (lf 864793387331960860) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1107989974220161174) (lf 12819251250) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1908841) (lf 8117513256112264724548) (lf 1908841) (lf 1908841)) (lf 3162419)) (node (node (lf 14429642887) (lf 1134999473396285480) (lf 14429642887) (lf 14429642887)) (node (lf 140750441922720) (lf 7305649318299359805448) (lf 140750441922720) (lf 140750441922720)) (lf 16040911055) (lf 3506545)) (node (node (lf 10773348923200854310916) (lf 9298239972726016966702) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15906611341) (lf 6936741473815424745508) (lf 15906611341) (lf 15906611341)) (lf 1153058410315284712) (lf 1080958479508570156)) (node (node (lf 59926403964965) (lf 1117024657037197396) (lf 59926403964965) (lf 59926403964965)) (node (lf 53332555767837) (lf 8707755008982864412714) (lf 53332555767837) (lf 53332555767837)) (lf 2023615) (lf 756683908678221840))) (node (node (node (lf 13624270987) (lf 6443139100) (lf 13624270987) (lf 13624270987)) (node (lf 138001394393267) (lf 15839256684) (lf 138001394393267) (lf 138001394393267)) (lf 1117020816129425576) (lf 3178821)) (node (node (lf 10478164982626875817996) (lf 9297942734051098345516) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 118211393151111) (lf 8117414143935113560072) (lf 118211393151111) (lf 118211393151111)) (lf 1990771) (lf 89619861889040)) (node (node (lf 6715398561535624495238) (lf 864793389479493690) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 102158438020455122562727954) (lf 8117414159328276348964) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16846250203) (lf 864791194952532022)) (node (node (lf 130304812884109) (lf 1004410478170505224) (lf 130304812884109) (lf 130304812884109)) (node (lf 876647) (lf 115461338054716) (lf 876647) (lf 876647)) (lf 17249050865) (lf 819734302656217104))) (node (node (node (lf 1171471) (lf 7600833269868454576168) (lf 1171471) (lf 1171471)) (node (lf 68723570860061) (lf 1004418178241675324) (lf 68723570860061) (lf 68723570860061)) (lf 1941613) (lf 3457359)) (node (node (lf 1269911) (lf 927836087681400876) (lf 1269911) (lf 1269911)) (node (lf 1477237857080344584) (lf 6567806579146423091212) (lf 1477237857080344584) (lf 1477237857080344584)) (lf 68727597867109) (lf 94568939094044)) (node (node (lf 10920940896786378440712) (lf 981890277923520576) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 5839151175) (lf 11140530214) (lf 5839151175) (lf 5839151175)) (lf 139105067180221) (lf 1116998271643877440)) (node (node (lf 1071961176664260750) (lf 1004411577950584844) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1876069) (lf 129756465823826) (lf 1876069) (lf 1876069)) (lf 3293453) (lf 9298140877041540218896)))) (node (node (node (node (lf 4630814725) (lf 1116987273641295900) (lf 4630814725) (lf 4630814725)) (node (lf 134153036513444) (lf 765703202493775910) (lf 134153036513444) (lf 134153036513444)) (node (lf 7986798631) (lf 7748515319844572790844) (lf 7986798631) (lf 7986798631)) (lf 3326247)) (node (node (lf 1224996691971768328) (lf 837761895305265192) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1564859) (lf 1098989372571549770) (lf 1564859) (lf 1564859)) (lf 9298240007368016167084) (lf 3260771)) (node (node (lf 319523) (lf 9150449847353957941294) (lf 319523) (lf 319523)) (node (lf 15906611403) (lf 8707709956493916209164) (lf 15906611403) (lf 15906611403)) (lf 16577880247) (lf 1134999476013858856)) (node (node (lf 129205167038635) (lf 9298276019115222040654) (lf 129205167038635) (lf 129205167038635)) (node (lf 121510733439131) (lf 107763548586026) (lf 121510733439131) (lf 121510733439131)) (lf 909407) (lf 1135043456478969976))) (node (node (node (lf 11342520455) (lf 1080966172666970140) (lf 11342520455) (lf 11342520455)) (node (lf 66524816023607) (lf 13154902084) (lf 66524816023607) (lf 66524816023607)) (node (lf 7584161833) (lf 9003074065242245660740) (lf 7584161833) (lf 7584161833)) (lf 3391803)) (node (node (lf 10738647176) (lf 9150566937645734903848) (lf 10738647176) (lf 10738647176)) (node (lf 680003) (lf 103363220307976) (lf 680003) (lf 680003)) (lf 1974385) (lf 3342709)) (node (node (lf 1026915284316102818) (lf 8855274924974350483510) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 12322920488879339913230) (lf 8707628904894762926116) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 140754200477928) (lf 1135001675037114412)) (node (node (lf 33538124849165) (lf 1117010363385905238) (lf 33538124849165) (lf 33538124849165)) (node (lf 16980353243) (lf 107764085456946) (lf 16980353243) (lf 16980353243)) (lf 2105473) (lf 7084324422609508073488))) (node (node (node (lf 7453250302387237781643) (lf 117654187327516) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 138001260044443) (lf 105015306289202) (lf 138001260044443) (lf 138001260044443)) (lf 7315742795) (lf 3342661)) (node (node (lf 270363) (lf 819749696624312364) (lf 270363) (lf 270363)) (node (lf 1035945575395639430) (lf 6272631652368769122316) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7718199347) (lf 783715955024183312)) (node (node (lf 8486322024707295297670) (lf 927843784262795322) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 133055269986498) (lf 8707745998485074772004) (lf 133055269986498) (lf 133055269986498)) (lf 2072701) (lf 864793393975787578)) (node (node (lf 1062952877763674252) (lf 990866691188293640) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1892581) (lf 134153036005436) (lf 1892581) (lf 1892581)) (lf 17248952513) (lf 9297996761853464100880))) (node (node (node (lf 5301739535) (lf 774711501327269928) (lf 5301739535) (lf 5301739535)) (node (lf 68723570745373) (lf 1004418178778546244) (lf 68723570745373) (lf 68723570745373)) (lf 13429788193594314407980) (lf 3391835)) (node (node (lf 1237135) (lf 1116987273641623596) (lf 1237135) (lf 1237135)) (node (lf 12175328513094792527882) (lf 7305676342096147333132) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 13724936101522781798484) (lf 105564055535644)) (node (node (lf 128104447385737) (lf 1135012667535818816) (lf 128104447385737) (lf 128104447385737)) (node (lf 1108007568553951382) (lf 111061815083046) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 141304224653501) (lf 1080977171206242382)) (node (node (lf 32439284424723) (lf 1044912086343999500) (lf 32439284424723) (lf 32439284424723)) (node (lf 7852630117) (lf 134155183489116) (lf 7852630117) (lf 7852630117)) (lf 3457297) (lf 9150666003643397701648))))) (node (node (node (node (node (lf 155659) (lf 837761893560287260) (lf 155659) (lf 155659)) (node (lf 16308986035) (lf 105014366765092) (lf 16308986035) (lf 16308986035)) (node (lf 6778560549) (lf 1098981670956531768) (lf 6778560549) (lf 6778560549)) (lf 3473693)) (node (node (lf 11745239183) (lf 783718699776720936) (lf 11745239183) (lf 11745239183)) (node (lf 16980091067) (lf 1099000917779185732) (lf 16980091067) (lf 16980091067)) (lf 16980484331) (lf 3293533)) (node (node (lf 2214830097) (lf 1135001672419639340) (lf 2214830097) (lf 2214830097)) (node (lf 13893197963) (lf 103363488743436) (lf 13893197963) (lf 13893197963)) (lf 16980582645) (lf 131952334995484)) (node (node (lf 127554691580040) (lf 1116998268757999680) (lf 127554691580040) (lf 127554691580040)) (node (lf 794711) (lf 134151559610406) (lf 794711) (lf 794711)) (lf 9445872513900345131196) (lf 136352529055828))) (node (node (node (lf 11208302727) (lf 95663954444316) (lf 11208302727) (lf 11208302727)) (node (lf 65424633258023) (lf 12819185706) (lf 65424633258023) (lf 65424633258023)) (node (lf 15638257831) (lf 8117477222917199183932) (lf 15638257831) (lf 15638257831)) (lf 3326251)) (node (node (lf 720655664502898824) (lf 8855301938875533361192) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11806492703664705601592) (lf 1062970465587028060) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 7449731119) (lf 3260781)) (node (node (lf 1400995) (lf 1116988373153251374) (lf 1400995) (lf 1400995)) (node (lf 1613965) (lf 8707908114877520871436) (lf 1613965) (lf 1613965)) (lf 2039929) (lf 864785697394393132)) (node (node (lf 8633913991695816810658) (lf 119853210615892) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 53332555817045) (lf 134151828045866) (lf 53332555817045) (lf 53332555817045)) (lf 2105567) (lf 79171279880208))) (node (node (node (lf 5033271307) (lf 105559559241756) (lf 5033271307) (lf 5033271307)) (node (lf 32439015923739) (lf 13556768842) (lf 32439015923739) (lf 32439015923739)) (lf 136904835915945) (lf 3375425)) (node (node (lf 6107389979) (lf 9298275998224501112872) (lf 6107389979) (lf 6107389979)) (node (lf 1613893) (lf 129751499767816) (lf 1613893) (lf 1613893)) (lf 1657395039200706664) (lf 3391869)) (node (node (lf 96218610196615) (lf 100062001266742) (lf 96218610196615) (lf 96218610196615)) (node (lf 1974479) (lf 108862657576996) (lf 1974479) (lf 1974479)) (lf 8255135803) (lf 95668451049518)) (node (node (lf 95119232770189) (lf 630578720997998600) (lf 95119232770189) (lf 95119232770189)) (node (lf 778319) (lf 14093533240) (lf 778319) (lf 778319)) (lf 8658034801) (lf 7084333429808762830864))) (node (node (node (lf 24740957888517) (lf 138546787385372) (lf 24740957888517) (lf 24740957888517)) (node (lf 9224227823600260169882) (lf 115461539381304) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 15906726091) (lf 3162443)) (node (node (lf 516111) (lf 9150422824656682041388) (lf 516111) (lf 516111)) (node (lf 860231) (lf 7305649320498383061004) (lf 860231) (lf 860231)) (lf 16577880275) (lf 89619862028304)) (node (node (lf 31338833174537) (lf 1135009369001033786) (lf 31338833174537) (lf 31338833174537)) (node (lf 51132995625029) (lf 9003074047650059616292) (lf 51132995625029) (lf 51132995625029)) (lf 114852675792889672658419804) (lf 927847087293972544)) (node (node (lf 61026049810471) (lf 765688908842614796) (lf 61026049810471) (lf 61026049810471)) (node (lf 1925351) (lf 127556503011396) (lf 1925351) (lf 1925351)) (lf 3227907) (lf 981863889644453904)))) (node (node (node (node (lf 1335435) (lf 92365419511836) (lf 1335435) (lf 1335435)) (node (lf 1466533) (lf 891802892548751396) (lf 1466533) (lf 1466533)) (node (lf 15638241445) (lf 1044942872669356088) (lf 15638241445) (lf 15638241445)) (lf 3490079)) (node (node (lf 13892706439) (lf 6863008542915004121128) (lf 13892706439) (lf 13892706439)) (node (lf 139101174472877) (lf 1004418178912763974) (lf 139101174472877) (lf 139101174472877)) (lf 16980517101) (lf 3440993)) (node (node (lf 6509830161) (lf 7084387489496965791790) (lf 6509830161) (lf 6509830161)) (node (lf 8634058124478159274122) (lf 120955675049996) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2023543) (lf 837761900606865448)) (node (node (lf 58827831894059) (lf 9298276011418640646208) (lf 58827831894059) (lf 58827831894059)) (node (lf 8120967253) (lf 8707709970787567370278) (lf 8120967253) (lf 8120967253)) (lf 9445872510601273245884) (lf 1117010368419266646))) (node (node (node (lf 11208417415) (lf 864791188308672540) (lf 11208417415) (lf 11208417415)) (node (lf 135801968418983) (lf 93464864161834) (lf 135801968418983) (lf 135801968418983)) (node (lf 16577781927) (lf 9003002003250161090620) (lf 16577781927) (lf 16577781927)) (lf 3408175)) (node (node (lf 1499287) (lf 92365419872296) (lf 1499287) (lf 1499287)) (node (lf 106115624304800) (lf 76974940848136) (lf 106115624304800) (lf 106115624304800)) (lf 16175194287) (lf 3408241)) (node (node (lf 10773348923201055662114) (lf 1116988373153349678) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 15906611397) (lf 8707610890496253411364) (lf 15906611397) (lf 15906611397)) (lf 8121032761) (lf 981879287706239020)) (node (node (lf 1417261) (lf 131948912312404) (lf 1417261) (lf 1417261)) (node (lf 51133398294557) (lf 1062942977796014122) (lf 51133398294557) (lf 51133398294557)) (lf 2056415) (lf 6715371526736136437776))) (node (node (node (lf 11476770955) (lf 113255335444508) (lf 11476770955) (lf 11476770955)) (node (lf 94905178124558541550600218) (lf 14967079004) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 136905372803241) (lf 3506497)) (node (node (lf 119859250946186) (lf 783720898799976492) (lf 119859250946186) (lf 119859250946186)) (node (lf 5839118407) (lf 1044909887320424456) (lf 5839118407) (lf 5839118407)) (lf 16175177961) (lf 3359103)) (node (node (lf 100617059360903) (lf 1116992771199860790) (lf 100617059360903) (lf 100617059360903)) (node (lf 50033483997203) (lf 129753378816036) (lf 50033483997203) (lf 50033483997203)) (lf 16980598971) (lf 1116988376039227438)) (node (node (lf 103915460010125) (lf 105012487716872) (lf 103915460010125) (lf 103915460010125)) (node (lf 12987084341976450695200) (lf 16375513144) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 8657969217) (lf 9297942718657935556624))) (node (node (node (lf 11610988683) (lf 6715389554328785485864) (lf 11610988683) (lf 11610988683)) (node (lf 68723839311931) (lf 882808887433527356) (lf 68723839311931) (lf 68723839311931)) (lf 16846250155) (lf 3293515)) (node (node (lf 1319055) (lf 864785692898099244) (lf 1319055) (lf 1319055)) (node (lf 565257) (lf 91268860657676) (lf 565257) (lf 565257)) (lf 16309182643) (lf 1080953530431176720)) (node (node (lf 57728185999397) (lf 8855365002464456196160) (lf 57728185999397) (lf 57728185999397)) (node (lf 7852499029) (lf 6936741474914936373286) (lf 7852499029) (lf 7852499029)) (lf 139105067245805) (lf 105564055797824)) (node (node (lf 131403384971431) (lf 882782499154460684) (lf 131403384971431) (lf 131403384971431)) (node (lf 1925283) (lf 127556637229126) (lf 1925283) (lf 1925283)) (lf 3350935) (lf 1134986279256752144)))) (node (node (node (node (lf 4630585349) (lf 94563637493788) (lf 4630585349) (lf 4630585349)) (node (lf 16443220133) (lf 1044940127917113380) (lf 16443220133) (lf 16443220133)) (node (lf 16443547845) (lf 1098993765584617528) (lf 16443547845) (lf 16443547845)) (lf 3309861)) (node (node (lf 1224988445433233416) (lf 9150404808059149271080) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 516155) (lf 990902981514461258) (lf 516155) (lf 516155)) (lf 139104127590573) (lf 3539297)) (node (node (lf 12953329809) (lf 864786791604420654) (lf 12953329809) (lf 12953329809)) (node (lf 1663117) (lf 6936777489418304241676) (lf 1663117) (lf 1663117)) (lf 16712130775) (lf 981877088682983464)) (node (node (lf 96218878664843) (lf 981897974907617358) (lf 96218878664843) (lf 96218878664843)) (node (lf 51133398278219) (lf 97867943788586) (lf 51133398278219) (lf 51133398278219)) (lf 1007735) (lf 136352529055840))) (node (node (node (lf 1122313) (lf 102260219002908) (lf 1122313) (lf 1122313)) (node (lf 1107989974220062870) (lf 1564728) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 66528037642343) (lf 8707809066472044118084) (lf 66528037642343) (lf 66528037642343)) (lf 3227955)) (node (node (lf 14429905047) (lf 963862685677174824) (lf 14429905047) (lf 14429905047)) (node (lf 565315) (lf 91268592222216) (lf 565315) (lf 565315)) (lf 16040911023) (lf 3539313)) (node (node (lf 11611218085) (lf 9298276001523035996206) (lf 11611218085) (lf 11611218085)) (node (lf 1062970471896088716) (lf 7231889378995314442276) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 1153058410315284712) (lf 1116987273641295907)) (node (node (lf 33538124898317) (lf 1135039055815114836) (lf 33538124898317) (lf 33538124898317)) (node (lf 68725987057693) (lf 8707908131370195288106) (lf 68725987057693) (lf 68725987057693)) (lf 1958111) (lf 9150341744470226436112))) (node (node (node (lf 11476885643) (lf 131948912214044) (lf 11476885643) (lf 11476885643)) (node (lf 103916399583387) (lf 15838576735) (lf 103916399583387) (lf 103916399583387)) (lf 1117024664621465768) (lf 3227973)) (node (node (lf 10478164998020239958042) (lf 6863008545114027376684) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1035945575865442498) (lf 8560136001704948105224) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 7852679251) (lf 89619861569552)) (node (node (lf 8486322024707362447522) (lf 8855301948771138011194) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 133605361377491) (lf 8707709969688055742500) (lf 133605361377491) (lf 133605361377491)) (lf 16846250171) (lf 981884785264377910)) (node (node (lf 846771849111306380) (lf 1004411577682149384) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 942183) (lf 120958896275516) (lf 942183) (lf 942183)) (lf 17249050817) (lf 9150404794865009737744))) (node (node (node (lf 1140973579) (lf 774711500521963560) (lf 1140973579) (lf 1140973579)) (node (lf 35738221912093) (lf 1004411581708681284) (lf 35738221912093) (lf 35738221912093)) (lf 68727060930661) (lf 3490127)) (node (node (lf 1269903) (lf 963864884029325356) (lf 1269903) (lf 1269903)) (node (lf 1663051) (lf 765688906225369100) (lf 1663051) (lf 1663051)) (lf 68727597867093) (lf 95668450738204)) (node (node (lf 92919941079177) (lf 105559559405632) (lf 92919941079177) (lf 92919941079177)) (node (lf 118211661586583) (lf 103365233573926) (lf 118211661586583) (lf 118211661586583)) (lf 141304224719085) (lf 1116998268757762112)) (node (node (lf 1071961176664227982) (lf 909804096918732812) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7852597349) (lf 134154512400466) (lf 7852597349) (lf 7852597349)) (lf 3326221) (lf 1080943082923098128)))) (node (node (node (node (lf 2617319431) (lf 1135001672419213340) (lf 2617319431) (lf 2617319431)) (node (lf 31339772796967) (lf 12819152934) (lf 31339772796967) (lf 31339772796967)) (node (lf 6912794663) (lf 8117450201319434911804) (lf 6912794663) (lf 6912794663)) (lf 3424553)) (node (node (lf 9731956873) (lf 9150422822457658785832) (lf 9731956873) (lf 9731956873)) (node (lf 1564855) (lf 990907373118521426) (lf 1564855) (lf 1564855)) (lf 1957999) (lf 3342691)) (node (node (lf 352291) (lf 9298023799943902789678) (lf 352291) (lf 352291)) (node (lf 14832722061) (lf 8560172032700990390284) (lf 14832722061) (lf 14832722061)) (lf 16577781975) (lf 783720904101576748)) (node (node (lf 129204227498123) (lf 981902372551442516) (lf 129204227498123) (lf 129204227498123)) (node (lf 9224371956933029675210) (lf 111062083518506) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 115457138689183988937637950) (lf 783705503086903312))) (node (node (node (lf 11342585993) (lf 1116994970222805020) (lf 11342585993) (lf 11342585993)) (node (lf 66524279136297) (lf 13154115652) (lf 66524279136297) (lf 66524279136297)) (node (lf 8121032745) (lf 9003002015344788996178) (lf 8121032745) (lf 8121032745)) (lf 3473723)) (node (node (lf 1269787) (lf 1080956277062631464) (lf 1269787) (lf 1269787)) (node (lf 1614019) (lf 107761266884616) (lf 1614019) (lf 1614019)) (lf 13577380161132323242088) (lf 3252619)) (node (node (lf 1368103) (lf 9297996782744185028662) (lf 1368103) (lf 1368103)) (node (lf 13893198023) (lf 97867541135396) (lf 13893198023) (lf 13893198023)) (lf 140754200461544) (lf 819750800632234030)) (node (node (lf 59927477723173) (lf 1135024762163822678) (lf 59927477723173) (lf 59927477723173)) (node (lf 16913244378) (lf 12616958008) (lf 16913244378) (lf 16913244378)) (lf 8658067577) (lf 774698306382430224))) (node (node (node (lf 1155085) (lf 119853210615836) (lf 1155085) (lf 1155085)) (node (lf 7010609527555859234970) (lf 1004410480989077554) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 7315742763) (lf 3162439)) (node (node (lf 270351) (lf 9150404810258172526636) (lf 270351) (lf 270351)) (node (lf 8486466157489704943750) (lf 90169349013516) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16577896691) (lf 819744752043212816)) (node (node (lf 1384489) (lf 102261024522298) (lf 1384489) (lf 1384489)) (node (lf 133055538421954) (lf 9002893903664964468772) (lf 133055538421954) (lf 133055538421954)) (lf 68727329366109) (lf 102265520816186)) (node (node (lf 8707709974640019669132) (lf 1062924286098661384) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1925349) (lf 108864805060676) (lf 1925349) (lf 1925349)) (lf 1157563659344281792) (lf 864770298930003984))) (node (node (node (lf 3154239499) (lf 8855211866882985787432) (lf 3154239499) (lf 3154239499)) (node (lf 12953559227) (lf 990899676537126980) (lf 12953559227) (lf 12953559227)) (lf 13429788191944845590572) (lf 3490139)) (node (node (lf 1564823) (lf 1135001672419541036) (lf 1564823) (lf 1564823)) (node (lf 12175328519691862294538) (lf 8560054939110678544396) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 139104933028083) (lf 113260637044764)) (node (node (lf 92919873962120) (lf 963875879816708160) (lf 92919873962120) (lf 92919873962120)) (node (lf 1108007568553853078) (lf 115459861659686) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 139104664527069) (lf 117660831105108)) (node (node (lf 11289920813158002606098) (lf 1062926485121916940) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 7315693637) (lf 129757942218856) (lf 7315693637) (lf 7315693637)) (lf 3490065) (lf 9298275985030361579536))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 864783491727163420) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1089973376620322978) (lf 846766896274964516) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 15906709733) (lf 891820483057057848) (lf 15906709733) (lf 15906709733)) (lf 3490077)) (node (node (lf 11745222795) (lf 783718700582027304) (lf 11745222795) (lf 11745222795)) (node (lf 139100906021037) (lf 909835982755938374) (lf 139100906021037) (lf 139100906021037)) (lf 139104127639725) (lf 3318163)) (node (node (lf 4362346525) (lf 9150666019036560490540) (lf 4362346525) (lf 4362346525)) (node (lf 15772377291) (lf 107761535320076) (lf 15772377291) (lf 15772377291)) (lf 16712114405) (lf 138549404860444)) (node (node (lf 127554691563656) (lf 1135012667535917120) (lf 127554691563656) (lf 127554691563656)) (node (lf 8120967255) (lf 7231970444888118886438) (lf 8120967255) (lf 8120967255)) (lf 9445872513900345000124) (lf 138549404860500))) (node (node (node (lf 13355786375) (lf 1080959575597105180) (lf 13355786375) (lf 13355786375)) (node (lf 65424633258007) (lf 11409285162) (lf 65424633258007) (lf 65424633258007)) (node (lf 16040911047) (lf 9002956967253887303740) (lf 16040911047) (lf 16040911047)) (lf 3375405)) (node (node (lf 5570453523) (lf 9150449844055423057960) (lf 5570453523) (lf 5570453523)) (node (lf 96718788228421268288241696) (lf 1062977062656868447) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 16175194347) (lf 3342701)) (node (node (lf 1466531) (lf 1135002771931168814) (lf 1466531) (lf 1466531)) (node (lf 1941725) (lf 6272640672762163413028) (lf 1941725) (lf 1941725)) (lf 8121131113) (lf 927836092177694764)) (node (node (lf 8633859947400709554314) (lf 1080983764853276756) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 68725987057755) (lf 801734195918815274) (lf 68725987057755) (lf 68725987057755)) (lf 2105535) (lf 1134986279256293392))) (node (node (node (lf 5033517067) (lf 1080969471201902620) (lf 5033517067) (lf 5033517067)) (node (lf 67623924949035) (lf 14094426194) (lf 67623924949035) (lf 67623924949035)) (lf 136905372803301) (lf 3408193)) (node (node (lf 12550627467) (lf 6862972516317008347180) (lf 12550627467) (lf 12550627467)) (node (lf 11953940565910645915652) (lf 134149546344456) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 132507192107241) (lf 3416479)) (node (node (lf 127005338443943) (lf 1080963973643927606) (lf 127005338443943) (lf 127005338443943)) (node (lf 1695889) (lf 115459727441956) (lf 1695889) (lf 1695889)) (lf 16980599027) (lf 981880387217866798)) (node (node (lf 130303739125925) (lf 738665112055087112) (lf 130303739125925) (lf 130303739125925)) (node (lf 1827035) (lf 14764703800) (lf 1827035) (lf 1827035)) (lf 8658034785) (lf 783705505637187600))) (node (node (node (lf 9887652990688889487364) (lf 1135039055815114780) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1548349) (lf 127556167467064) (lf 1548349) (lf 1548349)) (lf 15906726059) (lf 3195211)) (node (node (lf 86441664369572614215221262) (lf 9297996777246626889772) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 581641) (lf 8560027917512914272268) (lf 581641) (lf 581641)) (lf 16577880243) (lf 963859940119330832)) (node (node (lf 57728185999399) (lf 9298239979323086733370) (lf 57728185999399) (lf 57728185999399)) (node (lf 64327672045651) (lf 93469628776486) (lf 64327672045651) (lf 64327672045651)) (lf 114852675792889672658419772) (lf 105564055699520)) (node (node (lf 11142112669538808283150) (lf 12818939916) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1990887) (lf 129755526299716) (lf 1990887) (lf 1990887)) (lf 3285391) (lf 79171280338960)))) (node (node (node (node (lf 106663500660870) (lf 1116985074618007580) (lf 106663500660870) (lf 106663500660870)) (node (lf 16443138213) (lf 1004411579561197604) (lf 16443138213) (lf 16443138213)) (node (lf 16443613413) (lf 1098986069003108408) (lf 16443613413) (lf 16443613413)) (lf 3178789)) (node (node (lf 13892968591) (lf 7084369471799921393704) (lf 13892968591) (lf 13892968591)) (node (lf 16980091053) (lf 990900776048754758) (lf 16980091053) (lf 16980091053)) (lf 139104396091565) (lf 3473761)) (node (node (lf 6510092321) (lf 837765194645454894) (lf 6510092321) (lf 6510092321)) (node (lf 1663173) (lf 127552744914956) (lf 1663173) (lf 1663173)) (lf 8121147479) (lf 864783498371137576)) (node (node (lf 90068884478223274941366282) (lf 981897974504915022) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 991317) (lf 8707745999584586399782) (lf 991317) (lf 991317)) (lf 1056891) (lf 119857706958938))) (node (node (node (lf 13355901063) (lf 100061195714588) (lf 13355901063) (lf 13355901063)) (node (lf 855784546461073558) (lf 1004410480452206634) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15503777959) (lf 9003056046445689634876) (lf 15503777959) (lf 15503777959)) (lf 3457327)) (node (node (lf 1761431) (lf 1080956277062533160) (lf 1761431) (lf 1761431)) (node (lf 1153027620231151776) (lf 90169080578056) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 16040943823) (lf 3457393)) (node (node (lf 88255274378863047984037892) (lf 1135002771931267118) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14832672909) (lf 93469494558756) (lf 14832672909) (lf 14832672909)) (lf 136905775554793) (lf 94568939520044)) (node (node (lf 33538124898341) (lf 136347495694420) (lf 33538124898341) (lf 33538124898341)) (node (lf 68725718605853) (lf 8707709972986590625834) (lf 68725718605853) (lf 68725718605853)) (lf 2056383) (lf 7084306408210998558736))) (node (node (node (lf 13624254603) (lf 113256140750876) (lf 13624254603) (lf 13624254603)) (node (lf 103916399648939) (lf 15570821224) (lf 103916399648939) (lf 103916399648939)) (lf 1117024664621465828) (lf 3522881)) (node (node (lf 51131384569869) (lf 783720899605282860) (lf 51131384569869) (lf 51131384569869)) (node (lf 98531217821735768159698950) (lf 7231970428395444469768) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 17248952553) (lf 3383707)) (node (node (lf 127005875364007) (lf 9298276005921082507318) (lf 127005875364007) (lf 127005875364007)) (node (lf 102157552558725185994768402) (lf 134151425392676) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 16846315739) (lf 1135002774548742190)) (node (node (lf 130304812884133) (lf 846751503112175624) (lf 130304812884133) (lf 130304812884133)) (node (lf 876645) (lf 107764756545596) (lf 876645) (lf 876645)) (lf 8657838145) (lf 6863008529720864587792))) (node (node (node (lf 11611021453) (lf 6862963506918730334248) (lf 11611021453) (lf 11611021453)) (node (lf 33539064438813) (lf 1004410481660166204) (lf 33539064438813) (lf 33539064438813)) (lf 15772246187) (lf 3342667)) (node (node (lf 1564833) (lf 9150449846254446313516) (lf 1564833) (lf 1564833)) (node (lf 7046995977) (lf 6936723446222775697420) (lf 7046995977) (lf 7046995977)) (lf 2007157) (lf 1134996725959720976)) (node (node (lf 57727112224777) (lf 9150512907644345892928) (lf 57727112224777) (lf 57727112224777)) (node (lf 7852433477) (lf 8707628905994274553894) (lf 7852433477) (lf 7852433477)) (lf 139105067245789) (lf 1080969474624847936)) (node (node (lf 855780147877691534) (lf 1004410478438940684) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1990819) (lf 129755660517446) (lf 1990819) (lf 1990819)) (lf 3178765) (lf 9150548910053085855760)))) (node (node (node (node (lf 2483134469) (lf 981879282806915100) (lf 2483134469) (lf 2483134469)) (node (lf 2007229) (lf 1044925280483532836) (lf 2007229) (lf 2007229)) (node (lf 15369543845) (lf 1098999263142838328) (lf 15369543845) (lf 15369543845)) (lf 3326245)) (node (node (lf 1224996691971784716) (lf 9297978760649094119464) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 516143) (lf 990902975072010314) (lf 516143) (lf 516143)) (lf 15906676909) (lf 3162467)) (node (node (lf 1335331) (lf 864786792409727022) (lf 1335331) (lf 1335331)) (node (lf 15906463941) (lf 1062926485121597452) (lf 15906463941) (lf 15906463941)) (lf 16712130743) (lf 92369916264488)) (node (node (lf 129204361732267) (lf 1117005965339394126) (lf 129204361732267) (lf 129204361732267)) (node (lf 104576584825608357357961242) (lf 11408965674) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1007727) (lf 138549404860512))) (node (node (node (lf 2751602697) (lf 981886979388424220) (lf 2751602697) (lf 2751602697)) (node (lf 9076653868811560468630) (lf 12819333180) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7584161895) (lf 9002956971651933814852) (lf 7584161895) (lf 7584161895)) (lf 3309875)) (node (node (lf 1237129) (lf 9150548923247225389096) (lf 1237129) (lf 1237129)) (node (lf 581699) (lf 93467615510536) (lf 581699) (lf 581699)) (lf 16040714415) (lf 3277173)) (node (node (lf 15369314469) (lf 7084387493895012302902) (lf 15369314469) (lf 15369314469)) (node (lf 1695823) (lf 7305676355290286866468) (lf 1695823) (lf 1695823)) (lf 140754200477940) (lf 1116987276527599660)) (node (node (lf 59927477723179) (lf 1135043453861691476) (lf 59927477723179) (lf 59927477723179)) (node (lf 68725718556701) (lf 11945836594) (lf 68725718556701) (lf 68725718556701)) (lf 1958079) (lf 6420241635954756255760))) (node (node (node (lf 13624369291) (lf 136347495596060) (lf 13624369291) (lf 13624369291)) (node (lf 102816351084699) (lf 16376127604) (lf 102816351084699) (lf 102816351084699)) (lf 1117024664621449384) (lf 3260741)) (node (node (lf 85837127663781805736280076) (lf 7084369473998944649260) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 963883583311200390) (lf 8707745983091911983112) (lf 963883583311200390) (lf 963883583311200390)) (lf 7852679219) (lf 756694357259911184)) (node (node (lf 8486285992611741450374) (lf 9150449853951027707962) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1089990970954113218) (lf 7305793448880598712356) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 16846119099) (lf 100066497658934)) (node (node (lf 1062952877763674276) (lf 909801897895477256) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 942187) (lf 127555966140476) (lf 942187) (lf 942187)) (lf 17249018097) (lf 7084387473004291375120))) (node (node (node (lf 1140973575) (lf 7895981175048344272936) (lf 1140973575) (lf 1140973575)) (node (lf 68723839311917) (lf 909834883244310596) (lf 68723839311917) (lf 68723839311917)) (lf 68727060930605) (lf 3162451)) (node (node (lf 1564827) (lf 94564443127852) (lf 1564827) (lf 1564827)) (node (lf 12175328519692063694914) (lf 6936741460621285212172) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 112434676557187077582389332) (lf 100066497314844)) (node (node (lf 128104447402149) (lf 1080969471202066496) (lf 128104447402149) (lf 128104447402149)) (node (lf 1108007568553951430) (lf 107763280150566) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 141304224719069) (lf 1135012670153392192)) (node (node (lf 8781505959233624260750) (lf 945860934504169484) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7047258181) (lf 127558113624156) (lf 7047258181) (lf 7047258181)) (lf 3375377) (lf 1116971880478933008)))) (node (node (node (node (lf 4765048839) (lf 837765192095219740) (lf 4765048839) (lf 4765048839)) (node (lf 31339772796951) (lf 882796792805621798) (lf 31339772796951) (lf 31339772796951)) (node (lf 16040927463) (lf 8560172059089269456956) (lf 16040927463) (lf 16040927463)) (lf 3162411)) (node (node (lf 88520417976457) (lf 9297996775047603634216) (lf 88520417976457) (lf 88520417976457)) (node (lf 1564847) (lf 1099000918718709842) (lf 1564847) (lf 1564847)) (lf 7584211047) (lf 3211625)) (node (node (lf 417827) (lf 927837187193028654) (lf 417827) (lf 417827)) (node (lf 15906463885) (lf 8707745985290935238668) (lf 15906463885) (lf 15906463885)) (lf 16577781943) (lf 783720897659125804)) (node (node (lf 102816082649227) (lf 117654187327572) (lf 102816082649227) (lf 102816082649227)) (node (lf 9224371956933029609626) (lf 115460130095146) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2105595) (lf 837748699420655632))) (node (node (node (lf 92368641532038) (lf 1135009369000722460) (lf 92368641532038) (lf 92368641532038)) (node (lf 66524816023593) (lf 14966882372) (lf 66524816023593) (lf 66524816023593)) (node (lf 108807751488355205487820840) (lf 9003074072938827055186) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3506491)) (node (node (lf 1946378259) (lf 1116985074618466344) (lf 1946378259) (lf 1946378259)) (node (lf 1630403) (lf 108860778528776) (lf 1630403) (lf 1630403)) (lf 1657386792662171752) (lf 3449251)) (node (node (lf 30239724216359) (lf 864791189650931766) (lf 30239724216359) (lf 30239724216359)) (node (lf 16040714439) (lf 11006312484) (lf 16040714439) (lf 16040714439)) (lf 2056315) (lf 837765199141748782)) (node (node (lf 59926403915789) (lf 1117012562409160794) (lf 59926403915789) (lf 59926403915789)) (node (lf 794719) (lf 13153894456) (lf 794719) (lf 794719)) (lf 8658067569) (lf 774698307187736592))) (node (node (node (lf 15944059559947) (lf 1135026961187029020) (lf 15944059559947) (lf 15944059559947)) (node (lf 9224227824150620029098) (lf 105015977410616) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 7181262891) (lf 3211591)) (node (node (lf 778273) (lf 7084387488397454164012) (lf 778273) (lf 778273)) (node (lf 581701) (lf 738667308461096972) (lf 581701) (lf 581701)) (lf 16846332147) (lf 837759150552727568)) (node (node (lf 31338833174565) (lf 1080966172667183162) (lf 31338833174565) (lf 31338833174565)) (node (lf 6241820755) (lf 8560181053094384680996) (lf 6241820755) (lf 6241820755)) (lf 68727329366077) (lf 102265520914490)) (node (node (lf 1062952877763625100) (lf 738667311078342668) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1990885) (lf 111063828348996) (lf 1990885) (lf 1990885)) (lf 3162371) (lf 864770299735310352))) (node (node (node (lf 3154239495) (lf 9150359772062875484200) (lf 3154239495) (lf 3154239495)) (node (lf 106115557187757) (lf 1044942872669577284) (lf 106115557187757) (lf 106115557187757)) (lf 13429788193594314358828) (lf 3178845)) (node (node (lf 1564815) (lf 9150548925446248644652) (lf 1564815) (lf 1564815)) (node (lf 99740291233317385788735498) (lf 8707628891700623392780) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16712114419) (lf 10939432988)) (node (node (lf 127554691580068) (lf 9150548936441364922432) (lf 127554691580068) (lf 127554691580068)) (node (lf 9076798001593970114710) (lf 120957419880486) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 139104664527037) (lf 119857706909780)) (node (node (lf 11289920815357025861650) (lf 1098983321835044876) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 7315693605) (lf 134155988795496) (lf 7315693605) (lf 7315693605)) (lf 3522833) (lf 774711497837576220))))))
set_option maxRecDepth 524288 in
private def p21005 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x152464145eb808e17aa26cc1bd19910f3614b84d886a30ad465542ab88be326a095c40318ed046608c812a85270a4c15541e9852e07a20c8c11d0321063e08e818e85ff0ae417f42fb8216315a167c3bf0799050608d814083d70a5c0f541e7852e079a0ffc2b905f504c608c8130825b04640964133823204ca08fc11f03fd0a9e14982a6854b0a4c15242a385260a8a163c2b5058d0aee15d8350856f0adc167434f85760d3a1ccc3c107310ce61e283388c9f194432746418ca219022ffc6510bfd039e34980e68c0f1a4c30346758d2619d2321c6930cf917f634985fc8c2f190c30b45f58c8617d2003c687000d1a1634386848be71a1c2f946a98d621aba339c6b10ce518be358862e8c531ac431446618d7e198234dc6c70d8919ee363867a8c771b1c31d46978d9e1a5a2f4c6cf0bd119c636786708c731b3c31c46998d521ada341c6a90d051a0635e86808cd31af433445f18d7a17c2305c6c10c15177e36085de8cef1b0433b459d8da2167234bc6cd0b390f6634d83d88c1b1a641ec460b8d2e0f62073c60d01cd17a630580e6800f17a400345e58bca001a2efc5df000d092614a824884970a54125424d852a09321cbc3c1072d0cee1e2833a85f30ae417c42fd85720bf217bc2b905ed0d4e15d835299c30a6c6704ccf8246333a658c3c91961332e0928cca998f0a6c6634cfd821a3282643c5cf190d32b622f8cac82a3022c0a84c7187fe31c21f0c02707c111fe14f847e99f7102c15e46ab85361aaa0f8c29f03e107de14f81f686870f2c1a141a3824a068a0d3c125034d069609281a4873b0f1c1ce430d85820c32118c29d046108d614e8234846f0a7411b42658536099212fc29b04bd097614d825c82b3048c0ac4155824605520adc12302b506a609281a886b30b0c1ac41538246054a16dc2bf05b50dfe1e4837e86fb0f241be437b87920dea117c29d045d08ce14e8232840f049c10341ab824a06aa16cc2bf05b10b5615f82d485af0afc16b435d85860d721bbc3c906ed0de61e48378855b0a6415643a1878e0e821cfc3c7073d0b7615f82dc8d3b104c34e435785860d5a633c3c918cd31be14e8c6e83e7054c0ac842903e5187635f861c99f312b42684cf78cb21ae267ac113056133ce0148cf102ad0b76018842f05b933c60458087001d33be14e8517015a08ca1adc2c306b533b61ed813a99d7041c1358ce981820352673c0c901060402672c40708a5338e084869501aa1826328860899c3153412f4cdf884a114a66ec4a9094e0fc266dc29d015a08ba66cc4170275335e2d085a90b050d6e276835a91cb2394424883d04d2206a66ac5d3091e1612669c3c918aa333c28e837c99970b0423783f091cb332c477826b11c91a760e8813a84c30a6c130462588ba010c1ec818f0d3a190c3124cd1840e003c0cf80c704c5333e012815886af0f1c1e48356999b10b421485b883fb047c0fe4ccb84de09d44ab4cc983822b72663c54d04c1320e2e98c82998b0b0c1ad4cc3822202ea660c0ad046932fe15f842305b117b6091842502a90abe14c811305160aba26cc07903d5106e20d84d9044a0f640a085ed0d39098e14d8262997b0a6c2a6826283eb0a7c0fa4cbb95e22c140db8b10997307c465bc4b509620fc265ac11d00860642659c5a90b3e14ea658c0af06f517ae15c845f0bd632b2657c019195532b608e8047032132ae1fe82c68cb31a1c32c4ca981d203cc05d4c55885e31520a8c5af0b5605440fb4ca789460a5c03c81e88d5b1b1436386ac994b17541584ca3894611dc2604ca1877e172c1e6467987f619e264fc61f0c1d327664685d10b71326e023818e8c671b043194b5d96ba100c1ff8c3a96bb2d6c1fd8b5c9933103409d4c878526321a64bc40d038a04ea64ac6450c571b3c31540d3877e0f340698c938d16180e36386029923044c647c0af01751a7e2e583bf09420cec261869f0ce132362a4854707e104ee090813a82af048c0ab4c5582463152159c2990565322e25184c299131934348c6930d21321e08782aa990b02b408980ba9907129c2dc4c81814200fa29ec54d0b7114e629e85a10a7131fe2e9858298fb1a8c3094c7b8aba11f21f0c3e107b60b62638c119002e31c263cc45b08f131de08c81af026531d622e81b908f131ce32a86a38d7a1a8a04fc09f00e131c60df813298df148405a823298d7012c63546658cca1b043294c6d8cca1b04307412f803204740d88405025d31ae0248c69817202dc0804c678a4202d41bd45ef8cca1b042f74c658a5e14c42dc447f895a07d223dc04d00e10f3e23f83cf08f5318e22d847c8d57155412f461b853e07ca2c6c3cb096e0d0a2c5c58b0b3e16322f6c5ed0c351a7e36786aa8cbb1b0433245e18bc2197230fc6c10c3d19e62af847c8cdb02bc08045e78bce19e22f1c5e30d3d197e2f1865e8bd70bec164c2c90c4507be14f81ee859317ac33642bd857a0b2231ac6350c431af43104c618136317e34785fb8d6217ea62ec0b3001d316e058800e98b302ac00742b185320ac262bc07901313156018815881cb03940708543049a15ac31c86cf0d850aa614982a898a7018c0494c5195e206fc5d14c4f95ba2d340dc8b2e989b06fc5894c1586e20d9460a4c4b823204ba624c029005a0402623c1c1036e2bc2622c1b7037a2cba153c10f054d) (ReplayFast.packedGroup 6 0x178c27c49cd82de057c0b089cc93c705bc09e817c8bc737d40fc8a5b06d2299223ccdfb0c290cc60df8c4a863331f423c416f93c60c9418c8a6b0bc628740ae816f14810c6653583191c42178c1fc8c4b0c1e1854309865d0be61a8c198831913c638842f18a6b07f2279c187832114862924631845b1b590cc6529832313c50c664f182c50bc6287470283190661381650e81ad1c0a178c0d88a24948337844e449e3947629ac50e8e0905c22902198ca1d035a38142f189e30366387218cc3310632383c70e4e218bc6005c00d89e7064a28ea000c243000129ae5358a4e8bc729ac5008a4f143a178c7048a4105d2272270eca1d035a381451d8a53144a0cc40d889e694d70a7450e829f0bda05e44e48cfb143a382470e8a3a94b729ac1088a5a9c3f0fac0d54e1d85c62902555c4cd089d2a8e55583711545381614d829d053e069470281a29c37071c6f745e382ea378221fc5e3087d386614d829d040d252611c89489c2f13846624e158356075a709c04d0355384602180669c1f16bc14d85b7053a0a7c0d68e0f07ca11c40ad80090345383e14d829f035a06cc0d28a249c1b11bc02c81aa9c17100c0984e09853a0a7c703c42f0062056a702c3e50012056a701c3ff026631f46314dad808a36b40344d739ae603526fcc0451bf1380601382da9bff011c22f82fc9bfb011403445818b020a426fdc659058d37e630a85f300d137de270850a9beb0a6c14e863589da081a001cdeb00cd00060008003032218d408f4df3865613426f4c29b053e37a26f8c417057937be14d829f1a8937b602180689bd717c43094de9809a068a6f3c42305b50aee26d80a70575379626b84f89bc713841ae4de1853a0a7c6efc02502a5377625184c0852b0a542a186969bb71734695c10b1a553766092812303e1375e2ed86d09ac713ac6b14dd58a8615aa6c2c00f19e236120a3c61b03ea065c0a383f09ba716842d884d09ba3044c1564dcf8072003a684cd09052537360608543049535c60868d709a9309ec0c58d489b972fb41718be49b930ed44594dc782d62d2a6e2cab9179205bc59f46058d5218126e1c04d024a003a6e0c3af075a26c26dfcb0f037e2d2a6decb03037e2cfa6ddc055019936e62a08d1c989b2d3c6268c009b6f082c6984db5822a0aca6d9c1151b63176c1594daf851632926d6c3af05f9341e08786451a0d36ae0d88a009b532d0458281b117310316134818b0189189e1268627055118a612686278c76191a0e1c4a304d2062c0e186270c5218ac32581e901ba342a6d3c10f1a0d115e0318adc88ab11541ed84569ad704142e583b31ad5369603d81051b4735446d0cc5f012d367e045814d03e9364e25b8d929b3b32ac4b74d9b8a8215aa6c4cd8901a919ce339868e9b3302d41be4d97815e0df2072c18b01c936560c48caa9a3b170468e4d93811e07d26c8c30901920e7a6c7c0350131363604c8c7b01a9362e30480d69b13181c31f4d87894604f41e64d85832a186a6c1c2950c7217a412580a903f208ca6c0c14303ea03ec11a4d7f885e00c416d4d7d832632ae0478caa8c47064400e80070c4535ee011800e9af309d46ba4d158a9634526bbc10f1a0519ee33d868a9aeb0aa406b8d738c0e19326b8c07b012d351e06082731a8d329608a8ca49adf10ec01b8c829adb16842d485888d4f17d43534d6b9a9a33f26b4c5c304da34aa6b3c18b1731359628c85b89ac7139c2dc4d61894a07a26afc01900d135762aa82629ab7062423981da8d9b01e425186cc9ab309e42e182a89aaf04146aacd5119c709cc6714d5380f2025a6a8c3b50b820b3a6a7c5d519e9353634786a90bf61a2431580790946322c1e681690131352e2d582629a9303046a3c5430499351623381a49a87105415e466d879219b26a0c5c31a7f0aa42b58d3d8d36191a69dc18b0499315e2e58c5719f934962e68d249a7318ac2fb4d3798b608d219dc081067534161da8d049a6b155c1d04d058212018c67e8d050d1e03842fd809699c703041da8ce29a6704440524d31815a08ca19cc4a1067134be03d833b05d2130a696c0791a570aa468480969a53128c6924d278326186a692cd0d19ce1302304c6090d95031606285450499348e0b080929a43035c63d80969a3f00940ab4d1d98ae0b3a68dc42502ad198e30486629a3334241544d178a820e6268ac301073d344e1ff81bf18e2344663e847c9a0b042468240e58a8615ac07286c30c5607a2687c301098b032c2ab839e897f13142c884be9a1b041c685c5cd055134262fe864c9a0f173c1544d0599fa324c06b4d038b9e0aa4644cc89059d0ce603d83389a031aa42614cff8a960e7a679c58f0551339e32786b499a70dbc5df4cd1804600fa664c6910d6533062ff8098997312b430d4cab896e186a651c4a503d5326e55e836f158d320e04c85ff098531ee2fd860498ef103466f46ad8d5a15aa630c0fb0175315e2b5869b0d15314e67e8c5f0131008e010802302011b4608982b28d9f318467e459d81ce1672366c097098217fe2ff86b48d8f01ec04c46c5968610045a74695895a07c2320c6410d291b060938cd08c4b047431241f3824607ca35fc29d1981106e08d841a8d7b0a7c65c40d38212034a35bc12319e51ac60918cd28d5f16fc651469387f631ea343c10518a519f61e38ce68ca3)) (q (ReplayFast.packedGroup 6 0x332666484be9dc7181c0684edf9dbe20e413488189dc3339c6854edf84ea09ac4714e279d52389a712cea9016a362c1018e24986306c46184ead99c23ab46634edd9dba09b413c88389dbb259413588648c13150c06086090ad525a60c9828303ad190665786411a8d20f64b4826d04f220f24b4c86904d625a23f1c79f0fc53b6e09a87d7851e077a3d0c125024207523cfc79f0f4209cc3eb45bd8b9216f23cfc26d04f21e7a76cc28304c53b5e24a83f09dab0ca42c44ed3830e05fc01d815a9d3f16ac74f848f19ba0ade147811e803f007c15b4ed185a600ca75dc4c71d7516f62de89869d9f04d40bf4ecd908a254c13989869d970ea44c04ec98292003a763c46b0355255621382d4814b03ac05248479316211c13989549d3f0a3c2808cd49d2f3a7c74b4ec5824a04840ec4ebd826a061a4bfc97f07123af206cc10901b13aee2038ea48b6b16dc2d585b50b463aea761c04b00920402760c02b05b122de45f8385116d3afe02a81009d7b0e0c4bc497f92fe0e3c4b84ebb999a056a104c20904c939fe09281270ed639fc3ad4e8588663a1275cc00905b13ade05482369d6b11ac0d24eb38b56168c2c283330b0d0cfe213833e9d63107c2284eaf824604840be48cb80f2232a058c233046202c40ab4ead818e069a746c3b71d193aae230849a9d53048c09382309b13354413980c11b113a9e326860719d53a9620f844e9ca712cc7294ea3840a098274dc5a30b623a6a750c37b06ee02cc16c4e9f85860afc1bb4e9d824e0b0c27683f08e731cdc39c83f08e631cbc39883f08407080c1194e9b89fe14d247fc2031a6123d647a8389070623ea47ac8f5071e23fa73cc4391cf13a6609281231ce13a5e62e837c9d2b04243d04e9387760e7a748c051034d3a3e2a080c31d1b15a4304c60901a93a2e13c88189d1308046374e87816a08da742c035030138460a1817e991303cc11b42a78b9e32241534deb84ae040215bc41d056d366e065835c9b1702d411a460b803604c2278c4f10c1530c600b8e111bd6312a56cc0c31b16366a56bcc3115b20b7c56b4c3185da0b9c6184c6d98da0bf206cc3b5195e324c06c408b85b2022c0f74947936625dc11d89469d0700b40ac4e81809601c273fc0cb04c931ce0188156956731cc1a84ab19cfe2ac416f8ab29cff0b9c1768b56867f0cfc01882d89cfb168c2d88507089614d273dc255035139e621e887c814b03ec0524e778776033273ac1430d7d39ce0138cbe9ce302140f74e699cd221f2737c02705b139b619f8e569cd722a413d88069cd310e443f4e678012069a08fc5ab0b46047a053c4db014d36166ec8d84828f32dc0a3462583721892720c0431c8136e61d38db89b7f36fc5fe4d298b9a34a2696c10b1a59396620f8e589ca30434728437387520dca198c017066114f614d853c9ccb00641634c6387fa318a6e0c3a91b8137360858d529a0b09ec6824d03821a340a0c7c1b9031d052605881489ab309d46864d5184e6373268ac1071ab132be0848d50856b0eec68a42ab856a32ba08ec11d05550a9e2e782a6855f17541574e639cc639943b1826b0e0d399613682790df1398e3ad877704e61bea0c7c04308ba063a6ccc5211b31398620f84210b71315e1da8c569cbf064c6fd4e5d809a012430d4e5b82f6326216bc02f05ad3966230840707e1395e21382d89cab00ac0804149829208d26e3c1711b8d299e0b7816302be299a697c4a100f6193432585fd0cea1aa469780989ca712bc1f84e5180f2368467e4d798212173c6bc4e4f88ee16fc2604e4d8b4616ac2c145338ba214ca33ec1110cfa373a725c5d90da10dce06183729c93042406a43738212035a15dc3730575391e02681c900e1381670288529c8b05d401f4e43809a069a367c10d0d9d39060da80cf00d136360828d8c9c7f156c1de4e3d88ce06a271dc0911c7312ec1a54e37935226bc1d488569c6b383c53d4e3388220af2718c467093517962f28669150538be33283509c5b0f1c42c89ab075226c2715c3c707960c3602c846f061938a6004807089f3006c27c4e27846608d41018e2582960fc26b0c0811ac1388e0848e1d9c3a0b3a710c5cb19fa387666484c29a0334043254d3d9a7a15a2707c3c9078e0d621abc4e106ad382601382d69c0b2164428c3a710a137ee2ab80cb04c534fe2e185411a7d36b6091812102fd35d61428cc69ad3175c29d453d8ba614f265ac61718e131f62a5839c955707640ef828303552a0e02281ff88b607fa52fc45d037232d208fc5090b09029e053811f14be04ca535c6150cb2299600d8405058d16060e9829b0532160252fc6330c1d17a62f4864494b734440984a47820e35d2520c1c91bd128ae202801b026511e6202801b08f12876002811e88f311e409949ff88ba11f2473c27911cd27de23981d693d70f741f5850a8d77042c6b443d587aa07f2095c12b041a28022f1c1c51bd104ae09584050806084454144f988f2312a269c407155504ae51d816f003604ac35d86170262057c51a412b803608446fa816f025627dc4ff89eb06d213e2095c20b1c320fac1088df50bc6134c50e8a57025614ac515412b825614ac52f412b803611e40954a1d85360a7c70944d39bea08442f1801b02de134c27cc15f09f1178e52b8369148d13e623c813089a7386426981f914b6) (q (ReplayFast.packedGroup 6 0x1afa68cc10b04ea018c68c4f7b840233ba650c26b1a192b66060827301ad19ee1d78ad8872f04241d48ca10cf60e5a7bcc3711cc935961e48d649cbf0f9c1ef8452976f358c10345658826061a06ecb97176e090c5de409b8506397a04ac09501ba026a279c4f308ea15927bbc0f304c13dd62e180c3075e291a6edc07b1bb50e66167867b073118a61358d0d018218a267ac5d919e93dce2ed8cf49d4715447514f7184fa0ab2664ccc919f93afe0d180511d7d3dbe0af816115713bee77d8b729edb141429c4f2387f204b257fc44508960fc2574cae9035e2bfa750cea10435250e27a894296470d841b78b229b3304947914bb19b322d8c5da4b5b8a2e08ca58fccdd09a1187630e8bb116b606c458f4f6b867a39ca7b4c3ff06320cc269ac5051a693d9e11c813f16e53d960e38f0c99ef0f241e58f6089f70da47328cf709f50d4e26a83529ec7176c2684f6188460b527afc3bb1b213d76064800e85530aa42b342c18a9e0b041cf4f5982f2115208ac11505590d6e065855306b63d627adc0cb1eb3155c13042a98d96193c1544f5788463802750c3e307de142a17fc4090a150b06160840f05fd34d62e8853686ab0d5428c8ea08aa7032c69a454f8a9e154c1f84f55884214641f8445f8cca011a17fc46507e1011e1e283c1008e117c17f4f5383c2381a7a6c2f71e9a3d427a7c3c507823d3a7a8c3c1077e15741dc42f7878a0f0422d82f69e9f011417c4f4d8cba19fa7a5c39b06ba0d6428c8d96807300e46614f4988b60bf27a3c3b504f2340a153c10f054d39160128e449e8b0a7428b85b89e8717347954f3f80623cfa7a0c44708820fc2624cc4902b53cfe21782d89e7b327c0994f3b8a3a0df255fc3e507ba114a274c2df157d139627484e50b710dfe28c85b909d20dfa79cccbf08463b04018847e9e6f10940ac4f3589be13742dc4ca3820a09ec03180d6810302046514ee584f23b92799c407089d3cc6289851107e117fe2e682fb0bfe322a76bc4871dad34260858d089907042c03d85cd0942320a684cd09013139d628b8e749b6b17646da430b86160d0a797c5d10b053cb628a837c9e57128c03c8d6e9dd72fec1b58be896673bac17882eb15792be657c8b3302da059c5944f29885616e2793ce61089d3c7e78f84549e4b2f1c5e5855d179915162a280da92ab35fc0fa84b712a937666ec800f19e200940fa4f23824607da790c10b055134be08585cd1a5e0aa2773c5c51dcd3c7e0be8f1d884a113a78dc3e7089d346668c809a9e330f9c7604f1787b60f9424d4af997922be459f4f15804e00fa787cbe305de2b0277bc8b1087222ba77ac46309353bbe2d5859f09a13b76147858a9c2b002470a4627888e110464640db84d2062c2e684a301b607a406e80e10c4d036e316862b0c76191412680db1a153b361348d669c47110c2248c8c9b17108c2284c738b96388a402c26d1009314640388a904e62262433c26d10cd313e76e8ecc9317172c2e0898a90870ecc1d28842917322e446083af1019202e1d9880a974310ec25f4b0f961e06c45d0419983323c3a2e3c4731ddd16f62e385bc8407146c101433b894a0cea198c3ff066123fe28d88fe976b14846c54b63885e31ca59ac5ab0b46107c5928b350b092c6e5e48b1b177d2cd62848ef696672e040af8b4a964b131c77a4b1b85c22f0257cc16316e52bde295852d17fd2b8e0db8b1a95c3313c76f8c5103622c42324c8d9027e233230ec61d037e06e459a461d95f206cc571417382e6187432441b7836e2b8256dcb63176a2c920dbc1c1036e06f456d4ae196662b840d98af6966706fc5994e57804e395a25cc41f097125ce4ba8841075225ca789c3b90d031a0432a4f11905e04fc4114f0f818e3b62785cf0b17ad3c36209813a9e172d040b18b749e132fdc5f582e117c52b7e56f8b169e0f0a3c66a4891847622424a0c941129b08e411f894c885310a40aa4f0583263b62598c88d04d6200a0b4cab9179205a45b94adf966206e456f4bad90fe0e4443d4b5190e221fc11d886c962f2d4458b81b117593b7e62781b318a12cce0dc81c1166518f676f863c99cf339c6854941930a08f44a048939146224c11d88be9e072f245df82ef15713c0621e843b1365339e67384c09027090c40948e191d6205413588e090170e944054eff86e211e277ec23f047a235a77dc16b1569371e21481568d8b1b14201840517d10ade24a82b69b8b37146e38ac302da2aba27dc4d509f53be65628aaf03662ada77bc50508a53bd620f8ef3880e11426e5cdcb15862afc1708abc9b97372c17482ef17b938762848e1c823f16ac2d18585023e38762808cdc8e231c4438b838d0e3130fe2e58e1c916f22dc1c48391116902960528cc2976b06c45da4b9d88b62e7261dcc59017530d661f8c3b06c630d261fc36106de30fa688c1bf1a2113b6276835c9de30ffc0984eef87fa2d7231ec63d10893bb65df8bed97820b8c55c4baf975e2fb416f8be4975f0b941758bdc97472e8c5d74eeb95860bb45f24ee996962e840d98bfc988b2e6c0d98b42974731145d181af169934065cc81b917b1311e0da8c4717452ebe5cc8bd903662d025aac5cd1a02343231ec95304de23b2317c63d0c5e358258dcb1b175e06c45aa4ee78872130a772c0c307523922589cb0f0a522c4a260c5cd0981) (ReplayFast.packedGroup 6 0x170c083867a86373dd43b38d40810313041208fdd024e049412e812316da02f4161831b0df61c042e18239054a193432286430c56020419685eb1a2d0cb61d586fe8637048c0908b2b024a2db41208781171a1e1c5c5831b065a2e245c38cad193e28aa644c1071a811e1e091812116560edc23c8323170d1e060918121098209047ee8127024a097c29f8b6d165627dc3bfc7250e121cb43798239075e041c7ba8d3d1a7e005c2018f3d14bd1df60938123024a097c12e85a919111d9e239805d03b91d2e37c80630dbd1d261f183e908a1106e0c6841a898333d43a442c38586048c0928e7109811d260938121055e3a823a3c0af1e591a560d68121001a04947db459d8866060a260c2c309821a541a54225848e088c112859c8d2b048c09286948e8701ec6844741876a35da39fc73f0f1e1c0c1d687808e7f1cfc38083a50dfd1cfe1d483b30efd1c7613687228deb1bd4379826b0e451bd613482750df11b6e3bf86ff0e521d9c3c380631ee91aee085877c89eb09b479044c1811e12dc6cc42c389821bd435d82c30e3a13d43a08349068a1b6c3a4874300c6173c03d8d2a89831bd439f82c30e3a13d43a08121024a1d2c6ac864b0d521d1c3a184a11dbe13023a3c2c30e3a13d43a086f50e961cfc3a383470db51d1e6ac864b0d52173409081251a320bc45708473097d1cfe35d84f50e821d2439f86030c8e369a39fc7490dea01746d886bb06e61d1c7ee873f018203426d8c4f50e82041c37a474f82420494365832b17451b2e09081251b511aee161871d09ea1d0413482770e7e3fa43a742c38242049416186bb1fb519ee090812503ae0754239805d0cf51aee35d828f0e9d1aee141873f058613d43a08491068a3b143a1805d00de1b6c03d86ba85871b2c161812702420a3c10d4745824e04941438ce08d971bd43a784f50e823b943a442c389ea1d04361874f058609e437a42c38dea1b0c3a784ef09ea1d043a287470d960b0a3a2c4f50e821d2c361874f09de17347ee873f0a861d142b486cb8d96193c68a4745876e1d123a6c1270246336a161c3af05851b0e14786c28e7b017476246c38242049424c81d68acf048c5ba44f5824e048c27a8cdb0e7913d672587af1fd61d340898db10e96171427a8fb10e7e0abc3a785430e3a11dc2b386c30c720f8c1f6849b17963ec439f81230dea354410e8b829fd73ec439f82af0e9e09cc37a4fb9824204947dc44f589ea0abc3a744f59c961d3427a87449f63049c092827d04ba03a47d8825e9dcb345432686071dc93f760658fdc9dcb09e41da81090f0a3b94724873f0e8e02f47ee4fe9824e04941428ce09fcf12c40fb4fe58b9234227f1c42502f2333a721c26104ba11b472143f7880a0fdc5a54fe18a2610c269ec5c31a7a0a9261bc2bf0aa215547a04c3386de0d8c619435f86da0dac1af8c3693830eb41db83b313813f7e0848107020a1f7a7eec127024a155c1324ad5820e0414370456b876a15aa567c2bf0112023400742e185c22b3c1748c1e85c30b8c1708ad4980f0ba46034acd8c960a8a565cacb05c22b32608c2e305de30427edc49103ad3f660bc84509faf145c4234fd586860d2a7e9c05d03b13f362518fcc9fa3018c7b7c18b15e13bee7b78efa9f9f16ac2c34fcd827a07aa674c2011a612f862d485868f2b2e5c59f81b317951e365cb8b3f03622c0a3c2c27319d11e0e1d481090b823a3a3bec4a119cd0e062268182857f1e0c3ca8381057e1df21c0c381070e1e123bec77d071a1e323cac7830f2a0e147e6478b86de2f823c1c78b0f050b36166833a984f17342614c21984e0d846104fcd8f161df26b9cd731e413f2e08380c301a90b0e2a085c30ad10afe15f82c31f59291e0318a469f9303e42dc460b880a182a118c51704613f1e248845089f3101427c4fc580260ffc18c8c4a9eef0804118822f0b523dda7e1c40518953f062d4859f0a6d3efe2d485849f7b04d40be4fbb80ba3b6a76fc4731dbd36860868da1059d039613880e49f7301bc0ea4fb780e22b826b7c07b094235ba7dac05d15b131ee63d83729f670a247b94fb18b3e0ac27d7cba1006e3302671cce3195d3eb605783789f57080410d479585863e3a3c5c2c307160e3c1c187951f1e1e2a7d4c18b1ae335c469c8d609f4f35d42a682110b0d1636047858c89f7100427d4b1f87b60f9c2208b1e9f4b0d1479f4fa39f4622fc1c788ac9f470e441c588b091730e441c589789017202c45c4b5b84022d6a7d0c5070a7137561368dd48c93192443a4d1d876a042468e4f9f868e38227cec42b0a2a38027cdc4ab1cad3e660ec821503b537ae23084630b7136de24b848907e1259e6db81130b420aca433ccb707e2119c30d422b845637aa423c5d10a75106628384189077211c433883b04f2259a433c26b10cd3e5e2d885a30a75140e27e850307e13e5610c85389f27119c7c947af851237423d6c7af04761eb250ec1df009a075a0c8c243143a06427c9ce3d034a01440fa42dd96c631546558c6f05b936de6db8dd09f2302140fa4f8f815e3e3628a837a872f030c1cb4f8b82120ea41674c47815a3a0a588c267188e32ea26cc4d9169a06ec5884e878a423a1a7c4c19b0aaa0992107c20f18dd3e1e19e8f3e9f0b111c7984f8387ce0f7c2274f8182b217b4014861a9eff0cf416c4f7d8a2e)))) (q (q (ReplayFast.packedGroup 6 0x62c6b086310c5a1a4431d8d3b0b1e0b3c372c3b30dc91c9e16187270ef21cbc381818b020a018c6b08d391aa51c9e1618079001a01c404082670ef61e2437e87650e4e173c62c47898102099c1618789193a1c923c4c08104ce0b0c0c58d711ac2018c3158d070df51dee04082c305161dcc3838c8d0e751dce16181250dfa3f443934757858604342fe8675192a1b1a166c08104ce0b0c09381230eda1de43ab85c31d0e3c843c4864d0cea0b323b4c12702463a1c11b8769070e1dca3b0c70505861bb43c9877b0102099c62e87990ec21dbc64ecda70c9a17f433a82fb192b0b9c19d476181020b0c14682810e661d84646c0631f51317604082671b4a0ed40318d770e660a243b74c5b880e126a017c02f1ca931660318d2a80b3016423781a68733030c084839898a704346294c3b87d210942118033001d30ce2238c370a9e0332613c4d1175716c42d18534975333047734b99884a048c204853118ca3cd423683f090cf10947ec4427884e3ca215fc2bf10cd140e15f850297270afc6db4b91857e3b5a58fc2bf163d2e3e15f8f8495ff0afc57f42c1857e0b022a7c2bf0a9d2e3615f8f5497170afc7ae4b89857e37625c3c2bf1c45189e15f862696e30afc7984b6d857e34da596c2bf1e812cae15f8c3a962b0afc70e411f857e047a578c2bf1c4d2bbe15f8e2495bf0afc74f4ab7857e3b2251cc2bf1ca519f615f867c94570afc72c4a15857e373a502c2bf1b09051e15f814693ef0afc6e149cd857e32da4c5c2bf1af51ade15f86b68f430afc66e46c1857e1b0235ec2bf0d791e1e15f8c9c8f030afc646477f857e316a3bec2bf18b11a4e15f8c5c801f0afc00743f1857e0fc21ebc3d70d251dae3a286f88ecf020414486e08eab0a2c39d474f81021cac147874d0eb11cae3a687208e3b020413382c303161d443958fdd04fa1bdc3aa871d0ea51cae0408751050a1d6238ec107075e18240dc8d3e8dff04840928ade8deb05bc50a816714091b2e07b8fc88d2f0db4619467b8b863752321c4a3184d182613c8f7486ab0f9c1aa45ff82163d0a2f5c01b1f8517a64e68a008acf152c749450f88023de201cc0ab007114362e7898a89eb0afc0f082c319e1136e139860889830ebc747441b9df62ca459f8165155d0cbe5978b6702c200fc55b432d82420494597424795e206bc56e42278242048c57c41e59b4e32540f540a78eb6030437d4081814e0cb4093812501023384161812309821c8c379872f0182042426d822716ea091c0f281e308361c841978d4f0e49106e16181e303ca0efc14b82250b9e106a26dc127024a020467086f508350cbe1df82c3052e049c09185cf1b4e193432280e7065e1a5a260c32d024e04940408ce10586062c37c8121001a1d3c13a81af036a1d6c6d7807115b9106e1578724865b02046a7832d024e04940408ce1014e106c392432d824e04940408ce1065a136c260875a89b706b409381250102338400684db00e21d2c578432d824a0cb41378b9889b73294040432d81020cb413482af0df513060d68127024a0204670841b8dea2e62199c6fb076a1db2196c12517310c6e19683b506350cb6196870086370ebc3c7408186360cac0408121024a2e8a18dc31b0d96020218dc31b0102130413b827b0df50c6e04084c10eee0c6c13a870686370204161812506361c6c2b3813f0eb21df46b387628637049c09282c301020ccc0c5876304ba0c6c377803d19510cce0938123024a2db45d48bab043a336c3ac431b81020b0c2608777024a0c6c7668762863713043bb810b058601e40488081035a0a5c093800d024604947ee825d0efa1e4405e875900e21c1c1e0827500c62bbc58a821d044617a415142a58a7e15042a18e7e84531914315864d052e01e408583cd0452039a122c5c31e42345436a40dd8496106c1264081810236b42198123024205f401a80a701ba0b0c0938cdb007a1c8436c80790bfe1ccc226873704763f9211bc127024608c2113c127177103762608725014f048409280a6810313040938121024a0204113870f0e4a1d6c11b8245054a090c06e8b2e854b049c0908125167a03760af80dc848b049c091812516ce090c5b842378f421304387806f046d089e1228fb90586089c04084c107de049c09083e307da048c1f481250e761c8c19985c316ea28e45a08b99027e07940af8721054a3a1c322872b052a143c7be8738848b089c04084c11cc608de090800b02462dd45a08161007e2aea113c08105860a5c0938123024a1c6c384870d0636170c7dc86d716ea28e45cc8bb900f2042c27a81e5048a193432280e7052a02a4113850d046e1c2a199c71d0e490cbe2868eb686371c6c136870c8103048409280810e76029e3d0832b03ad02063be84c10586048c040831b0bd6029c7b386fa863b00646f640a785861304092808106361df42f5813f1fba048413c87250ed60ebc05381d502460c741998b7e863b09040908123024a2cb45b78b93063a2e44656861f0c1e0cbc5158b8e814f130413c8725024a04844fb400189b6000405345eb8ea609e437b431b8e1e09e4378408189820b0c18d8081027e17ac384431b824e049412f853f0efa3f7409087530e421d5437b8107075e0c6a040c12302422cac093812516da097c29f8fdd048213043bf80810bd73f7438787150de2) (q (ReplayFast.packedGroup 6 0x20413384a5054608e43a740658c9a18fc040826705861b6437080650dbd001e04082670586089406286ef05163fa414786e10dbe1b5436c81070182001c31f864d00cb33cc69d4007818a08943778fe90dbe181c032800703f61d3436e4065818a08943778081051e1b641618fe90dbe062c09381251729001e08b80c5044a1bbc040828f0db21b54092812104ce1b4c006807105161b8408382c31fd21b7c0c580c1015201fc03e80d100ca001c31b86190bbe183c09180d701ce382c09883d103fa050458b821d16dd05060628081044a1bbc14786d905863fa436f818b024a15fc5d240e7818a020411286ef051e1b641618fe90dbe062c19640d78242048c0928473037e2c9c37f821d07aa0502054c0c50102089437786d51fd21b7c060828b051e1b6436682c303161b840838297024e048c09280a90dba035c5b48a290441035e16182970246049406b821f01cd035e09181251436087451640a9818a020411286ef0daa3fa436f80c105160a3c36c86cd0dc2041c1618297024e048c743822f0dce02a41e180e6818b1a5411282c300f208a40408267001a035c1458fe900e2088c12586f30df2062c1b98f210c8a18ac31c81e9018a165c3808d3b017a0ad21b9c5cf0e05092e30482250d2a020406b828b1fd20034038822304920b0c03c826707de0f8c1f683e906e61c8c06083810c6218fc3268f210546163c2c885c9049607ac39c821d046e1c821c0c0810516092411482670bfa0d1439985cd1a1a192c35482c3094601e4090812309863a1404c43738c12089434a808101ae0a2c7f4800d00e2088c1b983ad070219321d6c08104ce369c3af4381858601e42fe8687006a3aba1b9c0630d2a003403882c3024a3dba111c249058601e414b81270246049425280a70df61d6c031818b0d9a27945798aeb01ce088c054822f0ea5092608581050df5035e11280d7020a1c1a06bc695044a1cec304808107c60fb412487631fba09f431687910e0e030c39d80630eee0b0c03c808104ce0dcc34380350702193430380d7075a1b6a1c0c08104ce04840918f210b920e043cd43738f221c1c39d80630102099c2fc860306e61e5a124c695044a1cec12480c10e0d0926161818b00f21b3412483bf0f2d09261618297024e048c07380a9049208bc3ac424982460494124821f843e088c5b546cd8586062c04082670c6218fc0f485971a750926040826705860a5c0938123024a09245b4863f0443039c1108ba68d2b0894040828f0ad61c1c16686950f310b360408267059a34322b5c08105120a3c3bb44a581021d5439242fb876a1baa140c5430102099c2b586ea844b1824114808104ce0d1411286ed0dd60bec6bb83b50da9089625282c300f208943c982810e661c1431dc0631b450a06040826705121c143a0876e844b0b0c03c8281044a1a442fe80990c7632bc040826705121bec16682448c7700d416184a30102099c090812305121c0c3b6859d16a9089604082670c9a342c31d808104ce193468582c300f2128c31881eb194e18fc2df83bf058601e414b808105120a0c37d875b014e1da46a882250ea50a061f783e307da0fa4140873107161ca2140c3e307da156c24d85bf05860484092847705021b32304c6f10e9a1c2c37e871b0dca1c2436b80810586049c0068123024a018c038860904fa1c340c58af315d6087457a46fd8dca1c2436b82c3001a04947f4870d00e23f4437846098ab6020438782910c123f7438a46e581021bc4147871b05121c3c68a864d0d2232bc38b46af85861b5c09f86dc8d2b0d1411446758a2a14da316c49b0d29129608681050e050b3616682c2812f043404b431b80f2314a114ce3904510bee16186d5195e1a3c35486af0ece1b62166c64d0c9617f435482fb05e2190a140c05d15c108a6040822905020b34141875e859b0204166831b05120204141875a863702041338d77076a0ea41d9875d1fba1d143c842cd8102099c37c876b1fba09fc38386fb063635da140c2c3059a01e4114808104ce0a04316810d094a1bf437d8da70c9a17f433a8c9501311296086808104ce0b0c252862f00c6354c2fd868f0c9632bc6d387770eb6153473f44a58102099c1d484a51aee1c92316c2c30102099c397875f0e06018c7ee81051aa61e3c2fc80c30c061cfc06b4281859a08a404082c30c5a1cbc3af870300c63f7414081051aa61e3c3cb85f901860c6c371c603194518b60068071059a08a4040826702420494086862d0de61be47ee82810e021c1c76f8db88c5b043404082c30c5a18bc0318d530bf61a3c65786e305161d8a371c0811fba0a043c8462f8e463f74396462d8102129413e8722894b043404082670586018c63d8d52859b08a404086d50dd61b7c7ee86e9075209f404082671aee1b82114c08104ce18b411486d50dd618bc37086e51aed08a63168081051208a43168761094a1b8c24882cc8dc71bec6ab8776894b1b0c31642cd8586020413385cf0e7a34b2114c62d010208a41478796845318b43bc87030dc61db406082c3094a0f140408267048a0b342e1864504520a52371c289010118ee144876c8c5f0a843b3462d801a01c4161862d0e4e1dcc31d872f0e06062c3178d488c770b0c31d818b1aae1bca31dc2c31ac21d5c318462d8102099c16186d50dc61bac36c81090182) (ReplayFast.packedGroup 6 0xd1c1f044279ad214e42078b70883b15742b18bda87fb0a6c17d800e87df1eec3dc823b0f810fb66cb88f487c736d46d98454822b0a2408a43d98b5e0e7a1eacdbd1795046e2d985a70a6d000e0df8002822f2f045b98bcb023610745e68117178d0f2622d8c6c80a7015c029828a84a3094412b81dc8017002c004844118650a4e1e48293164206c45d94293836606fc57d417382e60a4a1e8c25b03550e5614d8c370315045e5e18bc507f6116c15c839509aa18341ec86690bce045a1e5cb8b0612016a1e4cae516c206e459b43c7818e003a1d6c29d015a0402041c08901060d2a1c4cdfb09d90e06088808502010d565c68e96861b0b541aa830c86ff067c0638d4b0c3508ae2038d8a805b00b401481008147028c04e80ad19de040433e822b1b750dce02a810086cb142c09684dd09be1324267818a825b3c6c285406787fe04b2017c067005d0d5e0338b9886a7019c213433380ce37aa115c06704550cbe0338ebe865b019c5db431f80ce0dfa18bc0671e4d0bee0338ec2859b019c27242a780ce3cd2152c06718910a8e0338cd0852f019c7a2428b80ce31a2140c0671cc1092e033853c8493019c6b1424580ce262a011c0670045090603386508453019c666422580ce1e1a0f3c06718c906360338c6a8317019c2dc410180ce04020b0cb710a6d04fe033802f05b102a603381230ada15d42428ccd07e1019e0b082df00ce2944175816080cf058409f80a9149a0f2c739818d031627cc188832715122a440228067055506360b082c503ce0d840c6406782c20ff400c813f079639cc32d86550bea185c3518c71141e396c0d680671c7631e2111c02502f2346a110c23f12f9087e13c82a682c3058451f400398e2005c00141fd87ce0f7c22841fb870a268a0c6c357151904fe0548a4d031a04fc19089d2827f0b1416f813e83cf079c54283611c1e2a7a0f3c36f06c638d20c6c0a9149a0b9c190813e831702a41948a4c82c302a41908a4c827f04fc5288cf713aa0bb453a413f85d604fa0a0c42508a100061218000827f0b941e483cb14ea0bc470489d2822f3d24002835281e3185c30540e794d6182a054c0f10152039c07883c71c6d03e611f8948815302a4282811681e316b408b85a5074603c42c48217015103c608b80a90afe0d5c09f8a7309320e8c2d280f101f20ac47d383c70c7a0e941d98843102e09a441b413f86460d9409f8117093202a42bf83c714de29e41ca82191416050419589ee828306ec0678816827f045c24c80a90afe16b407c8e2b063e0c5c1318a2f14de27bc10881b5019e204c52e40a98b4a16b41d181170152160a08bc13f022e38b209fc3c7138204fc1d283ab10c904fe1e389c110be0ec442e40a981520504707813e82830d9c1b28323150904fe54f8371064629ea054c473074616b42d283c70796045c7168587091a099c09f8853109a215425080a9051625ca09fc5ad0b4a0e8c08b8e2d0b0e099c2468473078e0f2c09f83a90212263c4d384a119ce25cc1e383c9133a0e1c72589a8827f11cc08b8e2d0b5a16941d18587091a26b41e589910942099c1458d2512e9045e1e3811710a2214a08bc3c7076a0ebc4d240e787920e4406bc389133d03163f283b10fe5030e004803e8153043c67340a78b62168c25984af0127019429b407f94ce1bd203ec48509262dc2032c50709fe0fc2003c00705860204091807f00ca0a24141807c80cb0194003815d001604840918125065d0196032800705860484091809303622ca409f874d0e39024e032800702420034091812500e22b74576815f0f1901f63ad874d1ece1d42032c07f00fa019404082670e761c8c317827d0de6092439283af0186170c6b9407f824a0b0c003807d0126003403f80711fa2020403282410522048c053813f1c962dcc11e8736814f0494161807d0126003403f80711fa21caa049c07f000e0b0c0908123024a1bcc0c58b67165e057c5cb407f800e0204144807f0df60b0c091874d1ece1bda03fc07d01020a2412482c300f2099c060807f0ad6024c02e83331a41024e03f8ec508e60204144856b054a01f413384910ede315c3b6407f800e05741f183e900fe3b147e3822680ff01f4040828904920194114807f059a0d143cc407f80ba001c161807d00f2020413382450c9a17f401b809280fb019404082670dde01f43b382830b86091436f86d50c9a191c08386070d360a042398ec500ba0bec56c407d80fa0194377808104ce0b0c090800d024a1b640c586df1fba09f437486d500e21b842a083af1dbe322203ec00702ba048c092807c80cb1b0c03280070586048c0928fe90de61be40c58b67027e1d3437b4065800e02041338121001a048c147828b1fd201c456a80650182029c36f87230e9601fc22b8aed0bf6057c5664065800e057404082c3024604941478fe900ca1b6436f818b00fb2d9c3a686ae80cb156c040828f05163fa403285fd001a01c400382c30242048c092807900fe3f44054807d018a2ca203ec081051e156c03e86450c560b0c03c812301ae079c1e6818d0946344c399848d1705035e16180c5827e1caa054cadd1a462bb203fc2c300f2003403880070242048c391874b08ae1a1c0b08aec80cb003403880070102099c161812102461934032807900fa115c03186cd15da1d6c0af82a280fb))) (q (ReplayFast.packedGroup 6 0x70458348dd88d60192058c0b10bd911ae235846d03cd10b621685388ac7158c2d48d34914b085c37388a4915303d40fb442d843237121bbcd7f18ce31541bb8379085a3a0a452c833080e126c22884210be9067e12f819f001d227e429897504d62572132c9c107620992448c89112ae09cc4c647d392f60ed442047b987d61ee20ddc1bb0fa625ec139895083771f4c13c826b12c106de0db81ba91330f946678fe6912f0dbc1b18c1a89cb139447e88eb04f22052448c83d1091218e2548430909b16cc2d3853a8a6b16cc2d3853485930b24426485f881e0ccc2b6849a90b311e416f8b4485772d145a382bb167920460d688108ca30a5c32847198f361c62428c29d0a2e0cca26ec49509b90b2621e82c91311213616488a49097174426e48438ba2161a357c29d0d5d20fe12b8e1f040d20de1478590906b145c3c4479980361e6228fc51f1a3d20ce1f283dd08a120b603286e690370a240ef48178a0a162a409c0271cd9204602c8ae0900f1d746cd825c900b2f3c16f8bd090072284459827910111f963f28eea8fe7334c5e647e586de0db45f147d3906a2164136884082c72dfc5fb816316911ee61ef849a8f372bdc5e4852717991e6600c8adc8873367c50242c9887610e445341f3876e136a042cde1004a377c04281f2823b04741648dfe861b0f9c18643958bae0e52054c49301511e5e13a8c5887330ea41cc42bf8f220afa3c9c52115dd051e3c881468d7b1e4435e47698ed228d23aec5510eb91d9e3b38a3486ff071423d4087810e0dfa1c0c29f070109560e582548f233a640034229827a08a23c7c1051ae5171613a8a4689e71714279478d837e3da23c4cea9001d047e040811e829f31bc0a78e9c8f0f1cfc477477f96862f9c0df8b068c4b135c31244718692001c238477b96ee057c5a140f981f224fc11e89788b7b16f42e0898c8eef08cc754877e8dd71bac091822e8ee7175c264800b0315132e5df8479167d092626384cb084a09221d0ccc507411dbe7548b6c8edb22c444888a0850f0a1c0d5476b833a0762389cb2b191e1c4a3b4c16f02ca2722049c4410bae2e3c049476782de057c5004765870a22aa06bc0d7135d1d8e424823d10591d865ba816717ad0c7e0578d970b660c7a3afc7610ebd1c5e44c888d04762272389c717070a1c4a3b0cc5104f209ac44f475f90222014403475d840a097a3adcec7001216d2238c7a108e11d6631386f283f70e2c1c881fa8eaf2e1c0c5454f8a9e1e840c5463f8c7e062a3aac5d7163d00b66238111005a0e040ab45898ba6162239bc73711d91d4e02a800e8ea323644758f6711991d3e5a08479179d1d2e13988de8e8b031c33647318e620e2c1c789028e7f206c13c89088e7b09ac473473b8a9a1bca39cc5ab0b111cde74589048dbb16a436e47339dfa23bc11c88dc894f144c42344a5894e12a4252422982de08a2398c8fb072223da1ecc0f707b11cbe6e488088e5b03cc02d877e8e57032406385588e4f1c9c5fb472987660ec440842538a4202d4754820307e1080614882530401142e153850a8e4f2b041748bea863f0c7c79d83f08e4b016c06382908e472d0c5bb815f177d1c865838b4303622e6a38ec0810a0616121d2c80f100608ec4034265874a217a100c20104c91c6e12f80cc836706cc0df8afc8e2b350c29a46d384161b4a0ddcae315d206d40dd8b3a8e1f0f1c14846f787b60f9c28542698dee09a441982711095092614e83f10a36092405841bd977a2cfc0de8bca8e1b2f3c385c2ed15751c262eb8b1f1ba6134429a8707894e01920dccae703722ce2382c9e714a606fc5004703912e22a411d88c48e032c0c5e581c117791bfe5888d0119751bf66228be68df7289452981b314011be602a81a7095a2e22134c26904ee20fa37bc27504f609bc4ac46f5834a068c1f28eb88de7174c2c246f1944a06bc50042479b52091c0dd81b5165d13ae275821a8ddb06b46f786ec89b313645a08b05037e2f62377cf3b02b51bb65128dab13cd1bae28d82328413082414846e980aa39ea238c47107e10a96152817c835301540d445c7880210142e38b64854b109415246e78b62168c29b46e58aa2155457f46e188463cea36fc5b301fa0df236ec471171917e62a88264865f17e419746db8666126a36cc5d309a11b5e70386d598de35fa369c26505211b362eb8c268d8700bc16d46af8a36062a129c5a904a608ca34ac02902b11a1e0048b88849f0a441278d308cd3174414b4655895a0784161829f0bae2dc40c546518452056231fcd650a3a0fc231ec63d16ae0b945ac463d85d60b7c5af43a78fba1fac11d87d2818b03141d283a70fd918de2818baa8c6326bc4db83b510ad18be43483b110c5146e28f851b07e118b65c5839e8c333e4c0f8460d88ce0fc212ac2550c13015471e45f984aa04022fac5730af6062a2f3cb870b11177e27a81f48b7302043c085628b4b1694296852b185d16b62d68c1f05ca30622d6c2df05d6308a26ecb710a690b8617084dd183116966028527180516462b185a9108d163e04085d3023e13422b5c13d02de0924116833307e1158e28285418ba2161229ec5a90b3e14d2272c4e504ee09d442c44e592f609ec42044df9cd609d413b881089bb308c1778ad089ab2dc411244b3840a086a257c575054d12960328baa8943) (q (ReplayFast.packedGroup 6 0x30346038ac885b703ec396410382062cca112c3ff063204ca081c02d049203bc1ca8425020608940aa84c91972194416d42218816337a081ccfb1bae00b408184db0742088226dc94d1f450e862568438872b33ec0818349000e136c3aa84470742375c654809307d633141ca860a8b73066c76c4395805a106c1ca8219041a084c7c485b90bf206ec38545f986de0d845fa454f8bf2072413044db99f6136a26fc77d1875136e216840d049211fc6eb822108a62efc2118bec885b106c7d143a9840e086a1cacabd02ca2dda16dc5d70692001c7e08537052e2e3c16d815480f70d1403d42db832e256216bc4ad0bbd08867d1894d176207ec4bf8221047e0e0c4d74221844226ea15dc83d1121093e3998b50846b10ec483410395720bb45df40fd84ea033e0318b0480f73cfc11a404f974611ec26c402d805a013c03d8473019e093c29c84ef01fa040c43d88710b9e043c7b688810ffe09e41da878309b621e41088f5b10dd040e027824f0a72141402780cf005a137c5eb82f1157503f610b8538819f392c16b407b809e033c29c821700f604441248d33010201ac595407b819e013c29c8217019e392c003804f0a720864016807b0b220e5203dcba300f61362067c2bb019e013c016810301fa21fa081c2d7000e033c1098267009e09240168ca905b60ea41d68103085a22fc453880f0f6a173c6d3879700c614b632680e11dc510b6216807b0a5a36fa216c52d1dd10ea613383a51126085c3cd88a70f6a22c41d98d0285b70f5423d879485af00b464888b681fb085c3cd40cf809e00b465480cf01fa2eb215dc02d198602bc45b40fd9ba21bfc5d1805d043208343cd825d117e22c4453880f113a0ecc0608d78819f0204027802d085a01ec5d68dd109b208643cd88bf0f6a22c4453880f076609d4681407b85ae11ea027c249009e01ec1958d3280f7093c07e804f00f6392c077802d19520cac00380cf08e6326421982bb114a091a15dc87b10fa1ea43ff839519920ea415a887880f703f4124807b1a660d2a067c40708ce38c45b885d10a6e217c140850280f70cac027c0fd049e32642198249005a0aec725807b1956013c6998ae110f621f43d4887110d6043425186431c421acc35a85fd0c9e373468580cf0ffd013e03d8347049e392c07e82bb00f609240168ca9193201c4027899d06860ca4211845108123f0479786d317460e5203dc24f1c960aec07e8c990866092401682db1a662b8443d887d0f5221cc438807b19060b9c34f42db805a0b6c088806b0e250b6e07e834a85770924216847b049e392c07e854f193200b433483db07ba1024205899d1f820d2c16d834306223cbc15d42db85b625547334669885a03f41a5866900b205046c94669849e03f421682490696267422884230685194609288dc8c17182c45a83831159182e1c2838b1155153e07e824f193200b40578c910a2a1b84661847b08a2102420585370ba20aee15d839590f621c43d487ff1e8e220215dc77f189a0bb41b780e7155d03f612780fd0692001c241809281fb093c2238441074203bc01682bb01f908962eb88cc81fb111c64c80fd044a2b8432840fd8692001c37384ff0f4103be07780fd017508967258349000e11042238c9900e2013c2658651072a08941488ba287430d2400385d7015e323c28a8f8d0cea03bc270854f1bc50aee016824f069211ec3348ca9068a32647b086510e0a0d24003844701260fac235846d08de0e844c782bd189a1b143bf835d0f320dbc16386530cb619dc30b860b057519a61a480070bae02bc6478f8d0cea03bc23584e11659194643d838510ed132e2d4851108e110b609282491a660b5e661804d0ef9093e0168fa2849303b463042018f5a1ed2016c8e7085a239c64c841b0246109462380bb01da00b42038b2508a2175c1008cb912b22144124420188ce024a016cc990836109462380bb01da32a43b4802d027a239c7258651133a1144204840b1f82093c30d89591a3633bc3348e29131e080413187bd13161fca127c8e71932106c212865108a210247e0840b133a392c6548769005a11ec26582d712e6145c334824e85af106c1ea89a305ae31544b08ab08997326420d865119521da4212802d188e11ec47384510812102c26c897309b2392c5ad84cb131623843a744cb8fe6132a4b9cc9908361094228840b0812239c7258c5512e5194664c841b084a311c05d80ed11ce175c3288cb902aa23366778517042214da328c4c911ce233464c841b088e175c3b48e4b0ca20d5c0188fc1052e0af44b9ceed131625ca466cc990836109462380bb01da23344c783d519de0b5c62a8961155e0b9c5a246518bae3cdc3288cef04223f024cec6e708123ac2473c99d11ce37124a6c0f907160e3c4a68984933b326422a841b084a337c6238ce5081602ec07688cd133a1cc44d1c41b07aa263c16b8c6f12c235fc558499d88aa326420d8425188e02ec07688cd0226337c205840919ca1cc41ea898b01f123361a48e2908f632e468d47bd91f223ac46687bd11ee238403c84a303c9263e10584d89317326c0b58b4f06de2d0a4b9c8d9047223aa4b0c16b037e2b1216bcaad02d62b7216ac28107e108d65da82d505ae10ac11a41f7896e023c0fb4959884a3e024a4cef9127f0bb437e48e799b22cca46fcbe7179e) (ReplayFast.packedGroup 6 0x3c1f18cfb1f82066405b82130cfa0ef434b80a583762012042c06b013a028401e8111014a204c0ac80af0cda045409081d507ea14e43cd813b0cfa1dcc6d789670c5e0ef40428fa283ab0444057866d007a085c108808118de19f43b986b11bc6182457c8f8f175904ee01e803906920fd429c879b001e19f43b980550f7a2d8c57c88bb10fe229c461889d0a8a2222090c11500d600f405284a102750456088815900d6027433680a5102600f405080390692281408a8b6303aa37c409041d595f207541418217051e14e43cd857d118a229c407889d076e3a9c68a412180d600f40ac8111013a19b401c80a5102628145d8811501420d2409082130432003c29c805508da1a540ed415980d63e7c052c06b007a02940578f2d1b2e3eb428c8843044e1c42052c0a500d60274050803d007204445d78df1057a105429c8159075a20fc47a415987b605640b1caf91f450296052806b013a028401c8115051607541478baf1c663b140b1800e83ab02043a981d4817701ac0508039001e19f402a835903b20c9c34b40a59be22eba035c06f005a044405d80a51d5e01aa037c06f0149182626c8609048d15f643488a1110a202445788030ea911b622a886901f22f220d7c57d035d0f4602a86cb08da0f42434cf011ded210e33e835c907f0c8c15e8ae109b20f7437442a5854a061a40ecf3f1b951d963b283b3076220723f1cdf11a86086a11dc97b129608ec4db45c78b8e2d7239fc50509261cfa3b2c905076e20623aec58b19c239da3a2c76511591cfe040878110851aae12b832c83731aac0dc471989d2379c599406b80d61df2293c8731c6113de22a8bae846b39a473c823487eb14e40918af90e3109de39f827704ea21a21c0c3f50701000622e800083731d741f841b395b606e40d98ada8703149c27b41a99bea1d1431a416380d61c3c02a832303b1021601e81631bbe333c042838107ca06a23b9c0c714291d562518b548e0b3b2c42443f99032241413988e287ef0fdc5a183f917c91bd65878b4a8de31bc451b44fb970a2ddc57684fb16f91b1619986c48d2b0c9c3f241f199721a540f8450b881e142a376c3bf07860f144c946318b62186a2bcc6310dea23022a8c4ad1b8d08ce28b823289bb13d465c4487890e13520d7c4870af21372000c1af0001153e2a8854e8b73015441f45558aaa16e2306c6ed0e090fa61f48754824f049c0074595824a183206ec59501b9028e0518f7c8dbb16c436e476181ee1dca1fec12707f915ae093856a86cb10241b242c1881e0b0238ec7611779053e0a78bb48d27174438e43ab9282224a132ce0504ca0eaa28dc51b0fc503ee07980fb0d251ec63d88eaa857f3c5c3dc82be85b73054607423385b608ca439c4671d5a3512438c143176920be27a89cd0c351f8e16d8af08edf367c0a685b10edd1cce2d087328fb7043474a47d1905e215c11d88408f4f02b428d8af08f171e2c5a7423d847e08f43e8479f8fc61e7c3ed826b0f4d21be012803e805331542c6802890bf0514502485d940a056a41ecb4909f22f8a3c5c3630f1520c651d82eb149d202e405872e901b022c70344e9901a0bb4274480d957a0b9c5ee480786e2039a045ccab011507be7878bf6811707bc79f83db011517a614d85e90ebd1ca65c68d96862f15b42ba8316806700cc00746318e521cba317c6310c5e0ecc1db89c28fff07bc5b147f3912e30823f6c3130b191af66bf8c671c0d07be6558f3f0d7a3c640f747bd89ea186a214c4f503dd00a65b18153085200a41a147b18b463f3a3d6c5a117c107ee0fd838f070626ea3d1c7dd0fda09e43d1469380b61a4a3d4cad3183a0bbc614469786be1a5a397c72f115918fe057837b0b4218fa3c1c97510a609e44d8476d9bf613b440346978d2e30e41b08c3c875721941d5885c8ec70c4c7ea463f8b5216c431f47338b5216c42d9863e81af07ec06b41f783ee31542c64389871218d2362c35307e119a613e8cf48207214c03187e6809f013c24886c4809f013c08186688d8b013c3628103820612443994103809e11340814737869220243d888ad1166355c44d4733809e11340164669805a3e540c143a58cd20e9207cc0f90ed90cee464833b11d10b8e6e986be809f013c0c282e30922040a37ac3b7101919a63b1823f047220c231dc7370c76261c13d88448c7709dc13a88648bcf043431d42e3809e04fe0c2802c80b325d44a2823b135d013e0278fbd099a040a027c4cd009e084c09f404f8e62179c16b84cd0692013c20687830432083422182e30692001c26784cd0e5a1bfc02c8335077a0d147ad86f48bcf179c109841b02fa3e8a2f3c4cd099e375c16b83290e620d247148345197e013c64c820d0bce19a439947a191da240c11d88da85c7237c3998ad703822c241718aac8f07103467684528e672aec5e782e317a11cb63c08584827f05f4081402f805e040409f87138112003a385c5d30bcd00ce3be80328e13146c35f46d38ebe06ec15d823f047a250a363c8d911f608ec475437395660f3a028c05106e50bee17d807086330c646088aca8bcf0d2400385e68d8b0d2400387088553170c154469f8d8e232c04c44cb8a26132a334ce811c8609a2059cbdb17b215745ea408d81660232275c4eb075117e622e8224872b2b045f582e317c502360468ed08633))))) (q (q (q (ReplayFast.packedGroup 6 0x1b841958563089d0b7638c8c6f05b90216246808485bb381c37742db814601c4059811300923a0402a828b0426086438684e506521f92059c0a300e2012474080550516323c03fce290e3101be059807f00dd07460e882db182d07460e88c1306d2302a0e8cc1506ce3022051c135014506e65e780ff85d62f5a051c0a3037203fc2068df108a2108c27441bb959e0d2a0dcc0ff025737c459940ff9c8a083466d805500da02e401a81cd1ba2086405181c503a2001c02e82a31e2a1d7407f840d03fa11544198cfb06aa3f0412f8cc5100a313c0dd883b0f3e0d7c36740ff8a721e6c07f82bb04be16a42d58baf0862105c0dc40ff8e3a2ee45de8b75043a2252051c1c503a207341068f7301fe3bbc6e9825f026a08643668cd50146391478a8d9702561c7445b412b8f360aea051c1d101fe0c9477781cd026a086466a86cd041a374c69881c504be3dcc02782dd05c2028c369831881ff03fc206820d038a04ac21286b7197205546778cde8257086420681c503a237c40958421062a132c229412b809e15146cb80d70237175c29b4055864a046c1098a01079e16045208a3b00aa1bec52b876706de13e208dc11b00ba0c9409580550435046e2f18325079e0e8c02e812b023605bc14d829d053e28cc51b8a250486000c51a821d121624ec49c8e510f9d0f3e1928a3b00aa0f3c1ec8a0114ae201c52443d994920174192812b00aa16bc2d382130b0e28d42f1816f05360a7452b8a33144a28dc10e82430ac224f21e7c15d00ba0c94095805502de16bc2d3829d0b661d9c34e85830a6e295c5198a4914a628d410e855d0a56253a08dc5b70b4e37cc1e7832500aa05bc09e804f0236151436f80d6879f03fc1ec8de902ba12ec02a84cd0df60f3a1ecc15d01fe13340d684bb00aa0f3e1928a3b1402171c2f586130d460ca418a84f9154631e41e78a9b0aba2a5207fc32502ed015610c805481df05bc14d829d053228cc51b821d1662223a02ac0ef01fe151436f805481ff05bc09e817f13c60ca4001831507b203fc6f1834b1ce63eb40ea40ff8b6e03fc2d983d90686378c6588f568903052c3844317881e120418b45f18fce35dc3ee45918006001c1228b2a865f2b8409040f781e603dc197457d97160d722bcc3c719790396251847701c915be04085050eb106c6209859082670e4c71f404387fe06c400b80430c2604ca05ac0b51019100e22a8cdf009d04c6201801302d604c22a2c0031e2915060bc843f804a32021e9c025007d01a6198878d0c220f4c21f4043808618842f886a314be01a413989fe813f3a04061809f054514ce2a182731a39122e0228c630d4e357a020c0410db1104e04085d1088a112c39644118b423efa16ac5770ade0a9c16a42598c4e3bba12ac0a10545072e34082c682c7005c6fc81ca82b7058c001848b0826103c20383df07b60c9c1a58493095e05fc09e802502de056c1ed83df080e103c209841112ce05fc23982551c221f94272853284ab04f40b784af004a056e0ad808f1956096412a828a84b30ea410d82590d81058e001848b0826103c20383130696150429c89670052058a2a0c493064e000c20784070a7210442a087e5135e1fac42b89791e8e26da2a0c40f080e1e6a299c5390fca1e6c4928979136634a442b44c7998a1a5a257c187005912062e984090ada120426384af05a9147e001817b1e2913ee6c98f38833f104c3c8819f0c32168c2d589cd09f614041098205864e161a0cfc4130f223c342ef85ab139a13ec10282851aea067c01d8ca889f712b475544a1902a0e2c40c441d82f2364a20ac5171b010fd60ab804e87c73b8432143ad83920ea2096c40902590d662d1873885df15e4397427798be025211ac009007f000c01f422788463dfa0fdcc6706f618c470341d5889a035e0fd80d682ef05dc0bd804e8397005c62541598396056425b82851d6905661a28e30822b0c4c014411185a20df205dc3231b95028e5f48ac705de2ffa04ec0810a6614f403e8540812309dc4c6827b10910216194858a80ff158420e8c0080df2fe42af8bfa80d71d2c478405788ba2e72020c5a30b56161201ec22f0a3e34c201cc3ff1a220cc2001c34900060a740b78039008201ac01e80a11cb607f43068a350ece3864436821d1465010601c80030692010401e80a1149e213411a860d19b220c2020c00313920bc45274039800616cc1a4803900de00f402084091b1608646cb80558ece182a020c03d0692046c22a403980060a7414c834900de00f4426846d00aa00e451d8df1008100e61b7803880ab213410c804180fe3e8a01cc2eb1551000e1a4803900d600f404e808508aa07f44198749001e0444035803d010a02741a4845503fa1d2408a8f5701760284373800304463f8c051861a80071b9c01e83e300720d243a4800f193207f408a8cc5008220cc67d80911efa3e44145877300ae01541d487250ab634d427d8b71080e2b84324878b186a000c09dcb23160d04863a88874822b02bc4218f8c817701ac04e8039069200f40428749001e20cc0fe845501760446204852f0a623ac40c585050e560a2a05dc06b007a0d2404284550e8e04440d6809d00721d2467d86e7140a088c05b828b01761d1442c872282230864035803d069202140fe8455081a362c3a38cc510661d245b88d350072) (q (ReplayFast.packedGroup 6 0xc3e38d35124e3d1c411448b924a0e444914487850a1a4a236cd91001d051e2848501028d11ae31b832c862f15fc040831688c30ffc52d441f82fa00b2209c4991db90ba655c8bc905d22f02083c4a1020e04143dd40398072155a202c0390a750ff601c8590862f00e418b40538072014a028c03900a10b5601c82d484ab00e412a409f8072027a1e5c0390d550a9601c82a4879300e436243c78072142a1d7c039090d0dfe01c863e805f00e40174365807219421abc03908d50d4e01c85f4866700e4361432d8072135218ec03906ad0b3601c8352854f00e419642a380720b3214fc039054d0a6e01c82a2851700e4336428180720a2a122c0390501079e01c8244804700e401141c58072079a0c5c0390315040601c810082a7009c640412d807207b41ab412587b207140e48125009a054c007829f025a064c18e8dd11a86080c6e2829a863b374400180251a86080c57c875f09ad04b614f8125009a054c00789eb07b207240e28e13025a009c6a181ee8407397c17f41ef80720d945d7412d801e1bdc3be8dd11a8604b4018815504060bfc6e5412d9eee106c027812d08da3c0c1d2870306520edc0f7429f824a01340a9800f13d608441ec803b1d7a3ef417f81451c2632a42a7415387b207140a9829f030e00ec4fb429f8072049423584ff15fd054e01c8211009a04940a9846b0a621024297809300ca050420f85df07a2164412b80ed09bd054e18e804d07b2071414f815306520bbc6a181ee863b33bc02683d9038a0a7c0a981c91ba204946ef8f9713ee009c27f85070fc63f841f8819b0ebe06e20a9c1651b8a009441a8152853f0f640e481c503260a7c0b28dc5004a27da14fcdd10ebe0ca41778bd485370bbc0e481930ebe0ca43d441a580720692132c2651b8227044d583b5134904261da8109195e324c56c426988c212e2054c039015101ae72588ff00063df40358269084a088c14d8025015a001c37380b904861ef214dc0390006001c283806508d60eba134ccef042214e2077c269053501ae0168cef042214e414f88ff01de3df428b8ce902f233ec03582690e1901ae250806b0e190a7e1058cee853b0c042c6429b894201ae39e806a853312c44164257807202e412242438072014400742418a863a3210fc85f0bbd08761da821e840f123c6e98039091e174c3ab84d083c700e422184cd0692001c2e9824106fd069612b802307f9059657c8df102c905c6001807e82cb05740b2816980063c545d7416780060d2a0b2c16702d205c40b28b8082cf2ad4561816702d106460e0867882df00e420385310a5e111419985030db504ce1f580931cbd03be04085d11fae104c4288afe812f00ec1e3405580f2025a022c2b9008a179201cca3500aa293c67d803880ab10cc0778a33007205bc09e829d053201541068211041605fc3068535049e38cc0ef40ef8072350c0b7821d02ce10cc01c813d053a295c29a8529112a37c40bf403994760bac0998039147605bc14d829d053e293c51b8a251c1a290c0778d451bd2069452989e707d6081c5198191043a28d20c8c1c105360a7414c88d511ae09ac136848a81df0a6c14c8a3700aa28d40c8876903c6083470d83c91db603ba0f1c16f027a05f40ef84990795064651a8a370b5e0a6c2d3829d0b660a640c8815d0ece08647b28a570b0a14dc369419185360a6451b8055035a28ec0c88a0103be13e424c81b58716313a0c8c20d02f603ba099c191031200e451d8055036a1d9c3788a3714021e644f38a530bd618542f98e41026506d60c88039041a01540b7829b053a0a7c14c8a4f146e279c5198a53000606d412184cd146a087446a890b0f9e24dc49d813503c6042c7d7888c8323062401c847300aa1bfc18e8219041a28dc52b819114650c7602a876708e600e40c486ff1476280418e89e685fb00ec00740398072294c02a89e71476084c50084050ece00643068c4b0c2a196402a89e71476085c52b850f02670c9c52440399476084c50084050ece01544f380190c1a312c30986a30c1e197414d829f063a28947068a430072318c022845b05fa04cc524431d880a006462586150cb20aac30986a30be6183c30f8c31063a041463a818f14be0c744ff83b70b7e1e143028c8a81631094058453b850214ea2afcc291886157c620455780063c547a582a289af3c542d641918abe0fec22e89ff0d42187c31984d7032111de72784770b7e1ab20f5c4a303d5105e39f881686ff105c22482d506fd109e0018e44879304d43af400187fe0002006c00d07910c662668426846f08dc18c451d810215e201cc3ff007103de07a80f688631d343d34417899a1c2a1ecc00308f5063602a818c8223147408843cf83da1d6a185c0890615043e08780030fb50f2e14c85e8879300241e543af8f2220ba17dc05505f50dfe040872c86d3032c2ab8ed886cf140c797435f9d7a3c747de43198a2e2ada170c3b5195e14cc320868b08e606243018fb503b103962df80e485bb3e8415e42db89421d9447e83b511ed0a1e0ef828703b1058e00187b68073011419883c908b606fc0b183af007104de343803e816705fc1148ed281472f8c0738b48810b31bc2b58bb480ff37c4051807100923a0402a828b005a04dc106821306fe38a410c80b301d60b6c75987bd05ba01fc0168185010a) (ReplayFast.packedGroup 6 0x1c00c818d003e00641e283c107860c5453286530cba19dc1a7800505f2003c0138a868323006400f8a8b03222762097c12f03960bb44e341cb803e04bc50680190323000c013818d0263001c00740f380320d841b5832915390396654839e803f0b7c00f813105ca29fa00fc13100320b7c07286670cbe007c50f82e70a822742078c3170ada0712023ca2b08123ccc02383f081cb0064195831503222a02071c43f02c9037e19480188193103c2ba8485059a0fc200cc015042e0c241c082c501920cd41d180150802037c1a280f304320efc00c858d04223d6c12688651072218441280e503be128200cc401002a0f5c200826f06120e0416280c9066a0e6c06f8341002a1384662837502020e8c1a280f3077e093443288610032044c627401993d20e0400c859b0b3229c423b81ca81930054184840104de138466280df068e001c2078a3901c603d4064834305a6003a071c01504de03cc2008309064e131406f8347000e13842078a39042e331410c83bf05820e7c168859f06860c2c07681e7056203c206fc0f308020c241c082c5078a0efc4c8899901c6131419a895b08e6213c06f859303e5038e1df83c51322100400a84ef0b32038c06f8593109e0934746826707ad03ce00a826f09c23314200830907020b142a58567077603cc19a840f042e15d424280810e660fc41e48f3a84df0c2420083b907020b1400a826f18fa0e7419a859f0b563e3c1e340f1989e03c2137c4010612154c4f483810032166c2cc83c5077e0e8c1dd824d10a6213c4328839068a218413781cb04e211da137c38106120d84549424d88020eec1d189e9002a13bc2cc83c501c6037c2c983bf04de035430086070c721b242b4899912ca0d1c12687f90312018c48283271f3109be20083bb064e00541df8c4f04de259410c827b10360fe2137c401077e0eec6278327002a09bc1fc821910350ee62a9801509de166407180df0b260f0c1df899f12c6118c1dc845e88c7154c1df83c312c60054277859901c6037c2c98c7d137a0ee61dc885a88030f041df89a5077e0f041e189b9002a378c7c7838f137d0f5e1088f5a81e30e044f48a7114c2281c4e78f4f02d603c4337430987ae3e1c1e083bf078a10044ca83090ef20e0416280030696003c013804e87af0f5c20083bf078a26441e283bf0e8e0e3c4cb4401802a10041808de288030cf47d683d787820f0c1df86ed060226e21dcc2731d190e0600a8d4314790bde20484cf038a091422941cb9e9e17bc6fe41319a860052097c2190029011e23181c4802b072c00a812f008e04c44fe8a5906420c3c4fc8f4d13e9072e00a812f02622964190836d13f104c61928015825e011c52c8003077200544f68a8100fe28240e5860f0262298a0e5c65d062a064617b8a76802b00541b78a58802b06441eb83b9002a0e04001807f09aa29642008047062a0b1c32d86170262072c55282ff152d072e52c8047039629a226ac04714b2284c0e58a1887af0644097804714b227b454084d514f90ee60c8812f008e29641eb89ed150229f41dc84d59e9a0c5453b43b987ae06441dc8a7c87af29641b784d50006064402384d7154a01fc509801b05fe0f5a26bc00309aa011c26b89dd00fe28641758aa70a82288c534850382be039a26bca591ea2072c175867f0036197417b82df09ae140c03f89c68a0701fc5088f6b1419135e03f8a1689ab29640018191025e011c4fe89f9138a0dc47a883810cfe006c2f0865d13be0bdc4fa8e4513c2007c4f882eb1ed627ea1ebc315152d072e20081ca87032964200812f008e27f44fc81cb83963d4217fce2f05ed0646097832913d104be097819114b20bfc1c0831100320fec163865b0c2e13541758a9905da0b7c4eb8a870006147c78a8a1102ba06fc2f5438180320fec16386570d063d4432d86170ca617846388a1305d62a841c082ed13b50e0628f80031c8a2a3c00f8a208323296417f812f0322135c190830f152e3d4434286b90d061a942ae8cfb1be22a6450881bf07ae0e0226bc19114ee04bc26b830109bf0f141df899089af0f041df89a4832304bc52c82ff147a0c841e28a830cd61a0c7a881911be2284a0c8c3c509ad04be17f8a59078a0ee40c8836f14fa37c4097419185fe29641b7832103220c4453b4191878a116c541865d0d42135c5048213032229b226bca83196a19ba22fc3c107860efc4de83bb1371007e1e283c3003d04be5098c710c1e1974541812e87730db452c42ff808e2952097c30f152d011e097832307720cac52c815b064e28f4200836f09aa27e417589fb099a011c1768a65138a396c4ef412f86460c4c1dc832b14b227d453b812f064e2a5a097c37108be135c2b08a7104262844287865b0c2e156c0ad82eb1532133421184511c6205740978a30808f194c32b865d0d06011c17f89e50ab638c226bc3c1077e143c1b88f1289ab3d3c3328e6488bf100400c82c70ca619747a782df150d0ee61958a590772071c4f48a27064628f422f8371064e292a22fc40108be0c4c522445f88be39921dcca59035a280c193832314963bfc51e42ff87820efc1dc42d5957e397c04082ff08122cd416a41af835e14143d68846897304d40eb44b183fa144408d448f8a0a0a3c69a85631f823c1c2898ef28917248c2458e4b122a122c1c289210a2a))) (q (ReplayFast.packedGroup 6 0x6720dbc513080906d60948ae08337000c00340ad83f60de201ec0ad0079060e24a83ae82a3000c04f414b85de20f209dc5e7195e0384371868a826f3eb4291413386563b52090c4c9029503de03c810b0b9a3c841f18645086618ac7e68182817b128c2fb85fd0c561acc0f584c3027a1672052c6d50461010e02681868047001c06182568003002c0018001069614c42ec85d10b46167c2d085bb03fa030c67d8007006a02e40f3800f060602bc05e802506220c042638265019a008c08782cf0d161a3c30185fb00861e8c2728099049a01e424540439aee392442040238fce214c4ba87830f1d000600581fd0006008c2838d8b0e8e33140a08f7d1d62001c41980650a0a037c29780c319f602e410c81e7001e085c07a8cf5008605443b1800105f1010e1e8825b03ca1562000c2170002010c585400186c22f9c0008bce80872fcc5cf8b4700862f4a011c003001620cc061800702c23f043738407081a0a5c7f180b903ce008c052821b1c9603d40fa82f915561ba2052c0f504160f2c67a81f505f1024e07a81e68047002c0fe8cfb060619d418884c68017000c02680c3007e02e401180a501ee00947be80211e2a02dc79684cd19f6175c00380930266002c2378469060e22640e280cd0cd2048414283bd053a0be2090c585036e07741de84c7024103de00180070432083410980931f8211bc183871a814b000c026803f004a008478a80b71e5a02e401184cd19f6111c00383350992392c09b800b0ec2052c2888b710996331407b8c990426123c0cd80a5036a1fca07bc2811efa16e422c8e4b074612ec05e80b9006a086c13380f7050606b43eb822102761e2c1128c348443122c39b82210be201e46c68f10860700fc0b3899d02ed0bfe012800e85f30764197413b8276005c3c542f7868e001c38942e786060d0a03ec5d100fa062a029c053001d0a6e00d85f884a3315421c8b62849b3c140c988a8819f14140d8400186c60d845f48b43173608440008bba80d30af41f98e331a8637c467d8081064a000c05c80b70b4a14e418783210b16033c0ae803b001e01440ee81b709421f0439a88fb12120edc2af8b19185630946168b5300d2018421b824c819f350c7198cfb1be20c9400185a50a72086c190858b03f202e414d886f1e16203c3da88b1118a041406783b71b1221fc128889c85ab102416142d381220e4431d4177804e05da0f9c34b060a0d0a057c0af03e60df2168c4091e3d0a7e206842305850a761ae869681e314041918493000e28e40788bae84870a7c0544175821e3f7c4224123804a00fc0ba81791a8614e419283d5016e02e40e58123048508fe21282c2816b02d46bf41e5853a0d2a025c9ad128e26cc4bb823f115e1fa408585c905a22684744852110e22ed44af848b027a01e442a826b01823c840f286450b2e012a168c38713650b361f283dd05850ac612282c2825b381c096880c812302443c3423d880e1592100c201047a0ac2161c453009a113a160cd7f02f908865bc82df16ed07c65a7847917d1065e02684ad026e046c026824908fe08840168dd7068a3cfc1d084db1dd9046e1608441032e145c08d836509b9065e16084470882013425681f106ca3f0432a8197026e00b2160c5d719f2120c1a4800706310ae613c874085631ed43f082390fa90a561e981648517000c00383db07ca12020d0ce9d0dd5052e02682f6818f03bc0638ea307e206846ae4085976a052c0424271868a2072137c6e519650956249848508d5093622d82b918961184278860e830301340c041f38006001c64780270186003a076c24d01da07ca126c0ed06561b32076c24d064a0134137827108fe03d40768255009d09c6026843f005909be1a4824d009a11041928e2919020fd2126c32b06920fa4126826f06ca01fc10b81d684df093418a85d70a6e111c026832b0692001c2888b8f0a2e132c0cd8c970759093619586cd03e70d24003832b07d2175c38384d083c7013429c41d5863a1ffa0bbc021068504be05b812e809b33ec0bb804c833b01b43b5404d809a0752097c0b904850136221804d025e0d140f982d8809b02bc0f18449089a13341a4800706fa0de436e87330a320af4126804d033a068419a835d07761cc46eb829109b109361a48007025e003c0f9c03b02f9078e18a812f089a13340f184fb1022072c224844319960cf418641e388920d2400381e308de1ca20f1c44d099a2b840e5c1d90e61064635f83ee825f33ec0bc8fa509d1047e266811f03221044379873b0d7e04bc20684ea832313342b7811f01021024280821119b604bc2d48d6d0842148c05782d5057a013c01d80b9001e014c0288470825f174c1a4824b0316078c2a582bd009e02e4079c0c3019a0ff2074cabd09f22aba06fc409048a1142050c1e105862732002c0050529012e0028d828057096414b401f80061efa00cc79701c2171200ac6d5101900161c08005002a378c00f8211009603a405c8113042e3d6c00c83bf01be0c5467f8c4f05da273a00fc0190006001c00f8049159e003c26f802b06d60ca4547404b803200542708cc5000601fc0038de3003e02840258b8b073601c40d68c8f004e2834547836b08f1028600a84e105163312002c12f05da03cc0c88019000a02844e54005800a006c00c83150656275c17f89dc800b) (q (ReplayFast.packedGroup 6 0x167c2d0803b0006001c0298dd1016e02e417d82190422350c698825f01ee03bc06d8531037103de2ba85770669036e37b82d51da503462a58f5e819b000c0038b2a8073102421182c308a213240ea804e805714dc28b85ec805300a4192802b059a13342648349009a065c06d8039009e030c03880cd0842092c709803d03ad03361a4804d01860ca4038802b099a0b5476e403980520c940cb804d087e2d8c274402980560b34266804d032e036c01484251a3e346c0168009050d00a60158cfb099a01341a4804f01a2001c26480290ba6047c066818b048a160c0618131016e02e41058027007208bc09b40cd850a0d24061854b019a008a06dc04d081a326466f828f023d0346090857100fb00ac026840919be047a015c4cd09920d2400385d3009a03b412c802b023600040e285830bda0c84027402987ce0fac1ef832d1cbd00667258975009600644ae87e710a6328432686070182227c08580d101b6214c00c895d1c9625d402587e71942191431c807d136235440fc8d470312150c323869b113e042c003805d020623dc07b867b0d760aa4132899109de0c0410d8233026a25140fb8029115a3d9c24540f7820623dc02e80db10a600644ae8e4b12ea012c65086450c7201f44d88d5b1a8d036e72589750fce006444f895d10a6012c65086450c7201f44d88d4703120a4406d864d0c0e042c06082131fa6034206dc7e70216012c239834b195608c4245407d9c9625d4025801912ba1f9c4298ca10c9a181c060889f0b9a001c28280f711ee040c2e28ddb0746264406d8f2f08e601f40e184b70915036e025853f01b618a46ca848a81ef141420983a319d500660258e4b12ea1f9c003813d02e6122c00c88f7050604d442980f713621744282854d019e06bc1318245172100660d6801882e705cc00cc13d0fce392c4ba88f7009617344298275003234bc1d189911a1e0994142821d082d05ce6be834a827b012c72589750b9a1f9c08588ad0bfe10ec6b78037091626446c9813d02e608e47bd8944843b111425341cd8dce14dc7e0807d19ad012e4d6804b136a08ec11083851341012e4d6885500061fa402580590449012e0258977039a012c4bb88551ba226b413f8ce312bd012e42a80030fd20874025823d134208844da82790b860a243268f20851308844da869110aa32bc4d6427788963e8210ec21d134208f61c289ac843b08ec11089ad136a087442a423b93660e444d641d380a207620e6c2af1369012e001804a835f20dc14781ae80970a8402540a19cfa0282036c0010a8a03e201ec1cd03a60a240e4806d047612ec19281ad041600f407684db172e2cfc5df829b179508ee00180070a8a00fc22a80210696029c07c406d8006001c214806d05fd079e2a4854715fe14f207dc6f505d61c82049c16701f6024c59940fb868e001c189832b03ea030c7cb8177001d024e11584e881130abc0f3834502260acc2d082ad012608ec13b81e70f5e08f4755849b08ca05dc1a38e3119563bd43dc8e4b09a636b4193862d011209ec700832b01f60d741bd408981121e241098ed2812709dc3d7802d0006375c089800701860acc2d085a3015e0a5c0498762852f38046548332829f2d8c62a8d7f029e319a13dca390ec509de3d78dd71e2d079e00181e6847b1ebc0ad423b847a392c36885db06be1b442ed85d5047a374408982491952321410982bf054903f602680fd0336081c22286f6840f134c27f804682773d5c16040fd809a0c5c24c857f010205ba07cc315068502f645e838b115d018e13f8cf480b30ed409d405580b2000c1d380550d8e018c01a88b90b9e0b62031c0f900aa1b1c0828947008601543638003074e018c02a86c7020a251c09980bd12f203e402680fd042a2c4a07ec0f900aa1b1c0828947009a1f4407e823b091a163a07ec13304f62c12031c0630fa102f602a86c700060e9c05e87d100c6084c13b40bd80aa1b1c082894700060e9c05e813301fa1f4205ec055052e1b1a02ac0f9040e02f402a88b8840f03e4158821f01f2000c00382f9040e251c1d38035021a122c03c84a301322ea42fd89790d1e0c0a158c0f900060be42d185ab056e0ac42d585a3000e081c09a80b3096e0d2a103c04d15be081a17cc23b00060e9c45c8f470fa109de07c82f90d8e09dc05e805580aa251a13bc003074e00d413b830380060e9c07c803b0b9e043400382cf07220e8c3178e370a9611b217cc5cf00060e9c14b803505b334643e84297820a251c02180f8817b013475e40558fa2000c1d380f9020a1b1c09a80071e8e0a5c11d800f051e12640ef805d00aa122c0a28fbc80ab173403c80bd00a90a5e08286c700060e9c3e88f47047603e424c806d1db5041600183a7020a1f442e6810b00c6356413a852d0f2d041645c805881ef01e40828d1504f2193407b85fd1b1d098e14184b282a30544000425b85121cc2080c57d0201095e29c8fa2849b108c26942438842134a118c4a319cd0896480838b11f108862e885050ce908261e6862303d107ee0b28fa28377001c0dd41f5800211520f3cdd7069507962e785bc826707941a481e7064a11ec740832b02663bbc7b1820904c603bc0dc41e7864a07941a484ab1c5212a416c8bae8267079477785d30db204cc10a83291c9907960268c9883bb15d4121419d8912) (ReplayFast.packedGroup 6 0x5f40a2800e81f7030c04b80918d6a193c68a8130803f007c0e78cf50122030a00fc1c300aa0cac191809302fe2ebc217801501f6138c100801e8387015420784670646024c0bf84ff038610bc5d740918a0a025c0bd85c309de0a841088131043a09e426080911eb60734120c0c10481049e50e8126850b3a8c2aa81c284ff33ec1668055009e100c2f68d1b081a3eac70a427d80aa0fa41b28f988337042c098410783360a62032c19b00c9000e0018106833f000c0cf418b8336062a13dc19b0a3509d60cd82fc8033000c00c42078336081a137c003033609ea063c19b018d079e0cd81e68203066c08041bb800606ea029c19b00a5008e001802283e7000c0f9425f833609ba0bac00302e905860cd816084bb066c41640f1800603c212cc0031c8d09560cd825484af000c3b140478336011a064c19b019105be0cd816e8497066c1b342478336212a122c19b0c59060e0cd8182847f066c1bf423d83361cca11dc00305f508e60cd87088467066c357423183361292117c19b0e1d08a60018e80818b000c06240a78336029a10ec0031fbd08560cd8ace8403066c5c941f983362dc20fbc19b156d003e0cd800e80e3000c03841e580061f0a0f1c0030f55075600187c0839b000c3ec41c383360fc20dec0030f3906e600187cc8367000c3e241af80061f220d4c0030fed069e00187ee8347000c3ee419180061fd20c0c0030f6505ee00187e682db000c3e5416b80061ff2098c0030f4903fe00187fa8187000c3ef409f80061f8204bc0030ff1024600187f080ff2efc5a1816b1579001e001800716e23e7417340698426025c0018091026a086403f81f500d1025e0018091026a030c78a8139043201fc003806900160b341aa80d68123086472d8069884e059412b817b0a721e6c01d80b91ba201a400180b7026204d4106805101223384472406980d22f3c01f817b01fd02067ab8d7f02fd00be040809f1eae108c28f8003010202dc78a80b9009a05e45da816d1f1a3e0c1d48097005d05b60018f151eae05e45da8027017239cc28f8081001e2b3c0d4821a813f39cc01380b7013e02e456784e10201027e2118f571f1a0b5203ec32900aa01f463f80291ddd01f628482bd0692001c58a850502da015404f828f0b1235b43c0807d068a060440e804e8303054c21f8862813f015404f84030db1027e1a4809e82db013402a86d9009a0d1402a8e4d06b208541928baf1e7e395c0c0413d80aa374a072c31301c904be5c18b850aba2dfa032cecf085e0192083c007025d01ee03d834502da3cfc02681e31f360b2c6eb804100aa0d2401a813d020e13442dd85df03860d240c8869f07221f020c8c5f70bf619c43258c87067505b61a2804d03c601046eb8f3f027a1e841a48e6f085606440838f9b00aa00d436c81e50bbe0b6c167868f0bf61a7a09ec04d1d9d01060b68041035e069c109813c82db05b40d380550d9905b60d18041042a069c0f1816d0a0e0af431e41a3808208540db805515c201040b683490366030c10a81b9036e06bc0de82d7035a068c13e820108ae0e920d9c041042a06bc0d3817e82db010410b81bd03aa04a40db81a70692001c02a80b7017205b417e80510366073415e834507c105b60b6825683ab01540d381b7025236fa0dcc1af034e01541714041836e015426c81d5034e08640dc8f73034e06b402a86cd00820b4a0eacdf1036e07520d7c1a7035a0d240d781f708f6109c02a8ee905d61bf20fbc325035f069c0fb80551ba606bc1a28f3f1b2e035a0fbc1a7084e01546df82eb0efd069e0db800b059a0d2402680c3035a396c02a8ae1032e069a0eac05509b106de1a481ad036d06f60d681bd069211ec0d6805502661e520dec1ad03aa084c0de41e39f3a35a20eac05507a906f602a81bd02661c020d9c1b305ca0a4a0e6c61d05d606ca057c0b9015d07161b88372838723b43df874311e506de0c68070835f175c38a41a19ad20fb20cfcd930695062e18f80d680ab0c8c02a84cd175d04662b68228802f17ac08c8f23002e2c720b9c04d030901562488055005a0d2478a40559f4a1244266817f030a067c02a84671d221be41404055899a0614248817f033e05cc10c8054816b35fc21780b5101a06841bd417383163e940b9418b8a8a12440164173899a084c0bf413d82fe07ea09bccfb05b9048619484c4823f3b8425f411b88763e8a081c40b047d03de0c38fa281e7107473940db867219cc67e40338006001c004803b049200ca02dc0db00b6036c05c8003000e14e47e085d1036e20cc77980c70776121c079405b807e009422a805a81b7000c78a8d430a0a13da063c5d10399016e29c81fa80ab016c00180070076003c02a86e70a6e078c7ce808303e5015600180b701720bec06380f71ba202dc10d87e3084e08bc02a8003000e025c12e40c78076374428e8103023d016e00180070076003c0298dd1016e02e417d85a10b46036c063811b0a3a174c1a58acf00b60d0c5c5811f041a13b41bd86bd1bce05fa08fc21b0fc6396c3cd88e50371046e06d80c70b3e16846e8811b0fc634c412f805581de2ef45e78bdb06de015208dc0db018e040e00180b701720bec07bc20d048e1cc2063c003000e00ec0078dd1016e02e417d806b0a72174467d8e5b0896111410d8247018e1d3c1c487f281b7)))) (q (q (ReplayFast.packedGroup 6 0x65c2f640438006315400082e90002000c62a800b02063bb2020c001000600b2000c00b0082010c000852111ea010c00085b1001604f400182cd046a00cc02a843915550006021813d000600d4000800b059a16c46eb8041046a00cc02a8fe3049e01be2ef8aaa8087010c00183d28087375c35f8043006a000c01040438016000c26d402b8e06190438b400b8bae002c0528231001733ec019800b009e00cc00585d7000600b40cb802b04fa00ce1928003008603b40a9807d03de000c021843f05ae0c941948345046a01c4076815300d200d403e805d00aa00845d78033007a2012019c7e5035a099c03781d7006624d44e1899b02d606246b8404381da010a026c0030aa1010e001802d0086000c026820b00f60c9402780b10bda148406b407b82e2000c6e28fa2809b06b40b8804300fa000c02a81d7024a0134131807b06520c9405d829d1b8a052a03dc00304fd01360b8805503ae28740d68dd700fa000c25d81ab08b201343af8b4117b23f1455d404d82e2000c13f8dc4808701f427a8cb9024a12b42ef8e5d00aa05c41ec800f04b225a4054803104360a9c267807d0006371419482ef0e4d000e026808b00060c9403e80970126010c012807b06520c5412282651e11024e00181350265000e00181731f4a024c001c003009a04f403d80410341000e01d805500d2000c0ec40bb862a0482049c04d1b9637c40214021957215140008093058a2c6a000cab9004200040fa84c9099e0d1473980bf003e0f540498b3f017611e205fc2cd0812062a05dc09306de2f32010c01f1572024c16285411902054c01080bb02ce11540fe8315065203e43a385a30b56331406f81d1022d02ee55c801f012612ec0db80ed00fa2cfc101832900362f347928bcb038a2f1a049cbbf157201a404940b382ba33ec14a40939572024c67d817f19f6350c29c8fa319f6024c0b2408980f2030405f82088053141429c80b30052141404e828f044234d410986e7018e0ca405d84e9011209d400040bb9f3a04ec01640b399f63db204ec09d0a0a17440d881e70409027628285d1013a02cc41980bb0ac50276282809c8177101c0b040b585060a12059c0550add02be00f881a815300243b740a580aa134204bc0551ddd024e1918122812312c472f4089810607ca042c21d021e066c0ba40479c9623aa019c52b03e1008e06980e11b41007e00f8033064601543dc8f170046011c19387e518b6119c0b38cab09a60224219805508e6012c00c848b09ca043c251811f0fa630fa011c023010a007c02a80331e2e059c048840f1c6232ac04980691f3a38040358ed3015d024e00f803300aa02442078e31010a12bc09f8d7f041e2032048c5390047021400f803300aa3c5c01183411d81008e042801f0066015404880890bba022c02a833f02b60afc0114091803e00cc02a8091057e007c0ad4091810a2d8c0fd408586462eba019c05502ce02140198ebb049a03ca019c0330116024c1938493003e01540b38091012e009405287b105ee095a052c033012e01a402a816701221fb424284930ae615ec059823306260cac0ac827a812f02ec048c05502ce00cc0458093090a124c6bf823d01220d4c04b821b014701a409540978066022c04b820d030d025e24284931afe08f401880030169024604580311afe1e4c04840938926007c02a857f015207742718167096e03c42938014810b00cc2e880850116124c24282550232091a042c033003e01540b78327018d00ce02a8167064e00cc06384fd0ada0324078403380aa1214249816708aa3e8c0b2811506462ebc6bf842f04a5008e04580851c0d007e01981ad0932007c0348093004633ec0ae80fd00763f0419383130fca0914132883c81270c8c0198539003e01a402a8497091207e4049808b175e020405a842f1f1e13842ca401f806604dc5998033004603f47e0843300aa04dc24c8473064e03943f2801900960994664801e80cb326c074403380ca0154019845503f6015408a81668067125c051808b049a00cc02a8f83014a015404b40a380ca015424c80890bba028c05287ed01f616ac7528135016503ee02a84990112177403280a301e7085412b40a389123cfc6bf8031085e08fc04882a30401025e17b826e812312dc2da406580ca024424b8489064608e40a78bae8123125c2448430810b022c0428d7e80cb0154269828b08a9007e0328407003e024401180fd088a1b9c0518517082a3df46988223049203cc04b86bc8147007c03280a30121008e2038055045607f40b3802304dd03ce02a82568147101c02a80a3084a3f8c0a0820704921b9c10f8e0704ad028e05185df018b12d408340a380aa028c053826881470154051822b04ae008e07a80230491028e00f815d01fa111409a8fbd1f82060c67d803b0145029602a816681470c9c18987e5048a03140514091848609346cb8385034d01961c8801f803e06a41c7817a803f01540c88473003e060421d8089097e126407d401f80aa019400f87ed02cd007e048801f0a71019603280a501e614e404584e3085e0802079c0a50a2e052420384451bce319c04bc4891d3901960328e070116024607e84450dce060c04b8055032216fc21981af094611cc04480c3012212f2045c17f00d20612032c08b08ce03cc032853881e7022c0ca81c701e6) (q (ReplayFast.packedGroup 6 0x43c031807700ea3554410407580ea0ec4245407780e6043c031804b006606f409a82e080eb09b4681405f80e6234c0b1805f094101ce725800b055e01643d788ce80b30e4402c406380c624441c8890e80c7243c014891300c607943d7890d1e8e207a031c00b118d016602c893480c30274011c8290126018c24583b300c2012c01985cb003e3eec0114063872205b202cc05900c6002c0b1406380b206f402c87af057206ca030c00b11a1016602c8829071a122a02cc0591e8e0e4448d405f80163d1c464405980161ebc02c8113076a035c38f8cfd00be1a2434586390d3601847b888c680c30ed42e0854304e6042432085331aa215a4279862480b3024c68288d08097057402587af0016233c00580590722234202cce4b0097011c0d78033000a011c412848b009624bc014838f1259012e01b810b1a2a09e41db864d0c0e17f404c80e101a9011e1c5848a8067221c0198fa2808b0ecc245403380660014400848b05720ecc44580591aed00ce0f1810d001621ac019888b10023554031888280333454326860704f20edc7e54005803200141c5804a800b006403a8005071625ea002c01900ee01d4059800500f2002c1c580890d1e1aa42fd868d0cc204346a680471082122c1da8385006e018421d8d6f174225c404c80450e8e01cc16582f30556194c30f818f0c82349c4a8408999fa32bc1d8884080ef00641c581a280eb00a40024061806e0252022c49d1c4202a425b80ac8033030c03c8097108a08740028029130e16fc79589171ade25ac01b843b001623b400c83b7070625f43a382cb008a01844a9836f0f0a198c1794061908a00140618029130e006403c8097043a16fc79589171ade25ac00588ed008a254c6278240808b0a0c0c98d930eda0dda002c089018e01e4042809b130a029400287711092172c7958d6f13021c1401b891b12de3e2c62986cf18e6332425b808f0d1a01dc03a80610b2e19841cb839905ea01140ff8343069a1974165865306a20bca04dc391071e25d2044c09f0722030a03cc8a307162282038ce9b01410046292801080bf10d424f8c7280b3099c04e4033851a0272004c009001d007601981da802310f40744005813e02941c9898500e226344248059076a00140f0801112ae19040c4811d01b63672008c00500e2263404f89851092016404d88ee800b01c44c6809f014a26144248caf0d1218ac02c88ef1236128c03c81e903120da4052891b094601c44c6809f130a212465786890c560ed418d87710eea0164728801100be1a3c35485cb1bba01e40f4845d011211d40f5801d12f235ac31c89570576037400240719092261404f80a500e2159c15a82f512de036c1d9897880e303441dd80f5013e02944c2801f00e23b744bc83b319fa1a2431580a3008232a2051c09f014a04d40a3827502fa361c48d4071801623ba024c0d70017002c00f80a3035a13641ec8ba28017028c0d6800b04b201c411480490502007c77c80f1026e24fa078c0a3035a002c12c822900e2012414084af003e107c0818948814705c4005c01f001603e4626800301f6002c07e877f0f3203e4626836f00060fec05182c70cae1a646f2820b01e1013667d804c81fb03e467d805481f714ac6de40a38016028a07cc00b042e028e00f84d8801737c40d680a30426396c07c82ed0016007c00140f9803e237a005c00b157503de02a8b3281e72a0c5ef40f1967a06fc58040cd84be0662004c00900760332076c0ed15820c941768be281db2d240158337003e000c58683310c1e19745418bf106220cf4187839481d3046c05e400180020b42073c001033d012e000804a8033000400c40bd800202f2072c0010375037e00081f481af000411240d38002037a064c0011b15031e00082c8818300040fe40bf800220ca041c001010502ee0008f588167000428640b180021142056c001123102a6000896c814b00044c440978002260a049c0011261020600080fe80fb0004495407b8002209a02dc00112650156192804d809a04a402a80b9016e14e40598fa300760c8c0078051036a072a02ac04d025214e4027cdc501ed0136000804d1be214e459f8b4f0a520c8c001832116920db42ae804b136e162c66b8edd055e082c47d8d31020901366f88b4a8087000422a40418002016a019c17103ad00ae00081668017070455640038056002c562800317ce33ec0198bef004e151405b80b90116020479f800f057a085402883df020202b2019c00317ce33ec1728bfc8007002c5628033180201041b0836b17e62fe40018de31c2e085c204802f07761d1c6fb404180022f2c0198c0100562d340058ac500061024020815f10ce2e0a020c02b01ce2d32019cbcb00662e0c1b7802b0a062d32019c00b158a0094175803f02f22ff2015c00b00d22b12005c2ed17ce0bc467d8bfc80070bac5fe4001800237c400080690016000c0278c77000201a4138804e80030004015800b000610b2015c02b0066015402081df008604f4026800904161dda026c043068a3cfc0008dc5012e010402a80330fae000c0268a0502ae372c1f2832115561c9c6c8880a80870104005802b006601540ef828303b2000c16680431a3606540074043801205340d5402b80aa00cc02081d90312077c14187d71f660004005800300860e941d5802b1b8a) (ReplayFast.packedGroup 5 0x600f8001001204a40028dc5083633ec00d8003084a0092002c0010012005c0028b3309d2010c05f8329084600e47e0824b0025001600b8001017a0024016812903be099c00e8217015e00040028433001200b427480430dce094404280e707c6006200ec009002e2cca009c001001204a401140038016002423c82ed19350006094800902fa00d40148cfb0066002c000815d001204a40324001803e000c0008021003a00240948035005205f401880151e7e0f64113801302ba3bc4307865d05da0cdc0798b06806b008400484e8800300d40948009003a086c0be8029084a000425c831d06ae097201ac021001204a401a817d003a072400a84e8806b0024094817d03b200d40f6821e806b0084094800902fa007436b84e8806700746bf8c6f001204a40968000803b00741928211009a0072010ccfb005100760198021003a082c004812909ea00b4108804301221b9c21c8d27075100ce108820b02520074004817d028a00cc043800e806704a4105801d001205f40a18145075218d42738cb10e3100a60048129030d00860048b32803b008400e8043001204a4027401d803e00841088539017e082c0048249025200b40938a1d003a02ac0d58c3b00563eac0aa808d0836182a010c20b025200240be80211c0e13a2010c129001205f40058021003e28740358730804b1024058402385de03b2010c22d03ed006e004812900fd0026004801799f6350c02a400d831a074a004c0b70172008411d801701be008400f80b7017208ec00d803b0012014c028800b00060cd41ff806700ae184c351800c802f002c05b80b9004208ec00d8129002e184c351801f02d202dc05c823b00760024029805107ee002c001833500ae003623e855b0019008605c80b70252008c010801f046a010401f8043017e03040128f7d0052077c00e8125043606941d44029842e1b9c01e806e804705a4010c0b9016e04a4004818d00a2007c0ec400d810600341de401b803600940ae803e8037057400d80df02c9006e00d815d006a04a4010401b82ba038c0ae8cfb025210fc3bd801b003e10fc640800b02be0ca418a802b02ee168c2d580d3025e000c7018b7a8033011c00c8073122d006600c8023071e122a011c92d0046016200cc047104a122c025803304ee06bc02280291a2a193430382791a5e247c00588cf02160edc00c87851252018c180805d0506032c075835b022202d2014c029125d0116024804500b601f4147839100c101760668008808b002c2ad807b04f2012c0198049003e01f402281350506077c02e80d8808b01cc031805f123a20ac0dc826b008a340a02fc05f00e6))) (q (ReplayFast.packedGroup 4 0xa600084ae804f00042504025800200b2011c0010e610076000822e803300044724017800223ea00ac0011211004600088ee801f00040ea400d8002240a002ccfb00d20a7c2744001801e00040068043000a086400d4005801e0864000800d01d2004408d8081006e010c0b283d30009003e007800d00d2000402180f6801f000400680431f460a54027400d826a0034007800399f6002417682df000a00bc001400f80360bac00b8008801b04d4007800d0032000400a4019802e2eba00accfb01760072007c135001a000c0458cfb05be0022006c00d085e35fc018820b0506005463783cf10b9003609a80011f7a022c013824d0019000600780010432350c00c80090a8a0b7c001402185d60b740044019800a04dc176800880270bb4002400f800214e43738cfb001e01a409c80c909d1003e67d800100120bb4072802b00da0012000c135000200840078445004a05f4009802910b9003e00080190045000609a800f02fa00042258cfb00663d4c00e400f8076007c006c0b9016e003400740018116007c16e841900663d4c00040338862067411b402582f2009200cc071003100a60628018804b039c00c4001800218f2011c21f0031008673a8018803b0004558401b80022d2a009c145003100260008b42800b00045574003968a) (q (ReplayFast.packedGroup 2 0x32a40068213003e33ec0678fc10e1a09840164003801a33ec00480130016008c006802b042a09dc05380071a6a000c01d801d05010036005801b005232a410c8213041a009c29c879b001e00440068017002a0ecc66380191aed006e005802300d2008400d401580223d1c00a400180020542016c00101dd) (ReplayFast.packedGroup 1 0x40058dd11c96096a000c00d0006010c00180010049000e0068003000a000c034820d0432))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21005 : (runProg 6 (evenMask 217) (s21005,get4 s21005 0) p21005).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h36 h44 h74 h76 h88 h90 h92 h100 h102 h104 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u73 := (R u90 (R u76 (R u74 Z488 74) 76) 90)
  have u78 := (R u90 (R u76 (R u74 Z497 74) 76) 90)
  have u66 := (R u90 (R u76 (R u74 Z499 74) 76) 90)
  have u106 := (R u90 (R u76 (R u74 Z501 74) 76) 90)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s21005 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5058 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u90 Z1262 90),(R (R Z6178 u24 24) u88 88),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u49 Z2549 49),(R (R Z7566 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3451⟩,⟨⟨(R u15 Z320 15),Z5207,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1530,Z6563,Z1530,Z1530⟩,Z2781,Z3745⟩,⟨⟨(R u79 Z757 79),(R Z5412 u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1899 102),(R (R Z6946 u24 24) u88 88),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u90 Z2998 90),(R Z4170 u78 78)⟩,⟨⟨(R Z1019 u88 88),Z5745,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R u44 Z2243 44),(R (R Z7317 u24 24) u88 88),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3223,(R (R Z4658 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5091 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1349,Z6279,Z1349,Z1349⟩,⟨(R u113 Z2622 113),Z7696,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3521⟩,⟨⟨(R u104 Z392 104),(R Z5261 u106 106),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1606,Z6691,Z1606,Z1606⟩,(R u63 Z2814 63),Z3810⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5488 u106 106),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z7007,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,(R u127 Z3063 127),Z4262⟩,⟨⟨Z1069,(R Z5840 u106 106),Z1069,Z1069⟩,⟨Z2347,(R (R Z7408 u24 24) u88 88),Z2347,Z2347⟩,(R u127 Z3249 127),(R Z4757 u78 78)⟩⟩,⟨⟨⟨Z194,(R (R Z5141 u78 78) u106 106),Z194,Z194⟩,⟨Z1447,(R (R Z6366 u24 24) u88 88),Z1447,Z1447⟩,⟨Z2678,Z7849,Z2678,Z2678⟩,Z3596⟩,⟨⟨(R u15 Z621 15),(R Z5309 u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6802 u24 24) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R Z2883 u24 24) u40 40),Z3866⟩,⟨⟨Z941,(R Z5604 u112 112),Z941,Z941⟩,⟨(R u104 Z2010 104),(R (R Z7204 u24 24) u88 88),(R u104 Z2010 104),(R u104 Z2010 104)⟩,(R u63 Z3127 63),Z4326⟩,⟨⟨Z1096,(R Z5865 u112 112),Z1096,Z1096⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z7503 u24 24) u88 88) u92 92),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3267 63),Z4797⟩⟩,⟨⟨⟨Z258,(R (R Z5187 u78 78) u112 112),Z258,Z258⟩,⟨Z1496,(R Z6451 u92 92),Z1496,Z1496⟩,(R u113 Z2727 113),Z3654⟩,⟨⟨(R u15 Z732 15),(R Z5356 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u36 Z1821 36),Z6906,(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u113 Z2946 113),Z4006⟩,⟨⟨Z973,(R Z5692 u106 106),Z973,Z973⟩,⟨(R u44 Z2138 44),Z7263,(R u44 Z2138 44),(R u44 Z2138 44)⟩,Z3196,Z4502⟩,⟨⟨Z1129,Z6039,Z1129,Z1129⟩,⟨(R u113 Z2528 113),(R (R Z7525 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3318,Z4857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5066 u78 78) u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u90 Z1319 90),Z6195,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u113 Z2569 113),(R Z7646 u92 92),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3458⟩,⟨⟨(R u79 Z341 79),Z5220,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1537 90),Z6572,(R u90 Z1537 90),(R u90 Z1537 90)⟩,(R u102 Z2789 102),Z3758⟩,⟨⟨(R u15 Z762 15),Z5417,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1906 102),(R (R Z6950 u24 24) u88 88),(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R u90 Z3009 90),Z4190⟩,⟨⟨Z1023,Z5750,Z1023,Z1023⟩,⟨(R u44 (R u36 Z2250 36) 44),Z7345,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,Z3227,(R Z4678 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5100 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1361,Z6299,Z1361,Z1361⟩,⟨(R u113 Z2633 113),Z7727,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3531⟩,⟨⟨Z512,Z5267,Z512,Z512⟩,⟨(R Z1630 u24 24),Z6706,(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u127 Z2837 127),Z3823⟩,⟨⟨Z864,(R Z5499 u112 112),Z864,Z864⟩,⟨(R u104 (R u102 Z1965 102) 104),(R (R Z7174 u24 24) u88 88),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,Z3086,(R Z4286 u106 106)⟩,⟨⟨Z1074,(R Z5845 u106 106),Z1074,Z1074⟩,⟨Z2352,Z7412,Z2352,Z2352⟩,(R u127 Z3253 127),Z4768⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5146 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1468,(R (R Z6386 u24 24) u88 88),Z1468,Z1468⟩,Z2686,Z3616⟩,⟨⟨(R u79 Z659 79),Z5316,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R (R Z1762 u66 66) u100 100) u106 106),(R Z6819 u92 92),(R (R (R Z1762 u66 66) u100 100) u106 106),(R (R (R Z1762 u66 66) u100 100) u106 106)⟩,(R u104 Z2891 104),Z3878⟩,⟨⟨Z951,(R Z5636 u106 106),Z951,Z951⟩,⟨(R u104 (R u102 Z2072 102) 104),(R (R Z7211 u24 24) u88 88),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,(R u127 Z3152 127),(R Z4354 u112 112)⟩,⟨⟨Z1110,(R (R Z5974 u24 24) u88 88),Z1110,Z1110⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z7509 u24 24) u88 88) u92 92),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u63 Z3271 63),(R Z4809 u112 112)⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z5192 u78 78),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1502,(R Z6487 u92 92),Z1502,Z1502⟩,(R u113 Z2738 113),Z3665⟩,⟨⟨(R u79 Z742 79),Z5365,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u36 Z1828 36),Z6915,(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R u113 Z2955 113),Z4030⟩,⟨⟨Z980,Z5707,Z980,Z980⟩,⟨Z2144,Z7294,Z2144,Z2144⟩,Z3200,Z4530⟩,⟨⟨(R Z1153 u24 24),(R (R Z6047 u24 24) u88 88),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u113 Z2533 113),(R (R Z7530 u24 24) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3325,(R Z4886 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5072 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u90 (R u74 Z1324 74) 90),Z6203,(R u90 (R u74 Z1324 74) 90),(R u90 (R u74 Z1324 74) 90)⟩,⟨(R u113 Z2573 113),(R Z7657 u92 92),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3489⟩,⟨⟨Z353,(R Z5240 u106 106),Z353,Z353⟩,⟨(R Z1550 u78 78),Z6596,(R Z1550 u78 78),(R Z1550 u78 78)⟩,(R u102 Z2795 102),Z3762⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z5452,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R (R Z6957 u24 24) u88 88),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,(R u127 Z3045 127),(R Z4226 u106 106)⟩,⟨⟨Z1048,(R (R Z5819 u106 106) u112 112),Z1048,Z1048⟩,⟨(R u44 (R u36 Z2259 36) 44),Z7375,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,(R u63 Z3234 63),Z4706⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5125 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1389 u92 92),Z6319,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2645,Z7739,Z2645,Z2645⟩,Z3542⟩,⟨⟨(R u79 Z555 79),(R Z5296 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1656 u88 88),Z6754,(R Z1656 u88 88),(R Z1656 u88 88)⟩,(R u127 Z2847 127),Z3830⟩,⟨⟨(R Z888 u26 26),Z5506,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u102 Z1969 102),(R Z7190 u92 92),(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z3108,(R Z4300 u112 112)⟩,⟨⟨Z1082,(R (R Z5849 u106 106) u112 112),Z1082,Z1082⟩,⟨Z2360,Z7451,Z2360,Z2360⟩,(R u127 Z3257 127),(R Z4777 u106 106)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5173 u78 78) u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1479,(R (R Z6392 u24 24) u88 88),Z1479,Z1479⟩,(R Z2696 u100 100),Z3620⟩,⟨⟨(R Z692 u10 10),Z5325,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1808,Z6830,Z1808,Z1808⟩,(R Z2907 u88 88),Z3885⟩,⟨⟨Z962,(R Z5656 u106 106),Z962,Z962⟩,⟨Z2107,(R Z7236 u92 92),Z2107,Z2107⟩,(R u127 Z3163 127),Z4422⟩,⟨⟨Z1121,Z5991,Z1121,Z1121⟩,⟨(R u49 Z2511 49),(R (R Z7513 u24 24) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u127 Z3291 127),Z4827⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u78 78),Z5197,(R (R Z294 u66 66) u78 78),(R (R Z294 u66 66) u78 78)⟩,⟨Z1509,Z6503,Z1509,Z1509⟩,Z2750,Z3680⟩,⟨⟨(R u79 Z746 79),Z5372,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u44 (R u36 Z1838 36) 44),(R (R Z6932 u24 24) u88 88),(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,Z2971,(R Z4122 u78 78)⟩,⟨⟨Z990,(R Z5732 u106 106),Z990,Z990⟩,⟨Z2153,(R (R Z7307 u24 24) u88 88),Z2153,Z2153⟩,Z3210,Z4545⟩,⟨⟨(R Z1177 u88 88),Z6067,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u113 Z2540 113),(R (R Z7542 u24 24) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3375,(R Z4894 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z5084 u78 78) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u90 (R u74 Z1334 74) 90),Z6227,(R u90 (R u74 Z1334 74) 90),(R u90 (R u74 Z1334 74) 90)⟩,⟨Z2593,Z7688,Z2593,Z2593⟩,Z3505⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z5247,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6619,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u102 Z2799 102),Z3769⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5461,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1957 102),Z6988,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u127 Z3056 127),Z4246⟩,⟨⟨Z1057,(R Z5834 u112 112),Z1057,Z1057⟩,⟨Z2319,(R (R Z7400 u24 24) u88 88),Z2319,Z2319⟩,(R u63 Z3239 63),Z4726⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z5134 u78 78) u112 112),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1399,(R (R Z6359 u24 24) u88 88),Z1399,Z1399⟩,⟨(R u36 Z2664 36),Z7765,(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3589⟩,⟨⟨(R u76 (R u74 Z602 74) 76),(R Z5303 u112 112),(R u76 (R u74 Z602 74) 76),(R u76 (R u74 Z602 74) 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z6794 u24 24) u88 88) u92 92),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2855,Z3848⟩,⟨⟨(R u90 Z908 90),(R Z5594 u112 112),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R Z2001 u40 40),Z7199,(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R (R Z3121 u92 92) u108 108),Z4308⟩,⟨⟨Z1086,(R Z5853 u112 112),Z1086,Z1086⟩,⟨(R Z2369 u38 38),(R (R Z7490 u24 24) u88 88),(R Z2369 u38 38),(R Z2369 u38 38)⟩,(R u127 Z3263 127),Z4786⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5177 u78 78) u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1491,(R (R Z6399 u24 24) u88 88),Z1491,Z1491⟩,Z2700,Z3639⟩,⟨⟨(R Z697 u10 10),(R Z5345 u106 106),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R Z1814 u100 100),Z6854,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u49 Z2927 49),Z3986⟩,⟨⟨Z967,Z5662,Z967,Z967⟩,⟨(R (R Z2131 u73 73) u106 106),Z7254,(R (R Z2131 u73 73) u106 106),(R (R Z2131 u73 73) u106 106)⟩,Z3175,Z4466⟩,⟨⟨(R Z1125 u88 88),Z6007,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u49 Z2524 49),(R (R Z7520 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u127 Z3297 127),(R Z4845 u112 112)⟩⟩,⟨⟨⟨(R u15 Z308 15),Z5203,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1516,Z6540,Z1516,Z1516⟩,(R Z2776 u38 38),Z3703⟩,⟨⟨(R u79 Z750 79),(R Z5400 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1893 u38 38),Z6936,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R Z2989 u26 26),(R Z4142 u78 78)⟩,⟨⟨Z1006,(R Z5736 u106 106),Z1006,Z1006⟩,⟨(R Z2237 u108 108),(R (R Z7311 u24 24) u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3217,(R Z4634 u112 112)⟩,⟨⟨Z1235,Z6087,Z1235,Z1235⟩,⟨(R u49 Z2545 49),(R (R Z7562 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3393,(R Z4900 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5060 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u90 Z1265 90),(R (R Z6179 u24 24) u88 88),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u49 Z2550 49),(R Z7640 u92 92),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3452⟩,⟨⟨(R u79 Z328 79),Z5210,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1531 90),Z6566,(R u90 Z1531 90),(R u90 Z1531 90)⟩,(R u102 Z2782 102),Z3746⟩,⟨⟨Z758,(R Z5413 u112 112),Z758,Z758⟩,⟨(R u102 Z1900 102),(R (R (R Z6947 u24 24) u88 88) u92 92),(R u102 Z1900 102),(R u102 Z1900 102)⟩,Z3002,(R (R Z4174 u78 78) u112 112)⟩,⟨⟨(R Z1020 u92 92),(R Z5747 u112 112),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u44 (R u36 Z2244 36) 44),(R (R Z7318 u24 24) u88 88),(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,Z3224,(R (R Z4660 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5095 u78 78) u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1355,Z6287,Z1355,Z1355⟩,⟨(R u113 Z2623 113),Z7702,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3524⟩,⟨⟨(R u104 Z397 104),(R Z5264 u112 112),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R Z1627 u24 24),Z6694,(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R u63 Z2815 63),Z3813⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5490 u106 106) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z7026,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,Z3068,Z4266⟩,⟨⟨Z1070,(R Z5841 u106 106),Z1070,Z1070⟩,⟨Z2348,(R (R Z7409 u24 24) u88 88),Z2348,Z2348⟩,(R u127 Z3250 127),(R (R Z4761 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5143 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1452,(R (R Z6370 u24 24) u88 88),Z1452,Z1452⟩,⟨Z2680,Z7850,Z2680,Z2680⟩,Z3613⟩,⟨⟨(R u15 Z622 15),Z5310,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6803 u24 24) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R (R Z2884 u24 24) u40 40),Z3873⟩,⟨⟨Z948,Z5607,Z948,Z948⟩,⟨Z2029,(R (R Z7205 u24 24) u88 88),Z2029,Z2029⟩,(R u63 Z3128 63),Z4338⟩,⟨⟨(R Z1100 u24 24),(R Z5871 u112 112),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z7504 u24 24) u88 88) u92 92),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u63 Z3268 63),Z4801⟩⟩,⟨⟨⟨Z261,(R (R Z5188 u78 78) u112 112),Z261,Z261⟩,⟨Z1497,(R Z6455 u92 92),Z1497,Z1497⟩,(R u113 Z2731 113),Z3660⟩,⟨⟨(R u15 Z734 15),(R Z5359 u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u36 Z1822 36),Z6907,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u113 Z2947 113),Z4018⟩,⟨⟨Z974,(R Z5694 u112 112),Z974,Z974⟩,⟨(R u44 Z2139 44),Z7290,(R u44 Z2139 44),(R u44 Z2139 44)⟩,Z3197,Z4510⟩,⟨⟨Z1141,Z6042,Z1141,Z1141⟩,⟨(R u113 Z2529 113),(R (R Z7527 u24 24) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3320,Z4858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5068 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u90 (R u74 Z1320 74) 90),Z6196,(R u90 (R u74 Z1320 74) 90),(R u90 (R u74 Z1320 74) 90)⟩,⟨(R u113 Z2570 113),(R Z7648 u92 92),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3460⟩,⟨⟨(R u79 Z343 79),Z5221,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1539 90),Z6579,(R u90 Z1539 90),(R u90 Z1539 90)⟩,(R u102 Z2791 102),Z3759⟩,⟨⟨(R u15 Z766 15),Z5431,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1912,(R (R Z6953 u24 24) u88 88),Z1912,Z1912⟩,(R Z3012 u106 106),Z4202⟩,⟨⟨Z1025,Z5751,Z1025,Z1025⟩,⟨(R u44 (R u36 Z2253 36) 44),Z7349,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,Z3228,(R Z4680 u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5101 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1381,(R Z6302 u92 92),Z1381,Z1381⟩,⟨(R u113 Z2634 113),Z7728,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3536⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z5292 u106 106),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1631 u24 24),Z6710,(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u127 Z2840 127),Z3826⟩,⟨⟨(R Z885 u26 26),(R Z5503 u112 112),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z7177,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,(R u44 Z3087 44),Z4290⟩,⟨⟨Z1075,(R Z5846 u106 106),Z1075,Z1075⟩,⟨Z2354,(R Z7423 u92 92),Z2354,Z2354⟩,(R u127 Z3254 127),Z4769⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5147 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1470,(R (R Z6387 u24 24) u88 88),Z1470,Z1470⟩,Z2688,Z3617⟩,⟨⟨(R u79 Z660 79),Z5319,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1765,(R Z6820 u92 92),Z1765,Z1765⟩,Z2896,Z3879⟩,⟨⟨Z952,(R Z5637 u106 106),Z952,Z952⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R Z7212 u24 24) u88 88),(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,(R u127 Z3153 127),Z4358⟩,⟨⟨Z1111,(R (R Z5975 u24 24) u88 88),Z1111,Z1111⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z7510 u24 24) u88 88) u92 92),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u63 Z3272 63),Z4811⟩⟩,⟨⟨⟨(R u102 Z277 102),Z5193,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1503,(R Z6490 u92 92),Z1503,Z1503⟩,(R u113 Z2739 113),Z3666⟩,⟨⟨(R u79 Z743 79),(R Z5366 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u44 (R u36 Z1832 36) 44),Z6917,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,(R u113 Z2956 113),(R Z4034 u112 112)⟩,⟨⟨Z984,(R Z5728 u112 112),Z984,Z984⟩,⟨(R u44 Z2147 44),(R Z7295 u92 92),(R u44 Z2147 44),(R u44 Z2147 44)⟩,Z3201,Z4534⟩,⟨⟨(R Z1154 u24 24),(R Z6054 u92 92),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u113 Z2534 113),(R (R Z7535 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3326,(R Z4887 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z5076 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u90 (R u74 Z1331 74) 90),Z6219,(R u90 (R u74 Z1331 74) 90),(R u90 (R u74 Z1331 74) 90)⟩,⟨(R u113 Z2574 113),(R Z7674 u92 92),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3491⟩,⟨⟨(R Z374 u24 24),(R Z5243 u112 112),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6607,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u102 Z2796 102),Z3763⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z5453,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R (R Z6958 u24 24) u88 88),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,(R u127 Z3049 127),Z4230⟩,⟨⟨Z1051,(R Z5824 u112 112),Z1051,Z1051⟩,⟨Z2295,Z7393,Z2295,Z2295⟩,(R u63 Z3235 63),(R Z4710 u112 112)⟩⟩,⟨⟨⟨Z139,(R Z5127 u78 78),Z139,Z139⟩,⟨(R Z1390 u92 92),(R (R Z6350 u24 24) u88 88),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2647,Z7755,Z2647,Z2647⟩,Z3553⟩,⟨⟨(R u79 Z556 79),(R Z5297 u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1657 u88 88) u92 92),Z6755,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,(R u127 Z2849 127),Z3831⟩,⟨⟨(R Z889 u26 26),Z5507,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u102 Z1970 102),Z7191,(R u102 Z1970 102),(R u102 Z1970 102)⟩,(R Z3118 u108 108),Z4302⟩,⟨⟨Z1083,(R Z5850 u106 106),Z1083,Z1083⟩,⟨Z2361,Z7459,Z2361,Z2361⟩,(R u127 Z3259 127),(R Z4780 u112 112)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R (R Z5174 u78 78) u106 106) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1480,(R (R Z6394 u24 24) u88 88),Z1480,Z1480⟩,(R Z2697 u100 100),Z3632⟩,⟨⟨(R Z693 u10 10),Z5326,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1809,Z6835,Z1809,Z1809⟩,Z2912,Z3895⟩,⟨⟨Z964,(R Z5659 u112 112),Z964,Z964⟩,⟨Z2108,Z7244,Z2108,Z2108⟩,(R u127 Z3164 127),Z4426⟩,⟨⟨Z1122,Z5992,Z1122,Z1122⟩,⟨(R u49 Z2514 49),(R (R Z7516 u24 24) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u127 Z3292 127),(R Z4831 u106 106)⟩⟩,⟨⟨⟨Z300,Z5200,Z300,Z300⟩,⟨Z1510,Z6512,Z1510,Z1510⟩,Z2753,Z3684⟩,⟨⟨(R u79 Z747 79),(R Z5393 u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R u36 Z1841 36) u40 40),Z6933,(R (R u36 Z1841 36) u40 40),(R (R u36 Z1841 36) u40 40)⟩,Z2976,(R Z4126 u78 78)⟩,⟨⟨(R Z995 u24 24),(R Z5733 u106 106),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u44 Z2191 44),(R (R (R Z7308 u24 24) u88 88) u92 92),(R u44 Z2191 44),(R u44 Z2191 44)⟩,Z3212,Z4546⟩,⟨⟨(R Z1179 u88 88),Z6068,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2541,(R (R Z7555 u24 24) u88 88),Z2541,Z2541⟩,Z3378,Z4897⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z5086 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u90 Z1336 90) u92 92),Z6235,(R (R u90 Z1336 90) u92 92),(R (R u90 Z1336 90) u92 92)⟩,⟨(R u49 Z2609 49),Z7691,(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3506⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z5251 u106 106),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6626,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z2801,Z3771⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5462,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1958 102),Z6990,(R u102 Z1958 102),(R u102 Z1958 102)⟩,(R u127 Z3057 127),Z4250⟩,⟨⟨Z1058,Z5837,Z1058,Z1058⟩,⟨Z2328,(R (R Z7401 u24 24) u88 88),Z2328,Z2328⟩,(R u63 Z3244 63),Z4730⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z5135 u78 78),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1401,(R (R Z6362 u24 24) u88 88),Z1401,Z1401⟩,⟨(R u36 Z2666 36),Z7768,(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3591⟩,⟨⟨(R (R (R u76 Z616 76) u92 92) u108 108),Z5305,(R (R (R u76 Z616 76) u92 92) u108 108),(R (R (R u76 Z616 76) u92 92) u108 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6795 u24 24) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2859,Z3849⟩,⟨⟨(R Z913 u66 66),Z5595,(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R Z2002 u40 40),Z7200,(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R (R Z3122 u92 92) u108 108),Z4310⟩,⟨⟨Z1093,(R Z5858 u112 112),Z1093,Z1093⟩,⟨(R u102 Z2382 102),(R (R Z7491 u24 24) u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3264,Z4788⟩⟩,⟨⟨⟨Z244,(R (R Z5179 u78 78) u112 112),Z244,Z244⟩,⟨Z1493,(R Z6402 u92 92),Z1493,Z1493⟩,(R u49 Z2706 49),Z3641⟩,⟨⟨(R u15 Z726 15),(R Z5348 u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1815 u100 100),Z6902,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u49 Z2932 49),Z3990⟩,⟨⟨Z969,(R Z5683 u112 112),Z969,Z969⟩,⟨(R (R Z2133 u73 73) u106 106),Z7255,(R (R Z2133 u73 73) u106 106),(R (R Z2133 u73 73) u106 106)⟩,Z3177,Z4470⟩,⟨⟨(R Z1126 u88 88),Z6015,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u113 Z2525 113),(R (R Z7521 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3299 127),Z4848⟩⟩,⟨⟨⟨(R u15 Z309 15),(R Z5204 u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1520,Z6548,Z1520,Z1520⟩,(R Z2777 u38 38),Z3735⟩,⟨⟨(R u79 Z751 79),(R Z5401 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1894 u38 38),Z6937,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R Z2990 u26 26),(R Z4146 u78 78)⟩,⟨⟨Z1012,(R Z5737 u106 106),Z1012,Z1012⟩,⟨(R Z2238 u108 108),(R (R Z7312 u24 24) u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3218,Z4638⟩,⟨⟨Z1247,Z6091,Z1247,Z1247⟩,⟨(R u49 Z2546 49),(R (R Z7563 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3395,Z4901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5061 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u90 Z1268 90),(R Z6186 u92 92),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u49 Z2551 49),(R Z7642 u92 92),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3455⟩,⟨⟨(R u79 Z334 79),(R Z5215 u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1533 90),Z6568,(R u90 Z1533 90),(R u90 Z1533 90)⟩,(R u102 Z2787 102),Z3747⟩,⟨⟨(R u15 Z760 15),(R Z5414 u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1901 102),(R (R Z6948 u24 24) u88 88),(R u102 Z1901 102),(R u102 Z1901 102)⟩,(R u90 Z3004 90),(R Z4178 u78 78)⟩,⟨⟨(R (R Z1021 u88 88) u92 92),(R Z5748 u112 112),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R u44 (R u36 Z2247 36) 44),(R (R Z7319 u24 24) u88 88),(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,Z3225,(R Z4668 u106 106)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5098 u78 78) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1356,(R (R Z6294 u24 24) u88 88),Z1356,Z1356⟩,⟨(R u113 Z2624 113),Z7708,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3525⟩,⟨⟨(R Z400 u88 88),Z5265,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1628 u24 24),Z6695,(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R u63 Z2826 63),Z3814⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5492 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z7034,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,Z3071,Z4270⟩,⟨⟨Z1071,(R (R Z5843 u106 106) u112 112),Z1071,Z1071⟩,⟨Z2349,(R (R Z7410 u24 24) u88 88),Z2349,Z2349⟩,(R u127 Z3251 127),(R (R Z4764 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5144 u78 78) u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1464,(R (R Z6371 u24 24) u88 88),Z1464,Z1464⟩,Z2682,Z3614⟩,⟨⟨(R u15 Z634 15),Z5312,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1712,(R (R Z6804 u24 24) u88 88),Z1712,Z1712⟩,(R (R Z2885 u24 24) u40 40),Z3874⟩,⟨⟨Z949,(R (R Z5634 u106 106) u112 112),Z949,Z949⟩,⟨(R u104 (R u102 Z2059 102) 104),(R (R Z7206 u24 24) u88 88),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,(R u63 Z3140 63),(R Z4342 u106 106)⟩,⟨⟨Z1108,Z5955,Z1108,Z1108⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z7506 u24 24) u88 88) u92 92),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3269 63),Z4802⟩⟩,⟨⟨⟨Z264,(R (R Z5189 u78 78) u112 112),Z264,Z264⟩,⟨Z1499,(R Z6470 u92 92),Z1499,Z1499⟩,(R u113 Z2732 113),Z3661⟩,⟨⟨(R u15 Z738 15),Z5361,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u44 (R u36 Z1826 36) 44),Z6908,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,(R u113 Z2952 113),(R Z4022 u106 106)⟩,⟨⟨Z978,(R Z5704 u112 112),Z978,Z978⟩,⟨Z2141,Z7292,Z2141,Z2141⟩,Z3198,Z4522⟩,⟨⟨Z1142,Z6043,Z1142,Z1142⟩,⟨(R u113 Z2530 113),(R (R Z7528 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3321,(R Z4884 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5069 u78 78) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u90 (R u74 Z1322 74) 90),Z6199,(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨(R u113 Z2571 113),(R Z7649 u92 92),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3465⟩,⟨⟨(R u79 Z344 79),Z5235,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1541,Z6580,Z1541,Z1541⟩,(R u102 Z2793 102),Z3760⟩,⟨⟨(R u15 Z767 15),Z5443,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1923,(R (R Z6955 u24 24) u88 88),Z1923,Z1923⟩,Z3018,Z4206⟩,⟨⟨Z1038,Z5752,Z1038,Z1038⟩,⟨(R u44 Z2254 44),Z7351,(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3229,Z4688⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5116 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1382,(R Z6303 u92 92),Z1382,Z1382⟩,⟨(R u113 Z2635 113),Z7729,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3538⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z5294 u106 106) u112 112),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R (R Z1653 u88 88) u92 92),(R (R Z6717 u24 24) u88 88),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,(R u127 Z2841 127),Z3827⟩,⟨⟨(R Z886 u26 26),(R Z5504 u112 112),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u102 Z1967 102),Z7186,(R u102 Z1967 102),(R u102 Z1967 102)⟩,(R u44 Z3091 44),Z4294⟩,⟨⟨Z1076,(R (R Z5847 u106 106) u112 112),Z1076,Z1076⟩,⟨Z2355,(R Z7432 u92 92),Z2355,Z2355⟩,(R u127 Z3255 127),Z4771⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5165 u78 78) u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1471,(R (R Z6388 u24 24) u88 88),Z1471,Z1471⟩,Z2691,Z3618⟩,⟨⟨(R (R Z669 u73 73) u78 78),(R Z5320 u106 106),(R (R Z669 u73 73) u78 78),(R (R Z669 u73 73) u78 78)⟩,⟨(R u36 Z1770 36),(R Z6826 u92 92),(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R u104 Z2897 104),Z3880⟩,⟨⟨Z960,(R Z5648 u112 112),Z960,Z960⟩,⟨Z2090,(R (R Z7213 u24 24) u88 88),Z2090,Z2090⟩,(R u127 Z3154 127),Z4362⟩,⟨⟨Z1119,(R Z5982 u92 92),Z1119,Z1119⟩,⟨(R Z2478 u40 40),(R (R (R Z7511 u24 24) u88 88) u92 92),(R Z2478 u40 40),(R Z2478 u40 40)⟩,(R u63 Z3273 63),Z4812⟩⟩,⟨⟨⟨(R u102 Z283 102),Z5195,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1504,Z6495,Z1504,Z1504⟩,(R u113 Z2744 113),Z3668⟩,⟨⟨(R u79 Z744 79),(R Z5369 u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u44 (R u36 Z1833 36) 44),(R (R Z6918 u24 24) u88 88),(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,(R u113 Z2958 113),Z4038⟩,⟨⟨Z985,Z5729,Z985,Z985⟩,⟨(R u44 Z2148 44),Z7296,(R u44 Z2148 44),(R u44 Z2148 44)⟩,Z3208,(R Z4538 u112 112)⟩,⟨⟨Z1168,Z6063,Z1168,Z1168⟩,⟨(R u113 Z2536 113),(R (R Z7536 u24 24) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3328,(R Z4888 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5081 u78 78) u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u90 Z1332 90),Z6222,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u113 Z2575 113),(R Z7677 u92 92),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3495⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z5245,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6614,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,Z2797,Z3764⟩,⟨⟨(R u79 Z792 79),(R Z5457 u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6960,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,(R u127 Z3050 127),Z4234⟩,⟨⟨Z1052,(R Z5828 u112 112),Z1052,Z1052⟩,⟨Z2300,(R (R Z7398 u24 24) u88 88),Z2300,Z2300⟩,(R u63 Z3237 63),(R Z4716 u112 112)⟩⟩,⟨⟨⟨Z141,(R (R Z5131 u78 78) u106 106),Z141,Z141⟩,⟨(R Z1392 u92 92),(R (R (R Z6354 u24 24) u88 88) u92 92),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2652,Z7757,Z2652,Z2652⟩,Z3557⟩,⟨⟨(R u79 Z557 79),(R Z5299 u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6765 u24 24) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u127 Z2850 127),Z3832⟩,⟨⟨(R u90 Z901 90),Z5508,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u102 Z1975 102),Z7192,(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R Z3119 u92 92),Z4305⟩,⟨⟨Z1084,(R Z5851 u106 106),Z1084,Z1084⟩,⟨Z2364,Z7486,Z2364,Z2364⟩,(R u127 Z3260 127),Z4782⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5175 u78 78) u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1481,(R (R Z6395 u24 24) u88 88),Z1481,Z1481⟩,(R Z2698 u100 100),Z3635⟩,⟨⟨(R Z694 u10 10),Z5340,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R Z1812 u100 100),Z6836,(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u49 Z2920 49),(R Z3978 u78 78)⟩,⟨⟨Z965,Z5660,Z965,Z965⟩,⟨Z2121,Z7246,Z2121,Z2121⟩,(R u127 Z3165 127),Z4450⟩,⟨⟨(R Z1123 u88 88),Z5996,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u49 Z2515 49),(R (R Z7518 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u127 Z3294 127),Z4836⟩⟩,⟨⟨⟨(R u15 Z302 15),(R Z5201 u106 106),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1514,Z6536,Z1514,Z1514⟩,Z2764,Z3686⟩,⟨⟨(R u79 Z748 79),(R Z5397 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1871,(R Z6934 u92 92),Z1871,Z1871⟩,Z2977,(R Z4130 u78 78)⟩,⟨⟨Z999,(R (R Z5734 u106 106) u112 112),Z999,Z999⟩,⟨Z2230,(R (R Z7309 u24 24) u88 88),Z2230,Z2230⟩,Z3214,Z4547⟩,⟨⟨(R Z1180 u88 88),Z6071,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u49 Z2543 49),(R (R Z7556 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3380,(R Z4898 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z5087 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1343,(R (R Z6238 u24 24) u88 88),Z1343,Z1343⟩,⟨(R u49 Z2610 49),Z7693,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3510⟩,⟨⟨(R u104 Z386 104),Z5256,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6659,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z2806,Z3774⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5463,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1959 102),Z6998,(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R u127 Z3061 127),Z4254⟩,⟨⟨Z1059,(R Z5838 u106 106),Z1059,Z1059⟩,⟨Z2342,(R (R Z7403 u24 24) u88 88),Z2342,Z2342⟩,(R u63 Z3247 63),(R Z4753 u78 78)⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z5136 u78 78),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1403,(R (R Z6363 u24 24) u88 88),Z1403,Z1403⟩,⟨(R u36 Z2667 36),Z7839,(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3594⟩,⟨⟨Z618,(R Z5307 u112 112),Z618,Z618⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6796 u24 24) u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R Z2881 u24 24),Z3854⟩,⟨⟨Z917,Z5597,Z917,Z917⟩,⟨(R u104 Z2004 104),(R (R Z7202 u24 24) u88 88),(R u104 Z2004 104),(R u104 Z2004 104)⟩,(R (R Z3123 u92 92) u108 108),Z4318⟩,⟨⟨Z1094,(R Z5859 u112 112),Z1094,Z1094⟩,⟨(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R (R Z7501 u24 24) u88 88) u92 92),(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R (R Z2397 u78 78) u106 106) u112 112)⟩,(R u63 Z3265 63),(R Z4792 u106 106)⟩⟩,⟨⟨⟨Z247,(R (R Z5183 u78 78) u112 112),Z247,Z247⟩,⟨Z1494,Z6412,Z1494,Z1494⟩,(R u49 Z2707 49),Z3642⟩,⟨⟨(R u15 Z728 15),Z5350,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1817,(R (R Z6903 u24 24) u88 88),Z1817,Z1817⟩,(R u113 Z2940 113),Z3998⟩,⟨⟨Z970,(R (R Z5689 u106 106) u112 112),Z970,Z970⟩,⟨(R (R Z2134 u73 73) u106 106),Z7256,(R (R Z2134 u73 73) u106 106),(R (R Z2134 u73 73) u106 106)⟩,Z3194,(R Z4486 u106 106)⟩,⟨⟨Z1127,Z6023,Z1127,Z1127⟩,⟨(R u113 Z2526 113),(R (R Z7522 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R Z3316 u112 112),(R Z4852 u106 106)⟩⟩,⟨⟨⟨(R u15 Z314 15),Z5205,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u90 Z1527 90),Z6555,(R u90 Z1527 90),(R u90 Z1527 90)⟩,(R Z2778 u38 38),Z3739⟩,⟨⟨(R u79 Z752 79),(R Z5402 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1896 u38 38),Z6943,(R Z1896 u38 38),(R Z1896 u38 38)⟩,Z2992,(R Z4158 u78 78)⟩,⟨⟨(R (R Z1017 u88 88) u92 92),(R Z5739 u112 112),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨(R Z2240 u108 108),(R (R Z7314 u24 24) u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3220,(R Z4652 u106 106)⟩,⟨⟨(R Z1259 u26 26),Z6095,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u49 Z2547 49),(R (R Z7564 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3397,Z4903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5062 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1287 u73 73),Z6191,(R Z1287 u73 73),(R Z1287 u73 73)⟩,⟨(R u113 Z2568 113),(R Z7643 u92 92),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3456⟩,⟨⟨(R u79 Z340 79),(R Z5218 u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1535,Z6571,Z1535,Z1535⟩,Z2788,Z3756⟩,⟨⟨(R u15 Z761 15),Z5415,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1905 102),(R (R Z6949 u24 24) u88 88),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u90 Z3006 90),(R Z4186 u78 78)⟩,⟨⟨(R (R Z1022 u88 88) u92 92),(R Z5749 u112 112),(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨(R u44 Z2248 44),Z7343,(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3226,(R Z4670 u106 106)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5099 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1357,(R (R Z6295 u24 24) u88 88),Z1357,Z1357⟩,⟨(R u113 Z2632 113),Z7722,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3527⟩,⟨⟨(R u1 Z426 1),Z5266,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1629,Z6703,Z1629,Z1629⟩,(R u127 Z2834 127),Z3817⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5493 u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z7173,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,(R u44 Z3085 44),Z4282⟩,⟨⟨Z1072,(R Z5844 u106 106),Z1072,Z1072⟩,⟨Z2351,(R Z7411 u92 92),Z2351,Z2351⟩,(R u127 Z3252 127),(R Z4767 u78 78)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5145 u78 78),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1465,(R (R Z6378 u24 24) u88 88),Z1465,Z1465⟩,Z2684,Z3615⟩,⟨⟨(R u79 Z658 79),Z5315,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1737 u38 38),(R (R Z6805 u24 24) u88 88),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2886,Z3875⟩,⟨⟨Z950,(R Z5635 u106 106),Z950,Z950⟩,⟨(R u104 (R u102 Z2060 102) 104),(R (R Z7209 u24 24) u88 88),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,(R u127 Z3151 127),Z4350⟩,⟨⟨Z1109,Z5963,Z1109,Z1109⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z7508 u24 24) u88 88) u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u63 Z3270 63),(R Z4806 u106 106)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z5191 u78 78),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1500,(R Z6482 u92 92),Z1500,Z1500⟩,(R u113 Z2733 113),Z3663⟩,⟨⟨(R u15 Z741 15),Z5362,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u44 (R u36 Z1827 36) 44),Z6914,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,(R u113 Z2953 113),Z4026⟩,⟨⟨Z979,Z5706,Z979,Z979⟩,⟨Z2142,(R (R Z7293 u24 24) u88 88),Z2142,Z2142⟩,Z3199,(R Z4526 u106 106)⟩,⟨⟨(R Z1150 u24 24),(R (R Z6046 u24 24) u88 88),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u113 Z2531 113),(R (R Z7529 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3324,(R (R Z4885 u106 106) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),(R Z5071 u78 78),(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨(R u90 Z1323 90),Z6200,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u113 Z2572 113),(R Z7651 u92 92),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3488⟩,⟨⟨(R u79 Z346 79),Z5236,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1544 90),Z6587,(R u90 Z1544 90),(R u90 Z1544 90)⟩,Z2794,Z3761⟩,⟨⟨(R u15 Z768 15),(R Z5450 u112 112),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R Z6956 u24 24) u88 88),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,(R u63 Z3024 63),Z4210⟩,⟨⟨Z1046,(R Z5818 u106 106),Z1046,Z1046⟩,⟨(R u44 (R u36 Z2256 36) 44),Z7360,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,(R u63 Z3232 63),(R Z4694 u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5120 u78 78) u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1388 u92 92),Z6312,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u113 Z2636 113),Z7731,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3540⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z5295 u106 106),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1655 u92 92),(R (R Z6750 u24 24) u88 88),(R Z1655 u92 92),(R Z1655 u92 92)⟩,(R u127 Z2846 127),Z3829⟩,⟨⟨Z887,(R Z5505 u112 112),Z887,Z887⟩,⟨(R u102 Z1968 102),(R (R Z7188 u24 24) u88 88),(R u102 Z1968 102),(R u102 Z1968 102)⟩,Z3099,(R Z4298 u112 112)⟩,⟨⟨Z1081,(R (R Z5848 u106 106) u112 112),Z1081,Z1081⟩,⟨Z2358,Z7442,Z2358,Z2358⟩,(R u127 Z3256 127),Z4773⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5168 u78 78) u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1478,(R (R Z6390 u24 24) u88 88),Z1478,Z1478⟩,(R Z2694 u100 100),Z3619⟩,⟨⟨Z691,(R Z5323 u112 112),Z691,Z691⟩,⟨Z1791,Z6829,Z1791,Z1791⟩,(R u104 Z2902 104),Z3881⟩,⟨⟨Z961,Z5652,Z961,Z961⟩,⟨Z2105,(R (R Z7214 u24 24) u88 88),Z2105,Z2105⟩,(R u127 Z3162 127),Z4366⟩,⟨⟨Z1120,Z5987,Z1120,Z1120⟩,⟨(R u49 Z2510 49),(R (R Z7512 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u63 Z3274 63),Z4826⟩⟩,⟨⟨⟨(R u102 Z289 102),Z5196,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1508,Z6496,Z1508,Z1508⟩,(R u113 Z2745 113),Z3670⟩,⟨⟨(R u79 Z745 79),Z5371,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u36 Z1834 36),Z6921,(R u36 Z1834 36),(R u36 Z1834 36)⟩,Z2965,Z4046⟩,⟨⟨Z986,Z5730,Z986,Z986⟩,⟨(R u44 Z2150 44),Z7305,(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z3209,Z4542⟩,⟨⟨(R Z1176 u88 88),Z6064,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u113 Z2538 113),(R (R Z7537 u24 24) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3372,Z4892⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z5083 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u90 (R u74 Z1333 74) 90),Z6223,(R u90 (R u74 Z1333 74) 90),(R u90 (R u74 Z1333 74) 90)⟩,⟨(R u113 Z2577 113),(R Z7684 u92 92),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3496⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z5246,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6615,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u102 Z2798 102),Z3765⟩,⟨⟨Z811,(R Z5460 u112 112),Z811,Z811⟩,⟨(R u102 Z1956 102),(R Z6980 u92 92),(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R u127 Z3051 127),(R Z4238 u112 112)⟩,⟨⟨Z1053,(R Z5833 u112 112),Z1053,Z1053⟩,⟨Z2318,(R (R (R Z7399 u24 24) u88 88) u92 92),Z2318,Z2318⟩,(R u63 Z3238 63),(R Z4718 u112 112)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z5133 u78 78),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1393,(R (R Z6358 u24 24) u88 88),Z1393,Z1393⟩,⟨(R u36 Z2653 36),Z7758,(R u36 Z2653 36),(R u36 Z2653 36)⟩,Z3560⟩,⟨⟨(R u76 (R u74 Z593 74) 76),Z5301,(R u76 (R u74 Z593 74) 76),(R u76 (R u74 Z593 74) 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6779 u24 24) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u127 Z2852 127),Z3847⟩,⟨⟨(R u90 Z905 90),Z5587,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1977,Z7193,Z1977,Z1977⟩,(R (R Z3120 u92 92) u108 108),Z4306⟩,⟨⟨Z1085,(R Z5852 u106 106),Z1085,Z1085⟩,⟨Z2367,(R (R (R Z7489 u24 24) u88 88) u92 92),Z2367,Z2367⟩,(R u127 Z3261 127),Z4784⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z5176 u78 78) u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1490,(R (R Z6398 u24 24) u88 88),Z1490,Z1490⟩,(R Z2699 u100 100),Z3637⟩,⟨⟨Z695,Z5341,Z695,Z695⟩,⟨(R Z1813 u100 100),Z6846,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u49 Z2921 49),Z3982⟩,⟨⟨Z966,Z5661,Z966,Z966⟩,⟨(R Z2130 u106 106),Z7248,(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u127 Z3166 127),(R Z4454 u112 112)⟩,⟨⟨(R Z1124 u88 88),Z5999,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R u49 Z2518 49),(R (R Z7519 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 Z3295 127),Z4838⟩⟩,⟨⟨⟨(R u15 Z305 15),Z5202,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1515,Z6539,Z1515,Z1515⟩,Z2768,Z3697⟩,⟨⟨(R u79 Z749 79),(R (R Z5399 u106 106) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1892 u38 38),Z6935,(R Z1892 u38 38),(R Z1892 u38 38)⟩,Z2986,(R Z4138 u78 78)⟩,⟨⟨Z1000,(R Z5735 u106 106),Z1000,Z1000⟩,⟨(R Z2236 u108 108),(R (R Z7310 u24 24) u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3215,Z4550⟩,⟨⟨Z1181,Z6078,Z1181,Z1181⟩,⟨(R u49 Z2544 49),(R (R Z7561 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3392,(R Z4899 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z5090 u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1344,Z6255,Z1344,Z1344⟩,⟨(R u113 Z2621 113),Z7694,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3517⟩,⟨⟨Z390,Z5257,Z390,Z390⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6672,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u63 Z2811 63),Z3794⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5484 u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1960 102),Z6999,(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R u127 Z3062 127),Z4255⟩,⟨⟨Z1063,(R (R Z5839 u106 106) u112 112),Z1063,Z1063⟩,⟨Z2345,(R (R Z7405 u24 24) u88 88),Z2345,Z2345⟩,(R u127 Z3248 127),(R Z4756 u78 78)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),(R Z5137 u78 78),(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨Z1412,(R (R Z6364 u24 24) u88 88),Z1412,Z1412⟩,⟨Z2669,Z7842,Z2669,Z2669⟩,Z3595⟩,⟨⟨(R u15 Z619 15),(R Z5308 u112 112),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6797 u24 24) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R (R Z2882 u24 24) u40 40),Z3861⟩,⟨⟨Z922,(R Z5601 u106 106),Z922,Z922⟩,⟨(R u104 Z2009 104),(R (R (R Z7203 u24 24) u88 88) u92 92),(R u104 Z2009 104),(R u104 Z2009 104)⟩,Z3124,Z4322⟩,⟨⟨Z1095,(R Z5864 u112 112),Z1095,Z1095⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R Z7502 u24 24) u88 88) u92 92),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3266 63),(R Z4795 u112 112)⟩⟩,⟨⟨⟨Z249,(R Z5186 u78 78),Z249,Z249⟩,⟨Z1495,(R Z6450 u92 92),Z1495,Z1495⟩,(R u49 Z2719 49),Z3644⟩,⟨⟨(R u15 Z730 15),Z5352,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u44 (R u36 Z1820 36) 44),(R Z6905 u92 92),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,(R u113 Z2943 113),Z4002⟩,⟨⟨Z972,(R Z5690 u106 106),Z972,Z972⟩,⟨(R u44 Z2137 44),Z7262,(R u44 Z2137 44),(R u44 Z2137 44)⟩,Z3195,(R Z4498 u112 112)⟩,⟨⟨(R Z1128 u88 88),Z6035,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R u113 Z2527 113),(R (R Z7523 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3317,(R Z4855 u112 112)⟩⟩,⟨⟨⟨(R u15 Z317 15),Z5206,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1528,Z6559,Z1528,Z1528⟩,(R Z2779 u38 38),Z3742⟩,⟨⟨(R u79 Z754 79),Z5406,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1897,Z6944,Z1897,Z1897⟩,(R u90 Z2995 90),(R (R Z4162 u78 78) u106 106)⟩,⟨⟨(R (R Z1018 u88 88) u92 92),Z5741,(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2241,(R (R Z7316 u24 24) u88 88),Z2241,Z2241⟩,Z3221,(R Z4654 u106 106)⟩,⟨⟨(R Z1260 u26 26),Z6098,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u49 Z2548 49),(R (R Z7565 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3399,(R Z5057 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21005 ok21005)
