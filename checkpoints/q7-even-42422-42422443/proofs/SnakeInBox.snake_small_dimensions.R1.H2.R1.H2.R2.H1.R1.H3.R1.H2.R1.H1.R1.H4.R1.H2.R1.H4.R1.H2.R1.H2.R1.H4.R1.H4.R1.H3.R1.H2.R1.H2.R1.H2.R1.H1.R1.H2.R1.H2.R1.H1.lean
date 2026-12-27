import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s30753 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227943) (lf 8560262136579375169606) (lf 57349)) (node (lf 88859811120682653817520134) (lf 94568469331996) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 64327403610195) (lf 9396019212) (lf 64327403610195) (lf 64327403610195)) (node (lf 15906726061) (lf 8117513225325939146764) (lf 15906726061) (lf 15906726061))) (node (node (lf 1812045835) (lf 3277149) (lf 1812045835) (lf 1812045835)) (node (lf 11142328850567594819598) (lf 864793387331960872) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 123709622509781) (lf 1062954526426628132) (lf 123709622509781) (lf 123709622509781)) (node (lf 112434676557187077582389332) (lf 7969741127546529169444) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5570207763) (lf 963859940924637212) (lf 5570207763) (lf 5570207763)) (node (lf 68723570860077) (lf 9298023799943902789678) (lf 68723570860077) (lf 68723570860077)) (node (lf 778331) (lf 122609640030264) (lf 778331) (lf 778331)) (node (lf 2056315) (lf 120957688315946) (lf 2056315) (lf 2056315))) (node (node (lf 121506840682637) (lf 16107044899) (lf 121506840682637) (lf 121506840682637)) (node (lf 14698504331) (lf 116562057658446) (lf 14698504331) (lf 14698504331)) (node (lf 15369543845) (lf 90169080578056) (lf 15369543845) (lf 15369543845)) (node (lf 8658067577) (lf 990889780730855474) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1597575) (lf 3424567) (lf 9003074076237361938520) (lf 1597575)) (node (lf 31338833158153) (lf 9150422815860589019164) (lf 31338833158153) (lf 31338833158153)) (node (lf 64327672045589) (lf 105014366601236) (lf 64327672045589) (lf 64327672045589)) (node (lf 7584210991) (lf 11408850964) (lf 7584210991) (lf 7584210991))) (node (node (lf 80999653353768227677749252) (lf 3211625) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16308953267) (lf 16643981352) (lf 16308953267) (lf 16308953267)) (node (lf 104576584825608357357961242) (lf 1062940778773078054) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139104664461525) (lf 7748434241857140441124) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1237015) (lf 123158389325864) (lf 1237015) (lf 1237015)) (node (lf 11806492703664705601568) (lf 116560447045686) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15101304993) (lf 945863680263340100) (lf 15101304993) (lf 15101304993)) (node (lf 9298289549712696230074) (lf 13288128568) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1319055) (lf 1080980471888609364) (lf 1319055) (lf 1319055)) (node (lf 1810573) (lf 136353804124246) (lf 1810573) (lf 1810573)) (node (lf 9076870068535266164902) (lf 134149546344456) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 17249018049) (lf 1062960569982206008) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 4630683653) (lf 3227973) (lf 4630683653) (lf 4630683653)) (node (lf 102816082649227) (lf 138548935098396) (lf 102816082649227) (lf 102816082649227)) (node (lf 1098997070630109380) (lf 115455096930324) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 62129856946281) (lf 115454224302100) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 6346382602072256233604) (lf 3277173) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 855784546461073558) (lf 100067101294636) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332555816989) (lf 13288333382) (lf 53332555816989) (lf 53332555816989)) (node (lf 16577880247) (lf 8117513238520078680100) (lf 16577880247) (lf 16577880247))) (node (node (lf 10738647176) (lf 954870335063883822) (lf 10738647176) (lf 10738647176)) (node (lf 1459221260487139394) (lf 116560715481146) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1876131) (lf 1062958370959122502) (lf 1876131) (lf 1876131)) (node (lf 139104664527069) (lf 16375513148) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 6510092321) (lf 837748699420753936) (lf 6510092321) (lf 6510092321)) (node (lf 16040714439) (lf 9298122896727891165262) (lf 16040714439) (lf 16040714439)) (node (lf 136355549880550) (lf 9002749775282748817420) (lf 136355549880550) (lf 136355549880550)) (node (lf 3211529) (lf 990900775847247932) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10134560903) (lf 3457359) (lf 10134560903) (lf 10134560903)) (node (lf 59926403915789) (lf 927836086473162792) (lf 59926403915789) (lf 59926403915789)) (node (lf 135804116164807) (lf 882810541331480612) (lf 135804116164807) (lf 135804116164807)) (node (lf 7718199347) (lf 1098986069003108372) (lf 7718199347) (lf 7718199347))) (node (node (lf 7600842263877932630150) (lf 3473791) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 94905178124558541550665754) (lf 116559775957036) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053766869) (lf 16376127604) (lf 139103053766869) (lf 139103053766869)) (node (lf 113643491687329514818043960) (lf 120957419880486) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14698127515) (lf 1135009371618508858) (lf 14698127515) (lf 14698127515)) (node (lf 1035945575865442498) (lf 138551351017536) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7047258149) (lf 1098993770618060882) (lf 7047258149) (lf 7047258149)) (node (lf 2105595) (lf 118761349382226) (lf 2105595) (lf 2105595))) (node (node (lf 1368227) (lf 123154966773776) (lf 1368227) (lf 1368227)) (node (lf 102158438020456222141603906) (lf 74773166489608) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 15772246187) (lf 127552744914956) (lf 15772246187) (lf 15772246187)) (node (lf 3293461) (lf 7969885260326791331908) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 155655) (lf 3244331) (lf 8117540281008563880010) (lf 155655)) (node (lf 127005875298439) (lf 7822203199355556839452) (lf 127005875298439) (lf 127005875298439)) (node (lf 51132995624981) (lf 882782499154460684) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980517101) (lf 11006148628) (lf 16980517101) (lf 16980517101))) (node (node (lf 9597722763) (lf 3408225) (lf 9597722763) (lf 9597722763)) (node (lf 855780147877691534) (lf 1116994970222805032) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15101272279) (lf 12819152934) (lf 15101272279) (lf 15101272279)) (node (lf 13724936103172250566740) (lf 11006312484) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 14161207443) (lf 94568939094056) (lf 14161207443) (lf 14161207443)) (node (lf 68723839311901) (lf 119858445107246) (lf 68723839311901) (lf 68723839311901)) (node (lf 1827035) (lf 129749620613176) (lf 1827035) (lf 1827035)) (node (lf 8255332411) (lf 8707854088174666743850) (lf 8255332411) (lf 8255332411))) (node (node (lf 990879889489084556) (lf 16912449571) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1663173) (lf 131955220676686) (lf 1663173) (lf 1663173)) (node (lf 7047274535) (lf 8560027915313891016712) (lf 7047274535) (lf 7047274535)) (node (lf 8658034801) (lf 8117477217419641045042) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1335443) (lf 3391803) (lf 1335443) (lf 1335443)) (node (lf 10920940896786378440712) (lf 8043645193033766928412) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 121510599237843) (lf 122606686879764) (lf 121510599237843) (lf 121510599237843)) (node (lf 7449927727) (lf 13153894420) (lf 7449927727) (lf 7449927727))) (node (node (lf 9731940491) (lf 3244397) (lf 9731940491) (lf 9731940491)) (node (lf 8929061901273685835922) (lf 1135023662652096552) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510733439131) (lf 11409285162) (lf 121510733439131) (lf 121510733439131)) (node (lf 9298276040563618513108) (lf 1062939679261130788) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 5838921751) (lf 11544059948) (lf 5838921751) (lf 5838921751)) (node (lf 140750441922720) (lf 136351656640566) (lf 140750441922720) (lf 140750441922720)) (node (lf 843877) (lf 1004421477313478724) (lf 843877) (lf 843877)) (node (lf 68727329366077) (lf 14764703800) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1269903) (lf 1080981569252753494) (lf 1269903) (lf 1269903)) (node (lf 15906414733) (lf 136354072559706) (lf 15906414733) (lf 15906414733)) (node (lf 66528037642341) (lf 9003001974662858768392) (lf 66528037642341) (lf 66528037642341)) (node (lf 3162371) (lf 1098993765584617528) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221568645) (lf 3162439) (lf 13221568645) (lf 13221568645)) (node (lf 8633859947400709554314) (lf 9298113862040845713436) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48934106587207) (lf 120952655151124) (lf 48934106587207) (lf 48934106587207)) (node (lf 1657395039200706664) (lf 129749620293652) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 3154255887) (lf 3449251) (lf 3154255887) (lf 3154255887)) (node (lf 9076653868811560468630) (lf 102266124582956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057749) (lf 14094426194) (lf 68725987057749) (lf 68725987057749)) (node (lf 9150697582724241866934) (lf 8707836070477622345764) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 118757994446984) (lf 12215148598) (lf 118757994446984) (lf 118757994446984)) (node (lf 11953940565910645915652) (lf 138550948364346) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1892515) (lf 1004421477716131914) (lf 1892515) (lf 1892515)) (node (lf 1153060609606910172) (lf 120959433146436) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 15100813469) (lf 7084324422609508073488) (lf 15100813469) (lf 15100813469)) (node (lf 1974479) (lf 9298140914424935563348) (lf 1974479) (lf 1974479)) (node (lf 7315742795) (lf 93467883945996) (lf 7315742795) (lf 7315742795)) (node (lf 3244301) (lf 990902974870536252) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355835527) (lf 3277139) (lf 13355835527) (lf 13355835527)) (node (lf 130303739125901) (lf 1008900880973791272) (lf 130303739125901) (lf 130303739125901)) (node (lf 8191327264458147414166) (lf 891802892548751396) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16443662515) (lf 990907372917112852) (lf 16443662515) (lf 16443662515))) (node (node (lf 1224996691971784716) (lf 119859854393379) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 138001260109995) (lf 136350985551916) (lf 138001260109995) (lf 138001260109995)) (node (lf 139103053766813) (lf 122607492366386) (lf 139103053766813) (lf 139103053766813)) (node (lf 136905775554777) (lf 801731996895559718) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14698111115) (lf 963875879145439267) (lf 14698111115) (lf 14698111115)) (node (lf 8486466157489704943750) (lf 8043735284817523802176) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7852564549) (lf 1062968266563772504) (lf 7852564549) (lf 7852564549)) (node (lf 2105535) (lf 134154512400466) (lf 2105535) (lf 2105535))) (node (node (lf 10773096719422698307588) (lf 8265069165716397735952) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 120410953392339) (lf 990866691188293640) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727060930661) (lf 945832893065134092) (lf 68727060930661) (lf 68727060930661)) (node (lf 3490077) (lf 8117513256112264724548) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1106053) (lf 3457327) (lf 8560262143176444936274) (lf 1106053)) (node (lf 1035927981061849222) (lf 7822239228152575868956) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 51133264076869) (lf 1004421473555382284) (lf 51133264076869) (lf 51133264076869)) (node (lf 139104127590573) (lf 990882084149297172) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11476885643) (lf 3514795) (lf 11476885643) (lf 11476885643)) (node (lf 8781505959233624260750) (lf 1008911876090232872) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16711885013) (lf 882796792805621798) (lf 16711885013) (lf 16711885013)) (node (lf 139104664576213) (lf 111061680865316) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 945853788618670227) (lf 1335336) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 516151) (lf 138550143057966) (lf 516151) (lf 516151)) (node (lf 70925010313305) (lf 111057050353724) (lf 70925010313305) (lf 70925010313305)) (node (lf 16980599019) (lf 107764085456946) (lf 16980599019) (lf 16980599019))) (node (node (lf 270351) (lf 963883580894396494) (lf 270351) (lf 270351)) (node (lf 13624713357) (lf 119860995244116) (lf 13624713357) (lf 13624713357)) (node (lf 16577798375) (lf 9127264264) (lf 16577798375) (lf 16577798375)) (node (lf 8657969217) (lf 8560280139982768406578) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 872488965) (lf 3408193) (lf 872488965) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 9298023790048298139676) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 134705007206611) (lf 6375800852) (lf 134705007206611) (lf 134705007206611)) (node (lf 16175194319) (lf 14496235540) (lf 16175194319) (lf 16175194319))) (node (node (lf 86321394720901) (lf 3285391) (lf 86321394720901) (lf 86321394720901)) (node (lf 16376021156) (lf 6862972516317008347180) (lf 16376021156) (lf 16376021156)) (node (lf 9224371956933029675210) (lf 1099000916034355242) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 7986896951) (lf 8560172045895129923620) (lf 7986896951) (lf 7986896951))) (node (node (lf 1761431) (lf 963864889196724268) (lf 1761431) (lf 1761431)) (node (lf 581699) (lf 9298276005921082507318) (lf 581699) (lf 581699)) (node (lf 827427) (lf 1044942872669577284) (lf 827427) (lf 827427)) (node (lf 114852675792889672658288700) (lf 13153894460) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1564823) (lf 1080987068958376032) (lf 1564823) (lf 1564823)) (node (lf 61028197556295) (lf 138553498501216) (lf 61028197556295) (lf 61028197556295)) (node (lf 13282160193960349040680) (lf 882782497342128140) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3227907) (lf 1098999263142838328) (lf 3227907) (lf 3227907)))) (node (node (node (lf 882795696314450053) (lf 3293511) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 33538124898341) (lf 9298167905236374257692) (lf 33538124898341) (lf 33538124898341)) (node (lf 103366625961301253300994070) (lf 134155384815636) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16175177961) (lf 118753161871380) (lf 16175177961) (lf 16175177961))) (node (node (lf 5301985295) (lf 3219847) (lf 5301985295) (lf 5301985295)) (node (lf 66524816023593) (lf 105564659515436) (lf 66524816023593) (lf 66524816023593)) (node (lf 12839492374438441861204) (lf 14967046232) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 66528440164409) (lf 8707908128071660404772) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 6107144219) (lf 981891933365026870) (lf 6107144219) (lf 6107144219)) (node (lf 47834057990151) (lf 9298276008120105762874) (lf 47834057990151) (lf 47834057990151)) (node (lf 1990851) (lf 1062972121162809418) (lf 1990851) (lf 1990851)) (node (lf 1056887) (lf 120959567364166) (lf 1056887) (lf 1056887))) (node (node (lf 12953329809) (lf 95667175669776) (lf 12953329809) (lf 12953329809)) (node (lf 1974417) (lf 9298240000213807661152) (lf 1974417) (lf 1974417)) (node (lf 16040960235) (lf 9395699724) (lf 16040960235) (lf 16040960235)) (node (lf 3375377) (lf 990907372917112892) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1122313) (lf 3211609) (lf 1122313) (lf 1122313)) (node (lf 1062944631225090188) (lf 11677319208) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1777753) (lf 945860936114782244) (lf 1777753) (lf 1777753)) (node (lf 16846315699) (lf 990910671452045332) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731956873) (lf 981891930814890000) (lf 9731956873) (lf 9731956873)) (node (lf 1126004372998078634) (lf 9298113870836938735660) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101304989) (lf 1099000916571226162) (lf 15101304989) (lf 15101304989)) (node (lf 136905641238745) (lf 990883183661121574) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 33537050976269) (lf 13826023502) (lf 33537050976269) (lf 33537050976269)) (node (lf 12175256455500754599946) (lf 8855401031261475225664) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16443580645) (lf 1062977062656868447) (lf 16443580645) (lf 16443580645)) (node (lf 2056383) (lf 134154915053656) (lf 2056383) (lf 2056383))) (node (node (lf 10773348923200854310916) (lf 837755296490520604) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8929206034056162730178) (lf 76972189450252) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 13429788193594314407980) (lf 1098955282677432332) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3522847) (lf 8707836088069808390212) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597573) (lf 3227955) (lf 8707908153360427843666) (lf 1597573)) (node (lf 57727112241189) (lf 102265050841116) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933972254741) (lf 1062954524816015372) (lf 48933972254741) (lf 48933972254741)) (node (lf 1957999) (lf 945847186716147732) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 3260771) (lf 1155085) (lf 1155085)) (node (lf 11289920813158002606098) (lf 14362001448) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 51133398278219) (lf 1004418176765280294) (lf 51133398278219) (lf 51133398278219)) (node (lf 139104933028053) (lf 127554355527716) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1243039678521843730) (lf 116559171977256) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 1564855) (lf 9298276001523035996206) (lf 1564855) (lf 1564855)) (node (lf 106390194929471084095537184) (lf 891820484734795844) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 16846315707) (lf 127555295051826) (lf 16846315707) (lf 16846315707))) (node (node (lf 778263) (lf 963886879429279828) (lf 778263) (lf 778263)) (node (lf 1810629) (lf 138552693194836) (lf 1810629) (lf 1810629)) (node (lf 16040911015) (lf 118756383326216) (lf 16040911015) (lf 16040911015)) (node (lf 17249050849) (lf 945863679390810168) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1409392645) (lf 3522881) (lf 1409392645) (lf 1409392645)) (node (lf 129204361732267) (lf 119857237147676) (lf 129204361732267) (lf 129204361732267)) (node (lf 134704738771141) (lf 122608700391444) (lf 134704738771141) (lf 134704738771141)) (node (lf 16040911055) (lf 16375513108) (lf 16040911055) (lf 16040911055))) (node (node (lf 95118293049477) (lf 3482023) (lf 95118293049477) (lf 95118293049477)) (node (lf 65424767508519) (lf 9150368781461153497132) (lf 65424767508519) (lf 65424767508519)) (node (lf 9224371956382669815962) (lf 1564732) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16712130791) (lf 8117459195324550135844) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429642887) (lf 1008913530458210348) (lf 14429642887) (lf 14429642887)) (node (lf 1630403) (lf 8265006138411358617658) (lf 1630403) (lf 1630403)) (node (lf 1892581) (lf 1099000917779185732) (lf 1892581) (lf 1892581)) (node (lf 139105067180253) (lf 14496235580) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 4362346525) (lf 6420169578360718196752) (lf 4362346525) (lf 4362346525)) (node (lf 12322920488879339913230) (lf 8043735292514105196622) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1117024664621465828) (lf 738667308461096972) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3318163) (lf 990899676335603772) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764803079) (lf 3260747) (lf 4764803079) (lf 4764803079)) (node (lf 59927477723179) (lf 819749693805658152) (lf 59927477723179) (lf 59927477723179)) (node (lf 135804250415315) (lf 11006631972) (lf 135804250415315) (lf 135804250415315)) (node (lf 1990771) (lf 972885277557686292) (lf 1990771) (lf 1990771))) (node (node (lf 13892706443) (lf 3539325) (lf 13892706443) (lf 13892706443)) (node (lf 1531963) (lf 8265006130714777223212) (lf 1531963) (lf 1531963)) (node (lf 15101305051) (lf 15570821224) (lf 15101305051) (lf 15101305051)) (node (lf 70926621024345) (lf 107763280150566) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 6107389979) (lf 954865386523361338) (lf 6107389979) (lf 6107389979)) (node (lf 12027736550504384708614) (lf 119859653066816) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1876069) (lf 1004423677276291154) (lf 1876069) (lf 1876069)) (node (lf 1007727) (lf 118760812511306) (lf 1007727) (lf 1007727))) (node (node (lf 319523) (lf 105562780467216) (lf 319523) (lf 319523)) (node (lf 50033618231379) (lf 738665112055087112) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040943819) (lf 111060070252556) (lf 16040943819) (lf 16040943819)) (node (lf 3178773) (lf 1044953867785797692) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9731907719) (lf 3490139) (lf 9731907719) (lf 9731907719)) (node (lf 1433647) (lf 954863182198259752) (lf 1433647) (lf 1433647)) (node (lf 66526963769429) (lf 1004421475165995044) (lf 66526963769429) (lf 66526963769429)) (node (lf 68727329415253) (lf 1098999263142838292) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 720655664502898824) (lf 837759151358033948) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 35738222026797) (lf 102266258800686) (lf 35738222026797) (lf 35738222026797)) (node (lf 16980353181) (lf 108858027065400) (lf 16980353181) (lf 16980353181)) (node (lf 1153058410315284696) (lf 9002956955159259398182) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 85837127537679366701088780) (lf 14362894422) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 14698537163) (lf 8855446067257749012544) (lf 14698537163) (lf 14698537163)) (node (lf 15906676933) (lf 76974940848136) (lf 15906676933) (lf 15906676933)) (node (lf 1958111) (lf 129757942218856) (lf 1958111) (lf 1958111))) (node (node (lf 1368103) (lf 981870486713860124) (lf 1368103) (lf 1368103)) (node (lf 8929206034056095482002) (lf 1004393985764278284) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16175177963) (lf 8707745985290935238668) (lf 16175177963) (lf 16175177963)) (node (lf 3260709) (lf 9003056050843736145988) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 90117) (lf 3326247) (lf 8707836089169320017990) (lf 90117)) (node (lf 100617059360903) (lf 7822194192156302082076) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933972369429) (lf 76972189777932) (lf 48933972369429) (lf 48933972369429)) (node (lf 139104396091621) (lf 8117540246923703418892) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 2885787659) (lf 3342685) (lf 2885787659) (lf 2885787659)) (node (lf 96218744414351) (lf 12482723880) (lf 96218744414351) (lf 96218744414351)) (node (lf 136903762043093) (lf 1062939679261450276) (lf 136903762043093) (lf 136903762043093)) (node (lf 13724936103172250681428) (lf 93469494558756) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 5570224147) (lf 981874339434151964) (lf 5570224147) (lf 5570224147)) (node (lf 68723570860061) (lf 113261375242286) (lf 68723570860061) (lf 68723570860061)) (node (lf 778327) (lf 118753631862840) (lf 778327) (lf 778327)) (node (lf 8389615707) (lf 129753781469226) (lf 8389615707) (lf 8389615707))) (node (node (lf 87971467575436) (lf 16107044931) (lf 87971467575436) (lf 87971467575436)) (node (lf 129207314800843) (lf 117661569302606) (lf 129207314800843) (lf 129207314800843)) (node (lf 9003074085041038983332) (lf 7231862342004387381256) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 8658067569) (lf 1044932977064607794) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1204363) (lf 3211577) (lf 1204363) (lf 1204363)) (node (lf 57728185999397) (lf 9297996768450533867548) (lf 57728185999397) (lf 57728185999397)) (node (lf 64327135043605) (lf 90166329114644) (lf 64327135043605) (lf 64327135043605)) (node (lf 7449960527) (lf 11945787412) (lf 7449960527) (lf 7449960527))) (node (node (lf 9887652990688889487364) (lf 3309929) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12550824083) (lf 16912449576) (lf 12550824083) (lf 12550824083)) (node (lf 104576584825608357357895706) (lf 1062972118746890278) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980549861) (lf 8117369123332002562084) (lf 16980549861) (lf 16980549861))) (node (node (lf 3691175955) (lf 136350381572136) (lf 3691175955) (lf 3691175955)) (node (lf 11806492703664705568800) (lf 117659958689846) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 17248821465) (lf 1004418178778546244) (lf 17248821465) (lf 17248821465)) (node (lf 2072701) (lf 13556596792) (lf 2072701) (lf 2072701))) (node (node (lf 1564833) (lf 1117009268907638868) (lf 1564833) (lf 1564833)) (node (lf 1941645) (lf 138552827412566) (lf 1941645) (lf 1941645)) (node (lf 1908841) (lf 1044909887320424456) (lf 1908841) (lf 1908841)) (node (lf 17248952513) (lf 972892974139195448) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 4630814725) (lf 3260741) (lf 4630814725) (lf 4630814725)) (node (lf 129205167022219) (lf 8265069172313467502620) (lf 129205167022219) (lf 129205167022219)) (node (lf 1098999269653364932) (lf 122609640030228) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1657386792662171752) (lf 118753161838612) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1171471) (lf 3309941) (lf 1171471) (lf 1171471)) (node (lf 1107989974220161190) (lf 7822239236948668891180) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 68725718605909) (lf 14966898758) (lf 68725718605909) (lf 68725718605909)) (node (lf 16577781975) (lf 9002956954059747770404) (lf 16577781975) (lf 16577781975))) (node (node (lf 118757994446984) (lf 963877534318641198) (lf 118757994446984) (lf 118757994446984)) (node (lf 1459212463387459588) (lf 123157785346106) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1925351) (lf 1099000917913403462) (lf 1925351) (lf 1925351)) (node (lf 9445872513900345131228) (lf 111063828348996) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1319069) (lf 9664004112) (lf 1319069) (lf 1319069)) (node (lf 13893165199) (lf 8265123242996786741326) (lf 13893165199) (lf 13893165199)) (node (lf 136355549880548) (lf 91268860657676) (lf 136355549880548) (lf 136355549880548)) (node (lf 3227913) (lf 1044943972181000252) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11208302727) (lf 3490127) (lf 11208302727) (lf 11208302727)) (node (lf 59927477723149) (lf 954857684640038952) (lf 59927477723149) (lf 59927477723149)) (node (lf 135804116164759) (lf 882795693293994020) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577896691) (lf 945866977925742612) (lf 16577896691) (lf 16577896691))) (node (node (lf 1187857) (lf 3506559) (lf 1187857) (lf 1187857)) (node (lf 94905178124558541550600218) (lf 117659287601196) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 121510733455517) (lf 16375513183) (lf 121510733455517) (lf 121510733455517)) (node (lf 113643749955258445145505848) (lf 127554489745446) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12550627475) (lf 12885426211) (lf 12550627475) (lf 12550627475)) (node (lf 963883583311200390) (lf 7896134310629814681664) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7852630117) (lf 1099000918718709842) (lf 7852630117) (lf 7852630117)) (node (lf 2105591) (lf 120960372670546) (lf 2105591) (lf 2105591))) (node (node (lf 1400995) (lf 131951059927056) (lf 1400995) (lf 1400995)) (node (lf 102157552558725185994768402) (lf 882780300131205128) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 9224444023324234301610) (lf 129751768203276) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3326229) (lf 7969903274725300846660) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 155659) (lf 3309867) (lf 8707854105766852788298) (lf 155659)) (node (lf 819750800901554310) (lf 9150368772665060474908) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 64327135158341) (lf 1004411577950584844) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104396091565) (lf 882795691481792532) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10403029131) (lf 3440993) (lf 10403029131) (lf 10403029131)) (node (lf 1071961176664260774) (lf 1135009369000722472) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16711885015) (lf 14966636582) (lf 16711885015) (lf 16711885015)) (node (lf 139104933028083) (lf 11006345252) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12013756563) (lf 102265520603176) (lf 12013756563) (lf 12013756563)) (node (lf 68723570745373) (lf 123156980039726) (lf 68723570745373) (lf 68723570745373)) (node (lf 1827031) (lf 134155384815672) (lf 1827031) (lf 1827031)) (node (lf 8255266875) (lf 9003001993354556440618) (lf 8255266875) (lf 8255266875))) (node (node (lf 120956816408716) (lf 16912449603) (lf 120956816408716) (lf 120956816408716)) (node (lf 1810635) (lf 136353267253326) (lf 1810635) (lf 1810635)) (node (lf 7449927751) (lf 91268592222216) (lf 7449927751) (lf 7449927751)) (node (lf 8658034785) (lf 8560235103986494619698) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1597587) (lf 3522875) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 8265006121918684200988) (lf 1400875) (lf 1400875)) (node (lf 119311307530437) (lf 1564692) (lf 119311307530437) (lf 119311307530437)) (node (lf 7449731119) (lf 13288128532) (lf 7449731119) (lf 7449731119))) (node (node (lf 95118293049483) (lf 3260781) (lf 95118293049483) (lf 95118293049483)) (node (lf 16443138213) (lf 1008926169741606952) (lf 16443138213) (lf 16443138213)) (node (lf 138003407855819) (lf 882810541734133802) (lf 138003407855819) (lf 138003407855819)) (node (lf 2023543) (lf 990882084149493796) (lf 2023543) (lf 2023543))) (node (node (lf 1237139) (lf 13087637548) (lf 1237139) (lf 1237139)) (node (lf 140750441922720) (lf 138550679928886) (lf 140750441922720) (lf 140750441922720)) (node (lf 876645) (lf 990899682979577924) (lf 876645) (lf 876645)) (node (lf 68727329235005) (lf 15570108472) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1564827) (lf 1117010368419266646) (lf 1564827) (lf 1564827)) (node (lf 15906611341) (lf 138553095848026) (lf 15906611341) (lf 15906611341)) (node (lf 62129454227497) (lf 738667307118788620) (lf 62129454227497) (lf 62129454227497)) (node (lf 3187075) (lf 1062968266563715128) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074117765) (lf 3211591) (lf 11074117765) (lf 11074117765)) (node (lf 8633913990596238000266) (lf 8043744272225569259548) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 65426915254343) (lf 127550328922132) (lf 65426915254343) (lf 65426915254343)) (node (lf 132507192107241) (lf 134148203675668) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5301739535) (lf 3506553) (lf 5301739535) (lf 5301739535)) (node (lf 35737953558569) (lf 7822257251347178405932) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332555767837) (lf 14093639762) (lf 53332555767837) (lf 53332555767837)) (node (lf 2039929) (lf 8560280132286187012132) (lf 2039929) (lf 2039929))) (node (node (lf 14496825480) (lf 13087719478) (lf 14496825480) (lf 14496825480)) (node (lf 15369674949) (lf 9298113878533520130106) (lf 15369674949) (lf 15369674949)) (node (lf 1990891) (lf 990902975072010314) (lf 1990891) (lf 1990891)) (node (lf 1139548161054703836) (lf 127556503011396) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1319057) (lf 94567664025616) (lf 1319057) (lf 1319057)) (node (lf 1695889) (lf 9298167936022699835476) (lf 1695889) (lf 1695889)) (node (lf 7315742763) (lf 765688906225369100) (lf 7315742763) (lf 7315742763)) (node (lf 3260685) (lf 1044946171204288572) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11208417415) (lf 3424597) (lf 11208417415) (lf 11208417415)) (node (lf 130303739076749) (lf 1080958476085461032) (lf 130303739076749) (lf 130303739076749)) (node (lf 9076798002144061571222) (lf 1004411579561197604) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880275) (lf 1044950569250865172) (lf 16577880275) (lf 16577880275))) (node (node (lf 1224996691971784712) (lf 10939924496) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 138001260109979) (lf 138550008840236) (lf 138001260109979) (lf 138001260109979)) (node (lf 15101305045) (lf 882803389875388466) (lf 15101305045) (lf 15101305045)) (node (lf 136905775456473) (lf 8117369124431514189862) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14698373275) (lf 963875884313002048) (lf 14698373275) (lf 14698373275)) (node (lf 1663051) (lf 8855392024062220468288) (lf 1663051) (lf 1663051)) (node (lf 7852564517) (lf 1044956066809110620) (lf 7852564517) (lf 7852564517)) (node (lf 2056439) (lf 120960775323736) (lf 2056439) (lf 2056439))) (node (node (lf 10773348923201055662114) (lf 9298113855443775946768) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 133605092925651) (lf 1044909887320743944) (lf 133605092925651) (lf 133605092925651)) (node (lf 68727060930605) (lf 990868890009927692) (lf 68727060930605) (lf 68727060930605)) (node (lf 3522845) (lf 8560235113882099269700) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138821) (lf 3506479) (lf 8707836095766389784658) (lf 1138821)) (node (lf 8486322024707295297670) (lf 7896026204447548293148) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 64327672078421) (lf 990868890211549196) (lf 64327672078421) (lf 64327672078421)) (node (lf 15906676909) (lf 1098968476816801812) (lf 15906676909) (lf 15906676909))) (node (node (lf 13624369291) (lf 3539297) (lf 13624369291) (lf 13624369291)) (node (lf 1466419) (lf 1135012667535654952) (lf 1466419) (lf 1466419)) (node (lf 16711950553) (lf 1004410480183771174) (lf 16711950553) (lf 16711950553)) (node (lf 16980549875) (lf 115459727441956) (lf 16980549875) (lf 16980549875))) (node (node (lf 46731190509587) (lf 548904) (lf 46731190509587) (lf 46731190509587)) (node (lf 516143) (lf 8043735274921919152174) (lf 516143) (lf 516143)) (node (lf 53332555800609) (lf 122609640030268) (lf 53332555800609) (lf 53332555800609)) (node (lf 16980599003) (lf 115460666966066) (lf 16980599003) (lf 16980599003))) (node (node (lf 221207) (lf 963883583041880142) (lf 221207) (lf 221207)) (node (lf 15906611403) (lf 123159530176596) (lf 15906611403) (lf 15906611403)) (node (lf 15638257863) (lf 9127297032) (lf 15638257863) (lf 15638257863)) (node (lf 8657838145) (lf 115454224334904) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1409359877) (lf 3440961) (lf 1409359877) (lf 1409359877)) (node (lf 90068884532266470469812234) (lf 113260167282716) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 134704470319301) (lf 6375833620) (lf 134704470319301) (lf 134704470319301)) (node (lf 16175194287) (lf 14764703764) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731940485) (lf 3375473) (lf 9731940485) (lf 9731940485)) (node (lf 1999012) (lf 7084333445201925619756) (lf 1999012) (lf 1999012)) (node (lf 8191345281055680184474) (lf 12819251250) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 7986798647) (lf 8707745998485074772004) (lf 7986798647) (lf 7986798647))) (node (node (lf 12282159251) (lf 981879287706239020) (lf 12282159251) (lf 12282159251)) (node (lf 614467) (lf 105565599039546) (lf 614467) (lf 614467)) (node (lf 942183) (lf 1062957277017636932) (lf 942183) (lf 942183)) (node (lf 114852675792889672121417788) (lf 13288128572) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1826967) (lf 1117015865977405536) (lf 1826967) (lf 1826967)) (node (lf 43435743043599) (lf 136355548954736) (lf 43435743043599) (lf 43435743043599)) (node (lf 13282196222757368004648) (lf 1062926485121302540) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3260675) (lf 1062977062656868408) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1105927) (lf 3162443) (lf 1105927) (lf 1105927)) (node (lf 24741897609229) (lf 9298239962830412316700) (lf 24741897609229) (lf 24741897609229)) (node (lf 103367511432038939215151126) (lf 1004393987374891044) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17248952557) (lf 120952453562388) (lf 17248952557) (lf 17248952557))) (node (node (lf 9731956875) (lf 3375485) (lf 9731956875) (lf 9731956875)) (node (lf 1405158271937331240) (lf 7600923344060025405484) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 12839366271999406669852) (lf 14765514844) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 66528306077785) (lf 97867675353126) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3959644179) (lf 1008913531129298998) (lf 3959644179) (lf 3959644179)) (node (lf 12027736550504854511682) (lf 113262583201856) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1990819) (lf 1099000918181838922) (lf 1990819) (lf 1990819)) (node (lf 1056879) (lf 129755660517446) (lf 1056879) (lf 1056879))) (node (node (lf 15100813457) (lf 9297942718657935556624) (lf 15100813457) (lf 15100813457)) (node (lf 16175079569) (lf 9298276037806919712880) (lf 16175079569) (lf 16175079569)) (node (lf 16846266603) (lf 9395732492) (lf 16846266603) (lf 16846266603)) (node (lf 3457297) (lf 1044950569250865212) (lf 3457297) (lf 3457297)))) (node (node (node (lf 22541129293831) (lf 3277145) (lf 22541129293831) (lf 22541129293831)) (node (lf 129753983303820) (lf 837769590141796392) (lf 129753983303820) (lf 129753983303820)) (node (lf 53332287348821) (lf 945846088077295652) (lf 53332287348821) (lf 53332287348821)) (node (lf 16309182643) (lf 1044953867785797652) (lf 16309182643) (lf 16309182643))) (node (node (lf 88520417976457) (lf 1008913528579162128) (lf 88520417976457) (lf 88520417976457)) (node (lf 1126004372998078618) (lf 9150593961442522431532) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16980353237) (lf 107764957872184) (lf 16980353237) (lf 16980353237)) (node (lf 141303956185305) (lf 1044926379994873894) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 51129237020685) (lf 14228414548) (lf 51129237020685) (lf 51129237020685)) (node (lf 12175328513094792527882) (lf 9298122889031309770816) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15638241477) (lf 1099008066416705644) (lf 15638241477) (lf 15638241477)) (node (lf 2023663) (lf 127558113624156) (lf 2023663) (lf 2023663))) (node (node (lf 11611185285) (lf 864776894657396764) (lf 11611185285) (lf 11611185285)) (node (lf 8043744303020015894674) (lf 122604941901836) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13429788191944845590572) (lf 990868890009960460) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3178789) (lf 9002983993249698086980) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138823) (lf 3277107) (lf 9003056058540317540434) (lf 1138823)) (node (lf 31338833174537) (lf 7822257242551085383708) (lf 31338833174537) (lf 31338833174537)) (node (lf 64327403610133) (lf 1062926485121916940) (lf 64327403610133) (lf 64327403610133)) (node (lf 7584211051) (lf 972868784883023892) (lf 7584211051) (lf 7584211051))) (node (node (lf 15944059559947) (lf 3309923) (lf 15944059559947) (lf 15944059559947)) (node (lf 11289920815357025861650) (lf 14630469672) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 67626206978123) (lf 1004421475300212774) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980582645) (lf 129753378816036) (lf 16980582645) (lf 16980582645))) (node (node (lf 1243039678052057092) (lf 116553870237736) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1564847) (lf 9297996782744185028662) (lf 1564847) (lf 1564847)) (node (lf 12987084341976450695200) (lf 1004411581708681284) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 16846250203) (lf 134152364916786) (lf 16846250203) (lf 16846250203))) (node (node (lf 86441664369572614215221262) (lf 963886881576763476) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1941701) (lf 119861129461846) (lf 1941701) (lf 1941701)) (node (lf 16577781959) (lf 120955406614536) (lf 16577781959) (lf 16577781959)) (node (lf 17249050817) (lf 972885277557686328) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2483134469) (lf 3547567) (lf 2483134469) (lf 2483134469)) (node (lf 102815948431499) (lf 123155772080156) (lf 102815948431499) (lf 102815948431499)) (node (lf 134705007206597) (lf 108858027065364) (lf 134705007206597) (lf 134705007206597)) (node (lf 16040911023) (lf 97860561813524) (lf 16040911023) (lf 16040911023))) (node (node (lf 10537246853) (lf 3506545) (lf 10537246853) (lf 10537246853)) (node (lf 93696104730989123407757334) (lf 9297942734051098345516) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810525) (lf 13154902084) (lf 1810525) (lf 1810525)) (node (lf 16712130775) (lf 7969903257133114802212) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429905047) (lf 1135001675037114412) (lf 14429905047) (lf 14429905047)) (node (lf 1663171) (lf 8855301948771138011194) (lf 1663171) (lf 1663171)) (node (lf 1925349) (lf 1004418178912763974) (lf 1925349) (lf 1925349)) (node (lf 141304224719085) (lf 14764703804) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6509830173) (lf 85771570872336) (lf 6509830173) (lf 6509830173)) (node (lf 13893198023) (lf 8265096221399022469198) (lf 13893198023) (lf 13893198023)) (node (lf 1117024664621465828) (lf 738667308729532428) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3326211) (lf 1098986069003108412) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4764917767) (lf 3293515) (lf 4764917767) (lf 4764917767)) (node (lf 59926403964941) (lf 837764092583575592) (lf 59926403964941) (lf 59926403964941)) (node (lf 119311441748119) (lf 1004400584444756004) (lf 119311441748119) (lf 119311441748119)) (node (lf 8255348851) (lf 990899676335603732) (lf 8255348851) (lf 8255348851))) (node (node (lf 11745222791) (lf 3359103) (lf 11745222791) (lf 11745222791)) (node (lf 33539064487979) (lf 8855301941074556616748) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103322218715) (lf 15571083368) (lf 139103322218715) (lf 139103322218715)) (node (lf 66527500640313) (lf 111061815083046) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10537361555) (lf 963872585778118714) (lf 10537361555) (lf 10537361555)) (node (lf 98531217821735768159698950) (lf 123158187999296) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315726437) (lf 1044950569250971730) (lf 7315726437) (lf 7315726437)) (node (lf 1007711) (lf 120959835799626) (lf 1007711) (lf 1007711))) (node (node (lf 352291) (lf 8265006115321614434320) (lf 352291) (lf 352291)) (node (lf 50033483997203) (lf 12818907144) (lf 50033483997203) (lf 50033483997203)) (node (lf 16040943787) (lf 115458116829196) (lf 16040943787) (lf 16040943787)) (node (lf 3195157) (lf 1062970465587003452) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9731907717) (lf 3539291) (lf 9731907717) (lf 9731907717)) (node (lf 25841409253391) (lf 963870381587218472) (lf 25841409253391) (lf 25841409253391)) (node (lf 12691900407449987498068) (lf 990882084351082532) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 68727597867109) (lf 1099005860212703252) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1204243) (lf 10940022812) (lf 1204243) (lf 1204243)) (node (lf 35738222026781) (lf 105564793733166) (lf 35738222026781) (lf 35738222026781)) (node (lf 9298167940976811344028) (lf 122608834625592) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1121531563521933528) (lf 11408965674) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 85837127663781805736280084) (lf 14631067738) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15772278987) (lf 9298167925027583557696) (lf 15772278987) (lf 15772278987)) (node (lf 15906676901) (lf 738665108095533064) (lf 15906676901) (lf 15906676901)) (node (lf 1958079) (lf 134155988795496) (lf 1958079) (lf 1958079))) (node (node (lf 30239724216359) (lf 1008892084880736284) (lf 30239724216359) (lf 30239724216359)) (node (lf 1744981) (lf 860280996711710732) (lf 1744981) (lf 1744981)) (node (lf 132507057873069) (lf 7969885229540465754124) (lf 132507057873069) (lf 132507057873069)) (node (lf 3309861) (lf 7969903275824812474438) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 155653) (lf 3424553) (lf 7969939306820854759498) (lf 155653)) (node (lf 127005875364007) (lf 9150359765465805717532) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132995625029) (lf 122604942229516) (lf 51132995625029) (lf 51132995625029)) (node (lf 16175177957) (lf 8707854071681992327180) (lf 16175177957) (lf 16175177957))) (node (node (lf 5033271307) (lf 3318163) (lf 5033271307) (lf 5033271307)) (node (lf 131403384971431) (lf 954865381221548072) (lf 131403384971431) (lf 131403384971431)) (node (lf 14564384981) (lf 1062972118612672548) (lf 14564384981) (lf 14564384981)) (node (lf 13724918087124272316500) (lf 8117333094534983532580) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 5570453523) (lf 981891931620196380) (lf 5570453523) (lf 5570453523)) (node (lf 35738221912093) (lf 116559910174766) (lf 35738221912093) (lf 35738221912093)) (node (lf 778319) (lf 120952655151160) (lf 778319) (lf 778319)) (node (lf 8389615675) (lf 134151828045866) (lf 8389615675) (lf 8389615675))) (node (node (lf 990879889489084556) (lf 16107724912) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 120410416439435) (lf 119860592590926) (lf 120410416439435) (lf 120410416439435)) (node (lf 1892455) (lf 7305649318299359805448) (lf 1892455) (lf 1892455)) (node (lf 8658067553) (lf 909824986230259762) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1335435) (lf 3277113) (lf 1335435) (lf 1335435)) (node (lf 57727112224777) (lf 105563585773596) (lf 57727112224777) (lf 57727112224777)) (node (lf 102762974726248130400632900) (lf 122606552645652) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7449960495) (lf 458772) (lf 7449960495) (lf 7449960495))) (node (node (lf 9887652997285959254020) (lf 3342697) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 16308986035) (lf 1008922871206674472) (lf 16308986035) (lf 16308986035)) (node (lf 121510733439179) (lf 1099000915765919782) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980549845) (lf 990882084149461028) (lf 16980549845) (lf 16980549845))) (node (node (lf 5838659603) (lf 819749701120606252) (lf 5838659603) (lf 5838659603)) (node (lf 12953567392) (lf 123157516910646) (lf 12953567392) (lf 12953567392)) (node (lf 15101272225) (lf 972885284470063172) (lf 15101272225) (lf 15101272225)) (node (lf 68727732084845) (lf 14093533240) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1826977) (lf 981902377450422358) (lf 1826977) (lf 1826977)) (node (lf 15906611397) (lf 123159932829786) (lf 15906611397) (lf 15906611397)) (node (lf 66528037642343) (lf 8117450172732132589576) (lf 66528037642343) (lf 66528037642343)) (node (lf 17248821441) (lf 990907372917112888) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 9463472261) (lf 3293509) (lf 9463472261) (lf 9463472261)) (node (lf 6862972516324592599178) (lf 8043735265026314502172) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1098999269854716100) (lf 118753631862804) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 1657395039200723052) (lf 120952453529620) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1140973579) (lf 3252619) (lf 1140973579) (lf 1140973579)) (node (lf 1107989974220161174) (lf 9150404810258172526636) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 51133398294557) (lf 13557555274) (lf 51133398294557) (lf 51133398294557)) (node (lf 16577781943) (lf 8117540260117842952228) (lf 16577781943) (lf 16577781943))) (node (node (lf 14496825494) (lf 981891932828155950) (lf 14496825494) (lf 14496825494)) (node (lf 1459221259480481796) (lf 131953878499386) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1990887) (lf 945866978798223434) (lf 1990887) (lf 1990887)) (node (lf 1153060609606975724) (lf 115461874925636) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10805813393) (lf 954842291477217296) (lf 10805813393) (lf 10805813393)) (node (lf 8781650092016033906830) (lf 8265123246295321624660) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1925227) (lf 7969741114352389636108) (lf 1925227) (lf 1925227)) (node (lf 3293449) (lf 945866977925742652) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355786375) (lf 3162451) (lf 13355786375) (lf 13355786375)) (node (lf 95119232770189) (lf 963864884028997672) (lf 95119232770189) (lf 95119232770189)) (node (lf 135804116066455) (lf 1004410480049553444) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846332147) (lf 990902974870536212) (lf 16846332147) (lf 16846332147))) (node (node (lf 10035172900632860393480) (lf 3539327) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 94905178124557991190806554) (lf 123156845821996) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16980353243) (lf 16376389748) (lf 16980353243) (lf 16980353243)) (node (lf 113643749955257345633878072) (lf 129753513033766) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14698111123) (lf 12885450816) (lf 14698111123) (lf 14698111123)) (node (lf 1035941177349128326) (lf 8855365002464456196160) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315693637) (lf 990910671653404760) (lf 7315693637) (lf 7315693637)) (node (lf 2105583) (lf 127557442535506) (lf 2105583) (lf 2105583))) (node (node (lf 1466531) (lf 136349106503696) (lf 1466531) (lf 1466531)) (node (lf 102158438002440724053245970) (lf 909801897895477256) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1941613) (lf 134149814779916) (lf 1941613) (lf 1941613)) (node (lf 3391773) (lf 8707773037675025088580) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 286739) (lf 3326251) (lf 9003002010946742485066) (lf 286739)) (node (lf 1035927981531652258) (lf 7084369465202851627036) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 46734814781461) (lf 909804096918732812) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175177901) (lf 945846087204503572) (lf 16175177901) (lf 16175177901))) (node (node (lf 11476770955) (lf 3473761) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664260750) (lf 12885426216) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 136904298930389) (lf 1004400584578973734) (lf 136904298930389) (lf 136904298930389)) (node (lf 136905641320661) (lf 107763145932836) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14161240211) (lf 105564055535656) (lf 14161240211) (lf 14161240211)) (node (lf 532543) (lf 131953073193006) (lf 532543) (lf 532543)) (node (lf 1827023) (lf 107764957872188) (lf 1827023) (lf 1827023)) (node (lf 8255135803) (lf 11945836594) (lf 8255135803) (lf 8255135803))) (node (node (lf 120957017759884) (lf 16913031292) (lf 120957017759884) (lf 120957017759884)) (node (lf 1941707) (lf 138552290541646) (lf 1941707) (lf 1941707)) (node (lf 6912794663) (lf 747672308692598792) (lf 6912794663) (lf 6912794663)) (node (lf 8658034753) (lf 8560262125584258891826) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 32438747504683) (lf 8855301932278463594524) (lf 32438747504683) (lf 32438747504683)) (node (lf 134704738771155) (lf 778260) (lf 134704738771155) (lf 134704738771155)) (node (lf 16175194347) (lf 13556596756) (lf 16175194347) (lf 16175194347))) (node (node (lf 10537246859) (lf 3309933) (lf 10537246859) (lf 10537246859)) (node (lf 1458340) (lf 1135030259721961512) (lf 1458340) (lf 1458340)) (node (lf 120410684874907) (lf 882798991828877354) (lf 120410684874907) (lf 120410684874907)) (node (lf 8121147479) (lf 7748515306650433257508) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237127) (lf 954857689941966892) (lf 1237127) (lf 1237127)) (node (lf 1597507) (lf 9150539923744552026166) (lf 1597507) (lf 1597507)) (node (lf 942181) (lf 990899676537126980) (lf 942181) (lf 942181)) (node (lf 68726792364093) (lf 15838576696) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1826971) (lf 1135024764781297750) (lf 1826971) (lf 1826971)) (node (lf 1062970471896088716) (lf 131956428636256) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 66528037642281) (lf 9395404812) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195139) (lf 1044956066809086008) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221601413) (lf 3227975) (lf 13221601413) (lf 13221601413)) (node (lf 8633913991695749628042) (lf 8265123215508996046876) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 48934106488855) (lf 129749620613140) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175194345) (lf 107756703416340) (lf 16175194345) (lf 16175194345))) (node (node (lf 5301723147) (lf 3539321) (lf 5301723147) (lf 5301723147)) (node (lf 66524816023607) (lf 9150422824656682041388) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725987057693) (lf 14966997074) (lf 68725987057693) (lf 68725987057693)) (node (lf 66528440393833) (lf 8707854084876131860516) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1269787) (lf 927848737836482614) (lf 1269787) (lf 1269787)) (node (lf 1026937276495052932) (lf 9298167921729048674362) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925315) (lf 1044946171204460618) (lf 1925315) (lf 1925315)) (node (lf 1153060609204256988) (lf 129755526299716) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1581217) (lf 8264916043329066860560) (lf 1581217) (lf 1581217)) (node (lf 1974497) (lf 9298167939321234718810) (lf 1974497) (lf 1974497)) (node (lf 8255266891) (lf 765688906493804556) (lf 8255266891) (lf 8255266891)) (node (lf 3293453) (lf 1098989367538040892) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355901063) (lf 3408215) (lf 13355901063) (lf 13355901063)) (node (lf 95119165653132) (lf 1135001672419213352) (lf 95119165653132) (lf 95119165653132)) (node (lf 9076798002144061472918) (lf 909832139095752740) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577880243) (lf 1062964968028782612) (lf 16577880243) (lf 16577880243))) (node (node (lf 1224996691971768328) (lf 13087408144) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 138001260044443) (lf 8265069181109560524844) (lf 138001260044443) (lf 138001260044443)) (node (lf 139103322218709) (lf 1004418177570586674) (lf 139103322218709) (lf 139103322218709)) (node (lf 141303956283625) (lf 8560090982201348735014) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 8043618171440365453450) (lf 1135012667535654947) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 50033081278475) (lf 9150539929242110165056) (lf 50033081278475) (lf 50033081278475)) (node (lf 6778560549) (lf 1062970465587028060) (lf 6778560549) (lf 6778560549)) (node (lf 2056431) (lf 127557845188696) (lf 2056431) (lf 2056431))) (node (node (lf 88255274378863047984037892) (lf 774704900767809564) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 133605361361107) (lf 1062924286098661384) (lf 133605361361107) (lf 133605361361107)) (node (lf 13429788193594314408036) (lf 1044912086343680012) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359007) (lf 8707809066472044118084) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204357) (lf 3522863) (lf 9002984000946279481426) (lf 1204357)) (node (lf 31338833174565) (lf 9150404801462079504412) (lf 31338833174565) (lf 31338833174565)) (node (lf 51133264076821) (lf 1004423672578670604) (lf 51133264076821) (lf 51133264076821)) (node (lf 16980484269) (lf 11140382740) (lf 16980484269) (lf 16980484269))) (node (node (lf 13624500363) (lf 3162467) (lf 13624500363) (lf 13624500363)) (node (lf 63225878437907) (lf 13825065000) (lf 63225878437907) (lf 63225878437907)) (node (lf 1117015867454570708) (lf 1004411579695415334) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 16443662549) (lf 118758262374436) (lf 16443662549) (lf 16443662549))) (node (node (lf 1243008891726479364) (lf 1597480) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1581247) (lf 9150539919346505515054) (lf 1581247) (lf 1581247)) (node (lf 12987084341976450695256) (lf 120952655151164) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 16980598971) (lf 118759201898546) (lf 16980598971) (lf 16980598971))) (node (node (lf 221199) (lf 981897981551394894) (lf 221199) (lf 221199)) (node (lf 14832722061) (lf 131955623329876) (lf 14832722061) (lf 14832722061)) (node (lf 15638257831) (lf 107761266884616) (lf 15638257831) (lf 15638257831)) (node (lf 17249050873) (lf 120952453562424) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 2483101701) (lf 3473729) (lf 2483101701) (lf 2483101701)) (node (lf 102816082665643) (lf 116558702215196) (lf 102816082665643) (lf 102816082665643)) (node (lf 121510599237829) (lf 107764957872148) (lf 121510599237829) (lf 121510599237829)) (node (lf 16040943823) (lf 15570108436) (lf 16040943823) (lf 16040943823))) (node (node (lf 10537279629) (lf 3441009) (lf 10537279629) (lf 10537279629)) (node (lf 1499191) (lf 95669054717996) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675162) (lf 1564728) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 7986667575) (lf 9002893903664964468772) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429642899) (lf 981891932693938220) (lf 14429642899) (lf 14429642899)) (node (lf 680003) (lf 7822284280641524072506) (lf 680003) (lf 680003)) (node (lf 942187) (lf 1062957271447494724) (lf 942187) (lf 942187)) (node (lf 139105067245805) (lf 13556596796) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 8191210140627507527822) (lf 1117024662070427760) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12322848423038629232654) (lf 138554572243056) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 136905372803303) (lf 6272631652368769122316) (lf 136905372803303) (lf 136905372803303)) (node (lf 3285391) (lf 1099008059235991608) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1543577607) (lf 3195211) (lf 1543577607) (lf 1543577607)) (node (lf 59926403964965) (lf 9298275991627431346204) (lf 59926403964965) (lf 59926403964965)) (node (lf 103367511432038939215052822) (lf 860280998322323492) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17248952553) (lf 134148203708436) (lf 17248952553) (lf 17248952553))) (node (node (lf 11745239183) (lf 3391869) (lf 11745239183) (lf 11745239183)) (node (lf 1405189058262908968) (lf 7822284272944942678060) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 12839492374438441861148) (lf 14764728412) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 66528306077753) (lf 11140530214) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6107127827) (lf 12483584058) (lf 6107127827) (lf 6107127827)) (node (lf 12027664488512300269574) (lf 116561118134336) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1597603) (lf 1004421478253002834) (lf 1597603) (lf 1597603)) (node (lf 1056863) (lf 134153707094086) (lf 1056863) (lf 1056863))) (node (node (lf 15101075617) (lf 100065222246416) (lf 15101075617) (lf 15101075617)) (node (lf 131956429406352) (lf 122606687084582) (lf 131956429406352) (lf 131956429406352)) (node (lf 15906726091) (lf 107761535320076) (lf 15906726091) (lf 15906726091)) (node (lf 3490065) (lf 1098993765584617532) (lf 3490065) (lf 3490065)))) (node (node (node (lf 22541129293829) (lf 3359067) (lf 22541129293829) (lf 22541129293829)) (node (lf 1062944631225090188) (lf 864791188308672552) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 66526426882133) (lf 1004418176631062564) (lf 66526426882133) (lf 66526426882133)) (node (lf 2007157) (lf 1062968266563715092) (lf 2007157) (lf 2007157))) (node (node (lf 9731940489) (lf 89620666974236) (lf 9731940489) (lf 9731940489)) (node (lf 1126004372998013082) (lf 9150666019036560490540) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14832803997) (lf 107758515421240) (lf 14832803997) (lf 14832803997)) (node (lf 9445854497302812360920) (lf 7748515307749944885286) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 51131384569877) (lf 14228676692) (lf 51131384569877) (lf 51131384569877)) (node (lf 12175328519691862294538) (lf 8855419045659984740416) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 15638241445) (lf 630578715964833800) (lf 15638241445) (lf 15638241445)) (node (lf 2023647) (lf 129757136912476) (lf 2023647) (lf 2023647))) (node (node (lf 15369347237) (lf 10469310492) (lf 15369347237) (lf 15369347237)) (node (lf 8929188018558074372242) (lf 860277698176778252) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13429788193594314358828) (lf 1044912086343712780) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3195173) (lf 9003002007648207601732) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204359) (lf 3309875) (lf 8707854113463434182744) (lf 1204359)) (node (lf 57728185999399) (lf 8264979100320919928860) (lf 57728185999399) (lf 57728185999399)) (node (lf 64327672045637) (lf 1062972117002059788) (lf 64327672045637) (lf 64327672045637)) (node (lf 7584211047) (lf 990883183660941332) (lf 7584211047) (lf 7584211047))) (node (node (lf 15944059559941) (lf 3342691) (lf 15944059559941) (lf 15944059559941)) (node (lf 12550856883) (lf 15033172008) (lf 12550856883) (lf 12550856883)) (node (lf 51133398212635) (lf 990883183862710310) (lf 51133398212635) (lf 51133398212635)) (node (lf 16712114405) (lf 134151425392676) (lf 16712114405) (lf 16712114405))) (node (node (lf 10182981046450943836164) (lf 116561319460904) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1581121) (lf 105565330604086) (lf 1581121) (lf 1581121)) (node (lf 12987084341976450662432) (lf 909834883244310596) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 16846250171) (lf 491576) (lf 16846250171) (lf 16846250171))) (node (node (lf 1319067) (lf 981901280086278228) (lf 1319067) (lf 1319067)) (node (lf 1613965) (lf 123159664394326) (lf 1613965) (lf 1613965)) (node (lf 16577781927) (lf 127552476479496) (lf 16577781927) (lf 16577781927)) (node (lf 17249018097) (lf 990899676335603768) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4630618117) (lf 3178821) (lf 4630618117) (lf 4630618117)) (node (lf 129205167038635) (lf 131951865233436) (lf 129205167038635) (lf 129205167038635)) (node (lf 990910679573217476) (lf 122608834625556) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 16040714415) (lf 4026990612) (lf 16040714415) (lf 16040714415))) (node (node (lf 11610988677) (lf 3539313) (lf 11610988677) (lf 11610988677)) (node (lf 100617327796375) (lf 6863008545114027376684) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555817045) (lf 13154115652) (lf 53332555817045) (lf 53332555817045)) (node (lf 16712130743) (lf 8117477209723059650596) (lf 16712130743) (lf 16712130743))) (node (node (lf 14563860617) (lf 878301994572759086) (lf 14563860617) (lf 14563860617)) (node (lf 1728707) (lf 9150449853951027707962) (lf 1728707) (lf 1728707)) (node (lf 1990885) (lf 990900776048754758) (lf 1990885) (lf 1990885)) (node (lf 141304224719069) (lf 15570108476) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 4362346513) (lf 774698303698042896) (lf 4362346513) (lf 4362346513)) (node (lf 16040714443) (lf 9298113889528636407886) (lf 16040714443) (lf 16040714443)) (node (lf 131957033582820) (lf 7969732107153134878732) (lf 131957033582820) (lf 131957033582820)) (node (lf 3350935) (lf 909835981346619452) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4765048839) (lf 3342667) (lf 4765048839) (lf 4765048839)) (node (lf 33538124849165) (lf 864785690750451752) (lf 33538124849165) (lf 33538124849165)) (node (lf 135804250415303) (lf 90166329278500) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852679251) (lf 1044942872669356052) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892706439) (lf 3383707) (lf 13892706439) (lf 13892706439)) (node (lf 94902964506261946789871642) (lf 9150449846254446313516) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 123709890977949) (lf 15839256684) (lf 123709890977949) (lf 123709890977949)) (node (lf 113643749955258445950943320) (lf 115459861659686) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10537361547) (lf 981886984287633466) (lf 10537361547) (lf 10537361547)) (node (lf 127008023109831) (lf 131954281152576) (lf 127008023109831) (lf 127008023109831)) (node (lf 7852597349) (lf 1062964968028889170) (lf 7852597349) (lf 7852597349)) (node (lf 974959) (lf 129755928952906) (lf 974959) (lf 974959))) (node (node (lf 417827) (lf 9298023783451228373008) (lf 417827) (lf 417827)) (node (lf 63227623530515) (lf 9127583752) (lf 63227623530515) (lf 63227623530515)) (node (lf 16846250187) (lf 118756651761676) (lf 16846250187) (lf 16846250187)) (node (lf 3227925) (lf 1062977062656868412) (lf 3227925) (lf 3227925)))) (node (node (node (lf 79174032212100) (lf 3178845) (lf 79174032212100) (lf 79174032212100)) (node (lf 11142112669538808283150) (lf 1080963973643681832) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1549291054346977364) (lf 1044940127917113380) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 68727597867093) (lf 91270471270436) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1543675923) (lf 13087506460) (lf 1543675923) (lf 1543675923)) (node (lf 68723839311931) (lf 7896071250339426730030) (lf 68723839311931) (lf 68723839311931)) (node (lf 1826911) (lf 111057050353720) (lf 1826911) (lf 1826911)) (node (lf 1153058410315186392) (lf 11408998442) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 85837127663781805736280076) (lf 14631329882) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13893197963) (lf 9298239982621621616704) (lf 13893197963) (lf 13893197963)) (node (lf 16443547845) (lf 9126969352) (lf 16443547845) (lf 16443547845)) (node (lf 9445859000902036996286) (lf 134156257230956) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 56628540203047) (lf 1116978477548240924) (lf 56628540203047) (lf 56628540203047)) (node (lf 51133264076883) (lf 765688908842614796) (lf 51133264076883) (lf 51133264076883)) (node (lf 16980484331) (lf 7748542315054057996300) (lf 16980484331) (lf 16980484331)) (node (lf 3326245) (lf 8117477228414757322822) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 90119) (lf 3162411) (lf 8707809069770579001418) (lf 90119)) (node (lf 127005338427527) (lf 95667980976156) (lf 127005338427527) (lf 127005338427527)) (node (lf 64327672045651) (lf 882810539720867852) (lf 64327672045651) (lf 64327672045651)) (node (lf 132507057823917) (lf 9003001976861882023948) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5033517067) (lf 3375457) (lf 5033517067) (lf 5033517067)) (node (lf 131403384938639) (lf 1008908577555300392) (lf 131403384938639) (lf 131403384938639)) (node (lf 136904298930391) (lf 1099000915631702052) (lf 136904298930391) (lf 136904298930391)) (node (lf 13724936101522781798484) (lf 97867541135396) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12013723795) (lf 1134996726765027356) (lf 12013723795) (lf 12013723795)) (node (lf 68723839311917) (lf 117659421818926) (lf 68723839311917) (lf 68723839311917)) (node (lf 1843423) (lf 127550328922168) (lf 1843423) (lf 1843423)) (node (lf 8255332443) (lf 8117540263416377835562) (lf 8255332443) (lf 8255332443))) (node (node (lf 120957017759898) (lf 16644595832) (lf 120957017759898) (lf 120957017759898)) (node (lf 8634058124478159274122) (lf 123159127523406) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7047274567) (lf 7748371176069194350600) (lf 7047274567) (lf 7047274567)) (node (lf 8658067521) (lf 972875381952970802) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1597579) (lf 3359035) (lf 1597579) (lf 1597579)) (node (lf 57728185999369) (lf 7822284264148849655836) (lf 57728185999369) (lf 57728185999369)) (node (lf 102762974726248130400632852) (lf 91265840758804) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7449927759) (lf 491540) (lf 7449927759) (lf 7449927759))) (node (node (lf 86321394720907) (lf 3178861) (lf 86321394720907) (lf 86321394720907)) (node (lf 133602945163411) (lf 1117009263874179112) (lf 133602945163411) (lf 133602945163411)) (node (lf 138003542139091) (lf 12819185706) (lf 138003542139091) (lf 138003542139091)) (node (lf 16443547861) (lf 1044925280483213348) (lf 16443547861) (lf 16443547861))) (node (node (lf 3691175943) (lf 878304193461829676) (lf 3691175943) (lf 3691175943)) (node (lf 140750441922720) (lf 131953610063926) (lf 140750441922720) (lf 140750441922720)) (node (lf 9445746397716005191840) (lf 972885278027612228) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 68727329366109) (lf 14496235576) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1269911) (lf 981902379597906006) (lf 1269911) (lf 1269911)) (node (lf 14832672909) (lf 131956025983066) (lf 14832672909) (lf 14832672909)) (node (lf 62129454243881) (lf 8117513223126915891208) (lf 62129454243881) (lf 62129454243881)) (node (lf 9482761497348356702400) (lf 1062964968028782648) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 11074084997) (lf 3342661) (lf 11074084997) (lf 11074084997)) (node (lf 8633913991695816810658) (lf 8265096193911231774748) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1761367) (lf 122610042732564) (lf 1761367) (lf 1761367)) (node (lf 1657395039200723048) (lf 127550328602644) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1140973575) (lf 3424633) (lf 1140973575) (lf 1140973575)) (node (lf 1107989974220062870) (lf 7084387488397454164012) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 68725718605853) (lf 13556768842) (lf 68725718605853) (lf 68725718605853)) (node (lf 16577650871) (lf 8560262117887677497380) (lf 16577650871) (lf 16577650871))) (node (node (lf 14496743560) (lf 837769597188259894) (lf 14496743560) (lf 14496743560)) (node (lf 11953940565910645915652) (lf 136351925076026) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1892547) (lf 972888576562495562) (lf 1892547) (lf 1892547)) (node (lf 1153060609606975708) (lf 118760409858116) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12953329821) (lf 1008885487810969616) (lf 12953329821) (lf 12953329821)) (node (lf 1843407) (lf 8855419056655101018196) (lf 1843407) (lf 1843407)) (node (lf 8255283307) (lf 8117315066942334484492) (lf 8255283307) (lf 8255283307)) (node (lf 3326217) (lf 972888576092618812) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208351879) (lf 3227987) (lf 11208351879) (lf 11208351879)) (node (lf 130303739125925) (lf 981879282806915112) (lf 130303739125925) (lf 130303739125925)) (node (lf 9076798002144061571270) (lf 891817740586237988) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443662547) (lf 972892974139195412) (lf 16443662547) (lf 16443662547))) (node (node (lf 1224988445433233416) (lf 116561319460899) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 102816351084699) (lf 131952938975276) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832853149) (lf 122607492333618) (lf 14832853149) (lf 14832853149)) (node (lf 136905775554793) (lf 134151559610406) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12550627467) (lf 13087801408) (lf 12550627467) (lf 12550627467)) (node (lf 1035945575395639430) (lf 9298086860234290741312) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315693605) (lf 1004423677678944344) (lf 7315693605) (lf 7315693605)) (node (lf 2105567) (lf 129756465823826) (lf 2105567) (lf 2105567))) (node (node (lf 1351717) (lf 138548129792016) (lf 1351717) (lf 1351717)) (node (lf 102158438020455122562727954) (lf 1004418174752014344) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727060930667) (lf 76969840934924) (lf 68727060930667) (lf 68727060930667)) (node (lf 3473693) (lf 7969939303522319876164) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359023) (lf 8117540285406610391122) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 100066027552796) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 64327135158293) (lf 1004418175020449804) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980484325) (lf 972867685371379732) (lf 16980484325) (lf 16980484325))) (node (node (lf 11476787339) (lf 3490145) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664227982) (lf 954868679756480552) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15101272277) (lf 122606687027238) (lf 15101272277) (lf 15101272277)) (node (lf 16712114419) (lf 108862657576996) (lf 16712114419) (lf 16712114419))) (node (node (lf 14161436819) (lf 327715) (lf 14161436819) (lf 14161436819)) (node (lf 516155) (lf 136351119769646) (lf 516155) (lf 516155)) (node (lf 1843297) (lf 107758515421244) (lf 1843297) (lf 1843297)) (node (lf 16980599027) (lf 11945869362) (lf 16980599027) (lf 16980599027))) (node (node (lf 270359) (lf 954876383787122766) (lf 270359) (lf 270359)) (node (lf 1663117) (lf 117661971955796) (lf 1663117) (lf 1663117)) (node (lf 16040927463) (lf 8560036922513145774088) (lf 16040927463) (lf 16040927463)) (node (lf 8657969249) (lf 8707836078174203740210) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1089541) (lf 3375425) (lf 1089541) (lf 1089541)) (node (lf 58827831894059) (lf 9150449837458353291292) (lf 58827831894059) (lf 58827831894059)) (node (lf 121510330785989) (lf 1826836) (lf 121510330785989) (lf 121510330785989)) (node (lf 16175194343) (lf 14093533204) (lf 16175194343) (lf 16175194343))) (node (node (lf 11610988683) (lf 3342701) (lf 11610988683) (lf 11610988683)) (node (lf 1999026) (lf 1135043453861691432) (lf 1999026) (lf 1999026)) (node (lf 138003407855771) (lf 1062942977796333610) (lf 138003407855771) (lf 138003407855771)) (node (lf 8121147447) (lf 7969876235535350530084) (lf 8121147447) (lf 8121147447))) (node (node (lf 1499287) (lf 954870334929666092) (lf 1499287) (lf 1499287)) (node (lf 565315) (lf 9298113876334496874550) (lf 565315) (lf 565315)) (node (lf 827459) (lf 1044942878508122180) (lf 827459) (lf 827459)) (node (lf 114852675792889672658419804) (lf 16375513144) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1237135) (lf 1008926176385433690) (lf 1237135) (lf 1237135)) (node (lf 1695823) (lf 136354475212896) (lf 1695823) (lf 1695823)) (node (lf 13282196226605860044900) (lf 76969572204556) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3219847) (lf 1062970465587003448) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221798021) (lf 3260743) (lf 13221798021) (lf 13221798021)) (node (lf 1417261) (lf 9298140883638609985564) (lf 1417261) (lf 1417261)) (node (lf 103367511432038939215151174) (lf 129757338238996) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141303419347177) (lf 115454224334868) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5301723143) (lf 3187075) (lf 5301723143) (lf 5301723143)) (node (lf 66524279136297) (lf 9297996777246626889772) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718556701) (lf 14496292952) (lf 68725718556701) (lf 68725718556701)) (node (lf 66528440295481) (lf 9003001990056021557284) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 3959660571) (lf 954870335600754742) (lf 3959660571) (lf 3959660571)) (node (lf 1630279) (lf 9298239979323086733370) (lf 1630279) (lf 1630279)) (node (lf 1925283) (lf 1062960569982378058) (lf 1925283) (lf 1925283)) (node (lf 1056891) (lf 134153572876356) (lf 1056891) (lf 1056891))) (node (node (lf 1843361) (lf 9150359758868735950864) (lf 1843361) (lf 1843361)) (node (lf 1843345) (lf 9150666047623862812768) (lf 1843345) (lf 1843345)) (node (lf 7181262891) (lf 8117333081340843999244) (lf 7181262891) (lf 7181262891)) (node (lf 3326221) (lf 972892974139195452) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13356032135) (lf 3424599) (lf 13356032135) (lf 13356032135)) (node (lf 129753983303844) (lf 819750793317302312) (lf 129753983303844) (lf 129753983303844)) (node (lf 9076798001593970114710) (lf 1004413778584485924) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846315731) (lf 1098993765584617492) (lf 16846315731) (lf 16846315731))) (node (node (lf 79724190736521) (lf 954870333050617872) (lf 79724190736521) (lf 79724190736521)) (node (lf 855786745484361882) (lf 8265096202707324796972) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16980386013) (lf 1062972119552196658) (lf 16980386013) (lf 16980386013)) (node (lf 141303956283609) (lf 972868784883204134) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1286173) (lf 1135012667535679552) (lf 1286173) (lf 1286173)) (node (lf 12175328519692063694914) (lf 9298113881832055013440) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 15906709733) (lf 1099000919389798492) (lf 15906709733) (lf 15906709733)) (node (lf 2056415) (lf 129756868477016) (lf 2056415) (lf 2056415))) (node (node (lf 10773348921001831055364) (lf 819740897712603164) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 120410819158163) (lf 1099000913752653832) (lf 120410819158163) (lf 120410819158163)) (node (lf 13429734148749317144620) (lf 1062926485121597452) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3490079) (lf 9002956971651933814852) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335429) (lf 3162419) (lf 9003002015344788996178) (lf 1335429)) (node (lf 22542605918217) (lf 7084387479601361141788) (lf 22542605918217) (lf 22542605918217)) (node (lf 64327403610181) (lf 1044912086343999500) (lf 64327403610181) (lf 64327403610181)) (node (lf 9298240007368016167084) (lf 882796790993436692) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7453250302387237781643) (lf 3228003) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11289668611578869858322) (lf 14227767336) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1794139) (lf 1004413778718703654) (lf 1794139) (lf 1794139)) (node (lf 139104933028069) (lf 120957285662756) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10182981046450943836164) (lf 116553870016547) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1564859) (lf 9298113871936450363438) (lf 1564859) (lf 1564859)) (node (lf 12986944728738600517664) (lf 122610311200828) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 16846315739) (lf 120958225186866) (lf 16846315739) (lf 16846315739))) (node (node (lf 188431) (lf 1008919579315667022) (lf 188431) (lf 188431)) (node (lf 15906463885) (lf 136353669906516) (lf 15906463885) (lf 15906463885)) (node (lf 16040911047) (lf 115457848393736) (lf 16040911047) (lf 16040911047)) (node (lf 17249050865) (lf 127550328635448) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4630585349) (lf 3506497) (lf 4630585349) (lf 4630585349)) (node (lf 96218878664843) (lf 117658213859356) (lf 96218878664843) (lf 96218878664843)) (node (lf 134705007239381) (lf 107758515421204) (lf 134705007239381) (lf 134705007239381)) (node (lf 16040943791) (lf 15838576660) (lf 16040943791) (lf 16040943791))) (node (node (lf 11611021453) (lf 3457393) (lf 11611021453) (lf 11611021453)) (node (lf 31339772796967) (lf 7822203208151649861676) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029609626) (lf 1826872) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16712130803) (lf 7969885242734605287460) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282159239) (lf 1008900885470511148) (lf 12282159239) (lf 12282159239)) (node (lf 1614019) (lf 7896071256936496496698) (lf 1614019) (lf 1614019)) (node (lf 106994141370981130044981282) (lf 1098986074036666436) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139105067245789) (lf 14093533244) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 2214830097) (lf 702640709391581200) (lf 2214830097) (lf 2214830097)) (node (lf 12322920488879339945998) (lf 138555109113976) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 136905372803301) (lf 90169349013516) (lf 136905372803301) (lf 136905372803301)) (node (lf 3293443) (lf 945863679390810172) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617319431) (lf 3244363) (lf 2617319431) (lf 2617319431)) (node (lf 33538124898317) (lf 783720896249823272) (lf 33538124898317) (lf 33538124898317)) (node (lf 119311441748167) (lf 12819136548) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153054011731837160) (lf 945863679390810132) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 11745222795) (lf 3416479) (lf 11745222795) (lf 11745222795)) (node (lf 1405189058732695592) (lf 7896071249239915102252) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 123709890978005) (lf 14967079004) (lf 123709890978005) (lf 123709890978005)) (node (lf 66528305946681) (lf 11140562982) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 6107127819) (lf 13087752250) (lf 6107127819) (lf 6107127819)) (node (lf 12027736546106338197510) (lf 117660629778496) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8929278100447367282850) (lf 990907373118521426) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1007735) (lf 115462277578826) (lf 1007735) (lf 1007735))) (node (node (lf 303139) (lf 102264245534736) (lf 303139) (lf 303139)) (node (lf 1728595) (lf 74773166194696) (lf 1728595) (lf 1728595)) (node (lf 15906726059) (lf 108861046964236) (lf 15906726059) (lf 15906726059)) (node (lf 3522833) (lf 990910671452045372) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1188972292462395396) (lf 3391835) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 129753983254668) (lf 12214255656) (lf 129753983254668) (lf 129753983254668)) (node (lf 66526963769431) (lf 972867685841567780) (lf 66526963769431) (lf 66526963769431)) (node (lf 68727597867123) (lf 1098997064119549972) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10805715081) (lf 819744752848519196) (lf 10805715081) (lf 10805715081)) (node (lf 9224227823600260169882) (lf 100067235512366) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103053717661) (lf 122608700391480) (lf 139103053717661) (lf 139103053717661)) (node (lf 1153058410315284712) (lf 9002893904764476096550) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 51131384569869) (lf 14362001443) (lf 51131384569869) (lf 51131384569869)) (node (lf 99740291233317385788735498) (lf 9298140903429819285568) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16443613413) (lf 6051162634893771505672) (lf 16443613413) (lf 16443613413)) (node (lf 2023615) (lf 134155183489116) (lf 2023615) (lf 2023615))) (node (node (lf 1026915284114751620) (lf 954848888546983964) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8929206032956583854226) (lf 1004392886252634124) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104396091627) (lf 7969876222341210996748) (lf 139104396091627) (lf 139104396091627)) (node (lf 3227941) (lf 8707908145663846449220) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335431) (lf 3326259) (lf 9003056061838852423768) (lf 1335431)) (node (lf 57727112241161) (lf 8855274910680699322396) (lf 57727112241161) (lf 57727112241161)) (node (lf 51132995510293) (lf 1099000914021089292) (lf 51132995510293) (lf 51132995510293)) (node (lf 7584211023) (lf 1098969576328445972) (lf 7584211023) (lf 7584211023))) (node (node (lf 24740957921293) (lf 3178857) (lf 24740957921293) (lf 24740957921293)) (node (lf 12282388627) (lf 16107044904) (lf 12282388627) (lf 12282388627)) (node (lf 104575551798932480008470554) (lf 1004423674323501094) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16712114389) (lf 7305712384087305895972) (lf 16712114389) (lf 16712114389))) (node (node (lf 1243039678521843716) (lf 123156241842216) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 96718788228421268288241696) (lf 7822284278442500816950) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15101305049) (lf 945863686705791044) (lf 15101305049) (lf 15101305049)) (node (lf 16846119099) (lf 13153894456) (lf 16846119099) (lf 16846119099))) (node (node (lf 1319063) (lf 1008922877850550356) (lf 1319063) (lf 1319063)) (node (lf 1941725) (lf 131955757547606) (lf 1941725) (lf 1941725)) (node (lf 15503777959) (lf 129751499767816) (lf 15503777959) (lf 15503777959)) (node (lf 17249018081) (lf 1098986069003108408) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 2483200005) (lf 3195205) (lf 2483200005) (lf 2483200005)) (node (lf 129204227498123) (lf 136349911810076) (lf 129204227498123) (lf 129204227498123)) (node (lf 1098999269854716114) (lf 111057050353684) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1974385) (lf 107756703383572) (lf 1974385) (lf 1974385))) (node (node (lf 11611119757) (lf 3178869) (lf 11611119757) (lf 11611119757)) (node (lf 135801968418983) (lf 7084369473998944649260) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057755) (lf 14966882372) (lf 68725987057755) (lf 68725987057755)) (node (lf 16577880279) (lf 7969939285930133831716) (lf 16577880279) (lf 16577880279))) (node (node (lf 14563942537) (lf 11678277678) (lf 14563942537) (lf 14563942537)) (node (lf 1613893) (lf 9298023806540972556346) (lf 1613893) (lf 1613893)) (node (lf 1876163) (lf 1044943972181205062) (lf 1876163) (lf 1876163)) (node (lf 141304224653533) (lf 15838576700) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 6509830161) (lf 819734300642836496) (lf 6509830161) (lf 6509830161)) (node (lf 13893197967) (lf 8265105228598277226574) (lf 13893197967) (lf 13893197967)) (node (lf 136355080093924) (lf 8117306059743079727116) (lf 136355080093924) (lf 136355080093924)) (node (lf 3178761) (lf 972886377069330492) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9597689991) (lf 3359055) (lf 9597689991) (lf 9597689991)) (node (lf 59927477723173) (lf 11543085096) (lf 59927477723173) (lf 59927477723173)) (node (lf 119311441649815) (lf 122606552809508) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852679219) (lf 1062957271447273492) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892968591) (lf 3408255) (lf 13892968591) (lf 13892968591)) (node (lf 94905178124558541550665770) (lf 9298023798844391161900) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14832853205) (lf 15838576735) (lf 14832853205) (lf 14832853205)) (node (lf 113643749955258445950812216) (lf 118758396592166) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12550643867) (lf 1080966176089964602) (lf 12550643867) (lf 12550643867)) (node (lf 127007486173319) (lf 136352327729216) (lf 127007486173319) (lf 127007486173319)) (node (lf 7047258181) (lf 1062972121699680338) (lf 7047258181) (lf 7047258181)) (node (lf 115457138689183988937637950) (lf 134153975529546) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1351843) (lf 116557896908816) (lf 1351843) (lf 1351843)) (node (lf 50033618214931) (lf 1004400582565707784) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846250155) (lf 120955675049996) (lf 16846250155) (lf 16846250155)) (node (lf 3277077) (lf 1099005860212703292) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1138699) (lf 3244381) (lf 1138699) (lf 1138699)) (node (lf 11142328850567594852366) (lf 1135007169977434152) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1549304248486510676) (lf 1044925280483532836) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 68727329300565) (lf 6567788577942053109796) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 3422724115) (lf 954852741669879836) (lf 3422724115) (lf 3422724115)) (node (lf 33539064438813) (lf 8855301942174068244526) (lf 33539064438813) (lf 33539064438813)) (node (lf 794719) (lf 115455096930360) (lf 794719) (lf 794719)) (node (lf 1153058410180968664) (lf 107763548586026) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 121506572230797) (lf 15033983072) (lf 121506572230797) (lf 121506572230797)) (node (lf 15772377291) (lf 9298276011418640646208) (lf 15772377291) (lf 15772377291)) (node (lf 16443547813) (lf 882780298318872584) (lf 16443547813) (lf 16443547813)) (node (lf 2105473) (lf 945853783786061874) (lf 2105473) (lf 2105473))) (node (node (lf 56628540137479) (lf 1134992876326158364) (lf 56628540137479) (lf 56628540137479)) (node (lf 48933972369477) (lf 12818939916) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104127639725) (lf 8117477196528920117260) (lf 139104127639725) (lf 139104127639725)) (node (lf 3162407) (lf 8117540278809540624454) (lf 3162407) (lf 3162407)))))))
set_option maxRecDepth 524288 in
private def p30753 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x399c2118fe687eb0cf41fa4e179c2e38642118ef49c2f103c2058e16a29f0c148a6c4cb2265452e0ef8047224214e40fb514983be165486980110421451e0a7817aa28b103c7f44feb8846103c7f5514382d2034c0da418f8f16140c89f83d910ea21dc46e88d7110e21b4358818f08a545062b785be8fd720ec3f55133838244ca89fc1590e1a0f64250513d8396050285bc71505e105e685b81788a3b13fc28e434d80920d32777c50b0a0e125270dc5950b7d371670d8eef02e2371289dc62f0c5a155a80bc319025e0b025bac88b118f23244634b7189fe06ec265851896d72dac5b883d916e916ee2ca85ba9b4b16046d24ff59cf23fd42069016a2731d8c3b58742a26f0cbc020811b1b520d1a1fac67307e92b3619e8337088128165668a2f14420be45024fd582ba02ac0c14ef98f2e182c3a24ef78a161f4c89086c308d9387e70f8ef9081a3bda7ddcc511ac6103469c4e559caa3f542068fbaa26b3d3c71c840d1ed10fd608783f4a26713fc3c98519215e0c8224fc15107b2127a88cc33b0bc2155a566d11915ba0bec5665131809609ac0fb4dc79c3a371c0b88ef0a25f151c010821085e70c5c179489d833a069c0a0480d8b96020c29b8231113a20b4406512d834a06cc0a0512ba23644a60e181a7030d449e88e9120a24b0aa401682412247059c17a512180c6084288fc5090a160fc288ec59d0b321df214cc1dd0531446e0e18140a2330bfc1828b3ca22f098c6db4ec18e2a0bca708cec11c1a10147084ec1883e1034760418d8f2e063288ac33d07e9444e03b88a30f8b22143e2511183960522887c12f058d443619c859306c9417e0f0859504190c9e18a81cd064d203e82f880ea21703241405109838a13e488242f5862e0bd2883c3170e2a0bd2882c15f0311440e2f0809504950a3e18d828ea2030c540e38324a1ff37246e982591bc543f62af85b2a1f70a2c87cc63b0c6e155a23fc44908fd0d0e1978342a1ef076c0418232a1d3096c87450f58abe0d1a879c76b0ec21bf2878c7830e6143be098846aa09f0ccc2e7904f21d543b601e8348a1d7076c0438232869315941a450e98aca172c19781db010600f41198807069121164428844a1cf06740d38148a14f41cc08d47e1910a1f8281ac32f02e641f48538da9908e1f8e41687e29b4b013c0fb48099b4e36a42058da49003150c2a287208fa7167c81a46b188f214620a6c1bf0f1e13fc310831301920b64443888d11ba22e43f6880f11b61f4c45b90e3050203a407586450c8e08ac2c48057010600c42e5855b0466202c4048885118a1edc44b8801001e14dc10081230d62066c3af814d0e020bd2872c7a503aa0ca2871c6210626032413f50e18f360ca286fc6210bd6191286ec787063d436e27f878f0a35436619785650689414e2b19052902f42e43ca877c8297233c40b4147828e067c0a550d7821e0fe286ac7c1107d434e2ba81f6a15b0c3485650d1806e0d12867c02d20760a9c16250cd8aea432e13290c9809607da863c82f218b237440750c391121f9646b87e4a18304c40a450bf8f1e13fc30f83b9217b191c85dd05f10bd42e6388870f0aad07de0ef81f6841f0784107503583c240d2195c3150f420caa85bc19501d142d63108646a16718840fd8280a16313fc0e090ad0a3642be41b888f9122223a856c1c1064542ae386815905c142a618b871d031b18b43be418b831606740c650938a6e424c2f950a7884603fc08e50a58ac207ba851c58d00ba0d62850c7f50f8323443e0509f81ea01f237fc7150ef91bee37f87630df5427645487f6a137075c11281eea1331c9c2f950978f5620f284ac53f0a720d92849c8a7119e2252842c1d700764212848c5c90bdd423e0e681448fbf070c0a247b590861ed43ef811ca11b0d14845c5f321132104454c8c5115142063948686900f420440350878f6a2304343508584c207c2841c6c702760b12429c8532103233c41e507f90a6233c3f9507d8ad201042118348a0f7103c080811ca0f315ac0f850778d8e04ec23550758376066c28c87ed11ba221a839c7f920e322c43ef506f8dce1bb43be506d8342067c1478773058d41ae319828ea0d3023406045f58dd61bcc3be45f18bea14ac2f850678b9217ca82cc817119e22fa3ffc5b320b21ffa832c31b05191d36286863d07891d2e3a587610e99418e036802c900704bc0a047bd8f7a200a428c88510a141268248806a0c31d7c32388db20bf2374459505d917e212646788528f571eac424505b90924166467889ea0af233c403505590962152829c7290be5414609881b490d31ed443448a18b0e0d5a3d7c7af1141206e3da881a90971ebc425504f86e61ee4405504d8be6412e4299049919e229a42dc7830c8d0a2618d82888f731ee442d5047919e1ffa822c3370699410e4628808a08316242d9503f81da40f6446813991721f4a09ac135027200b281dc137026600b281cc12d025600b2194c315065140de06480eaa06b01bc1084321861a0c82819cdc904c23c0a818cdb71d3640be12d8e82a05b09846f246818aba1b54340502b834206a40c45029883a10147d441ed83ae07b26d5c3ff082239a26bbc32f08320d0a6bacd771aea00c401a8daa9aeb35dc6bd803b1ae935de0198039007e35da813c26304b23722812c25904be3a0a811c1c1063d) (ReplayFast.packedGroup 6 0x427c04185cb0cbe03fc2f788a720ae052c3f8823105321acc3148896a387072c07c51c1825e0b128c9c61f232546fe06491bd8642468407451bb846a41923f3c17d0fce03a20a4c1a1029146e6031820ea36f165410751b5a3420c828d9c161096d46c61f484b0a35f187c1db51ad82a2131c38184a2a3570de425b51a98ace098484291a7a13a17ca8cec1bb2339461e0e18184a06b1c1481a8621045a22cc8628827230e09fa3a9c3790c9305ac38f84b68c8719243a98642a34b06e48d1c791064146863ea8836a33f1e4c19046a18c1e1a843a1519da262430c0be519b911e204a8ccc0d522f1465e3c98321232b42bc28d519381960eda8c8c5710b7d463e45b8646a31b456c1a0518ba2b61a2245ec8391179462645d851ca30f06541715185a21e01f28c1c1510e0646061ec84a0a2ff187c323517d8a3622ee44788baa2f7217c3e851798c6641928bbc63d20c945d60e79173891e149a8b8c62b050145be20091348faf03ac3eb86468fcf04e43f3516d8aea386a8b5c8691085457638184a0829306bc0a451439182222289fd131224f40f40755125843e3a6288bc8450fdd43a67968efb1e3e43a46e8510f80be01840da503fa07e44c244cc19b1131442e07486450faf1f5c45e50fb8ad2457287ac0ad0059437e06580eaa1bb1e142668518a1a3102c71450cf8c660a2a858c82b1125429611582e2a13f1cc42b18732829b0c5c0a6480d83ca4492143c31b050d076e0ed880ca1330c64867507589fe41d2846c32f21190a360f0828c831f1ab40c750798632443a836c31b21f5413e0f091269def078477b449f8a02127a358c78b0d6140d63c190dea047158c84c4d77861a42c2472c5092285238e280913e91c300dc87a418d8e22063246fc087209d237612f911691af0c4c88548d5861a43721a4c32f0691234619790d0919f010481a48c9834641b2450c3311141231601f90789173075c8524891808a427a14bc1dd052d07a60eb81e886470c34191427f862609fa119c1db046508c60ed823086ef0ccc1bb4885837a40da28dc4ff0a350d4e198835286b30cc41ac42bb86220aea100c1d904010a06189828084fb0c4c13e437386660dca16fc30f05bd07be0eb81ee83d7075c0f541f183ae07c214dc1dd053521e61869022863f0c3418f4345865e0d1241dc0411aed0d06197834087cb0cd41f2435586620d521abc33106ad0d6e198835a87c30cd41f043e3866a0f8a251c50109450ede28283b68fdb20ec3f64839907620e2415c83b1055205641d88148faf20ec3eb419b9122066a3f4c8910fd1218e4488862905b224443c47d591221f52007c82d001d1ff641687fc8f9f20b43e747c7905a1f1a40fc82d103d1ede44287b68f9b22143e648b7917222da430c8b910c1204645c881090d72324435486f919221ba460c8d711a921de46b88769053235c414489791ba225a3ddc8dd0f7521d646e887490bf237442f482791ba209a458c8b111812206458888090e722c443948259162209243fc8c510fd215e46288568f9323143e4487191a221c2411c8d110451fc646787f08f53233c3d44865919e21923afc8e10ebd236e472875e9137237c3af489991c61d7a44bc8db0ebd14de44c8536912b225c29b47f1912a14da3f7c89b0a6d066e3f7819a8fdb1fc40cd47bb8fda066a007c7bb001d1ede3db800e8f671ecc00747b18f62003a3d6c7ad001d1ea63d4800e85cb0c3c17242dd861e0b72170c30f05c10b8e18782e289431404250444f8a06113a229c50308a51146281845088ab140c22a43b58a0a0ed21dcc50507710dc6199837086eb0ccc1ba436f86660dba1f3c33507cd146627f85188a2b13fc28a451789fe145a6d5c4191b55399e0e08e66a16f0c5c85b434d866e0d32890c1e1224143be28590eea233078c88c4ec1862e3b02884c0b5221144c60df90daa15b1e4c85650eb8b9e43aa86bc67321ad41f6197907ca10b159c842509580ca4252855c30f2155428e19890a2a0d70c6c835428b86360a2a148c31b05210f1628683c4848b078c122424983c60922123c1e3048d12c628484b0870f0cec1c342c386320b0a163c319058d0b2618c82c887e30cf41f842f7862e0bda178c31705e10bbe18b82ee84230784108420d83c20832109c1e10425092e0f1824a87f30cf41fc43f3867a0fca105c1e104150d9e19c836688df142c237446d8a1611b2235c50b08d50b0618c82c0858b0c6416242a983ca0aa2126c1e304990d9619c836486c30ce41b0436386720d8a1fbc33d07ed119e285846688d3142c2344325862a0c92293c5070a4d12e628484b8896b142425a44b38a1212ca25bc509096d0da619c8368a25f15ec898511f867a447a881c1e3220515562aa912ea2d3071c87050778a1641da841c31921050a3610582110b320a328b3c041068d459608e91639b520d1a402c8c9100920864648820a2c318cc32b515f82be060a8aec685068e456e42288c29c3f03fc89b4e179c2e387a8acc1c70651455e3f088c28c0717dc3018556850f1df414381b486d301bc2cf8368a2ab079438a870f0551454e06d80d700590d1e1978346a2a3006429f81f69fcf151c010820e9deb0c6435e812f0589399e27f87930a3138667198f3b02e2377a200ce190802106c20b8e569cb30bec8a64e199c32103c2058e589c33)) (q (ReplayFast.packedGroup 6 0x9440f487fb0fc2046c1fd8409080634ac692874126914d2e1a390890bdd428602b821721414d2637886a8a3ab30ac65a8cbb25da47549a3c40d19914756644804323a9358607d8d60a68b211483e5081881e197484051d5842a47529a1c6d50d094d062068346a67f0c5c18d85d726294cf613081eca047172c811533b810a12641ba5339a13a17ba98fd31f0ff54cde11288b8a66b02141b953238b0e16c2644d32319114cce3339114a66315c421c9044a65f040408d51d3a3a60d12996c54b04994cae37885b89ac3040418b831925da0aa43348d60a65309dc13685d704994bd697a81ec90a321443f75327802207da984c31706320c6c123930904894c9613392e2a6474b04990c1b10346050298fc7c5262d34be69785610abe3182697cd2f0ada31f298ec2cb16594c6e2bb87410d514c662118e1ea59f010c0f787f50f5e4b3a98bc05900ed4c56046824ca627178404a824ca62300d445c530f8b9e0dca97cc55d25f11eb642587aca5f3197c97c530d8ee206ac215843509694c2e18c831b0427167c0378212a613150c00d8212a60f159c0f8909d20cd4c162b6804325ed4bc604292f0a3df47bc0f853038b0e0d4a980c45725ff01941b352fd810e173c1ba52fb810a029297cc6d308361a1297bc1f125eb1fec979c84506894bc63fd87cd01494bbe33386a8a5db0c5c18c92eb821e19cc15452e9862e0c6c96a52e7809e160482252e5809e4112971c317063647aa970c65f01fe4b8416692daa5bb197c07f92dd25c30a6440e92df8fc2046a96ec2cf25b7046c8ab868496370b6c58d8a8b05962cfa96cd21701494b5e3e487f6a5ab023412252d38b0e01641ac52d1807e046c83981eea59f161c87e52cd88ae4b2e2c98366a593198408283e4a58f15f421c834ca58b15f41a652c38ae60d32960c31906364afe031820aa57b188432252bb861e1c1444b52b98f2246f60de91bca56f010c1a091d103d94ad60f181e105154ace3d18326a41b19c490647338e0a1cca91cc02d22a648e20f4c03f03d14ac60e781310a4e1d8c23652af8f524ab63ec811a8c57034431541c58ec61dcc32b4189816a07140c452ab839a0c92954c035044215ac850c077214207ba831c1b524f2418a953c16b0e3e12d2952c7950d321be2928c78524a14a663cf9298a54705740ad92a180f601e401651a1a3420c8a170c14f0e0a0b8294fc4ef0f3218543a4529d8d8a0b2294dc785097e146a94cc1c90a4d47ce3cf84eb0a4d0cae0df91f283a307441955297899a2aa294ac2211d314a4e2b68346a5233cb474d82231ef14a3e6c88f2b044a3a22946d03b005a0a7c162528ba0720502944c4c7098a2f2a943cdd104c23a22942c1d1064945fe2d6917ea5074a0c23b8ba9097e2eda941ca37099a2e8a940ce951ede09846ee527f827611ba93ec6ad0dbd49ee0ad8182a4f3043408481b4a4ef0744194527583a2482a939c31702be06d2938c15f05e949be2479044a4db094c62b526b9d16374c1298efc905320a44185269811a499a917d22f0689499e2eb8248a33f07048cf51df89ca477a2e1c1bd21c61e44862882f064517062e085390b8549968fb9263a07a03a2930c0db04060a3a92fc045018149761f4846aa4b7015c10052598c7a492292bc289035e0b22878c4c921e1495609982c090c321844465105817e44128a1c13b08d943c687891432261494e098846ca4a314648a18730a49f0fe4221524da2a60a3a925c33d067612ca924c0df051d491e0af8186a1eb13d40d3812d0256461c8ed90f4a48b221c28d5243870205a425b524182ca06d28bdd17b01d548fe242846ca47b137c3a9523b89b245ca91cc23720c948de1c584b8a46b0fa483b52338b3e01bc1b3415382a60b82918c23522ef037c8bb47b78f6e202a917c5b3245b1ebc41f522b8e3a08f417a520f862e483a914d1430a31489e2cd8366a3571c4c8d552258fca05f2911c12f028948860e09196a43f21dc444521da34242b23f4c32102fa1fa441b51f3819603a28f7d1d1068d206e8f98235065206740d091ee8f67206c3d942e3829e0b8a90dc15b02ba00b2171c30305c543860e890e0a41318840648887111a431409c88b721c6482407452198ec61dac3a452178f9e22ba90ac7990e2a1d22909c78705fa46f2908c6bf0ef918ae31583b6a41f1c64179920d8cda1df20e3c1c724171e8c194520984b61912903c837111e1472902c7b90fdd480e01e80a4a403177c12651ff8e3a0bd28fec71309b61d22885c0c90c42442a8fdc3090f0e0c828fcc1b723ee05ee181817aa3ef13343c2851aa3eb1e6c19351f3846a1d843b282f5035246ea8f8c88d116e04e444390c50192188485a88d7043e03aa8f7d1bb23db1db417a42e38e0a0b8a8f5c5d7048d47a62be9044a0a3142c82851e78f0e0c8439991e5918220c28f1c5a322c1478624490c0a3bf1c4c8eec161235546268c48644a3b702ec0c251cd813e47328ecc289051e18dc12551b18e2646c28ebc56d008647561a091d383de47463fe8846a39f40f428e51cd819208b407490e30fa343143e851cb835e05028e4c1cf0a4d471e81d82c6a38b1334359519d8e3e12e2359c1bb013e44c48ce888d032a04e407446298c0e155a0bdc705029e0c3c2668785037613fc4438889104e1f9446082e305c205ec0be87330e62) (ReplayFast.packedGroup 6 0x6940d687750a12168c2178c9f0762325c1c88bf9030a05cc51a8a37147628e423b84bf093a290434c86f4885f322c23887670a161dd42d1881d0dea2fbc5cb8ba1085e112464c481d8afa10ec82243b199162f5428581a5035a327c1d88ca50afa20749a98bf9030a32640b98449146d0ec623887670eea168c33a86d30dea0ec240ec391192e142c28483a70afa327c9a9881d19312fbe65286d319352f9e11a9106903b112424c8b9a8f830fec40e935d17ce00fc2b087c1081a340411191d28f830fec40e935d17ce00fc2b087c10a0e142c69184031a5233dc11181ef17de1fd43d78561076616ca40ec7c1197e2f9c01f85610f820fec285850908463eec652833d21ae0fcc88f8cf101f600742a28659103a0a6415a821097df1b2c24a481da5e620725f3c7c117de2f9c1fd81b30a161dd42848c95192631946914c9587f606cc28587750a12108c7dd8ca518cb0cf486b911f225a0b142a2912097cf2fbc1fd8779036606b43ba935d18ea32640ef857f17ce44b25f7c7c1081a103c6328c931a7244b42bf81df07ae1de40d981ad0eea2f9e0238063055607dc16281110aaa48e410547c18f820fec29e911f0afa0e6469d47c187f60d341fd8c8b0a16142464a8cfb074e330c1fd87c117ce103c9c98bee8f8335d41fd87c118ea103c9c98c868f83158411293170f821fd484d4cfb99f60fec9c98d3b9a7635bc2078d589a7710842048d6299f70fec2858509198711341f94c9587f64b92645c50b0a1a330c1b48c8a991f10b49ae4c0b8202100c08d4685881e1a1244cc1750e564e3a3edc7c10fb5161601f811a876706cc0d28145076644b2288c22303dd0ece2c293710b0e4dfc69d8511076622640808589191e14a42d1811b20e21f8442188c3192a4e6467d84391815325629485332685302e3b38775258a3bba1d9c5870b120fec206840f07664b149cc4899981600fc44c4c0b805e16242c3937f192a018c61780390082302c1d98da5245b02dc03e4cfb868e0eca2c2c1b30eea0b142c385890b0a44b49bf91211929323e285850d19f60da464751cf844a4c42605c50b0a1a302a44cc50b0a1a226287ec08d049140fe02191d29a371eac8514c6b837e40fa629c43126b930f691690fc8b5f16bc41f4c298bae092a44cc5890b0e314c1b48c6a8a2707043c98323215e399a288c50b0a1a16242c38c2906d230f224eca3f09822eba24dc50b0a1210ac9c1444d802a4112225c0cb037e473c075400d89320ccc99d88590f7221a43f7800d07cd0ece285850d0b12161c64983691a350ec6283850b09fa14242868b8b175e2ea45d083b30762144c288849d093611342258898a733142c2868ca506d2350a9cbc03d014a1f3c4238344a72b175c30b53938afa0d348965391844622e2603c499180d16be3d785aea71f19749b7907aa71b126451c538b96ea1b8a9c4c8530691000e2e4886710d2215c421837500060d229c3c53b04954e162b28340a7070fcc88f80150a7a41129c0c43326b94dfe285850d26b1421e8438842a6fb03fc08d4eef8dee3bba9bdc0a50f9641c408f502384b6408a9bcc54b07f14dde2b29136a6eb141c2848a49179213045e553738a1214343dac0950bc20e1a19ac03902020cd420687b521d914be020852e819f006c06040cd819a033c3d453718a1614249ad536fa2ae1a1a8f7d1ef108d4db630483d4a6d706ec9b0851aa6d3182432b487188fa21c441f53678f22187c0de9365a31e0c8a9b1c78f22624d8645d8646a6bf1f243d8518fa31e20d29aec667223d4d6e19e90d69817302c1b48bf8a6b301941b153579492291625f8a44a6ab1c7c0b582f4a69717242b2934a8d6313fc264867d0d622dd436f535388660d329a8c79d0df91bfe3cb86fea69f157c36d821d0b654d3693c842d22294d2613088c4a68b14d41f3533f82e241ea980c71309614bde1248543041d4b2e042927ea527161c02c8356a4ff17241b95081a10205c446187e120f543de2e5825b21ed496e2c4925aa427161c2d951ef8fc6046a853d0a7210947563b58763209b1a8c3a24d618d8e49fa69bc0850b9241341b94d338476059c1774d2f80864a4a695c78d063e233436f4d25a3f61eec4174d1fa34e07ba3f4c1b90fd1301e0828c0699e715b402181f0983315b402191ee980f19841f34bfb9972315c6798c07008615b497b824f04a2097c5fd92e3183133ce62b8cf319750a6e005829a99e7010c2b68cf30ff62114686c56d00860d12679c1f1049e09449748ca69957172c2f948cd90722332640c8b1115531f63c686df119a20e41914c718f1a0c8a567c309159d31b629d8c678a961aa2630c49907cd31560de92128f7b1ef442343e58b264c020f4c1e907ca315a610c7a90fb122b69a288ad0be50f9662a8c2107ca4bb465d8c2b199232e48409345118531561558ce09843308466e4c3584ca4ba2610d12f17fd2fd60208423020214be08d9071108641f21f2c3e50ad232ea1f2c1e925da0c5c18c8c3519c219a415482ab01f631c4610840d0082157c2b2852d0a5e32240ec8317063219a4154801d055631f45fa8c81267e315408d87d910ca0f94223839718da021c3d4805d2596319a61acc61055634da0f4d2ed1912079c8ea85591a5e15b42b58567180e347c69b8d330cd24cfc6798d0d186a32ac10a803f1ac2))) (q (q (ReplayFast.packedGroup 6 0x1dcc09d93f51ac20ce487c81e103ca0b229fac6370c761dcc19e893921f2078416453f3925624a42ab53f18b1e16f29f7c1cf22e54fae9f58146a69b168c9a653d5837e147246ac1b90612235446693d499ef33dc23753ed858a0b0c09b820ea7d704c424a53e98ba2185a9f3c15f27cb0a7417953e389ea062a9f0c1e103ca0b0a9efc5db21f91b865ba86e091a74aec382830311a61cc29eec50323061c0c44dc87711354f6e2c785b88c6b18e431a53d989221be21f5c48507d54f5e15282f2a7ab1e0433e86de9cdb4f3c2ab4e5f9cda0ffc72f53d395c62ba423a8ae09a530fb469453d189f60eb29e7c33d0672119a49cc1e5067a19cc2ab4937926e24e42ab534d859a4d329e6c2a123814f2e386815909411d460f181e126891b9609a846c87d70fac87746e18dca1d4437053c982c20fda9e3c67d0e6148fe098923ea78b04c4242925ca787023c12444b98972069c23742df8e0a0b7a914d2290e654d7e9af80a4a7831e2c28e53bf853a420a9dec4cb0a2d114e0948452a7771e142648518a773067425a53b78ee61d9437b4e67899a0c247335195853a3b0243cc793232a21e29dac78f0a394ece3c78514a763123c2768526a75f0b9c0da538d8d4e4e329d6c10b03691c963928896a757150429f928aa75316341ad53a782d6058c1fb53a582760b1a9d1c4870df94e8602181eea2e713ac8b952f580864bd29cfc1b9061223529cec87710614e6e93c83f6a73313d48c3507fa0fe0dd29c9c42318314e3e0358210a71b0d2c2c1538b80c211ba9c1c6750b054e06037820e863f0c7c46686e288bf01b422f8366819f004406747bd8f7a4a529b9d0890691481e0e09206a6bb12249294d838066360a07cc1af01f1399e73390af10f1481e3c9920710f14d5e01180c0a6a713cc3a1534fa71614729a6c6af0dc54436032910ca1ab4354468534982be0bca9a2c0d505114d0e52e8a6d05fa296a9a0ca9306022a0299fc3c119ed4cf601e85c9211947ce07f87c0a09b1db43b2904ca14f00ec8534c8f991e4d32246c48d23e548e695a923883b7096c0ed50998aa24262846c56521194c462ae9342991712f464548998812226297cc04126814bce01e83448d631e0435850818ac6420295bc56d256d4b3e2af92cea1eb067c87a5035860240d28dfc1bd237d063e23b818ea09f4b0482752e5882e359a658c1bb19614ac601d933ca53f00fc0f74bef88122fba94ac55f22cd1bfe18b86fe83af075c9a452898b124d3a934c039267d496e01e8346a48b15948335241892205128fdc4c1251147de0e68140a3b713d48ed46a189e61a828e2c30b2389465e0df9196a30713148c1449f898a127a859c313216535be12d8d6ea3df0c148d251e1843e496a8eec57d26a5474e24492b085c30c0c17051ab8e2a4a7a8a1c1b923f5447e0dd91f6a1db13948d550d7839e478284dc4e723b941c619790ec91c30cbc47048c583ae231243cc79310f13eee02390d29ddf09a49344d778abe2342608c40f182135be04185cb0461359e2b483468a23157c02185109ab31b1c8a14d558ae21bc470d4d498b1e16443be46b188f21ac269dc23526a934a60b084b48287070c0a14d2380da0d8a68bc1a7033e061267dc4f509ce0fda67bc59706c933b603481b4999b089c94a4cc381960ed2658c4c10a31318623b8c6090cf21fc43346358c6a155a651c7931aed0ee6065861f077107560ea87a50a4d327e33486a8993702341254c97839623949508509248132563d0832699271a7c37d4c8d8c3e4d8a645c47311c6487c28b4c618f1649f260ac893107242b2608c03f271d2fe66a9937319611f0632f82988db3141c2848ba5147213345d540cd834a06b406686d927022fe43e08c111aaa0e640c28c2f1ace05cc2848389271a35223e0c6d9270231843e083991ab11f0664586d90892142c61787c1182a10ec5c74c15985e2fe4630850b034a06b460a8185146e05c468b4c6199162fe463084490976142c0d281ad191a061451b4c8d8892141c2858509173613045ce4c618db24e046664bf9873a1b625f7c10118c11b6636c8c2e97ab112496446d9997e157c3e08041068e211c3fe86d926e20aac5ea810118ea22e41118d0097ab1f044bbc55f226d1b6665f87c10abe44dc07d84fd020203fc67644fd8a16142433383f8819b033465f8439272510be9ab8a46876304048b240cd819a323c66640cd8abe30bc3e08041020247bc1a3400d985e1f040068c930abe033202dc499268a4cea006c3b119321f0402d8c9b076610bc21c8435194a327c2ae865d073a2fe41c4839b192e328c2e4800c885f4e4c02d8c9b0ece141c28587750b461bdc24a43b18f82016c64d849b1926157c24d8c93019b323489b405b83660694238805b192630bc1d8814280b730bc40e855f19162f5419883b30a0e142c27e850d0f820d1c41e884710861eac43287e3116221cc5f78c9f191a10bc64c844907c625dc5c18b9d06b2033402d811708fe1b640a881bb0f764912217c50b0a120cf486b8c53085d32362858509020203fc64c935b19192fbe40e8c8b0abe1f041a388470fc620f43d583b30a0e142c2848bef17362e741ac84c118cb002408b4bef9916157c3e0850b0a12112464c833d21ae387c646481d808230ba217cc8d25f232921d8c47100921f043b385070a16) (ReplayFast.packedGroup 6 0xe643a154afa67a3b7c686904d03ed3b7e1e794b528d2510ca2c903321c21dcc07a80f700f24cfc92994af297241e4a4f8edf2976524c3529452a9772ca41658b5ea9731db43bc87652446413aa57d46928864cfc3b9925320663c9c7448f2b1ba2519410c94af1da952d61cd94b4a96f085452f54b5879e51a4a21945920661dec3bc877301e203dc09e8079036a52b4156810b03ca4cfca5a833d0ce6325c1fb848526b552d649186a5088552ce35282b2a8d3192ca3454b1975a2e9c2608a3ca95f40cc74485d10eda1de43b28773209e1664a408285279a3bec129860f27e552b63a082b2a67b03d4a2c51d184323b528c5cf2d1e3e374499e8f229b7307dc351918a9a1b3cb478f8dd11d12159468691d1210934361a28d0d007a36e2a55c5ed21120d02736c33b1cda4c4a8c5cf2f1e563c7c7938dd10aba1b4c20b803d2315524ea2486d70db63dea819c047294d40c681894932066094c6f15453971e11e4a2954a98b1e15cc2de4b8f97262e5c23b8b8ea8f351dc817c417083238e26e6c0f504ed36ee1148805900a20ca6dacdbb04c6096412f8db49b7740bc6dd82551b9940be130902e9dbf3a547b682191dbd40fe0319480a037069c25a487f90fe2102508c093095a05b2504ca1103f6282268dcd1b10793b0e2b6903e9cf7406c2068e7a9c2751e47618e12a8f3102c2118e0ca26b15a4020842323154346a3c90d12269528ea518f3ca94f15ec0fb54a5a94a38e420e8e28a94b108420f8f4ea9473a2c10c8ed694f30b3453c420d8b3208328bec78f22fa1912a50ca7305f627baa4fca8d15420b3453b48bd917a513aa4ecd911e56087c76a549b8b1e15d42de5459a8b203e2a4cd1331539525e5688ca315c952563b6876505561d12a49d03104aa40caa48ca8d14be0c144fa548f917a468aa25c1c10376289245ec8bd28954c3e043930e95972b5450182fb159552366db8e0902e63a5a4fcc4bd13f1462e8c58344a917107460c5489806e4d2aa43ce3f1c96102c720548585a20b3c55f51378442362a6d1c101081a44da6c7c56b1ef936366c68223042a363a6c6cd8d1b4539b63a88e6ca907396452d4ed18aca157c7684ff78ac2159c2b68ff6a9031664107547f9efa108c71b4d8d84323632308c61120993ea6a3f8423081a3ea2a3fcf9f081e3e62761c40d1d8551f67b884231c6151de7a78f47083638a2892d1251b3a51dc6c05125a8f6449473e547b844a085c771528fa51e33366668d9d04463602a3cd135081e108c7a25477844a08646c55475916251ce32e86869d6b3ab4705840f1d6951c634d85bea8b30e8c3b68765079e4d4c1d087430d365162a37c5ad175d51b60e5928aa8d71a8c3a154698b1e519e2b785bca8a711d45ce4d999e96306474c4a919b323a541128f6c92471254098846e92331a8c48c491f8eda1d943a2904d12331a4c89d490d85f6514a485ca9113f60bec54348f59232247c49184791232247c48688f51cb2242aa32caa1153a11dc54c546395422a5c23c8a9ca87f1d943b9943e81f303e489e54618082108c87d51a784c2469aa18c673286135fe01f8d7ea8bf159c0f7545983964faa99bc0371aee474499b53538eda1d9435293529cdb1db43b28745209a39b2781cf0328b151763518582a04b51545128ad105fe2cca781d0251e06094474d545b9dfa096c79f502784ae409c78154599dfa3cfc12a8e8aa8af1e3c9b0518f8f22463c8d25455a8aa0c1417d8ac8a8ab280417c8a18a8a7053c3f444b98ef6414425484b8a7d74fac0a05451a4f20fca734ce690816396aa27c791064551366f086d51bc9512e3c88644a1a3434471748bb9176190aa24cf271eda1b547b851898f1e4622a23c1c1288b1e4c28e90af233d510e3b2877328831a6c37b543f8d361be25a6c8bd234528765a682fd061228725a6cb4d05f62942a1ec10f088150ae3818151098e1282858d42b055139b634990f896a3447c85882e294432d4417e830914412d4652a82fb16a10fae1f584851cd9025e0d381af012e40e2a1dc4e10e85461e0b09186a87319f423c84c924a149f602e820089db13b43a344dd89ba46ca466c8cd24f928a625f8a28a86f070428e54358c22155a397c8c10e5d50ce1d08748a69f1e2c3568477269d50c608783f6a85f136c3a15401853a5004179431f8d5e0b3418f52f58ada4bd29d4c05d27514f6e32593daa85b137c1fc844089731db43b984b8a4531334914542b8ef61de408393aca85308ec04b4b7b8122509259cca2b16720c0c5bd542785fa28625bcc78b0f1a2de218fc78d063d50962ed824ca84713042658b909677165c1b040f9833e03e2516cb7d145a0c0c59d46918eda1d943488744a84328c42608b768dcb4f3c37253ff8cd24ffaa0fc1e303be09c2a0ec98712fe11dc4bc541b8f1a1e445d9541996ae2d7c23a8b54a82f11dc583541584e60bcc126541388ee2d5a9edc56f27b5504630a87448113022c04481b4a81f0134060406980d20d92a06c5db04914ece45d93b2a817123c0a35409976611dc5cf540783be50160f282aca1570a4c8555403853a3b04a00c1a705894ffe49c8440a7fb004c124419b82a2066a9fdc4df254d4fe62ed8246a3b3006c06d91d8a7ef012c83443ab8eda1d943a283ab0e8d4d2615293489a53138c694525783c607840f29256a7eb)) (q (ReplayFast.packedGroup 6 0x397e72f841908063fb2ab5c5ff0e89551e34d9546aad30b2cab3c1fb1da934366868dad02ea374a44fc34122b64c42100c589056e08742d9889f208e052c10080090531559613394a68fb7046c3ed8076aac71bc449143e78cba0f9aab0d05704611e8e3d18656a4a313340dd9250aabf42d4857944e90ef130c471486d90ee21b2aaec31b0c761df2aa4c1692a9130ce68a8d0f083e30caaadc2ab05e555663ce87970d51555e24481310f490e0e38b8557070612daaaac2cd11a9554e0b5871f05e5554646c954f90720c82aa6c59325fd552e2b886a8aa8b0cecaa2552f867615dca97554982ca00b2aa3c7950df155161bd8556aa8706bc237519d82d64672aa0c4e509611c5e38b871b0aad54fe28084ff174954f6282850109fe2f0c2408bb8aa77164435f8556aa73012c060553790a60ddaa9ac17310b254ce44084d2aa630134822552f8baa155aa96c03d2a2a173e429834486ef141428080870b9e0ddaa85d51b2a16547aa95c7fd239d54a628084ff09ce13c45d25527884230daa8ac5050a025452a92c4230009548e20e84231891547e28084ff2a3d0f8628085030cba0f82433c5010a061974203952310ce0f82a91c50109fe1c9c20384d0aa430234016516b8a02140c205865d22d60d22a8fc72709a145ae8b583e0aa3b21cc427551b8a0a14042e4836ea60714142819302aa3321cc23e551784464a7aa8ac08506e1544e8b583e2aa2305cc1f1886709a5543e0b984d287c71404281810107c554361b8950b909221f2a84c7ab25a5541e27f8505170d541602c83548cc3198414c550389520fdc1f986bf24a5444603c9110aa0317241ba4e6d8c3e132c73654ff8916535aa7ec4cd0612465a43cc1c110f153ee023806300f953e618c86bd0ef918a62fd8628a9eb01bca7a54f78b6e16d42ab41d589ae123c0ea54f58b3e0d92a79c6c308d953c62a1853b0b7d53be00d80d7042241aaa76c66f0cd61df2a75c6bf0efa19bc23754e98b2a0842a73c6650cc61df2466c1bd0f1a233419154e5836e0c2c04f817ca9c706f4a70c3070641537e0de82f906414a9624892a4a2e303448b844db839e1e64841848920ee149c26d9430a86b1ae435b85568bff17fca1a54dd8f424562301c79d0c061adc34586f68c8b187c32251a1837a4682a6dc12f0f4b073c0a241d383a61e9419451a1a34203aa85ac78f27a90e161c283c4a1671e543a1480f8b5a1e2406490b5101e42caa6cc78927aa222c44688c7116e1b743ae8646a9af1aec2364f719ee23ddc2088f4ea9ab04c40a244dd89e213740c554bf95a20b4457451d1a3a252fc111821d1cf9534e2cd877ca9a335242dc54cfa1ce0612a66c61f0c422c0aa65cf291e5a1c9c79754c9a4660a3c31e8b3aa98f1e7c2498526a98b345c0a254c3a56a00b48a98063051d53060f08290a97b440c14854bb837a0c828dad1a101d141ce839811481cb06f48da80e498cf15dc6338616a8f3199c1f84ff98a8a16e273dce7b1ff151dea3c947d28ed24ae8da80ec925324a4495802c89bb072426e94aea96b151403454af816a02ec0a3807d00c20512a29c445087a1a541fc44dd816a02ec27883cd0392141c2498489091e0f1c1ce838f0a464564a5d807d09ba00741f99453172e2d5454b82d1295d514e05d80b5296a50fc8c29453199152ee05a8803293e52bca5a8186a94b52947a48f77084638caa5ac16102b60fcc7a2d43f28a638bc20f8f44a95f2e045cb89df172a2d5454b85ad26cd52561599471855a19a4154546b8a72150c30b51d19e564744744545980ca01f2a29c405081238a226ec1c90a0e058426e87712309510e7b28f4b081a38d2a1fcf491ec6103471953f58c2a1d2a9e6c5d30c2d4ec63b687610cad4e96352939b89e61d2a9b5c0bf03154cf634d874a823f16dc2da90b8819b033466d41198ada103408092d0800b047c0028118a317164c2de4e6d8f1e4daa4f8c2fd13e134360b981771c4d2e8654189f505f62a3259cc9f315260c0c5404a5385fa294a50eca1d16710a16142903e95571e3c3c28b7c93f32aac55684c713f51de626589f88c232ec45ad8309147512e65d0933d1a1a09cc13b9495039612e43b2876d0e8a05140d38ec11cda516491186110d4a0d3476f9443049e4384391949f231512e6a2c87650eda34343a286930d4a1d2476f944300f2072c3bd87790ee603c499f851f092a248c1c584b9273530462b58c10a5e715949795081807242020c7c4bd031d448e11d91229da315b47684b798f122de29c5c1cf27614b9601b92e4a563159c95853818d824f32694c7171a514d2638c9348a6a71b1c9d250638b3e4e02826c33920c53b7e3b687650b1e51a4a2e87449b7301949c54d0d8c2a2e86826943f174219342e04ba19dbe51643b687651a1a4d4c1cc93f4971f2e3ca298baf08e62e82686d04d0396488ca1f90e1293e4134a2c807b267a3b7c3918db91a194fd6a35834ca09b0f3c9fa864d209951763519470a09b3b7c2c7904d0b79515ea2b93b4a7eb3b7ca2c876d0eca52d4a579459027a510c76f90e10ee652f4a5794431dbe43843b9945d27ea52eaa5fcee3042a3a629fad4590eda1de43b28773209e16648dc93cd27ea4d4c24a54bda92a0b14a4f54bba0f2527ea4f94b9a9760b3c1688b1ca95f516403d8edf0eda1d94a5794b5a58e) (q (ReplayFast.packedGroup 6 0x143ca0e897908e611c44d94e51867a11c449795f89c9b100c7f44dc58c3e523a1fec3fd1cad26ce72689749357261c23a897493474bd4744492f925e26cc287941d134611c472649a3936611c46e289a3123a26aa4d1c47308ee268a4d5c99b08f226aa6e2c9b308e24f3c4bc847312e926ce4d984eb12fd26ce4bf89751ca2371423a898709de26344d983092bed3e363c886469f0f070c8af4f598386060c739c1a70289394627888fc9c9b0cdc19e869f08813716497897893670cdc4d98dc51c99393eae789409b8b0cf44d983ff1c9d2b3638a87950d3650424d9c337067a100c20c8fb6925f11c448e49218e061e1c398491d86720cf4aea482990520b823f4c09f0fd11f5e0d6877c8aab15b49d042c38d7a0b0a298c0a3049e4542051c0a32be5100601c92e081473d64afa80a3028e10043eb8fba880314c405189210df61004566892f0c1a24747ec4531abea14c49168085007a02641968339067a0aac4908e511f9e3efc7c38101081a4be40ee883d108e052c3d487e30cc2017408e82b50aaa3712490c531245a021449087cf108e57f492d4921a45a3fb47184531abea48b401e80850a62028c3eb91508a63157c298852b065a0ce419e8f9b202240041558e731f1a103496447d78a7e151c30685bc814748b4042803d2bea0cb419b8339067a028c29585310ad21594810900320260aac72f92c91f1d028e7b785c9245a021401e814700e20d14846883d108e210442487cf11520dcc05180a521221e0c0db80cb01d604e44468835216a450c4b38c9521ca24843eb89b2a45b00840a38ddd2bea454400c922ca8eb51d445555ff82be0bbaafec33d1c6257cc2068f609eb30cec7ac55fb86220c3416955f9866e10f2afbcc9512cd05368f8814ca59304141a1883d109221943d4837306a24b22afad5f3260a3a52af9c3371e8d561e14e82c305821dacac35509aa1220f2af8c79f239157be2b288d0a4fb159412d90d58bde42244685015a1aa01da7f9c76b0ec21be273bc58d24f9100619b833d08023fcc73b840d202957b63b58744abd7168c32b5543aa860f12af4c6a50e95578609895e0923b24744d085ad1345579e9428966abcb1e243ebc0cb0c3e16b43eb499786720cf427f85030a0a265c4c984892ba926ce88f89b2abc71dcc14555e186720cf42448468a33b0cec19e8957233a25f2aefd1f512cd26d60ce8328936326c44d9878f136926c63c4878b1361577681e832aabb74aac4b355d982f6447aaebc7a90f7e01daaeac13108d14f3e35d93ce891b073c24655d3839e531aae8c3030e65550619d833d0e265502ae7c63d06720cec06f83c4aac71e5c3a4876d0e96486432b8339067a558aae6c0bf0759492e0b0924a8e9b037c3a655cb8386061aae4c94f1ac2266aae3c5390a8a16d4ab755c58cde0fc216fc887104e0b7aae1c1c324e557061dd83acab7f33ec0c249f98262122c0a247798ef227e239fc4f3088512ae3be84ab2b711ce639f87390ef956f62bb8a2cab771a7437d50db829e436aadcd4ed07ed56de98983aca5ff166c36392fea853059ca1455b589261e7c37e53af87964d625a7c59b0d764bfa2e9c5d10ba61df2529c6130c02155a516d0f90aae175c83242bd857a4eba2c1c69d0b05287e5168a53143e0c245a74a5385f6294aad9c4eb08793afe7578ebf081a383a7fbc41923ad3b4633383f69d671dcc3b286fc9d633fdc7688eb30ab63ac234bc68b0d2e155aa90c1e300ca0ce4022952088d71aec23555a98bae56a2acdc54b2b3556c664f82acab5f01041a255ad8c1a40caa16d42d088956ae13290fc85370b6c14d8232ab5330a4123808f051d0da683187d322ee420c1b455a78082107c8b255a581aa0a3aad1c1310d76122c23555a18376130428d42698bae09a464d50db8e1a436a9e0c1bf2781567e3cb9160ab3b04bc9c742018cbe08028b1d1630009409e81390fe91bb237474d825d1bc530f661e8d76ab3708e4836559188625642accc57f03ed565e1dd94f4aa3316dca1a484faa32213aacac21120be019c83255918cce12941fb419b819606e41868505289e4d9c41b819b2b21564e35e9078ab2320d445b883710c61f543c881bd0c8a187c065855b076e03a42e4809f013617cc8259500ab1f132c651492b837a0c1404f892aab1b0a7477a51a585f64692824c2590be64124875521f829e0c0c0be50db8376130486d921f094130d62be869f20891f0661a8bfa83ff052c0ec865f01fe1fc43d481ff0f8148462859210ab17151429e85bea7f70fa49fd5589a41a0aa296dc65d02024b6a0c8c16507de12ca076cefb1e1a0b6c78e40e781ce06440765587834e0bcaac2c78702a2131c3f4517b819645ec1dc44a38a36487c25150bf819642faac1c21b043e1b8a9ebc71927ad22ee45d9130ab030b44856557f842a085c6c85137a26e3b52abec69b0df555ee35e86fcaaf318849b0c78f26c242d2904c78f241242d28e6c1b72399521e25383f09f533ea4a4352d7a8623582330c1050cc1407e3b9903f058d3e8e3b582f2814300ec0f892d701413e6e2af8569203d390e7cd8fa3081a390aa60c1e3298155de6ac906326a54eb618c8133275a55d635e82c4aae70a7c1605571a436060aab7d13b0cad55b61dd910c9fdb00e40b880a49ceb1bc48c84e5f9cbe39d47f8840d2025) (ReplayFast.packedGroup 6 0x1af419c833d1ac224bc29f854712f225fc0e58ef52b2604bc0e082931fce490414e897512ae009c2de832d288a0bf44c6402792ae0704015892f004e15348cc822b04960b7c4c6869b1df21c4c645897c85bf07049dd82fd05bd0cde0e88966865b1e54a20431faafe44da117c8850fa2235a0ffc8230fe9074e18681511a4905f635e82c681fb1e1428c40a3806e4052015c1d302fa23f401583d1130900ae4978987005625fc07e919d1962224c41c81ff0e7e0ce419e822f014612548708d6112ce40044a5422f925e261c015897f01fa46746588893107207fc8f795de83a705f40ff80fd2212255a0bec17d03a607fc07e84f9120a056449341d3805607fc4c3897f1f6e23b20bec8fd005607fc39f892f004e00640be8495014614c412780c103a6182494041d3925e051c03880a3005626c4aed892b11d905f601581ff130e24bc19c833b067a3584098846f0ee6074c25d817d13620f541e280c3034247d40a0896700e2252c1668513234223ca0bec1d306720cf4098846f0ed61dcc3b186ab1ac207fc30484bb045e577c0ff8745097619d4af581b9130e1e34015892f0aa214fc2a685470dba232c447817d12a624dc182831e845f00ac0ff8987125e4acc77c8675045e232c447817d12fd08be4c389670f1a24bcaf586dc83a70ce419e813108de1dac3b181ff03a618243a441d386720cf4098846f0ee61d8c015833b07aa3f641e281a903a603f44ab41d380560f54ae781ff004e153488387490c2a0922015d5e1005603f439f81d312e900ae0ff80fd0e7e00ac010802700320cf41e784ef12ea4674476895709ba46ac06088fd1252131404f8e0083ff1cfc4ba85510a7e1cfc354833d066e43420e9c97907b246720bec78b0a2905660af95ca81fb056426e80fd11f9056639f8975130e05640be897e8333063c436887682fb05f417e95da82fb1c14a1c81c12bb505660ac898c81fb05644c6873f01fa133c4ba40fd8e1a1cfc07e81bb037206dc4cf896703a623ba07ec0fd132e1c3439f898f0e16261c3c095db02fa187c311862703321cfc38689a12bb6239c18189870f021c140a7892f065a224c46c85190e62427cae8899f0cee22541e988a911de1fa42f741998606553a0bec3030f021c140a7830f11b6234c3f58839105619ec0be8e51273e100417040fd8e1a1c2c18189870f021c140a7830f0e7e0cb4ae783cb0792250447789a1036e0324310889b0332236c46987eb102a20ac33d817d1ca2438c14082e1010600e407e822f03fe4ab244dc92f20ea0f1c4cf470d8e7e154429f81590d52261c19b83030cfa0cf472a4159aa821cfc4ba815912fa23c44c38935079a1314af0870d0a020c3c4c289790f12187c356889b11c524d60ac84dd11f9241619b833b0c2a5732478c971078e0562474c62120c121ee3c688e32a9e21ea385c9870e7e0ce419e894282b3261c49781590f2e1c2c4d7878b11d2028c49a860b07a223c40df851d1116231c48292b312cd24164c389af0f161cfc4978339067a248c24a87731ac2195c9a6895091d31e2c47483d111e123a649793d5112620e4a6f95da8e1705644bf873f12ea182416c873f004e153419b833b097a1c2c27c83ad017e092cab1892f014614c47838ec504aa4072385c94f11f905664c289b10e460c3c4c3873f125e0cb40ac899d11d226bc4d384ff120a2654ae783cb128a23c431081bf216a3e3cabc8887231216942d488970e121c2c849490589fe269c187861f127a225c384870b129a24144a7d5df125e39624a6c61f11d21c8c4d5892f286e224c41c888d116e070419683212312191c17c85a50b52424a49ec92f110e2dc4a1b89ab120905660ac897e831f0f6422941599362261c39f892f02b223b41e5893d0c3e263c0c784bd2bb625341668512927b1cfc49e897492871ab435795c8927b26c43868501061e261c4978339067a063c25e8515110e225c357894b1ac225e20acc1590e1a140418789870e7e24bc0df90b5110e24f43568c8b128524f649790b5110e14044c3873f06720cf449e899b1ac2253c3578943912e187c3108e4f131d24f649790b5110e140425e893d20261abc44b861f0c42264cae78942a02724bc85a8887037e408444b93630d9e557caed493d925e42d44498887037e0ce419e90132042225c355846f02421fb406480cb1279408630f8621127b2534ae7893ca02724bc0df95db059a557a800c2cd2159269e19c833d0d5a1abc4d34fe9a526416c90944b9897256927ecc33906760cf43b5876d2a85305660a94369f7f157c94a8587222d3ede49793c1112620e43c595db29be467c8568957060a0b3438a88fd27ce252a48ec79927151cfe48e8337067a1a9439f4cb18f1632c27cdcefb1d1209547964f8f837e4822733c1bf224d247619b833d123a123cad94c618f0a538c85793d493670a74156491d931a25fc7338915130e070c4d9891d03820c944b349b385a2576a48ec91d12f23e3c3c2892f066e0cf44be84bf0a32222c4638c610cea26ca733c8fd130e25fc48a892f2bb60b44733491d890a24727c7c4e3249539461819146929b0ce419e894d1ac2264a4d9c4f5088524f619c833d127a35844a149a7934e35844a8472f8e5e2222497c471123a24ba4d5d16912cd24be4d98471125e26acaf8897e935739444d589789367))))) (q (q (q (ReplayFast.packedGroup 6 0x14245d88bab098229041ce9398987311dc5d14a478cba197c5238c748fef142c2848cef26b6357a0f5c25f03d61fe43fb88b111521a1c29a9052948f4dc462d48db91b62902457c0050fc622ba522ca4718722914283850b0d36125261ccc391c9e3342623c2d1263930e6523869b1489291e3b3876f097629145238742948b380461c8a4526e930e628385090a9a30e425e84c314a130e628485070a9a293c2648a4c948f291c62384211871311e628841f073634e2523ce0109761dbc3b38a450e8e4dd2522ce010a0e14246238a45148d311e2838509099a131c5e24c39988e3144203841d1886126c61c4c478826311a727c5070a162e3a70cc1a503660512700c4bb035a572a6e4c01b00f937160ba8d1296e311e45b8470f87ee199c387874689e313c494c4d8d8ec21dac9ec4d8186861be246dd4271449114e35a84528653236ca0082c50ec20ca2692c5f90c0a155a686c615267933de2fe860f12b10d0e34e868f0aad0a6e02083428297197c2b187290b961a1c45f905702960a6a676c569083a1c9c843834899634d541544c97813e4992647c6bb0df1305605f9398979b39c46d58e5a9557070ca624a53837e03a2516c78f0c8d265e064899693b732ac82592fc936b0fa423449b18fca53924d7c06d19d926b60b5871f27c926ae04f91bc8f371e6c35287469353256c0c245e1812a178412449a7838622740c149a581ba00b24d0c3052441267e0df94388bff17fc11e91d50aad267627181612b9504d605c80ab0269266e03285ee933305440dd84a2932f06fc89f485190a20d5a4cac5b70aa21c5c0b64993a76e195a4c8c4d70902149c0cf925c931f11cca23498d8b2a07842b886ed20de539c2ef8556930f16542de4985806601da2cbc59729a5006600c8a2c92ff0064ade469780321a5a4bec01914a517fe00c85fe92f70064ae34979803249324bac0192a3125ce00c959a92e30064ab5438380320e0a38bc0190e2d25ae00c953a92cf0064ab74961803255224afc0192ae1257600c94c292b7006490d411f8032047a301c0190c05256600c943492af00648e34955803253da314c0190c51254e00c946c9233006448c491f8032247a04bc019012d254600c928a8c6b006431a494f8032325a4a6c0192541252e00c92a29293006491c494780324a324a2c01921f1250e00c90f49283006489d480d8032203249fc01920d9205e00c8816927b006485c493b803240ea49bc019207104d600c8134805b006401645578032155a49ac4f5220919be33784a707f124ce39385f08faf06ac3eb49018376240247fc53d11fd24c63108f8c925f00f41a1492d86125612494c7132875249e0e0955e89b7247426d48fba8f636322a9c55311f524963c99436922b19bca4349078ac2545a096c12d222104ce0999572920b1e4c5554903803209e400b915292031e1491448ff8a8a4ffa47ec667191d23ee3609098863f0c7c73e8e89043636022f6c5650bd923e66e482511b6d14c63c7853091ef077c0f091d091e71e648fe48f1a33e431c14047b191521ec2475d2630a35238e0f281e105850ca60cf832890db15043a8c5490b79005e49f81e103c64d1400b4025826253fa00bc93f004a005c1ea81e103c6433a2a7c78729c50bde06591a0831f13349104029837a3712012c0df0c7a530200bc4dd03c6154c0ef85410a9e152400b838d071e23ca00bc93f0ea223ac49f92b50eca078c0f08289034223f43b681a90a4e11c425b877324ae23c40f282f7002e23ec4a486b512f625cc4aa818f098a21b44714017927e4ad40f0925903c6433c14481a10ee6495c4788541002e1d9447e876d0352411400f81af0a4e154c01484b707ee241423881e505ee18644c8899912022694262802511ee0eb430a8931013e377a012c93f03c61d440ef8025002e03041d1826e91ef245449288f711f2240c47f8199120d2496492895d128e25644af896106221ad43c193dc924b077c2a0854f03c624941368616924b077c0f19031283e24cc49d8925125a066635a8198922b077c0f189ad12b6240418181b7122a40c4a0f8930922b26a42f28dc521ca25aa482c77319ed23f61d0855303be15042a7854903c60e7c479d031283e4fca478c76522e523be30a941e91db07940ef82b091cf07940f190b691b71dac3b189b505e5234e2ca91209197115c919489b808215a496e48858bbe43f243bc6e90dde1df2415d0970689208e5d88a3b098e2e9240ad2330feb4bfc83c47eb883e10347d2473f8c66407a386ce9508063a4a385c5890ac208642d946f58ada157c74c467b8ee61d9437a46778d7216821d8c0410761189e24881428bdf012403e455180321c6438e94f68a9b131426784cb1799151e6868e188a7f06ec0dc81b713b50cf60d7814480571e449b2401980320cf4015849312fd006600c95da8a6306fc88545158f3a4582200cf1f1e4a10347124019803224bc1e9c79318290cf600c892f1e4d0cee24994da86731af4196433783860b7eae583a10305009e1e283d48043073c27794c68033009c16f802b0042006403e8493028d0b7e013802b0042006403e891512fe57dc015892f028e12444ba82cb12963bd4097829d2236255c72c88fc804f009c015891512960b2c19b4027805614fc2a386bd004e1e7c1e984930b7a1bf2013d5e70056) (ReplayFast.packedGroup 6 0x1b92194c29d0651321e2428d58848309040b391ed20c931e62b985be98eb15bc8c54c6f8f3213bc29341b3899e06ca62fc4852469316e481829098a701ac03381b498a308948eb498580b2089c4c24c4f807205cc83d4c4388724b9a617c55d208108062ae8200984b4d4c1fa4c1f808e566260ecc1d183e39bc20e8e56983f10142038e60983b39a473c4213a106084a15ec0f701e204bc77a81b5129e2fcc15e894b012205b260ac09103693046382830324a1198e35489af0cc61994326865503d526be7fc86a8801b00344d7498d801a26322cbc00d0b2d21de00688768ba700342e944ab801a12aa607c00d2b71301600695c28e73003439c42bd801a0af22fac00d0be92fde006958897eb0034aae4bf3801a4eb25efc00d28a1291600694ea903b0034a684089801a022240bc00d29d91fde00694e68fb700348c247b3801a53e23bec00d1a911bfe00686fe8eeb00349064767801a4132297c00d24e5143600692788a1700349074509801a443a143c00d050d0636006818c8a0f003488e449b801a413a1f9c00d102d0ece006906e8533003485441eb801a1df20dac00d036906ce3c093c6834b256437c40cd801a078439a873b0bfa44742ab405d884614ba006cbdf00ba07ac0068cd70a0e142c3fb8cd1092a10dc2148c2f034a03346078bf5183d06960f58d0117ea342a066c1eb007a30bc283850b092a0fec0068cd70852033466d855f1b46458c0b88d12819b1fdc283850b092a0fec0068cd7086e10a414c81b3034a1dd42ba85c11822033214cc29903d6303c5fb87db17e50a6661781eb05322074643429983d615b460c8da304c2126c6af40cd858e482ca4f405d8d9607ac0068cd7019a017414c8da30aca15a41cf8d72853307ac628840b1809017689687750ece033437c84910dee1b2c286850b036614241d9937107e60fc416280fb004619642a588d3070e30bc286850b225a4d640f5832f008251846a18d0b19e232946a987f703ba0adc02e8c1f053202143d943b383d6003466b85070a12358c6218569226a01042118723148a458a066c6cb03d6003466b8c53182a336c06683b30abe30bc0208da31a0208749174c158de23862602c7f70cba2fcc01e90fa97f3018c8db4bef861221e25efc4711c312ea691182a883d707ac65f4b2384c2427484840a182e209740504a558a8a14f42de4a4788ee505c0fd8b22948b05bc27d481d97ea31d23fbc00d0742335a3edc56d1b451ef601a90a08edf197c15b91f320b24c4236cc2d1144116ce08087da8b0b15a498c433582e20cd227ec43525cd126e006839f19ad11fe3de8e7683d700341cc8cd6835b008c125411799de547423f400d985e07ac08b80cd19b6003410c8561148a0fec94f92d10ff603ec3f084fd0b0900360d981a50282045c0d981a5093a003465f4117948a12ec6e28117196e16cc6728a4503d6336c1fd855d0daa4c44344865d0cbe1cac3938c0507521fda08bc4bb035a07ac0d28099030a30bc01c8173196e1dd43b386f719b61dbc0d9838907361d0c0a2849b022e1b5436c8a54822f00e40b98a4507f6354c6b98d630b92040499d81170fc6217236cc1eb19b629141fd855d0daa1c9c96d8d5e8b67230c3f08a45185e0fec002817302ea0e74602449da58e0512006c81d03d6336c2af8a4507f60d1c42188b1001a12745f780cc893b317c0f58cdb148a0fec3b385070eea142437b8c870daa291c5d48baf097e1a02006c1eb19b6157c52283fb068e211c3f1833f0db212ec0d987670a0e06b43ba8509185e16cc00680cd0dee110c60e937119e2339c5ef82c50daa452c5d48c15093916ce0f58c2f19b6157c52283fb068e211c3f1833f09762fe42219371225a4dfc60e85b319cd307652283fb26f92fe60f58c2f19b6157c52283fb068e211c3f1800502ea0aac9be8ce88b6720fc3d7883d208e0ecc10e85b30daa33c46a182b71ced2fbe62f81eb19b6157c52283fb068e20fc3d788470fc60ecc10e92890b6631e436a8c87085a309236cc1a5036601c40a041eb836606940a08fb7073612ec70c8a451f6e10ac0f58bef18ea3eec9b584390ede1d9c3a186d897df07ac7ec8bef18de313a0f5ca451c323edc1a58c1118b630740f58fd917f22fba0f5ce19148a3edc215843907f634046b18c991abe15ac10a872703d6344a642c0fb0551316e5228e191f6e10e460e8c5a9823124470d4bf998de38645228fb708721d9c3b784bb0bca1d0c6088d5317f20e442e591a9183d30467388c1098df38645228fb708721d9c3b784bb0bca1d0c28484991755313e70c8a451f6e10e43b3876f09762fbc2f287431fce3edc25d81a5035a31bc1c88f8c97df2fbc60ec39b1f6d2fbe7ec8e19148a3edc21c83fb1ae6313c32e9013190a15ac608947302e622fc60e886507222fbc6a850139c3229147db84390ece1dbc25d87431fcf3eec9b586d89fb33f641ce8fb69fb31c8c25d81ad034a3e3202dc84910ca016a7dbca4509763edc6e2c44326e20aba2c2ca4507f6161400281011b89309663a932f18493ede52286a5097606940d681870db13e360c286d89ce305bc36c4e5ba6f20e1a727c5432371380624e8ba89a7301048b14cef8892428a36cc5070a12208c36c84c1097e29021f3d50100160f9a62dcc4f0ece1dbc25d874318a21c9c5228507035a)) (q (ReplayFast.packedGroup 6 0x4eda7ecd10307593f3628691149f8f13cc1d64fc59f8a107c2108f9e9f8b3e742118fb09f7b10747224fb78b2e0d927dac6c50d82155a7c6c93703693e264b084b69f0b15f434f834c9f03092c2a582a88bbb17740f54f5d8f121e2c5d64f578742110a762c6c903d53abe2eb85569c1f3abc707841f1d893a16ad5853b219126362ba94071c3645242ca898d0f3a1af43d98e85055e35442ef87171dd719c43904ecd88ba07aa75ec31b126e3262742d407127a38ea232c637128a4d24125406d80da1192070c08f01c139e60e18182823b4dbc08e4e77a4de0512738cb93284628d2737c79d068639a64ac86f69ccb027c51242018daa0802731ce3b0ed60cb2045c08b01810cce19883331f793986a038797123e195a724c1f919121dd415f85d30aad38ee34d8e1d8f2a1d1270ccfb51f5e1084724495d803a25726ffc483246537f60d481a1030d37c63b587610ded372e6f88dcb144937c61838305148106060c0817f036937a66f48307060a29226f4cb6f0616289a6f1ca3d060a2d726ecc1c320a1375e39d87f6914b1584991952b1149372e1858b609b8f0d0c9db4dc5a6a21bec2bb89589b7f04fc09e81b488a30a8c016444f8e4e1cb47a041939116221c4378875089e11443ab819309411d0e49e8742964b2d6c59282cd175d36ee18b82a3011200b26afc9370fbd27564ea89e5059a27626a4d1dd056533967488e971d26016c6db4cdb9eea3d746f1805b1ecd07460e892750b81308638b84b08a6f14dc9754c07a4de0f52591c771096d292e79481731ba1284e2b5929e932b4a1c796493390e611ea453cf211daa3cb40ec858d1e5e352479448958b9241fa00fc01d003e006c2da8994895f12bc3eb4869ab2616fc2c890788fb31cb42f844498b9641221bacdbb064508a616581fb045107761c4804907360e641ce8ce500c6018402f801d00a6443496183fb0ae622546a983d50caa41ac3268b2326d6357c3ec8e190b7e16443be837510d24a7445393310866336c6ef8333010a07747b58f511ec6151c78b8f2908920adc50941dd9b8e387477580050072077407f8c20914f33941ce839b112a0e646a983d50caa1934591806300be41ac6af85732586443400e8061071238642df85910efa0abc434c063003a41e45fb82e904e50dd61ba87d925862c8c127839b073a0fec6f18bd51c6d0dd63ec8ce5112a0e646a983d50c7e1954031805f20d62c8c6af92c326d6093c193864d07120e6c1ce8061003a006c88683fb0ae636fc66d8dc50b7e53c42c8877d06ea2f54434843304e609343248ddd1bb6151c6eb84990892292a434d4f12b16018c030801d003610fc1fc84970c920934163949f1be2372c2b1872713b50dd61ce8dad29e2562c2e4824f07360e641ce801d00364b0c1fd8375086609cc12682e91c5e4cec42c884910d2229c60385f10e5a38ea1bac0850b9210fc1fc849706ea212445389331c7136fe3ec8ce5112a0e646a983d50c7e19540318b232586093c193839d07f615cc21c842b092216fc2c890791bb238bc6df949f1c95376667280630ae616fc2c89079258610ac1fd8bd51bb236fca4f8de89bb34b0c21c8de497ab02140b9803926f51f6696183890fb22f542158f5697ab2f543ec8ce5112a0e646a983d50caa018c02f906b1646357c961936b0c9a0e241cd839d00c2007400d910d0ae6336c6e285bf2b1616446ec86490dfe0fe48028e63200e37f47e2928302e61cb45284dd9a9e209341394bd587320e247ad47dd8e2e12da3ecd2c307320e24024839b073a44341fd87dd1cca402c7fe8dff0202429c01c8ebd02361f644328fc92102403499882ab20122f547c447dd87120e7472b87dd1bb1395e1c48e2c9b7f158c393947512651f763ee838907363d723eec17325860fec44a80050fba22a467287d910ca0e646a983d50c7e1954031805f20d62c8c6af824f071201241cd839d0036443449985f10e5a3f3499882731b7e1a7c63c4dbf8a861df41268fc71f7a0ba45ea8f849abf4b0c1cd839d00c2006c2b981a30ee249046af827287cf32240ec8cdd198a334c67083e719912c8e44a83991aa60f5431f838907360e747dd8dbf18ae2ffc66e8cc5210a159c5914dbf912a4b0c1cc8d5307aa193432a838919ca018400e910d1b7e386601284911b8b490434f819d087e363425b881707f136fe44a8ce500c6017c1cc8d5307aa41ac7dd839b073a006ca788249206235ce0c58d638a8e28026afc5bf29e21df418b824c9aa70f34ae985c09aa30c5c2a881ea9a933c8c1f38f24912b01e4672405b820205cc01c805b0fb2047229bc64926b50f9e2b185c90666126432e88950a6e215c43483e687030e042594d139d0a36fc12d8ecc99cb17bc67292c30d3e344a6a1c9370289344e1e885c099cf3e0407f8e4499cb17bc961804919ca15242ca85450396339c2e095932482363440289370256342e8918d0185520aba678cae915c611dc5724a39899a12fc51c4cef82ce33a60b1802c99cf0f442f74ce58bde15cc1e885bc8c6315cc318804907120f2c1e280dd00f918c631893f099b753cca6b8c7899af4384883902488cb11949134cd185f2511a65fc1a1239532de18c812f0369034e06c80d307a932969aa94309933072c06a81b4900b124434f814705663eec37d422984522014856496b92d6) (ReplayFast.packedGroup 6 0x3a4c2068e0888273dc42098f47083a3daa96dc1e3021e4bac11d802c941328244fb52c98cee25f2209c41708263d22386c70d1c11286e50d8a4905fa289a95ac1a303054ab67708f7304323a5a951c53d0c2d47ce8f98ad0a53b4a744f652a1a926512479586d31e5d4a765348a6d1202296a94cc945051d4a5e6ea80391c514a369308948a5172004283497f84465232146c20512fd03569608063257e03541465289840a155a943cf251ba23c8c794805b1c49255e7da8956a5073c7c9828e88a503111422084d707f125fe141897e9bbb3a546ee825d1e71454e1fd91528b5f157c2d78346a473067c0c14d518f3a3542066c60f019926ae18289aaa26b103c89a4999898226621d8c40d07610cf60d0833c83a706e40e94019a80e00624bfd40712fd257ea03895e996319a4658429b883e0a6a44dc423113525e695a897892e714ec4b948ff8a9623fa49fd407127d2f6e5ed8cb48e331c6491c524da49a32d286ec26527ed1e063c487809d0b06ec86e463184ca3a121c0c63103b909060b4838081af035c1204c998636326293ec12f22352dc63c58b709a4b501c69242eb8ce20baa283c1f90a0d227e2b4889e83a714040e952798b9649f293ac40f25b545fe3c4917e8fd30c143f45273821a540a937c1c3299d251e9f08946923f501c48f526d885a4bba935cf1f1d124e4c79752658c0e501c31489410b4124e68418205127139060e18fd51abd311e7208e3f08063e625b6d2eb047a24e22f1d4070bc52c7e76c82151d190b3e6238b1f059e2db2720c3ff08323902931cb0516aa495eab48b209b93004c6e447d78c9a19543eb5251858a4f8449d507fa0fe07841604ffd907a0d1a7f7c4091ffa3fba4abd3e112ad29e65538a79151d360608581b497b7322410d8bda90f3466454e8879151925d62da879d12ea3602522c26d148a4ca2926cc89042a315a59cc9f515460c245464a898f3a1bda522c2e90559283651782cf141927fe76b821d1e7927ce09892530eee29124f8c9f313e10b365408a73059a2a224f9cb3906120bec54549f193fe27c44f9524b85460bba91cc2a505e148be5af847916a9451617d8b488bc725042f14ff9823e431a523ca4703f72c3c0fd8b289feb0244126450d9fea3fe48a28c1c887b10f428694528cdf19bc222472f8f0a1cbc28d4ac195d22b441668ac0a45b25040f540f781ee03c40da47578eae07aa4bdc79d12f524061818900a4531e5c3a4522795ca0f4c568521b8c660832561d1ef02892ade5618ad52ad22ada909c1cb0289314e629820e8163029c058802ca41f3a2c60c8f30958f0c0c563520d95c22b9423c8ae8959f0bec567520b8e2a431a904c3d315e5481e356958322e147f63b68748a3e72bac1848a00a3df1bc415951ed8a1a0fda8e5c1631299471e65b809312992b16a428add05962b128c2c317230946a6568944715c946765688ae515c6263c57046038c061ae41964dc78c5a18bc6e345079912141a8a4cf3b1047208c51c8a4109822eaa4b0c06323724afc2a28507196e45244b0802d02c61c828cccaa3153a13344fa518599de36fa8b9c96109652c8e0d58b2280b7102402d5169a52e27da8b1caa3060e2a328a9c3f522dd45462bb86a885d70bac08582a8a29305a40b38720a28f133451a513f853a470289dc4cb099227fa522ca4529e6155a4fec6c30b4127be4fe89ef059a27ca527c4bd149d23c629c854327fa07da068c0d111e144de29c85450d510e1e0498961070d44d601992daa25b2a541688b8a967f159420e87272955288e3b99078942f177c1234301967e288c50b83011461449e2ef81eaa23b2a34a238a9ca2232a341e98a9ca21f37c41558ef4a2173c74744825f1e5944265468a9d19a22a0a883c79d12f6071432b86f7220b18b41a150ff95322a5c2398a9c955f2ffc66e826118ad2a4e1b083630a724c9a53fca7f15260b3455750fd890a430287dcefb1e5a096478e50f99ba23cb41318f1ca04f409ca2d90fea1eb3a2c79e82251b2519be33784408d93164436450cfa9de091a511c2f9060e288a59fc30506160bfc59f50b9a1722d841808b32a18f1e5c3a250b9860e0be45a450af994e096466e50a99bc2098c7bc50a79d163b0c7984e83994e094462b48f9a4d623e412e82571d0533966728e08a13f093c971909ea1433c746e8825d1d11237646e8e8b1ba6098479f509f994e49b45ff509d8abe156c7a65099808238226c7c5671b1d421e1cf95d2a0ff3ed4162507b9f6a470283ac42b25cd41be7dd81469fcf1fdc7f345e38bc6155a836c091049541862ba90c897a31e2437147818f161e045e84953816602a44a9504f8ee61d9437c4f8d862e07ac4cfc299133d03ce3b5904e81df03bc07980451296029c7c64e698bf239a282dc79726d128a62668a28a0b3174c30b504f8bc63ed2826d2eb0885412e3cb8656a093183c2fe8fb4a08f205c88a49938f3a264a820c00d06cd40ee629820aa0731abcaaa50218342200a80acfb503d5404e1a186f6a01b019c108495d80362572805ca8d240e2a72804c63304f2005c18d879d12b207aa803c507042140160f585071f6a0842785c41f08463c2a767c41f08463b3a7fec41f18393fe660e84231fe9267e38c855692bb00444ae4757a4221b0c2ab46b1837e267c3ab86b09fcf205c22146978d2e))) (q (q (ReplayFast.packedGroup 6 0x1c5c46e819893f718140a386eb092611c4a0390610c9a4acc18f8d5113df442452f41fd8c0a27bc0a38493256607f4a4e8147153a2a342388491152e144c2648609154507f60fe89ef8c0a4acc65f81470922122c2da8e752b2627bc835926283fb18143ce81fc93df3ef41574605828e181499081c3113a32fc828944e91e328344f742cf859e29e2302d2b313f618141e688f12846051ca4f847126a651b49cf8494a84718243cb9125293e405c83c82ab2bd927ee30288f10f2e18240fec1c522c207f243cc4cf13f5181647892b30c0a18340e283cd20f2527ca4e8b3910f118161e68604942b5184a4f460591e2051c23892b307a2501ca1186050bf2518450a5423828e11c495983d1038a41e450aca6d293e5272506ca0d05a20b2c50a4c97837e325a9f9ce6524424fca77cd42314bd31865a08b9319a22d52536ca8d15462a744e18c6114bd23c6478940714da346ea2d89a694db23c40a38471256629b483c880310d21dac0e785750ae23be418f937294db4acca4f814714da51042c983cd0ca2051c24a84471a3551062df8e751c9715d41594a6d8ca223c4127863f07f638947968f1f1e3a392c2b28d3902e205d4a208dd091e319449598a6d197e41aca3994750aea21a42df8ac111e2409aa3dc1cf100551d646e82b3158215c44345473879a051c2388a6d2566418418f946da93e297cac3910894db51b465f906b0aea194431f90c90b7e23c4536546d8ca23a247968d911daa159c3de544f8386501c1e6944f092951867da9078a0732a345508a77154627d481c8a96a6e72a3459c9199293117c69b985f0a8b702e405593f7926e446a60ac4cb0a25023e0478c148a17142c9fb5357802a4d5aa28c0bb015a24daa27c94302814e8e35d93a2a26b1b542ae9134959342e45688ac905fa2baa8b1d16314bd51266e591f2a88b289c5b484c716dd17b620e87270bd93ef61fa8fa894db3c7c7de8f2c895711642554a59819226aa0ccca5914da296c5318a670332299234bd407220d180ea0386028c5b501c316862f0d2d399673289d8a83f0ba4a0f46b78d721ada79fcf411e7e1c9c79d52799dae086c6c940fd837e03f2927c5cb26713f9e2418fe7249d17b62f683489f8b3b0c6db42579ba23bec12b8f1c9f7b36446e892791df5392e78f8d911e5a52247914e3f9f8a38fc7de8e4aa8830e5479450eb94d20f4c52e5089a5d2449c64d4d1b9e3e364476a8f2d1e42346caf74807900e43aa2f6d0890bd9444e21b82b28b6310dc3a24451a246114417841fda0f2527431f8a7114ee3c7c6c88ed51e5607f471d803700ae444c2d8543ba80e24f477c4fef9fde3c7a99cc567267207c240bc81707e150e61e48360a86f02f402849798c6625e2a1acb5b05a22ebaa13c71709f507be16b81ff03dd00a64e18a8d152a00a454f54239386027c4fa541f8bbe1c82a0eca9f0bd62a8a629c50718a5118e2318fcc86c353d41b0406d80da0f12a08d491223950060988d5929e608429c7c1e3271d1ade3b586b70bc541062c99040a7ff2d1c5af8cd1175d46de8bc91b69a4718f43a680df297929865348a6b14c227b47368a628b371df42ab4361a6a60d84691859b058d4ff631e80df05214fde8ff8556a7e7278404f8a3aa7cb13d422253e18b2a56529ecc441088a137c9ad53cf8aea261a9c7cbcf06854a8e9f6905e9c9b15fc8644e3b8abe15947d94dab82e234e261ec5710dce1bb434d90588b0b389478f8f2f0b0a3c325e7c5db0bbe0eca5bfce3b0ed6551a499c10705511a26173816c8d07210c36989328a5b1a24296868296f3162461e4469a466119e83b87d308ce11a42ce938e945f1af49a84a218c42462250fc9f1143e28842d68a2e967b513c1918b79179d293e2a684c9149d28be5178b3d06062dfa5e6cdab179a0ff620a83fc979b36ac7268bcc9bd3152c9514b3596be16b45ae4a1b9bd2286c5b7830316694f1e5518a8d05fa2a0a9d6cb6116b612fc5ac4eb5897a13245d54e1396aa2e641848a34944327c450f85ad144137a650d830905f62d2a578ce131d692036083880c940737a45788ad50612280a9d2c78f0f062f2a517ca21145d36c66d881f09e331cec39a8f18a473069c91c53a1a5422a829cfc6152749459634f844481e71dcc0794fefa56e3a226c0c04122c9041e0838d80983b18bc2d0450d8a1a30742108feea7331e7cabd538b873e110a9bfc7770ed21bda9beca5f15d216b457346178aee174c39a8616a6f7081433b534581aa4d129bcc7950ded4dd630a82768bbb3c9c78f85d988323892252c5d90bb90b2625294a4854f0a9c16444a5894a434294bd297008200f46d65371928a407a9b7c063050a40563d9900699b7336c71b4db1808636c278cc31920293b4e9ad844091373b4c7a58f7b1c6a226c78c536998561614659536589520fda996c2e7265a0aa27b8cf710446510a944c23925114d362ef8876a67b45dc881874ca6631af44a3532f8d8a46e2769c21d1da63b6470a889b1dcd4ca65518a83153a30444fa53278a8614ec2de5323899613245204db1807600fc6d85319a6324c4a98ecf411c4e108c7985319aaa61ed21f6c3ed18414bfe38c93a705dd498e9318a96a5f33cbc71284231e3d4b8e5478aa9061227da970c30916654b762008edd043a510a76ece151db2103476e4f719d1a) (ReplayFast.packedGroup 6 0xab471e83ac83fb0f4424891c30b8201eca038079230a04f4247847103964a1406a8ea5183e07dc157853d0552041c08581fd1972335c21d4ea58b82396e8e89410898715dc35284c2973741341574a478b82082ca4f8f271e563b54a328a4725312cee9708bac94232e6c54e49a983ca110a476ca11075912b6919829127fa2cea049c10d012510ce3b587610c2d024e04984ad1cb50fbe1f780b507de10cc27a8aaa8867072c1f78ea500f601e4219843511da26a2752c141028e10d468b43ef9d4a01ec1f78f950b0202dc0fb43ef9d4a0d2c7ca807b03ee077c03c843303960e641c483ef2446051421f809725b60aba1f7c38907323a94078839b069601ec7ca81f7273e4a140ef83d107de01e40e5849108564614984930d04e63eb4706510393e2440a986c433055d402ea4f900a9c7b0a7c71e5309827a4c344a74e4fa02e393c83f5103a0160b3453f88f116a22c927d6c319196e1a26083868895172a2c54e4f9588660aca752c39d01f11a26048868899334a9c881824b0e3612c250fcb9b07a62cd221dc3171972287c66c43ef8ae64c220f2d2ed03c9035695f912101aa32642a1906c83cb07949ad81cb07de23944a64433887610e421980b5155510ce1e8857d0872051c98483cf03960514097807b087610cc34f9407126e09043528ea5055a307c9428d3310460f44a4f8f95143e3eb2752c57d028e0f4498482ab2556051c03d81cb028a501c49b8241015201fc097882301c6527c7ca8ea51f5a39146f5856101414c268c58380a397059c8e544c3a7d251ac26152e194762c2c5ad8621231d4a66a328b9ba8de2eb2392c7251c012a2e54d84c113e91c9623b8a3709822e6a320c6410e490be617c8307151528a651494208deb1bd474685611e953a0e7418cb89f8b3f146ea513b9e92475c74b428ba2f240341454bbf9f1e27120adc15b08852ab627f85030a0a2efa43cd13b10f22ab28e3cf311c4e107c79d4e0d8a8e374c4788a1f1e550ffe1ff8e0c9cbb1d8c72e509f8412251a674c2ef1a6633a2070c28301c12a264ac8a889c2f56c4159491b873e0e3425947c58f8a002403b48e391c6385a232c1e308c90fae48d83ea985f0874617501381224cb231dc63b26f513b63cc84ec9f7f501c94c414b84b2052a7d4c06725c127f631c89fc8f03143c3c04ec58f3e4e8a757c78729c12abe84f8aae92f715244bd4973a80e25ca724c1e31d5d25860f08960931b4c244c6414d8f1e053215ec2bd2b251f9e0db87e690a30cc44284e3d8396471a70bc6bd20251196232940c9b7707946dd48a5844a2292473c1e51c91198e2b886628bff239c2ff4a4f86623efa4b8d40712e127fe4ff8f1c927324e49a944c39bd24f343d38ec4885f10bc52784c29b5f19243899243185118167d48605043a385a0c3cde702ee05d46d74019a8d637a400c415b830e056c0b083f89bcf38f47ca81731bcd3e7e8148f9ea163407c85841ad835a07aa9f6c10f21a130be36a8c2e8d83151436093eca8772514832491b8ec6246aa11c00522ae14b29c3cf0111be3d6a2f7c0630bdd374e6e98e271e6a3cec02d8f369cdf1f4c3a68e6ea5ff3d8c719840f1eed4b86141820aa51723dc4884db98a461e9a336c66d1b71498e74b92b71e9147e65ca85ad172d1de63bc8a92a3e7382460c8e2881b7532406d80df06c510c621892eea33b1cd439d881ca2fb1d648be513ba2762a4a144c903051145a60dd851c927f24fc8314b799b263cf476b821f16f145163958a40a2132e5c54b85ad17292f365e6943f1ec210147a34d7b806e01046bd4ca5994a2d8253cca7917313fae30a88da994b2d6c6528a249b8705c46e1493fa2ee53d449f94b505112de679e8d931e622de476b4fbd835206840c142a7abc60a9a755ce9725ea3d225c8ce971ee608946cd42a7927e0a240d782a71205236e46d8b9125c20b6418188da9cf72d745da8309147939be831820b041a019c1e24e6b89ea4daa3c0c7810f0a1e3c5e949a581b22692734c10717ed39763b285a093fb0d744fe4ca592022cca5edd28b041d121e2438362972345145b04aa99d564c147dc4a93a2d22a9253cc4bf172129469aa943125fd29360b084b2898729442618a4c804f0e340134a1d837e47c2508c10d1421246e3b587730eee1d5a48bd3fd0fa61d3234bcca525d50c2e14e913f0ed60bc217fc2ff06162d22302ce7b0c073fac735840b1cb9066648d8605192a066434b8603028e124c238891707a229b24fdd1f3233906b62ef82e9035a2fda48bc9171237183434b49178c0a0664a03879d224a1a5c2bd8e690c0a06640a3848b17b6501c6e3879d224a1a5c2bd86e90ba639bc33b83c915251a5e30281990d2d07f600a8023270e07da0ccc605028e1bc42da81990b6e50ec0fe849308e227ea404c3d10c7e27dc48d89c5122e2a9455491f915090fce54e8a8315462d444fa41fd8c0a051c37886eb092612442458199256616dc2da81fd280e2f6c3268d510bea1c5cae283f31a3613ec93c8a1d1012286a4fdd2b313f52026527880904363b824fdd4071a364dca0ccc6510c0a051c378849109161e74ac9864d256606648698cbf26420054835904721a2498a0ccc64d13f618140a386f10922122c3ce9593280e0c7c0cc811f0e89066637594071aa216dc2da81990bea2abc52f419988e2)) (q (ReplayFast.packedGroup 6 0x1ec03c8751192a124c24586cb00fe072c1e89185129e2f7c54295930d7a07e48dc85390a860d34196896109f61bbc2868a1b252e03447b98f771ec638cc7a4855f24e92a163a88a1f01e201fc09e894f00f601e48c28a5b079603d464a849301524afc4568aaf14ba2a12557c61508752a1609e894f14e70eb43da827294b701fc0e587510916287c07883d114b629547e686f12586434454b4a5b9222296a533d2c714c34b9c1584a5b83961d442458a1f01e201fc09e894f17be01ec03c9185092602a44568a5b073e297673184fa94b711c454b850d0cea343499448ada5ce22b250fc0a9016e03e2472c2271e3d1d4603f81cb07960f3c24a81310ea20c641f78361210635840f0894b021e23944a693ea8ea30f2c03f83cf07a211c43a8807900f603c450f928501ef1704a4f80f6943f2a745508a9513ea2a7c54b891114ee13fc7ae8b710c3e4614357888711262a0c41c92bb20022a8c8fa8a8c93db18541d6931304e526a615b8a728fd72d6c3f58b5292a72c841658b5492130214a8048b993ea28fc2d68a3c8fd728947368b5c83ff0fd415841fd9c4e3cdc2068f3081ab07fc45c40b38b820b3c54b91f91e5502a6054807b00f211c403f81cb01e203540ef8fbb183e36940fb91850a7a07f42458493192a4dfc7e690d1016507f61e780a9027a01fc24a81fd25820f2c4a941fd83fa02a403d80d503ee14f46d28c1f1f76077c078813d00fe298418a90e1129e1de427d850d15c107f6054807b01aa07dc29c81df01e204f403f81cb079e12540fe92c1229646e44a9894f21063eb48bb41fd80fe0fbc942807f015201ec06a81f70a7a01e407881df230a369460f8fbb027a11c41e881fd21a21de46448cd9196a0874a08477980fe072c4a791ec83fb0b3c4d480f7943e3caa06ac3d101aa47bc2e040d5815203c409e807b00f201fc0e587eb0916124c64a80d501ee07849609185129e2f7c3bc8c95092611c40fe88ad1ee21002456d2c705651de652e8a6314d2299452d8a670382322a07bc0f108e247444848a5d14c627b453491852905035605487eb01ea04f455780f70ef207848e580d5057a23e23bcc0a90fd6474407a81e5280a04f407a8aaf01ee3254249848b01e211c403f81cb2396253c5ef89a921a21de4456839f11b91de634d877893532a945478cd115091fae1e780a90fd626a418a92c114c126a61e589a894c30f449be807f07de2b0479549a981520f443f5937d00fe125409e89a912a703dc078807f12a526a61e891d114c11fae94283cb00fe02a407a813d155e03dc24a80f10fd6254e0f094f52396253c06a894ba5ae420a3f5c4711cb507961cd88dc815303e40f287eb015203e23f5d28f0fd6325424980b091ff1c8459248ada94a23f4a1f47eb879e1d4603f8495026244f2059cc6103f902a60e583d1015202cc4a993ab0ea1034621791fb0a9a2c4c5e38bb9178a511431080d0801f003c42e83728e43132c478466f9f3a1fac72245b196ba511c5d645498de217020fecacb03f90fbe9a995930929044638f811083fb2bbca238ad483132b049134111a46e4a9a077c091020e0b9c7c040b188e25042053c10705ce2fda03fc07f0a9201ec1e885b1014e02c40fe8d5e816316c404c854900f201fc1f7813d280e252c07780b1031207a408845b18a9201e40e5807f00f6257a088c4290221152607c80b500fd15063b1876b0b624862261c563115910f6a0e8a5e80ff01fc07a807f03ca051c248807f07a21704947891112a50e4e24294d483fb15242a085bd251507960ef895280ff01fc0d780f1227901fe0e581e5244601fc8e1807b03ca501c1f781cb028a06c40958131126e07f434a84c307260aa41569565071a025a1c9c23b28524d541c9843c8987470c03f92ab07de07940e58145025604c4a03807b126e07f434f86a50d2a130c1558d33293e236c78e44c384ea0ab411d82a883fb19bc157912311fe0aa203fc1e5039653540f281cb24464aac0f2807f079e470c03d94a703960f4440282b3028a06c426140a1aa5e025a03fc1e50396488c8e1807b03ca04b41f781cb07a201fc60f81f7100a0abc220853d028a50f497681310cde4a0440692ab148d01fe95591c300f60794a0383ef03960f4407188dd100a05142e0937d158224dc7588ea71bda391c7cb807f01410796a0383d1090a123c24891c300f201ec09e918503ca4a140fe872106324e044a7839f135215dc35287a70c0225f4a30820517b526a61f789a9055d1c860fe9285238601eca038079230a12443908437085a1a941e885c1071a3832390c1fd238601eca038079230a0fbc1cf8b9a83fb07948e1813d280e072c13b827303ea07f418c894f1f5a41ec11c8e4e83fb0794139827703ea4a141e88491238601eca038079230a04f424783ef03fa10dc34a86a50f4e1c847df95b68e434b0495f849b129e08e439041fd83ca09cc11581cb250a0f4424891c30b8201eca038079230a123c23882af273e1e9c88181fd0877236c4ff41fda5820a1473441e587a212448e185c100f6501c03c9185091e11c40f285e5294e0acc2bb86a5272a51ac00c88f92372474494e41e587a212448e185c1027a1214a0383ef039607f418c894f0876307c15781e51f5a409c9be83359c6a3d2c6f08f791eca0cd479e443b83fa470ca0383ef2226) (q (ReplayFast.packedGroup 6 0x124c238807913be2e4c07e88931072153c64a8b5494af08442a2893285f30be49a146c185421b02523d16f08822e5a50fc07907ee0fc422d90c08d0b197434249afa80e1a6c7fc499ba1e63acc80a49919286050a4b0cfbb0281257e2be84392a61253e1cf8272929b088408c49498ae24caa498c5c11c360662496c07928b123de10a929e91eb018c448455380c601f211bc1df03ea07cc11b855325111f262b290d48703266c1c040a58106410c3e488a921ee02941818caa86ff1d5c1bf48ef810a491490b920291d3466c87148ad95020f4c5434135a80e04d491c487f8ec657b243cc1ab2569207639e87370d362072436c0bf08d5166e39e87370fee166a256c4ad0e9920a602280f50fb520363a693fd0c7a3b34919464b878e1ed20f6c87f068d00ee01d92f103d901b60d7806c88270e7c2bb856f0df615e43258413088a2e5a325c5770ade4a821ffc64b08320ffa325cead0806382a2fbc7970ae21cd42fb864b1bae166a400c0790fd7011ca2c477982a246023a3c39f0e8d1dde7948e251ba23c7c78688cf1e5d197e0fc9258823b197c07f811c8eeb083c0cc4513975a144c5ae42338b9608ca3a8c82922851c365a689308dc315c44d746898eca47f2331c879152518ee81e80e68c6f0f444e146178036004c03ec07900f9149e26b83e91322149c3b593b88bbb19f437093ba82134454084814483db00ec0f645d583c624dc1258249120630122d7c9e5013e28fa299c6f10cc512e6612869688d713e40c5445b802a007403e43eb91f2358a1aec35d07d5113e29985ae887f2a6c54b84c513e90e1e393852d1902419a1c2c4f90e950cd62ef824885af2d541828a348573286c79d424196ba28f45d3892d176908fe9048adc84530e84a5241e5887e0e6422041d1a8ee147ca5241cb88b63f32095c72b089e3df207ccf750e523dda05ac775283e07aa03fcac715bd01ee2b1855b1ef501e603f80b501f201ec03c807f0396257a07cc0f9016a01fa078c12b0289035e5c98b05164208a45aa40a9988e390a050c2c1265e470204bc567234e4ac203fc0a900fe06c4909407f815201fc0e583d1097201ec07a80f1012e168c96185c114aa4c9c43681d10d96035c7e680a121a608fc2b886e70dda261c9f894611f7e07ac380861703ca4a5c38685dd1dba397c10a945f0ff22094afd82d505ae0ae446e8a6514d6295c281879111d108fe25c8097014201ec86982b283cb2374096cab714c5035e098877908d5028605084b9039602a403d83d1012e21b46a18023264e295407a80d70ae2261ca3080f705520ab207bc23b04d9035e15980a1897203c40e580a900f60f4404b886d1a8607449938a550b8201fc2d185752936261c8c585bd28c23efc4ac80252a8e3f34050867505560ecc6998801070a0f3c12084bb01ae03dc50d89531e3903de46d87eb24422cea06bd0ff265102861e884b9012e15d44c3886d264e51840e580a900f6350c0118a550b823fcc68540978152072ca6a84b9275e12e407880a900fe072c04b813129ae41441c392532baa1d8c35f9277274e1de447b88f4812f025c25c80f500f602a403f83d101424b9c822857d0df607949be93d31ed9028605481cb244612e407a80f1012e028403d80a9025a072c0a281a702560acc06b8eb321e656ec3479407055a350c40682a9257e0bd433b82430aad035e05484b901ea025c07880a10396051409582b3034e01ec096928501ee501c75e80d728e103de1e883cf148d028603d807f0396307c81981f70a7a3f3405486fb00fe0f448b791090669025e05481cb29aa025c25c807b00fe0284822857d0565028605481cb028a04ac9118097097203d403d812d01ee17547598949257e474433b89110d1e350c1a1823f014209c22eac0a900fe12e404b80f701ea3734156857726ea327a07bc1cb24464a1403f83d10df618ec1584097897203c405481df012e04c492995d50d7e1de204bc0a9097203d403f92e703ea4a140e5807b03be350c1e88145244618dc95f8689055634cc07b8eb30d1e19dc2ab823f012e175413940f787a20f3c3a88b8f01ee2e823a8c9ff28c6402a344c6fb055e18ee8a980b28c6f08dc9a244b98152051a21dca9908ea2a821c3d1d324e657521bfc59706cd0af65ba8bd081a3185473140a9943e1d4464a8493091602a403f83d101a20c6418b88ad19760af452a86f119c230ac1bf8c8500b90dfe9b48ce0857b0c5c07a847126fe19d41bf932911de0af21bfd2c1062e1ddc196843a857b4dfc33a877725821dec1e593590b420c5c07a8471057a4ca430a84e50ee206ac18d84b51646490c1fa837f28290af615e860106850af61e580f514ba29ca068ca1f0ea20f2c07880f5027a01ec03c8493015201fc0e583d1036a0344a039185129e18dc9618a55264e25841c383ad09f612e45f982bd251a526c13844b9a9d212e231bc1cb0ea2122c50f80f100fe04f405480d1280e253c03d81b507964d6407a84930d1225345f9863b251a1d9431b88e2929b501c1e580f101ea01ec03f81cb268a08dc3da894d020e296cab282ac94b729741d6468987364b9c533868904e103461e880d110da1d4406883d1264e295450f813d01e2072c0da80f500f601e40549185129e3fd413989618c2a51a44be88010be9034652d88f70796287c07880f5027a) (ReplayFast.packedGroup 6 0x1e422d897887cf0cf483543a981f601721d3c63121ba099429791d887231ca42ac431b86365274113821b1dc50c6e6c58d9d043a527218cc54b12ea562a18bc03b16250c5697382ac85b701e44ef4297a6fa22e404f8ef90af216ba14ac2cf154e2cb4ab38b1484f70e844a742458b120a52109cd9f1ef23df47b391351c6d08062b385611ef107a60648a5283631b5471c41ab81361ea20d1c56b0f89060e0b9800481cb0774043c389078900ee65a808719b200ec0d881a307020502043c03b0362068c043849d0281021e0438cb318564bb46648c890b1200ec670855d0daa1a1420788c30fc232e49348bff074e0e441d483e6810f3224149803b18564c840438ce10ede0fec5304087807606c40d1849c80774c84038818317fe021c6538c89196a07a465982b7007608745fd85a30ef61da418c831b062a01e489789a914ea29bc4df865705b609ec0728a7c8307322465a8245040233841558099007608740d181ab03061ffa100ccbb007a32d401d855f191208046178cb311464bb44228213068d091665d803b191232d410e831918ae30ac08c8cc925da32cc15b8a76810f02643e0403b810e32ec644831706320c6c66c8cb9194e4c4c662803b23d64ba4123824519ba2ffc2a58023055232cc14b82b719690a5e131831706320c5455e8abf05f60bf4477403b849e06c40d182970076051214bc0bf10f100ee03c8cb900760a5c5ff90dd17f500ee65a8c2b06360c5c9898cc519761a1c5fd8c57249a15b401d468780f20c6c18b9313198a0c6418a932521ba33745ff88f10f6a1bc46704087862e068c0d58315010e1a1c66c8cb919ba206413581831fd520660d881a312c11a1e11581a303562fec7418099030609b434340878bca08ac0d181ab010e09bc5fd8f030132060c343ca01052f1a1c6154087985632e465a808719664bb40f482ab1992420467040878456179465c90af19761594644831706320b6c15b80ff157a0a5c53982731032334c8218395010e33124d4cc89062e0c6410e89a8984b03fc08a4c058e6e1cf42834bf38b2a4a8a4edc77d0df9255e22b9332907f159453947b584c617240429053242e3fb2043c25905b6021c11947af82e23cc2385c3ad07921ed22acc5590a6a130a343c171197115e62d689e28ab3158c343915b20e10a0631082808933364478f8f211e5654246bb4449867a0a3a1c3c545270208420a5c14b1afa01241c0807d1c6a018c70a821d1c49052e2ac870b1c6a15e41cc8e3303be013c9738da507f64e7c127936b107e38e43d783a921960e440578e3701f238847168e270ac6052c224838713b6388c16c86cb093253c470d8e2f12ae4baa41fc69f1c4a386c10d8e148f5f38cc713854722891c2e1138e248af316042b98e090af238d22acce090442389204bce31012e38a42ac8417231a1c2c2bd8e371c621b4c04b8e29082e2fca385ce310da6025c71484171c1234bc41f87af0e1638546028c511af9025e2c08e09012e15e611282191afa38542a9c0490aa5025e72b83991c6615e471b85811c12025c1ce8dac980b30946038e0900860cfc33a8c051c4a088c9c892cf0ff238ac45888cb1c5e434432e9310984b301c7048043067e19d4a3b8d2f108e1ff49c88e24980f01e4a7d4c058daa38925f9c52d0e52389a5efc557127a174c3a44bd1803a005403e47c5807e284c96887c50ff513a627b84e928611de63288dc4812f159c04b44c5898a1de2256c0df0959293630a8a4c87db15141f64463833e118a59dc799167501b63b9806c8a4f1204293416382c6492a070c06701c1042e0859012870301e41c04bc7a80e07e4644879724592ee6108854503c214e4a1d820a97370d2c6034b759fce11120a6c1bf02992cf68568b3c895712ac823450ba80e142a228d40708a129362728dae87db14f41f64463835e118a4ded2c126dd1dc60f192888ecf15dc78c44e380f226f20c8cd2902c2138ca03909b06f21db43b88a4d03222dd41e281c3280e476c3b380ad2b7d2dd60d091db13492dc627793f48807394c7e8840d08063ee44af8fd6969b0d846ac4b3b8e2650ba598c0711a3505ee742817b16652c8e0e7923a96434f9c5994b13811e09220c3c1871bce37ac0b88e4495df2ce45544adfab76324c8224acb9e3a3cf41118e8a9407062c5014895912a1e2c3c68b5a912b2ebc3c98b5e81cb1e4407240a380ae159410f80a2812f021495888950b92098401d84c7012d2b1e024807c956f17d40a34aaf92ba01f23d6c277049119961c5874c88bb0f240ee43eb80b21eb4969436583160faa109d347185501be2bb806f0b3e0d9c22e83652616078437785d30aae199433492110c7a084a549c667039504ae0d782c5201903e679f812b01f104de09b82c08817102c7cf8fb088172a4c7d2840b1f392a4e81484071f312a1e79d8f1705b63c021feca8707fa3d1a543c40508223d82542c2d105962cc2540c79d0df11ffe644831706320c546598cb9056e528453a47099d2e377c1308f74852b087c3ff91e082a71c2414a815294e705d4ad345f78aee17dc8ce4a678386299c0a24a6b94d6107c20c8f6a94d738c42088e3287ff0ffc75f4a67a80e51447ac4a65a80e250a531d40728a1297604292d894b7057c0e195cb072a457a2a7d031025905660e181590742457a07ec4bb0922)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b2c19681190df60aac3ef807f1e3a3cf47138acb1d160b5401f80d4823300ec35e832d2b260e9c0318079100a44fc19d8ef5091617bc44894fb24660fd4159869d0dde4164099811900fe139c18d8bda82333cdc7138f311596046474543a78d7a44fc19d927d028e11c41d3832d00fe3c7479e8d93044e27ba1d3c1470603564c37893cf056501fe180807e86374cf41ea431786f21d3203fca01159e01fa178c59d213d0a9659a8a8c852b00ec55b42898ed6267a11dc6930d46155a0b1c4cd17dd056e241894a8297120c35d925c826723746b9410b8076115c47e40fd85ce14246dd40b380c2474204bc7af1ba9018604b92590636011c03c806108b625e42c240618636011c04b849d00760c6c0e790e5012e49640238079280e51640308dc908b601f455787db126e240c14487730eca4fbcab283a720f256d49ae80b30a3e0eb4049855881670c6c0238079280e372449b87a4812f0c6c04b80b3026601862c08047158e018408540b3812e3694059958701fa093c9559407220e0e241ce839925ce062c1fd814b0a8e23c46e88f2317aa3ca2099c133012e369405980fd0b020c6c023892d00f2501c1c48ac7073a0f546e4805f00c209cc1e28145047a1db431a819d054a5052099c03b012e369405980fd0636011c03c813f258e1f6c15782e7073a09ca085c1cf1ced02ce07e8097255627fc0598631021639841cc8604821703f40599313012e0c6c023892d00f22b1c6e492e700be0184a1283c507aa2e6c3d240fd8736025a059c0971b4a09cc1ce80978636011c17880b3294e07dc29d92ab02c6025c09f813d062e15e40858df102fa3874402812d0d0e03f407c410b80760bc405981630636025c09f804703ee14ec09e83170af24aaca53807902160b6414e823b011236eca9c805f0a5d042e01d82f10166058c18d8097027e011c0fb853b027a0c5c2bc853d294e042c03c9407052a4d4c099856b011254e426e802d00be12540c0815a8ad727fc813856a8af30fec25c90d08ad74df47a58f7b1ef237841c88e34852b0c6c03c821d88b60aa204bc31b0166058c17892ab13fe011c0fb853d0df64a8404b8a05038603c45d4409782160bc4059831b008e529c0fb8163012e51dc95086fb25560a7414a83a10889025ea3b92a10df64aac4ff80791eb2281416c829d047608ac2b590a921f2025c10e8dc3141915ae5608ab915ba273c2e18af48477409c56090e882c70bc42bc410f807601e409f87da816700ec18d92ab05e2042c0238079280e51642b58163047604fc2bc845b0fb605ac1738273053a0a9408785af01664edc96445af890a0fe49c5423b85e24a8437d81630ad60c6c03c804728b24aaca03857928ee07d414e8295088a11044a7823b16da24dca7993d882c715ac18d804705e244bc3188579015e0e8407c874b294a00ec9559407053a058c016805f0d0e11142d78dbe8d0f2c5c5b79569165d16be24285ae8ad70c6c95589ff05e2042c02386870ad602fc1d08579294a1d2c50d8445091e110c0fa86730ed115ae343877b04e60c6c03c804728b24aac4ff82f10216372403e942500be0f142c28b710ad6236a343d2ab13fe44bc30a839f0c0b062c46d456b8316147c0fd42f18636011c2bf9599255627fc2b582f10c0a1a1c31481fb11b51a1e18d8047021615fcacc92ab0ad60bc430289ff0d0e236a3bdd313071e09ca3b4c03b063601e4a2c9407027e372422d85850fb6269431a871d82da1ae61bc83c48d0f0c6c03c9459280e116c2c289a50c6a4dac1c583c48c53124c24786a88c0b15ac18d82ab202e011c955857f02161a9434d831b00f2501ca2c845b00fa02cc02f92dd2666555c2c2863513fa55141e2458580f20f52178c56b06360aac80b80472556042c302955b05e21614ab28e630d4a4e9c2ac46058636011c2b5857f00f2501c3b5876d0e3a155ca2c85a08b0b0c6c03c9407008e0aacacc8d33126e15ac955857f0216556c178819d19de18c411e814500ca155c2c286770926178e31a83d48b0b405c4ff86a907f652e42c2456b8556405c955810b0cce1a3c34a8559a5ba02ca0fdd4071c81042e2b585790216156433986048217042c897856b13260c6c02380790af201f402f9459038a41e431892b30c7e527c0fd45af82d64d6c7ab41fb80760c6c03c845b1e563b547978f1f1c4a3cb477d8f2103b2172c52781fb167e196432e92a11e520aa47928dbf02d610a4a18456b863601e4023810b225e51640e290790c62501c2bf82ab220e15ac2d78f1f1c4a3c3471d8e1e8b5f07149d892b3280e0b3c34a89410b420e3c2f1410b86364acc02394070216405c2b585792b3227fc2c2892d2972441c6e386770d1e18a22c2cf2b1e3e37447128f0d0abe05c407f8d808af3226c2c2456b8ad6156433392dc8ad7226c97c455980760fec18d804700f2501ca2c845b00fa017c2ac9477021e36fa2acc57f2b3255644b3860b0c52499435c86a8821f0fec30293652949042e01d831b008e01e4155810b07f61814a3b94a50ce6043c1fb813f09521f6a085c31b05564acc023807928b2116c08592a10df6291c5878b5f172e19ccab48b29190e50b2085c03b0636011c03e805f05564acc6df85591326071483c810b13fe09cc8138ac11e5e3c7c6e88e2507223cb22acd5ad0635025e04b8e38893b) (ReplayFast.packedGroup 6 0x547c62487b51a29244e1c58d1c88f711ec65e891199c6108c616490f8a0a140c9d449038a0213fca8386d786f22e9223dc47b07f60d8c97383990a0a31ec84287f310924b2c481447b87f6338c20e842106c6338c3938563197a0e249738505184630fc1308d36882f021428285012a1a24d21b1c4d119bd024e2688ce3082e140c27f8d67108621cc23d86d71a11003622b83bb06c62ab404985250019240e1c48d4a91370e2c6964683882e1a0a268c39b1136134461b489b9136338c2b4952d0746300244dc4d1071a30fa268c39b071a0e8c671850109fe244c2688d1d0846243a341c50309fe1a0a268cce30746226c1c6839b122613442ae8903126613442ae89131206244249ac50109fe543a489c50109fe3024211839f20fa304c421888109a605d460144d1926a244c6048c0d182e15bc328839f20fa304c41e8843109222041bb84d117fa1c8c9ca4913926a140427f89131a3a243e1cf907d1a96243c4214935884624ce210839f1a59244e488856911cd244628084ff073e5454a9a8d2c921f05cca9949038846239ea8a885324b5228e36b847a91370e8c671889b04ce3004654839b197a228c20e839f19a9228e2b488a311cd23f66b388efa12e4c0a473c38d198d1a0e3418d66914754dc92d489b99c6093c62c839f07363354a458cbc90f321e45ec822718fd21e6111822117d5134628084ff09a121de28285032a0920a6429951a8d931b2417581ea903b00fc83981f0903306f48da417f808a05fc2844817839e31ba2ffc1310fbd0c2e9c0830b0bfe44fa2fbd4070bed1ffe29d82ac8fef205c35292e7102e1ffc352953126ea1fda2d0c5671a3d00ee90c85a100751fde3fb84ef073a0e6c09947f7902e1a949734407a5fe1fdc71784071c71205e48e92e70565203650081b9036e2722402d1cf006a4c7a3ffc60f09de15f43a547f7a5fe10242108f68807700ec5ef47db807624ca3e2c03b14ad1f0601d8a928bef00ec2fb459b8076166a1bfc03b06fd1ebe01d88288f0300ec40e477d8076266a3b4c03b101914ce01d8532814f00ec05340ef807603ba0e5c03b039502d601d80b4895700ec25547578076205a39cc03b16e9060601d81808e6700ec61e44638076118a370c03b18a51b3601d90468d0f00ec820464180764e3a318c03b179d041e01d81068c0b00ec82c4433807610ca2fac03b1f99129601d84a48bb700ec3ab45d5807636fa2e9c03b1f6d16be01d90068b2f00ec81d400d807600322c0c03b0b2d15e601d88768ad700ec607455980761ce22a6c03b0be914ee01d8bf6811300ec044452f80761fda284c03b0fb5127601d877c88cb00ec47e43b3807614220c6c03b03190c3e01d83b283d700ec0f541b5807606d2173c03b20090a8e378842d0dc108f601d87970e261df20d6d25d07d2406a07ec065112102eeac5954a811f023c07e8147092602ec13286f1061e4a3c331895f091606b41fa83a108c906b605d8265055903f605d8265055a01140d680fd007601e417387da835b023c05d813f01fa08f417482a30076011404681e3005a5484031869d068625644ed86ed1cb903f63348045011e02340f18bd1005a0aa40319592811f023c05d830f226e31b41328e170afa15c40e7808d017a03f415692ab035a02cc8908063057e251a0d6c2650742198c1278aee81fb09949558147251e03f498a89b308e240e207ec66304ca093c11a89f107422aa2047c0bb04ca385c63680bd007614f41568079011a078c49b93ab01fa023c24e802d035a041a24ec01d12ba018c51182a881fb00ec07e430f817e02ea0d6c03b03521f6a05dc1ad00f202ec86e830f1c2d10be21791fb0a9a2f242668bc488cb50fc89d430f817606b46368c9b226e15c403c808d24be43740a38471019e0ab414e8211224a40e40e690e527d502ee0d68c6d1936023405d85d526920a8c354857f055906b601d808d03c61a740d681c328a205642328145269a092a0d6c0d500f2023486e925f028e1bbc374803b035a176c89341ad80761a74347808d03c609244a281ad05590c0e181910109390c0e03c89c3093a2a8454f8aa314221e0427f88b92332471488f8887111223042978a83061e1c1418187330e621b34320452f94be244c487881b029a29c224ec079151a2a8c50889c329fa22e424e80991f0e2a0c17e9197097612fc8c38a9a893b2a7c5518a8d1422270ca7e88b90386244424e8a830a5e48846358b3122c514be55184bf09922a6c54b93fb126a5194536449d80762a8c50881bb1172127454682fd00f2270c8cb8c55223a12fc0619465153605846ec449d94222a8c0dd91011171120e0238aae837713340dd911f2186487a1d3c43923d10c6e18d8ae6849b326c7ec408f8076023c126431b813e28f208cc547204e2802066c03b0199035664a803b0d7a4e04ac98ef500f2501c06a879d023253ec1558cbf0dee16dc4aa90d31282174c008898d236d046601d86bd01aa1e744029381067604bcac98079280e0acc34d869d12821ecc08c9351028e19444ba87df00c617bc44884a50e364f4208cd59305661a7406a879d0d7a44fc9c094070de204642a18205048e259c1d1839f06c9046677a80d52b260acc378879d280e4e0434e894111ce259a06ad593074e03542ca8fbb05661a742de40d58d7a44fc0978ef5056a)) (q (ReplayFast.packedGroup 6 0xa8c1c581ed001a05dc1bb80a3035a1ed2051c18503d900360bb82a31802060c28084ff19aa0d6c051817309a621f4440886510860dfc838838d054635040068d5c81470a8c0c180931876565c1c683a9184e31345eb80a3189615c437885930b7d0d6e60081830546024c1f0835b18960e346269071082220f21adcc01030600f428285010a0613fc0b984d310fa220c44087ab0fc6210c92d852918ca0d6a1d4c1ed0a460a8c04983bb00ca4cfc9ac9095090e174c29784812a7a1c4c354417783060ea40bb841f081a35946ab83e51a7a105c1f08d6a882f060c0bb841f075235942068d5707ca34f404983fb180200f437885330bee149c20b87ab107a436220bc093121e355464e41778752060c0498c49188a101462083e518760f84625817710fa10463d5890f1aaa309a1f2c00d05450f860c1855f180200f4477834482ef024c0c18c49075231141fd833f0a0213fc299872309aa05dc61943a987c2060a151c183082e0a8c1d483e18832104462443a998020ea4a8a8849107a24bc0c143a9854611c420b81831802140427f8d4b187e0f940b984d31102210c41d42a3882e30040c180930a0213fc1d48d4b187e351c0b9841f07c2134c4408843252a41c46a68d4f0de219442fb82a28753105c6008183007a024ca8a885911021344341847d07521b5c37887318ca2170236bc1831802239c2af8d6b126a312a341cc012a2a212441e818307f61a0c36b8c4b0abe54b236bc41703060cfc36b80928d070fec20b8183067e024c20f86831ad61b5e29986f10bee0eb2341c1830abe56ba085c45726b20f0c08544d1830630046b28c45083e24d220bc1ed09b20dda1f2c18307ca30fa1bbc37703db140427f8ba509a207b420b84e5073e0e2c25d8c01012619d43ad875509fe2ec434181710e62236441c914325562d6a341c183180230fc62685652a59105e0c1833f082e14141e484ff09a2290c60083d113d2027c576860d12060eb22c0c5770e7617f42c08556882f01e41ea837909a213fc20b81771475105e0c1833f180234447138c33082e34520bbcc0102e205dc62444d189a20e7c0c544d1aa5213440c1833f0a0213fc36b83ac8a4f060c626841f1ad9134628084ff0a0a2f0c23dc4e7230d0f9620c8d46835b149c3b181ac830b1414281818487530ea462643e18a0213fc6a58c3f2a2235121d4cd6d082e353a0d6c76103590dfe20483e286c715dc39d85fd0e6a0dfa10bc5710caa0c3c0e4c49d0b7d06161e38b828307060c61b8c01030a072410b8d2c8393141428081c9078e13645c241c9830a13fc0c18c37180228ec0b88d0e830b54a42828501075207240c2816106c50ea628084ff230e2e921bbc5050a020d8e1e38b8483070e640c58c010732060c0f6817319a9060e1cc8389073631246268c3f2a2a216444081831c4d03d620a80f4842f05cc0f6c50509fe28cc1e38a3a8307140427f81770e5a1352049c183012607b410b83991825085e0c181ed17e2134460d809319c61084a858389181907b61ce809281eb140c27f884f10ed024e671847b012603d4a938d2c83af546c68e40f59222024e23d81d7012600dc43980f509a2338c28084ff06c60ea44338933109221940f683e1071e22ac83e8d4f10e235b46ae884710860ddc46587fd110232bc65084d302de4374641821714250ea60eb8093006e338c2b48ffc83db13446718d3d03da35021b1c4d119c60d8c62441d788f6060c2688ce3181234d41d48d2c812711ec0c184d119c6024c6048d351a5a075c1d4d50b071e34720ebc09308f634b4a938ce2812711ec671952303ae11ec0498c4909a211ec6b6804108fa253a049c1d709a2338c616804103da2fb41d480931ad10ea62688ce3008207b41d48d7111ea328402283e51a82244c48743e5a80e11ec28084ff2ada0f94032954d088645cc2448bc487530114671804103da501c268868311fa35a46a08065027a04fc04483a900590d8e0f68c4c83af338c23d818318261074439804117e103d61b181d701ea2f721b1c47b197a338c1b19523006e338c439847d03da253e1c78d4a83db15a40f6493390ee244e84b907c9157338c2b483471086220423e951f1aae352c69e800d1ac9228e1c78be490e7338c2b4818309a2306c60981ed83da547a438c4d119c635a46228d470082108c23e48678846140c27f887125c911f69c4951a88f7060c1d08c0083af30040c1cce306c6158c23d8183007a45ac1a388e710862204a8f81d71a8a0e2c6ab41d788f6060c67183630ac6239c0eb847d071630fa3dac50509fe2e4c1e38b8088fb00f42b1834710862204a8f8873108e1ff441e87ab11ce352c842850309fe1ed46b288a31a09075e671836308f6060c01e8563068e210c440951f10e6211c3fe883d0f56239c0eb88671a961ed423e486799c60d8c23d81830ac6239c1c58cc688fb140c27f847d1ac91ed6006838b1a7a31ec43b890f17d2301c64e418388f60d8c67187b510ce0e241cc8d4b2a3e220c3f181830f6a219c1c48c3e91371214aea48678f6a338c1b18d1d10ce1ed468e847b06c6134467185050a06226c69687272a3e22044559023195a244c3258b3b06f22f041f48bbc922754fc1bc850509fe2ab41f48bba91371ed448948679a42219c44d47b588f6338c1b18cbd0732141496588591102) (ReplayFast.packedGroup 6 0x1c3c47892868533151c7a289f6842f40bca3e418d8cca0f520add3b31459035e31d93c0803f3e6c8754003803e000c255401f80060e8c4c9400380060e74326801f01ae41ac0d481a10f5e066206bc3a30b6a23d414a876b090e0354806401f87a2000c326801f0b6a0e3c1d0839d08d6035c06788910ee9035e2db80d7280e16d42db854d0e2e221483083a30f3a4acc01280d50922417c3ab850d1e0604b206bc3a30f3a1be40ac92d50d6d007ea0386f1028e01144488dc91abe033a001c3cd07420e7423583a30f3a501c12780bf017a02bc4bd84af0b46193400f86f10006190437382170a5e063414c871b0dca056c34f8c9507e210bc13782ab17e649440cc80710572035c40442b991b6100a0adc97b12e61344145401f895e0e3c3ce801f0df216dc1d186b7219a0aca00fc3a1095e193405e80bf079a0e74235801f0332501c1d1897b0b6e153438b85510f3a1d0c95982b3219a4f84157815b053e4d6c39c850d085e0ae200fc64d0a9a224400f810e89a3080c99844af8746264c255d407074625ec3ce91050cad121e3ce94070c6645848328d51211110565358e29082a3d1a23ec53b055d11ae1e494f5073a0664886935909164d445a78198889b433c125441780be0f1201ac0351afd10462118e9c881310ac22684ab0d9a15ac3ee8459095d1016378958b0ae21024202842d1cea164c44d8d5510d20f4422d843708220ab415492a7055a04fc43485910c5e562c32a86510d9202d413787af06c91046208860d1f75104615592c7080a10dc21684111e523c7c7968f0d1e4a389478e8565020a29ca208cd550ae21bc49598869293d102635284059aaa0f4437885711cea562c6e4845b017618bc2c88593047a21a409f86ff1da20aa449182ad09ba011c0b6850887cb09dc047826e87c7023492f43e18ca2247c4d78651028e11741f083d108b653c48fa8797280e0f8c2b8945d0b3621a411e8591239215ac8778f45171e0b3c79343e3855e21fc863907922a90f8635282af088221fc905907925d50eee2b8849d0b790e16283820e86ff40f485a4377a80e25021b8c279002e25120aece091c6e097c713408988d605743498371055a0ddc27c81c3243244a46fe9247225602243ed8045128e018c163437786e20ab40e1815d0d461a4ca038741225237f4923912b0fb64dc42fe87668203040440e437190da0574726846a8003000495d436f80021eea1aac0010fd90d4e000875e856f000444b42a38546426474642a3808600fc7144287850e1b820c2ca5d20cd05764368185280e137415181c31eb239e40c582af134e0acc93d815d09ee13a40239033005a21fc731806512450a8e0c289a71f760aca0c2c2b3225e0e120c1c53f27e626845b089d9223e325c4448195244903d6a2483d101ea2ec44f08a3b16b62b9404f8787237a032c1e48b8681eb51241e880f5099a2bac4f38b61013e1e4c8de80cb07922e3207ad44b28920f445208a01137628947579447106e1f5407a80eb021701c41ad40f587a226ec06583c91465028e5d889e114762d6c5728787012726ac0ca87e8809b01345d88a3b099e2e4a026d323228e2e62006c42d2665000e2b8852f0aad00061aa8ccf0306000415180930ae2164c37885b901460004a0382a30b26024c2b8800d0a0a140427f838f079a0f246108bc280030004006804d00060e7468c40038002013469f800306e24cdc634404d82160134001818501ea341c6ad894d189503d60c2818302160134001800d0a0a089415b83531a9603d41d18d6c86a7332c2028c50856f0eec54a418582160134001837118fe31cc1bb8c228217000c1b883550a06042c63b8c7f18ba115c1138a9882170d541b8800300e2042c54888cb11f505de216895682173b0c026c00306e2024c281836f009a060c6988c6319ea34b4112810b1a4210b422b895711960fd4648925519d60adc53d410b86de0134698800306e2318c112856102ee040420492d0809b013400640a381261414281842d08ae2e0c1e384948007028c1aa8001001a024c28081851a062f8467c8183071e341467e813f18620e8c085841f1a1233fc00183e2830b028c1b8818517b221e40c18be90aaa1fec4228d2f083e2f5a0c2c00106a630ec1bf83710002028c1a98c69001a241c3fd884507c2107c0c243e181464a541bfc001001a34fc07e8bea81470dc4049836f06fe4b1c63180a310ba30dc67a87fd120e34c21bfc36f001a024c4af8be286e30dfc1b7837119790ea620f81751a710dfe00683a3001a337c1c78c2d198e010423e83a1083e33521bbc40d2a2623821b8c093001a012c1d3436f86aa00341ce8d2686ab0d541adc471028d0d56151835381fa0032151c001198106161d08d3c81eb20a4af74007a1ce12da000c007030a00341d080011a4e34b405188551096243c6488c3701ea23d45f141d78bee1cd418740a3801a0e8c1c781d71a69001e0008185001a024c1d1838f1a6a3474a8d88551096243c9818c911aaa34c2000c001109a1eac42b883d000e028c626951b187e0e3c00640078a0a1404ad7852b0aca0dbc051800d071e353a000c00d0a0a1404281887706aa0d4c003800100a614a41a2883d10920dc444888a3001907b647a80b2830b0e74006404d809a0e9c0494183874200320bbc00d073a30da051c3a3001b))) (q (q (ReplayFast.packedGroup 6 0x29c2bb80630a660dc4374844d00f2116c26a849300de1bbc603860d07aa0e7c013838d0352037c73784b313662f6a053c6150aee018c29986010c1a176424780791b9223d40f0828d25561e9c05382e68a6707842a2854b04210a3603187650eda0dc43348532814f301c09f826d148a0ab4141828d014e17522f0c577086e1d042ec45dd883e34e22d7c06311ea301c39a873b0b5e141ca0387410aee152c72483648a97152c334907a8bb30e1c354454fa89a374229dcc97223e06544d8888886170c2ca0144d38c16412a185c6c50615112638984e10f350dc61b8948087ff1c0c3974335811a503a180c5d91e4d0a3e0568d5e84a70e8ca1941e38642468c28041df9c0a094c78440a980f209d4054879f07aa1bb437987950eca0e04365833d03be1104ad1954d078a0e2c1bc8aab085e142a0efc07901521bcc13a86ed14aa116c1c084d3004a200415940a984ea295403c845b07020c04054869f0882323c26940a980f20c0413a8a551b92116c29d869d07761a6c9f889872316564c0129115067a177464a80a903be0a3c19a854e83bf01e410c8dc920de011c0f1827303be142490081cf0e3e13ec217854714123b82054c07904320eec6e48381015241bc02381e3179a09cc0ef85092402073c38f84fa81530e041ff80a91cbe01e46e485e108920cd613b83348bc33b7413b8db5296d177684380268a770c04a038275264e392c0d2430184ea1bc4180949b05650c0603c845b04ea295426a849109261bc41c086cb0a9a0c0438f81590e2a10bc27d850b9eee38cc7b18f49252e15a493a430184ea01e4378845b060211f213ac079280e1e742da85b708b609d437886eb0ca21934123854d1f1a1c5c157853b016a21a406a8c0704e10c66023810e84eb09d418c85b50c820aca13ac31900f20864328845b0b6e16d43ce827501aa193428587fe863301e410c865108b6501c8378c0712ea0c64915959305520abc31882728a9f09c42a745db86f60f122c6c79519ee07aa043d407010e0f522a4d4a5122a43421f6c68d0c6a0c3a1dec6f12a950d2e56d83d113910cce3c6878915b507763c39551124104ce1ce8549026610ac21a83891ba504ce2a4813303ba324c2a4839d27c60e6409981dd0a8e28fc0ecc5db1e7104ce1c48133082e2b1a099c3af07361524a0383c1077a0ccc1a5839d0c6a0e641e3865907da1a440998381180e16349f188231fb637cc7e08fc91de2156c2c385c925960764902458d8cb20ccc1cd85491fba37d47e58fc31de6172496581d90b1a1ee43f785630d2a3f7a1a5c34b0a91176e78e86db1e79152697392c50565101620285488ba710b411e45b98dde1cf4936441780ca105a1bec3d506fa0f12043c9a5010d166e906839319e1163e31080c9206e1f4413f4573828e501c7ac80451abd158660380b2847b1bc473a80bb1da208f42e045538de239d42c98591226e1fdc49141d7980a44da066c693071a1cec1e3839b01121cd43a0860f0bfa501c31a8557019a176c1e281d70cee06a487686a50eae0ff624a8b8f1ed60ff4738444d8e6a11322a8d3ed055d08dea25853f1455080e10182368a67078483d849a8a5f1e7c3be4317862e0f52295c37120c9149e0218d7a8a0b010401f8d8288bb4154a8041ad89ae06b2204c1c321f90e9628291ee823f0e241cd8399073a15cc31f940708ba193432a81c90ed60e944bd811f0de21c5c20485271aea101c67282b10ce202d44aa90310b8a4ce466d45299a2e446a293c3a50a0b124497343a582664b9c21c83a482670e6c1ce827707360e641ce8132839315340e445038f2a24a2280c78d0f0e2f4a0d5c2770265044e01c8113035513fe44e84b2821b04349e444f984aa493a24eccbf051d0e961ce849d0b820e946d28399026512762e085730b7e386c43485910b1e0e74328865504ee09cc24e92e707320abc9cd8389016a0ba497582eb09650e969ed839d0ae6193c8a08da51c360e9424e8365055e0ba4ad442f985f24d049a144f78922051a274d179041d0f9e1108f2e857f011402382768497195412542899d3a30647a741e3a0de112419e81e311a5092e12585750512386c1f3424b84960ac414486330ae2386c224424b8496051c46983e6849718cc328828924c2051c30b8891025e53c40a281a1119245e415f81eb05d209dc125428b8d3e2a02144c4e90b6a0a2435e8a810c820cf48bc428989d216dc2da8633280e0a2c3208ff3201208e414488d3089113a63ce91610bf2501c3bc44d58922122c88a44d3a85a4452268c309031d12ae02d8f24830b0614797839923ba0e741c49286830b19d41ce839b21f20e241ce839b1e5e38940c28def1f4200e41cc92871f5e38640b992fb0f961f3445887fb118a3aa41c090751f663eac36994cb0a5906161cc8f2f0ac60e747128dd11e523c8c01c81730e4e0612243c5530165113639d81ea852b4e7c8cc42898f3a16dc2da829505160a242ef844c88d7123c3d2424388f217720b3c07f02ce4f5c2ab824323fd100e2118f4a87e33df436a8f7885731cdc39e81ea848f047c2a64219833a39ca0efc04703be39020f1cbf900c608dc83240239dd208647c1401b8f324722009c01b24ce004cab294b2803702242eb82470e2a499c04880230036004c2f08eef03c646548fa9565056652b434d8f890a8e) (ReplayFast.packedGroup 6 0x162416492532a424d4c65842c9888e1aec230931b1d6e3b2422e8358830301e40228571125a356492986970d860cc419e808d16da060492f425580f201149998cf3049e24b46ac869724a60cf41f183310301029e3f1800507f60434020811501f6085c76882ab0cd2154c3fe840505921554679824f076612a412a807911ea029c67d83e284ab019415582548767019495688f50e110b260868405067e0aac0328eb100821f8c08a80fb042e05dc00283fb2666111c004855305923ae42b48eca85931f8c00283fb0082045407d810d042e019476882ab095204fc1d9889104ab237413b8e791401085e08687e3000a103420c85530ffa085c1558e92842f085c12a8065080a3e9c288901884ab33cc127866907f60cfc8078e5f2636113480885111e4d085e679825f1f9e33cc12f84051f2614447e9410d80821f8c08a800b000a108c2a987fd0f9e0cfc164821707ce01947be810d15e233cc12f8e54821b108c10b80651efa100c2089085084601947be8255049e0feca18867300f21264254810d1c0e0f8c785449980ca3df408780452059100e1fd9431042e108c67992031d9e37042548045021d0f9e3f180050592108c74e87fd0fc60014211855507ce3682164c7e3000a085c3f18005067e43442d780410fc60454005800507f6154c3e787c707ea50c422b85d9225e100c132947f0aca125c2118041067e0b247828f5f0b9e4bf2201c3fb07ea111c211833f20c236847aa8403130a12622ecc4230bb217847be45d9873e3dda2d7c7e3000a16bc19f85d88bc33d046f28263240517661fd9431008e01e4a52813f095214222d7c33f21a1161e02080771b12361c2af933302ee111c6c285698b0e0d643d5883d2b5d154e20f800481af18dc55080d71649152e1c783c48a77133429d410b8f220c14495810b288d14ce3fb84ef235627b2291cb5f061228fa286c1c31faa15ca283c4370ae21e0428341ffa66607fa285d5af108e1f3c0b88fed00163602283c6f1226e2522276c6a509d9140e3a38744843f089c10f82ba8a030fa4ad144b9a2864e748d644039ef6100c71a42cd859a22b2256c1c3295d120683084050565118e1eb95a2889f13745ad43aba9e2386c50a432781664e82163ced3055d0a460618195214a0a42146c6690fb505fe923817f22bd0986a0389a507a9094e05485c083bf344c0ef825504c2373a082cb61288e2ec2056c4971211022e830804b07a2041405690690182022c1d083a3079a094c9d887a324860bd419340ad82de012c1c78003073a4184a03863f038e0e8c0e280ad07420eaca2893f7180e0b1c1468e4d055d0a360e1924705560a321d5cf1f1e463cb47128f29008238ec2e495a70bda03fc79782ab1e190dde5588abb05fa2aca193c07f2291059e7a58e291e9e3b643b78f10820b0e7472681050c664f7c15783a1219237f4894876d24e218cc29e81c3216244aa082c62f0eca418402583d1280e03041d5857f05560ddc48c83270cce059c79b8f0f1c4e3cf47988105081a25da1d5c3d107561db431993df0096022c17a876520c218fc193807f1c4e3cf47a08f31263a3c7436a8041089e227a129d06127621e5c129444d8ca21cca214c7910a010fae34c8502878310e42a94035808600d21c2c5750b750d9632694a8833b10b40ce40ef835203ba0e5c1af039506b624081ac866319ac2314179813e06dc0bc425986620faa0b5c26d06c9029612c80a4822305ac08843718a1e1c921b1c31d1679028609780a085db50245d64299a80e33a20cec1af0f8103be0ce80ee8397067c0e54289853a0b02030c061206604f409f8ac30e61038683e8da92a490196030903300ca0aca030d2ab00f2501c03280610d961244245849301c20e7c1ea838d0746185405493b71be2105c03e80470736062c15883f50a1612c421740e18bf6181c070406185120e6c032839f0c1a18542e08299180e018478e8f2f1e521cac55142999c4a093c93542898c2601941cd9407073e0e8c3068601031617041448c0728c2151c47842898316183412794a50512366436a88b912fe2a82146d2eb0886143416740e1874609d454440a7885212e2037c569084636aa032c06f00f23724053805f00ca41ac1cf83a30c1a307c933836480cb01e422d840500de4b1c1d18065091e122426e800d01c101962bb8079280e0f54053806500be009c31a8667073e101403792c701663d1434a8a96814f029c29186530dde1cec95587a6814f01f4023889100f2116c202806f0aee4b1c1cf80a7051a1244374848b092600341968605049e062c0598f450cc6498a146d407051a0a6406683c106c50a66053839f00fa011c448840500de15dc963926d05320b9e9ca83648533501c12783270c0251840598f45293e3fba146c0a7073e01e422d840500de4b1c1ea848f091200340598f45152d03861cf80b30531029e03c840500de11c4304860d079a02cc1938a6c80df15dc963806300f214cc03783a30b5e116c05384910dde1ba426a8605073e0e349598f451406374a053c06f00f2029c2d780630aee176424280e10ca64e54a3583d5071a12b48dc40e18aee018c0378079014e16bc2f08dc90746307c299828d279a0f241b28c2901c20bb42ea428d83c215dc28383852a5e39243b48d2507a9029e037857700c614cc2d7862880df)) (q (ReplayFast.packedGroup 6 0xbc49ad814700a2248c15584428a4701e4a4f851107920f1c27f8523025e446c9c09407040a18f406f874d004e0dec2ab814708e212549c681f507fe0b44a0845238792170227fd49f20f21b1427f85c118f2066227fd49f20f21b143b58763202e04bc144911b270213fc5d086d9204a25c4155912489ff02cc1e384fe8a2304bc1b088152466446c14483c90b820f1c059850b974213fea32911c86cb321c4a5434d93860b444f2432d80e2051a0c7c523031e28fa14dc9f3171d03d60db81bd1449029e1e4839f014e18241d18aab014e194c8e492b30c1a03d2053c065014d03d6a2480f51e75029e1cd86510c1a0cb4045834d073e029c78f8f2b1ba238941b28f28814f029c6f082271af1029e27f8f4b1ee638d40b9829b014e211a27fc2271b2a366c6be83658abe05cc2ee434d879a18340a384710ca60f443048a6d1546297c54a89c3153a45640658c9713e90cb6328928f065a0f3454e432d8ca24a3c1e8860d028e11c4329850f26da0e8c5368fc522b23be218ac2cf0a09077e2bc814681cb52a433d406d80da051c19e8049186a0392036c06d09220c52083c10514761d445a1406d8a1601b408380e5828a051c37d904f0262553407241079f0a051a036c50b020e0e64ae98079280e122c24892e7073a0fd41cd83d507120ebc03680150dd21bbc2be8669258a227440195cb0c6a13fc154832d016a0b6421781df270d01b61c480790732574c1ea84910736122c1fa839d0a16041c1a684ff06ca14a40364365a166200c8aa406d8732574c248842f0a1601e41cc95d307aa0d341c4848b09224b9c0a0889d00da1a1c1b283c480db01e4ae983d500da0fd45c886f70f42101c22c434d87121244245834d25864edc29c83c5082e0d9a285c3992ba601e40d783d501ba2b1c0a0417b92c605ec51245078c66134c70d80151c9514165c784951e4d135622d84d485874d4c1fa82c289e32e845f38b38893345f4397445d8d3e4f9222ccaa525c64884547444d9b263cf41138f1c888f1d942e8820d0b32238a199c79106662b7220ac5cb2ac1104607f841083e3159c0f842c5858a41fcaba921918d9104604187b71add103600a81468723108c1c84405a326218489844039c663b847bb876f1e2d0ffe03c8baf147e27945af8bb302162ba212ec79504b90c9e37d832687cf116c2848dc902d90f3e9f88216879702dc1d095d28783159428543bda892483a1d9cf45059d0e5e065861f217a46ba1aec5051c15005600a84050de215c44984359975e2d7c5a38e59147d00561d383c1002a174a18fc987063d02de05b83d486630e843a543198d7a417a173c5952b390b262b5848507f10a1e32889ae84d348c41ea425da09e1be47f9858d227109561b5834f198509460df88ea847b14ecaec421781520114496854a83c31d3c3ac864682d332640b4891a83972bec1e98b0a830743d485340a3a89203d405194970306328c5124181a8a62e3a014c02907460604300861303960784059825328d201e4843823c83c300a40c086010c26072c0f0898712b23acc37e879f02ef01e40bb41cb98ea04540594029a55617940c086150396161427883cf167200a20e5c1810c2a0e341cf92ab0bca0f1c1e581cb042e31d4a34823d8292009a10bc6fb21e619d454689c3153a2a8c0de94fd13ea46cc54d84bf07fd072e1e59407078e060430986010c2a093c1c683a3073e094c22d8dc921e63acc20b802d008e086419e8023155612dc0139263085e0d74a29418187460e7c20981472066094c8798eb3280e16341734177867a009a08ad0630fa648cc49c9076821b18d4013402394d610547a4400b80821f8c0028c250832002c78a80a70fc600142118041184a002c78d811501f610341fd85530ffa0434789840500ca4ccc7688177088e3c5c254831900820cfc75881810aaa008c47b85111dd9060619f8eb11cfe3a7c41590a2821b101407d810d0cce4ccc76881cb08b2301c0c08ea31f2214446734181894e12a409f85d5050e04ac29c85b8821b10147c5810d180e3a82086c5111efd029e3f1800500823094005840d1e261f1c3fe80410fc630942a9800507f610642068115001203ec00584231e363c5c0868f15014e08f412a40a78fc600141fd8041022a03ec2118c2500163c6c99987fd0832199c3e38553081a002478b8ed1094e043478a845904ba029c1de410d9e2a3b4433384d50afe139493640a78de215c45e385ba801701043f1811501f6043405387fd000a154c206800b03020fec155821700121f1c134823d04a109a61fd823d1721085e19f8da71c2219bc11085548303043415580a7021a19a402087e3022a03ec00283fb03024ccc7688459094e085c1348507077a15c45e342698f8e1ff43f1800507f610340208115001203ec086800b04ba029a10bc7c70ffa1f8c00283fb081a010408a800901f6043400580a7067e085a12ed28f04a1060600587e3000a10343fe81811d25085e10b8255a24a09462aa8586842f066428341818aaa365c1108f24814f051c005c10d00821f8c08a80fb0012002c002841907f6154c3fe87cf067e0aac10b8ed1014e06047078cf304aa3f5c12f8251203a3c1c13483970c910956701825d1fad060615581811bba33cc9018dbc830323d499981812b223b4424b82ab0cd2095475d8e811d8e) (q (ReplayFast.packedGroup 6 0x2be452c89d680a30374a4f812f00f200ec028801703c6042c4d98a188217042c26e808927ce2d0c85c820282172c8451240dd802e041c08581e301ba2d74512903501122d8206ec017020e01e4a4f82d90302042c0f1822d04060374a3d84dd00e228f44dd81bd0b1d080e03c81c1288e467c2388837028e488c3ea8071038640dc4dd41e395f62c3c1688a70821701e4083949f03c62c3457d89d1283624ac085807128f62c2a0f1c079020e078c5ae89e3283629620f1c07903c647344ec41e3a39a0d32028c7010ed6005c083949f00f204bc83c913f03f2078c55a8ae713962ba456883330626188446b822f102201c41a986d100a1078e00b876b293e44fc50b812f00f200ec08381e308663c0a0f1d49f00f204bc159803ba93e028401d8181227e0a74144876b180e2274179403ba93e041ca038203002e3cf40f18c072236364c113803a83c70ad480b8ed705563d040f1855d0daa09146c94203a9e20e142ba946083c70ad47dd8c070fea02c20c0d025011242e2058c0b302663cf47998ed71e62389c98e847e80a32b44a3d911b28aa46a201dcaa113862a3477c949114e21e348df4017a93e00eca3d949f007604bc88d81070b8201440c080b10c7a4084097911b04f2005c8bb9259237633341158239040a0fcc11d82b28163051c66680b08303014406e949f025e00ec88d8079020e17040c080a1028e0ffc8bb847121ba078c6f08e6505a23be20f1c10711720a94182944683030144a4f917704064962028c079020e0f5201dc079020e01c401d8c0700a2060426e83d4830301e4083818116be2a344ec8b5d16a603d4af2418180f2041ca4f834d283606f40c089b3031a0bec19088370faa437c8964051878e037c03c949f0076301c2f782052702041c02893bf01ba083c62f81e3054a2d7c4ec8b5d245e536433a82b283c7527c62f80dd031a0a542ff818103c60beca31922105a2132c5cb429588e217540b081e2841f0374a4f93810076081403c85ef180e01449df86c70c7a037c47a810706ca0ae40e185ff072611c422b82dd041e511c168829485bb17041528b5f13b22d745aa860329b10ae606e949f277e01e422d8dc900e24e04083816d0baa41dc1eb83f705722d745128b5921b62cca15cc0dd112a01e41a6818d03020bec495922101424e7c41140dda86a2a72028c63d01be01e408385c104f2005ca4f88150e9a0144013837b054a2d7c4ec8b5b28262d742ab938329b100ee03c81070572527c83c87730906073ca4f922300ca04bc26e9017052641e43b987630fea0a249c081070b8209e400b80dd23aa13bc01d40dd91b6528c06e42c780f20ae692c83d484c30f245a9420993b24d4c0fc8b53169a45c42388813111e4f020a4c3c91699041ea4f812f020e08249a986c7277e052426e81c324fa488c39f8c0711ea11c410782d1052a4472107d49f0386488c23884dd031a2ebca2382fd03160acc15c8bb68293041ca4f8209277e0634841829303021d440a4878d112a136c5db4149820e527c10493bf031a06040a782fb041e420c14983d1069a52ec417882705ba08ac130814921ae11c40f14149aaee05248bc41e3831a060417d81e305a24472130c107293e08249df818d21060a4c17d814f07a20d34a5d882f104e0b741159353014e01c460388f5125609c4050420fa93e08243639439247d08261e88107069a0f3444a820900e209841688a9d28ca083a14ac089278d0986130949f025e0f3408380a7175e0a5423881450386063c5db86a52bd213841cc82c6852b0f345d7820907a201c444a8107052a0d32130c20900e20f3444a83d1020e0d345c78261175e0a5622583c9171509861e68b8f041201c444a83d1020e0d341688a9d041f112c1e48a9484130f341e88107069a527c097911b0302082404f80a1028e11c424a939f26e60b445d7818f176d082644e949f025e446c0c088950412527c097911b028e01442388495041e0b4414a9410841f2ebc5c595dd12490826a4f890d031a44fc14e8fa2831b2a0c1688b46830327d41688a3e820f0f345468b5f293e22545ad83c906c22d4c08384711ab2504a083c3d113b2032c0df812f014e14742258887111a01c410d90c50272446c8b880e915f60264732863320422b44832906b040609da06ec9f515062a8c3a88a8c814352fc52f40518792527c0978051010e01e422d85112702501c2e083c70142063406f83170e9a009c1fc838906f60374083913f05123ed4603938d07f9041ea4f8511014201e41e3818d01ba1d341c4831701be04bc028808708b6372408394530302078c168850a83c70d645cb40dd8e9a296c9b5933c814301e4a4f8511078e04bc0289381069a028414e80dd03860514238849509ea4dac4f782d127fe52fa06ec079078e04bc043845b1b9201c40de80dd092a019409f8107018606a413083bf01d61ebc09c883503c601247e341e391b6078a083c71d0ba903761e3833d078a0e241c5837928a60fe41fe40878c7a407a028d49f0a224e04a03812f223613fc1e483c70a460144008801d01ba082404387730eca1db431a91c1227e0a4c0a38471092a1a8446d9447020d021e1e38079280e021c1e2838b06f20dec1fc855707fa1a9c2214051a902083c65f8079280e150c29c907b0b3a0f1c1e4854b078a0df41c4838b06f2) (ReplayFast.packedGroup 6 0x11d4695405187a20f340514021837e113c07a400f814e0712003c051001e1374ae98007172a00845da83c709b2048a010c0510042003a028c00f192a003c0c68b5c801f001c5ca8bb300a228f49558b5d001e2eb423c914f182a453472c8ae70216527a007c051147a4aac5ae81b91766001c5ca80a1293e00ec00b8b0d030202642998bb51cf619f4267914303ba20c45d388c1135a003a050c051147a4aac5ae81b91766001c5ca9557173e1ab423a8c7d11aa19d45da84ef0fee38fa028cbb3000e2e5403c84dd0386278c5d693eb1eba11e4038844b171201449558bad000e2e5428984c9097a2ed48ef8ba681374aaca4f4051a55601445ae400f81422d12003c007064a0734003c10301362ed45ae800f000e0c1c9b58ae6800f038c5d68007174e12fc0928b5d0382003c0ee9133026619d42388444824b040c09293e3013504960718bad000e2e9c5da84bf16ba501c04c8241017e2b9c183913308e2264204dc0e3175a001c5d38bb5097e026a081c08900f2278c0718bad16ba1e4c0038ba7147a52c40a887e905b1003e03c800e81372d7473d9220801f038c5d689e3037e001c5d384f3176a1c0c3c284bb1302260c1ea929b09ea0ebc4438889111a224c51e90c510ea1f9409c883902a253944cc823d2856450c5738b4511be2d7440d8b0d0626032413e835501d203ac13f80570206026c04e8625001d038e0ea90e516ba137451e81b9000e2e9c26383092286077441b848f0cea20b4a1583d703c9001e07181ad173e135c09383c71712032c0c88a3d036e0b745da81d316ba39ec1868787228620dc4178b23091e1f544318761237a26ac86f831b01360274038812506d6001a092c8271302260c31583b5076e2c341a886231a762d140a782e306de08c409287b685bb038c38984ec83ab24745da41d383aa038a0c8c4dd01c7049c07183d509be074c5da8127175a26044c181910ea628f411e8b4483a7074c2248b5c83a70c740e982dd133a39ea16ec1d3063a26746f182d9a73e2b9a0e9cbad288e488425d81d305b22ed41bc930107d2063417642d983a6049c5d681bf0f260c8441b888f223e064451e41d3824e038c1ea412780f2278a091cba7147a131c381815117121c8c4c0898300f20cec4f18b27036e032c16c87e70136027c04e8c9516ba12e40ee81d323ce19fc09381230f62424216ccc951cf50ae61c68e6e8553029c1e38026852b3b9477387271dc10a3e7bc8f7b0e4e3dca11fc2f505de0aac6f8422fa1a20b3a0ebceb514f1071e005884683672a745469199167248820c4d34b1e4504d60608245026a071c1e68189036608bc53441b3879a09140e38135018206245798ad90f1a0f4403883c90365062609a83d1018209140c489cf0c7e071c1a581d705a2138a0ebc1c30182091409a83cd0b360f4a0c4c245038e041c1e68245038604d4060859b037e075c0e38071047e0f4c0c4878b27821fd4ac3844b111a2b4c09c8d2301d603245594279837e487486f4245826a501c1228045051e12042574245a80e029c13a9106845f2bcc1688ad883af02240318135038608bc8af8c07048a09e406a82b31cf2062c7de911303ae31b483684e884f3301c11780630386457c1568fbd0f8909161178f5884730cf49118bb8845f0114031940712b60cda09ac0a7026a087660388f504ed04d61e8845b038614340bf821d03ea04d44348239017e09d209ac1c307a214340bf8135079a501c05391071cd6125210ec50d07a2070c0bf83cd05660ab410e8e6b07dd04d6245848526a6029c1e8822f002a087415687eb038a022409a421d87a219a410e422f85660abc22d804705524bac336807c826b04d423792eb045e0ab211cc0152b163402117c1f525de0aba107c1072221063e5af818f175d03be07782ae8407080c2388c0701820f3405381c501664acc83c8ac121d5030695980c1041e093ca0380a7220e00ea06bc24f0116029c781824f07a2011411780c1041e0f34a03807120d20a3c2388099014e071405992b3095e41e406b422f8182083c11792b3095e041a117cc07014e08bc818879d0182029c9d889bc845f08b410740c1841e030413a822da566041a060c3d11b92093c02280c1090215ca107c24f014e442c04590f88407501c053910683c710742f841b395b2273417b8aec831b501c18e818d147a06cc18282fb1cf62b9c5668b4483672eb418e85b1244211c425d84cd176a1a6c12e418d975a0c740ac808903862d145da89f900da0bf45cf85b1131e11c422e8b94830301e44f180c9063a05bca0d949f135646fc57382fb021739ec1858b4481bb13743c6831d13ea042c3b5870103021c4c38a8a9b15062e8406e882f104e42ac8e0418193ea0c745518b39228647940d9410b89ba27d40de878d0d960c740858181020e005c54f8a710c42078c1018aa31672450c26781dd0e1a20bc54d86cf000226b40c64203863a042c3658181007613740de83fb09b60c2c30a8a9911e62a0c5d08a9b087e21ea0f1c31d0d96005c5388107153e00ec36a867d0e1a2a8c1858ba083033c9c2448a99119a19d433e8aa30f32140a085c1cf0d9611c4a6a843a81bb06e417d832081431c140d94051820e2ecc1688a9e80770284a4f812f00f200ec06e805113662cca028c05101ba527c09780790076005c083941b1366))))) (q (q (q (ReplayFast.packedGroup 6 0x501c6e34241a80e412211fd40720f508f6a038d50846f501c1a1423180f214fa107d40712f90826a038382840b501c38b4203a80e256a0fdd407123107dea03895083cb501c31a41dd80f2497a0ecc07920d1075ea03893a83ab501c49b402da80e00b20e9c079136d072e03c89d6838b01e44e041b9a80e155a0c8c0791371063e03c89d2831b01e44ec418180f2279a0bdc0791385058e03c89ca826f01e44e8413380f22712093c07913d503be03c89c681bb01e44f240d180f2277205bc23f11b502c67438db71c123a344678e9c80b73da47bb805b1ebd011e093847101a2011c1e680b72566301c059820e808f4aac0588127027a011c23580d100f203bc5508a97151a270c06e949e81df03440588aa1024e04f4023846b25ce555c03c80b708e238947958f1f054a44244e18a9908462332058c0b70ac1011e05b8c07016603440938c0701de011c1f7949e808f011c03c80d100fa1fac0938065016e04f460380ef293e0ad409b907905120aac3b9854109060f5405884170ef60be2077c12708e24442068c127027e01e4023850908b602dc2388c0709261244ac992e701a2080cacc81f7276e14f407784d518b602cc64a90d1153e04b45c98bbf16090346093849125ce124c023807d00be01e43f58065016e301ca0381f501a24aac0599107026619dc1ea84170a960dec1c58343294a062c0a7c66308b104cea0393b70d1e178a05bc127027e011c603857510d204cc249804700fa017c05b413380f214242e085bf0b2200543eb82eb055d049e0238c0700f2086419e81270a12073c05b85c107c204ca05bcfbb0aea02a400183cf016d04ce10c8079008e049c28481cf1b9215d460388690702200495594070b8253c4ac580a712d604cc155954b07f60eac0a4ce251e3e3cb478680ff26ed04ce157947727b20c52093c047180e049cacc8326824f4aac10c804700f207ec28481cf180e02cc093957d1542076495082ab1d822e82093cc07016606ca092c72702e6508a088c4031ee5040e18c8bf281c70cbc88b92f280d7147c491401d87420074053874a803b47d435286a32a62501c48c869b0206029c08880bd015e48a490c8713127a049c1e483cd02660664a7a82f104160074035812529e6038a099c0fd11ea3072093c6a30d36005470d83e08223029c08889312095040e3cb80a702064582092ced1124504461e881351b92497a081c015049503d61e6810301ea0354116410b80f2270c4fa8a9d0a76297a07ac10301ea18fc03c81232566258c4b289d916b6289411b81070d7a3bd40928133110e1244245887516aa2d5c1fa810b16c208f48c18b3302222d62085c2870c5a134a081c123256603d403c8b5b144a08dc0818139111a049444a810a824b03d488f8b610d7a04cc9528471277a2d52081c07901ea08dc5128b5b014e501c1e48b5302061e7435e9593026607e4238849116aa132c28b8887218a45c457d8633040a14543d98f290b6e0a1ca13410387920d8407a8a2500f227645ad8b530656027c5688237020622545af812526a62d34643820916aa2bec2838e2516c205c4358412581ea28940858887218a222c4638b5f12ca2a34053863f28262d5c356934f2b06168c8b88afb2b3e07145b0913f02f5042e5af91692b4211c49179413246a2d62081c07913b2437c13040f582460c7409286cb020e1e3407a8103014e01e483c810b03f206f4638882f218a0f3451d83c9170e032c8b889ab16160814093959f0c223c72093c6cb0b7e31e42ba9282824b048c07a810323820a4c09283cd024e28ea099c0030f3a1bf40548146824f0f34053958d16861d445d882871cc503d608180790d7a042c07a8125879a2eba085c3cd13c103d61e4831d0d7a041c0de8c710f1a1b1c3b186ab02060f345c382f700e20d6c41790c51066231c3c6831d020e029c37191e301e9040e097810b024a0f4c65184bb0206029c90c8471024e12ec3cb80a70d1207ac389814906e1049e1438a2e824b040c18e8107050e0ce2081c103024704bc085c1352235040e08180790f26028c268850f063a041c0c78ca307a611dc0268a3908e248d451b4103863a01e43c980a3020628e4910958d11b5040e081800300f21e4c05184d10a1e501c18e812502461af477a810b053a11c446d9446824b04d44d34123863a06cc1658a0e82171e7437e8a810b6e16d43268717061d040e00180790f26028c2878ca302c612ec0819187009a26ec1e48a3305ee01c427b41039946501c51c81d70386250c92040a38146279a07ac31d020e0f4c10781cb175e481c5ce40e3820e1412051c0a3000606f41e483cd171a2ec40718bab01ea09e41e98ca300e211c425d926f104503d655182cb1656563435e83611692040c0128b9919162e8a071caa307922e341e68bb101460c74a0380e3174603d41658b2b01aa563435e81031732263c46d82451a35040e248828a81eb2e8c13c83d300e211cc27b8b9881c72e3428080250262122c5cc94f52b262cac1658279194601c40a19322814706f418e8107176e0c8c41b888f10c6028c1e483cd171a2ec49ea8ca308e230e423c84bb02622e649e283e9136a1dac12a84b081470c7408383cd1762328c1e68bb1063a041c0eb88230146102403883c905ee2e32051c3cd17620c740838bb718720f4a050c67d0d5a) (ReplayFast.packedGroup 6 0x36c79088a51e560054159404581163a240538f2d0c7e011406784f91df6023497b82ed0331007602292b3003a0f341d08107009a3ca2022ca632235009e12780270ade059c05885be804f0e8c37d8027049e104c0c8803b04ad007e02f80a51b22007c47a80d701f9007e1c7817d1b220114496805f021602fc2568471021e23d4448858502be105c3a692ab27f202cc00f410b9b22017c085417d80be364426e810b9122033c12788f5014a03f605989a280bf364402f83cd02f9017e6c8810b00be02a4129864d0caa0f248868185002226540528e8901fa30620c2d4f1002a15c414d8f2681fb029419f92f881770e2ca65405f821600446c88bd1014a0cfc47a889101fa017c05d85850b8229541c783a10a9600943b2876d222a0eec20588a6817736440858011014a18fc06b8003003a3a2405d83a100863cbca658f2d03c63ca2085c0111b2202941fd81851d12010c085863f01ae0e3c0c48f2c8217224402f80fd0b0a17042a584910eda042c82741a5a09e085a0c2ce89002226541fd8c19014905f612983a11aa502960528f1e82a70e0424340a5830a3642041c0570063172c041803100ee575c3df87c320ae1fc40528153046504b69b093b50eba0af206ec0dd1af10246048869b1be24edc1798e6281231a6c725869b050e07249cd874b1dbe1e540d286eb03d61c5464a8987231613bc2c282c707420e64048838b24020f148138273035e05f4096855108f9072676f81a50dd600442ac95d2834b1a6c3ca957d050e4c9c5bf856f034906a60238146829b053428d419d814e319a010c1bd00410646053939482ef029c32b416b833e06720b4c0a72761059e053946a803f004400f41198316046208ac3fb0a9104461c6877a821b029c385410b8ae20bba07bc22510090376131839081a7299431340b58252087a058d0870021024606982ea80d31cec39a8bf5047501861bf8a52807b325456a402989ba0042013d0e50021006673390b4802300a403080a728d6519c1cf8029014e018400885770032011c9ca83a302d5006601480610032029c008857727d210cc0ef4011805201841d1838d014e0e7ca35802700321bec22f84710736529401e88cb08ae02cc0be83670a6e00443bb811102ce529c8eb80b0807b52942218c9514062e4ca238b548033009c0148061014e51ac00c83c300d10066013802900c2029c2c2803d058e45dc06d863d00320ae4363908308260194465839f02d202d46dc927d039a3eb201ec02700c2418c01e81470fea0aa201ec02900c2009c83180b307460e7c032852902162a8a013c02900c2029c6f4946b007a16141cf83a32056009c17b87650af6104c8ac847100ca4a3c8b1911c807b0e6c1d180a70b0a06441d7802900c20e7c1c680dd1ee6377c7ad8f511e9202142af803d068a20f43d5884925264c3c1b98d9b1e0217149ca82492786104c04885d481bb00a403080a7073e16146f4946b104603742bd841300ca4a3c8cc40dd814e04340d48208819b011c15940b78462512c51d4061811200a405385850c1e0e7c05b8795051203349bc825d28d201844c381c9192a1c5438990251e3a3cec93c8a8a819b1a2c39a8297019902de05385c1005202dc79580d9a3ea00ea05bc0a700520e8c1c68007016e0e7c2c280890bca28442d6828b01ba377c2988e01161e29348bb40b7814e1704014808915420e8c13c8dd11bc21b6c8fa941080534aac01480f7014e02dc2e080b301b211c4a4f911081ef05dc06cc0f701b200a405380650c02184c11f829f0542083c2cc859f0b0a009c1cd943704fd03de83c938102290366133857b03e6036407b82a70d8241e408ac6c5041d03de06c80a70af607cc133893f0b0a18048bb823f0d820a7c13f810c81b305dc30a80a7016e17040598a9f005211c41638a71153a0c0cabc817a816f029c30986010b0a00a40328615192a0e8c1cd80b7022a09b406c82370c7215e485393c7046a03dc52240d9856602de0538585005201940f980b7293631d401381a101b207da05bc267014e0e6c1cf8c950c02161401480650c2a1b2c17c80b316f202dc11b8639053102de36580a7073600a403282f916f202cc13383a3071a0e7c64a85850c2a37c405b830506be083c38c825513e10c160f9818b08a227c214cc1f3046e0aac33b835f26d60a644f842f9814e16141339177071a0e7c0149063088e0ae405b910f0af10456053831f251d02de64a826b04ce029c30a8df1276e009c0d4902b096e02dc8a44029873604540538028822b045405385c10c2a0aa60bb80b325560e7c1d18aab036505de05382b90b09045605386130c02092c2c281470c26180408a8191014e40fc0bb41918c7a037c154416d82da12a4476418f831e02240c841b18362389217bc1b903ca176a051c31301920d5201ac527006a0d7203cc07901450aa603c82a88537501c14d42f580f20f9a013c079004d09a603c8268821b01e4a03810c84bb501c12e417f80f205fa11dd40704750bcea03858c85df501c1f642ed80f20cd2175c07906f90696a0381a485c701e418b42dd80f20f8a123d407048d0b6603c880c852f501c2c04293a80e4fda145c079052d0a26a038cf684ff501c4d2427d80f24d5a13cc0791df1098603c89d484ab501c68d424ba80e5182067c079019d03cea0380f2848b)) (q (ReplayFast.packedGroup 6 0xe242158e251ba212ac7914057808e0d6a029cda10e4e366a028cf550e4e3d42027ce9903524b9c1cd800900f6011c6ce8f7b086a10ac71a8f731eca00cc44c8f3c80830e641c4907500b500fe00185c0805b09bc007c00f273e00b201bc0030b09003e1ce800f007e09ac004802d07f6099412780411c721ca471085cb1c52013c01b80471af9013e2b280508083093c1358265005a003c01f83a10012013c29a85cb1dfe3c14780804119d9013e07c800907f6013c7a78565008201468458348809f00241fd856309863d240ba88af0be500fe135800904ca3bf42e58e27049e011c6c98033073a3cc41d0800901f24232007c04704ca00b434a857f001e32fc295400f805a502c001826b04ca00b4057804b0d2a0aac2bf803f009e494400780f306f61612027c00306d2083410580670a96161201fc04b05560e74057803f03ae0b0201fc26b0012093c132802d017e4aac34f82ab07f60e3c1d08059007e23c45928147099a00540598a7e807f3c747128f0d1e3e03fc41f402d809600fc029802d00a247d4155804f04d602bc1d08f1d0122022490c8f3b24a223fa028c03f005a0994029804f04d647d41558051012202242bf839d071e0e847a2802302d611c400a82c500ae02cc48582cd150e1c840764057800639bc2c2402d87420e3c01f8053009e09ac13292e700060aac004857f049e008c7a291c702d629449778c952aea015c01683af0b09015e3968057083e3bfc7888b1b1e3d015e7108e2316363892029c38f017e000c029804f007e09941d080570b0901667a48f01150e3d6c7198041100e0d2202bc24f075e015c155804d0059015e8fa805680a74b9c135800904ca3bf42e58e27009e093c798856500820d2405f883d1082212445485f30e46014c79d842f092e4bf41c78f3480a713ec1ca849725fa3cd2027c03f0352005402790e504d609941278099008e257c029805796aa015c5a08051055657fc709405785fa0bec5cc80891469014e0018b9500123bf46c98f311e7a0b6c5aa92b911c2032406284151079014615590b6809f013c02892e700450146027803f12be3d14ae9803f008e15fc135926d11e6435ca3c404f8a3e06a201fc03f039e012c05781d5008e050201fc26b066209ac01f83a101f100fe001803f172a4e9405f8265013229240938bcb036e013c0748251027210bc41a9355169646949558b6e809f049c06480cb160a45dc5de403fa5ce08a2016ca87270d0026001803f1b3e3cb40298009044e086c7bc93cf1dc9002602980511ede38dc01f8d9f1e5a00cc0278f4d005a211c3e3931700ee3d4c004805700ba3b947be80151ef242744658da31ecd013e0018e37007e367c019804f1ef200549e7907509fa3b947b3840700ae16ca027c5a3009e00fc83a83a70425014e0288f6f1c6e00fc6cf8f2d1d36088403580531ef2241c07b87f91ea6209483187d3056a0b5416986cb063a005a029c03f1b3e088471b80151efa4aa40d1840f00a601647b392cd1ea501ae74d8d9f1dca1ef4100840d1b1d01461ad803f807e01ac0288f6e80d7000c03580471d3600fc7a68e3708323cb494882150b823b944698c19049e0352035c0471d3600fc7a68e3700d63fdc7b7406b807e3d340238e9b0ada38dc94f806b0ff500fe0018e3707023de40238e9b007e08040a98f2d120e1fe441280791ede4b1c09f83f100da07bc16a831d056a527a03cc0471d360e047bc8e371e5a241c3fd87e1007e302c6a48f6680d721140164051805a211c3fe8e371e9a011c74d856d00a200547be8f2d272623dc77288f511b901460238e9b1c6e3de44838f2c805b3d3471b804120fa3df400a8f79213a0d12007c1f303ea0bc40dc4003a56600b4023800f028e13f483a8389000602ac0839286801f00b402380ab033245b407a8051049e00b402381992436416c959800f0156029ca4f80790176022a028c02d008e066490d905b256602ac01d80cf00a100b6159800f81560f3400180a7001e464400a85930b2a1644016806b01824acc83c925304ee33c45608f2680d71034007402d801e00540d4400f82d2003c1e480db00fe011c2bf806b01fa040c0a386950afe0aac0238003014e10e421683ad0332043404a9319223212d464c820702ca07cc01641038006029c139811881fb15fc02380ab079a4b9c977819929ea248c0a3406b879202ac1cc8431033253d40a3843700d5035e13b8a5e80ff035c1cc80db001e02ac00180a711ba09dc95980fd226e01fc09a80ce80ff297c565928f016601fc89f912081fb000c0538277256623741fd84f50779036e0fd905a81af000c05381aa819f000c4d340ab8f3a02ac0bb80ab048902e61cc8e9681571934055800304ea02e408f81988173047c2da86eb048e08f42db854d040a02e4775812b0206000c13a83cd22f2043424884fb05ce446a05cc5b50b6e153410286eb048e1e7400180a7094a177c1d693e109220f3409184fa8157000c13a814680f32edc5b0878d00f1022e053863f1b223c8c78f8f2d0b921f22022c3010149007606380ea800700749598003008e01c4083801e803b000c00e822d008a029c7968d9107f618fc045839d1e3d022e1278565006e4d2c1a38f2310820e544548f290fb23c7202fd11b015602e40ea40459b2218fc0a3808b090a3a24712803f008a) (q (ReplayFast.packedGroup 6 0x2d54ae9833b078e136458e8b5316b2187c8bd805f069e00945ab4103891a03fe0038a8d078e06340108b5f2bca2d4a07ed5d3074202a207cc4dd1449038630f83b92176216a06cc489039e04c423691d32baa1afc26c84eb143d032e47490b4818f214c99a40bdab8200da057c0bf230d028e898888911821f944438827037e1e3c90f95d11ca22d44170809d01fe35bc96f880a803b01cc00e409b8b8e1c0c3839092811b0f640c9408387d2052c0d384b280bf0c4435a93dc803713bc02f84dd0fee18548d588f300361494016864b075a02bc05e82f503ed01a65d08182805b00b4139405f80be48543cc87490e221fdc126811900be1e643fb88f3123a137413e870f00263d14570405f89ba0e8c87280910026280401d81868097029c7954045a8623b441584027814a38ec712804522cd004e01381470096004c01388dd1e0602341278a6703b9009e025801302ba3c0c46e8009049e0e74013808905ba0e843a580150dea060c12f8e8d07523a5a013c0830027012c127801107364aacaab83a3004e428447c848f0926175c02f87990026147c1c68a4d01f20acc167824100d1017e0ce82b28097017c04d824f21f243ec02581d9011a011c149409b80be00441cd8e251e3e011c0a3809b1e5e0e8c28f8a4b01c1026e008955709ba073c872839b00be051c65f940b08ca3c7420082d680bf017c008839b21ca011c04d8147197e073c244848f092651ec232839f0765027e87281470912123c249947b07ea08ba04dc05f0352011c00890e507360e7c0e8848f2ba651ec16740959afa089c71a405f8012025412780d900bd0256048808281270e040a34027812606a446e8011004e0e7c00d40938352093c46e88f9002215dc40b81908107002402fc04d0bd6001a026c02b176201345b0805f01060cec59582cb1545020e0268b6100be2edc1688aa280bf01345b08181000e00ac5d8805f26ce0f1c5c6405f8b4601345b0802b176213745208181000e017c5db833b1d8a0f1c5958ba3171a04a40cd405f8146001a026c02b21ca2ec2019d177006d00ae01580070f1e060428780830922017c520804d012a2d840498032812b3254015405f80565374015808309162e8c2488b990302001c0df81591692322c5d5816108e2143c0828ac92b9639e402f84bb013201c463540838056020c04a8159192a2d84910850d159102560c0814700e2001c0418c6b0056290404f8c950065020e0a3802b0a1e12ec041804d19260e048b24083897612b4555405580620eb2019caeb000e1e3c0c081bf0a1e262c4c48b612442236c076814d162100c61bc803680572edc015805508e230e423c813b20ee2e641f48bab00621f7c520402b81362cac5db8181000e06fc01585ad101e04b45888471187211e40988b99006601c477b95e524b22e32019c1310302001c0a18a4100622eac92e89b50ee60d3c3e99249217e2e32015cbb7030206fc287802b1622020c5b0803701be073404a93c1006622340cb8121027203ac0da80711139025623894d51871020e0158b11176e1abc0c081bf0a1e025441988210106065c06582bb0cbe2e32041c181000e0f4c238878f065a4682015cbb7000e1e3c0c081bf0a1e262c4c486210192031c5b08095234200ac40c88bd0b8620bc2d285a904b6431441380830501031e5db80c708e230e4098908e818f001c31086af06221e3c0c081bf131626249e0812d1f1e288444588870b4a16a446382b70dbe171c32d9092814716b4551405583022edc9e0889310722a8cac080fc80671abc0c093c11116208428782bb03f203d2018c16f000e1e3c0c0850f1316262426095a111162224446886f0fca04e4018809f0d6605e4635825105fe372c0388033018a031c1948b2b192a07348fb8bb702624fac61c8ba307f6114c1ef92ae80630604003878f2b42224c41c850f131626245758031162200dc31e80df23762d248d280fc80631e3cad0888d116e04e44438827218a224c0a884c1037e188406480a30502438c0f4899723e24af49b180550b12156c01840fda5562d8207ccf4528f2529207bce9701ee0e747618f4881ef3a5c01b83af002200246ef870925621fcc42492cb1eb60e2c1c48eaa8007000c21e40078006001a072c00301c901b6001806c81eb000c16340f380060f2a076c00304d103a60018a9e81b7000c12940cf800610a2060c00305c502ee00183ba8173000c9e740ad800622e2055c0030549029e001937c812b000c1b1408b8006295203fc003264d01ee001890480f3000ca4d407780062daa035c0030b79019e00187a680bb000c57f405b80062d9202cc00316f9015e2d092f50b923d0a01cc039009f079c1594041a51e2a8201cc04f008200e474a8e9d1c1202e47448057073a36da02bc41b0daa05cc00287e1118614b4393839b001100e602780411d123a7436a855d073a0e646db8e9700ae3a4c215839b00121c9c1c48e911c12523401c8421023a14b474388bf286221240564057809e01041cc8e97073a36dc7448e9d0daa157474e8e090d0a455c6274041808e4b9c1fd805703520e7421580411bca35e46ed91351b590106023839900b20e241cd800900821b5402d4041808238e202dc727024a38b471785c90cba4cec82e868080b33ddc6cd8e33226a3d8a02bc39925ce3ca402b8f27073a) (ReplayFast.packedGroup 6 0x952011c00900a60144a6582271fd100860b78013007e00840538ac1011213740e180ab025e4e04911801100ce00dc0048e35008e2f440438e990ace04047b282c919f605843d79186804339ac28684dd005202ac06c821d07dd00762388a668033004405e400180022d54070818d00be006400e8021000e12f42399131110e21d4011804d144a2d5c231942a804703840c6805f0032008400384bd2262221c43a847302b2008c9e58b3280470f5cad18b568043001c000805f00260084011803d00ba2da2011c02116b2017c0e1806d003211c427380228043038400e802b01c2063400081bf003a01ec00c8a8d0026008444491f10fca2d5426481bf15a22d645128afb1a76236c59987051ca2106c8784021a262447c2648a268003017c000869f00410006000803680430064238805f004201b407281a101f1008601080e1031a007400c8471088a110425d84f507ae2d640df807b0a36221c43a802b28562892010c05f004200960e18a6524810086512818d003a03840008a8d006e0fec91e802b223e13340df807b000e2ccc8f880a28033006400ec09100bd006602d80070042017c248800100320ebc01b401980aa0094070807b0002006405b8031145214644468139151a063400e8059109a1eac42b883d151a038403d8001003202dc0188a290a32223445b807300420fec7b5801107320e841c583411fc63fc496593851bed01661ab88a10b16056a02ac0250002006405b80e100f600c45148519031a00841fd888710be00441dc805500b23ffc80183990742179c1c58fe11bf63fec063938480b3124402f4055951a03840008019016e063403d803114521464443885f077247c4010805f00aa37fc5a9925915f5015654680e10002006405b818d00f600c45148519110e217c1dc802523e221d45a98a2515f650ac1eb846924b1009601580e080430634070807b0002006405b803114521464443885f00be2a34009802100b225bc4b68a3100aa2ddc5b7806116e6568c0129431069e3bd41dc87d324b22d9a030c88d0272007445b888710ea131424f808d03c21c1c2e685ab0b4e026c42840218042016e0188b5880430064512818d01c201ec0008019016e00c45148519111a04e444487e5110e21d442f805f151a004c8d6942b06d60f5cad1807723e22d548c183db15ae25a457e802116c6016c59b8c11081e394202dd58d046a245a010c32b089632341dc836d013a096200cc00102de00c4070807b00be00445468013031a001c4b1896500422b4401593ad16b242d43818887111a47c4413887502722bec00e80bf006e0ebc31e80df00b602042f380610032128c8ae80f5006646ec1b593351cde08ac599885d056a0b9440f866080c3063400390b5110e21d4010806118d60654038915d07ae056406995a316662d546458b56803306540ab8155003201d49af4081951a0004003818d01c242d444688b700e600dc1d7801315a202fc01080112312126430d861d01024dac4b2896309ea0e2c1cc8b551fca19e49029334810337e41cc8e0480e716ac2f4864280b7063400390b5111a22dc02d855f0aca190a02dc18d000e42d444388750e0600840b7805b00c231ac0ca80c511a2128c8ae883d0762212493f8db280b74e5c0408085094500c60708001151a004c018818d15a2016c02ec4e7015d016e0df807b000e14748f88afb11121f944438827005625944b1807300ea289402d80ed1665016e26689011ca22d4417084110375015603d805901a22c0450e90b4806300c4512818d01c201ec0df851d111a04e4073809908f500c60c6804d000208c402f80e100f61474446813901d603240738a8d00260154018803700f608c428e8887104e05bc0038ad115f616ac2d3863d0182016c5aa84df247a020c59988db24661c14148405b95f625940b78d3b166632945a8805d1821015607084cd00be01ec00082310a3a223409c80eb01922a3400e844b0026016c5a984cd04621474446813901d6031406481970186039c445886b10de0de435c834f000e2b44a2b88bb0eba186c30e845516ae01540718b5509be020a071c0070bd22bec4b284cd2b4634ec1eb8b33084a2d4402ec67903b5015600385e912ca258c04e8099067e4bcc0718055107a2d5408987a90cf20f74213405b8c324d8c02d863d00b9015600884df00a903e634f84f7042e1bea070c00116b5026e1ec84bd2262223409c801d116e221c43a878f21be0cac202864500ea021404d84c5094205549af40ab802649f412a8ac080bf2d7c000805f016e06340558a8d000e2d6c51280f908e2504c0708b1d101e2bec09881471dee03d207cc007025a55e400b8afa81c3001c238922f282648d49df907716b22ccc1eb90da80bf004c568803f00be03660e18255008e2f440bf94710199017e0008011151a49f410e80b28003000407c8071000e2d5406c833b163a574c00d804d0f06137451283c709b22d4c5ac861f00be435c5ab40d9803601340008b5516be19f405580070f06063454683c716a603848bf834f116a03644638b5728321ab436e400189ba001c00d8a8d01fe12ecae9917501561dfc0c6804d144a2d7c2638b59078e06b45a98b570c3e0e5c8bf86ad06d622cc3248001166503fe246803f015613ac7b940f981f2001c07f801b009a1e0c0c680210206)))) (q (q (ReplayFast.packedGroup 6 0x51c44e817b003a1b6c0138669006200f2003c04b255600040388045000e0014021800d002e527c056802713660bec0ba801b0396265c5a1401182e202b2006c00522020082005c005007e0acc007803900163d2c71a8f3d1ef601bc6f0400b8566011c0a3800d073e002a006c2b3001e00140c585470159002e002803f056600e40078047055e093c004805700160064226800d044e03746d0400b88e2001401f803915424aac12a809f0362153c0568171223900160118005002a06a4002808b004615c403f81b90b26005400f802b0d96012c0288043006a013c0198419022e00bc011801f192a1a7c54b82c312a500160028047028e124c0088c950002008c0028c43008e1a6c02682550366003400c800b0612113200cc0951c4900367a588e51b29002e011869b009a001c00485e9038e56ba002cc9500020014027804b00461a6c02681470032014437a84191a720c2402240058046124c01b848b0d360134003869d0d1e1a7c01680090bd207942bc800b00320e741cc928f04aa00144fa400b809601441518da32b5e00bc423800d122a1f8c00580fb0092133c08d4023812201340038c95000200a402c82b3008e07d49738147197e124c2458011036600242f4802300fe01e405c854d0496015408a9256804700dc1d780110d964edc0599233078a0e2c011828e80b3033427b40579c4a002478f8dd11e3a4be41e0401d89e2007200bc0170039015624e801c800b0014a464053800a3a62028c0051d19013e0028e94809700147044049800a3a5a022c0051d15010e0028e88806b001473e4033800a3a3a017c0051d25009e0008027136623c41848a8514fd009e00086d913e1009600991a8803f1654012400583ce0ab4013839d0026009c015800503ce00bc334928f003e00b406b402f804e00ac01c402d8022124c0184027804e00140f382b302b2070c93e8cbf0519009e9558013000a079c1598669028e00549478027005e00c40168ac1009500c6008801b091e4542016c1e7000a0acc0a38015251e09dc01680310036123c047403183ce09dc0048005006a004c1d0838f030603dc3968056805f19a400981e701221a7c34e84930916198c01b814f03ca0fd407b857903fa297c13d82e913e1009e0f380050566051c00a928f053a01a2012c57100d5007e0a38005803e0014012401f803e006c0f383c705660ab4334802f004e45441f2402f81e602c413b4027803e073c872824f000a01c41fd848f256e488ca4f80a4803f001400f80258026297a00fc01f004a23d407a4025803e4aac05f8011000a0074013802f273e00b41159463004a00c2017c01f255602fc00281b2804f013c008801f01221a7c047802c803f00440f382768033012456f813f00d90016028806300fa00bc0f3803300a6004c0a9801f001207c43fd87e1108a00641fd834923e6025c0024019803e036c02c813f033e0144031807d005e4aac00981e70066014c00f800903e21fec4228043070e185c02a8bd1050a054c038802708ce3bdca00804508c2006427284a703d6019c06a85830ee1009e0f381ff004d0166028806300fa00bc955801303ce00cc029801f001207c43fd8845070e185c02a828317a2054c03880db00b604f40988109004f0164111802680b705140da801303ce3ac49488db10ff6211402d848b00ba088c0108059274e05b202ed0d90149016e2fa805a80872f440f3801302a6007c06d9557008604bc23581ff00b7079c02c822325050166a218d9880ab014c8dc85430f59010e0288063003e036c0e784dd0036079c01980532556054c03892bf042214e42a280430c520aca021c2110a8a14e47d4801b03f2000429780cf008608d43e280548087000400982d9014e010a02ac1e705621aa41fd949f0291014e0318011003601940e780f10432488c2cb821102ce08d4a4a403380a2018c019801100ca073c11c403380a2018c0098153003e079c138805300aa035495f8bb90066124c19e4055814e4c147a5405384e2234c06a803e80a3007c06d80b280872b141ba401f808601c40f3801e808707b401581e711ea2c7c021803f016223d44488013042a0e841c780fd006e105c3b2876d01760a5400493071db500f6044802d04560092018c01b1542000407781d30266563c23c8e5904c20c2c0e24025803603a400087910196170c8718b25218a0c2c417890b297500769558137000e00740008a711616006c588802500e213745039143061220cc4108031078e435c19d94cd160e2bdc8c786b5016900c60008a71000e00fc58785ad05a23caa012c01d1616006c5888001037a00945039143106e1f5486f83c71605009600e84dd16150076003800114e20074582803d004a04dca7e8031161d00965038159038602242878037002200040098a6708e2511c1bb802d04aa0b7c0888b7b057e105c101401d800204dc0288025124e0074503402580a2143c01b800114e20b440128e6b00a6282a012ca7100020b440098ab9004a2802028c50f006e0044000801314e2134402882d100aa4e7c27986a51572363485940559632014e34f849109ee1bec19e81a480a3000409b84d10a1e00dc0088927194612ec2608b1116120fac1bc8b0f2362505a01ec1c10b5a0b4423c8243124e30540c7403181220132015c093074a00fa014c2b3008e) (ReplayFast.packedGroup 3 0x2b92006c00115c5002e00980070036124c247848909ba0032003c00b0122001a006c00105b200ec5688ae9009a2b8457194490141002e000801308e200ec91340078002004c249848b092211c401289fb02b22b22002c03b0003001401f800700a63cf40078de11c6a3cac0b8800d147e27d495582d10001001e002803f000e011c0078015001600640088dd102e209540564011800a089c00680111af1002e00a80070016011c955889d04aa2e8459c87152ab50056003800f008e001401f8f1d089a003455089f52556227465f86db0a8e527c65b85212239001e00380450016001401f8043251e010412a82ad2556)) (q (ReplayFast.packedGroup 2 0x14c00e8147003602c49cc879f21e6002424d80b30001000e0058147008e010c002800b008e013c0098c932afa003c001801708e6007c2ff800c8007004c0088015001e53f402640018002000a010c00120dd007e0008a00803b000405340198002077200bc00115c10056000816280230004568400f8002) (q (ReplayFast.packedGroup 1 0x401f80050002000c24980208007000401f80050002000c07e8146800b0004003803f028e185c05485730031000e8f780018006002c0098147008e) (ReplayFast.packedGroup 0 0x2556)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30753 : (runProg 6 (evenMask 217) (s30753,get4 s30753 0) p30753).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h74 h76 h84 h88 h90 h92 h94 h100 h102 h104
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30753 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3501,Z7788,(R u1 Z3 1)⟩,⟨Z941,(R (R Z5078 u36 36) u100 100),Z941,Z941⟩,⟨Z2139,(R (R Z6047 u24 24) u88 88),Z2139,Z2139⟩,⟨(R u102 Z2789 102),Z7023,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u1 Z199 1),Z3746,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1154 u24 24),(R Z5247 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2269,Z6226,Z2269,Z2269⟩,⟨Z2986,Z7183,Z2986,Z2986⟩⟩,⟨⟨(R u1 Z415 1),Z4166,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1509,Z5463,Z1509,Z1509⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6472 u92 92),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3124,(R (R Z7407 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨Z712,(R (R Z4577 u36 36) u100 100),Z712,Z712⟩,⟨(R u102 Z1906 102),(R (R Z5761 u36 36) u100 100),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2577 113),(R (R Z6750 u24 24) u88 88),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u63 Z3265 63),(R Z7574 u92 92),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3575,Z7848,(R u65 Z27 65)⟩,⟨Z984,Z5136,Z984,Z984⟩,⟨Z2155,(R Z6102 u74 74),Z2155,Z2155⟩,⟨(R u63 Z2815 63),(R (R (R Z7068 u24 24) u74 74) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z268,Z3794,Z268,Z268⟩,⟨(R u90 Z1265 90),(R (R (R Z5275 u36 36) u84 84) u100 100),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2318,Z6287,Z2318,Z2318⟩,⟨Z3008,Z7221,Z3008,Z3008⟩⟩,⟨⟨Z512,(R Z4240 u84 84),Z512,Z512⟩,⟨(R Z1630 u24 24),(R (R Z5610 u36 36) u100 100),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u104 Z2495 104),Z6547,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3175,(R (R (R Z7503 u24 24) u88 88) u92 92),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z744 79),Z4664,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R (R Z5777 u36 36) u100 100),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z2645,(R (R Z6805 u24 24) u88 88),Z2645,Z2645⟩,⟨(R u127 Z3297 127),(R Z7665 u92 92),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3635,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1063,(R (R Z5156 u36 36) u100 100),Z1063,Z1063⟩,⟨(R Z2186 u74 74),(R Z6147 u74 74),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z2860,(R (R Z7112 u74 74) u92 92),Z2860,Z2860⟩⟩,⟨⟨Z294,Z3847,Z294,Z294⟩,⟨(R Z1388 u92 92),(R (R Z5342 u36 36) u100 100),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2352,(R (R Z6367 u24 24) u88 88),Z2352,Z2352⟩,⟨(R u127 Z3057 127),Z7279,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R u76 (R Z612 u74 74) 76) u92 92),Z4344,(R (R u76 (R Z612 u74 74) 76) u92 92),(R (R u76 (R Z612 u74 74) 76) u92 92)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5665 u36 36) u100 100),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2529 113),Z6595,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3220,(R (R (R Z7521 u24 24) u88 88) u94 94),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z768 15),(R Z4772 u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 Z2009 104),Z5827,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6916,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3352,(R Z7701 u94 94),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3684,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1095,(R Z5200 u84 84),Z1095,Z1095⟩,⟨Z2229,Z6194,Z2229,Z2229⟩,⟨(R u49 Z2932 49),(R Z7136 u74 74),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z349,Z3884,Z349,Z349⟩,⟨Z1470,(R (R Z5375 u36 36) u100 100),Z1470,Z1470⟩,⟨Z2380,(R (R Z6398 u24 24) u88 88),Z2380,Z2380⟩,⟨Z3095,(R (R Z7316 u24 24) u88 88),Z3095,Z3095⟩⟩,⟨⟨(R u79 Z648 79),Z4510,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1812 u100 100),(R (R Z5716 u36 36) u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2545 49),Z6670,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3248 127),(R (R Z7552 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4864 u36 36) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2104,(R Z5983 u92 92),Z2104,Z2104⟩,⟨(R u113 Z2745 113),(R (R Z6956 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3418,Z7736,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3521,Z7808,(R u1 Z9 1)⟩,⟨Z963,Z5095,Z963,Z963⟩,⟨Z2143,Z6063,Z2143,Z2143⟩,⟨(R u102 Z2793 102),(R (R (R Z7039 u24 24) u74 74) u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u65 Z221 65),Z3759,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1176 u88 88),(R Z5256 u84 84),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u76 Z2275 76),(R (R Z6238 u24 24) u88 88),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R Z2991 u26 26),(R (R (R Z7203 u24 24) u88 88) u92 92),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4190 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1516,(R (R Z5468 u36 36) u100 100),Z1516,Z1516⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6487 u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3137 63),Z7484,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z4585 u36 36) u100 100),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R Z5765 u36 36) u100 100),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u49 Z2598 49),Z6761,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3269 63),Z7608,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3591,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z995 u24 24),Z5143,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2163,(R Z6108 u74 74),Z2163,Z2163⟩,⟨(R u63 Z2824 63),(R (R (R Z7085 u24 24) u74 74) u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u102 Z277 102),Z3813,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1287,(R Z5297 u84 84),Z1287,Z1287⟩,⟨Z2328,(R (R Z6295 u24 24) u88 88),Z2328,Z2328⟩,⟨Z3012,(R Z7236 u92 92),Z3012,Z3012⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4274 u36 36) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1656 u88 88) u94 94),(R (R Z5615 u36 36) u100 100),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u49 Z2509 49),Z6552,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3195,(R (R (R Z7508 u24 24) u88 88) u92 92),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z748 79),Z4682,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1969 102),(R (R Z5781 u36 36) u100 100),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2658,Z6880,Z2658,Z2658⟩,⟨Z3317,(R Z7677 u92 92),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3642,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1072,Z5177,Z1072,Z1072⟩,⟨Z2191,(R Z6155 u74 74),Z2191,Z2191⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z7116 u74 74) u92 92),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z308 15),Z3861,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1393,(R (R Z5353 u36 36) u100 100),Z1393,Z1393⟩,⟨Z2360,(R (R Z6378 u24 24) u88 88),Z2360,Z2360⟩,⟨Z3068,Z7285,Z3068,Z3068⟩⟩,⟨⟨(R (R u76 Z616 76) u92 92),(R (R Z4430 u36 36) u100 100),(R (R u76 Z616 76) u92 92),(R (R u76 Z616 76) u92 92)⟩,⟨(R Z1737 u38 38),(R (R Z5671 u36 36) u100 100),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2533 113),Z6612,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R Z3227 u94 94),(R (R Z7527 u24 24) u88 88),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z788 79),Z4788,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5846,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u49 Z2706 49),(R (R Z6932 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3375,(R Z7708 u94 94),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3703,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1112,(R Z5204 u84 84),Z1112,Z1112⟩,⟨Z2237,Z6199,Z2237,Z2237⟩,⟨(R u113 Z2947 113),(R Z7159 u74 74),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3954,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1491,(R (R Z5380 u36 36) u100 100),Z1491,Z1491⟩,⟨Z2384,(R Z6408 u94 94),Z2384,Z2384⟩,⟨Z3100,(R Z7320 u92 92),Z3100,Z3100⟩⟩,⟨⟨(R u79 Z659 79),Z4529,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1817,Z5733,Z1817,Z1817⟩,⟨(R u49 Z2549 49),Z6683,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3252 127),(R (R Z7556 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z885 u26 26),Z4879,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2110,Z6015,Z2110,Z2110⟩,⟨Z2764,(R Z6976 u92 92),Z2764,Z2764⟩,⟨Z3456,Z7755,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3540,Z7834,(R u65 Z19 65)⟩,⟨(R Z967 u84 84),Z5120,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2147,Z6084,Z2147,Z2147⟩,⟨Z2797,(R Z7049 u74 74),Z2797,Z2797⟩⟩,⟨⟨(R u65 Z237 65),Z3763,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1181,(R Z5264 u84 84),Z1181,Z1181⟩,⟨(R u76 Z2284 76),Z6255,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z2997,(R (R Z7207 u24 24) u88 88),Z2997,Z2997⟩⟩,⟨⟨(R Z455 u74 74),(R (R (R Z4214 u36 36) u84 84) u100 100),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5472 u36 36) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2466,(R Z6503 u94 94),Z2466,Z2466⟩,⟨(R u127 Z3152 127),(R (R Z7491 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4626,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u102 Z1957 102),(R (R Z5769 u36 36) u100 100),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2622 113),(R (R (R Z6794 u24 24) u88 88) u92 92),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 Z3273 63),Z7627,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3615,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1046,Z5147,Z1046,Z1046⟩,⟨Z2168,(R (R Z6123 u74 74) u92 92),Z2168,Z2168⟩,⟨(R u127 Z2840 127),(R (R (R Z7090 u24 24) u74 74) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z284,Z3823,Z284,Z284⟩,⟨(R (R u90 (R Z1338 u74 74) 90) u92 92),Z5315,(R (R u90 (R Z1338 u74 74) 90) u92 92),(R (R u90 (R Z1338 u74 74) 90) u92 92)⟩,⟨Z2342,Z6348,Z2342,Z2342⟩,⟨(R u63 Z3031 63),Z7254,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4290,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5652,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2513 49),Z6559,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3200,(R (R (R Z7512 u24 24) u88 88) u94 94),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z752 79),Z4712,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1989,(R (R Z5785 u36 36) u100 100),Z1989,Z1989⟩,⟨(R Z2670 u36 36),(R Z6891 u74 74),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3321,(R Z7684 u92 92),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3649,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1081,Z5189,Z1081,Z1081⟩,⟨Z2211,(R Z6168 u74 74),Z2211,Z2211⟩,⟨(R u104 Z2897 104),(R (R Z7123 u74 74) u94 94),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u15 Z320 15),Z3868,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1412,(R (R Z5363 u36 36) u100 100),Z1412,Z1412⟩,⟨(R Z2369 u38 38),(R (R Z6384 u24 24) u88 88),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3081,Z7290,Z3081,Z3081⟩⟩,⟨⟨(R u15 Z622 15),Z4452,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1783,Z5707,Z1783,Z1783⟩,⟨(R u113 Z2537 113),Z6624,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3233 63),(R (R Z7535 u24 24) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z4803 u36 36) u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5870,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u113 Z2727 113),(R (R (R Z6947 u24 24) u88 88) u92 92),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3392,(R Z7719 u94 94),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z141,Z3726,Z141,Z141⟩,⟨(R Z1125 u88 88),(R (R (R Z5212 u36 36) u84 84) u100 100),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2242,Z6210,Z2242,Z2242⟩,⟨(R u113 Z2956 113),(R Z7163 u74 74),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u104 Z386 104),Z4032,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R Z1495 u94 94),Z5402,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u102 Z2389 102),Z6448,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3111,(R Z7349 u94 94),Z3111,Z3111⟩⟩,⟨⟨Z688,(R (R Z4560 u36 36) u100 100),Z688,Z688⟩,⟨(R Z1893 u38 38),Z5740,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2569 113),Z6703,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3256 127),(R (R Z7560 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z889 u26 26),(R Z5061 u84 84),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2130,(R Z6031 u74 74),Z2130,Z2130⟩,⟨(R Z2777 u38 38),(R Z6981 u92 92),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3467,Z7761,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3557,Z7840,(R u65 Z23 65)⟩,⟨Z974,(R (R Z5128 u36 36) u100 100),Z974,Z974⟩,⟨Z2151,Z6094,Z2151,Z2151⟩,⟨Z2806,(R Z7062 u74 74),Z2806,Z2806⟩⟩,⟨⟨Z247,Z3771,Z247,Z247⟩,⟨(R Z1259 u26 26),(R (R (R Z5271 u36 36) u84 84) u100 100),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2300,Z6272,Z2300,Z2300⟩,⟨Z3003,(R (R Z7212 u24 24) u88 88),Z3003,Z3003⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),(R Z4226 u84 84),(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5508,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2477,Z6535,Z2477,Z2477⟩,⟨(R u127 Z3163 127),(R (R Z7498 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4650,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R (R Z5773 u36 36) u100 100),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u113 Z2633 113),(R (R Z6801 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3293 127),(R Z7646 u92 92),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3619,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1053,(R (R Z5152 u36 36) u100 100),Z1053,Z1053⟩,⟨Z2176,(R Z6132 u74 74),Z2176,Z2176⟩,⟨(R u127 Z2849 127),(R (R (R Z7094 u24 24) u74 74) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z290,Z3830,Z290,Z290⟩,⟨Z1350,Z5325,Z1350,Z1350⟩,⟨Z2347,(R (R (R Z6358 u24 24) u88 88) u94 94),Z2347,Z2347⟩,⟨(R u127 Z3049 127),Z7261,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4300,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5659,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2525 113),Z6568,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3211,(R (R (R Z7517 u24 24) u88 88) u94 94),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z761 15),Z4753,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2002 u40 40),Z5818,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2694 u100 100),(R Z6905 u92 92),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3326,(R Z7693 u94 94),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3666,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1085,(R Z5195 u84 84),Z1085,Z1085⟩,⟨Z2218,(R (R Z6179 u24 24) u88 88),Z2218,Z2218⟩,⟨Z2912,(R Z7132 u74 74),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z341 79),Z3879,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1447,Z5369,Z1447,Z1447⟩,⟨(R u102 Z2376 102),(R (R Z6390 u24 24) u88 88),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3088,(R (R Z7310 u24 24) u88 88),Z3088,Z3088⟩⟩,⟨⟨(R u15 Z634 15),Z4486,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1789 u36 36),(R (R Z5712 u36 36) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2541,Z6660,Z2541,Z2541⟩,⟨(R u63 Z3238 63),(R (R Z7541 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4849 u36 36) u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2084,Z5963,Z2084,Z2084⟩,⟨(R u113 Z2738 113),(R (R Z6951 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3412,(R Z7724 u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3739,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1129,(R Z5240 u84 84),Z1129,Z1129⟩,⟨Z2254,Z6216,Z2254,Z2254⟩,⟨Z2971,(R Z7169 u74 74),Z2971,Z2971⟩⟩,⟨⟨(R Z400 u88 88),Z4142,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1502,(R (R Z5444 u36 36) u100 100),Z1502,Z1502⟩,⟨(R u102 Z2394 102),(R Z6459 u92 92),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R Z3120 u92 92),Z7387,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z693,(R (R Z4568 u36 36) u100 100),Z693,Z693⟩,⟨(R u102 Z1899 102),Z5747,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2573 113),(R (R Z6717 u24 24) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3260 127),(R (R Z7564 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z917,(R Z5068 u84 84),Z917,Z917⟩,⟨Z2135,Z6040,Z2135,Z2135⟩,⟨(R u102 Z2782 102),Z6999,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3493,Z7767,Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3506,Z7789,(R u1 Z4 1)⟩,⟨Z960,Z5081,Z960,Z960⟩,⟨Z2140,(R Z6059 u94 94),Z2140,Z2140⟩,⟨Z2790,Z7027,Z2790,Z2790⟩⟩,⟨⟨(R u1 Z200 1),Z3749,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1167,(R (R (R Z5248 u36 36) u84 84) u100 100),Z1167,Z1167⟩,⟨Z2271,Z6227,Z2271,Z2271⟩,⟨(R Z2988 u26 26),(R (R Z7188 u24 24) u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u1 Z421 1),Z4170,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1510,(R (R Z5465 u36 36) u100 100),Z1510,Z1510⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6475 u92 92),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3127 63),(R (R Z7409 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),(R (R Z4579 u36 36) u100 100),(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨Z1911,(R (R Z5762 u36 36) u100 100),Z1911,Z1911⟩,⟨Z2593,Z6754,Z2593,Z2593⟩,⟨(R u63 Z3266 63),(R Z7575 u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3582,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z985,Z5137,Z985,Z985⟩,⟨Z2156,(R Z6103 u74 74),Z2156,Z2156⟩,⟨(R u63 Z2820 63),(R (R (R Z7082 u24 24) u74 74) u88 88),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R Z270 u38 38),Z3799,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u90 Z1267 90),(R (R (R Z5276 u36 36) u84 84) u100 100),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2319,Z6288,Z2319,Z2319⟩,⟨(R u90 Z3009 90),Z7223,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4246 u84 84),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1631 u24 24),(R (R Z5611 u36 36) u100 100),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u104 Z2497 104),Z6548,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3177,(R (R (R Z7504 u24 24) u88 88) u92 92),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z745 79),Z4668,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R Z5778 u36 36) u100 100),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2647,(R Z6826 u92 92),Z2647,Z2647⟩,⟨(R u127 Z3299 127),(R Z7673 u92 92),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3637,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1069,Z5168,Z1069,Z1069⟩,⟨(R Z2187 u74 74),(R Z6148 u74 74),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7113 u74 74) u92 92),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z300,Z3848,Z300,Z300⟩,⟨(R Z1389 u92 92),Z5345,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2354,(R (R Z6368 u24 24) u88 88),Z2354,Z2354⟩,⟨(R u127 Z3061 127),Z7282,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u76 (R Z613 u74 74) 76),Z4348,(R u76 (R Z613 u74 74) 76),(R u76 (R Z613 u74 74) 76)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5668 u36 36) u100 100),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2530 113),Z6600,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3224,(R (R Z7523 u24 24) u88 88),Z3224,Z3224⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R (R Z4774 u36 36) u84 84) u100 100),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u104 Z2010 104),Z5828,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R (R Z2699 u84 84) u100 100),(R (R Z6918 u24 24) u88 88),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3353,(R Z7702 u94 94),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3686,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1096,(R Z5201 u84 84),Z1096,Z1096⟩,⟨Z2231,Z6195,Z2231,Z2231⟩,⟨(R u113 Z2940 113),(R Z7146 u74 74),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z353,Z3885,Z353,Z353⟩,⟨Z1471,(R (R Z5376 u36 36) u100 100),Z1471,Z1471⟩,⟨Z2381,(R (R Z6399 u24 24) u88 88),Z2381,Z2381⟩,⟨Z3096,(R (R Z7317 u24 24) u88 88),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4513 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1813 u100 100),Z5726,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2546 49),Z6672,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3249 127),(R (R Z7553 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4865 u36 36) u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2105,Z5991,Z2105,Z2105⟩,⟨Z2750,(R (R Z6957 u24 24) u88 88),Z2750,Z2750⟩,⟨Z3420,Z7743,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3524,Z7813,(R u1 Z12 1)⟩,⟨(R Z964 u84 84),Z5100,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2144,Z6068,Z2144,Z2144⟩,⟨Z2794,(R Z7043 u74 74),Z2794,Z2794⟩⟩,⟨⟨(R u65 Z225 65),Z3760,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1177 u88 88),(R Z5257 u84 84),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u76 Z2278 76),(R (R Z6240 u24 24) u88 88),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z2992,(R (R (R Z7204 u24 24) u88 88) u94 94),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z449 65),(R Z4206 u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1520,(R (R Z5469 u36 36) u100 100),Z1520,Z1520⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6492 u92 92),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3139 63),Z7485,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R (R Z722 u74 74) u94 94),(R (R Z4587 u36 36) u100 100),(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R (R Z5766 u36 36) u100 100),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u49 Z2606 49),(R (R Z6765 u24 24) u88 88),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨(R u63 Z3270 63),Z7620,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3596,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,Z5144,Z1023,Z1023⟩,⟨Z2164,(R (R (R Z6114 u24 24) u74 74) u88 88),Z2164,Z2164⟩,⟨(R u63 Z2826 63),(R (R (R Z7086 u24 24) u74 74) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z281,Z3814,Z281,Z281⟩,⟨(R u90 Z1323 90),(R Z5303 u84 84),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2338,Z6310,Z2338,Z2338⟩,⟨Z3018,(R Z7244 u94 94),Z3018,Z3018⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4276 u36 36) u100 100),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R (R Z1657 u88 88) u92 92),(R (R Z5616 u36 36) u100 100),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u49 Z2510 49),Z6554,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3196,(R (R (R Z7509 u24 24) u88 88) u92 92),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z749 79),Z4688,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1970 102),(R (R Z5782 u36 36) u100 100),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2660,(R Z6884 u74 74),Z2660,Z2660⟩,⟨Z3318,(R Z7680 u92 92),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3644,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1074,Z5178,Z1074,Z1074⟩,⟨Z2197,(R Z6159 u74 74),Z2197,Z2197⟩,⟨Z2886,(R (R Z7117 u74 74) u92 92),Z2886,Z2886⟩⟩,⟨⟨(R u15 Z309 15),Z3863,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1399,Z5356,Z1399,Z1399⟩,⟨Z2361,(R (R Z6379 u24 24) u88 88),Z2361,Z2361⟩,⟨Z3071,Z7287,Z3071,Z3071⟩⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u92 92),(R (R Z4432 u36 36) u100 100),(R (R u76 (R Z617 u74 74) 76) u92 92),(R (R u76 (R Z617 u74 74) 76) u92 92)⟩,⟨(R u102 Z1755 102),Z5692,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2534 113),Z6615,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R Z3228 u94 94),(R (R Z7528 u24 24) u88 88),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z4789 u36 36) u100 100),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5849,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u49 Z2707 49),(R Z6934 u92 92),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3376,(R Z7709 u94 94),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3710,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1121,(R Z5205 u84 84),Z1121,Z1121⟩,⟨Z2238,Z6200,Z2238,Z2238⟩,⟨(R u113 Z2952 113),(R Z7160 u74 74),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4010 u36 36) u100 100),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1492,(R (R Z5381 u36 36) u100 100),Z1492,Z1492⟩,⟨(R u102 Z2385 102),Z6411,(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨Z3105,Z7328,Z3105,Z3105⟩⟩,⟨⟨(R u79 Z660 79),Z4530,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1871,Z5735,Z1871,Z1871⟩,⟨(R u49 Z2550 49),Z6691,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3253 127),(R (R Z7557 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z886 u26 26),Z4888,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z2112,Z6019,Z2112,Z2112⟩,⟨Z2768,(R Z6978 u92 92),Z2768,Z2768⟩,⟨Z3458,Z7756,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3542,Z7835,(R u65 Z20 65)⟩,⟨Z969,Z5121,Z969,Z969⟩,⟨Z2148,Z6087,Z2148,Z2148⟩,⟨(R u102 Z2798 102),(R Z7052 u74 74),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u65 Z238 65),Z3764,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1235,(R Z5267 u84 84),Z1235,Z1235⟩,⟨(R u76 Z2287 76),Z6256,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u90 Z2998 90),(R (R Z7209 u24 24) u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z466,(R (R (R Z4215 u36 36) u84 84) u100 100),Z466,Z466⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5489,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2467,(R Z6512 u94 94),Z2467,Z2467⟩,⟨(R u127 Z3153 127),(R (R Z7495 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4628,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1958 102),(R (R Z5770 u36 36) u100 100),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2623 113),(R (R (R Z6795 u24 24) u88 88) u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u63 Z3274 63),(R (R Z7637 u92 92) u94 94),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3616,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1048,(R (R Z5149 u36 36) u100 100),Z1048,Z1048⟩,⟨Z2170,(R (R Z6127 u74 74) u94 94),Z2170,Z2170⟩,⟨(R u127 Z2841 127),(R (R (R Z7091 u24 24) u74 74) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u102 Z286 102),Z3826,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u92 92) u94 94),Z5316,(R (R (R u90 (R Z1340 u74 74) 90) u92 92) u94 94),(R (R (R u90 (R Z1340 u74 74) 90) u92 92) u94 94)⟩,⟨Z2343,(R (R Z6350 u24 24) u88 88),Z2343,Z2343⟩,⟨(R u63 Z3036 63),Z7255,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4294,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5653 u36 36) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2515 49),Z6562,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3201,(R (R (R Z7513 u24 24) u88 88) u94 94),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z753 79),Z4716,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1990,(R (R Z5786 u36 36) u100 100),Z1990,Z1990⟩,⟨(R Z2671 u36 36),(R Z6899 u74 74),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3323,(R Z7685 u92 92),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z88,Z3661,Z88,Z88⟩,⟨Z1082,Z5191,Z1082,Z1082⟩,⟨Z2212,Z6172,Z2212,Z2212⟩,⟨(R u104 Z2899 104),(R (R Z7124 u74 74) u94 94),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u79 Z328 79),Z3873,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1415 u12 12) u26 26),Z5365,(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,⟨(R Z2370 u38 38),(R (R Z6386 u24 24) u88 88),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3085,(R (R Z7307 u24 24) u88 88),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z630 15),Z4456,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1786 u36 36),(R (R Z5709 u36 36) u100 100),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2538 113),Z6628,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3234 63),(R (R Z7537 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z793 79),Z4812,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u104 Z2076 104),Z5872,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u113 Z2731 113),(R (R (R Z6948 u24 24) u88 88) u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3395,(R Z7720 u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z147,Z3729,Z147,Z147⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z5235 u84 84),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2243,Z6211,Z2243,Z2243⟩,⟨(R u113 Z2958 113),(R Z7164 u74 74),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z390,Z4036,Z390,Z390⟩,⟨(R Z1496 u94 94),Z5413,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u102 Z2391 102),(R Z6454 u92 92),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3114,(R Z7350 u94 94),Z3114,Z3114⟩⟩,⟨⟨Z689,(R (R Z4562 u36 36) u100 100),Z689,Z689⟩,⟨(R Z1894 u38 38),Z5742,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2570 113),Z6712,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3257 127),(R (R Z7561 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u90 Z907 90),(R Z5062 u84 84),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z2131,(R Z6032 u74 74),Z2131,Z2131⟩,⟨(R Z2778 u38 38),(R Z6988 u94 94),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3488,Z7762,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3559,Z7841,(R u65 Z24 65)⟩,⟨Z978,Z5131,Z978,Z978⟩,⟨Z2152,Z6095,Z2152,Z2152⟩,⟨(R u63 Z2808 63),(R Z7063 u74 74),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z249,Z3773,Z249,Z249⟩,⟨(R Z1260 u26 26),(R (R (R Z5272 u36 36) u84 84) u100 100),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2303,Z6276,Z2303,Z2303⟩,⟨(R u90 Z3004 90),(R (R Z7213 u24 24) u88 88),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R Z4227 u84 84),(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5597,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2478 u40 40),Z6536,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3164 127),(R (R Z7500 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4652,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R (R Z5774 u36 36) u100 100),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u113 Z2634 113),(R (R Z6802 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3294 127),(R Z7647 u92 92),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3620,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1057,(R (R Z5153 u36 36) u100 100),Z1057,Z1057⟩,⟨Z2179,(R Z6135 u74 74),Z2179,Z2179⟩,⟨(R u127 Z2850 127),(R (R Z7096 u74 74) u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u102 Z291 102),Z3831,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1366,Z5326,Z1366,Z1366⟩,⟨Z2348,(R (R Z6362 u24 24) u88 88),Z2348,Z2348⟩,⟨(R u127 Z3050 127),Z7267,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4310,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5660,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2526 113),Z6580,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3214,(R (R (R Z7518 u24 24) u88 88) u94 94),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4758 u36 36) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 Z2004 104),Z5819,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z2695 u84 84),(R Z6906 u94 94),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3327,(R Z7696 u94 94),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3668,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1086,(R Z5196 u84 84),Z1086,Z1086⟩,⟨Z2219,Z6184,Z2219,Z2219⟩,⟨(R u49 Z2917 49),(R Z7133 u74 74),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3880,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1452,Z5370,Z1452,Z1452⟩,⟨Z2377,(R (R Z6392 u24 24) u88 88),Z2377,Z2377⟩,⟨Z3091,(R (R Z7312 u24 24) u88 88),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z645 79),Z4490,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1791,(R (R Z5713 u36 36) u100 100),Z1791,Z1791⟩,⟨(R u49 Z2542 49),Z6663,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3239 63),(R (R Z7542 u24 24) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4855,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2090,(R (R Z5974 u24 24) u88 88),Z2090,Z2090⟩,⟨(R u113 Z2739 113),(R (R Z6953 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3413,(R Z7728 u94 94),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3741,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1141,(R Z5241 u84 84),Z1141,Z1141⟩,⟨(R Z2263 u36 36),Z6219,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z2976,(R Z7171 u74 74),Z2976,Z2976⟩⟩,⟨⟨Z406,(R (R Z4150 u36 36) u100 100),Z406,Z406⟩,⟨Z1503,(R (R Z5454 u36 36) u100 100),Z1503,Z1503⟩,⟨Z2397,(R Z6460 u92 92),Z2397,Z2397⟩,⟨(R Z3121 u92 92),(R (R (R Z7399 u24 24) u88 88) u92 92),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z694,(R (R Z4570 u36 36) u100 100),Z694,Z694⟩,⟨(R u102 Z1900 102),Z5749,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2574 113),(R Z6731 u74 74),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u127 Z3261 127),(R (R Z7565 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z922,(R Z5069 u84 84),Z922,Z922⟩,⟨Z2136,Z6042,Z2136,Z2136⟩,⟨Z2783,Z7004,Z2783,Z2783⟩,⟨Z3495,Z7771,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3510,Z7803,(R u1 Z5 1)⟩,⟨Z961,Z5086,Z961,Z961⟩,⟨Z2141,(R Z6060 u94 94),Z2141,Z2141⟩,⟨(R u102 Z2791 102),Z7032,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u1 Z201 1),Z3756,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1168,(R Z5251 u84 84),Z1168,Z1168⟩,⟨(R u76 Z2272 76),Z6228,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R Z2989 u26 26),Z7198,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u1 Z426 1),Z4172,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1514,(R (R Z5466 u36 36) u100 100),Z1514,Z1514⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6479 u92 92),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3128 63),(R (R Z7410 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z719 u74 74),(R (R Z4580 u36 36) u100 100),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1912,(R (R Z5763 u36 36) u100 100),Z1912,Z1912⟩,⟨Z2594,Z6755,Z2594,Z2594⟩,⟨(R u63 Z3267 63),(R Z7580 u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3585,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z986,(R (R Z5138 u36 36) u100 100),Z986,Z986⟩,⟨Z2157,(R Z6104 u74 74),Z2157,Z2157⟩,⟨(R u63 Z2821 63),(R (R (R (R Z7083 u24 24) u74 74) u88 88) u92 92),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R Z272 u38 38),Z3800,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u90 Z1268 90),(R Z5294 u84 84),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2326,Z6292,Z2326,Z2326⟩,⟨(R u90 Z3010 90),(R Z7234 u92 92),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u15 Z525 15),Z4262,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R Z5613 u36 36) u100 100),(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R (R Z1653 u88 88) u92 92) u94 94)⟩,⟨(R u104 Z2498 104),Z6550,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3182,(R (R (R Z7506 u24 24) u88 88) u92 92),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z746 79),Z4674,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1967 102),(R (R Z5779 u36 36) u100 100),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2652,Z6844,Z2652,Z2652⟩,⟨(R u127 Z3300 127),(R Z7674 u92 92),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3639,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1070,Z5173,Z1070,Z1070⟩,⟨(R Z2188 u74 74),(R Z6151 u74 74),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7114 u74 74) u92 92),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z302 15),Z3854,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1390 u92 92),Z5350,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2355,(R (R Z6370 u24 24) u88 88),Z2355,Z2355⟩,⟨(R u127 Z3062 127),Z7283,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u92 92),Z4352,(R (R u76 (R Z614 u74 74) 76) u92 92),(R (R u76 (R Z614 u74 74) 76) u92 92)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5669 u36 36) u100 100),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2531 113),Z6607,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R Z3225 u94 94),(R (R Z7525 u24 24) u88 88),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4777 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2029,Z5843,Z2029,Z2029⟩,⟨Z2700,Z6927,Z2700,Z2700⟩,⟨Z3357,(R Z7706 u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3697,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1108,(R Z5202 u84 84),Z1108,Z1108⟩,⟨Z2235,Z6196,Z2235,Z2235⟩,⟨(R u113 Z2943 113),(R Z7148 u74 74),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z374 u24 24),Z3886,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1473,(R (R Z5378 u36 36) u100 100),Z1473,Z1473⟩,⟨(R u102 Z2382 102),(R (R Z6400 u24 24) u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3097,(R (R Z7318 u24 24) u88 88),Z3097,Z3097⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4515 u36 36) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1814 u100 100),Z5729,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2547 49),Z6675,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3250 127),(R (R Z7554 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4866 u36 36) u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2107,Z5999,Z2107,Z2107⟩,⟨Z2753,(R (R Z6958 u24 24) u88 88),Z2753,Z2753⟩,⟨Z3452,Z7746,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3525,Z7814,(R u1 Z15 1)⟩,⟨(R Z965 u84 84),Z5116,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2145,Z6071,Z2145,Z2145⟩,⟨(R u102 Z2795 102),(R Z7047 u74 74),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u65 Z226 65),Z3761,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1179 u88 88),(R (R (R Z5258 u36 36) u84 84) u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2280,Z6244,Z2280,Z2280⟩,⟨Z2994,(R (R Z7205 u24 24) u88 88),Z2994,Z2994⟩⟩,⟨⟨(R u65 Z450 65),(R Z4210 u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5470 u36 36) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6494 u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3140 63),(R (R (R Z7489 u24 24) u88 88) u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z723 u74 74) u94 94),(R (R Z4588 u36 36) u100 100),(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R (R Z5767 u36 36) u100 100),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u49 Z2610 49),(R Z6767 u92 92),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3271 63),Z7624,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1025,Z5145,Z1025,Z1025⟩,⟨Z2165,(R (R (R Z6115 u24 24) u74 74) u88 88),Z2165,Z2165⟩,⟨(R u127 Z2834 127),(R (R (R Z7087 u24 24) u74 74) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u102 Z282 102),Z3816,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R (R (R u90 (R Z1335 u74 74) 90) u92 92) u94 94),(R Z5309 u84 84),(R (R (R u90 (R Z1335 u74 74) 90) u92 92) u94 94),(R (R (R u90 (R Z1335 u74 74) 90) u92 92) u94 94)⟩,⟨Z2339,Z6311,Z2339,Z2339⟩,⟨(R u63 Z3024 63),Z7251,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4286,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1659,Z5636,Z1659,Z1659⟩,⟨(R u49 Z2511 49),Z6555,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3197,(R (R (R Z7510 u24 24) u88 88) u92 92),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z750 79),Z4690,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1975 102),(R (R Z5783 u36 36) u100 100),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2665,(R (R (R Z6887 u24 24) u74 74) u88 88),Z2665,Z2665⟩,⟨Z3319,(R Z7682 u92 92),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3645,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1075,Z5183,Z1075,Z1075⟩,⟨Z2198,(R Z6163 u74 74),Z2198,Z2198⟩,⟨(R u104 Z2891 104),(R (R Z7118 u74 74) u94 94),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u15 Z315 15),Z3864,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1401,Z5361,Z1401,Z1401⟩,⟨Z2364,(R (R Z6380 u24 24) u88 88),Z2364,Z2364⟩,⟨Z3073,Z7288,Z3073,Z3073⟩⟩,⟨⟨Z618,Z4440,Z618,Z618⟩,⟨(R Z1762 u100 100),Z5704,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2535 113),Z6619,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R Z3229 u94 94),(R (R Z7529 u24 24) u88 88),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4795,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5865,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u49 Z2717 49),(R Z6935 u94 94),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3378,(R Z7711 u94 94),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3718,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z5207 u84 84),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2240,Z6202,Z2240,Z2240⟩,⟨(R u113 Z2953 113),(R Z7161 u74 74),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4012 u36 36) u100 100),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1493,Z5393,Z1493,Z1493⟩,⟨Z2386,Z6428,Z2386,Z2386⟩,⟨Z3108,Z7329,Z3108,Z3108⟩⟩,⟨⟨Z669,Z4549,Z669,Z669⟩,⟨Z1886,Z5736,Z1886,Z1886⟩,⟨(R u49 Z2551 49),Z6695,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3254 127),(R (R Z7558 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z887,(R Z5057 u84 84),Z887,Z887⟩,⟨Z2115,Z6023,Z2115,Z2115⟩,⟨(R Z2774 u38 38),(R Z6979 u92 92),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3460,Z7757,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3543,Z7836,(R u65 Z21 65)⟩,⟨Z972,Z5125,Z972,Z972⟩,⟨Z2149,Z6088,Z2149,Z2149⟩,⟨(R u102 Z2799 102),(R (R (R Z7054 u24 24) u74 74) u88 88),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u65 Z239 65),Z3765,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1254,(R (R (R Z5269 u36 36) u84 84) u100 100),Z1254,Z1254⟩,⟨(R Z2289 u100 100),Z6260,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u90 Z3001 90),(R (R Z7210 u24 24) u88 88),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R (R (R Z4216 u36 36) u84 84) u100 100),(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5492,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2475 u40 40),(R Z6519 u94 94),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3154 127),(R (R Z7496 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4632,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 Z1959 102),(R (R Z5771 u36 36) u100 100),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2624 113),(R (R Z6796 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3291 127),(R (R Z7639 u92 92) u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3617,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1051,(R (R Z5150 u36 36) u100 100),Z1051,Z1051⟩,⟨Z2173,(R Z6130 u74 74),Z2173,Z2173⟩,⟨(R u127 Z2846 127),(R (R (R Z7092 u24 24) u74 74) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u102 Z288 102),Z3828,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1341,(R (R Z5317 u36 36) u100 100),Z1341,Z1341⟩,⟨Z2344,(R (R (R Z6354 u24 24) u88 88) u92 92),Z2344,Z2344⟩,⟨(R u63 Z3037 63),Z7256,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4296,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5656,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2518 49),Z6563,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3208,(R (R (R Z7514 u24 24) u88 88) u94 94),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z757 79),Z4724,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1999 u40 40),(R (R Z5787 u36 36) u100 100),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2678,Z6902,Z2678,Z2678⟩,⟨Z3324,(R Z7687 u92 92),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3663,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1083,Z5192,Z1083,Z1083⟩,⟨Z2214,Z6174,Z2214,Z2214⟩,⟨(R u104 Z2902 104),(R (R Z7127 u74 74) u94 94),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u79 Z334 79),Z3874,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R Z1418 u12 12) u26 26),Z5366,(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨(R Z2372 u38 38),(R (R Z6387 u24 24) u88 88),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3086,(R (R (R Z7308 u24 24) u88 88) u92 92),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4474 u36 36) u100 100),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z1787 u36 36),(R (R Z5710 u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2539 113),Z6656,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3235 63),(R (R Z7538 u24 24) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z4828 u36 36) u100 100),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u104 (R Z2081 u100 100) 104),Z5890,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u113 Z2732 113),(R (R Z6949 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3397,(R Z7722 u94 94),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z153,Z3733,Z153,Z153⟩,⟨(R Z1127 u94 94),(R Z5236 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2245,Z6212,Z2245,Z2245⟩,⟨Z2965,(R Z7165 u74 74),Z2965,Z2965⟩⟩,⟨⟨(R u104 Z392 104),(R Z4122 u84 84),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R Z1497 u94 94),Z5415,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u102 Z2392 102),(R Z6455 u92 92),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3118,Z7356,Z3118,Z3118⟩⟩,⟨⟨Z690,(R (R Z4564 u36 36) u100 100),Z690,Z690⟩,⟨(R Z1896 u38 38),Z5744,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2571 113),(R Z6713 u74 74),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3258 127),(R (R Z7562 u24 24) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u90 Z908 90),(R (R (R Z5063 u36 36) u84 84) u100 100),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z2133,Z6034,Z2133,Z2133⟩,⟨(R Z2779 u38 38),(R Z6989 u94 94),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3489,Z7765,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3560,Z7844,(R u65 Z25 65)⟩,⟨Z979,Z5134,Z979,Z979⟩,⟨Z2153,Z6096,Z2153,Z2153⟩,⟨(R u63 Z2811 63),(R Z7064 u74 74),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z258,Z3774,Z258,Z258⟩,⟨(R u90 Z1262 90),(R (R (R Z5273 u36 36) u84 84) u100 100),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2304,Z6279,Z2304,Z2304⟩,⟨(R u90 Z3006 90),(R (R Z7214 u24 24) u88 88),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4228 u84 84),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1606,(R (R Z5598 u36 36) u100 100),Z1606,Z1606⟩,⟨(R Z2479 u40 40),Z6539,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3165 127),(R (R (R (R Z7501 u24 24) u88 88) u92 92) u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4656,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R (R Z5775 u36 36) u100 100),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u113 Z2635 113),(R (R Z6803 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3295 127),(R Z7648 u92 92),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3632,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1058,(R (R Z5154 u36 36) u100 100),Z1058,Z1058⟩,⟨(R Z2184 u74 74),(R Z6136 u74 74),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R u127 Z2852 127),(R (R (R Z7107 u74 74) u92 92) u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u102 Z292 102),Z3832,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1381,Z5340,Z1381,Z1381⟩,⟨Z2349,(R (R Z6363 u24 24) u88 88),Z2349,Z2349⟩,⟨(R u127 Z3051 127),Z7268,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u76 Z600 76),Z4320,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5661,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2527 113),Z6587,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3215,(R (R (R Z7519 u24 24) u88 88) u94 94),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z766 15),(R Z4768 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 Z2006 104),Z5822,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6912,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3328,(R Z7697 u94 94),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3670,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1093,(R Z5197 u84 84),Z1093,Z1093⟩,⟨Z2223,(R Z6187 u92 92),Z2223,Z2223⟩,⟨(R u49 Z2920 49),(R Z7134 u74 74),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3881,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1468,Z5371,Z1468,Z1468⟩,⟨Z2378,(R (R Z6394 u24 24) u88 88),Z2378,Z2378⟩,⟨Z3092,(R (R Z7314 u24 24) u88 88),Z3092,Z3092⟩⟩,⟨⟨(R u79 Z646 79),Z4494,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1808,(R (R Z5714 u36 36) u100 100),Z1808,Z1808⟩,⟨(R u49 Z2543 49),Z6667,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3241 63),(R (R Z7544 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4858,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2093,(R (R Z5975 u24 24) u88 88),Z2093,Z2093⟩,⟨(R u113 Z2743 113),(R (R Z6954 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3415,(R Z7730 u94 94),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3742,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1150 u24 24),(R Z5244 u84 84),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R (R Z2264 u12 12) u36 36),Z6222,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z2977,(R (R Z7174 u24 24) u88 88),Z2977,Z2977⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4152 u36 36) u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1504,Z5458,Z1504,Z1504⟩,⟨Z2401,(R Z6463 u92 92),Z2401,Z2401⟩,⟨(R Z3122 u92 92),(R (R (R Z7400 u24 24) u88 88) u94 94),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨Z695,(R (R Z4572 u36 36) u100 100),Z695,Z695⟩,⟨(R u102 Z1901 102),Z5751,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2575 113),(R (R (R Z6734 u24 24) u74 74) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3263 127),(R (R Z7566 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z935,(R Z5071 u84 84),Z935,Z935⟩,⟨Z2137,Z6043,Z2137,Z2137⟩,⟨(R u102 Z2787 102),Z7010,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3496,Z7772,Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3517,Z7806,(R u1 Z8 1)⟩,⟨Z962,(R (R Z5092 u36 36) u100 100),Z962,Z962⟩,⟨Z2142,Z6062,Z2142,Z2142⟩,⟨Z2792,Z7033,Z2792,Z2792⟩⟩,⟨⟨(R u1 Z213 1),Z3758,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1174,(R Z5254 u84 84),Z1174,Z1174⟩,⟨Z2274,Z6232,Z2274,Z2274⟩,⟨(R Z2990 u26 26),(R (R Z7202 u24 24) u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z446 65),Z4186,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1515,(R (R Z5467 u36 36) u100 100),Z1515,Z1515⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6483 u92 92),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3136 63),Z7479,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),(R (R Z4584 u36 36) u100 100),(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨Z1923,(R (R Z5764 u36 36) u100 100),Z1923,Z1923⟩,⟨(R u49 Z2597 49),Z6758,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3268 63),(R Z7583 u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3589,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z990,Z5141,Z990,Z990⟩,⟨Z2159,(R Z6107 u74 74),Z2159,Z2159⟩,⟨(R u63 Z2823 63),(R (R (R (R Z7084 u24 24) u74 74) u88 88) u94 94),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z275,Z3810,Z275,Z275⟩,⟨Z1277,(R Z5296 u84 84),Z1277,Z1277⟩,⟨Z2327,(R (R Z6294 u24 24) u88 88),Z2327,Z2327⟩,⟨(R u90 Z3011 90),(R Z7235 u92 92),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u15 Z529 15),Z4268,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R (R Z1655 u92 92) u94 94),(R (R Z5614 u36 36) u100 100),(R (R Z1655 u92 92) u94 94),(R (R Z1655 u92 92) u94 94)⟩,⟨Z2503,Z6551,Z2503,Z2503⟩,⟨Z3194,(R (R (R Z7507 u24 24) u88 88) u92 92),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z747 79),Z4676,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1968 102),(R (R Z5780 u36 36) u100 100),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2654,Z6870,Z2654,Z2654⟩,⟨Z3316,(R Z7676 u92 92),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3641,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1071,Z5174,Z1071,Z1071⟩,⟨Z2189,(R Z6152 u74 74),Z2189,Z2189⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7115 u74 74) u92 92),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z305 15),Z3860,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1392 u92 92),Z5352,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2358,(R (R Z6371 u24 24) u88 88),Z2358,Z2358⟩,⟨(R u127 Z3063 127),Z7284,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u92 92),Z4422,(R (R u76 (R Z615 u74 74) 76) u92 92),(R (R u76 (R Z615 u74 74) 76) u92 92)⟩,⟨(R Z1736 u36 36),(R (R Z5670 u36 36) u100 100),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2532 113),Z6611,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R Z3226 u94 94),(R (R Z7526 u24 24) u88 88),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4780 u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5844,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u49 Z2705 49),Z6928,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3359,(R Z7707 u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3701,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1109,(R Z5203 u84 84),Z1109,Z1109⟩,⟨Z2236,Z6198,Z2236,Z2236⟩,⟨(R u113 Z2946 113),(R Z7158 u74 74),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3946,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1490,(R (R Z5379 u36 36) u100 100),Z1490,Z1490⟩,⟨(R u102 Z2383 102),(R Z6404 u92 92),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3099,(R (R Z7319 u24 24) u88 88),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4516 u36 36) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1815 u100 100),Z5731,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2548 49),Z6676,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3251 127),(R (R Z7555 u24 24) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z864,(R (R Z4867 u36 36) u100 100),Z864,Z864⟩,⟨Z2108,Z6008,Z2108,Z2108⟩,⟨Z2755,(R (R Z6971 u92 92) u94 94),Z2755,Z2755⟩,⟨Z3455,Z7754,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3536,Z7833,(R u1 Z18 1)⟩,⟨(R Z966 u84 84),(R (R Z5117 u36 36) u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2146,Z6080,Z2146,Z2146⟩,⟨(R u102 Z2796 102),(R Z7048 u74 74),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u65 Z232 65),Z3762,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1180 u88 88),(R Z5261 u84 84),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u76 Z2281 76),(R Z6248 u92 92),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u90 Z2995 90),(R (R Z7206 u24 24) u88 88),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4213 u36 36) u84 84) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5471 u36 36) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2454,(R Z6495 u94 94),Z2454,Z2454⟩,⟨(R u127 Z3151 127),(R (R (R Z7490 u24 24) u88 88) u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4624,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R Z5768 u36 36) u100 100),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u113 Z2621 113),Z6776,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3272 63),Z7625,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨Z35,Z3614,Z35,Z35⟩,⟨Z1038,Z5146,Z1038,Z1038⟩,⟨Z2167,(R (R (R Z6116 u24 24) u74 74) u88 88),Z2167,Z2167⟩,⟨(R u127 Z2837 127),(R (R (R Z7089 u24 24) u74 74) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u102 Z283 102),Z3817,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u92 92) u94 94),(R Z5312 u84 84),(R (R (R u90 (R Z1337 u74 74) 90) u92 92) u94 94),(R (R (R u90 (R Z1337 u74 74) 90) u92 92) u94 94)⟩,⟨Z2340,Z6343,Z2340,Z2340⟩,⟨(R u63 Z3025 63),Z7252,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4288,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5637,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2512 49),Z6558,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3198,(R (R (R Z7511 u24 24) u88 88) u92 92),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z751 79),Z4696,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1977,(R (R Z5784 u36 36) u100 100),Z1977,Z1977⟩,⟨(R Z2668 u36 36),(R (R Z6889 u74 74) u92 92),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3320,(R Z7683 u92 92),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3647,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1076,Z5186,Z1076,Z1076⟩,⟨Z2210,(R Z6164 u74 74),Z2210,Z2210⟩,⟨Z2896,(R (R Z7122 u74 74) u94 94),Z2896,Z2896⟩⟩,⟨⟨(R u15 Z318 15),Z3866,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1403,Z5362,Z1403,Z1403⟩,⟨Z2367,(R (R Z6383 u24 24) u88 88),Z2367,Z2367⟩,⟨Z3080,Z7289,Z3080,Z3080⟩⟩,⟨⟨(R u15 Z621 15),Z4444,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1765,Z5706,Z1765,Z1765⟩,⟨(R u113 Z2536 113),Z6623,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3232 63),(R (R Z7530 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4797,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5869,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u49 Z2719 49),Z6942,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3380,(R Z7718 u94 94),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3719,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z5209 u84 84),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2241,Z6204,Z2241,Z2241⟩,⟨(R u113 Z2955 113),(R Z7162 u74 74),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z380,Z4024,Z380,Z380⟩,⟨(R Z1494 u94 94),Z5399,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u102 Z2388 102),Z6444,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3109,(R Z7348 u94 94),Z3109,Z3109⟩⟩,⟨⟨Z671,Z4551,Z671,Z671⟩,⟨(R Z1892 u38 38),Z5737,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2568 113),Z6700,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3255 127),(R (R Z7559 u24 24) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z888 u26 26),(R Z5060 u84 84),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2116,Z6028,Z2116,Z2116⟩,⟨(R Z2776 u38 38),(R Z6980 u92 92),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3465,Z7758,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3553,Z7839,(R u65 Z22 65)⟩,⟨Z973,Z5127,Z973,Z973⟩,⟨Z2150,Z6091,Z2150,Z2150⟩,⟨Z2801,(R Z7058 u74 74),Z2801,Z2801⟩⟩,⟨⟨Z244,Z3769,Z244,Z244⟩,⟨(R Z1256 u26 26),(R (R (R Z5270 u36 36) u84 84) u100 100),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2295,Z6264,Z2295,Z2295⟩,⟨Z3002,(R (R Z7211 u24 24) u88 88),Z3002,Z3002⟩⟩,⟨⟨(R Z481 u12 12),(R Z4225 u84 84),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5493,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2476 u40 40),(R Z6520 u94 94),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3162 127),(R (R Z7497 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4636,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1960 102),(R (R Z5772 u36 36) u100 100),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2632 113),(R (R Z6800 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3292 127),(R (R Z7640 u92 92) u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3618,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1052,(R (R Z5151 u36 36) u100 100),Z1052,Z1052⟩,⟨Z2174,(R Z6131 u74 74),Z2174,Z2174⟩,⟨(R u127 Z2847 127),(R (R (R Z7093 u24 24) u74 74) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u102 Z289 102),Z3829,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1343,Z5320,Z1343,Z1343⟩,⟨Z2345,(R (R (R Z6356 u24 24) u88 88) u92 92),Z2345,Z2345⟩,⟨(R u127 Z3045 127),Z7260,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4298,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5657,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2524 49),Z6566,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3209,(R (R (R Z7516 u24 24) u88 88) u94 94),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z760 15),(R Z4751 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2001 u40 40),(R (R Z5788 u36 36) u100 100),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2684,(R (R Z6903 u24 24) u88 88),Z2684,Z2684⟩,⟨Z3325,(R Z7691 u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3665,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1084,(R Z5193 u84 84),Z1084,Z1084⟩,⟨Z2217,(R (R Z6178 u24 24) u88 88),Z2217,Z2217⟩,⟨(R Z2907 u88 88),(R Z7131 u74 74),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 Z340 79),Z3875,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1420 u12 12) u26 26),Z5367,(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨Z2375,(R (R Z6388 u24 24) u88 88),Z2375,Z2375⟩,⟨Z3087,(R (R (R Z7309 u24 24) u88 88) u94 94),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4476 u36 36) u100 100),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R Z1788 u36 36),(R (R Z5711 u36 36) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2540 113),Z6659,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3237 63),(R (R Z7540 u24 24) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4839 u36 36) u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2083,(R Z5959 u74 74),Z2083,Z2083⟩,⟨(R u113 Z2733 113),(R (R Z6950 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3399,(R Z7723 u94 94),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3735,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R (R Z1128 u88 88) u94 94),(R (R (R Z5237 u36 36) u84 84) u100 100),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2248,Z6215,Z2248,Z2248⟩,⟨Z2966,(R Z7166 u74 74),Z2966,Z2966⟩⟩,⟨⟨(R u104 Z397 104),Z4138,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1499,(R (R Z5433 u36 36) u100 100),Z1499,Z1499⟩,⟨Z2393,(R Z6456 u92 92),Z2393,Z2393⟩,⟨(R Z3119 u92 92),Z7361,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z691,(R (R Z4565 u36 36) u100 100),Z691,Z691⟩,⟨Z1897,Z5746,Z1897,Z1897⟩,⟨(R u113 Z2572 113),Z6714,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3259 127),(R (R Z7563 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z913 u84 84),(R Z5066 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2134,Z6036,Z2134,Z2134⟩,⟨Z2781,Z6996,Z2781,Z2781⟩,⟨Z3491,Z7766,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3561,Z7847,(R u65 Z26 65)⟩,⟨Z980,Z5135,Z980,Z980⟩,⟨Z2154,Z6100,Z2154,Z2154⟩,⟨(R u63 Z2814 63),(R Z7067 u74 74),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z261,Z3793,Z261,Z261⟩,⟨(R u90 Z1264 90),(R (R (R Z5274 u36 36) u84 84) u100 100),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2317,Z6280,Z2317,Z2317⟩,⟨(R u90 Z3007 90),Z7218,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),(R Z4238 u84 84),(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨Z1629,Z5601,Z1629,Z1629⟩,⟨(R u104 Z2491 104),Z6546,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R u127 Z3166 127),(R (R (R Z7502 u24 24) u88 88) u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4660,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R (R Z5776 u36 36) u100 100),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u113 Z2636 113),(R (R Z6804 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u127 Z3296 127),(R Z7651 u92 92),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3633,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1059,(R (R Z5155 u36 36) u100 100),Z1059,Z1059⟩,⟨(R Z2185 u74 74),(R Z6139 u74 74),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z2859,(R (R Z7108 u74 74) u92 92),Z2859,Z2859⟩⟩,⟨⟨(R u102 Z293 102),Z3842,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1382,Z5341,Z1382,Z1382⟩,⟨Z2351,(R (R Z6364 u24 24) u88 88),Z2351,Z2351⟩,⟨(R u127 Z3056 127),Z7278,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u76 Z609 76),(R (R Z4330 u36 36) u100 100),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1712,Z5662,Z1712,Z1712⟩,⟨(R u113 Z2528 113),Z6591,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3217,(R (R (R Z7520 u24 24) u88 88) u94 94),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z767 15),(R Z4771 u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z2007 104),Z5824,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6913,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3351,(R Z7700 u94 94),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3680,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1094,(R (R (R Z5198 u36 36) u84 84) u100 100),Z1094,Z1094⟩,⟨Z2224,(R Z6188 u92 92),Z2224,Z2224⟩,⟨(R u49 Z2921 49),(R Z7135 u74 74),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3882,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1469,Z5372,Z1469,Z1469⟩,⟨(R u102 Z2379 102),(R (R Z6395 u24 24) u88 88),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3094,(R (R Z7315 u24 24) u88 88),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z647 79),Z4502,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1810,(R (R Z5715 u36 36) u100 100),Z1810,Z1810⟩,⟨(R u49 Z2544 49),Z6668,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3247 63),(R (R Z7545 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z4861 u36 36) u100 100),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2096,Z5980,Z2096,Z2096⟩,⟨(R u113 Z2744 113),(R (R Z6955 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3417,(R Z7731 u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z194,Z3745,Z194,Z194⟩,⟨(R Z1153 u24 24),(R Z5246 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R Z2266 u12 12) u36 36),Z6223,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨Z2982,Z7175,Z2982,Z2982⟩⟩,⟨⟨(R u1 Z414 1),Z4162,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1508,Z5461,Z1508,Z1508⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6471 u92 92),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3123 u92 92),(R (R Z7401 u24 24) u88 88),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨Z706,(R (R Z4576 u36 36) u100 100),Z706,Z706⟩,⟨(R u102 Z1905 102),Z5752,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2576 113),(R Z6738 u74 74),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3264,(R Z7572 u92 92),Z3264,Z3264⟩⟩,⟨⟨Z937,(R Z5072 u84 84),Z937,Z937⟩,⟨Z2138,(R (R Z6046 u24 24) u88 88),Z2138,Z2138⟩,⟨Z2788,Z7012,Z2788,Z2788⟩,⟨Z3498,Z7787,Z3498,Z3498⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30753 ok30753)
