import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s25613 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3449251) (lf 57349) (lf 57349)) (node (lf 7046766601) (lf 116555749425196) (lf 7046766601) (lf 7046766601)) (node (lf 133605361361107) (lf 7969885227341442498568) (lf 133605361361107) (lf 133605361361107)) (node (lf 9298276040563618513108) (lf 8707908145663846449220) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 5033385995) (lf 92361929850896) (lf 5033385995) (lf 5033385995)) (node (lf 11216124835161132302352) (lf 630578720997998600) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 1108004270018969750) (lf 9002902897670079692812) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 16846250203)) (node (node (lf 954848892909928580) (lf 954848888546885656) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136351858475176) (lf 882798991828877354) (lf 136351858475176) (lf 136351858475176)) (node (lf 2105561) (lf 9003056024455457079316) (lf 2105561) (lf 2105561)) (lf 3187075)) (node (node (lf 8117288054694580748428) (lf 7822284264148849655836) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 614467) (lf 8559919828922833928200) (lf 614467) (lf 614467)) (node (lf 7315742795) (lf 8560136028093227171896) (lf 7315742795) (lf 7315742795)) (lf 3350935))) (node (node (node (lf 1409359877) (lf 3441023) (lf 1409359877) (lf 1409359877)) (node (lf 129205167055019) (lf 7896071250339426730030) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327135158341) (lf 8707908112678497615880) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880247) (lf 8707908156658962727000) (lf 16577880247) (lf 16577880247))) (node (node (lf 9887652997286160605194) (lf 136347495268368) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 7852154901) (lf 1098983321566609416) (lf 7852154901) (lf 7852154901)) (node (lf 136354006221012) (lf 6789203541226405904404) (lf 136354006221012) (lf 136354006221012)) (lf 139105067245757)) (node (node (lf 13745439023113) (lf 119852807585816) (lf 13745439023113) (lf 13745439023113)) (node (lf 9224227824150619963546) (lf 909834883244310596) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990851) (lf 8560262118987189125158) (lf 1990851) (lf 1990851)) (lf 3440913)) (node (node (lf 1269911) (lf 92364211585064) (lf 1269911) (lf 1269911)) (node (lf 126457193447558) (lf 6789149491433807593480) (lf 126457193447558) (lf 126457193447558)) (node (lf 68727060930605) (lf 9002956965054864048184) (lf 68727060930605) (lf 68727060930605)) (lf 3260743))) (node (node (node (lf 4764803079) (lf 7516741676) (lf 4764803079) (lf 4764803079)) (node (lf 3154468903) (lf 864793390553235514) (lf 3154468903) (lf 3154468903)) (node (lf 119311307530389) (lf 7231889365801174908940) (lf 119311307530389) (lf 119311307530389)) (lf 136905775554793)) (node (node (lf 1140957193) (lf 100063074762768) (lf 1140957193) (lf 1140957193)) (node (lf 135802102669491) (lf 945832893937762316) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718605909) (lf 7305757411287486660628) (lf 68725718605909) (lf 68725718605909)) (lf 9445872510601273245884)) (node (node (lf 6107389979) (lf 105560632983576) (lf 6107389979) (lf 6107389979)) (node (lf 4094009373) (lf 990902975072010314) (lf 4094009373) (lf 4094009373)) (node (lf 2007269) (lf 8117414162626811232298) (lf 2007269) (lf 2007269)) (lf 3522845)) (node (node (lf 15369314437) (lf 1134999473396514856) (lf 15369314437) (lf 15369314437)) (node (lf 12175328513094792527882) (lf 9002776794681489833992) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584211053) (lf 7969885255928744820796) (lf 7584211053) (lf 7584211053)) (lf 3408215))) (node (node (node (lf 1140924421) (lf 105557411430416) (lf 1140924421) (lf 1140924421)) (node (lf 4362461201) (lf 116555749425230) (lf 4362461201) (lf 4362461201)) (node (lf 9002984002601856041108) (lf 9002839847275296391180) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 9445854497302812360920)) (node (node (lf 12013756563) (lf 7516831760) (lf 12013756563) (lf 12013756563)) (node (lf 35737953558553) (lf 990873288258060308) (lf 35737953558553) (lf 35737953558553)) (node (lf 139103053766813) (lf 8117459186528457113620) (lf 139103053766813) (lf 139103053766813)) (lf 2023615)) (node (node (lf 51131384569869) (lf 1135043453861691416) (lf 51131384569869) (lf 51131384569869)) (node (lf 1581247) (lf 1062970465587003455) (lf 1581247) (lf 1581247)) (node (lf 1908841) (lf 8560136024794692288562) (lf 1908841) (lf 1908841)) (lf 3211569)) (node (node (lf 100617059360903) (lf 1135007169977434156) (lf 100617059360903) (lf 100617059360903)) (node (lf 1941645) (lf 7231970428395444469768) (lf 1941645) (lf 1941645)) (node (lf 9224480056519836713138) (lf 8560181070686570725444) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3260777)))) (node (node (node (node (lf 155659) (lf 3187075) (lf 155659) (lf 155659)) (node (lf 101716168335497) (lf 1117010363385823276) (lf 101716168335497) (lf 101716168335497)) (node (lf 8043744303020015894674) (lf 8560199052099731406856) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1135041812513980628) (lf 9003002008747719229510) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 11476770955) (lf 92366493253648) (lf 11476770955) (lf 11476770955)) (node (lf 102816619585683) (lf 860285394489851912) (lf 102816619585683) (lf 102816619585683)) (node (lf 48934106603545) (lf 8560280119092047478796) (lf 48934106603545) (lf 48934106603545)) (lf 68727732019293)) (node (node (lf 116558702747780) (lf 819747494782369816) (lf 116558702747780) (lf 116558702747780)) (node (lf 94905178124558541550665754) (lf 1062942977796333610) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 876645) (lf 9002812839971183280166) (lf 876645) (lf 876645)) (lf 3285391)) (node (node (lf 8117414157133615890572) (lf 981870486714171420) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1663171) (lf 6272559592575707807752) (lf 1663171) (lf 1663171)) (node (lf 16040960235) (lf 7748515317645549535288) (lf 16040960235) (lf 16040960235)) (lf 3473729))) (node (node (node (lf 4630683653) (lf 4496654352) (lf 4630683653) (lf 4630683653)) (node (lf 128655344099466) (lf 954858786031042606) (lf 128655344099466) (lf 128655344099466)) (node (lf 64327672078421) (lf 6936642381429482881036) (lf 64327672078421) (lf 64327672078421)) (node (lf 9150697582724241866934) (lf 9003074078436385194076) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537246853) (lf 864786790262095888) (lf 10537246853) (lf 10537246853)) (node (lf 7852236821) (lf 747674510333100044) (lf 7852236821) (lf 7852236821)) (node (lf 51133398212635) (lf 9002812830075578630164) (lf 51133398212635) (lf 51133398212635)) (lf 141304224719069)) (node (node (lf 48932092846101) (lf 864786790262095896) (lf 48932092846101) (lf 48932092846101)) (node (lf 35738222026797) (lf 1044942878508122180) (lf 35738222026797) (lf 35738222026797)) (node (lf 7852597349) (lf 9003074048749571244070) (lf 7852597349) (lf 7852597349)) (lf 3326229)) (node (node (lf 855771900466610318) (lf 92366493286440) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 4765294601) (lf 7748380183268449107976) (lf 4765294601) (lf 4765294601)) (node (lf 13429788191944845590572) (lf 8707854095871248138296) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3195211))) (node (node (node (lf 11208302727) (lf 138546787147820) (lf 11208302727) (lf 11208302727)) (node (lf 131403384938639) (lf 954868679756595264) (lf 131403384938639) (lf 131403384938639)) (node (lf 117112149942421) (lf 8707628891700623392780) (lf 117112149942421) (lf 117112149942421)) (lf 136905775456441)) (node (node (lf 1204243) (lf 954865381221548048) (lf 1204243) (lf 1204243)) (node (lf 100617327796375) (lf 1044912086343999500) (lf 100617327796375) (lf 100617327796375)) (node (lf 1567320846287716436) (lf 8117414150532183326740) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 1007735)) (node (node (lf 12550643867) (lf 136347495546904) (lf 12550643867) (lf 12550643867)) (node (lf 106115557187741) (lf 1098989367538212938) (lf 106115557187741) (lf 106115557187741)) (node (lf 7047274535) (lf 7305793452179133595690) (lf 7047274535) (lf 7047274535)) (lf 3490079)) (node (node (lf 15302197380) (lf 954858784151683116) (lf 15302197380) (lf 15302197380)) (node (lf 14698504331) (lf 8707664918298619166728) (lf 14698504331) (lf 14698504331)) (node (lf 13577380161132323242088) (lf 8560199080687033729084) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3178845))) (node (node (node (lf 2751668233) (lf 7516389392) (lf 2751668233) (lf 2751668233)) (node (lf 3020234769) (lf 1135024762163740750) (lf 3020234769) (lf 3020234769)) (node (lf 103366625961301253300994070) (lf 7969840193544191967244) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 9445854497302006923448)) (node (node (lf 1220629) (lf 1117009263874179088) (lf 1220629) (lf 1220629)) (node (lf 8120705081) (lf 1098983322371915796) (lf 8120705081) (lf 8120705081)) (node (lf 2072797) (lf 9002920916466635718676) (lf 2072797) (lf 2072797)) (lf 8658067569)) (node (node (lf 85837127663781805736230924) (lf 819740897712635932) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1581121) (lf 1062977062656868447) (lf 1581121) (lf 1581121)) (node (lf 7584161833) (lf 9002893911361545863218) (lf 7584161833) (lf 7584161833)) (lf 3424565)) (node (node (lf 1035923583082487942) (lf 1116994970222805036) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12322920488879339946054) (lf 7969840191345168711688) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 68727597867093) (lf 7969939303522319876164) (lf 68727597867093) (lf 68727597867093)) (lf 3260781)))) (node (node (node (node (lf 1204357) (lf 3391869) (lf 1204357) (lf 1204357)) (node (lf 15637881001) (lf 136347495825452) (lf 15637881001) (lf 15637881001)) (node (lf 1744981) (lf 8707809033486695284744) (lf 1744981) (lf 1744981)) (node (lf 8121147447) (lf 8707836095766389784658) (lf 8121147447) (lf 8121147447))) (node (node (lf 13624369291) (lf 100059182366736) (lf 13624369291) (lf 13624369291)) (node (lf 133053390700723) (lf 891817738707189768) (lf 133053390700723) (lf 133053390700723)) (node (lf 8120901717) (lf 6789149498030877360148) (lf 8120901717) (lf 8120901717)) (lf 68726792364093)) (node (node (lf 3691175955) (lf 1134999473395925016) (lf 3691175955) (lf 3691175955)) (node (lf 138001394393267) (lf 882808887433527356) (lf 138001394393267) (lf 138001394393267)) (node (lf 106994141370981130044981282) (lf 8117414160427787976742) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326217)) (node (node (lf 221199) (lf 9298113862040845713436) (lf 221199) (lf 221199)) (node (lf 1026937276495052932) (lf 7305577260705321746440) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040943787) (lf 8707746009480191049784) (lf 16040943787) (lf 16040943787)) (lf 3178821))) (node (node (node (lf 13221568645) (lf 13087146000) (lf 13221568645) (lf 13221568645)) (node (lf 7315234859) (lf 7822284278442500816950) (lf 7315234859) (lf 7315234859)) (node (lf 64327403610133) (lf 8707529812508821061644) (lf 64327403610133) (lf 64327403610133)) (lf 66528306077753)) (node (node (lf 5301723147) (lf 95665028186128) (lf 5301723147) (lf 5301723147)) (node (lf 1387172460931514388) (lf 860290892316508172) (lf 1387172460931514388) (lf 1387172460931514388)) (node (lf 138003407855819) (lf 7453313349478921994260) (lf 138003407855819) (lf 138003407855819)) (lf 139104664527037)) (node (node (lf 84628054144109948558278664) (lf 954863182198259736) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 8389107771) (lf 909835989198389318) (lf 8389107771) (lf 8389107771)) (node (lf 7852564549) (lf 7305739408983605051434) (lf 7852564549) (lf 7852564549)) (lf 3473689)) (node (node (lf 2214797329) (lf 7084369471799921393704) (lf 2214797329) (lf 2214797329)) (node (lf 7047159877) (lf 8707610875103090622472) (lf 7047159877) (lf 7047159877)) (node (lf 138554371817700) (lf 9003074058645175894072) (lf 138554371817700) (lf 138554371817700)) (lf 3359055))) (node (node (node (lf 11208417415) (lf 116555749425187) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176664227982) (lf 954868681635692608) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510599237781) (lf 9002812825677532119052) (lf 121510599237781) (lf 121510599237781)) (lf 141303956283577)) (node (node (lf 5570453523) (lf 954868679756480528) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651925142) (lf 860278798225293332) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1567320846287667228) (lf 7305793440084505690132) (lf 1567320846287667228) (lf 1567320846287667228)) (lf 2105595)) (node (node (lf 12550627467) (lf 1117009263874179096) (lf 12550627467) (lf 12550627467)) (node (lf 105565801365660) (lf 1098993765584724050) (lf 105565801365660) (lf 105565801365660)) (node (lf 15638257863) (lf 9002983978956046925866) (lf 15638257863) (lf 15638257863)) (lf 3260711)) (node (node (lf 88859811084653856798556166) (lf 1116988373152940076) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1941707) (lf 7305739390291907379208) (lf 1941707) (lf 1941707)) (node (lf 16846332147) (lf 8560280145480326545468) (lf 16846332147) (lf 16846332147)) (lf 3342685))) (node (node (node (lf 92368171745412) (lf 85764859985936) (lf 92368171745412) (lf 92368171745412)) (node (lf 7583670289) (lf 138546787516494) (lf 7583670289) (lf 7583670289)) (node (lf 135804250415315) (lf 7305793435686459179020) (lf 135804250415315) (lf 135804250415315)) (lf 8255135803)) (node (node (lf 1677893637) (lf 1135024762163740688) (lf 1677893637) (lf 1677893637)) (node (lf 66524816023577) (lf 860290894061338662) (lf 66524816023577) (lf 66524816023577)) (node (lf 14832803997) (lf 9002956945263654748180) (lf 14832803997) (lf 14832803997)) (lf 8657969217)) (node (node (lf 88521223348365) (lf 85769423519772) (lf 88521223348365) (lf 88521223348365)) (node (lf 141300197728441) (lf 5460866824533992112136) (lf 141300197728441) (lf 141300197728441)) (node (lf 136904835899561) (lf 9002983983354093436978) (lf 136904835899561) (lf 136904835899561)) (lf 3408183)) (node (node (lf 3825541159) (lf 963875879145439276) (lf 3825541159) (lf 3825541159)) (node (lf 50033618231379) (lf 9002857859474782650376) (lf 50033618231379) (lf 50033618231379)) (node (lf 112434676557187077582389332) (lf 9002956971651933814852) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3441009)))) (node (node (node (node (lf 1204363) (lf 3539325) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 819750797209681966) (lf 1400875) (lf 1400875)) (node (lf 48933972369429) (lf 9002983960264349253640) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712130791) (lf 9003056058540317540434) (lf 16712130791) (lf 16712130791))) (node (node (lf 24740152582149) (lf 116553870049296) (lf 24740152582149) (lf 24740152582149)) (node (lf 3825623061) (lf 990866691188293640) (lf 3825623061) (lf 3825623061)) (node (lf 14564384981) (lf 6789167512429386874900) (lf 14564384981) (lf 14564384981)) (lf 114852675792889672121417788)) (node (node (lf 12282159239) (lf 105557411594264) (lf 12282159239) (lf 12282159239)) (node (lf 138001260109979) (lf 1044938474622804028) (lf 138001260109979) (lf 138001260109979)) (node (lf 1876163) (lf 8560172046994641551398) (lf 1876163) (lf 1876163)) (lf 3260685)) (node (node (lf 1319067) (lf 783718697226567720) (lf 1319067) (lf 1319067)) (node (lf 47834057990151) (lf 8707529810309797806088) (lf 47834057990151) (lf 47834057990151)) (node (lf 9224444023324234301610) (lf 8707755016679445807160) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3293509))) (node (node (node (lf 13221666949) (lf 92366493253667) (lf 13221666949) (lf 13221666949)) (node (lf 7315234829) (lf 954863184077553718) (lf 7315234829) (lf 7315234829)) (node (lf 64327135043605) (lf 8560036924712169029644) (lf 64327135043605) (lf 64327135043605)) (lf 113643749955258445950812216)) (node (node (lf 11745222791) (lf 864791188308672528) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730989123407855638) (lf 891817738975625228) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 990912328639266970) (lf 8560117993903508357140) (lf 990912328639266970) (lf 990912328639266970)) (lf 9445872513900345131196)) (node (node (lf 84628054252200188107194376) (lf 1135007169977434136) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8389140541) (lf 1062958370959122502) (lf 8389140541) (lf 8389140541)) (node (lf 1908965) (lf 9002839863767970807850) (lf 1908965) (lf 1908965)) (lf 3375389)) (node (node (lf 1319069) (lf 92366493564968) (lf 1319069) (lf 1319069)) (node (lf 1477237858288320520) (lf 7231889363602151653384) (lf 1477237858288320520) (lf 1477237858288320520)) (node (lf 16040943791) (lf 8117450201319434911804) (lf 16040943791) (lf 16040943791)) (lf 3162451))) (node (node (node (lf 1122313) (lf 2952986640) (lf 1122313) (lf 1122313)) (node (lf 3154485265) (lf 1116998268758130752) (lf 3154485265) (lf 3154485265)) (node (lf 134705007206549) (lf 7969822179145682452492) (lf 134705007206549) (lf 134705007206549)) (lf 141303956185305)) (node (node (lf 12013707411) (lf 1135012667535654928) (lf 12013707411) (lf 12013707411)) (node (lf 4362543159) (lf 891794096455729172) (lf 4362543159) (lf 4362543159)) (node (lf 14832853149) (lf 8560172037099036901396) (lf 14832853149) (lf 14832853149)) (lf 2056439)) (node (node (lf 51129505521677) (lf 1135024762163740696) (lf 51129505521677) (lf 51129505521677)) (node (lf 138551351550108) (lf 1062968266563772504) (lf 138551351550108) (lf 138551351550108)) (node (lf 16577781959) (lf 6936804531906789441586) (lf 16577781959) (lf 16577781959)) (lf 3260715)) (node (node (lf 96218610196615) (lf 963870381587218476) (lf 96218610196615) (lf 96218610196615)) (node (lf 1941701) (lf 8117396129536604045320) (lf 1941701) (lf 1941701)) (node (lf 16577880243) (lf 9003074060844199149628) (lf 16577880243) (lf 16577880243)) (lf 3228003))) (node (node (node (lf 1006739467) (lf 864776894657298448) (lf 1006739467) (lf 1006739467)) (node (lf 7583834129) (lf 1117010363386036310) (lf 7583834129) (lf 7583834129)) (node (lf 135804250415255) (lf 9002893890470824935436) (lf 135804250415255) (lf 135804250415255)) (lf 16980599003)) (node (node (lf 83418980732527781374738436) (lf 138546787516432) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 136901614297257) (lf 1062954526560845862) (lf 136901614297257) (lf 136901614297257)) (node (lf 778327) (lf 9002983966861419020308) (lf 778327) (lf 778327)) (lf 2105593)) (node (node (lf 121506572181645) (lf 783712104586002460) (lf 121506572181645) (lf 121506572181645)) (node (lf 1153027620231151776) (lf 6936606350433440595976) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1117020816129425576) (lf 7231970454783723536440) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3359035)) (node (node (lf 57728185999399) (lf 1135012667535654956) (lf 57728185999399) (lf 57728185999399)) (node (lf 102158438020455122562727954) (lf 8117450172732132589576) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104933028069) (lf 9002983993249698086980) (lf 139104933028069) (lf 139104933028069)) (lf 3252619))))) (node (node (node (node (node (lf 90117) (lf 3473785) (lf 90117) (lf 90117)) (node (lf 12416524455) (lf 1117009263874179116) (lf 12416524455) (lf 12416524455)) (node (lf 120410819158163) (lf 8560181037701221892104) (lf 120410819158163) (lf 120410819158163)) (node (lf 1135043461982863588) (lf 9003056050843736145988) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5033517067) (lf 783718697226534928) (lf 5033517067) (lf 5033517067)) (node (lf 1466419) (lf 860268901815189512) (lf 1466419) (lf 1466419)) (node (lf 1108003719927611542) (lf 8560262104693537964044) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 16846250171)) (node (node (lf 116558702747794) (lf 85769423388696) (lf 116558702747794) (lf 116558702747794)) (node (lf 136352328261800) (lf 891817740988891178) (lf 136352328261800) (lf 136352328261800)) (node (lf 1777825) (lf 9003074038853966594068) (lf 1777825) (lf 1777825)) (lf 3195139)) (node (node (lf 8117414157133615939732) (lf 864776897878818844) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 680003) (lf 8707493781512778776584) (lf 680003) (lf 680003)) (node (lf 7315742763) (lf 8707709980683172020280) (lf 7315742763) (lf 7315742763)) (lf 3375425))) (node (node (node (lf 4630585349) (lf 3539327) (lf 4630585349) (lf 4630585349)) (node (lf 102266259726474) (lf 864786793483468846) (lf 102266259726474) (lf 102266259726474)) (node (lf 46734814781461) (lf 9003056017858387312648) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781975) (lf 9003056061838852423768) (lf 16577781975) (lf 16577781975))) (node (node (lf 9887652997285959254020) (lf 138546786959376) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 4094107669) (lf 1098953083654496264) (lf 4094107669) (lf 4094107669)) (node (lf 1794139) (lf 6936777493816350752788) (lf 1794139) (lf 1794139)) (lf 139105067180253)) (node (node (lf 18143619751945) (lf 7516553240) (lf 18143619751945) (lf 18143619751945)) (node (lf 9224227823600260169882) (lf 945863680263340100) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1089999768121016514) (lf 8560280133385698639910) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3457297)) (node (node (lf 1269903) (lf 954855485616783400) (lf 1269903) (lf 1269903)) (node (lf 1035945575395639430) (lf 6936723444023752441864) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13429788193594314408036) (lf 8117540271112959230008) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3375433))) (node (node (node (lf 4765048839) (lf 13087146028) (lf 4765048839) (lf 4765048839)) (node (lf 96218744414351) (lf 9298023806540972556346) (lf 96218744414351) (lf 96218744414351)) (node (lf 134705007206611) (lf 7305676342096147333132) (lf 134705007206611) (lf 134705007206611)) (lf 136905775554777)) (node (node (lf 2214731789) (lf 1116992771199516688) (lf 2214731789) (lf 2214731789)) (node (lf 101717107859607) (lf 972854491702034444) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398294557) (lf 7453331363877431509012) (lf 51133398294557) (lf 51133398294557)) (lf 1056891)) (node (node (lf 85232590957988797898440714) (lf 1116998268757737496) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8389107757) (lf 1044946177043005514) (lf 8389107757) (lf 8389107757)) (node (lf 1876165) (lf 8560136020396645777450) (lf 1876165) (lf 1876165)) (lf 3359007)) (node (node (lf 1376388) (lf 819750793317302316) (lf 1376388) (lf 1376388)) (node (lf 12175328519691862294538) (lf 6789203534629336137736) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584194665) (lf 8117459208518689669180) (lf 7584194665) (lf 7584194665)) (lf 3424599))) (node (node (node (lf 22541666230281) (lf 5234688016) (lf 22541666230281) (lf 22541666230281)) (node (lf 7583834159) (lf 1135023662652096590) (lf 7583834159) (lf 7583834159)) (node (lf 9003002017000365523092) (lf 7231970430594467725324) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 9445854497302812360888)) (node (node (lf 14161240211) (lf 136347495546896) (lf 14161240211) (lf 14161240211)) (node (lf 66524279136281) (lf 1044916484390510612) (lf 66524279136281) (lf 66524279136281)) (node (lf 1810645) (lf 8560181044298291658772) (lf 1810645) (lf 1810645)) (lf 1958079)) (node (node (lf 85835946946058649289785356) (lf 756690502258327580) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564859) (lf 1062970465587028060) (lf 1564859) (lf 1564859)) (node (lf 66528037642343) (lf 8707709977384637136946) (lf 66528037642343) (lf 66528037642343)) (lf 3244337)) (node (node (lf 127005875364007) (lf 864793387331960876) (lf 127005875364007) (lf 127005875364007)) (node (lf 15906611341) (lf 7305757404690416893960) (lf 15906611341) (lf 15906611341)) (node (lf 2007157) (lf 8707755023276515573828) (lf 2007157) (lf 2007157)) (lf 3178861)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128105521160359) (lf 119854284357676) (lf 128105521160359) (lf 128105521160359)) (node (lf 8929188018558074372242) (lf 8707773004689676255240) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1135043461982748884) (lf 8707908146763358076998) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 11476787339) (lf 1116985074618007568) (lf 11476787339) (lf 11476787339)) (node (lf 133603213631667) (lf 860288693024784392) (lf 133603213631667) (lf 133603213631667)) (node (lf 8120901719) (lf 8707908114877520871436) (lf 8120901719) (lf 8120901719)) (lf 68727329366109)) (node (node (lf 1237015) (lf 864783491727163416) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550600218) (lf 860288695843356722) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 827427) (lf 7969822193439333613606) (lf 827427) (lf 827427)) (lf 3211529)) (node (node (lf 270359) (lf 85769423798300) (lf 270359) (lf 270359)) (node (lf 1728707) (lf 6789068426640514777096) (lf 1728707) (lf 1728707)) (node (lf 16846266603) (lf 7969876246530466807864) (lf 16846266603) (lf 16846266603)) (lf 3506497))) (node (node (node (lf 9463472261) (lf 13086588944) (lf 9463472261) (lf 9463472261)) (node (lf 1053944579064422538) (lf 963865985285799982) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 51133264076821) (lf 7231790286609372577804) (lf 51133264076821) (lf 51133264076821)) (node (lf 2039929) (lf 9003074085033454960744) (lf 2039929) (lf 2039929))) (node (node (lf 85771370446980) (lf 954858784151683088) (lf 85771370446980) (lf 85771370446980)) (node (lf 1387141674337452052) (lf 860280996711710732) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 67626072629275) (lf 6936804515414115024916) (lf 67626072629275) (lf 67626072629275)) (lf 141304224719037)) (node (node (lf 31338296188937) (lf 95665028186136) (lf 31338296188937) (lf 31338296188937)) (node (lf 68723839311931) (lf 1044942872669577284) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047258181) (lf 9002812842170206535722) (lf 7047258181) (lf 7047258181)) (lf 3375385)) (node (node (lf 2214830105) (lf 1116985074618040360) (lf 2214830105) (lf 2214830105)) (node (lf 7047159879) (lf 7969741112153366380552) (lf 7047159879) (lf 7047159879)) (node (lf 13429788193594314358828) (lf 9003002001051137835064) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3244363))) (node (node (node (lf 13355786375) (lf 105560632983587) (lf 13355786375) (lf 13355786375)) (node (lf 855780147877691534) (lf 963875879145553984) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134704470319253) (lf 6789203536828359393292) (lf 134704470319253) (lf 134704470319253)) (lf 136905775325369)) (node (node (lf 1812111379) (lf 102262098051088) (lf 1812111379) (lf 1812111379)) (node (lf 135801968418983) (lf 1062954524816015372) (lf 135801968418983) (lf 135801968418983)) (node (lf 1567303803656110108) (lf 8560136008302017871892) (lf 1567303803656110108) (lf 1567303803656110108)) (lf 1007711)) (node (node (lf 14698127515) (lf 138546787237912) (lf 14698127515) (lf 14698127515)) (node (lf 139101174472891) (lf 972892974609006674) (lf 139101174472891) (lf 139101174472891)) (node (lf 6912794663) (lf 8560172049193664806954) (lf 6912794663) (lf 6912794663)) (lf 3162407)) (node (node (lf 1867908) (lf 963865983540641836) (lf 1867908) (lf 1867908)) (node (lf 1053962173196812426) (lf 9002812823478508863496) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7852679251) (lf 8560235109484052758588) (lf 7852679251) (lf 7852679251)) (lf 3195229))) (node (node (node (lf 79790579942186610048679940) (lf 136347495104528) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7583670313) (lf 119854284357710) (lf 7583670313) (lf 7583670313)) (node (lf 103367511432038939215151126) (lf 8560136003903971360780) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 9445854496202495295672)) (node (node (lf 1677893651) (lf 1135023662652096528) (lf 1677893651) (lf 1677893651)) (node (lf 3825541145) (lf 1098959680724262932) (lf 3825541145) (lf 3825541145)) (node (lf 1810589) (lf 7969939277134040809492) (lf 1810589) (lf 1810589)) (lf 8658067521)) (node (node (lf 86322065875085) (lf 837755296490553372) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362575929) (lf 1099005865245966440) (lf 4362575929) (lf 4362575929)) (node (lf 8121032745) (lf 9002902918560800620594) (lf 8121032745) (lf 8121032745)) (lf 3506485)) (node (node (lf 1035927981128999046) (lf 1135009369000722476) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 12322920488879339945998) (lf 8117414143935113560072) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8389599349) (lf 8117513256112264724548) (lf 8389599349) (lf 8389599349)) (lf 3309933)))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 1597573) (lf 1597573)) (node (lf 15637749897) (lf 138546787516460) (lf 15637749897) (lf 15637749897)) (node (lf 51133264076883) (lf 9002956938666584981512) (lf 51133264076883) (lf 51133264076883)) (node (lf 7986896951) (lf 9002984000946279481426) (lf 7986896951) (lf 7986896951))) (node (node (lf 13624500363) (lf 102258474057744) (lf 13624500363) (lf 13624500363)) (node (lf 133053122240658) (lf 909832137216704520) (lf 133053122240658) (lf 133053122240658)) (node (lf 5973385241) (lf 6936723450620822208532) (lf 5973385241) (lf 5973385241)) (lf 114852675792889672658419804)) (node (node (lf 5838921751) (lf 95660598984728) (lf 5838921751) (lf 5838921751)) (node (lf 103916399583387) (lf 909830485197799484) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892581) (lf 8560136018197622521894) (lf 1892581) (lf 1892581)) (lf 3178765)) (node (node (lf 778267) (lf 963856089681149980) (lf 778267) (lf 778267)) (node (lf 5839118407) (lf 7748299118475156291592) (lf 5839118407) (lf 5839118407)) (node (lf 16846250187) (lf 9002893914660080746552) (lf 16846250187) (lf 16846250187)) (lf 3195205))) (node (node (node (lf 10000375941) (lf 136352529055760) (lf 10000375941) (lf 10000375941)) (node (lf 59926403964941) (lf 864791191529979958) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327672045637) (lf 9002677717688710758412) (lf 64327672045637) (lf 64327672045637)) (lf 66528305946681)) (node (node (lf 5301723143) (lf 1116988373152940048) (lf 5301723143) (lf 5301723143)) (node (lf 1499191) (lf 846753702135431180) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 7748461254658811691028) (lf 120410684874907) (lf 120410684874907)) (lf 139104664395965)) (node (node (lf 84628054252200188107210772) (lf 963870381587218456) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 68723570860061) (lf 990900776048754758) (lf 68723570860061) (lf 68723570860061)) (node (lf 15906709733) (lf 7969822195638356869162) (lf 15906709733) (lf 15906709733)) (lf 3490073)) (node (node (lf 4362346521) (lf 7822284270745919422504) (lf 4362346521) (lf 4362346521)) (node (lf 5973254153) (lf 9002758780282980319240) (lf 5973254153) (lf 5973254153)) (node (lf 1957999) (lf 7305793462074738245692) (lf 1957999) (lf 1957999)) (lf 3440975))) (node (node (node (lf 13355901063) (lf 116555749425219) (lf 13355901063) (lf 13355901063)) (node (lf 8781505959233624260750) (lf 9150539929242110165056) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704738771141) (lf 6936804511016068513804) (lf 134704738771141) (lf 134704738771141)) (lf 136905641238745)) (node (node (lf 82814444134824463330082835) (lf 963875879145439248) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9076653869361651826838) (lf 747678908379611156) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832853205) (lf 7748515297854340235284) (lf 14832853205) (lf 14832853205)) (lf 2105591)) (node (node (lf 14698111115) (lf 1135023662652096536) (lf 14698111115) (lf 14698111115)) (node (lf 138551351550138) (lf 990910671653404760) (lf 138551351550138) (lf 138551351550138)) (node (lf 15638257831) (lf 8707908131370195288106) (lf 15638257831) (lf 15638257831)) (lf 3309863)) (node (node (lf 88859811120682653817520134) (lf 1135002771930857516) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663117) (lf 7453313342881852227592) (lf 1663117) (lf 1663117)) (node (lf 16443662547) (lf 8707854098070271393852) (lf 16443662547) (lf 16443662547)) (lf 3318163))) (node (node (node (lf 11275411590) (lf 783712100156669968) (lf 11275411590) (lf 11275411590)) (node (lf 4362412049) (lf 9150548947436481200212) (lf 4362412049) (lf 4362412049)) (node (lf 119311441748119) (lf 8117450174931155845132) (lf 119311441748119) (lf 119311441748119)) (lf 114248065300118170422165562)) (node (node (lf 46730922074117) (lf 119854284357648) (lf 46730922074117) (lf 46730922074117)) (node (lf 66524279021593) (lf 882796792805621798) (lf 66524279021593) (lf 66524279021593)) (node (lf 139103053717661) (lf 8117540251321749930004) (lf 139103053717661) (lf 139103053717661)) (lf 17249050873)) (node (node (lf 103914654638229) (lf 1116978477548273692) (lf 103914654638229) (lf 103914654638229)) (node (lf 869299194305118368) (lf 6124949611188743929864) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 136355080093924) (lf 8707908135768241799218) (lf 136355080093924) (lf 136355080093924)) (lf 3424567)) (node (node (lf 2751782921) (lf 981890277923356716) (lf 2751782921) (lf 2751782921)) (node (lf 102158438020456222141603906) (lf 7305793433487435923464) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104933028083) (lf 8117540277710028996676) (lf 139104933028083) (lf 139104933028083)) (lf 3457393)))) (node (node (node (node (lf 873778601320824964) (lf 3359103) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 32438747504683) (lf 7084387489496965791790) (lf 32438747504683) (lf 32438747504683)) (node (lf 51132995625029) (lf 8560280116893024223240) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130775) (lf 8560280160873489334360) (lf 16712130775) (lf 16712130775))) (node (node (lf 24740957921293) (lf 117653515894800) (lf 24740957921293) (lf 24740957921293)) (node (lf 7852204083) (lf 1044940126038065160) (lf 7852204083) (lf 7852204083)) (node (lf 136903762043093) (lf 7231889370199221420052) (lf 136903762043093) (lf 136903762043093)) (lf 114852675792886373586534460)) (node (node (lf 14429642887) (lf 5234851864) (lf 14429642887) (lf 14429642887)) (node (lf 7010609527555859234970) (lf 1062952873400983612) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925351) (lf 8707745999584586399782) (lf 1925351) (lf 1925351)) (lf 3293453)) (node (node (lf 1319063) (lf 819747494782402600) (lf 1319063) (lf 1319063)) (node (lf 98531217821735768159698950) (lf 9002677715489687502856) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1941613) (lf 9002902921859335503928) (lf 1941613) (lf 1941613)) (lf 3342661))) (node (node (node (lf 1613957) (lf 92366493474856) (lf 1613957) (lf 1613957)) (node (lf 59927477723149) (lf 963870383332311094) (lf 59927477723149) (lf 59927477723149)) (node (lf 121510599237843) (lf 8707610877302113878028) (lf 121510599237843) (lf 121510599237843)) (lf 113643491687329514818043960)) (node (node (lf 95667109314694) (lf 100060793061392) (lf 95667109314694) (lf 95667109314694)) (node (lf 93696104730989123407757334) (lf 891789698409218060) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1126020867820241050) (lf 8707691946493453205524) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 9445872513900345000124)) (node (node (lf 1269787) (lf 102259816349720) (lf 1269787) (lf 1269787)) (node (lf 35738221912093) (lf 1098987168514957382) (lf 35738221912093) (lf 35738221912093)) (node (lf 16443613413) (lf 7231970447087142141994) (lf 16443613413) (lf 16443613413)) (lf 3391773)) (node (node (lf 1581217) (lf 954855487496159272) (lf 1581217) (lf 1581217)) (node (lf 1663051) (lf 7305676339897124077576) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 8560172059089269456956) (lf 16040911023) (lf 16040911023)) (lf 3227987))) (node (node (node (lf 13745036271623) (lf 95660598820880) (lf 13745036271623) (lf 13745036271623)) (node (lf 7583686701) (lf 1135012667536048192) (lf 7583686701) (lf 7583686701)) (node (lf 134704470204565) (lf 8117396131735627300876) (lf 134704470204565) (lf 134704470204565)) (lf 141303956185273)) (node (node (lf 14161191059) (lf 116553870327824) (lf 14161191059) (lf 14161191059)) (node (lf 3825655849) (lf 909808494965243924) (lf 3825655849) (lf 3825655849)) (node (lf 14832853205) (lf 8707745989688981749780) (lf 14832853205) (lf 14832853205)) (lf 2056431)) (node (node (lf 33537050976269) (lf 119854284357656) (lf 33537050976269) (lf 33537050976269)) (node (lf 532543) (lf 1098997064119607384) (lf 532543) (lf 532543)) (node (lf 16577781927) (lf 8707691962986127622194) (lf 16577781927) (lf 16577781927)) (lf 3309867)) (node (node (lf 127005338443943) (lf 981884780365135916) (lf 127005338443943) (lf 127005338443943)) (node (lf 1613965) (lf 8560117987306438590472) (lf 1613965) (lf 1613965)) (node (lf 16846315731) (lf 7748524331441874059332) (lf 16846315731) (lf 16846315731)) (lf 3309923))) (node (node (node (lf 1812045835) (lf 954848888546885648) (lf 1812045835) (lf 1812045835)) (node (lf 11215908652483279650832) (lf 1135024762163953750) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 1108004270019068102) (lf 8117459182130410602508) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 16980598971)) (node (node (lf 117108525670547) (lf 1135043453861691408) (lf 117108525670547) (lf 117108525670547)) (node (lf 136902151184553) (lf 1062940778773078054) (lf 136902151184553) (lf 136902151184553)) (node (lf 778319) (lf 8560280123490093989908) (lf 778319) (lf 778319)) (lf 17249018049)) (node (node (lf 121508719730837) (lf 819740901605031964) (lf 121508719730837) (lf 121508719730837)) (node (lf 1153027620231119008) (lf 7231754255613330292744) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 136355080093864) (lf 7305757431078695960632) (lf 136355080093864) (lf 136355080093864)) (lf 3391803)) (node (node (lf 57727112241161) (lf 7516831788) (lf 57727112241161) (lf 57727112241161)) (node (lf 120410953392339) (lf 8560172030501967134728) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104933028053) (lf 8560280149878373056580) (lf 139104933028053) (lf 139104933028053)) (lf 3375481))))) (node (node (node (node (node (lf 286725) (lf 3506553) (lf 286725) (lf 286725)) (node (lf 11342766217) (lf 1135023662652096556) (lf 11342766217) (lf 11342766217)) (node (lf 133605361377491) (lf 8707754990291166740488) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135043461982863572) (lf 9003074065242245660740) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 9597722763) (lf 864783491727163408) (lf 9597722763) (lf 9597722763)) (node (lf 3959873587) (lf 666607518017028104) (lf 3959873587) (lf 3959873587)) (node (lf 1777753) (lf 8707836057283482812428) (lf 1777753) (lf 1777753)) (lf 16846119099)) (node (node (lf 116558232961156) (lf 1116978477548142616) (lf 116558232961156) (lf 116558232961156)) (node (lf 1531963) (lf 909820589593149482) (lf 1531963) (lf 1531963)) (node (lf 140752254075040) (lf 8560054953404329705510) (lf 140752254075040) (lf 140752254075040)) (lf 3219847)) (node (node (lf 8117414157133615939724) (lf 9150449837458353291292) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1614019) (lf 9002641686692668473352) (lf 1614019) (lf 1614019)) (node (lf 8255266891) (lf 9002857885863061717048) (lf 8255266891) (lf 8255266891)) (lf 3408193))) (node (node (node (lf 1409392645) (lf 13086425104) (lf 1409392645) (lf 1409392645)) (node (lf 128655344124075) (lf 9150449847353957941294) (lf 128655344124075) (lf 128655344124075)) (node (lf 64327135158293) (lf 9003074032256896827400) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577781943) (lf 9003074076237361938520) (lf 16577781943) (lf 16577781943))) (node (node (lf 9887652997286160605188) (lf 819750793317302288) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 7852236857) (lf 666609717040283660) (lf 7852236857) (lf 7852236857)) (node (lf 51133398278219) (lf 7969795161945964691476) (lf 51133398278219) (lf 51133398278219)) (lf 139105067180221)) (node (node (lf 31337759285257) (lf 136347495268376) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548349) (lf 972885278027612228) (lf 1548349) (lf 1548349)) (node (lf 1876069) (lf 8707908129171172032550) (lf 1876069) (lf 1876069)) (lf 3490065)) (node (node (lf 1564827) (lf 963862685005742120) (lf 1564827) (lf 1564827)) (node (lf 5973270597) (lf 7231871349203642138632) (lf 5973270597) (lf 5973270597)) (node (lf 13429734148749317144620) (lf 8560262128882793775160) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3490121))) (node (node (node (lf 9597689991) (lf 136352529055788) (lf 9597689991) (lf 9597689991)) (node (lf 131403384971431) (lf 954865383100809274) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510330785941) (lf 7969759128750899150860) (lf 121510330785941) (lf 121510330785941)) (lf 136905775554745)) (node (node (lf 2214731785) (lf 1135007169977434128) (lf 2214731785) (lf 2214731785)) (node (lf 135802102669479) (lf 990868890211549196) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718605853) (lf 7748479269057321205780) (lf 68725718605853) (lf 68725718605853)) (lf 1056887)) (node (node (lf 10537361555) (lf 119852807864344) (lf 10537361555) (lf 10537361555)) (node (lf 8389107741) (lf 1044946171204460618) (lf 8389107741) (lf 8389107741)) (node (lf 1892455) (lf 8707709972986590625834) (lf 1892455) (lf 1892455)) (lf 3408159)) (node (node (lf 1867944) (lf 837765192095219756) (lf 1867944) (lf 1867944)) (node (lf 99740291233317385788735498) (lf 6936777487219280986120) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8657969261) (lf 8560181066288524214332) (lf 8657969261) (lf 8657969261)) (lf 3490135))) (node (node (node (lf 1677860873) (lf 116553869885456) (lf 1677860873) (lf 1677860873)) (node (lf 7583686673) (lf 981902372551442510) (lf 7583686673) (lf 7583686673)) (node (lf 9003002018649834291348) (lf 7305757406889440149516) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 9445854497302812229816)) (node (node (lf 14161436819) (lf 138546787237904) (lf 14161436819) (lf 14161436819)) (node (lf 4362543145) (lf 1062930883168428052) (lf 4362543145) (lf 4362543145)) (node (lf 16980353237) (lf 8707754996888236507156) (lf 16980353237) (lf 16980353237)) (lf 1153058960071049406)) (node (node (lf 85837127663781805736280084) (lf 756690506821730332) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564855) (lf 1098999263142862940) (lf 1564855) (lf 1564855)) (node (lf 8121098345) (lf 9002857882564526833714) (lf 8121098345) (lf 8121098345)) (lf 3375413)) (node (node (lf 819750800968704134) (lf 954865381221548076) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1062970471896088716) (lf 7453331357280361742344) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 68727597867123) (lf 9002902928456405270596) (lf 68727597867123) (lf 68727597867123)) (lf 3195245)))) (node (node (node (node (lf 1106053) (lf 3244411) (lf 1106053) (lf 1106053)) (node (lf 128104447402121) (lf 1117012562409111596) (lf 128104447402121) (lf 128104447402121)) (node (lf 8929206032956583854226) (lf 8117513223126915891208) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 2023543) (lf 9003056051943247773766) (lf 2023543) (lf 2023543))) (node (node (lf 13624270987) (lf 1134999473395925008) (lf 13624270987) (lf 13624270987)) (node (lf 133602945163411) (lf 882810539452432392) (lf 133602945163411) (lf 133602945163411)) (node (lf 5973401625) (lf 9003056020057410568204) (lf 5973401625) (lf 5973401625)) (lf 68727329366077)) (node (node (lf 3691192343) (lf 954855485616750616) (lf 3691192343) (lf 3691192343)) (node (lf 103916399648939) (lf 909824987639660594) (lf 103916399648939) (lf 103916399648939)) (node (lf 876647) (lf 8560118003799113007142) (lf 876647) (lf 876647)) (lf 3227913)) (node (node (lf 778273) (lf 954848890426392604) (lf 778273) (lf 778273)) (node (lf 1613893) (lf 6936642379230459625480) (lf 1613893) (lf 1613893)) (node (lf 15906726059) (lf 8117450199120411656248) (lf 15906726059) (lf 15906726059)) (lf 3522881))) (node (node (node (lf 10000343173) (lf 107214866432016) (lf 10000343173) (lf 10000343173)) (node (lf 4094009387) (lf 1116988373153480750) (lf 4094009387) (lf 4094009387)) (node (lf 64327403610181) (lf 7969660049559096819724) (lf 64327403610181) (lf 64327403610181)) (lf 66528440393833)) (node (node (lf 1171471) (lf 963865983540641808) (lf 1171471) (lf 1171471)) (node (lf 1387172460931514418) (lf 765688908842614796) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 104576584825608357357961242) (lf 7231952420594004721684) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 141304224653533)) (node (node (lf 48932092846089) (lf 864791188308672536) (lf 48932092846089) (lf 48932092846089)) (node (lf 4094124077) (lf 1062957271447494724) (lf 4094124077) (lf 4094124077)) (node (lf 7852630117) (lf 6936804527508742930474) (lf 7852630117) (lf 7852630117)) (lf 3408153)) (node (node (lf 2214830097) (lf 1134999473395957800) (lf 2214830097) (lf 2214830097)) (node (lf 5973270537) (lf 8117315064743311228936) (lf 5973270537) (lf 5973270537)) (node (lf 16980484331) (lf 8707908139066776682552) (lf 16980484331) (lf 16980484331)) (lf 3260747))) (node (node (node (lf 11208351879) (lf 105560633008192) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664260774) (lf 981890277923471424) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121510599237829) (lf 8560090967907697573900) (lf 121510599237829) (lf 121510599237829)) (lf 141303956283625)) (node (node (lf 5570207763) (lf 1116994970222805008) (lf 5570207763) (lf 5570207763)) (node (lf 7010591510958326464662) (lf 1062926485121916940) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1567320846287716380) (lf 8707709960891962720276) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 974959)) (node (node (lf 12550627475) (lf 963886874261880856) (lf 12550627475) (lf 12550627475)) (node (lf 139100906021021) (lf 990907373118521426) (lf 139100906021021) (lf 139100906021021)) (node (lf 16040927463) (lf 8707746001783609655338) (lf 16040927463) (lf 16040927463)) (lf 3211559)) (node (node (lf 1368103) (lf 981880382318559276) (lf 1368103) (lf 1368103)) (node (lf 1663173) (lf 6936804508817045258248) (lf 1663173) (lf 1663173)) (node (lf 7718199347) (lf 8560262131081817030716) (lf 7718199347) (lf 7718199347)) (lf 3244381))) (node (node (node (lf 92368171745412) (lf 138546786795536) (lf 92368171745412) (lf 92368171745412)) (node (lf 4362444817) (lf 1135026961187029070) (lf 4362444817) (lf 4362444817)) (node (lf 103367511432038939215052822) (lf 8707709956493916209164) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 8389615707)) (node (node (lf 1946361877) (lf 117655261069328) (lf 1946361877) (lf 1946361877)) (node (lf 8120639529) (lf 860285396503117862) (lf 8120639529) (lf 8120639529)) (node (lf 16980353181) (lf 8117513229723985657876) (lf 16980353181) (lf 16980353181)) (lf 8658034801)) (node (node (lf 103914386186389) (lf 864776894657429532) (lf 103914386186389) (lf 103914386186389)) (node (lf 96718788228421268288241696) (lf 1099005860212703327) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 108807751488355205487820840) (lf 9002920932959310135346) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3522869)) (node (node (lf 1035927981531652230) (lf 105558351282220) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12322920488879339913230) (lf 8560136001704948105224) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8121131093) (lf 8560235113882099269700) (lf 8121131093) (lf 8121131093)) (lf 3342701)))) (node (node (node (node (lf 1138823) (lf 3441021) (lf 1138823) (lf 1138823)) (node (lf 128105521160329) (lf 1135043453861691436) (lf 128105521160329) (lf 128105521160329)) (node (lf 48933972369477) (lf 8560262102494514708488) (lf 48933972369477) (lf 48933972369477)) (node (lf 7986667575) (lf 8560280157574954451026) (lf 7986667575) (lf 7986667575))) (node (node (lf 1155085) (lf 105557411594256) (lf 1155085) (lf 1155085)) (node (lf 133053390676114) (lf 909801897895477256) (lf 133053390676114) (lf 133053390676114)) (node (lf 66526426865689) (lf 8560036929110215540756) (lf 66526426865689) (lf 66526426865689)) (lf 114852675792889672658419772)) (node (node (lf 12282159251) (lf 100059182366744) (lf 12282159251) (lf 12282159251)) (node (lf 138001394393259) (lf 972880879981101116) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925349) (lf 8707709970787567370278) (lf 1925349) (lf 1925349)) (lf 3195149)) (node (node (lf 188431) (lf 1116978477548830748) (lf 188431) (lf 188431)) (node (lf 5302181895) (lf 8117233999950018412552) (lf 5302181895) (lf 5302181895)) (node (lf 16846250155) (lf 7969885253729721565240) (lf 16846250155) (lf 16846250155)) (lf 3227973))) (node (node (node (lf 1155205) (lf 13086588952) (lf 1155205) (lf 1155205)) (node (lf 4094009357) (lf 9150449851752004452406) (lf 4094009357) (lf 4094009357)) (node (lf 51132995510293) (lf 6936723446222775697420) (lf 51132995510293) (lf 51132995510293)) (lf 66527500640313)) (node (node (lf 5301985295) (lf 1135002771930857488) (lf 5301985295) (lf 5301985295)) (node (lf 31339772796967) (lf 882810539720867852) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003407790235) (lf 7969822183543728963604) (lf 138003407790235) (lf 138003407790235)) (lf 139104127525053)) (node (node (lf 84628054252196339615170568) (lf 100063074762776) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 4362575917) (lf 1044943978019749958) (lf 4362575917) (lf 4362575917)) (node (lf 16443580645) (lf 8560118005998136262698) (lf 16443580645) (lf 16443580645)) (lf 3522841)) (node (node (lf 4362346513) (lf 864783494948585512) (lf 4362346513) (lf 4362346513)) (node (lf 7046995977) (lf 6789167505832317108232) (lf 7046995977) (lf 7046995977)) (node (lf 7584211023) (lf 7453367414664683094076) (lf 7584211023) (lf 7584211023)) (lf 3490127))) (node (node (node (lf 13356032135) (lf 85763786211344) (lf 13356032135) (lf 13356032135)) (node (lf 3154485289) (lf 963875880890449984) (lf 3154485289) (lf 3154485289)) (node (lf 119311307415701) (lf 7231952416195958210572) (lf 119311307415701) (lf 119311307415701)) (lf 136905641238713)) (node (node (lf 10134659219) (lf 105560632983568) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 846758100181942292) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810651) (lf 7969876226739257507860) (lf 1810651) (lf 1810651)) (lf 2105583)) (node (node (lf 14698373275) (lf 117655261069336) (lf 14698373275) (lf 14698373275)) (node (lf 1135012671898730652) (lf 1044953867785797695) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16040911047) (lf 9003056036550084984874) (lf 16040911047) (lf 16040911047)) (lf 3162411)) (node (node (lf 88859811120685952352403462) (lf 864791188308672556) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14832722061) (lf 7748461248061741924360) (lf 14832722061) (lf 14832722061)) (node (lf 16443662515) (lf 8707908141265799938108) (lf 16443662515) (lf 16443662515)) (lf 3514795))) (node (node (node (lf 11275411588) (lf 819740897712504848) (lf 11275411588) (lf 11275411588)) (node (lf 7583834153) (lf 1117009263874408532) (lf 7583834153) (lf 7583834153)) (node (lf 135804250415303) (lf 8560172032700990390284) (lf 135804250415303) (lf 135804250415303)) (lf 16980599027)) (node (node (lf 5704458261) (lf 1117012562409111568) (lf 5704458261) (lf 5704458261)) (node (lf 106115288719529) (lf 990883183862710310) (lf 106115288719529) (lf 106115288719529)) (node (lf 16980353181) (lf 8560262109091584475156) (lf 16980353181) (lf 16980353181)) (lf 2105597)) (node (node (lf 103914654638221) (lf 1134992876326191132) (lf 103914654638221) (lf 103914654638221)) (node (lf 1153027620231151800) (lf 6272523563778688778248) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1117020816129425576) (lf 9003056040948131495986) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3506487)) (node (node (lf 7046766631) (lf 105560632983596) (lf 7046766631) (lf 7046766631)) (node (lf 102157552558725185994768402) (lf 7748515291257270468616) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 136905641320661) (lf 8560262135479863541828) (lf 136905641320661) (lf 136905641320661)) (lf 3482023)))) (node (node (node (node (lf 1089541) (lf 3383707) (lf 1089541) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 837765195719196718) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 64327672045651) (lf 8707854069482969071624) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130743) (lf 8707854113463434182744) (lf 16712130743) (lf 16712130743))) (node (node (lf 80999653353768227677749252) (lf 119852807585808) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4094058517) (lf 1062954524547579912) (lf 4094058517) (lf 4094058517)) (node (lf 16711885015) (lf 8560054943508725055508) (lf 16711885015) (lf 16711885015)) (lf 139105067245805)) (node (node (lf 14429905047) (lf 116553870049304) (lf 14429905047) (lf 14429905047)) (node (lf 9224227824150620029098) (lf 891820491177246788) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990887) (lf 8560199068592405823526) (lf 1990887) (lf 1990887)) (lf 3326221)) (node (node (lf 1319055) (lf 837761893560320040) (lf 1319055) (lf 1319055)) (node (lf 126458200121538) (lf 6272640657369000624136) (lf 126458200121538) (lf 126458200121538)) (node (lf 68727060930667) (lf 7969903268128231079992) (lf 68727060930667) (lf 68727060930667)) (lf 3162439))) (node (node (node (lf 1105927) (lf 107215269134380) (lf 1105927) (lf 1105927)) (node (lf 11068532865973856059404) (lf 1116992771199991862) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 119311307530437) (lf 6789167508031340363788) (lf 119311307530437) (lf 119311307530437)) (lf 113643749955258445145505848)) (node (node (lf 1140973581) (lf 954863182198259728) (lf 1140973581) (lf 1140973581)) (node (lf 101717107957927) (lf 909832137485139980) (lf 101717107957927) (lf 101717107957927)) (node (lf 1126020867820175514) (lf 9002839851673342902292) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 9445872513899808129212)) (node (node (lf 3959660571) (lf 102262098051096) (lf 3959660571) (lf 3959660571)) (node (lf 68723839311917) (lf 945866978798223434) (lf 68723839311917) (lf 68723839311917)) (node (lf 1941733) (lf 7305757423382114566186) (lf 1941733) (lf 1941733)) (lf 3440925)) (node (node (lf 319523) (lf 963862686750916648) (lf 319523) (lf 319523)) (node (lf 12175328519692063694914) (lf 8560054936911655288840) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 131407344877742) (lf 8707746011679214305340) (lf 131407344877742) (lf 131407344877742)) (lf 3277139))) (node (node (node (lf 1140924423) (lf 100059182202896) (lf 1140924423) (lf 1140924423)) (node (lf 3154452497) (lf 9298276011418640646208) (lf 3154452497) (lf 3154452497)) (node (lf 9003002018649834406084) (lf 8560117989505461846028) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 141303956054201)) (node (node (lf 12013723795) (lf 117653516173328) (lf 12013723795) (lf 12013723795)) (node (lf 3825655833) (lf 945837291984273428) (lf 3825655833) (lf 3825655833)) (node (lf 16980353243) (lf 9002893894868871446548) (lf 16980353243) (lf 16980353243)) (lf 2056383)) (node (node (lf 51129237020685) (lf 136347495825432) (lf 51129237020685) (lf 51129237020685)) (node (lf 516155) (lf 1044956072647655516) (lf 516155) (lf 516155)) (node (lf 15503777959) (lf 9002839868166017318962) (lf 15503777959) (lf 15503777959)) (lf 3391789)) (node (node (lf 100616656707719) (lf 100063074762796) (lf 100616656707719) (lf 100616656707719)) (node (lf 1941725) (lf 8707691939896383438856) (lf 1941725) (lf 1941725)) (node (lf 16846315699) (lf 7969885260326791331908) (lf 16846315699) (lf 16846315699)) (lf 3211625))) (node (node (node (lf 2885787659) (lf 85769423388688) (lf 2885787659) (lf 2885787659)) (node (lf 11216124835161132335144) (lf 1135043453861691504) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 972895731106496662) (lf 8560181039900245147660) (lf 972895731106496662) (lf 972895731106496662)) (lf 16846315739)) (node (node (lf 117108525670533) (lf 85764859985944) (lf 117108525670533) (lf 117108525670533)) (node (lf 105565532897448) (lf 1098983323579875366) (lf 105565532897448) (lf 105565532897448)) (node (lf 1810649) (lf 9003001981259928535060) (lf 1810649) (lf 1810649)) (lf 2105537)) (node (node (lf 121508719730829) (lf 7084387479601361141788) (lf 121508719730829) (lf 121508719730829)) (node (lf 565315) (lf 7305541231908302716936) (lf 565315) (lf 565315)) (node (lf 136355080077480) (lf 7969840217733447778360) (lf 136355080077480) (lf 136355080077480)) (lf 3440955)) (node (node (lf 3825541129) (lf 136347495546924) (lf 3825541129) (lf 3825541129)) (node (lf 133605092925651) (lf 8707745983091911983112) (lf 133605092925651) (lf 133605092925651)) (node (lf 136905641205973) (lf 8707854102468317904964) (lf 136905641205973) (lf 136905641205973)) (lf 3408249))))) (node (node (node (node (node (lf 90119) (lf 3539321) (lf 90119) (lf 90119)) (node (lf 15637749927) (lf 117655261069356) (lf 15637749927) (lf 15637749927)) (node (lf 8929206034056162730178) (lf 9002902895471056437256) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1117027414004498644) (lf 8560262136579375169606) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10403029131) (lf 954855485616750608) (lf 10403029131) (lf 10403029131)) (node (lf 3691405331) (lf 860278797419986952) (lf 3691405331) (lf 3691405331)) (node (lf 5973401685) (lf 9002983962463372509196) (lf 5973401685) (lf 5973401685)) (lf 2072701)) (node (node (lf 954848892909928580) (lf 92361929850904) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 94902964506261946789871642) (lf 990885382885965866) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 843877) (lf 8560090982201348735014) (lf 843877) (lf 843877)) (lf 3227907)) (node (node (lf 8117414155484147122316) (lf 9298023790048298139676) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1630403) (lf 6124985639985762959368) (lf 1630403) (lf 1630403)) (node (lf 7181262891) (lf 7305793459875714990136) (lf 7181262891) (lf 7181262891)) (lf 3440961))) (node (node (node (lf 4630618117) (lf 2953076752) (lf 4630618117) (lf 4630618117)) (node (lf 128654538793098) (lf 9298023799943902789678) (lf 128654538793098) (lf 128654538793098)) (node (lf 51133264076869) (lf 6789068428839538032652) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577650871) (lf 9003056064037875679324) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537246859) (lf 837765192095219728) (lf 10537246859) (lf 10537246859)) (node (lf 7852204053) (lf 860278797688422412) (lf 7852204053) (lf 7852204053)) (node (lf 67626206978123) (lf 8560090972305744085012) (lf 67626206978123) (lf 67626206978123)) (lf 141304224719085)) (node (node (lf 48929945329673) (lf 138546786959384) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362575931) (lf 990899676537126980) (lf 4362575931) (lf 4362575931)) (node (lf 7315726437) (lf 9003056034351061729318) (lf 7315726437) (lf 7315726437)) (lf 3391763)) (node (node (lf 1237135) (lf 981877083783659560) (lf 1237135) (lf 1237135)) (node (lf 7047012421) (lf 7453232278088559411208) (lf 7047012421) (lf 7047012421)) (node (lf 13429788193594314407980) (lf 8707836081472738623544) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3162443))) (node (node (node (lf 10134560903) (lf 138546786959395) (lf 10134560903) (lf 10134560903)) (node (lf 131403384971407) (lf 1116994970223247418) (lf 131403384971407) (lf 131403384971407)) (node (lf 134704470319301) (lf 8560054939110678544396) (lf 134704470319301) (lf 134704470319301)) (lf 136905775456473)) (node (node (lf 10035172900632860393480) (lf 864793387331960848) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 135802102669463) (lf 1044940126306500620) (lf 135802102669463) (lf 135802102669463)) (node (lf 68725718556701) (lf 7969840197942238478356) (lf 68725718556701) (lf 68725718556701)) (lf 1056863)) (node (node (lf 10537361547) (lf 7516831768) (lf 10537361547) (lf 10537361547)) (node (lf 68723570745373) (lf 1062960569982378058) (lf 68723570745373) (lf 68723570745373)) (node (lf 7047274567) (lf 9002857878166480322602) (lf 7047274567) (lf 7047274567)) (lf 3440927)) (node (node (lf 15302197380) (lf 864786790262095916) (lf 15302197380) (lf 15302197380)) (node (lf 15772377291) (lf 8560090965708674318344) (lf 15772377291) (lf 15772377291)) (node (lf 8657969257) (lf 8707755018878469062716) (lf 8657969257) (lf 8657969257)) (lf 3359067))) (node (node (node (lf 2751602697) (lf 119852807421968) (lf 2751602697) (lf 2751602697)) (node (lf 4362444841) (lf 117655261069390) (lf 4362444841) (lf 4362444841)) (node (lf 1761367) (lf 7453331359479384997900) (lf 1761367) (lf 1761367)) (lf 9187586568371679461560)) (node (node (lf 7748434236364146507923) (lf 116555749425168) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362543129) (lf 1098959680724000788) (lf 4362543129) (lf 4362543129)) (node (lf 14832803997) (lf 9002902902068126203924) (lf 14832803997) (lf 14832803997)) (lf 8658067577)) (node (node (lf 85837127663781805736280076) (lf 783712100156801052) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564847) (lf 1062977068226936936) (lf 1564847) (lf 1564847)) (node (lf 66528037642281) (lf 8707746006181656166450) (lf 66528037642281) (lf 66528037642281)) (lf 3391797)) (node (node (lf 1035927981531660455) (lf 102262098051116) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 43435743043599) (lf 7748479262460251439112) (lf 43435743043599) (lf 43435743043599)) (node (lf 8121131123) (lf 8707773037675025088580) (lf 8121131123) (lf 8121131123)) (lf 3244397)))) (node (node (node (node (lf 1138821) (lf 3375485) (lf 1138821) (lf 1138821)) (node (lf 12416524425) (lf 1135026961187029036) (lf 12416524425) (lf 12416524425)) (node (lf 8929206034056095482002) (lf 8560235080896750436360) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147479) (lf 8117540285406610391122) (lf 8121147479) (lf 8121147479))) (node (node (lf 11476885643) (lf 95660598984720) (lf 11476885643) (lf 11476885643)) (node (lf 102266796662930) (lf 882780300131205128) (lf 102266796662930) (lf 102266796662930)) (node (lf 66526426882073) (lf 9003074034455920082956) (lf 66526426882073) (lf 66526426882073)) (lf 68727329235005)) (node (node (lf 5838675991) (lf 92366493253656) (lf 5838675991) (lf 5838675991)) (node (lf 103916399648923) (lf 882806688410271800) (lf 103916399648923) (lf 103916399648923)) (node (lf 942187) (lf 7231970444888118886438) (lf 942187) (lf 942187)) (lf 3260681)) (node (node (lf 221207) (lf 9150539909450900865052) (lf 221207) (lf 221207)) (node (lf 11953940565910645915652) (lf 7231790284410349322248) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040943819) (lf 8560172056890246201400) (lf 16040943819) (lf 16040943819)) (lf 3547567))) (node (node (node (lf 1122437) (lf 107215269134352) (lf 1122437) (lf 1122437)) (node (lf 3020251149) (lf 1135002771931398190) (lf 3020251149) (lf 3020251149)) (node (lf 48933972254741) (lf 8559955859918876213260) (lf 48933972254741) (lf 48933972254741)) (lf 66528306077785)) (node (node (lf 5301739535) (lf 981880382318559248) (lf 5301739535) (lf 5301739535)) (node (lf 11363716799950966112276) (lf 801717705861644300) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 121510733439179) (lf 7305739396888977145876) (lf 121510733439179) (lf 121510733439179)) (lf 141304224653501)) (node (node (lf 84626873552489231146975240) (lf 100060793061400) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 4094124061) (lf 1098986069003329604) (lf 4094124061) (lf 4094124061)) (node (lf 7315693637) (lf 7231952432688632627242) (lf 7315693637) (lf 7315693637)) (lf 3424537)) (node (node (lf 4362346525) (lf 783718701655769128) (lf 4362346525) (lf 4362346525)) (node (lf 7047012361) (lf 8560036922513145774088) (lf 7047012361) (lf 7047012361)) (node (lf 16980484325) (lf 9003056044246666379320) (lf 16980484325) (lf 16980484325)) (lf 3342667))) (node (node (node (lf 13355835527) (lf 107215269527616) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176664260750) (lf 105560633098304) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134705007239381) (lf 8707664920497642422284) (lf 134705007239381) (lf 134705007239381)) (lf 141303956283609)) (node (node (lf 3422773267) (lf 105558351282192) (lf 3422773267) (lf 3422773267)) (node (lf 9076653869361651925158) (lf 1098955282677751820) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12839492372788973043740) (lf 9002857866071852417044) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 115457138689183988937637950)) (node (node (lf 14698111123) (lf 116555749425176) (lf 14698111123) (lf 14698111123)) (node (lf 139101174472861) (lf 1062964968028889170) (lf 139101174472861) (lf 139101174472861)) (node (lf 16577798375) (lf 8560181056392919564330) (lf 16577798375) (lf 16577798375)) (lf 3227943)) (node (node (lf 88859811120685952419553314) (lf 95665028186156) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1810635) (lf 7231952413996934955016) (lf 1810635) (lf 1810635)) (node (lf 16577896691) (lf 9002983988851651575868) (lf 16577896691) (lf 16577896691)) (lf 3277149))) (node (node (node (lf 9195012228) (lf 756690501989793808) (lf 9195012228) (lf 9195012228)) (node (lf 7583834157) (lf 136347495825486) (lf 7583834157) (lf 7583834157)) (node (lf 119311441748167) (lf 9002857861673805905932) (lf 119311441748167) (lf 119311441748167)) (lf 8389615675)) (node (node (lf 46731190542357) (lf 1117010363385823248) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120639513) (lf 860288695038050342) (lf 8120639513) (lf 8120639513)) (node (lf 16980353237) (lf 8707809040083765051412) (lf 16980353237) (lf 16980353237)) (lf 8658034753)) (node (node (lf 103914386186381) (lf 954848888547016732) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557171361) (lf 1099008059235991647) (lf 106115557171361) (lf 106115557171361)) (node (lf 136904835915945) (lf 8560262125584258891826) (lf 136904835915945) (lf 136904835915945)) (lf 3359031)) (node (node (lf 1384489) (lf 954868679756480556) (lf 1384489) (lf 1384489)) (node (lf 1728595) (lf 8707709954294892953608) (lf 1728595) (lf 1728595)) (node (lf 8389566549) (lf 8707809066472044118084) (lf 8389566549) (lf 8389566549)) (lf 3285391)))) (node (node (node (node (lf 1204359) (lf 3506557) (lf 1204359) (lf 1204359)) (node (lf 1044936279962468488) (lf 7084369475098456277038) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 64327403610195) (lf 8707836055084459556872) (lf 64327403610195) (lf 64327403610195)) (node (lf 16712130803) (lf 9003002015344788996178) (lf 16712130803) (lf 16712130803))) (node (node (lf 15944059559947) (lf 5234851856) (lf 15944059559947) (lf 15944059559947)) (node (lf 4094107699) (lf 972882532000006152) (lf 4094107699) (lf 4094107699)) (node (lf 8120901657) (lf 9002758786880050085908) (lf 8120901657) (lf 8120901657)) (lf 114852675792889672658288700)) (node (node (lf 14429642899) (lf 102258474057752) (lf 14429642899) (lf 14429642899)) (node (lf 138001260109995) (lf 990895278490615868) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990885) (lf 9002857875967457067046) (lf 1990885) (lf 1990885)) (lf 3244301)) (node (node (lf 86441664369572614215221262) (lf 1134992876326748188) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 6912925767) (lf 8559955857719852957704) (lf 6912925767) (lf 6912925767)) (node (lf 15772246187) (lf 8560181064089500958776) (lf 15772246187) (lf 15772246187)) (lf 3260741))) (node (node (node (lf 1220741) (lf 13087146008) (lf 1220741) (lf 1220741)) (node (lf 7315365933) (lf 100063074959414) (lf 7315365933) (lf 7315365933)) (node (lf 64327672045589) (lf 7231871351402665394188) (lf 64327672045589) (lf 64327672045589)) (lf 113643749955258445950943288)) (node (node (lf 11745222795) (lf 837769590141796368) (lf 11745222795) (lf 11745222795)) (node (lf 31339772698647) (lf 882782499154460684) (lf 31339772698647) (lf 31339772698647)) (node (lf 1126020867820241098) (lf 8117396136133673811988) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 9445872513900345131228)) (node (node (lf 84628054252200188107210760) (lf 1116992771199516696) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4362575901) (lf 1062958376529264710) (lf 4362575901) (lf 4362575901)) (node (lf 15638241477) (lf 8707691958588081111082) (lf 15638241477) (lf 15638241477)) (lf 3244315)) (node (node (lf 12953329821) (lf 9150449844055423057960) (lf 12953329821) (lf 12953329821)) (node (lf 7047159817) (lf 6936741458422261956616) (lf 7047159817) (lf 7047159817)) (node (lf 7449731119) (lf 7969876248729490063420) (lf 7449731119) (lf 7449731119)) (lf 3539279))) (node (node (node (lf 7305658333200028598407) (lf 92361661284368) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4362461229) (lf 981890279399964736) (lf 4362461229) (lf 4362461229)) (node (lf 134704738771093) (lf 7305739392490930634764) (lf 134704738771093) (lf 134704738771093)) (lf 136905641107641)) (node (node (lf 10403094675) (lf 1116998268757737488) (lf 10403094675) (lf 10403094675)) (node (lf 1515577) (lf 882786897200971796) (lf 1515577) (lf 1515577)) (node (lf 16980353243) (lf 8117450179329202356244) (lf 16980353243) (lf 16980353243)) (lf 2105535)) (node (node (lf 1286173) (lf 1117010363385823256) (lf 1286173) (lf 1286173)) (node (lf 138551150198940) (lf 1044953873624399960) (lf 138551150198940) (lf 138551150198940)) (node (lf 16040911015) (lf 9003074050948594499626) (lf 16040911015) (lf 16040911015)) (lf 3195179)) (node (node (lf 100617059377319) (lf 954863182198259756) (lf 100617059377319) (lf 100617059377319)) (node (lf 1810629) (lf 7969822176946659196936) (lf 1810629) (lf 1810629)) (node (lf 16577880275) (lf 9003056046445689634876) (lf 16577880275) (lf 16577880275)) (lf 3162467))) (node (node (node (lf 1138699) (lf 837755296490422288) (lf 1138699) (lf 1138699)) (node (lf 7583637521) (lf 1135023662652325972) (lf 7583637521) (lf 7583637521)) (node (lf 119311441649815) (lf 8707745985290935238668) (lf 119311441649815) (lf 119311441649815)) (lf 16980599019)) (node (node (lf 5704491029) (lf 136347495825424) (lf 5704491029) (lf 5704491029)) (node (lf 136902151184567) (lf 1044940128051331110) (lf 136902151184567) (lf 136902151184567)) (node (lf 778331) (lf 8707836061681529323540) (lf 778331) (lf 778331)) (lf 17249050817)) (node (node (lf 103914386137229) (lf 7084333436405832597532) (lf 103914386137229) (lf 103914386137229)) (node (lf 9445602264933595545760) (lf 6789032397843495747592) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 128108541542568) (lf 9003074055346641010738) (lf 128108541542568) (lf 128108541542568)) (lf 3522871)) (node (node (lf 31338833174537) (lf 1116998268757737516) (lf 31338833174537) (lf 31338833174537)) (node (lf 102158438002440724053245970) (lf 7969876220142187741192) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104664576213) (lf 8707836088069808390212) (lf 139104664576213) (lf 139104664576213)) (lf 3277173)))) (node (node (node (node (lf 872488965) (lf 3408255) (lf 872488965) (lf 872488965)) (node (lf 102816082649227) (lf 7822284274044454305838) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132995624981) (lf 9003001974662858768392) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880279) (lf 9003002018643323879512) (lf 16577880279) (lf 16577880279))) (node (node (lf 9887652990688889487364) (lf 7516553232) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7852236851) (lf 1062924286098661384) (lf 7852236851) (lf 7852236851)) (node (lf 16711885013) (lf 9002776801278559600660) (lf 16711885013) (lf 16711885013)) (lf 139105067245789)) (node (node (lf 963870385950048390) (lf 117653515894808) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9224227824150620029082) (lf 891820484734795844) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990891) (lf 8560235097389424853030) (lf 1990891) (lf 1990891)) (lf 3408145)) (node (node (lf 1564833) (lf 864783491727196200) (lf 1564833) (lf 1564833)) (node (lf 117661100425350) (lf 6567788562548890320904) (lf 117661100425350) (lf 117661100425350)) (node (lf 68726792478765) (lf 8117513249515194957880) (lf 68726792478765) (lf 68726792478765)) (lf 3211591))) (node (node (node (lf 2617319431) (lf 7516553251) (lf 2617319431) (lf 2617319431)) (node (lf 1433647) (lf 1135007169977909302) (lf 1433647) (lf 1433647)) (node (lf 134704738771155) (lf 6936741460621285212172) (lf 134704738771155) (lf 134704738771155)) (lf 113643749955257345633878072)) (node (node (lf 1140973577) (lf 963870381587218448) (lf 1140973577) (lf 1140973577)) (node (lf 101717107957911) (lf 909804096918732812) (lf 101717107957911) (lf 101717107957911)) (node (lf 1810525) (lf 7231970434992514236436) (lf 1810525) (lf 1810525)) (lf 9335178535360133824700)) (node (node (lf 6107144219) (lf 954868679756480536) (lf 6107144219) (lf 6107144219)) (node (lf 68723839311901) (lf 972888576562495562) (lf 68723839311901) (lf 68723839311901)) (node (lf 16443547845) (lf 7969840210036866383914) (lf 16443547845) (lf 16443547845)) (lf 3490077)) (node (node (lf 352291) (lf 1116985074618597416) (lf 352291) (lf 352291)) (node (lf 12175256455500754599946) (lf 8707628889501600137224) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 62129856946281) (lf 9002893916859104002108) (lf 62129856946281) (lf 62129856946281)) (lf 3359063))) (node (node (node (lf 1677795335) (lf 102258473893904) (lf 1677795335) (lf 1677795335)) (node (lf 7583686697) (lf 981901273039798350) (lf 7583686697) (lf 7583686697)) (node (lf 8117540287063797563540) (lf 8707691942095406694412) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 136904835801273)) (node (node (lf 14161207443) (lf 119852807864336) (lf 14161207443) (lf 14161207443)) (node (lf 8120639543) (lf 972858889748545556) (lf 8120639543) (lf 8120639543)) (node (lf 14832853149) (lf 7969885233938512265236) (lf 14832853149) (lf 14832853149)) (lf 2023663)) (node (node (lf 51131384569877) (lf 138546787516440) (lf 51131384569877) (lf 51131384569877)) (node (lf 516151) (lf 1044956066809110620) (lf 516151) (lf 516151)) (node (lf 9076870068535266164902) (lf 7231970451485188653106) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3178801)) (node (node (lf 127005875314855) (lf 1116992771199516716) (lf 127005875314855) (lf 127005875314855)) (node (lf 1810573) (lf 9002839845076273135624) (lf 1810573) (lf 1810573)) (node (lf 16309182643) (lf 8117459212916736180292) (lf 16309182643) (lf 16309182643)) (lf 3228009))) (node (node (node (lf 5033271307) (lf 1116978477548142608) (lf 5033271307) (lf 5033271307)) (node (lf 11216124825265393434640) (lf 860264503768612872) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 1108004270019068054) (lf 8707754992490189996044) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 16846315707)) (node (node (lf 85771907383428) (lf 864776894657298456) (lf 85771907383428) (lf 85771907383428)) (node (lf 136352328261814) (lf 860290894329774122) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832836769) (lf 8707908119275567382548) (lf 14832836769) (lf 14832836769)) (lf 3162371)) (node (node (lf 6936696433977169445004) (lf 837755300114546716) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 581699) (lf 8117197971152999383048) (lf 581699) (lf 581699)) (node (lf 1925227) (lf 8117414170323392626744) (lf 1925227) (lf 1925227)) (lf 3506491)) (node (node (lf 7046897705) (lf 138546787237932) (lf 7046897705) (lf 7046897705)) (node (lf 118211795902611) (lf 9002893888271801679880) (lf 118211795902611) (lf 118211795902611)) (node (lf 139104664461525) (lf 9003002007648207601732) (lf 139104664461525) (lf 139104664461525)) (lf 3424633))))))
set_option maxRecDepth 524288 in
private def p25613 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x207438347c7903a1f1a3dfc81d0f7d1ec640e87b08ef320743bc476f903a1dba3ecc7ef0fed1f3e3f787ce8ce71fe433941438ff2050a3e6c7f90f991eae3fc87aa8ec71fe43b147178ff21c5a3b0c80b0ec11d0e40487428dff202437f47b990121ee2367c8230d9d1f5e40f86ce8e932084367474790361b3a339c80d0ce514463ec85108e871f5c28847378fb614420cbc749032d1c9e3a381968e0f1d0c0cb41438e6e050a069c72701a5002e383800a8e071c0c00546ff8dfe002a183c35d060d0c261ae830886170d7418544ad89ee12b2235c4f908d511a627c846888db13e423643e989f60fa21f6c4fb07d90efe1c083be87870e041e143bd87020ef21fcc38307f13bf61028efc87230d8c7894385870a0e42780c2051e050dee0dd837a9def0d8c77b4ebf87163c02754c5df1d7d39e61be8e789d4f06e47534e9d80963a7272cc35d1d5139061b18e588f3b138472046c18a861e721e5c0370d8109361b3824c84a70d9c129438987120f2a167c365059d0b4e1b282d285ab0d9416a44078716101a191c36306450c761b1831c86370d8c18d4e3b811638ea207c38b081d10261c58408859b0d9416642d186ca0b4251ac36314690e8e1c383a287430e1c1d0439d870e0e721cfc387073d10361c5840c86eb0d841ba437386c20dca78fc3871e3d3c962a08ec09d8f06dc7634e8386ca3a0a791c5350c051cbe400872e8e8b1d140cb4f198a3a180a3e2c7d50f891dce400877283cf07940f3800d1e313c860db83788ab7156c2a9866284931b9412481a89e3f01542ae83a29e3b02e405b801a9e3709a413588d499d733ac20b8431085a334a675cceb084a108466a4ceb99d610e46f44efd805e3bf478cc513038d3c5e2128dea8e831e3c3a04f159e2a220413788889e2b09b413c89a89e2719ec18e439180620e423ffc8010ffd3c465f68b8102b62e5a786cf0d1e22057c0b08b709e232e540ad8b7e9e1f154c2ba4f0d971a2de40ae8bea9e1733746fc84191be13c2667e8dff0846385a783c6d30db21ada782c3890b2e148a18fc363063d3c0e017806d809201b2780c0db08193bfe00b806c9dfb01240f54efb8ab6155c3724ef984ca2892205c38b01b6102a77bc67b063d3bd61c5840a9de70e1c2a883a09de3154c0f3432186c60c82777c14903093bb62cb809304513bae37385eb0d2d09461b382509dd30d840db83729dcf15040e54c3f989230fc1188c6c989308dc1168c489a8b08d46a24ee5849a381e2dd85b90a4537767038df5075e3772703c3b50752381a1bdc6fd06f53b8e47a887f098a23ea770c03701fd3b7e36c86d10cd130e610081f318713b765d881f518413b6e37486969db30d8c2e885d506453b5e0138ed58a5e0e3a3ccc7d30f313b362a18ecc9da715043014ed1806a070a767c03503951ca63cd87810e513b3601d81c6981b303460f842117f138f62ae8e3c9d9703dc0b2437786c21bf40dd83769d931bf40dd83789d8f0d3c37b83789d8b1bac1b647dd8a5a1f72761ceb30de61b9232dc6490cb61b92760c03703913afe072840e85730d7c15c4ebd8a72071a75dc387009e0e8a75cc01b1c860a341684eb78a723ad601a81c68e77204c39d4eb38cee19d42914eb186c21bec17b837a9d5f0d841bd4ead8cf2138435e44018cfa100425d4eab8066395c00d4ea98ce205041844ea789ce1412742c3630d0a1b92740c5df01ca0a4a0c4c5cf0a4618643034187830e06640c4470b90161c2a335ce811d0a2f5c2a18ea08ccf19ac36986669d4b04cc751c7bf103a1caa750c3b51b153a7e34585a89d3b146428983a09d37170c2d24e998b02169274bc5830466169274ac68d0b4d3a167428e93805e01ba748c0ab02d605c40d44e8f862606a2746c74b0fc53a2e3ca87e78ff21f9a744c17501553a1e0b781a89d0b012c6ca83a70a86362a73fc15702011d5673f87549d07189c08e82d09d0314e46d247a78f4e39fe40487909cfb03045eb4e7b802a003c0374e798a6200a421c838e9cef189c08e847e9ceb2044409871e9ce71e9c40487129ce3190432686e49cdf05740524e6d821e183c09b8e6b8c7a39a639987d51009399e22b81029ccb06740cd82510dbe0b4a731c35f021a184415d863d0ede20743fd4e618cf212ea084c5390389040e0848011020501d604480aa80e701d400680729cbf15cc2d5c6470cb21b922d3c5ab0a12169a72ece5701fd396e2c085a89cb31a0c18e4e5781ae03540d446c18406070a127c367049d1afe35f86d10d811e7629c85411c051c0640487a6800b1c043ce4001800a00042a481d09cab20243aa47dd8d1a16a23dec0ab003203fa384c7090f791c1638287dc8f3f1c143cf4e538a86072a728c7ab0ff21eea727c5a91c9b1e9c40487e28e9b202c3a64e4b8a72150c29e8e0084970d9c125474b90121d2a724c3850721391e06d8441020d1c8e3fa87229c8b045c08d801a9c87046408a801a86f30d841bc4e418cf238fe0a584ba9c7b01540f54a35869206dc1bc460b81b20a4a302c60b0a2e18124a1ce3d12860bbc16f892c928738f451a82dd128538f617482d905ce24da71dc2430445351611c822f1a8938e62ea829298030e9c1da83b1180138de28e828b03d938d636b86d102920c7a719c26304f2229a718c04d00a206a2717c26304f222ca716c033020d) (q (ReplayFast.packedGroup 6 0xd1c19989e69f33043c307846a9f2f1dec3eb4f958df63aba755c0891d553e4e171810d0c220aea319cf931b5a18cc7154f938c5e18d46d84f918b421a6a7c7c11d09053e3630786389f17043408789d881bf038c06f81a89f1306cc19c86eb05ce0db27c3c363029206a27a2c14906413ca60328f44828b13c479481450035094e0eb825282d3044c0b44f8582e6395a777c58d044d3b2e27681b91ddd15f609f84c31d9515ee2bd85130af93cde76881c503863b3428a853d001e3cda7c1c1130c2a065c3ba82b8825f0fec23f40bf827a0d740d680bf02c602f406087270e5e04ba05fc73d0e721cbc38380bf025d3e0601f81d29eff019409b4f7d8b2a08a27bbc0ed0356059234cc66d0d310dee09b87330ee902b6056837b07d30fa452c4f73805a01ba7b7c11505993dae13888d69dc7092c10f8e429cdb206c03748f585123c721f4cf7311ad05160a280fb03010dee1f488f511ee23a473688cd06f621aa72cc2851cb10dee33785ef0dd20d8407a837b05ae22842d086951ed6205247ac8f51cdb0d247644469822611a247ac3e910260b5c37e84eb0a0a121447a86cf05ea09c450189e9124a277c2f781b101ea01941428139055e29e63b3872c91eb257453a81b10bde03d40328139108b1cb43dbc76705611dde06c828e8e43047424046cf84ee09c44d543e986c23b2437e837b1d4e0d2416b849907d223dc45088cd10d623bc47186e90cde043c2da846911860bd4135888a88d313e41ae8615050a0ae43bb86ce87d31bf47538499090a0d841bd82d71d920d241f484688d9b103c23143e984ee09c44d589e907d224944fe82f5141a06c405789df02823dba234c95d14f229bc0d8810f00ca0e4c05781370e561ec43df86cd07d9078612881d903c20c02201cf1d04a1100636d825087d313c40a58f29108a0d8413b82651356274417a840107d203ec20184b90976039c77686db034e093a1f4cf1d03520fa436d85b90792006c114805104950fa612782511dda076425c83fb023d05a630a82b8815b02b44ca887f04e225ca056c68702d223dc46b80ad0c0a23a426385ef01ee0fa47bb88f487d31c840d5886a815b1bf475782d709c614144718485093216d443588ef01da06ac087839302661cac39687790f621efc39d8e6d07d211a42368191016a0eec1f786c902ca22cc77184b70db61a1405688cc82d305a43db8f729eef13540818f768e4304fc336872087930f240a984bc9ef700b40378f79802e03fa7b9c27113ed1ede3db8f73098e09c45014f738d0e18141388f730206280c7bbc5ef01ee33f27b9c4fd04e21a1c302810314063dcc4924f718bde3dc27bac2f5126d3dce2f780f71ee3124c67c47b786c20dec37e84e30a0a121424c82d7035a1edc0c88195015e02f405f894901da04dc731ce6302c51ede13882d7035a27f449287b714110c2e18587b28f6f39b4032810f026e1cd639a87b69edf13dc1ae82851cb21dfc0cb810d0226255a7b3c2f51d5e3b6e36986d51ec9059e3a081668e4305943a08eda82d306b452c836106f61bf416b8a11013629bc0578169097e1414242895d01da019438fc1390e42031a0b4c1ad02d226fc03380c70e3e1cec7b3416985ae06b417a8a3d12ba04340768065025e398c0b44f6d8e5e1c9a7b5c76905613da601980aa9ecf05a4076895c9ec7075c126824b0dbe3d8a7b2c1d704a23d8e0d382d288030a4414780e108013d8604f8f5f8e3a1e6a7aec093044d3d6e016881b0035116e22d8e489eb3052c26c81849eaf03640824f558a2a147c3034f538a8207127a8c515044d3d3e0178f4d8a7a072a7a5c4eb1ddd3d2600781049e8f05140a3801a9e8b043409b46cd8d9a11b27a1c71d0fd93d0630f86e49e7f17643724f3d8d7e3cee01b8ee69e7300dc0e54f3787120f9279ac6d504a13cce01380a29e63012c0374f2f8b9e181a796c58d04493cae29f8e4886171f0c23640ad815a06441854f29815203f40c04f27849609442dc82288e431cbc3904f1b9c860b4a789c3931e171854089846c9033004414947418e822062772c53d03893b560a584bc9d8b055434284bc9d731b7c240430b861608641274e9f87760f92748c5af0bfe1ada744c5af038939be29a85789cdb16d41c983ec9ccb00bc75e4e638e761cb2624c7330f150ee61c983b8895b0fc42564071805e01c2411c7090f2d208601b8ebc903f1144081481d81362dc240dc045008e06a22bac5330ae9204e1b0837a902303942ef8294901b003400b810684930d9c124480b80663a42404c3651d7120061b38ee48ff3123c73647f799d63c2a3fac23518911fce0128e6e8fab0b8c73147d38a5a3a7a133c2671e351ed61ad8ec48f1f0df476a43f7833e399210ec02b1d1106fe0df821c878b0e041e242bb86be0aea0e9c1bd03a5073e0de81ce83a306f40e841d5837a07521e0c38107810db61ad836c871f0df41c7439b87060fda1bfc37f07350fce1c183f287eb0e0c1fa43eb89f60faa3c6c78f0f191dde3c787768edb1e3c3b647358f1e1cd20cbc7d5032d1cfe3ea873e8f4b1f543da47258faa1c923c0c7d50f491cce3ea87328e3b1e0438e47118f021c4238dc7d30e351fbe3fa87f28ed320043b447c390021f0a069c81301a51f6e40988108ef7204c3bd476790261d9a3aec8130eb91d1e40e87468e0f) (ReplayFast.packedGroup 6 0x404636a86db0d6d403e3798660a01b080c772500b8f720e6a804c17701123da2803c5d3081d40162ea8602a00700ac03750019f1a3ffe3df87fa87f312941fc81e6951315045444ffd88222a1a7fdc2051f613fe600b82929fef083c7814ff58bf60d627f9c089044d05ee0bd81029fe30b9c7f7c133189331241b64fed86fa10cc17e8e8b1dad3fae2f68a769437099450d4fe988a219827afc38f1ebe028a7f0c549007e07ec0e84ad18b1a08a2104cad10ed501b6016820900d93f462c685b09f9b17547e3c0d905293ef62a08f97805e072a7c7c2331f863d7c3c74f818f4e1e3a778c51504510e1621e838485fb08cc17e4ecb8a3e103a754c0930b2e0e22727c5d5052903e601280cd0706108c07c8ed68167005405540b1816202cc37f4b6b96523f140c04b678a823b3a5aec22916af003c0e54b43861a0d42394c2d505fd03e639480f88ce319c47cb8e58966f09040e84b3581b61022598c38b1d512ca629e8f38963b012c1cf4b0b8dea13b47d04b038b02169629785a495fb111c1c24af9808607422bcc65f0af12b2e0f58bb0958f1dec18443f98a1e0fe255ec07f013d0f0603f858107812ae615e81ea8e9b15247c047038e9a1c0a55ac2bd05252a763138f8e953701fc2c08e4f07812a5e1a68eca9527074413f87630e9d2a46377836d151b29fc31c45cd8ca6181a068c0d10b9a0fe2545c53b0c112a2632b86069507195c3024a7f8f1a201a3efc02b1e6116961c78e8b0b491b5e29985728a8f00fc092806a85fb160c3e941e780fe12941e141e59de20bf45458a8903ce2b1c0f2801f1535079e17e81e515162a2417e8af903ce007c55c41e785fa2a2c5448a8d0a8629fc0128a8315fa2be4548838d0dae00747f585c30a8e1f7c3f38a970b022a4c0f346d795160bf40f286d7153a0f64546ca8d0046007c55a4a8d951a009c53f4a9d9596007c54e46d787b60bf40f28ef1157a008c0148a9d150614f457e86d6957b0bf40f28ef115f22af2545ca8b15133f445444abd9fc22ca2544cabd05fa0f6c5444a2384b209b45114abd9de20f6c5944a8b83ce3f4477882fd15f23fa40f28a8b16522cd454d8b67158e00ec2a180c104720f5c1e68b5d1686160403f809f0e3a1fb43e983ad16d639242298b5695170bf40f28b031516160c2c08abd0b862a4a55ecaab1f7a2af2549c2fd03ca2c2c0608a8d079a2a4a585c20306ca0d8446a88c11f9a2c7416c8b0a96070bf457c8b37075e2a72545ca8b152f149c17e81e515f22ae42e182390b49151e29385471c922a5c550c5c30ad92a2e17e820303ca07bc57c87eb0fca1c6c3828a890076150c55c8a8b0a4e170c11c8aa10a8e15b454b8e4895430bf457c8a91160603047de809f00fe2cc254bc3af07562a842298a9695171f9438287eb0e361f8c72a82fd00fa08cc0df809f0a4e080c0f281ef06ca0d842e18261018228cc7e38a8b05be15b27f4cfd11de23fa41ec8b289fd30f647f44ab994fe0ebc55c4fe995120bf20f3c2fd06ce0d940f34fd185fa079477882fd15f23fa47e84feb86ca0d9c0f781e69253099413c89289fd33bc417e8af9076a0ea459a4ef185fa0d941b382071de13f9e2e98ef49fcb1a2c72d4fdf8ca615ca58ec36306ca232c14288c095132be458e81e51fbd1b5e0f28a8b0dae15040e581e5006e2a0c7e6829915111b5e0f28a8b0dae0d9437083610cc6250a7f1c36306ca0d9c578c22515e2088a7f0cb1d1fbf0ebc54641e5840a07927eec17b02013f6e0878f8d1fb339a40994a1f84f2099450f44af895e101a550caa10c622a2a7ebc51f0c053f562e980db08963bd27e9cf5f1f853f4654d83a715213f3e006801702093f361b1836506ce0a44147851d002e07b27e5c07d013d3f1e57c836506ce15142a381ed00922a427dec36306ce08ae2cb809304552bf61018ec095f30d941b38af78aba01540f64af18a3600540f64aef88de012c1d14aed80fe028a568c73302652a9e1b183671f752a1e01d85431c910d561b183671e590bf61aa8ad115e20d5457e8fbd05fa1b741b186d706c23b3c1a8854102fa1ada17ecafd15f22b4417e8aa704722bb4577820f04222a1c57b80c10b86227a7dec36306c20d4a74dc5271d352bb61b1836505320a9c5764afd86c60d847de835315a22bc6578836306ca2bf27decad106c60d947de8af115fb0aa414e8aed95fa2bb42ea82909f7b3f141b1819f034a0d8435a8fbc9f8b14f47674355806e0d547a68af886ab3cec57e836506c61ddc5768fc51e76166c7e383630dba1b5c1b083551f9313a435b4fc79e760d941b1877715da00dc36e86d706c2072c29e8fc702f61adc1a94fc795fa3f1614f8af09f8701f40514fc18032041222dc03908b53efe29a86069f7b06041a84fbb8112088a7dcc46f08153ede06d810488b714fc22d4fb5807239227d9c53f07093eb62e98ebe85fb0d941b08fad15da3ecc57e829b05f93ece7d68aed06ca0d847928ad105320bf617e8aee9f6300bc7d7c54103913eb61b1836505220a3c28b8011039107961b28367009207927ccc48f1f313eae19c87b486bb0d7433787468f071dbc3c14f3f8bba3cfa7d4c5f70bfe381a342c1550d0a12ea7d3c6f90cc93e962738fa38df23e860dc85049f3f1be427185049f3b185408982ba9f2b0bec7ca4f9b84a23c9c36a8a34868f))) (q (q (ReplayFast.packedGroup 6 0x1b7c36a866306ea146428b86db1bb2360c31881ff136e070414d82a71ac6333406c8fc7052640b400d81510642087c512ca2514b2095c5164a2584de096c51249b7937e09bc4db47d98002158436f86d50a82198c36d86b906ea1f641a389970672302e2b28a14932f15944fb483b848a16f241cc83906720c9c4f5483993c60cc44fc47d99bb2360c31885f193ee0b9c49245a3a0be26a22cfc5ef0bda2852195c0dd05250af61d38c64839f012c1d0403d8a2e145436d81e91f3e0c8415e80e10525000619581cf007a08e411b823103de150c2a08203041e167c1ef80008b3f318c1da8b788003170c28a852507a620ec0008be11b7e36e46da8d3b0d16160404485a3044e1f8c11f874b1fc100062e185150a4a0ed45f88be517d641545db84330b0202242d182270fc61fac11f874b0f3200043c7403d839e0cac36d86d50a86150410786b90b3e08d41e585f107be00f22f8cc770bcb0ed45c143cb86860d0419a89971e42296a01ec543041e167c36d86d50a821ae410181ef04de09c412d8839007a37f4702868f0a2e0a7c1548d6719b6182c17a88d8807b145c29283b520b6309460e8433007a1d4c3a887990fb239e45cc83a7076215946028c170be23ee42e58c10839f0cac1e581cf0b860d1e36d86d50a821ae41a341cf98ce0f2c0f785150a261b6c36a85430a82080c10786b9039e0f3c2f28d1b18ee2ff46f380c1003e01fc04f87130e9641647f045e5879e17941da905717063094605802700fe323c3cd8c6f0e3a284c1a280a2991f145c292905308221084608810301b640d2637c7910f361d2c38e809f04ca00f6812803d008640cc60241cf83de145428985bd047e20e40e78c7717fa37f470280c10d1e228a0e7c549076a145c29290571706309460e8433053e414c5e487910c161d2c15981ce98cf0f2c36d86d507be0f6c35e8c670b86284c346869118db15041078dff076a307a633c6db0daa0f7c35e83cb0a2e1504107834707b60f7c63683b520b63094154829f1732319c5e44c6d9bfa381434782a9053e336c6b38c678c160bd461dc9f9186b09e445148399a3617961da8bb087970f2c2f285c303de1b6c36a85430a82080c10786b9142620e41e78c3516f22fc45f08be50bde009c5814c35986a030444f4c3598c631bc63380230bde2c0a41dcd0f076a2e8a41cc5c30a2a144c68890550a9200fc2de823f152603043fac3b518c517962a185e48b3f167c6de43cb8db61b541ef83db07a61af42f285c3142607bc28a85410406083c82a8d110a9200fc3fa83cb0112089c11f81d10e9e1f9c1da8e9b0b0236d23fac5490482160c0e88e8d1d3517966de820f0b3f0ed45f7432b86563b442a1854120ba167c11b82350fea31dc6478c3103d239e461d879103ea1d2c8308fe1204a2e0c0218e9d18fd167e82e85410a86167c0fa82011ba608e461f81e91869167e36d86d50d7214948308c6d0b8608e441d89c1107226bc61f8c6f18c630a42cf82451cf230d43c887930a921c142b685e50e8531b66368dbd1bb233346a28e7903d21e4468a874b1a81418628a851320b308fc2de4d419fc240945f780431d3a371a0f4c5150a2607a21e5cd410d16351a195ced1065641641e5505f8aca26aa82cc6db0daa150435c905903ea080482f85c314261a340398bb2a0bf01cc5d85059a0ba15044d485c320b201cc82b505d806e070a82dcc250d1e307282cc9a90b86150c68b8fdb8182220268bc3b518ed0f2e1958543079607d4100807317450f2e4d485c31b7a0ed46e9432b9a2e145428986db0daa15041e580730d723c5410090570b860cac7ed8f9ea0af30941548b989e2b1b544d6834512c63c8478a899e9a2f3b4436d86d50a821ae42a185410796345c2e189a9142608040398bf117c22de482a8b8d004e0f3c21c8b0317c9345e1e58dbd1bb2333421c8d170402374e0398bee9a2f268c2718ccd18da061c6e9815d12c53446688868b1a2d3fe615e8ff9157141565f8868b17d50d1e509832b06720d144fa8a3512e10cae50989e7068e0cac79089f483d309140f48015044d3f6e55c800d03853e7e36d831d063e0914047822686673c841a3827710e2224c19988a2868f25c41a38a129f07127c7cf4809891e3f6a2a3c4f91f05078605c81e08a43148440441f783ee151a7c8c6e91f213ca60d88f28a06f153481b5053804e0e3a828c52f1cb53a462778e90a09708cc8254f0f841a3c3a816c11920591d360fd874c95fb14fc57e4fb988823ee27acc1b91eb13b5e1be8ed69f5b112c7d64fa5893e3e92827c35306b20524191504d8a863b3a825c07d0b0606fa7eec0371fb9412601681048e43189c3904f0f8a6a194c78750478a9a153c37250458c220ae2821c539042d41060448085049d00c6018806ea07f19f426f503d80a60e7a81dc1a10336060226fc14b080a137c25d50398b1e0e2281bc5890a66148a81ac4f109be1032819c555074140c637186df02361204817c04f035140b60ee82d2a05704140c05029886610e467d5027841e01ca694cd291c5640962a481d0a047378c6f2868b1bbd39961098e64a0433cfc14a501f836604ca80ec1af036a06cc42a501b8f9a1eea4c7c90501ea263a49fd01b01ee03b449f501b91fe03d44c05019850a0aba80bc0af0b6a0fb280ac1bb0dfa1412809c0890451) (ReplayFast.packedGroup 6 0xc16182856284931b6c36a81d7138a09222b1c8130ac5179e6c883b517b9171e4508511124a075c4ef82dd17ba030462f458580321a1481c45638a8214e436f86d50cc61b6c1e586330ac61adc27e85678cd618c47124563879630ec4cb82e90bd636c21e5c9f7065709e44504249848a1b6c36a86df06a60d640a4817506560922182c0010ace302c1e582f505f60dbc10782d7060a283a288c8a104ca2742182c5410a860d1c4da862d0c5e17b42f385eb060a30c445143058ac6171c2d984e90a2e14945028849108e27fc4f0892713d613c427d80af06be04340d8830512ea03b4099872b0f621c1c3a383eb027e16143398510936b0da419288a1124a277c4fe8d15021a13ec1a7834b12e626d44f44a0f87960bd417d836f041e0b5c50749d393a609944514a0f864a0da42a090111a2a150c28b86db0b660d1c2f5862f114627fc4f0892709f602bc1af810d036227ac1a4897501da04cc39587b10e0e0fac09d813f077612f450749eb93c20a444f58285179203046274d15815a2852605c0010796159c17d836f06d2302a647ca050bd6280a605c32507be15048088c0b0aca02b23dec1770f7926de00c80aa8acf00041e5820f0a82150c4db85670db61b541a38c6704f222842f585ed1876297444c4c678db61b544fb85eb0bda30ec4f78a5d89de1ada2b3c3cb041e0b5c19282f90a8214e436f86d50cc212142e385430db60d1c2b38c3b0d6e297444a889110b204340d9836d0f0e1cbc09980f51863139444c4a5d84f2246427a881f12da03b45cc80c1186126de00089b70796083c2a0832514ba1a1c1ac817518ce323c2f588a0991f09e42f580ac98cf15042a1834686570cac19149c7938e09941318894938f271c13c888e936f150400089b714bb1b6c36a8c3b138b0f7c35b49b78a8615041e5820f068e14e436f86d50ace19824d0c0df081d159e24f856704f217bc44c45678bde27ba1e5c3cb20be09dc2b388a08797144c19285410a72070c006802f04ea0b5c2a186d50dbe198417b81eb0b3a266c483810d079626844408d4109f60d3c1a58963133a26d607680be87970f2c1a3459d84023b721e5c5ef093e268a1a3ce05076a309201ec2a115722f22000c001079600f42ce82370daa0dd436d86df0a8214e435c86631bae36041a38d11191d0d1e1ba83468b3b00041e5803d0b39267e08e896f83ae0b4a2cec6d506ea1b6c36f85410a721ae4331859d13ea284c508896f06d61a346d7496f8a8226da2cec6d506ea30ec36a85410dbe14e4331859d06ea1a346d7836b13ee1f6617789188b3b14e41ba8d810b3a27e41748a148b3b150429c8dd70a86145c2ce87d904f227123eccdd70d1637441ef8c6b079e372403f8dbb004e1f6455e87130e3a1c043cd83c31dae128c20884211d7e372a01ec5410079136e07a896e814b09dc43840a18c2218f2001c0a5000602821bcc04b1de50cce1368269136909d6199889504ea2202199c27704f2267a01ec6db0daa1ae428b85150a7200f41998239046e08c46358dd71a8602248098379068e136c52d826d11f1136e11b823918d61a2c1ef8dd0868f09bc13885a111b10cce36d86d50d720ccc1a384db0d1a297226dc4db14bb3b2461d44db807a083c29c8c2306661b543488e2709b63c841ef8c8d0182345226dcc2306720f7c64680c111290cce01e820f0a72150c1998bec87ab17ac50843339b76008c6eb8333114603041ea8c6a8667375c34583331ba203041ef8c6a87ab0f7c6e883d3086637243c78e8b20a10cce6eb868b1ba21b5436f85ef0bd61f6444c8fe9114100f629c803d047208dc7688c6a807b417429c85430a2a00f452e83331e2a09d463343339bae36ec665802908720ccc50989a91606280434582731b9237441ea8c6b1dae1e6c26d871d071201dc04f433384f209d43ec89ac807b14e436a8d571e2a0ccc01e81c3005e349c3468d411425349e69381f31845355e29c8dd70a72150c6dd8d571a8607a468981c31da200bc6358bed03e63f6a6abd05d199639e43cd871d0052070c768802f18d62fb40608fca9a8326b413b88a294bb27d44cf827711291f666eb8dbb19961a2c0148e791ba21e6c1ef83cf0e3a31ac55e8dc8879700043ec8541079614e471582a51b590f2e00087d9079629721bcc6db0daa0de479082f5033202ac40c831e9a3718442e4863d1a1f1ffc3f849c58bd627da1e5c6db0daa1ae429c81c11c56271411a822d0796322c6a9826f04e2343c79080749a1f0d0c46c49c58a72083c61081c10406145c1a389c51a1e09e419c88a2938b1b541bc8f21138a01d464580c1114634561a28870938b06740cc8d250db6092c6a983210482271419889d29a1f27e4154829f0bd633fc6b989f705f2182a52ec00114ba1f62637c7ef0b91297629c905d1c560aa467f47d98a723752000c5410fb2000452e86db0daa1ae42b086df0daa198c2e1837518de343c688c2e905ce2572687ca5905de2502637c5610dbe1b5433182370472170c1ba8d8518a6323c1368c6f11f1323e52d85eb14b131be34583df1afd29762a08a5c98cf0ce45094c1784c2273a52ec5c30daa0dd44fa85610db61b7c35c8663142628441a389b78bd60ba46c247d98a821f6400085610dbe1b5433186db0d720dd44db83cb04de0d0c2b28a5c98230a946ab49b78ac2)) (q (ReplayFast.packedGroup 6 0x160c5de8093079e40e460d84a3099103163de8997172e0a845e340b185ae0dbc4ff82fb05ea26d42e280b110b22454308891b018a1b6c36a80eb0bda17ac48e8e91124d03ae1d986c0818b150436d86d50c7a20143d29017018a17b42f5891d14ba249a062c3a90d8102c616b836f13fe0bec17a89b506d207040f785c50a72150428b85150a2602c406285bd0a7215042a1823f092e320c7118df5018217b476b827b0ec61e52062c325179220143fd87fd0e661dbc3b380eb056217b42f58121018a06ac438834f114504862428133021e04344ec849913ad03ae09080ed01d60304448887110524112075c0e9191a159c2f582a1052241141a589e0816314e42a085170f7a265c09180b11816125c0754c0b8a2a3fcc2e285390a8212145e488050ff61ccc3b78c0b04ca224408687d5208a04cc12082a11aa9302e032888e816314e409185410a8616cc11f8827016203aa091c0c5024606ac4488ca710e220a614283491125209e09383b319b103ae7118cf5054235ba058c3690b8a12145e488050e661e940328829104e224413d8897021a1f543af8133007e1d2c01080eb03a202c42a583ec9793121431e861100ca2242507c4e32029042e00080bd13fe083c29c85410a86042c6118bfb0db61b5450783cb176317b42f585631d2230ea507cc230daa1b7c330849f0ac610e42198b9702f6306a085c0010a8200f405e89ff0406283c2e28543123218ac16b83250dbe0bfc5cf827903660db43c3872f0ed22ec45e482ab05060b54085811d0266123c44d4bc981d203d4076856310e22f06278846497630db43c387ff04f2121431f863d0bda183c2b1849911352e7e0328894941f27fc2e285390a820c945074b99821e043424e89d895970e4c2364a0f85ae1b5436f83cb0cc20be45078919923209e442c4a0f890a019444a889103660db40868787093e1cbc44c80f5026527fe29c85410a2e41740e18ed1001a0044017827513fe283c6118b970bd60a846a08bc706960a52507ced10386004429c85410a2e283c42c85170a8214e476881c30022283c0348880941f09dc0608c8d0ace17ac14a834b135927fe28b86cf05ee18b6149862d0e6b2f1c61182a1172d1b3e36788a08c5b145c28981eb0526159c060888103e6349c64a85c78542341a2b3cc8d185e0a8462640bd807a000419285c3017a159c49185430a82170c29c86df0daa198c50885c70c5a212436a85c30b8e1b6c36f86ef03660db43c3872f0ed21ffc4ff8d9317be0ab41028283059e0ec44ee86110c7118b602c9043039a170c49188490db61b5437781b306da1e1c3b487730ffe3e4c4ee867305620ab409382831f1a3a0c50345678a72150436f86d50cc628440f4c56b135102f601e85c300020b5c0f4820f0382159c17d82f51422170c49189dd0a82150c44f862d13d604342e186db0daa16cc33981b10b862e145ff80bd13f60ec41d381370e6a0fb24f5c9dd1246145c4e887bd132e2e6c5e580ed050a25c41a489e68c5b170c44f80651245159e01e85c3124600f42e1800113ea0b5c19285c30a86150429c81e9041e159c50886ef03660db43c587a50e4a1e1c3b4872f0db61b542d9889f13f6019431689eb13ff18bc2f685eb0272280450980ed0d6e13cc4b849eb815e2e145ff82b1004e03d458183ea8c5b227c4fd80af012a031a2b3c2d70daa1b7c33082f913ba248c0d9810d090a127c24e85671402281c09b80f50c2a1cac396872f0f7e1d9c3c3846b05623eac210841d07e2284c3168bf88acf0434242849f093a280450383af01ea1854752846c83d3170c2a085430db61b5482e89a903863b440fa8201001a004400e802f0ace27ac5088923138a14945c28bb317fe2e6c0f480f501da0e3c7e98bc093d70bdc3c4c27313e9159e28b851303d60a4c5c38bb3060b0a845cf427384e6227a01ec5390a82000436a86df007a0c143318dad0ace28442e3c2ef1245159e18285390a8238ac36f86d50cc61e240e08dad0a2e159c64589eb1d5e066c4ff82d3040a171c61080c105de21624ffc29b054e35cc3058cfe93d70f2c1748c668acf36b471587bd0acd1e266d681c3006e159e1538cfe860b159c29c8305041e30840e085411c56227c0608c8b13a21e2450849d18db61b544e2c5ed0bd628047488a128f131b5436f8661093e248c3de8a0101ea33fa2b3c539060a083c61081c10a8238ac72583250a2e1b6c36a8567191603043c482fb114217b42f5889914ba228a3c4c8950de20b5c2d9885903660db463787888acf38ac2b382f50f7a33fc4cb82a11ae5265e1488293069226da2b3ce2b0db61b542b383cb0bda17ac2b18a5d1875159e71586d50dbe19843de8cff0872127c2b1c89904f227ba182c5390a8238ac289905d03863b4467f800d005e322c61080c1110207cc1508d25157235ca01ec305007a150429c86df0daa198c50886330ace158c424c81313e9158e36d86d505d236c42f58562807b0c1401e4847875e0ed46f1462d89ae282a01ec62d1422144c2a0803d041e15042a186db0daa0d1c339c5eb0bda284c52e8a00807b41744d481c303ea0804006802f184a2ec401e8b988c5b144c31689f505f60bdc4d481c303ea0804006802f159518b62a085390dbe1b54330889f0a861b6c13989a9041e0d1c24f8a010bde158e50984fd0d6d) (ReplayFast.packedGroup 6 0x95e12b826f04e2096c45442498a82410c28b85150a2609242de49b993722f6c0fa8ba0937308040f98d0c929b122c248894c8bcf179c6d6405fa04e017a444c9550726251a442ca2f04b223e2441c6e3017a140c40d4725810e1c92414c8f704da296240ece7b00561c9473d86e300560874736475f828e05441ab425584aa09c412d826b11050cce199826704de09c444244dd89ba1ada2c2c6111cd63ca2085c6ef0366042a2b5c6db0daa2972292c5ed01ea125467c4209938603d4104436f821e043451d42818bd63faa13dcd03028708e4619405f84f6000401e85850a2e150429c882906de0da42a182d7064a145428985b30b7a08fc1a3856b04060bd429280bd028621a447b88f9092e17ac02f80f109fa37720a1c369015a050c27e84eb07be138c081828112be240c4a785eb013603dc619428180ca125c0cbcc1518022fda0a1c3690286405205ec1a3017a092a02fc20303de14e42a0854305ae2384460886911ee23e414084fb06be184437385eb0ebe18e4078874b0ff6017c69487470d1231b47134143890a1b6c2d980ad028624d44a3895f06be184427d80af0dce17ac31c88050ff61e943a383eb0cda0eec25e895a8287121403280f10bd617b45388a3f14ee0434794861109321cac53d87bf159503c66038c23074e2ffa056c0ad14f9016e2f586e7015e13ec0d88639100a1fec39987a5032e0d743a38133026e0fac06580810cda03b4078805b0017050c005456b86de070c00690331da2417418089b91e6e26bc0c0881d111221a447b887d11f215ac07685eb1a012076134890f12ca0194076881c937313f4271872113722224470886911ee23b4034856b0726300a4dcc269121e26f44dd89b900ca0e4c07a8b90935f05540a5835690530dbc17d882884ab26bc4448255116126be12c8269135d2f2643482591255288e0298477074527fe18782948b0b09ec000803d0a82150c28c85170666095c10181c1068e0d4c1ac8149037223d42c282fe91eb23d40d38ee291eb1b8c36f81a911ea0b522c2c34706b206e436a84eb0a0a0d4c0a486db093a3e944ff83e5030240ac205858493ff0d641a981490d820f4c25e840713fe2f241368a2312812f2647388f90bde3c22511c8d514a2019460649ff93d609b447388f3098223e24f5ca5114ae130452d462d8ed21cf212bca2311aa095c45845258a4a159c31643338666099c444476d8eda201a4ccc66f08d118b637183a31d76005431647c19d22234213dc001007a266410182d70f8227ac1b782f504b609c429c85410a8609ec459885b114a1bb42b2849713fe0434308863d116a1fec1a5876f114e2ec6142904484f714e42a08543068e09ec43589ff10d90d1e36d86d51f9109ee28985430a721504192827b0a4a405427183470aca125c6ee8c14868f23ec47485a1092617bc712427b8a7215042a1848509fa09ec376856513fe2314472810d0c2218f440287fd0f8a1d9c4e188eb09322b2c478427b8a72150428988fb0b420d1c6108e2b1c9617bc1d488e904f6382a1a3c8e30a82150c28983470bde23a424c88ef073a0e4c81183b5180927fe2d085eb068e265a2b3c6e308ee40cc00a80b90acd27ae3e0803d04e209bc29c85410db61b5446b8565132e3f2446c47c1800200f44cc827104de14e42a082d7064a0bec17c87c093a333648148d008f831b7c36a8661090a22e4430810d119e127424f88d311a20e4c30a80f508da13f43e090110ece23642f782b0933309ac138826f1331271607a85ed1a02170c68149c381ea17b415849998a72150428b86db0daa22141b78829111615944cb8fc91119265e2d085eb1c5520a60e180110db61b5436f86611f06127427e8ef51e6e40443428e3f06ad209e308872b0e661dbc40282b9050a279c1a58a130f7b1b9c2f586388167003405947a386460d4208ac11505291e0e4e3891903ae0b7417389d48e4b05bc05543f187e2097c13b888e8d8300cc3de467386ba1fea316c0530acf3c9c747824a8a4b40cc1ce8015017240c4793831304950fc64408265133109ee24c839c84e7216413289128247270c132889082430e4c1dc846d0f7e1e8a085cf930f060db2075c6ed1a3502f6189808f1e4d02c61898228807b000405e803d0162204c2a0853901d62844090820f03820bd444f810b1246227c03289ea8243150429c80eb142226a40e1802f113e0484031892281d714e42a0851705f60bdc82e81c31da20034008802f0c5902c601e80bd0a72150436d86d50dbe27d4058866314220ba44e28dae816300f400080bd13ea14e42a08543064a02c4181820f0382248c50882d701d627d2090c9d1184503ae44f83250dde06cc1b6878b0e4a1e1c3ff80eb0217042c64680c11845042e36d86d50ce503ae44f89fb015e02544e887bd018e209c31f40b185ae14e42a0854301620be44ee89230dbe1b54330810d0366121424f849d1402281c07a8615203e1cac396872f0f7e1d9c3c3846b05623eac20e83f10842284c50584d71bf502c613989a8807b00f440980b0818b216413b8906816300f405e85390a821b7c36a86630db60f2c0588bb11b5d02c61778918807b00f405e8001021627fc17a82fb06de070410782d70a7215042a189b50162308c5fd85170a4a17b42f580c517023b5c3cb87950f9e1f9c82885a91812)))) (q (q (ReplayFast.packedGroup 6 0x3e522b5cdb90d71124624889250926280a248c49709210f2e7d4856a86bb0d7448c835d0afa0f2a1aec35d090a3894731881303763b2416b89b50fde283c248c49112391fbe76481bb1c4a398c40982d7136a15f624b835d86ba15f448c478d84f202bc18589f08227044c565457d86ba0f2c3768565000216ec2dc847f135e15cc71286df0fb215f42b188030f1a1fbc44d478d89321e3417f8da49007392c68847ef84f206c46d7478d89323a922bec7d90dda159436d86d50b6617b4705863b00ca201c40188950f1a1fbc0d98f890b920db461d859b064a0cdc35e84ed10e10d762dd80010ae638942dc86d50b66398c40981bb1d920b5c19289b50aca1bb409b891b106a216448a84fb015e1844050830b100a1fec3fe891f0e7e1e943b383eb07760d742be8499141d15f647e891d0bda040c2be80f719e90d7636a85b3146a3b1c48b835d124d15f648e88fd020606b407b857d2032340449084fd122e174c0aa84b8826f3b24192881305ae3d9c5078499026e225c44d88911a223ffc05041379f1601940d881370ff21ccc42589d89ecf3d9c4488899021a3cda7b3c0650b0a382c4eb4e6d836639b279bc6111dc603d42f681ab0c7221c43fe8a350ece40644494f158ffe05a42f18f8c9dc703d42f68d0c9d4b075c08e8e771d23177c16a4e8d89360ff2009c013039539d60eb82f915f139b607683371fdd39ae0eb82f9042d20f64f8882b84f2226a23fc82b04f220f429143fd87fa046e23f847b02360e821c3c38b070e11ea734c38b0bbe148a731c2f51ece075c1fb499f801a072a41ac8350a451dce17a899e82d3185408986db0dbe1f0c3b981689c97183c3df87fb0c7939162f6863a9c5702bc1854e0b81ea382a0f4c56503d1389600081c49c1717b409c463f89b6247407b88fc88d73914240416988d605a41f782830bc118ee31f86c50c7520ae41585228d9f1b3c5084e0582961032700c0bb035137f63b790449beb17b46474de78116089a05ac0b50617044c1854de38d2e1d040b24dd38bde340a38fc71f101d1ed619e82f10f690c2e1c9861506151f6617487d89b731cbc192878706d936d62708ed49b5f27c46d6c0651a5134367ec86388e3f18441ae419585ae0bd431c861110b9031e73a80c683231c7c1a080ed03220654686471f8362026c076871e9ae7047416a4d6f822611aa6aac48501d50316062826b04e2215a4b2cd5512c927064e0826911f1359e07680f51319136e07684da8ce30d7c3384d63981228426abc2f70cc535564b8826910f9222e367826b11152ec66a6825914322ec450e4d4d9182232c5d8c10d176126fe4df826911ed350643e825912f1209e50889dd12e2043441381ab1a8103ae2b280ea9a1f1724687863e9a8303b409945118a2222ce12d82711165048e091884d84b609c4452484b900a0282398c0ed131d1c8e0cc84ba872b0e544a0430b86160fb21cac26d10d10dee24b849314e9033e24b8a2c8133235405784fb036221344258a3306f60d7c0868f290e561cc43b787b10e0e1c8c82283eb07da033c04080c7072a205c04c87029a53043c6888ea3026d271e12b89c699bf335466f83a719e9344624b810f1a21346e08690449a2f1b6c36a832506761aec276887c9a2b23041368a3286f72354519894100ca04347c981b106f534461c9860f08d934360d58e630265341e26b84bc994f06541f641979bba065a3eac565092e1f52646c257138e320e44f8c17982e27d263fc3411305000629e800098df02f40d44c6d9cae047a633cf6d026531260d980ed066e312409a4c5f81c206a2627ce69026d31362a5837e987b04dc605ce690c712efe03e850d037d0dee24b837a95f3047416949ff96ea310c1d78c4693ab0ea463f47d58dda1f524e7cb831a2e322a4ded049002e01ba437cc8b10de31da4d7c9ed04f2225a47ac35f0c22043402d48a9984238041d48e0a9107354c5df83b51a99205e2a58af88f13275413c88908d3303844ff433f835e0cfc3da4167827e059c34c473d935e12f2364c65f0af51a6e2f586e90e7a1cfc3ff88171dd61a6c36487888317126475341398c7e201439981358272062c09a486f874e31fa40ec18f02c91f0624c90148f13170c31b40a58f1209ac052478990de09c44b143f184aa0fc44d4889f04ba273a13ac33304ea1e244d442499e3e3aec1254115874202e4125405f80aa40ca000c05f1026000201ecc0704e222a2000cc0b0492017c01e8001103a14e436f86d50a82198c102802f04ae02f408a8c010f8220a44de866b110601ba08ac5190a2e1b7c1fb82d311ea04541674c01987a34446004c3d84de09c461282df11712076124881d000130c6137827111a130961378f6a932f15944cb4c0b80e609224decbf70c6618bc11c8c5c8493017c01e824913793026516825911ed301e60382ef05be2172603c8c305ba21aa4dec8131379222e4458271137d0bce1798868937b0ccc29c90430daa1b7c2a0866304ae075c12287c1137a300413682d91181300652c82df146526f64de8c5f045e34da3e0c6db0daa09bc13888b911ae0b7c5fb85eb0bda1f0446c4bf798c208e46d84a5d8bce08e451fcb7718ba0ed462a49bd847208c461e424980be204c12449bb90e603b442d48a991520bbc16f8934915328f416e895c8493017c00082491da1) (q (ReplayFast.packedGroup 6 0x21ec076869a8e4f000473181c48e0f121427490148d8b19cc14288768d3723ac08186050b4217ac68146738356043430880ed1dc604cc464872b050a37f22b5c03500e9159e2b38237045a34da2b3cd2d0462360a2b1cd45187d0fde12283f689571da417789c288ff00040e543bb8776213c1368830877709bc138882e814b02944b24399911626fa089c9c104d609c444640cb9d46044a040c6b10c11002e065808100160fc444f857d182d020604080cb1245020604080cb142102061dd80810daa062c753847f090a16cc0658ec70daa28d440982d7140e284c4f384f90c1e1b9c2f583988103032c04083bb0196002c6418a01092a204c7638a131bea1b9c07a83f1113e0bd40d883ed13b91226076833702d306ac0b4836c87770eec23fc0cb0016320a1f5c1b30dde1b6c36a810d07da407c2f1856a82d31e1c3c5872f0e7e05a21ddc0cb00161b540dd83eb08fe1394282848510263b241dd83f088ff0fac764832510260b5c0dd80cb0daa25c450981ab0dce17ac0768809140e126428284bf09a6282c09f866d07fb05943a08eea87db04343088d0c87d7032c4098ec91402125471283bb85ae0bd44134327866e0c9c4b5415182a2089a1ccc6731f190d6e1788f890bd62a3205fc32f017d0aee2638de2855f16242d8427d89e2061a139c4ef0d7505a640e8132826f32d427e8cb6826315342b941238aca18ea090c7671385032e00589c707e215f400585110dda032c00586d507e2271c139881305ea0484091848f0aca04da091c9cb04ca226a090c9c710263b2419282d7037609cc0c58499024214140d580ed097e139426989d30d36059409f89cd04ca2272065c00b07e2271c2be80ca8243259c13288708197002c06586d507e2271c13985110dda12544098ec905ae0bd41928123021a184479b81b11dc5032e4e482651131002e0b480011c4a002c491889f1086381c4fd85bb0daa1b7c0988a11093e17d40658fa70cc2281c17c8561021e277430a8065091a0482098c89f13f6210c70380810262281c09dc48f036236b2098c5bb0dbe03ce24c83fc81971b7c746400b82d2227c500892302d23894005857d13ea06d406589fb01ea0b9c0798a07021e1224099872b0e5e1efc3c38fab14262c2c4b88e6d0d8a2b2a079c1691c4a002c2be89f50dbe032c00088431c0e0b9c07a81b513f602bc2dd8e7513ba04340798493026503ce1ad86df13f613ec395872f0e0e1e1c7d58a13161625c409f8a0b080a046a005c169124605a450889fb015e00044218e071c4a12540d880810262281c087860f001603cc50989dd057627d4377813a826305a404080cb0002210c7038e250b761b7c75289dd021a0d7c0d8849513f602bc27d82af1e52046c509872b080a2c2c3838a0b027e25c2065c16913f602bc2d98485124606c4065849d140e01941c9810f07da1ecc39780f50261032e0b48a11090a38940d8827d140e043c30780810016284c07982bb01950d7627486ba857728440408ec91d8e209a09dc35f0c1e13ec36d85b31e2a1ecc393874907d604ec25583bb1a0e282a079ce63019711fc4fa400b800205a44218e0700163892040c2d700b70bc4424400b8bd21b9c307810f036227ec05784fb108220fc2d9805b13ba0d7c1718f1510121ecc3938749019603bc07983ed07d60204336866f0732002a02dc9fb108220fc2d98e6313ea1f641ad805a84fb06c4242816913f602bc0008e2503de08fc2d986df00ca0abc509835d13ba0b8c308810d1e521cac3b787b105760fb440b874f0ec609f423fc6ef1dc50d7624288431c0e16e42dd86db0daa1b7c0eb8773023a2be44fa82d505ae1bbc6248e690baa25c424181b909da159c35d42af8dce17a415789dd05c618446058f28855f075c3b9811d15f227d416a82d71f120ce414180f50f0e1da41574297823a3a4454e416986ba05a424f8e250afa16e42dd80010daa1b7c23f85f51f4e084433041699c4a0d742be89191c4a0d742be81690926158a146ccef082a336a0b4ce2506ba15f448c8e2506ba15f42b180010b7616e423f89af0db61b542d986df052e06e42758505093a0e740b485f3068e1aec1f083d1064a0d346da87830f12075c17c8f63059e0b4c114828d1e9240ea3c1c83d09f61e3430a889511262274378867082d338941ae857d135e127441e8393187605a4329800101ea17bc79c8ce682d338941ae857d187616e400085b1093a16ec23f89af0dbe03d40b486570baa3ce43f782dd0f060b3c3c447ef9976170c65c41698daa16cc36f866305ae0be43c4878d112a226c7c481690f0d0a5e712835d0afa158c00085bb0b7211fc14b85f309d20d1c3f7810309b60f6467c8cf3086633523f7c29706ba00042dd85b91c4a15f423f85f3068e13a436d86d50d7626bc36f849d0fde197c2b1810309b60d4441a82dd0f061e2414582ce906b32f465b843307b232b23f7c6d50b661b7c33182d705f21e245cc878d112a21c43788e6c852f00042dd85b91c4a0d742be847f0fde20d432a86530baa0d6408184db194a32d414b8cc6906b38941ae857d1876158c1ac810309b617bc6678339100f0d144b647ef9c4a0d742be8c3b0b7200042d885bb135e0d6408184db0d72127427e839d0fde170c67d869119951fbe6728ccd07260ce44f846b999ee170c67a457d8376) (ReplayFast.packedGroup 6 0x3161188c46815f164411240a1801609c412d83f1138e14447648813064a0b5c17a88a501423b1c1a58873114e0a1409a8485092a405427288aa8143002c12d8271138e0fc440982f5114a043430882d71d921bb445a85eb014218e42428495202a138c45540a1916a168419286db0ff61ff43b787db05723e4434a8283050a12fc33688a7115e0554191873d0b223d7204cc00b014202641ca80990142002c137827110c1026605780c5014216ec00580010dbe20a41dd8e0705de026413681b30dde23840638fa901e6345c476836d1a221f143c540c7818a002c0508829015e026400081310776381c13a826d11ce20a437781b3092e1b7c17785bb0db603bc1a385d501ea031c1f588ed01963452077c26d11ce23840d98829092e0bbc07788f302861284476839d1a520f646ee40ef8dde06cc13682ef01de21f41f08a9711960ca41b687870ed2270a077c33b01de130c0b4414389d210141e884b68133002c24b86df04ea00041dd8e0705de099c2dd823f0b66293c46a80650276026452a81d7023a0a5c16a83a10516048600a80b91e4d02be00080c5014216ec00586df10520eec70382ef015e09b40d988e111f21ed419e87870f861da468888ed01e6270c47340af8dbe002c05080c5105200041dd8e0705de16ec52788d5015e03cc09d8a54815f0314050800100160eec70382af0b761b542d980af0241031e087860f092a0bbc77140af837220a452d8a510bd2293c46a80af03621b9c275850500ca128481f8a5713d619b40a182370472031c34b41438dce293c27d869316c23074714880f039e174c3a38a9d0c2228ca090c0c50142002c0a18828818b002c138826f014216ec00086df184a0eec46786ed1c0e0bbc06280f3092e159440188d2818b0284005826f04e2309417788d1092a031407a80a10016309400081310aca3ce409040c58dda0312065c1d71ae503162d9859b0aca17243f887ff1c8902b6307810f1fb218f2050c0ad0142002c00080c50daa06dc75782d71e420c9451a8ec70db616cc41b895d128e21a44af893d1c0e13ec13486e70cde243c73189350c2219c4234895b09be2552062c6d5015a3c841928a351d8e028400585b304e20314435886310da217c73186ed09f616842f5866f10ba1c7c34a40ad814216ec00580010dbe02b441b895d128e240c4348e071d92204c0d68269013602bc19282d7121e398c49a835f01960d2c49e813d050a151c4aa819101e6253a0c8c13d0bda03dc80c862d02c5032e05680a1001621a4134890f1cc624d44a380af1206026c00088371c0e16ec2d986df0196283c079848506162552065c95d12be17ac0008903129e040c30280f71d9e30ca056c0a1001600042d98271018a21ac42a882510c6398c3768ec9102613ec42e832505ae1844056834b10be19c443384d7202a121406588650d8a0f2a065c2d70bda03dc80c876d032902b643585b3055e21b42d080ad1aaa283a056c86b10da17ac42a88650206181407b8d0281430da405080cb1d9206ec19281911d8e02b20c8c0a10196204c76481bb14de13ec005899505ae0c941b488f70732398c51e80ad021a03b41a580bf148d032e05080cb0daa06dc75782d700023b1c1578a35001609c42d9888b11f6233473185a10dd219bc4618469050a23bc0c588e90c0a03d42f78d770eee340a065c00b04e20284000888b10fe3b244098e63064a0b5c46180cb069623341428707026b03b408681ab02661cb43b382aa819721fc076810d035620cc70388e30b761b7c15788fb0b4204d450780f3090a23bc0998615019504d647d88e9020618146e940a18142064436a81b71d5e0b5c7638a350e4e04d4507818b090a19cc30882090dce17ac31c88050ff61ccc3b78f291a99082647c8a71027629ea09ac0a103223b1c14086d51e4216cc1bd8727036e3abc16b8a35026a03d44738a3910a6298442888f514ed04d616b832505621dac3b287330ede04d40328d4c8323204c16b80a10016082450784991c4a398c0c8887d131604ec4c94191941e12641b78485035603b4099872b0f7e06444708d1111d919ce4608a37027628ea104c81305ae3b2419280a100160dec6b3814306963894731820910fa25ec4c6897f1e5217b453c901884133b241a58d6710260b5c1928673021a0822339c8c10323019404d819084130bbc0d58673092a0822339c8e7148a298427d80be82870004157800b1ace040c14086051a063b3c0a141218016000467f82391d9e30ba075c4951dc50286000813100161b542d98673036e3b1c7908eaf055e0c9416b869b1cc609c40508ea70316121439740a1892e09c430287410dda159407580a10b421ff409088ea8e83265c462469b8dda002c2d98113092e15942d085eb1a1d19ce00081310e4e002c34d8ec90696204c16b86ed04e219cc507848509321d24308810d0d8a0d1c2f185f70c721fec3b782b9050a20b470346c58b66166c0754673864a1bb413881030e82125c08686730d8a21dc43d90450bda03d43b8876720311d06192827110ea22f445b84970aca06ac07685ed027a340431d86b1100a33fc39f823902c51a6e00081310e4e0abc40982d7001609c42d9869b141e121424c872f8e921cbc37688e50e8223c23a4c6ed117622fc3a0c56510051cbe2d080ea8d3709c40818605138a))) (q (q (ReplayFast.packedGroup 6 0xd8c0cf81a506c22ca41a983511f8a210220cc6531cdd0a361468cf71bee108c708428d851a10bc20c8dee816b16dc05a418f85ba121a063c2df050a19bc2f580c70ede1de40c7430986121df22fec19b1d5d17d62fe85f50a45233e1b385bb0dc917462a8839c82a7135c730414f82a6053a240c5d10ba638fa202c5350c01053e0a7801a8237101430f811a85c70b8c24048cd89c6297a33ec67d0d02148a464c4fb09ee126452f48c58072112472448c3806a02aa45fc43316a522f645588b782ba1eb42c3c7cf09950f1656088b715762a0428e88bc810713ec27b80830b0e0f1245ecaef158521de4568877115d22ee30d8660915713ec27b88aa916f2b045528abb1f722b0a457c4f7115d0fce27b84f90b960fca458c4f709f2172c20e88b120360fca458c4f70d161074264482389ee13e421085cb10461e3a457c68b0991208e41183f2915b13ec27b8581077922ae03f83be914b3944445489982ba222c80d84ca912f0574265488b89ee13e406683f490ff0efc43bc7010f9121d637b837490e716041e1486d8076394a2c2c3650c3a1b92240c4970b09015602a848090d735246a583af177100c66448c7b075e0e9c5bf803118e512062ae83a087ff188c240438b87160ffc78e4867862a3df242ec85d0499218e79f829090bf093412780b903d5175e2ed85d70dc9120e30f86e50bb6120a42ec0b70451214e10881088b9f17442e786e490a31504304484f8cf60c8a425c6190c2e148a15ccabd1ce60f02143c287057121260d88f7e90871bcc35b48418d6a060241fc5f3201d148630d8480899f10dc73c8789099d098e2908262907b0e740ee883b8ab21b9241bd0470ae518f631e8d9a906b1e7433c8fd50d6d20ce78f81dd04a120c620d84331c31012600d8f1d0092094222fc465200e117a417c51d0c0d20b629a85730a3a3efa414c51d0ae520962a88572903b209440e827904da2802412c82511a1209e47b826d14212096473826f113120764f78c3114a1205e28e804e9007144c28d85b08fe316d471547ef8b1616c2364c20b0d9107de2a68fde804300840fb47838b221e0a349c1b10d251f6e33c8d068f8719e46da47c18c4e2be23dbc54d0b791ed63fb8ceb085e105467847b38aaa073a3d8c6db0dbe120c25dc1a109751e361c784c90f131f343ca47838aae20ea3bdc5550b791dce1ee86ba855b0c1c156477196fa0e9c5c0476d876a0ea4706433b86761d6a3b5c4330836304a3b4ccad197a10846594425884a10e42118da0884b364c2128d888ecb1d945c78b9308422e6a3b2c7650872108c609476597fe10945fa47638a9a14cc2bb40e58bbe03921f6c2e307d91d3e06f84088e931b7c2aa811b03b91d06676842119ad0e461d48c7c824f049c65541518722054477b46738a764012184c7692031063e822818f061116ce33982790b651c9e2f587271f111cf615581968e63125c0cb472f88e6047a393ca7f0c751c7e53f87bc8e0f010c0e946c5821e313c7c6469b83723d2a0b4c2f5102504f62478168817f03b408682e3050a04f405f8d1b0d962b1c3b8469589a61f0226fc19b0a09121e26f848681df0d140774521943e14845284693836606ac43c46738b660984517452184c228a2131c8d111ce098c455446b88d6236226fc52104f2137a338c26310e50396072840c8c7b2f7c1d48d928c5b18b446b82ef10c118b617382e910d514862908a328b9309944bb45b394b60994513454780863132243c8b9090e2302290c265142d14462f585ed11d5137e1308a18890f098c452446b916a098c47c446987be40521fec3bb092e0f2a1f5c3fd07d622b21fec3fd04ca098452a43fd944209e451543eb91a6098c47643bb87760fac52c826114590fae7178ef887770eec47b43cb879624a4430826310b50f2e4a0886904c224aa1ddce2f11ad0e1e06d845c86f720447e6845e86df2fa40608c68867b3abc0cd82d286771c6c04f40dd81ba317a194c20f040a0b4a185c6ef06d90826104898e860f0c1c1d883b717c10c1e6dd83b317d90ab66e68db7076a2fa2155c2ab091a125c2498a72855725344a8848712ad0a5e29a81308507006414a41dd8aaa0e7202bc015001a0774721805684cf0a746ae421b9b0a32ac1508d5884131cc407b895083db17b42f58952832b40b42904191870e11aa0b4c10f1cd9058e2ea8ed2810f021c04281a882ab1b8c122824718dd02be37180af1bce3a3a0a1cc87045e3542027c04f074104d63078393194e11b2075c591044d032e04781a88143267c0f640998016028404c825904b621a204cc0990142002c42d82711255028604c80a101d604d40658d62826b095c00540eb8132002c12b80990142358c76380a10132002c7648813064a0d2c16b83f11a820bd40d580ed17621dd43b8873f0ef603ac12c88cb1182086c09e8285060d03ae50e88b1027a026c0b140cb902603ac17a800b0196096416b80a101321b5447c88c10c22125c06787bd1a821fec51a876f176103ae005809904a9032e050809900161b542d981350195033e07681ab0dce17ac1f640cb90260b5c7648325145e22c450c86e70362184408680eb1452032c6a08a35031628744cc8a2a819717ac37380cf019504d640982f51c4903be33684c5027e0ff2065c0ed0c721edc3fe40c78eca0ab2050c0990141) (ReplayFast.packedGroup 6 0x8e45bc4c7f84da31fa634cc691a7d343e2dd8d0e9a932edc1178b789a8b3514687824f1a6e13d459481869a8b068c0ce8b2902fd34de29e8fd09a5b144c0f54c7f84e231fa4a0cd0d0b610fa61f4839504de09c416e88b8872b2504137839482532e340948be89283218413889409a5304946634127979a049c6be4d1b839a079479f82cb0d9e148a634c22f18d1345e6d88da9086e32ea024c0170091060e0d1819d0305345636c86d10cc5014604480511ed1343e36f86d5000202642c482af12d6198a3b9c94f04a21b5436d80990b7625ac3b94a798db6055435d480b8a66163468740518112202c0b8805114f1042e08588c09a2337141da8be2857b0af46314d0f8b620d9c12285530ae634364258a709a0f118c40e4cff8582334a67dc5cf0a4533de1da8dbc99eb036400d485599ea03d407b885499eb2194076887a816b2454489891b016a247a678c6a5208d33be1288045200533b67b7894299d72734169854f0ae51f5e2cb85f50ae5084e1098ecc81a7034c3eb40098e021ee4439800907e9339600c840299b701bc00b8402845708ac3428ea899a73cfc14944b5896a329e2c98388994b19f425e4c878bae103a641c8111d8a2cc23bcc01f0ef131f65f483a91b81046e1ce811b1d5131ee186881098e71bd426b850498df1bd4274850498db114c5434c5f82d606a23a0c74118be33c42198cd298bf106c20e8cdc8e831d0467e4c4f8c3a355a414c8290c0126862eb89a0989b05ac72e4c4980a60e8261fc69d0d4e16b477d852291771be424e88ba889b11345434c3b8a76302a618c3cb01ea098a612c00d1ef10fe638087b907f1307601680fe982f154c2bb4c139d960e22605c58d0d6216c2604c52b00520e3a5dcc51503952ec628b81ca96c306cc5b04b9986c61bd433d8554972713ac7d1472785de1c9a5bfc6151add11ee2d685af109501d60ba807487370334211839a822f11ec08b847c89bb19e426e4b7d8c3619925b0c10f1fe1294609f8a50810314ec04046098a6a182257cc5330b61014e029902e95df024c2cb82268c3f0f4c0c043098612396223dc47b0e42187c149427f845e09fc8254ac78dbe1b543314a9789a61264282819b025d285e01c80db089204124bfc5350c9a39c42e785950a4520ee2a98a168aab155441d471f85d21c7c7d54013802625fa4b5c01312d5100e009840291a3004c46845f5802617d233ec0130cf9053e009814e8093004c0244a8d80263d1a425c013109529fe0098f1a80af004c02b4a7b802640da0a2c013028929e60098eaa94ef004c7034a7380263d6a400c013100129c60098ec28313004c0c44a6f80263aca52cc0131c85006e009801a8a47004c2914a2b89b24052459c8b31811125634585a685e312541784287885228aa08dc51d023507de088828682ab14d40fb413d8dde04f2057c155015d03ce30f80f291e714c4479483f8c2e20fa52bc0131e3902fe19780be826b122c09a42f185de382a09ec2f1027902be2c880ae832b18840ca40cf85be033a1adc6eb06b51226173848881e71474079410b85c2042a528c4c51eed293e0138fc2948f1d5c2504a459e0e0b5251ec6790d7517f616782cd0da617f251dc1b909ce060251cc14906a6061a51bc2fb00e528be2378f1e8c9f190c32786e4945b3dcc73d8047008a202a4d8c4350846367a3fbc6df0daa19823dacceb0fee1ed44d84a2b885a105c6f544138852109c2098df0945328a45f083af1b7528a61d483a717d9289e6c38d8f075e2f3a510cbd1074e2f6a50fc3a9076a365a50bc20d0aed27ae27e83e493a70ed46a749cd8c3a0b4a4e5c7911cf10b8e376856505c513ce279846293931be42824165835e04fc0b249c78c3a0b3a4e2c1490635270e6e083a71b992706389870103cd26fe37d8374936b1b6436886648e0f152c38349b199f2108c70947b5890a1ed24d7c4f507c9264e1a489928a3306dc7ca40138a32004a15dc0f70bde0aea4ccce0f1be6108470f4997875e377a4cacdc307522faa4c9ce351e41263e6618cc9094a3312356c2f70c3a0b440cd8eb08bb7176c20344b18dca12c44c746a38d5a1a8c372498f8bae1032038c04b00e1262e17382dd13611b3e2c4858b0dc9021e0438e0087330e64367497f9c0e148c2c6824e9207359c07b890292f314547eb496590ce0dc4372487d90fa09844bc43e992ca0b741f4497b8ba610324bbc6df0daa19a24b5c5f30bf2148a413c19d049d0fa616c894086570fa44138c250655259e30d86270601259649a82e71465258666e842919ad256e1078fb092ab3b5c0138f60831f063c1e54953846e3a524a7c251129b0004157408b8b1a022a4a3c1a704a124f668582411a65022e5688225011609423b0c761110201a442c476180ce019448347578c4e35ca13fc7570ec209fa495c51d0a2e15ca3a2c0d30e8924a60eb825082cf13140b349218a2a147c30448f59c36170c70e48f38866414a478c241209523be35983e491db21b41f248e7823a189c74182d503ae0c0a472c53b0395238e432891d04e2253a470c0550e41235e40185748663144c28e8608818f0cc406340cb8116032a3b4c61d0cd11096212876891a717bc4b048d18ade15c4291484198da06a23bec51b0a2a15ca381c70303a11de6060809e8cdf00940ad80a28b6f006400780fe833f)) (q (ReplayFast.packedGroup 6 0x9bc1508d5b0472312a399c7331d9d1dd6277845c8ecb1d043b28125084918ce333832b18022fdc3ba82390c651dd662c862f18b909be6138239197509b63ba826d04de23e2319c6331b4d274e4e98435086e364a4e9cd8d087236aa474c433196d0af6075853d057a253c4e78d0f049e067475786af1d9e23a24a7c53d16ae253a4e7c20305f6026412648e981d614f40e5800f129e00440068e63055e16c43f7824d049e147c80681a3033a0a4c7ca803d0646180c1ab81450a2223a24a7cd3706962b42481cc9d045e30ba47dcc2b045e326a477cc55045e34ba474cc61045e34e246ccd35045e317246ac439086e37ca45cc42f086210ac6ff484f984e08bc64c42bd81d62ca429e83671d9e072c00882bd1172343c7b1824f0346067442783dd030122e615e853d039600344368f4f1652080c126880101320abc819883f093e22e215ec0eb1a6e1ad4357853d0396003c4338c0b057a0044006886d1e9e2ca41b3888307a21f6c45c846308ca127c24c8099190d22e643a881d01ea0e52441c555074121d643a8cd9172e0ea4671487590ea0ed41d38b9090eb2e3c1d78cd090df338466b83a91729213e1a883590d5e334c42748498c4a188429148418c2224ca2fac5bb0b7217d43fb48278de61914467896a8b27164c37247f59036400a3eaceed11dd1dd646c827114b51cce28a90128ca3191432886e482170cac1ca8c010215159e18685e08217125c08585670faa3e4c08688d50eea1ccc424465d811609322f2c58d0a45047e00c811e8acf22e41388a32821703ac192826d04de042a2b1c1a90942210408f80df08c514462b1828111d209c453a42818a2209c414045638bde17b447d827114f90af6189808f15a108de42a8271046b359c48188e2845b1a9435786e4838f192c32e86e481d703ac11681c7046a14e475e8eb5001e158c113851b0aed08d60758073038e08b40758ecd046a274c3fa8ff30a2a3ad20e3c0eb021203ac2b381c7046e08b415e456781d63c0c11b822d01d60af67668ed10fe908de07582bd046e071e01781c700023bfc2014237857a08dc11680eb1d9a17944238eb50a2600040278250857b03ac7818235845a03ac7668ed10bc908b677280eb90da159c116886f0a7239940e5800d01d6318c4138d3e81d70af42b3822d0ac621bc29c81cb001e088c1b182270b2a146c0758e6510da08dc11a8c7717060ecc72f8c8490df21bc01782bd0ace08b42b181cb0a2a39ec113486f845a159c43687f50bcb08dc11a89ce845b0af42b3886d0a7a072c006800f005e3bbc2f2822d15622ff46a483a907662edc4378c68845b159c15e853d0396003c77785e5005e0034436822d046a2aac5ba8c4107520ecc6218c4510df154481985e78dae397c2c589408bcb0af429e81cb001e3bbc017856710da17945fe8d49076a2eea2f2c2bd0a7a072c0078eef005e159c436822d046a301215ec56710da17942f38c63057a14e473281cb1a7e0034413cef30752319215ec5e50ace21b42f38c63104e00bc0e58513039e31941d382bd04723752413c5e70ace179443687f58fea34fa2f3c86f0a7a072c00682071de6179c6ac802f0bca21b44138c4690df179c29e81cb005e085c0ed800d0bca21b4318c3a11451179e10182110a7a072c017800d0bca21b45149033074209340458b99100517962b3886d046e08d43188c770bca14e473281cb1706003477989d48bcb08d411b85670c62322c2f3886d0bca085c01781cb0a26073c43745e58ace18c411b823510da31dc10285e48c6318c429e81cb001a081c77985e71ab200bc11a856710da2bfc413c77304a2253c36a86db013216ec2dc896b06b91dce0d38ceb07d118c62f3853d039600bc10b81db046a159c4368d0f0c62351463f8a3f06d60d0443c463190ea209a2f3c235046e159c4368211041e273c29e81cb001a083c1018211046a08b42b385e70b7240cc4ff82470ee5179e29e81cb0022080c1b38251049a068c0ce8d37011619ec77b8c6f0a0233fc37245679d9e3f145b385150a72179c7f988830ace33bc6088d4f1d9228943188dd90462351a608c22d046e3042677c9bf1919220e76785150bce3fcc29c8fc510da083c4e9822d046e220a517c0551451179e767800119de3b3c0009041006a02ac4368fc50a2614e42f38d291dd20d9c5b3904313a628a415681d7048601441ef8a2f08c60fa4212881c9a53080c1078251009e28a22f3c2371d9e00042f38cef840a33ba2f3cecf0002410401a80ab1a523ba429c8fc510da410c0eb83e90bcd34a676780010a72144c7e2886d0406083c128804f108d33de23a8628825304a40968d2898cb371c11c8c6498c736f411c8c62988f2f346bc83a91af52bfe5bb8c550752315a558cab1045e2bfa602cb7518820ed46234bfd98c608bc69d4bbb98d608bc6a14bb798ca08bc69e49d3976e352c67b83b51aad22a64548dbb075636ca454c3a507623712423c8a9108e2ff41d38c0490d721ac6b189d31775358e1d383a917790af615e8c6a8feb33dc11c87f518d533de67b8dd49a23212c331482786e634dc4134a29945234446d94d5986e60dd40ce8f349aaf08c46a14d558d761b642af8a6e9aa3039c2388628903320640e54d4f9a8608c46ea4d4d872a0bbc1954bb797de08c45db4d4b9a7608c46de4d3f97de) (ReplayFast.packedGroup 6 0xaf601b8e5d01fe309415e42698a7a200c2d8851f19ee1b3a0e0c269038208bc5c440c5860203146454301845e08e46a942f3a09a00040758ecf0a2a3fcc2898fc5006a1c940f5836105e606dc624822085e7000476785151fe6144c7e288c3002a0e8411042bd803202ea13dc883022509ae00680151ea2072a134c8fb076a240a12bc84704720ac20f5c00104ad007616582c1042d000600e80730001044e435822f05610006089801d08f209a40f5824d049602640ce8eb1000107ae089801d00aa07aa134c01d1dc907ae766822083c3212437241c38db20c44168404d81d6078437b86a506ce0934127804d057900060e281c30a26000400681eb04990786401894d10bd012600a80488227007403980eb08f20784134842507160074089839884d31bec3568c4f1d620fdc18681b70d420d5a089c4af0926044c05282f304d209ac13d886885e70294089831304f741740e285eb01da150413d41e188f210941c5801d06ce03ac0f08ecd060238f417980bd036e07141c8c51318910c0623e82b185621dc41da839085e712bc37d836706ae0c540e1800d110507861cc8ecd0602297417981e108fd0bce134826b05e5124e1a48492895f0d2c249c1c3038a003c77841e19d8e078223fc3130602029401e81c301da00dc13741e182260e640758349007a0c040f085eb17ed0fde37d8eb105ee0fdc2c2447d84723b344234479803a09d2231c1c3038a00346964425803a3b421c5cd37003a3a221a3c3dd20290c4e42b8271121d0af677d81ea856331c463a83af16f5045e7408116851b10d43a0426d8e8210e47844249833a068c5b542458b1619fc2914049801a012211ecf410c46148a118c0171d25087e28f822883b30ed41d78ddb1bca10746ef410b8a0613f424c856281bf12842818479035100c62eb8462803b03ac15e801d03b2037c436810b1cc6273c28c83491d8e085c0ed80310132093c0d381a310da03ac01a8b671d9e05dc52b8517052200f4073817d0a220e2c124822082fb34e41188db0821700740ec80df057a08f47b18217039a21b410f810b01d62d9c0be81770cce0e541f48245093e2072122c0f51a2e08c464c423d90da00740ec82bd0406093412580b9206608864358231108d0766017820508fe093206fc01d057a03ac06f8e63139e085c0ed82211f2a06640ce824f00022b1c53b81d91db20d5a110c86d0132093c05b88c30061037e436801d057a03ac1ac80df1ec6085c0ed81d9049e02dc461821f87d229720ecc0990b7225ac56340df81d60d6400e82bd0406093404c85bb0b7225ac1a340758d06148a00ec0eb00ea00741a481d9005e081406f41d980ea007428c80eb069221b43998e63057a076401841e18a8225e45ae41d980ea03ac00e83490e6621b428c8ec7036e0af410180bd01be048400780370452060428d89790742211c11c84f10a22088200ec075003a204a018c03d14b900764368075057a0d9c075837105f602642b5801d0b9e3b4c1a587d4803b01d4075836705f602641018251016e219c0f08371204e21b415e801d0472220c423401d80ea03ac1b382fb0132080c12880b712ca219c2b581e106e2409c4368e63057a07644418847038208dc507886d06ce03ac04c8251016e219c44182210a5a104411f821f0022007424c84fd08c600c42eb840f09461a2c26487c90f9e1d2c3cb838f186e2dec7f08c748443320463c83a91709087e04c8251034e03ac05e81cb01be100c2898517061a35420ecc0eb0132094405b8867034e0d9c7708f390206036c28985170c52220c24c847c838330bc5b883b51855051621f8a8880eb21b415e80eb048a01d41a68eed028a3b3c4d7414581d60d347768515202626ba06fc1cb0a2a0004672822880eb09141ca886d057a0d9c0758353061a088418a807503b200340088037005e00d40e082170c660bfc06f86570ca217d453b881d0ba603d41468239092630b206fc2ff01d60d4c189821f04da0e5411e87f701be094440e819d028908f6075835304420bfc425831506260c341b381c7048e29dc2f084ff037206020ecc07501d60d4c18a8313061a09b412282bd03960004201801703b23a4c82141d98396000412881a70806005c289839510da0864075832505ae409c0ec82ff0656239c16a86e70bd60e8c30684970c721ff43b382b101d2039c1f7823d0472211a11ec5eb0dce18e41ad88050ffa1f143ae8f99047a168452a41d9839600041b381c71725037e07a8f7080eb03ac1a98313048a0e5415e820303ae076412183e900ea00dc01a826f01ea28ec40e4075843e03ac186886d06ce072c00d85411f0a01d447c8bf680eb03ac7c2807502fa037c2128d06848b0af4075835106b20c341108315095e00bc0e08245042e18cc17f8827103d18ce73588490132251c16a44ff89fe1cbc0d44245895e07042b580eb06a20c54110830d06b20d9c0ed82450c661bd467d44af8ad603ac1a8831506260c340e58541000218cc201801700de072c00085410c6609440d384030a2e144c0758359072a21b415e82170eea039c257881f05fe0cac4738ebb0e61207e3798fc8895f0d9c0e382ff05aa239c783843b080e12bc3ed477584a2069c075835906ce040c06d8775038e207c52282fe8c6703ac1ac82bd0406075c37a83e90c661adc5fb881f11f3))))) (q (q (q (ReplayFast.packedGroup 6 0xb4a33fc849059d18ce011802917150bae17586328c1319343208a710b9e1822190c3b3074a2f42070c0e10641037606e829487230e4423c45758a3e15d215fc2bf061e06a2330c6a70d3a07820bac1751d0d08be36f822e851b144c78c426d84da1d0421b828c8c7b1be437a86048c731be43b4463392120b6448542eb85d6262a311c53b0d9e1a742d845e18446164e34e800b0dc90b9634f8679194e0f9216dc2eb05ca0b6c496455f93a217842af458f8b1e164a2fec00b0d4517d641f8a7704dd0cf637d861d067917c617588e283bb3ae40ee45e193a240a421a8e268bbf1bcc68841e186ca07822ddc6d90da219822dcc4e308c9168620d8e1284df1bcc13745758a2e16c22b1ca7704a1157e70184371bf514464248a7e867b0bdc19e411b8a3a046a028cfe300a10c9e2d78c3e844b0cd4193403d807a089227fc43111a913860138f8e895f000474d4283861a145c28a8283045107960e681e4892706f438142bb868a0aea241c001152511fe2708834801700040054391884e0e4223cc4791172258223ccdf31bf210dc66a43c7878e117a1c8c42d072103be0d580ee851b107c1468df0884b0bbc52943ff85d20b9c4a843e9875a361a1cacd8b17ae0ea46ca43339bfe38241d48c1e863b25ac3324315957a3d0c74c427f848209fa136cf0904da3c5c3a0430181da21d2179c7d90be109ee7a78216847b08f43724225844a201c4fc4271818e245a137c84b043a1a7437242598622408212bc6db0d7909567c58132844b0ce419b897483cb079477d414f829e12e20a6c321029a334c18e42218526413a0eec48307fe148a0dbc6230abd058e779839d001a126c72441138b2a0892075c5950dc90316158886b0466211a058c8e10ead01367418942807b0cd41a08343130d00060758001007a02c412a8333084a031408982f70ec60132089c0c5016203ac000803d084a0ccc12a86fb1d5e06743b1824e818b02c40758001007a109419986fb04aa0d9c299858d1fa2212c23c40a1893e127405040b180023994058803d01d62ca4000820710a614cc0628367049a092c05e880105e61b7c36a86db129a067435886b51d5e19941ca8fc50302127c40e8a870eca177c3d140c5816200f40758b290002081c4298533044232341b082f31f2a14640cd8ceb022609c413d82dd109d02c6075803d000214cc2c68fd10d5e0d5435290470a46081c4a783950d6a302c59488530dae25041898647093a127c0ee881d150e1d942ef82cf07d218f407a830081430f4428187db0e9d023e04780b0807b000408480010422204c0b180c50002081c075803d0ae239940e5886d001a003c77980a107d21dcc7b189c7061a3c9a0bec43d150d05a61b38251049a16ac05b886682c7000412b803c813310dc5fc403d8002084404c80c50002399410382510172058c731831510da00f477980a082c7000473280c50132081c12880b902c63bcc6a6886d0141058e0008e6508fd03160008e6502c6323406282211f2a066c000857105f614641038f39139a044c13d82dd04dd058e12c80c58002084411084931166323400080eb0a72081c79c81691d8e0d240628143036e17ac17780c702fa044c0b185fc82d3088413d816889270004108800108ff081c18a40318b9e00c223ec14906a5109646b86af04ea0d8421288d688f31a943b186e488eb14cc12d442599e215d21fbc5350d4220da03ac3230cfe01d21c8c8b919f90e2e29c8f38862b410c76743138b1a3f44605884b0d5e1992180c86f086632b2179c5330dae200c35786a5106d0af636f86d50cc90a0633f868311a109c6000826b8a723b3a134d01114e1096600082578ae23b3a11cc67f064508be36c825881432bfc11c8d9117ba0ea46cc400181420004039421d90961982000c257000232347ca819b014228dc110821d040a3a4c4e6822f05ba044a12dc6cf0b61095e00088b30442028410e82571d260bbc117c0a100960004436826b045d09662cc884884af409c050421d814200ac00080eb191a1c9473d900306c2087440d422f91de23641d38c57045e34c211bc53b12f216c2111c5af0b5a212208fc015023d03be07680ee83d73a0c78f41c18bae3bd200ec01d19a506de0db88cb04b228720dbc27104b6229a0b4c2ef04dd050e1118225001e2ee2089c84d06250316442827104b622d2050c1eb000202840b482548143000412a81eb018a03ac76383490226085c050886d0381044e000825503d6031428c80991d8e03ac0db82f306c20dc4089886d04ae13ac1f29015028606043af814b194e1b9423a883c82873ce40b68390822700040f58255044203ac1b880c50a3222cc76382f306c2125c436853d165234dc08985b104d225e40a18bc1050108865e4827104b6216a0e0caf715e20882062c1eb018a0bcc000823710da09ec27482bd07ca2bbc0e0427b86020e2a11bc0eb03d6000412a80c50dee1ac42d785ad04f602641a582250d4a1ad4179836110da2ca408981c10aaa08dc018852284f70bec68840c581d60d5c000825505e607ac1b086fd0afa22cc13d886d057a095c18a80c5038215941c5cbc901da350218ac26b062a220a15ec1bb06c20af213dc1eb0dfa0bcc1b0853d1a6e21b40e587ef001a09ea050c80301410c4e460825914310c06138825b1375028610b853d0141) (q (ReplayFast.packedGroup 6 0x6940d1834f00621bd427683e5011a0e2481c88b90a36145428f858f0c0e062c31482531919067e1a780310dea2c2c276819f034a051c0a5816f07ca02341c490391172145439883f712860bcc2ac8f970189067e1a78031002a2c2c28184ed0302067c76886f516ce13ce35b88f90cee19d4468447180621bd427686dd16ce1ada0cfc00105e500c6238801509da2c2c29e819f07b21bd4279800b0a3e14744a086af00621282279c471002a13b4585853d039600441ec86b107a21f0c366840d08e20f64358834f002a13b4279847f84da2072238c01509da0f840c3401591da0f444768015011b1bd47548ead069a3bb200ac4710f3a3b1c00a88ed0dea2c2c276800b191a0d9c127847f0dca023435b86430b4511fe127808d194d11c600a86f509da11c47d68ebf0cea1ada238cec70dea2c2c33c847f08e2039a085c789071d00564768b0b0dea13b422a845711f60d3c0b688fd0d6e1b7445c8015011a042c453905c91fb0f4447648fb89da0f4435f48f99a2a1ada477c559153923b647784ed165223b2477c4ed02ee0f8479e48e988223bd414348e182c20292438c02d137912b628b85131ff10b8e09f84ac8143028436b40a5814a23f2148c791071d029643880a512e625c413c896d037609dc7ca8962814b25c4052896d04f221c2052c1bb0dfa3abc4b88871014a0b8c17a8968851f11047db421f851e0a4400c821e863b1bcc23d85ad06392366005894084af1b5412b48d78a66343436b472389a60fec54b85050db21c8a160c6e50582218a028c24300a1235634885a8919f194c41444f589ea061a461c46f036d23061d983a51805221617189e083b31d5c0ec84128b3b140c718810a8ad316742b447638ec608040fa8ba28fb7114422a83e48e5328042b28a028d5f1abc35288848b771264072432f8fb6200c652432d84da13f43da4225844a0cb4197447388e6268218fc31f0db216ec39444db89b6247245cc4dd194e1ada26dc4db10e920b6329882c916b15541d148b3992a347c2118d18915300445d845bd8b7a29c2417cd8d136232da35ac6b70d6a1afa340c6530af5188e289882e8b473d541c44569984207cc69241e98b4607a42b4432f93c60cbc4b6409181c60242259c6d90da2188a048c0910966304a25bc6851dda08a434084b689a3057426848418c1e21023d1c7a3040207d45d641178e42045a453c00b12523232442c5ad0479039e0058c8d06ce1b92055c01b01ce02aa40fc81f19a51d7e367875e90f717f4136486f93ae280c50280c713c921ae80e88fe9097107c6c447d592d6212c4674105806604123b1cbed03e6344a209c4130ec5039e54680e68b2306943ea4391890a0e42139c6f504e50966368825886870d0c41c42478b22091a25ac0910969042e24f810a8faf14d43eb401d8da600720b1c55102c50fde35583f690d31b5453c48298a6a20a23eac19918991b1624786c484b31b6c12c43c99d8a19e41e48ad088171f5428b840a90cf27e461a8a1290bf215c0b0815f184d0d06128865d03463bda196c341044a0cb44be4343866a0cb41a18a4281fb03f407d801a81c30a4c070829090b714f440c4857995635fc0ae8c52909f002c32e8c8c909b002c423c24d191920fe37a84d71479091e1238de6906b075c3e046e18da61b823abc5a11819137e5ef8bcf08422f5210dc75704350b3e16782cd0da6137a1b1c3bb05de0f2a0a6c58b06c639040a6836505821b3a2e4c2790b9111b6247860f021e400423647d5966a052c3ea4215842a01ca419c8a9138636da400c011156a147455c42399002092c0d182389063291c17f417382e605b440d4827805a127c08246118c22043461e481f86c60a3a207c11515ed0e1e22e8387081d16ce219899488d716cc23540d781ae061a40bc83301720e7a3d1cc1b03e6348a08ac7a300aa144c08a46cd89321b322fbc19d0a090c8e0b885f6848b08442bd41a1848a06841458322900f14cc14685728ffb1a743538836870f0e1c23247d983ea08045d94185893e061210ec4eb030d061637c821c81af041406b81848fab102c59a851d19490b0e71882c31c011e8e02a8801102e092a187c0371ead05fe0d1819d02fd06860d0830f05a91dde3ba810514b2036416a47738ee61b923bac00f1f811dce0f285bc8bbb29bc35d43198eee182c2ee8f44835306a418c80dc8ee326344c0827910f51db633c85da8ed7056c6444769893a0e7a3b2c5d70815104e4188764850f104c14347659bda107470147639c4e37ec2108e148b431dac5fa841d17fd104e20985a108661d8a2d0c4130b4237e2143c999050e37fc20a8e168973052c25c46e18db21b7c370823c8ec710746f4475f8aaa148a16fc2df05ba0bbc4ef40f181e21db46f283af1c051d7606082b88eaf1d5c153829b19451d5e66782991ac91d3e00889b68e83036481047339cfa3162258ca27143e28821cac47109610c8619083948e631a8432742df922a0b7c492472f93a632b44748cbc81d72a9c07590128e4b009c2d247038b06169237bc42117cd1ad633d83508bff0a7c1548ca08bef03ec0b5805300350fa62fb85ff0a450c8619083e9179d1ab663e8db685d714dc7da42db85b60baa2b4c56914210ac640982748137026c158455980aa1562351c3b717e51a0e82385228ab31f041ce903d0ab2) (ReplayFast.packedGroup 6 0x327c0bc8c9701a6337402d8b9b00460444681800104820644619807d2096030419d419180b62e6c0698cdd076a09ac680417980b62e6c0698cdd02c70ed4680812d8a72099a095ca6f1cbd0446772800b1f8a30cc088805b00022ba4103812b193e163469b88d70a9e08b42fe8ccf09ea238467e412b992e002c5cd8c330182000410c8241049a223a088c0d319ba016c0bc8b9a81a7067c01d819107b2340c1e68ce90b020e040cf83db186601fc7328b9b003e0f5c67e8aeb15ce04446738041034a06a40698cbd040e142c64b800101820ae455e83e70e261c543a587010dfe1c2c383887303ce01ac15a82b7095204ac3a24111833e39945cd83db1866007c1e68ce90a6e15442bb85730422081c65e8c97007e00040608abd0e2a058c3858cf9025a01aa069c3d91a060f3467485810702067c1ed8c3300fe39945cd801f07ae33f45758ae70082069465e81a9040e325c0de854b0002030418a8abd0b8a1704389874b0e021bfc3a1870710e6079c0888613056a129c25480d2835300ec75e819e834b00ec0d2819f833e016c5cd419f833e0f6c619419f9a02067c1ec8d02833f170c29380c1003e000418a83cd19d106460f78ebc82f30ed4680416b97363994680405b80e608141078cbd0002016c0bc892302d60cf416e89dc82d7002c64680491d25016e1078e651a0205ac65e80011246016c50841799cca34040b5c5c31e9e340a08cc49d0a4104161a8835706c208b207dce831a361f0206ac1870149022622b8103002a2a0a042ca411436231a02bc6590ade1774134405182320b32019cf3b05be00cc768838b1e721454042856b01123fcc0b5817100a2064410780d501f6295c00d81051f36014c24f805681f721b4042856b02f23ce428a8ff300a23b440c882df1e760e2c10780d500660a3c0b890130a26036407d8e571326013c0bbc1d9103903560b8817702d6404c04482df0066067c06c80d513260c7a0cfca570036100c7cd80530fee015a0c8cf390a2a02142b58ff300a23b4416f819101f6067c8214191810a15ac0448f390a2a3fcc028817102d60e2c76882df14e6085a07ec20f1dd102161b581771d923b4404280a784062132042cf3b10da3f141c58f390a2e0dac0bc817706063b4482180851f8e0b7c0b581711c62064435f8033051e029c07e8001103a20e418c8757076a104a053c0a706d5021616f816b02e238c40bb8033138a0abc7a28cf5059202140d4430385be28b20c8c36b02e205dc0b581911e720e2c7688f3b05be00cc181820f040a206c77486670cd6029c5398cf519d90c0e79d836b02f205dc0c88f39071621b401983230606199c3358fb7050e3ba404643039da2080c191836b1e7605e41c5886d00663edc1a7828708d20c0c36f824d04c50c8e1b580a703220e2c43682df00660c8c0cb419183220dae3a78ee08323121479c85170a260e2c768886d1e760b7c019817902d605c4053834f1f420f4c36986d1097a31240c8838705550d3e3fb866704060bec423430385fe0c0c1018776869b24ac769431b9306172443c43199af2357c14d8dbe85bf0d9c1b08c8c85ab115454342c7804e3d7a161c53b0ff9067e1189003033e38b2134c533100609a42b942c18dc61b5436f8474855f052418c831a84d319643238474819716340658228823f047c0654267840e305a12cc55104a714d47ef420d8a761fbc1578651046d05a60168e4682130834039402190da35a40108c51006a09ac6ba810917960e9c7988d6a821321b46b4802118a209ac1da8d74804321b46b4825904a6357401382671cca14e4084838b040e2f2c0e58ca91a12003c000800b018200841d9870d1ae21c5c04f8fcb00fe34ac6b68597044e19fc0b48c0684cf21b46b48d7504ce0ed45e542679aea21b46b48f970a260e9c0e78d6a84b3094c6ae825900020dcc4df837503361b4c16882de84b335941298d5d00020dac1518ca907162ca46ba8d770b8627d2129d0271796094c6ba82111d9a35a41d483b31ad6068c6b84253a04e2f2c1da886d1ad106961088ebc834714e410885510af1067e022800d0b2205c440d4175847a22d20b7c0f100aa051e3ec8d26810f14d4329844f010e1012075c6e50c9e3cba05cc04b1d2502ae01b828e815317fc1338cbc811b238c1ff8424810f1aa434f85cf0d050056436801480631afc35e86230a8229ba00ac087006213b435f801516ce061a02bc2ff00ae0c0a043c08d069e00c400a8b0b0dea13b4043849f093a195c35b84dd0bb611fa043c08d069e0d3401880151616140c37a84ed05fe0c0c1b280a90d6e02ac04383e4815712d430f40a9811a00c400a8b0b0a0613b405580a903020f940a3814b207102a61a782ff06ca0c0c1a680311616140c37a84ed010f05bc05480a7010d02ae046834f05fe0d94350834d0062005437a8b0b09da1b941608625058e189c250843f07d203ac1f285990152029c0ba80ab01723eea075c34f06060bfc00a8b0b0a0613b41e981810346229a043ca59033e2d9c8088f070d6e03ac043419f83ae0b0a043c2d5049a096400b8086811b0054585850309da067c046818108e20694129826b0961094e28187f4834b31242898ece811b0d3c0188b0b0dea13b40d2808d04ea094c32985710ade191c134425391f2002c398408d869e09d40b7814b028e))) (q (q (ReplayFast.packedGroup 6 0x1bf435b81831e0e19d40a98513204e03ac00c874f01661b3420683a104da000426d401985be13a437e86b70cea060c764834b037631bc00a83e511723bb425a801918921b3406f826d018a136a0a9c6fd09d202f443681cb1d9e003c0d240eb8d8206a205ec86d05be06ec63780891d921a84358834b064a121427480150dfa3ef47a981450a823b9c5b382f50406003400783e511063bb4075903902a61ec405e80c5016b029418080b481d70b7c37e800d11060bd42f182d7090a0054075824d0932031405280b5035603b4422825484bb204c0dd8c6f146e0bec32f81bb1f060054081849d04ba0fc440b8ecd10e90976000863e83ff21742b141fd85be0c9a0f8c1fd03e22e1a0fac50503ab138c2758102828f03dc069409f83de01cc0f7800105920ae401381ff05c6027c0fa81d51dca15a42e18703173a41747a981c5170e051c141830483ab027c0fa82c905c607fc15c802700021d8c0ea85690b863b5c5818795174e1f9c2d38691051d07560f78ee4813f0b8c0ff82b9059207bc172809f1dca3b7204fc763175e025400081ef1dae1e443cd874b0e3a027c0a38f251f5e2e5c78880110cde000c003825d04ee1c9414e850d178e07541598e38813f3b5c3ca87e70f361c743c8874b004e00040f782a912a61f7414f8b9704ee097c2868bc71d82027c28b80070c160acc0ea42e585c62ebc0ff82b9059207bc77285691dae1e4472a88f1177a41747a981c505061cd2171c1ef05c63d4c0a342e3840207cc16482b903fe03041718c95000207bc17282a90ec50b960138ee51a4a3b5c3cd871d1f962af46828d1d1dda0c342e342e383de4172147c3cf0f4507fe16481ef03fe07f410081f313720b8c64a80371e4a051c21684211a420a3c68f42e3871a03a421c842f1166051c0a28d2083ff0b240ff8baf03e226e41718b97087210bc2118147182a051460742e383de00dc7928147085a108460a828f181d07fe16481ef03fe07d44dc82e3170e00dc7928147085a10845d5828f17510b8e21c842f0846051c5d5814517510b260f782c9040207cc7668d18859307bc16481f51d9a2e92164c1ef1d9a2fea15cc2b903de0b247688b8085930ae40f781f51da22dca15cc1ef1da230e20a2c5d302890ade11d87dc8393080c25681c884cf0b7c299864d0c8215bc367896b04b5070635681b7836e0eb41d28be0836f36cc1d98be28347068c65f81c11996084c5c6800104ce33341ed83d718520f345438cc90182007c6618581036e2af40698713088e1c040f38cc48503111c06941c1834632fc0e083db185107060e08b8d04ce33342938001034632fc00f83cd03ba330a0e0c267199a170c2938001034632fc2a183cd1e020f6c1eb8cc3192630a42c08e9900fe07d42a487e30fca1c0438283c30ada263c57e83850382034a0d1c1a3171a0a0466583a7056d0a0614081a387520ecc1da8cc1198e332c2a88a23034614e4655812d19d615cc4df818f093a205a157c43301a5099e1ec8cbf04ce0aba15bc0b919810abe7a78b8c850339945c64267876a0ea41d98ccb1982331c2a885d1093a1b5a123c2df0bcd090e1038eb682f305e4349886a847b23c43ad8e550e361e643f18a4f071e131c2d44219a08e19a20f2c4ef0d7e1bcc35d867b05f6080c42741e38bd6228a0dfc57f037d07762e180c1062907660ec815f02ba31aa0ecc76b1ba1073623c84ff072210d470f41c18c5e331a0dbc581157a1c743f687d307ae33220d4c3570b6e04140d2c8b907c9032e1b280ca834314bc74c419f89860b8a0c1c6f509b905de24c872282e305c416f8c5e82ab145c0d0414d8a6a182208fc3670be9007636f801c822716240a640df872a0702065c6a70bc1028634e82e4811f1564390408b8116002c274808f07a20f240b5850307b2126405086f50b5e0d5435780cb1d9201540c18176811f0d542c685af0dc21bd42c9408b80161bd42d7816b06aa163404582271e5a19ec0f08503023d022e2d7816b06aa044c281808b0486023c33d8a6f15a2078c08f408f87b213a437a85af02d60d542c686bb0dca07840aa808f0b3a037a045c113102e028427486f50b5e16340458d55069619ec0f0815505fe085c7724113902e028437a85af02d60d542c68c3b0d3a1f543308ec901d6250c17f84530961032e37a85af06aa163411e8113036e19ec23b8503019506462dd8b3083070d542c687830bae148c0f2867b019638ec2394179835606b40d7886082ab05ac1aa858d014216bc2ef800b038d02861aa816b0b5e1bd40c1880b032213a400a858d02f21b7c36d8155048e21a453d854d1026023c1a880a10acd05e61aa86f50306202c2c688d702f2411a0c8c65f106e04c40bcc67b0cb905ae1aa816b033a34dc37a81790306202c20088530b5e20dc823831c83070d542c68f2d0f6e19ec82388d682f30f7469b83d107920f6437a85af02d6066c1a3817882ff1e0c10b417986aa163464685f51e9a00dc006800f00222b4433d888303ba117c39e416b98de34da0b1ce370a46077c149412190be215c62d815b196d044e2d78a6f047904460c183e302fd034e02d8cf901a633741d983b102d5016e0698cdd00b62e6c0888163192d04460698cdd00b62e6c1da8d010a7207340888ae90752339c2a885770ae615440058e5f0502044c0908ef28223) (ReplayFast.packedGroup 6 0x1fa417e8b0506e60a8458682a918f62c4a1b9c2b7048e0f3419e8a1715b50cf612382b700820244004833d167a0fcc3dd87cd115e0f5c5a0433d879a091e15b800901222c8412382b7164201040488043001213ec27c833d164e1a2c45787cf0fd20bf45808ea9030629a41fd8a62867b0adc1f44247964622c412342b78082002404884fb07821eb43e788af10da2c9c27184fb09ee135452f404180121044020833d056e0f245438b26856f0cf4048800906e60f0c1f383d701b60adc1f4c3cf16410ade20884fb0b020f0438087e31fba0adc58843e787860f9c21883d715ad0f9e1eb8b248787104429684fb087210b456f80db07ce0f3c59f8a9b0d1a0f0a1f3c23b07873f7458a437387ae0dcc013842d10462d2a1b9cb25082e2c8a19ec4fd06790d9e27d84f90a8d0cf67fe8041082200240488b270146009c4118b4d01b60fa401384fb07522ccc02983671681010620880090866107421b833d00822a1c591433d885210cc2088a87164901060488009097e02540208a8700862c7c02983e480831a2c27b8a8715ae036c19e84cd0f92001406d804106e50cf601b8e7e8083010427d84f9075e0dfc595854b025a2bca048c04301222cb47fe833c877f01fc27d84f710fe057a19ec04301222cb41e68b470a8601fc0218091165a002427d84f7077e1eb438487cf07e62d3c4628ae502be0f5c5b14091808602445ac83b116d20e9459c837907662a7a048c0090a62010c19e8b3907862d3c0298b47070210cc27e8b6280a711bc1cf80910a06014a1e1c043001214c4210838107e62d1c38483cf0f2e23cc5b1433d80860e9c5b483a91cca2a7a123c3cf164d05f61e7801f164213ec1b3407787a222ac590404387b20f9c00483d102fa0f0c1f08ab700ee2b5c1ee8b2711561eb43d487090f9e1e7c0218b23083a0fca021c44101b60fc458f83f707e22c7c593833d0086091a1fbc53316560ebc1b942478882036c20683f1163e148c33e85891daa091c0b48b2b075e2a3a021c4fb09f215141bf804100862a3c579807303be3bf219ec4f70a3e145c19e8a8f02d2055c26686870b610cf628b851f0a3a0ebc595833d12550fc67dc846f0a3a0e721f3c3c302fa0f44004853107ce0e04208842108660f740518b4d01b60fc45998fb908de14741d1840b10190fc61d483e9a0922a621f3c07707c22ca455243c382fa01dc1ec83e100120f741e1853107920e0456183e387622b241bac3b306e90f2621688be87872ca456b417d80ee0f445948ada80ef0f641e883e1001213dc03b817d164210e41e4417d80120f841e883d900ee05f429483c307d205f4294807707860f8a0afc4f7112d01de27d84f7156e2afc21c83dd1cf22b143c887970e021f3c04183bf077a132c55680770afe057c1148ab3061a0a84557417d87e20f9c55b8abf159214cc1ee8e79158a1e443cb87010f9e020c0be8aad0d0e3f421f3c3f109ee0f9c59083c987ba39e45a083c90f2d0fc621c83e9886e0f7459343e787c614c41c043e389ee0f7445588b7164d0f260ae8586878710e41c0439589ee2a5445e8a98870b01fc4558e730ef10e0645587a720a50dd67328a8086e7412454741a1893a1be45be417d89ee1322051c43308722b82004c00916de0f64597800100122dbc1ee83e107a22d945678b4900fe009c45587af0e3a028c0ae8b2901a5002627d817d1cca2a8c0048b2f07b60f345678b49003e0d9a004c00902fa39945518539076606845ad436780021d720d0c5510ae612741ce417d96da05f41ed8b2f0002170c1b381a1115905f65b6859b09f62b3c1b98aa3076e0ed45ad8b2f079a05f45438b4916a210443ed83c1114a034a1b9c0b90011068672681a0801313dc27c8b3b06e62db41d383ab165e2d6c1e68a8707b6113422a843d16921044567800916c90dce59d8373159e0f6c59783a91cca2a8a1b9cb3b09ee13e47328aa307520eb45978b5b150e0f5c1e68455087a10445b28b490013034c5a8815d00120dae3e484ca86cf0f4c5a440dd9f0e037216cccd1075633620cbc19705b20ec446042d985b20eb41d58bfa85b31a8c6f0424585ce0b6449841ff8caa09120edc1db03fd0a2e0f0831d0aae1e0c53b828b00e90d9606087f286c327cc505827911390d5600a810285bf03d4069421985be0862134c2df04d104ae16f812a85870b7c161405785be015a0b9c2df02e505d616f8174841b0b7c106408785be021a1a7c2df0d5d0cf616f88d8857f0b7c15f433b85be16f2193c2df10f50c8e16f875e863f0b7c3b2431d85be1dca18cc2df0e81053616f814c81bb0b7c06e431585be25fa12dc2df04b50c1616f84b286070b7c2c7422d85be08b2137c2df04dd0c0616f83f6803b0b7c00e42e585be220a171c2df0ca1071e16f81c685930b7c4a042b985be3122029c2df00a50abe16f8554853b0b7c431428f85be1b3a12fc2df0b55097616f902084ab0b7c41b41a985be173a0d2c2df1035054e16f865a825f0b7c538410585be1b92075c653087e20a206fc12f07f612ea00cc0191025031621a82ae817b17b406940b5924a159449140b388a63caa00cc25d048a002c16f886d1d920d2c0dd8c6f002a00642d685af020a1abc42482df0dfa1a9441e834b090a00548138b29201a197400080b4803321b405e8ec9069606ec63784e9002a)) (q (ReplayFast.packedGroup 6 0xa422d802300ee2d8c5708b17004a056c11d80a280ef0024014845b004622ac3d687cf00ee2b940158ad480ef008c01480439ffa0efa014c0771656010c01180290e122c9c7328a8f0012042458f83ad164a05f441641099de604060068ee680531c643d087ad11562c840148b010202015458f80090a6a042441d8a8e8213154c00483ad164a081c20c41018b2e024c00080090a6a2c9c5798367163e3bcc1bc8551001a005c5478f050712030424087f30fae040456b40298f5a22ac590875902122bcc4788028821301f438c800102121de454740778086008c0858161165a05d43d6807682eb2c9c384817d164a0edc0ba8a8e82fb002422b843f15ae05a4591417588222c9c00483d116420efc56b802d11c9037e36880de82c3042c2088043164e008c00484f709f2058438487cf0996055c0ae8ad70896115c5918b2507ea0edc0648c1d151d05860118043164e00242a08f97151e0edc3a883af163e0154579803f0a9207ec3a6801f0fc21c6438785270012178c0c686c70002170c060856d0fe60fb4035410b82ea2c840b08b2d0216010c01185c302fa2a3c1d780c104022c7c02a805315e600fc2a4827f09062c0411f822a82fb3ef4004417580863a7c0b0c02302c22a3c1e88b2102e300041c241618216010c593802302c22c7c03b87a90f3e0d9c5798ffb001105860258161164611bc1cf416180ee1eb4384816102d3107c445410b80122c941db8a8f12b62c941d58b1f076e2a3c0118b0f0c6a042c3e487cb0e021c1403b8b2d0a4e01540e78af30a8a07e4550410b964a0edc54783ab163e042c0218b2700460024596802b1622073c0b486a10d560aba0b4c0090662073a085cb25076e2a3c1d58b1f0012012c3d9810b1006073a0b0cf7315ad042e29d86a70b5a1a740ba40438086008c27d817d151e0f3c59083c10b021c043f18e65095e2caa051c8ab1ce62bb2021c3dd165900ae27b81610d221332014c3d11659008e0048023154a00a422d8ab680530f8c561800900462a9422b8029119e2b241d3802b1502008c5528abb00963dca015cac30012008c55284570052233c1da8ac88053008c552800908ae0d52011c00909f613dc011841100562adc01480a3159a0f4455f8043158610fc560888b0f761c243d58797077a14241c740438056010c55b40a380562adc0148023082200243c787910f72222c560843f1586010e1d88ac900560dd455b402b8046104400484471582222c3dd87ab079a2afc45683d91599008e0048023158a00ac0218ac9119e194c34382c3159a028c27b8435005214bc3c6404380862aec08583a7156d042e0048fb3075e2a02021c04315020ed4051ca87156d010e0158023158a00247d98ab7086a30243c887b911162b04020c46f163900ae561802b156e0f0c7328ac300562adc1d98a80805700247d9853f15020eb455d8e49001a0edc7798ac88047008c1eb8ab68047008c21784fd1585008e1eb8ab700520f3c55f83dd056e2b32004c041004600ac00483d715890026020802b01462a940218acd0046002421b8877079a2afa051c02b0082028c5608043159a008c00483d711622b12051c02308922a1c011402b87b6008e0208009048e008c0158ab7164e10dc0198ad68057008c1238041001210cc05180331589008e12381690056008c17e817100860f4c0858b63056e2d02085c0090a620e3c3cb87cf0f221c0402184f7021613245a3868f01062c6c8048b0882e3091c0b4802b00460bf4021800909ee05c414883b307521c043dc83f307a60cf473c8b4716c61e5c04187cf1612132c0ab856a852305a40158023001214c4148417180860024570810b15c905a612380410086002455b8b2d02e22c9a015c2470082010c004802b156e2cb4593816902e321dc1e98b2082d300ac5478247164e010455b8009085210dc20e8b2515ae05a4591402b848e00241e2802b0866108405183c915322d340b4cf7302d2011c022817080570f14123802b06e600cc57043738086091c5b18029056e0dca015c3c5008600241f3802902162a7c02180090052042c1f48b6902122bec0158f3116720d9c00289ca87d300ac00480290216010c1d38f3116710f9e1e2804300120fc41f483e700662b7c57288af11621f2456e8701074e22b456c805315b50fa61f483c487ef399454243f187620f9c1f4ce6500662a121f3c03315c50f1600482470082010c5668ac5150210cc45888af05fa1f2401480051e022aa41b383c515760ec41bc8ac887870ec4564437387a62d02085c53102150cf60048531071e1e5c3e782b7115e2d345a08b3300a62d4a17ec0090a6201040218acd158a042e08588ae856f3e0445642478082010c00483df079e2b3455b8abf0b0222b43d687010e121e443f18e79154a0adc1f98ac1088a091a15bc04100862b34004841108422b04123c0db1fba2acc00087dc8123036c7ee4041801202442968041048e009c411838f07021e5c3e788af056e2cf41e78b4c856f00240488041048e009c296838f0f2e1f3c4578791000a0adc17e83cf16a60ec45af8e6507662a6217ec053079e2ccc1d383a906ce2d7c54c810915e90ade013852d071e1e5c3e788af07022d0415b84fd167d0ade296838107622d1473283b31529091e020809100120adc123833d079a0f5c5a088af0f9e) (ReplayFast.packedGroup 6 0x121415882f7133604fc4ce89070df606ec7648505064a12fc0ba89a7028239643bf873f1eee2e4c052417589b231cc1ab413f84ea05bc0b08001090a0ac448386fb00c6002c51a80a5035603b40dd8ec90a0a0d2c4d686e9027e269c74284d30c8a268c08185ef01a504fe4d6813f0cda0aec27189a282df05bc031817504ee09d400083990032078a0b7cf5302ea15ec0398ecd02dd05d600089ab02ea26b4039817d134617a4302857b03d21d84611417d8002241c0ba89ad00c626ac376827510260b5c37e8881036205fc0be80a482ff241c44081b11356062c0f487610ff226920bec5eb01da03bc40489a70d2a26920bac01904e905ce51a80a480c700044d4800104ea002c0b08063142205cc1a583491426029417685eb0dce0ac41b8892301de03b40d58a0b10123a144b38a0682e73b2413a406384ea00040b980a5002a05845088a130dce0ac416b889f02ea248c03181b10d8a281c5088a130dce1bf40c58a0103d20bc20bac0150002284c0b083d482e709d40ab81719d9200641ab416983e22e2c0f98c9082c3204c0f782f710a6118c04f40fb8f82077c07d4107806e214400a810682bf00041b24115822a1ecc0bf415b836a2a42084c5d510a104061fc871315d903ae0168f7302e603fa06fc3cd1b1502ee2e48670816702ec35586a10166002c2c240bb8166150443686ab00161a840f085d50c0e01dc06f80bb0d661ac41bd830d051208bc79c83c681bf02ec35586a10e42040417240bb8d623b9c008800f001a1acc5b3886d07ca02cc35586a10a823e5c7a985030176194c12a40bb9c9e175434c86ab0d42007403b8303051629dc10b80bb057d02ce2ea829300223b9a041c90505d223fa002c00518cd0206002874680ef1aac350810480a71bcc2794043881222a42034041872211e40e680c519e500ae0008778805314d40d48522801307ac2074005800a2d9c00440238a6a2092002c041079e001480a808309f6008c01480811492236c13c8a608053001403b4023800a405427d84f7016500160418041004600a427b80df000a00ac0ae84cb0f921f3c3dc879702d23b5c1e880411672014c5a7402b808600a40048ad901d62a141da825915c5001601180290082010c004802b000a2b8c1e88ae51dae056c3c84005804600a427d84f709f2057426587c90fa21f3c002871d0f2e414c283837f000e000479940df81060104014802301be03ac59983a716be057c00283d10f223b5c5b140eb8a0200240259033163a3a743b482e50352126446486790c01037e54c802901be0ed45af40df80122a642a080290ca615cc2a883a91665020e014808301d610d42118b53169a042459980df00562d7a06fc02901d610d40418b5308462d3400485d301bd057e00483a906ce2a647878af481d7020c021802915c22b7c20d8add02122b6401580eb15c5056e00283a906ce2a147878ad28213014c02040eb8012010c0148ae108362b742e9808315be037e20885350b99020e02180df00510106021802902b6010404180df885e109c57040838046056c06f88ab0f5a1f3c02080430052057c1d9808307ed037e020848502b6010c014802309ee2d0456d80df02ba132c3e7879718120ecc5a280839cca0e52020c15b0086008c014800909ee01045a08adb167e057421a810909961f3c3cb8c091dae2d145a38653058603aa020c15b0086008c0148027001222ac3d687cf02c2010415b808302be194c161880682bf00a401183810a56010c5af815f15c501060ad8043005210440b88ae108362b740ba8ae3076a2a141d3804115b105d60ad8029071a05d400441718822056c014838d001210d42118b4d02e22d7c0bac8cf0ca60b0c1f2417182b600a41da8a99074e01045994161808600a40118b5315be10d40af415b89aa056c27d84f71199056e0ad816081bf010c01480df15b5058627d84f709d626220adc0090d9613ec27b8193031a1b1c0ad86b3057629b20adc41109fa010c014800902b62b7c20a8add0ba610341d883a5002e2b8c7798ad882b700a4011815b085e2c52085c53b0d4e16b4157852281bf10bc59f40438012010c22c845701be020403b40df808613ec27b800908b2115c80a80b28087075406f8029071a002427d84f709f20f9408586b1008618f4081860509723e8424e8a64821713ec27b810b14d6237c13c8ec91499042e7ac810281bf037c0818009079e037c00a89210eea0e24240885081bf0f3c004845700ee13ec27b9015010202ce5358a4d04f2237a040c1770da6037a03bd01509f613e453388dd04f2292a021c44b0ba60202015c3a70053008c014802b0012116c1eb83cd07b2010c03b8fb315fa104408480b30107020c572410989ee2d0456d8899167902ce45585810e02028e3f184ae80ef002422d8077150a0edc6368ade80ef00241eb8ffd00ee00ec0598b3f077e2d4a041cb63077e2d1a021c00908b62d7c5718043168901de004845b076e2a141e68394805700a41e68029004600ac03b800908b62b6c1eb8b4102ba000427b8213152a030400187190f9e3ff426540778012116c03b817104262a1203bc00909f60f5c5438411088e0efc5a6888b0f761eac1e0808316c630ec583402b80520f5c1ec80090052116c011807715b62d045a38b1300561f243dc8169150e111c59e40778012)))) (q (q (ReplayFast.packedGroup 6 0x28120b9c0330345053e1a9801506a10506221897a82732414173898482471b640e1831905a103d645189271426221450a40ef8de611ec08240c98ade053202dc6b506b1013e30e8a7e807300e401080010d0e016c02780c910263b2416b82f501de277c450810d1e521cac39687bf0ece048c504849901d203d2091c615159627f207ac3250c0a280c03180f5069240644f440ef8192204c01082f505ae1bf4027805b00021b9c2f580ef03620194362861113b212644eb82f10aca2772077c0011122031c067817311250326027805b00720004179814f0dce17ac07780c9093204e2077c14f0bd61b9c000803905e6016c307846d06b60e4c4f640c9940e27c42b28726809f00e402d8141029e03bc373800105e60274010800b0d0e05ec11b828d02fa013c4fa8565024623d45aa8e210ff61a2434885c10102373430780c913e1013e01c868700b605040bd828d029e17ac00082f3013a0bfc01081b306722a44393860f0aca281c390804f114d05ee0a785eb00720004179809d0042002c0bd81b306722a443938dcf0c1e159450380c9819232320bdc9f50aca388c10a8b9f183104e60bd89ef13ea03d42b28b9f027105ee01c800106723e24393878709561ca20a7c039065503be00086870bd603bc30284eb00c718fc03140ef8dce12fc27384d3014a03bc24489f28283016c01c802100021a1c4098ec90dfa405417a81410bd6053c75384d3014a03bc06789da829f18140bd80d30a4a18fc1a4886e82833b24192881300420bd416b90150dfa016c01c80010d0e277c4508f290e5a1cec0a0860501d2280c0bd82de82833a9c26980a514a2283202dc039000212142488497141e0caa01cc6f902ee3e9401085190d0e2e4c2758141191a207440b85ef01ea06fc02d88710072307c1998e09075e0bac71340398016016c18f8fcf0042146440e8001098206ac1e68039029e0d820dfc00b035221420d5c0210016000402d831f10e2168407880650ae215bc12f867d113905de00080a501da0d1401086870afa1be41ac81a30206127c0d580ed068a2254173833f0dd61e2c39f8a51113a05dc44d848d16c106ae08185b7184a1a1c1ac8001014a002c0328f691ee60dbc2718c8d03ea2fac0ce84c504a2093c1b08055096e285c0db40c985fe075c73b88e718f6093205bc02100160bfc45381d711ce189c05b824d020a1654064419380022464491418d800227c44158a0683171bbc37689f482ff000443341238bd6048a074c59f191d035607484bf02ba03520bec5350ae5041e06d85d3020d05d629c882482df18fc081801a827f040c31f82f30035037e15282a301a5027604e8bd70cd63e5a04ec09d0cd63b3a04ec00101be369409f8da718b2007c02c873302de19ac1ee83d11b4636740be807f014a027400a87131fa22be472a8d33127a06fa09fcc5900b21ccc4368d8b01be369409f83a91a66002c6ca85510cd615cc18a81a10ba1046e08d8f04827f007c06f8da51f961c4c72a812d11e2342a06fc1751b4e149c00083b501be362c6ce83db027e31620bac59b02ea3a820bec15d1652006a06fc3b501bd05d61ec8da682e320bc4d8884a82df081c158416990aa24fc13c8234828312745c941379ace040c0d1413392ba019447b40bd84c60eec61880bc81c7038c702410b820a0c4412e4101802e3bd2062c3050d4e06a40854071908224dc30a8956804b00940ae81008037031400d83d71959006e062801b07ba32ea00dc0c500360f7c613401b8b3604dc038813300362e2a038c13719720ed45c58071074e32ba09bce65171604ce06284bf076604da064c317045103160628c27196e0004064813319760f34658807f0b0205041098a8717161de4389871d0e021fb40f387d3050232ca0a0c3cd196232ec0008cb90282149c5c5813f803e0772099c3d9019332b40648f4f17160ed465c812d018a309c00080c91e9e2e2c1e88cb100fe1de4389874b1caa04fa064ccad018a309c0998cb901922e2c0608b8b0a7232ec6568cb707520ecc6578cb50aa2094c2e880d30e5e15dc2b9849b0d16014c47540c9819204ce0628c270ac20ed45c5801b00e503161f0816907b632b465b8cbb00020f4c658816f018a1604656852f1cb623543458cab0266034a062c7eb0f3239945c586330f1e0ea40628259195d05be65c83b517160e9c3ef8cae82d30f6c6568cb502d232e473283b3171505a61ed8cad076232d209fcc9102d200fc09f8c9902c3022c69b40c99cca32e200dc141195a009c65d8cb9040a00bc00085c307620e9c65a8caf00961ecc0b083cf039e32dc1cf88c308ce32cc20d8e7b1dae169400d87910a1e03248054161828232b465c83b1196a02544f54141997232ec29383cd07ae32c465b858100e607bc54382051922170c25785490fc61f94380870503ce15b46598afd087a034c3178cb4827f000459b8241177d04ce329825306020a32031c10301a50086000800b04ea018c0b786fb02c2241c09f81bb10263b2475882d7064a266c0868021146a0d2c0528ee5135a06ac07681330e5a1cec52889a71d0a192c32485050d72134c0bd402184ea05bc0b0800103763ac44cd8ec9064a204c16b89070df6002c4ce829d050a050400a8fa5135a268c07a85ef061200844d38657145505060b88274827f09d40b781610002) (q (ReplayFast.packedGroup 6 0x2fa075ce7b0a2103a63f7904e81cf14cc2b786470675038e02a84b081c316044e08abc81b71bc40c589f681a30aac04e40cd8a9e153411688028197002c66d8c8c810b04dc04240a78be2243417389b281071bcc053402981060bbc09c40178a6a194c2808255002e1a04098892b0efa094c791867b03b500960b8801a802f323432980190699001e0128029000e2d9c5bb83dd17ba0c8429a85510ae62f3c0968ba1019640cc3a4801709aa0502065c027029a0c542088bb50f1e1d544784007800e2f74043c13d0041001e0128b670b36001a014c02516ce194c129877d0af614742a6813d010e001c5ee402587ae0f345ec8bd318da0092003c00707c9009604e845b07b6006c5bb842b08b6006c543844717aa0004012400796ee0f345e7852f0a6a0f3c5ec80cb0b2e024c06d90530f221ee400385531e0a174c2ea8bd51786034425190390051001e1e68bcf0a5e2ddc1e78bd901b6414c3cd871d00020334163800700062e841e68bcf0a5e0f3c5ec80db20a61e543f387910e96032c29a80e102360c82070c0010ca6094c2bd854503de074413285a70d0e0d3206dc41b086a2f54083801a819b2ddc0ae8f3b0035032e00083d316ee009c2978bb50b0604b411e8ba0804b0334012404191d20a1c06d8040815f204c17d8020814f0af433289b501de3c1a04ccec51daa0d4202fc05f0132006405385fb01960bfa053c0990b5a006437a805f060a14ec0c480e68133083402fc3d907c2038402f81ab00322ca404c8ee505f604ec0dd84eb0302038c196409981c2017c4718019000205ea02fc0eb015e13a405380e106aa03a4196805f10a6157c0788875087210dc4cb809881d7083c772409981e2026443a40e981c2207202fc10108de017c17f40af9006029c17f80af02a62e4c45d8359007a0e7441940af814e0bfc37c864b03c5029e0708ee505f2029c08e80eb015e044c4018269022204ec0748fcf1ee618c2074c1b901d104ee0008062822702bc77286f50b5e13a42ee86bb03be19ec42740af81d6029c08e86271dca038408986f5002a16bc2d684e90d4a06c41a883d10a063b14057813b03ae0c7209dc6271dca0be4418815503220c8c54e4113814e04741a98359037213ac1248f86822300f41a181b90d363e1c019811081d7029c0708e770162204407284d507a23b12053c0e11dca0be4250820f02d6029a070c0eb01c2052c2808499093e04ec29e88031dca16c412d81130c520b1417a884e82972ca42dc40eb8aea04ec24f805e81c3138c77280e1093214f42dc901501d60d642d6813b11a20612075cb93037200540b682ff10060ae439040e187a2138c070853d202a0e1c762832f02960d42070c3e11dca140424f813b01d6038417a81e081d7127c09d8803073a3b940758001039e07340ad40e186b206e4070413b9dca04ec107808a827716bc436801902ca139400a82ff06a2088c1e88ec51dca080c0aa813a82cb139441f82730cea21b42d7813b9652072c00881c2825f19dc33a88d11a29047e0dd8eae80d3047c034806710c9047e4438065121900a6014864d02f903a61f083dd14720602070c4f1030211f413e405f80be14f401082f9068e047c074819701c216b4005826e81c315d43f785b1025e03847208343106504be1188220823f14f401081530ade1924005812e80bf214c01082f90a7a017c1ee80e90276047c28d899f0741047e29e85b10ef609ba074c58d1fa22d5c08f822680bf157402f840f0b1a0b22031c0e900c5054e57c82c10b16054c3be415b90a603c209ec535027a0d34320864d04b504f613382c28237154408d413b849a092c36a85f6821b1ed40464005821a001205dc31b017621f209bce33143a09844654129819a12941fc836a81d708c407541278b86004e0008012820b04a40934101873a0e7c28e810081ef154436b40bf8392003440040138042004c05f80f705ea0414503816f0dea02dc64641058042004c07b82f513ea248c0d980bf1422183c247810481ef204c07b8c8c820b04f438f81e681ef02fc5088013004220d4503848b0042004c0eb800b04a2069c166881313ea227c0da8f650db218347b18edb017e2844174871f142600540ea8b4302b6178c1ae40bf8042004c17c861d0afa002c7b28c8c8027008409d816f002a004c76489f5017e248c0ea81370bf6079205fc0131d920bfc09d401382de005405289dd0042004c4fa857d0696248c50889e7017e227a009c32502de005405286f502760b5c0058369035e0d4433d8105002612fc27284d71402282c07b81650e721cec3e3878506da0c2c3618a11033e186c503401382de0da409d82ff00161bd408282e3038e186430b8843139214f40ce8013191905be5098039124504ee49181e9102627d44ee82e102de204c4fa82e10276281c24c809d092e28440d085fb02ee284a09dc81313ea0b84246809d093e28444fa82e1113e04ec4fd41e99246005401c8a1283cf029400a8a12815302a410d41e38a7a096a0f0c8030aea14f4314825a83bb0ca403941d5866e0cd405241cf82fe0bd407a41cd8bd600e449240d5812a035206fc619043102a606f80a88123111404841078896041a02bc53300ad070e366846482ab14740aa41bf8de623e20d8c5af069d044e2c681128217207c165810a835700642ba417b8072) (ReplayFast.packedGroup 6 0x5c002853d1dca09a402b814f01ce022c11c40258012191c00b82db00562ca41348057064e1db404c804280130024299802f0066017c1c580a9019a204c36b814f07ba0c4c4e4819900e90026002886d00be0ac4019802502d600240cb402f808200bc35880150066017c4368fbd1ea604f42d68037044a05440cb8115018900de0178f53027a3ef43588044805f14ec017860312560f6430280f3051a0e740028196805f021c29d805f1dbe25dc37c8b9301be06a42f28a8b1fea00dc158803d07b2001401781c0808b21b41564037849e06747c14033808a00dc02f8639008e19cc0194047808a011c2ea8032808f1bd402f8005008a00dc29e82b11e9a13a400680110a0a0a540cd801d00be0a3c4b7816305a5011629e8819008a0054740805f102617542ec8fa710da2ca42308001027d01162ba885a8083017c4094033868e017c01b863907b20f441ee808f190611741438032806f017c01b861d010e3e9a01bc347006d00fe1558103021a027201bc0f7022e15ec09e892b00be0f641e883dd0082320c22e8033811a0342017c05f004a2bdc02f802501f63c7a012c005042d008e08181690035007e66f82d9074a0ec46714005805e01bc002800b00910016813802f00de012c0238e7b1e02001400f804f0a42204c1e5818f07d6123404e401f800a409c40983fd06c60272002d0271026409c017806f008e08c478083cb000a005460e80bb01da006c0c789cd06c50016813807307961214017806f0096011c1188e7b1e0211ac27e8503034a00140c78487003e0eec24f882702322a1c0128262803f031c0678085029202ea002c3cb008a011c01780590f8201444e681dd032a0fac1b183bb0c1a037408786e70bd605e461e400380062f8401983d917dd000e1c680231452015401180031746152401f8b7900d6017c5f780051dae1e4c382801f0a56027c550400580d601e45f480050346022405586f717e100160358439000a2fc200fc07b007e01b403f801f006e040c28180d6803f01fc5f5806d007e2de4035805f17de3b5c3cb87cf0c56068c0c38f0d003e2fc4302868709a101fe01f8b7900d6017c5f78ed70f2a1f9c0118003079e2f942c084ae80db00fc5bc806b00be2fbc76b879900fe1144227843b03462fc45f385cb00d6017c5f78023000614ac1be82a1178a02fc5d181bd0a921cdc2c0806c80ff00fc5bc806b00be2fbc76b87970f9e2fac03f80ab028a068c5f8868b09a101fe5f5803f16f201ac02f8bef1dae1e543f3802300062f9c03f8bf10002170c24a407f97d600fc5bc806b00be2fbc76b82d70046000c2f1845703463c3407c87950fce1e6c38e87910f7200042e184af0fe6169c28780c30dce1b141cd407b80460e341564079882a10bc2168be70346041c5f8406d879e2f92035cbcd00da068c03c806b00da068c0008bcd05322f1408480150c7d01ae01f8b79000201b40d180d517d6008c1c6806b089e0ab2036c06d006e3ce428b8fc701b200fc34d80fe80db3cec5f88bcd05362f1201fc3e117de00ce01181270005008e01f8211179a008c00b8bf1020201b4011817517c600fc495801717e208445e68207174607bc16a803317c22de403d87070ea61e6447984fd17d501ee15982b50c162f12011c38b007e08445e681a3004601e61538bf080472fa4036802310da06da036c03f04223b24036838b020a064a036c03f1d9208445e68207002e191c5f88101006e0b545f0849f09fa3f3c3b487770b6600aa01fc821034615ec01f80170cbe01ae5f882a7179900fe76685390aee15440e0402d8072064a015c24511c60b74518401f8b36178c34586bf13210016211842f17ce05145f44003803e360481380031ba221b427e82ac8007007c6c0886d00fe068c001806d145d000e00f8d8100be375401680931bae1a2c25f86bf1a26000c04f8073111a03045f6400390da36ec01680931bae23cc3ca87e70f361c7438887910e9601fc00f8d8100be37540138b1903de083c5f680010056030401f87d300f601e4001806b0a1a05641d9800503a5024e03f81a3003e3604436808912b60ab203fc07f1bae007c6c0805f1baa00b44368dbb086a3b5c3cd871d12b6057c5f6407f803e360402f8dd5005a21b46dd8435012a12fc1f281d909c2350c2cb80930d16133c2518388805b01fc635401f90da00b4156801f03460a9c7de8dd6805b13f46e8802d10da36ec00f81a3086a01fc0ec818718d60a9c6eb80b901f2372c21f89008173007c0d182a71bae1504016859b00fe21b427e83e51b7631ac6e8843503b213846a185970532358416b812517da00bc780823101d638e203fc86d01e236ea016c86d005a373418380b9106500b616b8dd507ba007c0d183e103b2061c4368dbb1ba210d463583d11b920ddc09487711b9610fc0808dd6803f0b5c016802100fe37545f6803318d6007c10b80010182032c6e880e11b920f3451740e1806631ac2c08abd01c21c746e587ed020e1f4c6eb40cb81960f5c6dd40cb871a28ba03fc02d17da032c0198c6b07b236ec1e88dc900fe00ac38e879b11e63cec6eb402d805a3dea065c3dd1ba100b6039802d1e0203f40654101854e068a078c3e11baa14bc5b38dd702023a2c078410180020f7c1e983e11ba237247f28dd481e339e40b940258e5e3f9c01240bf8406))) (q (q (ReplayFast.packedGroup 5 0x2cc167401d8032006c012808d000a014c053401b804a005400c802280070074015800300361bd40128015023e05a2001c0030dea047c00289428007009437a80030336047428284a1000a06fc2ad90110a7204aa00ec6f5002a204c35a400380520b4405986f50d6e0074012818301ca00bc00c807310da0b44059826d00d2029c001402f80520b4405980250306039400a805310da006447784a1007d00a67838541005100ae012835480533c1c30e86210c0e009601480050dea00540008013014a00640bc832b0326323406d82f3092e15940768025005602dc0c6402d8d6e1db4136402b813a006c00a8e67020600a600a84ef0dea006400886b4804f1bd40184007805a05fa001c00310da2f3a001c00300222f72001c003071a0e2c071802880070e340018021040e038a001c00317be001c0144003803600bc001802b004e0a845e1830d043e050c14181c51cc6053a017c2a9003500ae015826b005100ae121812717b500a610b8020804f2ddc5da858300522f7c0038bdb004e412c72a80a2804f2f3c5bb8bb50466009c297802b0e261f8c7e582651d2d00ae5da8b771caa00a45ef800701c623c45d0402996ee2ed45e78fed17b200bc00d8029176a2f3c5bb807d0b0608cc0158ed6805f2ddc5da807d0b0608cc5e784391cf200ae39289550f223954132904a8053178c20884df061e02445e1829f0005005e373866d098a1a5c40a880f0ffe02042df8636801f001437984e901de1ada006c005001a017c27486be801b008400286f3025e0d72002c5fb09d2001400b802f001a095c0648020801b001400685f30bf2190403b8a771919003600281ff102500162fc81cb000a003401d800f0c32186c32183a3032d003e007800b00ed003e00884e900761bcc35e800f006a028200ec6d10039001e0ff8006804b123c056401d8db6048a008c02b0a7a3e5c772886d0052002402f83d10002204c28184fd0a020bcc7c1849d02c20044323856f004a09a41478f63067500467a680110a7a3e5c772805f003a09ec0f186630baa07f2015c0411e9a004401480090a0200ac0a7830d0016042c426402b9f8a017c00484fd1652061c0908001014900a602f88130056002428183d900523e0c00480051f8a14f47a68b2902c2003401b8769006705a443a402980560f640028fc50a7a017c7a68b29001a058401b8033009a0bcc3168029073e026a01bc01501d20872019c05f0002002409f8499073e12c2015c0090a020f7402f80170056127c36b80cd165202a2015c05f102600ac09686d7019a14f40988009002e2ca41348341017900ae0048647051e002402f8813025a) (ReplayFast.packedGroup 4 0x4007401785ae00564098006802302bc003400f89d6138c00640078006001a006c60500c5002e0018927001209940c980211d9214644898e630692249413889148013000442c400582ae000c05780050c0a040c004806511c607b40a3400982ae001408180af0006181410480d300ca234c471400580ca138c05780050266405424c848512ae25243f88f75004100162718005202a126424280af00ca008416b81ef05ea01c43de88050f8a1e9402e8061001224d449789330b6a04d2004c7bd0ff61dbc40287c50bd60d1406381f70012000448f400986be1b9c0d68b7f1e163e7478983ef070622241cb893b0d0a09942498945012e005c0b34005a02a1264242800300ca019c4af891112b20bd449c87f11295000e27480110006003401280268007000c00286a5004a002c00781b109410016004800380420054002800304163fdc02a886d032d00564368019002a000c0128103000a3fdc36480550065001600d80050dea005400c805a8037000c01286f5002a006400d801d1061006e001801905fe1bd400a801b0162007605986b4803700540128355003221b437a8505033a05a4646881704a2007c14b90108007009400a8103003a21b401286f500060014041849d0059000e00c801b128600744368003004a1bd43e084a1005a)) (q (ReplayFast.packedGroup 1 0xc0088015000e000417a8019090a073401c80b50016249431d80a5001a201424c800512361e041dc891e80330044000800301e9003e80a80030022) (ReplayFast.packedGroup 0 0xc0008005114600e400440058042001c0078013002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25613 : (runProg 6 (evenMask 217) (s25613,get4 s25613 0) p25613).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h36 h76 h82 h86 h88 h90 h100 h102 h104 h112
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u112 (R u104 (R u102 Z2058 102) 104) 112)
  have u120 := (R u112 (R u104 (R u102 Z2070 102) 104) 112)
  have u72 := (R u112 (R u104 (R u102 Z2071 102) 104) 112)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s25613 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3861,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z989 24),(R (R Z5400 u86 86) u120 120),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2115,Z6851,Z2115,Z2115⟩,⟨Z3012,Z7766,Z3012,Z3012⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z4768 u72 72) u86 86),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u24 Z1207 24),Z5955,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R Z2240 u111 111),Z7008,(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R u127 Z3164 127)⟩,⟨⟨(R Z507 u76 76),(R Z4914 u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R (R Z1444 u76 76) u90 90),Z6311,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u112 (R u104 Z2497 104) 112),Z7171,(R u112 (R u104 Z2497 104) 112),(R u112 (R u104 Z2497 104) 112)⟩,Z3318⟩,⟨⟨Z719,Z5141,Z719,Z719⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6728,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2706 49),Z7640,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3883,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1064,Z5458,Z1064,Z1064⟩,⟨Z2144,Z6881,Z2144,Z2144⟩,⟨(R u127 Z3057 127),Z7846,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z271 u38 38),(R (R Z4797 u72 72) u86 86),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u26 Z1298 26),Z6026,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R (R Z2292 u76 76) u100 100),Z7095,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3210⟩,⟨⟨Z567,(R (R Z4947 u76 76) u86 86),Z567,Z567⟩,⟨Z1497,Z6539,Z1497,Z1497⟩,⟨(R u113 Z2537 113),Z7389,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3394⟩,⟨⟨(R u79 Z747 79),(R (R Z5200 u86 86) u103 103),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6767,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2768,Z7677,Z2768,Z2768⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4303 u86 86) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1130 24),(R Z5660 u120 120),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2166,Z6936,Z2166,Z2166⟩,Z3099⟩,⟨⟨(R u24 Z365 24),(R (R Z4835 u72 72) u120 120),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1371,Z6079,Z1371,Z1371⟩,⟨Z2354,Z7119,Z2354,Z2354⟩,Z3229⟩,⟨⟨(R u15 Z634 15),(R (R Z5009 u76 76) u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u26 Z1517 26),Z6615,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z7440,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3458⟩,⟨⟨(R u82 Z906 82),(R Z5311 u120 120),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R Z1894 u38 38),Z6792,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u24 Z2863 24),Z7700,(R u24 Z2863 24),(R u24 Z2863 24)⟩,Z3718⟩⟩,⟨⟨⟨(R u36 Z154 36),(R (R Z4740 u72 72) u76 76),(R u36 Z154 36),(R u36 Z154 36)⟩,⟨(R u24 Z1190 24),(R (R Z5820 u103 103) u120 120),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2186,Z6981,Z2186,Z2186⟩,Z3118⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4880 u72 72) u103 103) u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1400,Z6155,Z1400,Z1400⟩,⟨Z2384,Z7141,Z2384,Z2384⟩,(R u127 Z3259 127)⟩,⟨⟨Z691,(R Z5056 u76 76),Z691,Z691⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6693,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2647,Z7585,Z2647,Z2647⟩,Z3546⟩,⟨⟨Z960,(R Z5351 u86 86),Z960,Z960⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6829,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2961,Z7738,Z2961,Z2961⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3866,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1004,(R Z5406 u86 86),Z1004,Z1004⟩,⟨Z2131,Z6860,Z2131,Z2131⟩,⟨(R Z3016 u90 90),Z7793,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4781 u72 72) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1273,Z5978,Z1273,Z1273⟩,⟨Z2246,Z7031,Z2246,Z2246⟩,Z3185⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4924 u76 76),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1470,Z6343,Z1470,Z1470⟩,⟨(R u49 Z2510 49),Z7331,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3324⟩,⟨⟨Z723,(R Z5167 u103 103),Z723,Z723⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6733,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2727 113),Z7646,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3987 u72 72) u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z5491 u120 120),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2148,Z6890,Z2148,Z2148⟩,⟨Z3068,Z7851,Z3068,Z3068⟩⟩,⟨⟨(R u102 Z291 102),(R Z4802 u72 72),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u26 Z1307 26),Z6039,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2304,Z7106,Z2304,Z2304⟩,Z3215⟩,⟨⟨Z581,(R Z4955 u76 76),Z581,Z581⟩,⟨Z1502,Z6558,Z1502,Z1502⟩,⟨(R u49 Z2543 49),Z7397,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3420⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R Z5205 u86 86) u120 120),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u36 Z1822 36),Z6773,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2778 u38 38),Z7683,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4311 u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1174,(R Z5725 u103 103),Z1174,Z1174⟩,⟨Z2171,Z6944,Z2171,Z2171⟩,Z3106⟩,⟨⟨Z406,(R Z4842 u72 72),Z406,Z406⟩,⟨Z1381,Z6091,Z1381,Z1381⟩,⟨(R (R Z2369 u38 38) u48 48),Z7124,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u79 Z647 79),(R (R Z5034 u76 76) u103 103),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1529,Z6627,Z1529,Z1529⟩,⟨(R u49 Z2598 49),Z7444,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3465⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R Z5320 u86 86),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R u102 Z1906 102),Z6816,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2880 u40 40),Z7709,(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3742⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R (R Z4748 u72 72) u76 76) u120 120),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u24 Z1194 24),(R Z5827 u103 103),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2211,Z6987,Z2211,Z2211⟩,Z3122⟩,⟨⟨Z459,(R Z4887 u72 72),Z459,Z459⟩,⟨(R u26 Z1407 26),Z6166,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u112 (R u102 Z2388 102) 112),Z7151,(R u112 (R u102 Z2388 102) 112),(R u112 (R u102 Z2388 102) 112)⟩,(R u63 Z3266 63)⟩,⟨⟨Z697,(R Z5075 u86 86),Z697,Z697⟩,⟨Z1606,Z6703,Z1606,Z1606⟩,⟨(R u36 Z2666 36),Z7596,(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3566⟩,⟨⟨(R Z966 u81 81),(R Z5361 u86 86),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R Z1998 u40 40),Z6834,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2977,Z7754,Z2977,Z2977⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3874,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u82 Z1011 82),(R (R Z5415 u86 86) u120 120),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2136,Z6872,Z2136,Z2136⟩,⟨(R u63 Z3025 63),Z7835,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4786 u72 72) u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1283 u81 81) u90 90),Z5994,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u36 Z2256 36),Z7056,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3197⟩,⟨⟨(R u15 Z524 15),(R Z4936 u76 76),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1480,Z6495,Z1480,Z1480⟩,⟨(R u49 Z2524 49),Z7349,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3359⟩,⟨⟨(R u15 Z732 15),Z5177,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1762 u100 100),Z6739,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2739 113),Z7650,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4040 u72 72) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1080 24),Z5601,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2152,Z6899,Z2152,Z2152⟩,Z3086⟩,⟨⟨(R u15 Z315 15),(R (R Z4810 u72 72) u120 120),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u26 (R Z1314 u18 18) 26),Z6058,(R u26 (R Z1314 u18 18) 26),(R u26 (R Z1314 u18 18) 26)⟩,⟨Z2338,Z7110,Z2338,Z2338⟩,Z3221⟩,⟨⟨Z587,(R Z4984 u76 76),Z587,Z587⟩,⟨(R u26 Z1507 26),Z6570,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2549 49),Z7425,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3436⟩,⟨⟨(R u15 Z763 15),Z5236,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u36 Z1832 36),Z6777,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R (R Z2801 u86 86) u120 120),Z7687,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4661 u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1180 u88 88),(R Z5735 u120 120),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2175,Z6970,Z2175,Z2175⟩,Z3110⟩,⟨⟨(R u1 Z426 1),(R Z4852 u72 72),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1390,Z6106,Z1390,Z1390⟩,⟨(R (R Z2374 u38 38) u48 48),Z7128,(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 Z658 79),(R Z5040 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1547 u86 86) u90 90),Z6671,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2623 113),Z7482,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3503⟩,⟨⟨Z940,(R Z5325 u86 86),Z940,Z940⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6820,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u113 Z2943 113),Z7727,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3749⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4752 u72 72) u86 86),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u24 Z1198 24),(R (R Z5836 u103 103) u120 120),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2218,Z6992,Z2218,Z2218⟩,(R u63 Z3140 63)⟩,⟨⟨(R u26 Z473 26),(R Z4893 u72 72),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1413,Z6250,Z1413,Z1413⟩,⟨(R u102 Z2392 102),Z7162,(R u102 Z2392 102),(R u102 Z2392 102)⟩,(R u63 Z3273 63)⟩,⟨⟨Z708,(R (R Z5085 u86 86) u120 120),Z708,Z708⟩,⟨Z1645,Z6713,Z1645,Z1645⟩,⟨Z2688,Z7626,Z2688,Z2688⟩,Z3574⟩,⟨⟨(R u24 Z975 24),(R Z5367 u86 86),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2084,Z6838,Z2084,Z2084⟩,⟨Z2986,Z7758,Z2986,Z2986⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3879,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,(R Z5440 u120 120),Z1023,Z1023⟩,⟨Z2140,Z6877,Z2140,Z2140⟩,⟨(R u127 Z3049 127),Z7841,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z259,(R (R Z4792 u72 72) u86 86),Z259,Z259⟩,⟨(R u26 Z1291 26),Z6015,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u112 Z2269 112),Z7070,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3201⟩,⟨⟨(R u79 Z555 79),(R (R Z4941 u76 76) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1492,Z6521,Z1492,Z1492⟩,⟨(R u113 Z2528 113),Z7359,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3376⟩,⟨⟨(R u79 Z742 79),(R Z5193 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1783,Z6746,Z1783,Z1783⟩,⟨Z2750,Z7658,Z2750,Z2750⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4241 u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1092 24),(R Z5635 u120 120),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2156,Z6929,Z2156,Z2156⟩,Z3094⟩,⟨⟨(R u79 Z343 79),(R Z4827 u72 72),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1364,Z6066,Z1364,Z1364⟩,⟨(R Z2343 u111 111),Z7115,(R Z2343 u111 111),(R Z2343 u111 111)⟩,Z3225⟩,⟨⟨Z591,(R Z4990 u76 76),Z591,Z591⟩,⟨(R u26 Z1513 26),Z6595,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z7433,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3451⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R (R Z5289 u103 103) u120 120),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R (R u36 Z1843 36) u40 40),Z6783,(R (R u36 Z1843 36) u40 40),(R (R u36 Z1843 36) u40 40)⟩,⟨(R u127 Z2847 127),Z7693,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3697⟩⟩,⟨⟨⟨Z141,(R (R (R Z4735 u72 72) u76 76) u86 86),Z141,Z141⟩,⟨(R u24 Z1185 24),(R Z5750 u120 120),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2181,Z6977,Z2181,Z2181⟩,Z3114⟩,⟨⟨(R u65 Z440 65),(R Z4858 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1395 26),Z6135,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u112 Z2378 112),Z7134,(R u112 Z2378 112),(R u112 Z2378 112)⟩,(R u127 Z3253 127)⟩,⟨⟨Z686,(R Z5046 u76 76),Z686,Z686⟩,⟨(R (R Z1552 u86 86) u90 90),Z6683,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2634 113),Z7567,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3522⟩,⟨⟨Z949,(R Z5346 u86 86),Z949,Z949⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6825,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u113 Z2953 113),Z7732,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4757 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1202 24),(R Z5860 u120 120),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2225,Z7000,Z2225,Z2225⟩,(R u127 Z3153 127)⟩,⟨⟨Z481,(R (R Z4902 u72 72) u120 120),Z481,Z481⟩,⟨Z1429,Z6286,Z1429,Z1429⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7166,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 (R u112 Z3296 112) 127)⟩,⟨⟨Z715,(R Z5099 u120 120),Z715,Z715⟩,⟨(R Z1656 u88 88),Z6720,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2697 u100 100),Z7633,(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3589⟩,⟨⟨Z979,(R Z5372 u86 86),Z979,Z979⟩,⟨Z2108,Z6844,Z2108,Z2108⟩,⟨Z3002,Z7762,Z3002,Z3002⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3862,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u82 Z998 82),(R Z5401 u86 86),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2116,Z6853,Z2116,Z2116⟩,⟨(R Z3013 u90 90),Z7767,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4769 u72 72),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1235,Z5958,Z1235,Z1235⟩,⟨(R Z2241 u111 111),Z7028,(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u127 Z3165 127)⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4918 u76 76) u120 120),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R (R Z1446 u76 76) u90 90),Z6314,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u112 (R u104 Z2498 104) 112),Z7172,(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,Z3319⟩,⟨⟨Z720,(R Z5145 u120 120),Z720,Z720⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6729,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2707 49),Z7641,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3886,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z5461 u120 120),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2145,Z6882,Z2145,Z2145⟩,⟨(R u127 Z3061 127),Z7847,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4798 u72 72) u86 86),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u26 Z1300 26),Z6027,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2295,Z7096,Z2295,Z2295⟩,Z3211⟩,⟨⟨Z576,(R (R (R Z4949 u76 76) u86 86) u120 120),Z576,Z576⟩,⟨Z1499,Z6547,Z1499,Z1499⟩,⟨(R u113 (R Z2540 u81 81) 113),Z7392,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3395⟩,⟨⟨(R u79 Z748 79),(R Z5201 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1817 u103 103),Z6768,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2774 u38 38),Z7678,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3652⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4304 u86 86) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1167,Z5662,Z1167,Z1167⟩,⟨Z2168,Z6937,Z2168,Z2168⟩,Z3100⟩,⟨⟨(R u24 Z367 24),(R Z4836 u72 72),(R u24 Z367 24),(R u24 Z367 24)⟩,⟨Z1375,Z6083,Z1375,Z1375⟩,⟨Z2355,Z7120,Z2355,Z2355⟩,(R u63 Z3232 63)⟩,⟨⟨Z643,(R Z5010 u76 76),Z643,Z643⟩,⟨(R u26 Z1518 26),Z6618,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z7441,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3460⟩,⟨⟨(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R Z5314 u86 86),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90)⟩,⟨(R Z1896 u38 38),Z6806,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u24 Z2872 24),Z7701,(R u24 Z2872 24),(R u24 Z2872 24)⟩,Z3719⟩⟩,⟨⟨⟨Z158,(R (R (R Z4743 u72 72) u76 76) u103 103),Z158,Z158⟩,⟨(R u24 Z1191 24),(R Z5822 u103 103),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2187,Z6982,Z2187,Z2187⟩,Z3119⟩,⟨⟨(R u65 Z450 65),(R (R Z4881 u72 72) u103 103),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1404,Z6159,Z1404,Z1404⟩,⟨(R u112 (R u102 Z2385 102) 112),Z7142,(R u112 (R u102 Z2385 102) 112),(R u112 (R u102 Z2385 102) 112)⟩,(R u127 Z3261 127)⟩,⟨⟨Z692,(R Z5057 u86 86),Z692,Z692⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6695,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2652,Z7586,Z2652,Z2652⟩,Z3547⟩,⟨⟨Z961,(R Z5352 u86 86),Z961,Z961⟩,⟨(R u102 Z1970 102),Z6830,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2965,Z7739,Z2965,Z2965⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3868,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1005,(R (R Z5409 u86 86) u120 120),Z1005,Z1005⟩,⟨Z2133,Z6861,Z2133,Z2133⟩,⟨(R Z3017 u90 90),Z7794,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4782 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1274,Z5982,Z1274,Z1274⟩,⟨(R u36 Z2250 36),Z7034,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3194⟩,⟨⟨Z512,(R Z4926 u76 76),Z512,Z512⟩,⟨Z1471,Z6402,Z1471,Z1471⟩,⟨(R u49 Z2513 49),Z7338,(R u49 Z2513 49),(R u49 Z2513 49)⟩,Z3352⟩,⟨⟨(R u15 Z727 15),(R (R Z5169 u103 103) u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6736,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2731 113),Z7647,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3988 u72 72) u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1075 u81 81),(R Z5496 u120 120),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2149,Z6891,Z2149,Z2149⟩,⟨Z3071,Z7852,Z3071,Z3071⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R Z4806 u72 72),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨(R u26 (R Z1309 u18 18) 26),Z6042,(R u26 (R Z1309 u18 18) 26),(R u26 (R Z1309 u18 18) 26)⟩,⟨Z2315,Z7107,Z2315,Z2315⟩,Z3216⟩,⟨⟨Z582,(R (R Z4963 u76 76) u120 120),Z582,Z582⟩,⟨Z1504,Z6559,Z1504,Z1504⟩,⟨(R u49 Z2544 49),Z7422,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3432⟩,⟨⟨(R u15 Z759 15),(R Z5206 u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u36 Z1826 36),Z6774,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R Z2779 u38 38),Z7684,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4541 u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1176 u88 88),(R Z5726 u103 103),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2172,Z6959,Z2172,Z2172⟩,Z3107⟩,⟨⟨(R u1 Z411 1),(R (R Z4846 u72 72) u120 120),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1382,Z6094,Z1382,Z1382⟩,⟨(R (R Z2370 u38 38) u48 48),Z7125,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,(R u63 Z3239 63)⟩,⟨⟨(R u79 Z648 79),(R (R Z5035 u76 76) u103 103),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1530,Z6655,Z1530,Z1530⟩,⟨(R u49 Z2610 49),Z7450,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3498⟩,⟨⟨(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R Z5321 u86 86),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90)⟩,⟨(R Z1923 u103 103),Z6817,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u49 Z2920 49),Z7720,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3743⟩⟩,⟨⟨⟨Z162,(R (R Z4749 u72 72) u76 76),Z162,Z162⟩,⟨(R u24 Z1195 24),(R (R Z5829 u103 103) u120 120),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2212,Z6989,Z2212,Z2212⟩,Z3123⟩,⟨⟨(R u26 Z462 26),(R Z4888 u72 72),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R u26 Z1408 26),Z6167,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u112 (R u102 Z2389 102) 112),Z7158,(R u112 (R u102 Z2389 102) 112),(R u112 (R u102 Z2389 102) 112)⟩,(R u63 Z3268 63)⟩,⟨⟨Z702,(R Z5076 u86 86),Z702,Z702⟩,⟨(R u24 Z1617 24),Z6706,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u36 Z2667 36),Z7604,(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3569⟩,⟨⟨(R Z967 u81 81),(R Z5362 u86 86),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R Z2001 u40 40),Z6835,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u26 Z2978 26),Z7755,(R u26 Z2978 26),(R u26 Z2978 26)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u82 Z1012 82),(R (R Z5416 u86 86) u120 120),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2137,Z6873,Z2137,Z2137⟩,⟨(R u63 Z3031 63),Z7836,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4787 u72 72) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1285 u81 81) u90 90),Z5998,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u36 Z2257 36),Z7057,(R u36 Z2257 36),(R u36 Z2257 36)⟩,Z3198⟩,⟨⟨(R u15 Z531 15),(R (R Z4937 u76 76) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1481,Z6503,Z1481,Z1481⟩,⟨(R u113 Z2525 113),Z7350,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3372⟩,⟨⟨(R u15 Z734 15),(R Z5180 u120 120),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u36 Z1770 36),Z6742,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2743 113),Z7651,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4044 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1086,(R Z5605 u120 120),Z1086,Z1086⟩,⟨Z2153,Z6900,Z2153,Z2153⟩,Z3087⟩,⟨⟨(R u15 Z318 15),(R Z4811 u72 72),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1341,Z6059,Z1341,Z1341⟩,⟨Z2339,Z7112,Z2339,Z2339⟩,Z3222⟩,⟨⟨Z588,(R Z4985 u76 76),Z588,Z588⟩,⟨Z1510,Z6587,Z1510,Z1510⟩,⟨(R u113 Z2568 113),Z7429,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3437⟩,⟨⟨(R u15 Z764 15),Z5261,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u36 Z1833 36),Z6778,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2806,Z7688,Z2806,Z2806⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4663 u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1181,Z5736,Z1181,Z1181⟩,⟨Z2176,Z6971,Z2176,Z2176⟩,Z3111⟩,⟨⟨Z429,(R Z4853 u72 72),Z429,Z429⟩,⟨Z1392,Z6107,Z1392,Z1392⟩,⟨(R u112 Z2375 112),Z7131,(R u112 Z2375 112),(R u112 Z2375 112)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z659 79),(R Z5041 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1548 u86 86) u90 90),Z6675,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2624 113),Z7486,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3505⟩,⟨⟨Z941,(R Z5326 u86 86),Z941,Z941⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6821,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u113 Z2946 113),Z7728,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3756⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),(R Z4753 u72 72),(R (R (R Z192 u72 72) u76 76) u100 100),(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨(R u24 Z1199 24),Z5841,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2219,Z6997,Z2219,Z2219⟩,Z3149⟩,⟨⟨Z474,(R (R Z4895 u72 72) u120 120),Z474,Z474⟩,⟨Z1414,Z6255,Z1414,Z1414⟩,⟨Z2393,Z7163,Z2393,Z2393⟩,(R u127 Z3291 127)⟩,⟨⟨Z709,(R Z5086 u86 86),Z709,Z709⟩,⟨(R Z1653 u88 88),Z6715,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R (R Z2694 u100 100) u120 120),Z7630,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,Z3575⟩,⟨⟨(R u24 Z976 24),(R Z5368 u86 86),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2104,Z6839,Z2104,Z2104⟩,⟨Z2992,Z7759,Z2992,Z2992⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3880,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1025,Z5443,Z1025,Z1025⟩,⟨Z2141,Z6878,Z2141,Z2141⟩,⟨(R u127 Z3050 127),Z7843,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z261,(R (R Z4793 u72 72) u86 86),Z261,Z261⟩,⟨(R u26 Z1292 26),Z6018,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2271,Z7072,Z2271,Z2271⟩,Z3203⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4944 u76 76) u86 86) u103 103),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1494,Z6527,Z1494,Z1494⟩,⟨(R u113 Z2530 113),Z7360,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3378⟩,⟨⟨(R u79 Z743 79),(R Z5195 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1791,Z6747,Z1791,Z1791⟩,⟨Z2753,Z7659,Z2753,Z2753⟩,Z3641⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4243 u120 120),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1096,(R Z5640 u120 120),Z1096,Z1096⟩,⟨Z2163,Z6930,Z2163,Z2163⟩,Z3095⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4830 u72 72) u103 103),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1366,Z6067,Z1366,Z1366⟩,⟨(R Z2344 u111 111),Z7116,(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3226⟩,⟨⟨Z618,(R (R Z4994 u76 76) u103 103),Z618,Z618⟩,⟨Z1514,Z6599,Z1514,Z1514⟩,⟨(R u113 Z2572 113),Z7434,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3452⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R Z5295 u120 120),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z1871,Z6784,Z1871,Z1871⟩,⟨(R u127 Z2850 127),Z7694,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3701⟩⟩,⟨⟨⟨Z146,(R (R Z4736 u72 72) u76 76),Z146,Z146⟩,⟨(R u24 Z1186 24),(R Z5751 u120 120),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2182,Z6978,Z2182,Z2182⟩,Z3115⟩,⟨⟨(R u65 Z441 65),(R (R Z4876 u72 72) u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1396 26),Z6139,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u102 Z2379 102),Z7135,(R u102 Z2379 102),(R u102 Z2379 102)⟩,(R u127 Z3254 127)⟩,⟨⟨Z688,(R (R Z5048 u76 76) u120 120),Z688,Z688⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6687,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2635 113),Z7576,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3524⟩,⟨⟨Z950,(R Z5347 u86 86),Z950,Z950⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6826,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u113 Z2955 113),Z7735,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4761 u72 72),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u24 Z1203 24),(R Z5861 u120 120),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R Z2236 u111 111),Z7005,(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u127 Z3154 127)⟩,⟨⟨Z492,(R Z4903 u72 72),Z492,Z492⟩,⟨Z1438,Z6287,Z1438,Z1438⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7167,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3297 127)⟩,⟨⟨Z716,(R Z5124 u120 120),Z716,Z716⟩,⟨(R Z1657 u88 88),Z6721,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R (R Z2698 u100 100) u120 120),Z7634,(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩,Z3591⟩,⟨⟨Z980,(R (R (R Z5394 u86 86) u103 103) u120 120),Z980,Z980⟩,⟨Z2110,Z6845,Z2110,Z2110⟩,⟨Z3003,Z7763,Z3003,Z3003⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3863,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u82 Z999 82),(R Z5402 u86 86),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2121,Z6854,Z2121,Z2121⟩,⟨(R Z3014 u90 90),Z7768,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4773 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u26 Z1236 26),Z5959,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2242,Z7029,Z2242,Z2242⟩,(R u127 Z3166 127)⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4919 u76 76),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1447,Z6319,Z1447,Z1447⟩,⟨(R u112 (R Z2503 u111 111) 112),Z7304,(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,Z3320⟩,⟨⟨Z721,Z5146,Z721,Z721⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6730,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2717 49),Z7642,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3976 u72 72) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1071 u81 81) u86 86),Z5462,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2146,Z6883,Z2146,Z2146⟩,⟨(R u127 Z3062 127),Z7848,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z273 u38 38),(R Z4800 u72 72),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u26 Z1301 26),Z6031,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2300,Z7102,Z2300,Z2300⟩,Z3212⟩,⟨⟨Z579,(R (R Z4950 u76 76) u86 86),Z579,Z579⟩,⟨Z1500,Z6551,Z1500,Z1500⟩,⟨Z2541,Z7395,Z2541,Z2541⟩,Z3397⟩,⟨⟨(R u79 Z749 79),(R Z5202 u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u36 Z1820 36),Z6769,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R Z2776 u38 38),Z7679,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4308 u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1168,(R Z5690 u120 120),Z1168,Z1168⟩,⟨Z2169,Z6941,Z2169,Z2169⟩,Z3101⟩,⟨⟨(R u24 Z370 24),(R Z4837 u72 72),(R u24 Z370 24),(R u24 Z370 24)⟩,⟨Z1376,Z6087,Z1376,Z1376⟩,⟨Z2358,Z7122,Z2358,Z2358⟩,(R u63 Z3233 63)⟩,⟨⟨(R u79 Z645 79),(R (R Z5031 u76 76) u103 103),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u26 Z1519 26),Z6619,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2594,Z7442,Z2594,Z2594⟩,Z3462⟩,⟨⟨(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R Z5315 u86 86),(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90)⟩,⟨Z1897,Z6807,Z1897,Z1897⟩,⟨(R u24 Z2874 24),Z7702,(R u24 Z2874 24),(R u24 Z2874 24)⟩,Z3722⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R Z4744 u72 72) u76 76),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u24 Z1192 24),(R Z5823 u103 103),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2188,Z6983,Z2188,Z2188⟩,Z3120⟩,⟨⟨(R u65 Z452 65),(R (R Z4882 u72 72) u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 Z1405 26),Z6163,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u112 Z2386 112),Z7143,(R u112 Z2386 112),(R u112 Z2386 112)⟩,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨Z694,(R Z5070 u120 120),Z694,Z694⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6699,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u36 Z2664 36),Z7587,(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3563⟩,⟨⟨(R Z964 u81 81),(R Z5356 u86 86),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u102 Z1975 102),Z6831,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2966,Z7740,Z2966,Z2966⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3869,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1006,(R Z5410 u86 86),Z1006,Z1006⟩,⟨Z2134,Z6870,Z2134,Z2134⟩,⟨Z3018,Z7795,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z233 65),(R Z4783 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1277,Z5990,Z1277,Z1277⟩,⟨(R u36 Z2251 36),Z7035,(R u36 Z2251 36),(R u36 Z2251 36)⟩,Z3195⟩,⟨⟨(R u15 Z518 15),(R Z4930 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1478,Z6419,Z1478,Z1478⟩,⟨(R u49 Z2514 49),Z7340,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3353⟩,⟨⟨(R u15 Z730 15),(R Z5175 u120 120),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1712,Z6737,Z1712,Z1712⟩,⟨(R u113 Z2733 113),Z7648,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4004 u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1078 24),(R Z5506 u120 120),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2150,Z6896,Z2150,Z2150⟩,Z3073⟩,⟨⟨Z300,(R Z4807 u72 72),Z300,Z300⟩,⟨(R u26 (R Z1310 u18 18) 26),Z6043,(R u26 (R Z1310 u18 18) 26),(R u26 (R Z1310 u18 18) 26)⟩,⟨Z2318,Z7108,Z2318,Z2318⟩,Z3217⟩,⟨⟨Z585,(R Z4980 u76 76),Z585,Z585⟩,⟨(R u26 Z1505 26),Z6563,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u49 Z2546 49),Z7423,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3433⟩,⟨⟨(R u15 Z760 15),(R Z5207 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u36 Z1827 36),Z6775,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u102 Z2787 102),Z7685,(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4543 u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1177 u88 88),(R Z5727 u103 103),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2173,Z6968,Z2173,Z2173⟩,Z3108⟩,⟨⟨(R u1 Z415 1),(R Z4847 u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1388,Z6095,Z1388,Z1388⟩,⟨(R (R Z2372 u38 38) u48 48),Z7126,(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u79 Z656 79),(R Z5036 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1536,Z6659,Z1536,Z1536⟩,⟨(R u113 Z2621 113),Z7451,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3500⟩,⟨⟨Z917,(R Z5322 u86 86),Z917,Z917⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6818,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u49 Z2932 49),Z7724,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3745⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R (R Z4750 u72 72) u76 76),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u24 Z1196 24),(R Z5831 u103 103),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2214,Z6990,Z2214,Z2214⟩,(R u63 Z3127 63)⟩,⟨⟨(R u26 Z471 26),(R (R Z4891 u72 72) u120 120),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u26 Z1409 26),Z6242,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u112 Z2390 112),Z7159,(R u112 Z2390 112),(R u112 Z2390 112)⟩,(R u63 Z3269 63)⟩,⟨⟨Z703,(R Z5077 u86 86),Z703,Z703⟩,⟨Z1629,Z6707,Z1629,Z1629⟩,⟨Z2669,Z7611,Z2669,Z2669⟩,Z3570⟩,⟨⟨(R Z969 u81 81),(R (R Z5365 u86 86) u103 103),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R Z2002 u40 40),Z6836,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u26 Z2981 26),Z7756,(R u26 Z2981 26),(R u26 Z2981 26)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3876,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1016,(R Z5417 u86 86),Z1016,Z1016⟩,⟨Z2138,Z6875,Z2138,Z2138⟩,⟨(R u63 Z3037 63),Z7837,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z247,(R (R Z4788 u72 72) u86 86),Z247,Z247⟩,⟨(R (R Z1286 u81 81) u90 90),Z5999,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2258,Z7065,Z2258,Z2258⟩,Z3199⟩,⟨⟨(R u79 Z550 79),(R (R Z4939 u76 76) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1482,Z6515,Z1482,Z1482⟩,⟨(R u113 Z2526 113),Z7351,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3373⟩,⟨⟨(R u15 Z735 15),(R Z5190 u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u36 Z1772 36),Z6744,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2744 113),Z7655,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z4060 u76 76) u86 86),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u24 Z1090 24),Z5606,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2154,Z6921,Z2154,Z2154⟩,Z3091⟩,⟨⟨(R u15 Z320 15),(R Z4812 u72 72),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1343,Z6062,Z1343,Z1343⟩,⟨Z2341,Z7113,Z2341,Z2341⟩,Z3223⟩,⟨⟨Z589,(R (R Z4988 u76 76) u120 120),Z589,Z589⟩,⟨(R u26 Z1511 26),Z6590,(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u113 Z2569 113),Z7431,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3439⟩,⟨⟨(R u15 Z766 15),(R Z5265 u120 120),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u36 Z1834 36),Z6781,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u63 Z2814 63),Z7689,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4733 u72 72) u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1183 24),(R Z5740 u120 120),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2177,Z6972,Z2177,Z2177⟩,Z3112⟩,⟨⟨(R u65 Z434 65),(R (R Z4856 u72 72) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1393,Z6127,Z1393,Z1393⟩,⟨(R u112 (R u102 Z2376 102) 112),Z7132,(R u112 (R u102 Z2376 102) 112),(R u112 (R u102 Z2376 102) 112)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z660 79),(R (R Z5044 u76 76) u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1549 u90 90),Z6677,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2632 113),Z7487,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3517⟩,⟨⟨Z943,(R Z5341 u86 86),Z943,Z943⟩,⟨(R u102 Z1959 102),Z6823,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2947 113),Z7730,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3763⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),(R Z4755 u72 72),(R (R (R Z193 u72 72) u76 76) u100 100),(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨(R u24 Z1200 24),(R Z5850 u120 120),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2223,Z6998,Z2223,Z2223⟩,(R u127 Z3151 127)⟩,⟨⟨(R u26 Z475 26),(R Z4896 u72 72),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1425,Z6279,Z1425,Z1425⟩,⟨(R u102 Z2394 102),Z7164,(R u102 Z2394 102),(R u102 Z2394 102)⟩,(R u127 (R u112 Z3293 112) 127)⟩,⟨⟨Z711,(R Z5087 u86 86),Z711,Z711⟩,⟨(R Z1654 u88 88),Z6716,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2695 u120 120),Z7631,(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3578⟩,⟨⟨(R u24 Z977 24),(R (R Z5370 u86 86) u120 120),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2105,Z6842,Z2105,Z2105⟩,⟨Z2994,Z7760,Z2994,Z2994⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨Z35,Z3881,Z35,Z35⟩,⟨Z1046,(R Z5451 u120 120),Z1046,Z1046⟩,⟨Z2142,Z6879,Z2142,Z2142⟩,⟨(R u127 Z3051 127),Z7844,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z268,(R (R Z4794 u72 72) u86 86),Z268,Z268⟩,⟨(R u26 Z1294 26),Z6022,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u112 Z2274 112),Z7079,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3208⟩,⟨⟨(R u79 Z557 79),(R (R Z4945 u76 76) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1495,Z6534,Z1495,Z1495⟩,⟨(R u113 Z2531 113),Z7374,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3380⟩,⟨⟨(R u79 Z744 79),(R Z5196 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1812 u100 100) u103 103),Z6764,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨Z2755,Z7662,Z2755,Z2755⟩,Z3642⟩⟩,⟨⟨⟨Z88,(R Z4272 u86 86),Z88,Z88⟩,⟨(R Z1101 u18 18),(R Z5650 u120 120),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2164,Z6934,Z2164,Z2164⟩,Z3096⟩,⟨⟨(R u24 Z356 24),(R Z4831 u72 72),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1369,Z6070,Z1369,Z1369⟩,⟨(R Z2345 u111 111),Z7117,(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3227⟩,⟨⟨(R u15 Z621 15),(R (R Z4999 u76 76) u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1515,Z6607,Z1515,Z1515⟩,⟨(R u113 (R u82 Z2574 82) 113),Z7435,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,Z3454⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5300 u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1892 u38 38),Z6790,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2855 u103 103) u120 120),Z7695,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,Z3703⟩⟩,⟨⟨⟨(R u36 Z148 36),(R (R Z4738 u72 72) u76 76),(R u36 Z148 36),(R u36 Z148 36)⟩,⟨(R u24 Z1188 24),Z5752,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2183,Z6979,Z2183,Z2183⟩,Z3116⟩,⟨⟨(R u65 Z446 65),(R (R Z4877 u72 72) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1397 26),Z6147,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u102 Z2382 102),Z7136,(R u102 Z2382 102),(R u102 Z2382 102)⟩,(R u127 Z3256 127)⟩,⟨⟨Z689,(R (R Z5054 u76 76) u120 120),Z689,Z689⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6690,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2636 113),Z7577,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3528⟩,⟨⟨Z951,(R (R Z5349 u86 86) u120 120),Z951,Z951⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6827,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u113 Z2956 113),Z7736,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4765 u72 72) u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1204 24),(R Z5872 u120 120),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R Z2237 u111 111),Z7006,(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u127 Z3162 127)⟩,⟨⟨Z503,(R (R Z4905 u76 76) u86 86),Z503,Z503⟩,⟨(R (R Z1441 u76 76) u90 90),Z6290,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u112 (R u104 Z2491 104) 112),Z7169,(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,(R u127 (R u112 Z3300 112) 127)⟩,⟨⟨Z717,Z5127,Z717,Z717⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6722,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2699 u100 100) u120 120),Z7638,(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩,Z3593⟩,⟨⟨(R u24 Z987 24),(R (R Z5395 u86 86) u103 103),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2112,Z6846,Z2112,Z2112⟩,⟨Z3005,Z7764,Z3005,Z3005⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3864,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u82 Z1000 82),(R (R Z5405 u86 86) u120 120),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2130,Z6855,Z2130,Z2130⟩,⟨(R Z3015 u90 90),Z7788,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4777 u72 72),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 Z1238 26),Z5966,(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨(R u36 Z2244 36),Z7030,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3177⟩,⟨⟨(R Z510 u90 90),(R (R Z4921 u76 76) u86 86),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1468,Z6335,Z1468,Z1468⟩,⟨(R u49 Z2509 49),Z7329,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3321⟩,⟨⟨Z722,Z5147,Z722,Z722⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6732,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2719 49),Z7643,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3985 u72 72) u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1072 u81 81) u86 86),Z5463,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2147,Z6889,Z2147,Z2147⟩,⟨(R u127 Z3063 127),Z7850,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4801 u72 72),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u26 Z1304 26),Z6038,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2303,Z7104,Z2303,Z2303⟩,Z3214⟩,⟨⟨Z580,(R (R Z4951 u76 76) u86 86),Z580,Z580⟩,⟨(R u26 Z1501 26),Z6555,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2542 49),Z7396,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3403⟩,⟨⟨(R u79 Z751 79),(R Z5203 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z1821 36),Z6771,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R Z2777 u38 38),Z7680,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4309 u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1171,(R Z5705 u120 120),Z1171,Z1171⟩,⟨Z2170,Z6943,Z2170,Z2170⟩,Z3105⟩,⟨⟨(R Z375 u40 40),(R Z4838 u72 72),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1377,Z6090,Z1377,Z1377⟩,⟨Z2367,Z7123,Z2367,Z2367⟩,(R u63 Z3235 63)⟩,⟨⟨(R u79 Z646 79),(R (R (R Z5033 u76 76) u103 103) u120 120),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1520,Z6623,Z1520,Z1520⟩,⟨(R u49 Z2597 49),Z7443,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3463⟩,⟨⟨(R (R u82 (R Z913 u81 81) 82) u86 86),(R Z5316 u86 86),(R (R u82 (R Z913 u81 81) 82) u86 86),(R (R u82 (R Z913 u81 81) 82) u86 86)⟩,⟨(R u102 Z1905 102),Z6815,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u24 Z2877 24),Z7703,(R u24 Z2877 24),(R u24 Z2877 24)⟩,Z3733⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z4746 u72 72) u76 76),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u24 Z1193 24),(R (R Z5825 u103 103) u120 120),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2189,Z6984,Z2189,Z2189⟩,Z3121⟩,⟨⟨Z455,(R (R Z4886 u72 72) u120 120),Z455,Z455⟩,⟨(R u26 Z1406 26),Z6165,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u112 Z2387 112),Z7144,(R u112 Z2387 112),(R u112 Z2387 112)⟩,(R u63 Z3265 63)⟩,⟨⟨Z695,(R Z5073 u86 86),Z695,Z695⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6702,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2665,Z7595,Z2665,Z2665⟩,Z3564⟩,⟨⟨(R Z965 u81 81),(R (R Z5360 u86 86) u120 120),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z1990,Z6833,Z1990,Z1990⟩,⟨(R u26 Z2969 26),Z7746,(R u26 Z2969 26),(R u26 Z2969 26)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3873,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u82 Z1010 82),(R Z5411 u86 86),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2135,Z6871,Z2135,Z2135⟩,⟨(R u63 Z3024 63),Z7833,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4784 u72 72) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1282 u81 81) u90 90),Z5991,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2252,Z7036,Z2252,Z2252⟩,Z3196⟩,⟨⟨(R u15 Z519 15),(R (R Z4934 u76 76) u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1479,Z6455,Z1479,Z1479⟩,⟨(R u49 Z2518 49),Z7343,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3355⟩,⟨⟨(R u15 Z731 15),Z5176,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1737 u38 38),Z6738,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2738 113),Z7649,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z4008 u72 72),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u24 Z1079 24),(R Z5507 u120 120),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2151,Z6898,Z2151,Z2151⟩,Z3085⟩,⟨⟨(R u15 Z309 15),(R Z4808 u72 72),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1311 26),Z6051,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2326,Z7109,Z2326,Z2326⟩,Z3218⟩,⟨⟨Z586,(R (R Z4983 u76 76) u103 103),Z586,Z586⟩,⟨(R u26 Z1506 26),Z6567,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2547 49),Z7424,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3434⟩,⟨⟨(R u15 Z761 15),(R Z5219 u120 120),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u36 Z1828 36),Z6776,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u102 Z2796 102),Z7686,(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4544 u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1179 u88 88),(R (R Z5729 u103 103) u120 120),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2174,Z6969,Z2174,Z2174⟩,Z3109⟩,⟨⟨(R u1 Z423 1),(R (R Z4851 u72 72) u103 103),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1389,Z6099,Z1389,Z1389⟩,⟨(R Z2373 u38 38),Z7127,(R Z2373 u38 38),(R Z2373 u38 38)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u79 Z657 79),(R (R Z5039 u76 76) u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1542,Z6667,Z1542,Z1542⟩,⟨(R u113 Z2622 113),Z7458,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3501⟩,⟨⟨Z939,(R (R Z5324 u86 86) u120 120),Z939,Z939⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6819,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u113 Z2940 113),Z7726,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3746⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R Z4751 u72 72),(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R u24 Z1197 24),(R (R Z5835 u103 103) u120 120),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2217,Z6991,Z2217,Z2217⟩,(R u63 Z3128 63)⟩,⟨⟨Z472,(R Z4892 u72 72),Z472,Z472⟩,⟨(R u26 Z1410 26),Z6246,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u102 Z2391 102),Z7161,(R u102 Z2391 102),(R u102 Z2391 102)⟩,(R u63 Z3271 63)⟩,⟨⟨Z705,(R Z5081 u86 86),Z705,Z705⟩,⟨Z1644,Z6711,Z1644,Z1644⟩,⟨Z2682,Z7624,Z2682,Z2682⟩,Z3572⟩,⟨⟨Z970,(R Z5366 u86 86),Z970,Z970⟩,⟨Z2083,Z6837,Z2083,Z2083⟩,⟨(R u26 Z2984 26),Z7757,(R u26 Z2984 26),(R u26 Z2984 26)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3878,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1021 u88 88),Z5432,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2139,Z6876,Z2139,Z2139⟩,⟨(R u127 Z3045 127),Z7839,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z249,(R (R (R Z4791 u72 72) u86 86) u103 103),Z249,Z249⟩,⟨(R u26 Z1289 26),Z6010,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u36 Z2262 36),Z7067,(R u36 Z2262 36),(R u36 Z2262 36)⟩,Z3200⟩,⟨⟨(R u79 Z551 79),(R (R Z4940 u76 76) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1491,Z6519,Z1491,Z1491⟩,⟨(R u113 Z2527 113),Z7352,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3375⟩,⟨⟨(R u15 Z741 15),(R Z5191 u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u36 Z1773 36),Z6745,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2745 113),Z7657,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z4112 u76 76) u120 120),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u24 Z1091 24),(R (R Z5629 u103 103) u120 120),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2155,Z6922,Z2155,Z2155⟩,Z3093⟩,⟨⟨(R u79 Z340 79),(R Z4826 u72 72),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1349,Z6063,Z1349,Z1349⟩,⟨(R Z2342 u111 111),Z7114,(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3224⟩,⟨⟨Z590,(R Z4989 u76 76),Z590,Z590⟩,⟨(R u26 Z1512 26),Z6594,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2570 113),Z7432,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3445⟩,⟨⟨(R u79 Z787 79),Z5266,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u36 Z1838 36),Z6782,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u63 Z2826 63),Z7692,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3688⟩⟩,⟨⟨⟨Z139,(R (R Z4734 u72 72) u76 76),Z139,Z139⟩,⟨(R u24 Z1184 24),(R Z5744 u120 120),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2178,Z6973,Z2178,Z2178⟩,Z3113⟩,⟨⟨(R u65 Z437 65),(R Z4857 u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1394,Z6131,Z1394,Z1394⟩,⟨(R u112 Z2377 112),Z7133,(R u112 Z2377 112),(R u112 Z2377 112)⟩,(R u127 Z3252 127)⟩,⟨⟨Z671,(R Z5045 u76 76),Z671,Z671⟩,⟨(R (R Z1551 u86 86) u90 90),Z6678,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2633 113),Z7488,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3519⟩,⟨⟨Z948,(R Z5345 u86 86),Z948,Z948⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6824,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u113 Z2952 113),Z7731,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3765⟩⟩,⟨⟨⟨Z194,(R Z4756 u72 72),Z194,Z194⟩,⟨(R u24 Z1201 24),(R Z5851 u120 120),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2224,Z6999,Z2224,Z2224⟩,(R u127 Z3152 127)⟩,⟨⟨(R u26 Z478 26),(R (R Z4901 u72 72) u120 120),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1427,Z6282,Z1427,Z1427⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7165,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3294 127)⟩,⟨⟨Z714,Z5091,Z714,Z714⟩,⟨Z1655,Z6719,Z1655,Z1655⟩,⟨(R (R Z2696 u100 100) u120 120),Z7632,(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩,Z3579⟩,⟨⟨Z978,(R Z5371 u86 86),Z978,Z978⟩,⟨Z2107,Z6843,Z2107,Z2107⟩,⟨Z2997,Z7761,Z2997,Z2997⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3882,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1063,Z5457,Z1063,Z1063⟩,⟨Z2143,Z6880,Z2143,Z2143⟩,⟨(R u127 Z3056 127),Z7845,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z270 u38 38),(R (R (R Z4796 u72 72) u86 86) u120 120),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u26 Z1295 26),Z6023,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u112 Z2280 112),Z7081,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3209⟩,⟨⟨(R Z562 u76 76),(R (R Z4946 u76 76) u86 86),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1496,Z6535,Z1496,Z1496⟩,⟨(R u113 Z2534 113),Z7385,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3393⟩,⟨⟨(R u79 Z745 79),(R Z5197 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1813 u100 100) u103 103),Z6766,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2762,Z7674,Z2762,Z2762⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4301 u86 86) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1129,(R Z5651 u120 120),Z1129,Z1129⟩,⟨Z2165,Z6935,Z2165,Z2165⟩,Z3097⟩,⟨⟨(R u24 Z359 24),(R Z4832 u72 72),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1370,Z6071,Z1370,Z1370⟩,⟨Z2348,Z7118,Z2348,Z2348⟩,Z3228⟩,⟨⟨(R u15 Z622 15),(R Z5005 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1516,Z6611,Z1516,Z1516⟩,⟨(R u113 Z2575 113),Z7439,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3456⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5310 u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1893 u38 38),Z6791,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2860,Z7696,Z2860,Z2860⟩,Z3716⟩⟩,⟨⟨⟨(R u36 Z150 36),(R (R Z4739 u72 72) u76 76),(R u36 Z150 36),(R u36 Z150 36)⟩,⟨(R u24 Z1189 24),(R Z5818 u103 103),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2184,Z6980,Z2184,Z2184⟩,Z3117⟩,⟨⟨(R u65 Z447 65),(R (R Z4878 u72 72) u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1398 26),Z6151,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u102 Z2383 102),Z7140,(R u102 Z2383 102),(R u102 Z2383 102)⟩,(R u127 Z3257 127)⟩,⟨⟨Z690,(R (R Z5055 u76 76) u120 120),Z690,Z690⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6691,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2645,Z7578,Z2645,Z2645⟩,Z3545⟩,⟨⟨Z952,(R Z5350 u86 86),Z952,Z952⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6828,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u113 Z2958 113),Z7737,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4766 u72 72),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z1205 24),Z5954,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R Z2238 u111 111),Z7007,(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R u127 Z3163 127)⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4910 u76 76),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R (R Z1443 u76 76) u90 90),Z6306,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u112 Z2493 112),Z7170,(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3317⟩,⟨⟨Z718,(R Z5135 u120 120),Z718,Z718⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6727,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2700,Z7639,Z2700,Z2700⟩,Z3595⟩,⟨⟨(R u24 Z988 24),(R (R Z5396 u86 86) u103 103),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2113,Z6847,Z2113,Z2113⟩,⟨Z3008,Z7765,Z3008,Z3008⟩,Z3860⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25613 ok25613)
