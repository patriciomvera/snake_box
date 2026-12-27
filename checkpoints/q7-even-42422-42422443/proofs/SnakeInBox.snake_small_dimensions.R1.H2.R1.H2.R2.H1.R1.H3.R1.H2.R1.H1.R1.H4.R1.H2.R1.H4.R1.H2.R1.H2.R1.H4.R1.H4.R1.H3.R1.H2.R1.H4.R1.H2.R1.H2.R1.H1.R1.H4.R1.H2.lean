import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s14893 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1004403883113906214) (lf 155653) (lf 155653)) (lf 136351858475160) (lf 136905775325369) (lf 1135026965952036954)) (node (node (lf 10182728842672787832836) (lf 1044916484389896200) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1035945575395639430) (lf 8657838145) (lf 1134990677303361560)) (node (node (lf 103364630364308) (lf 9002902902068126203924) (lf 103364630364308) (lf 103364630364308)) (lf 1585320401457348640) (lf 3490145) (lf 1116991671687872552)) (node (lf 31339638579221) (lf 1958123) (lf 13086752808) (lf 100063075106870))) (node (node (node (lf 872488965) (lf 122610043469874) (lf 872488965) (lf 872488965)) (lf 35738222026797) (lf 9445854496202495295672) (lf 83565836828696)) (node (node (lf 12147925125) (lf 891813885987192840) (lf 12147925125) (lf 12147925125)) (lf 8929206034056095482002) (lf 3424537) (lf 85769423519772)) (node (node (lf 1368227) (lf 7305739408983605051434) (lf 1368227) (lf 1368227)) (lf 1925315) (lf 3506553) (lf 136347495432232)) (node (lf 103915996995733) (lf 16577880275) (lf 117660831105068) (lf 119853210615886))) (node (node (node (lf 13355901063) (lf 14965882948) (lf 13355901063) (lf 13355901063)) (lf 68723570810925) (lf 114852675792889672658288700) (lf 6715425574329711493144)) (node (node (lf 10330428900450345598996) (lf 1099005860212703240) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 9076798002144061571270) (lf 3391803) (lf 85767141982236)) (node (node (lf 2751782921) (lf 6936804531906789441586) (lf 2751782921) (lf 2751782921)) (lf 6912794663) (lf 107212584615960) (lf 1135006070465789996)) (node (lf 135802102669479) (lf 139104933028069) (lf 107214464221236) (lf 122606686879752))) (node (node (node (lf 5301723147) (lf 1044957723190165586) (lf 5301723147) (lf 5301723147)) (lf 11806492703664705601592) (lf 2105567) (lf 981868287690801176)) (node (node (lf 12550643867) (lf 14496071692) (lf 12550643867) (lf 12550643867)) (lf 1126021967331868826) (lf 3260747) (lf 1134992876326617116)) (node (node (lf 4094009357) (lf 891816085010546748) (lf 4094009357) (lf 4094009357)) (lf 136355080093924) (lf 878300893853155356) (lf 138546787385388)) (node (lf 66524279136281) (lf 16577880279) (lf 117660831105088) (lf 122608834625548)))) (node (node (node (node (lf 1204357) (lf 1004418176765280294) (lf 1204357) (lf 1204357)) (lf 103916399648939) (lf 136905641238745) (lf 138551552344160)) (node (node (lf 10182836931263069331460) (lf 846767993437601800) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 7047012361) (lf 3260675) (lf 85766202261532)) (node (node (lf 188431) (lf 972878685722312742) (lf 188431) (lf 188431)) (lf 942187) (lf 3285391) (lf 100062001020968)) (node (lf 7852171315) (lf 202318730371182) (lf 119859854393384) (lf 1116994970222854202))) (node (node (node (lf 106501) (lf 122607895085112) (lf 106501) (lf 106501)) (lf 33539064504349) (lf 8255135803) (lf 981868287690604568)) (node (node (lf 5838921751) (lf 891816085010481160) (lf 5838921751) (lf 5838921751)) (lf 16443449493) (lf 3195173) (lf 810733699129049116)) (node (node (lf 1315079681447624708) (lf 828755796099006506) (lf 1315079681447624708) (lf 1315079681447624708)) (lf 1876069) (lf 3375485) (lf 117654187327528)) (node (lf 134702859493557) (lf 16309182643) (lf 136350381572140) (lf 9150566962934502342742))) (node (node (node (lf 9740061028098481635332) (lf 127558314950724) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 139100906021045) (lf 17249050869) (lf 7896017195049270280216)) (node (node (lf 119309428007063) (lf 828755793682972684) (lf 119309428007063) (lf 119309428007063)) (lf 9076798001593970114710) (lf 3408193) (lf 85769423683612)) (node (node (lf 3825541129) (lf 1044932977064706098) (lf 3825541129) (lf 3825541129)) (lf 15638257831) (lf 89620398735384) (lf 102259816349740)) (node (lf 1107986675685179542) (lf 16712114357) (lf 963877534855512118) (lf 122608163454984))) (node (node (node (lf 5570207763) (lf 127558314950748) (lf 5570207763) (lf 5570207763)) (lf 565315) (lf 2023663) (lf 1134990677303099416)) (node (node (lf 14698111115) (lf 1099005860212703244) (lf 14698111115) (lf 14698111115)) (lf 68725718605853) (lf 3162451) (lf 102258474057768)) (node (node (lf 15973302438) (lf 972886383780216892) (lf 15973302438) (lf 15973302438)) (lf 16644907238) (lf 963877533110681628) (lf 837768491032854580)) (node (lf 31339638497305) (lf 16577650871) (lf 10939662400) (lf 1004396185324437524)))) (node (node (node (node (lf 1335431) (lf 122606955561002) (lf 1335431) (lf 1335431)) (lf 138001260109995) (lf 141303956185273) (lf 6641530511643681980440)) (node (node (lf 12147925139) (lf 1098969576328445960) (lf 12147925139) (lf 12147925139)) (lf 12175328519691862294538) (lf 3178765) (lf 85769423487004)) (node (node (lf 1826967) (lf 1044926379994939430) (lf 1826967) (lf 1826967)) (lf 1990885) (lf 3539313) (lf 102261024309288)) (node (lf 7852204085) (lf 7852679251) (lf 136352529055784) (lf 117654187327552))) (node (node (node (lf 565253) (lf 1044957721445335096) (lf 565253) (lf 565253)) (lf 68723570860061) (lf 16980598971) (lf 1134990677302902808)) (node (node (lf 14429659287) (lf 14496071688) (lf 14429659287) (lf 14429659287)) (lf 16376283284) (lf 3326245) (lf 9150395794262824747036)) (node (node (lf 1368103) (lf 93463454973994) (lf 1368103) (lf 1368103)) (lf 958565) (lf 3359103) (lf 136347495694376)) (node (lf 1098981675319574676) (lf 13724936103172250681444) (lf 878301994975412276) (lf 1135024762163822678))) (node (node (node (lf 2885804043) (lf 122610043633734) (lf 2885804043) (lf 2885804043)) (lf 138551150198964) (lf 1056879) (lf 9150395792063801491480)) (node (node (lf 972878684850667668) (lf 101159633616908) (lf 972878684850667668) (lf 972878684850667668)) (lf 16711884953) (lf 3522881) (lf 981870486714171420)) (node (node (lf 1342104577746755594) (lf 9002857885863061717048) (lf 1342104577746755594) (lf 1342104577746755594)) (lf 16577781927) (lf 981891931351760920) (lf 1135009369000722476)) (node (lf 31339772813353) (lf 9298276040563618513076) (lf 1135014320695902262) (lf 122609640030216))) (node (node (node (lf 12013723795) (lf 101158827950088) (lf 12013723795) (lf 12013723795)) (lf 1630403) (lf 8658067569) (lf 963853890657894424)) (node (node (lf 51129237069845) (lf 9002812830075578630164) (lf 51129237069845) (lf 51129237069845)) (lf 1826911) (lf 3440987) (lf 7516553256)) (node (node (lf 102816619602099) (lf 118760543928388) (lf 102816619602099) (lf 102816619602099)) (lf 1958123) (lf 1135014318951071772) (lf 1116991671688085556)) (node (lf 66524816023593) (lf 13872528070710259515496) (lf 138551552344128) (lf 122605479165972)))) (node (node (node (node (lf 1597579) (lf 122607492431922) (lf 1597579) (lf 1597579)) (lf 1126003273486385306) (lf 9445854497302812360888) (lf 702645111196188696)) (node (node (lf 12147957909) (lf 1044928579017981960) (lf 12147957909) (lf 12147957909)) (lf 12470512451469747699730) (lf 3178773) (lf 85766202294300)) (node (node (lf 6509830173) (lf 9003056034351061729318) (lf 6509830173) (lf 6509830173)) (lf 1990887) (lf 3408249) (lf 117653516058664)) (node (lf 64325524299797) (lf 16577896691) (lf 107214597963820) (lf 7516979264))) (node (node (node (lf 4764803079) (lf 1004418178241675324) (lf 4764803079) (lf 4764803079)) (lf 35738221912093) (lf 2072701) (lf 981868287690637336)) (node (node (lf 14429905047) (lf 1098987168514752520) (lf 14429905047) (lf 14429905047)) (lf 12618104422856248573974) (lf 3162419) (lf 837755299040804892)) (node (node (lf 15503646887) (lf 118758664912938) (lf 15503646887) (lf 15503646887)) (lf 2007269) (lf 3539327) (lf 837768490630152236)) (node (lf 93696104730989123407757334) (lf 139104933028083) (lf 107214463828020) (lf 138546787516512))) (node (node (node (lf 9887652997285959254020) (lf 122609640030282) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 138551150149788) (lf 115457138689183988937637950) (lf 819738701508034584)) (node (node (lf 6107144219) (lf 101161244229644) (lf 6107144219) (lf 6107144219)) (lf 104576584825608357357961242) (lf 3293509) (lf 9150548916650155622428)) (node (node (lf 1053944578863022218) (lf 8560181064089500958776) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 8121098345) (lf 1135014318682636312) (lf 136347495432236)) (node (lf 35737953558553) (lf 16712130803) (lf 107214866743354) (lf 134155384815624))) (node (node (node (lf 14161436819) (lf 127550328242184) (lf 14161436819) (lf 14161436819)) (lf 5839118407) (lf 8658034785) (lf 9150566928849641881624)) (node (node (lf 51131384569869) (lf 972878684514353172) (lf 51131384569869) (lf 51131384569869)) (lf 778319) (lf 3375457) (lf 98960341893160)) (node (node (lf 8929061900174174208146) (lf 1044953874094161990) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 2072805) (lf 107214597963816) (lf 1116991671688233012)) (node (lf 136901614297269) (lf 136905775554777) (lf 117660831187030) (lf 122610043224084))))) (node (node (node (node (node (lf 9518817189505810874372) (lf 122606687125542) (lf 9518817189505810874372) (lf 9518817189505810874372)) (lf 136351858458776) (lf 141303956283625) (lf 10939662432)) (node (node (lf 10182836931263069331474) (lf 1098959680723648520) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 1035945575395639430) (lf 17249050873) (lf 9298275989428408090648)) (node (node (lf 12617752730) (lf 9003056024455457079316) (lf 12617752730) (lf 12617752730)) (lf 12987084341976450695200) (lf 3514795) (lf 1135006070465789992)) (node (lf 64325255864371) (lf 1958119) (lf 13086867496) (lf 102259816398906))) (node (node (node (lf 1409359877) (lf 1044957721042681906) (lf 1409359877) (lf 1409359877)) (lf 35738222026781) (lf 2056315) (lf 810731499300388888)) (node (node (lf 6641530511650192507012) (lf 118759604289544) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16443449555) (lf 3490073) (lf 1116978477548273692)) (node (node (lf 1400995) (lf 828755794891046954) (lf 1400995) (lf 1400995)) (lf 1925283) (lf 3539321) (lf 138546787123240)) (node (lf 134702859460787) (lf 16577880243) (lf 119859854393388) (lf 1117012562409111630))) (node (node (node (lf 13356032135) (lf 122609640030276) (lf 13356032135) (lf 13356032135)) (lf 68723570810909) (lf 14020102025499227422780) (lf 6862999526919656341528)) (node (node (lf 10330428900450345598984) (lf 118757188075532) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 8191327264458147414166) (lf 3522875) (lf 963856087936139292)) (node (node (lf 7046766631) (lf 972878686527619122) (lf 7046766631) (lf 7046766631)) (lf 16040927463) (lf 878300893584719896) (lf 100059853537324)) (node (lf 828762948696850582) (lf 16980582645) (lf 1135014320561684532) (lf 122606955347976))) (node (node (node (lf 5301723143) (lf 14967046236) (lf 5301723143) (lf 5301723143)) (lf 96718788228421268288241696) (lf 2056439) (lf 83569326686232)) (node (node (lf 14698127515) (lf 127550328700940) (lf 14698127515) (lf 14698127515)) (lf 137453853434010) (lf 3342667) (lf 1134992876326748188)) (node (node (lf 1400999) (lf 118759872823356) (lf 1400999) (lf 1400999)) (lf 136355080093924) (lf 878301993364799516) (lf 138546787516460)) (node (lf 35737953542185) (lf 16577880247) (lf 119859854393408) (lf 127558314950668)))) (node (node (node (node (lf 1597573) (lf 122610043371558) (lf 1597573) (lf 1597573)) (lf 103916399648923) (lf 136905641238713) (lf 136352529055856)) (node (node (lf 10268876947) (lf 118758396182536) (lf 10268876947) (lf 10268876947)) (lf 7046995977) (lf 3285391) (lf 963856087935942684)) (node (node (lf 86441664369572614215221262) (lf 8560118003799113007142) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 13060808272824844976194) (lf 3457393) (lf 100063074762792)) (node (lf 64324987412501) (lf 1657395039200723048) (lf 10939531304) (lf 1135009369000771642))) (node (node (node (lf 4630618117) (lf 1004411580903374904) (lf 4630618117) (lf 4630618117)) (lf 68723570860085) (lf 16980599027) (lf 83569326489624)) (node (node (lf 10268893331) (lf 118759872757768) (lf 10268893331) (lf 10268893331)) (lf 16376332498) (lf 3227941) (lf 7896017197248293535772)) (node (node (lf 1315106069726691332) (lf 8560118005998136262698) (lf 1315106069726691332) (lf 1315106069726691332)) (lf 7047258181) (lf 3391869) (lf 119853210615848)) (node (lf 134702859460757) (lf 9224480056519836713138) (lf 136352529055788) (lf 9298140915524447191126))) (node (node (node (lf 1138699) (lf 134155384815684) (lf 1138699) (lf 1138699)) (lf 139100906021021) (lf 17249050813) (lf 8043591147639215128600)) (node (node (lf 119309428007061) (lf 93463454760972) (lf 119309428007061) (lf 119309428007061)) (lf 16711885015) (lf 3440961) (lf 1116978477548437532)) (node (node (lf 7046897705) (lf 9002902918560800620594) (lf 7046897705) (lf 7046897705)) (lf 16040911047) (lf 107212584779800) (lf 102261024309292)) (node (lf 1107986125593821334) (lf 16980549861) (lf 100066497658934) (lf 14965833736))) (node (node (node (lf 5570453523) (lf 1099005867393450088) (lf 5570453523) (lf 5570453523)) (lf 581699) (lf 2023647) (lf 963853888912998424)) (node (node (lf 14698373275) (lf 6936777493816350752788) (lf 14698373275) (lf 14698373275)) (lf 68725987057693) (lf 3277139) (lf 4295327784)) (node (node (lf 32439284441139) (lf 8560181066288524214332) (lf 32439284441139) (lf 32439284441139)) (lf 16644907236) (lf 981891931620196380) (lf 9150422829054728552500)) (node (lf 66524279119913) (lf 9150697582724241866934) (lf 13087146048) (lf 1004400583371014164)))) (node (node (node (node (lf 1597575) (lf 122610043404330) (lf 1597575) (lf 1597575)) (lf 138001260044443) (lf 141303956054201) (lf 702645109048705048)) (node (node (lf 99516339658901) (lf 93463052107784) (lf 99516339658901) (lf 99516339658901)) (lf 12322920488879339913230) (lf 3244301) (lf 1134992876326158364)) (node (node (lf 14899429526) (lf 8560181054193896308774) (lf 14899429526) (lf 14899429526)) (lf 1876163) (lf 3277173) (lf 102262098051112)) (node (lf 64325255864341) (lf 7852679219) (lf 138551552344104) (lf 119853210615872))) (node (node (node (lf 1212549) (lf 1099000916973879352) (lf 1212549) (lf 1212549)) (lf 35738221977645) (lf 16846315707) (lf 810731499300421656)) (node (node (lf 12282159251) (lf 127550328700936) (lf 12282159251) (lf 12282159251)) (lf 16376332436) (lf 3162407) (lf 9297969746852769595420)) (node (node (lf 1324114368224616454) (lf 1044928579018194986) (lf 1324114368224616454) (lf 1324114368224616454)) (lf 827461) (lf 3383707) (lf 138546787385384)) (node (lf 1098981675520925844) (lf 13724918087124272316468) (lf 837768497676632116) (lf 119854284406874))) (node (node (node (lf 5033517067) (lf 122608834805830) (lf 5033517067) (lf 5033517067)) (lf 1135011022429913244) (lf 1007735) (lf 9297969744653746339864)) (node (node (lf 118759605084310) (lf 101160036270092) (lf 118759605084310) (lf 118759605084310)) (lf 136354006220952) (lf 3547567) (lf 8043744272225569259548)) (node (node (lf 1342130966025822218) (lf 891813885987291192) (lf 1342130966025822218) (lf 1342130966025822218)) (lf 15503777959) (lf 89620398997528) (lf 5235015724)) (node (lf 31339772813337) (lf 8121147507) (lf 102265520652346) (lf 14967046152))) (node (node (node (lf 14161207443) (lf 4563501064) (lf 14161207443) (lf 14161207443)) (lf 1728707) (lf 8658067553) (lf 9150548914451132366872)) (node (node (lf 33537050976269) (lf 6936804515414115024916) (lf 33537050976269) (lf 33537050976269)) (lf 794719) (lf 3539291) (lf 136347495268392)) (node (node (lf 133602945179827) (lf 1098987168514752580) (lf 133602945179827) (lf 133602945179827)) (lf 2056427) (lf 10939105320) (lf 8043744285419708792884)) (node (lf 66524816023577) (lf 13872528070710259515448) (lf 10939531342) (lf 1004411578487455764)))) (node (node (node (node (lf 1335443) (lf 1004411580500721714) (lf 1335443) (lf 1335443)) (lf 1126002723126591642) (lf 9445854497302812229816) (lf 702645112269930520)) (node (node (lf 99516339626117) (lf 1098976173398310920) (lf 99516339626117) (lf 99516339626117)) (lf 12470512453668770955282) (lf 3277077) (lf 85767141818396)) (node (node (lf 4362346521) (lf 6789203553321033809962) (lf 4362346521) (lf 4362346521)) (lf 1892547) (lf 3424633) (lf 119852807749672)) (node (lf 7852171285) (lf 16846332147) (lf 102265520603180) (lf 138546787385408))) (node (node (node (lf 2617368583) (lf 122610043551804) (lf 2617368583) (lf 2617368583)) (lf 68723839311917) (lf 70926889558109) (lf 83569326522392)) (node (node (lf 7896026202252887867526) (lf 127550328750088) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 119311441748167) (lf 3424567) (lf 837755300114546716)) (node (node (lf 15503515783) (lf 1044928579018244138) (lf 15503515783) (lf 15503515783)) (lf 1892455) (lf 878287699444989976) (lf 98960341893164)) (node (lf 101717107957927) (lf 16712114419) (lf 107214463942708) (lf 127558314950719))) (node (node (node (lf 1206980094170578948) (lf 14967046218) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 532543) (lf 2105595) (lf 9150404799263056248856)) (node (node (lf 6107389979) (lf 1044936275599491084) (lf 6107389979) (lf 6107389979)) (lf 138003407855771) (lf 3342661) (lf 9298122869240100470812)) (node (node (lf 4094009387) (lf 8560235107285029503032) (lf 4094009387) (lf 4094009387)) (lf 66528037642281) (lf 89620666974236) (lf 138546787123244)) (node (lf 66524816023607) (lf 16712130791) (lf 1135009371618508858) (lf 122605478772748))) (node (node (node (lf 1220629) (lf 765693303332175880) (lf 1220629) (lf 1220629)) (lf 126458200121538) (lf 8658034753) (lf 9298140881439586730008)) (node (node (lf 103914386186389) (lf 8560117993903508357140) (lf 103914386186389) (lf 103914386186389)) (lf 1827035) (lf 3408225) (lf 98961281417256)) (node (node (lf 8929061901273685835922) (lf 9003056051943247773766) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 16913350884) (lf 102265520603176) (lf 1116991671688364084)) (node (lf 136901614297241) (lf 136905775554745) (lf 1135024766928781398) (lf 122605479362580))))) (node (node (node (node (node (lf 1106053) (lf 1004411579695415334) (lf 1106053) (lf 1106053)) (lf 1531963) (lf 141303956283609) (lf 13087146080)) (node (node (lf 10182836929063844724740) (lf 765703198936973320) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 7047012421) (lf 17249042680) (lf 85764860084252)) (node (node (lf 12617752724) (lf 8560054953404329705510) (lf 12617752724) (lf 12617752724)) (lf 1585337444088922144) (lf 3539297) (lf 100059853537320)) (node (lf 4094074931) (lf 1657395039200723048) (lf 117660831105064) (lf 102261024358458))) (node (node (node (lf 73733) (lf 1099000916571226162) (lf 73733) (lf 73733)) (lf 68723839311931) (lf 8389615707) (lf 819738698689347608)) (node (node (lf 3691192343) (lf 1044936275599491080) (lf 3691192343) (lf 3691192343)) (lf 14564352149) (lf 3440927) (lf 1134992876326191132)) (node (node (lf 1466531) (lf 7748461266753439596586) (lf 1466531) (lf 1466531)) (lf 1990851) (lf 3187075) (lf 6443089960)) (node (lf 134702322573461) (lf 16846315731) (lf 10939531308) (lf 981902372954128470))) (node (node (node (lf 108862792450183) (lf 14967046212) (lf 108862792450183) (lf 108862792450183)) (lf 68723570745373) (lf 16980599029) (lf 810731500105793560)) (node (node (lf 101715094462613) (lf 828753594659684364) (lf 101715094462613) (lf 101715094462613)) (lf 9076798002144061571222) (lf 3350935) (lf 981870486714056732)) (node (node (lf 57728185999399) (lf 9002839868166017318962) (lf 57728185999399) (lf 57728185999399)) (lf 16577798375) (lf 878301993096364056) (lf 963870381587218476)) (node (lf 1107986675685277862) (lf 139104933028021) (lf 878304194132918326) (lf 122607492284424))) (node (node (node (lf 1204243) (lf 127558315868264) (lf 1204243) (lf 1204243)) (lf 11806492703664705601568) (lf 2056431) (lf 83570400428056)) (node (node (lf 12550627475) (lf 1044943972181000204) (lf 12550627475) (lf 12550627475)) (lf 68725987057755) (lf 3359055) (lf 98959536521256)) (node (node (lf 1958059) (lf 103360267583548) (lf 1958059) (lf 1958059)) (lf 15638249700) (lf 878304192388087836) (lf 819754092523339828)) (node (lf 35737953542169) (lf 16577781975) (lf 10939531328) (lf 134155384815628)))) (node (node (node (node (lf 1138823) (lf 1044957720237375526) (lf 1138823) (lf 1138823)) (lf 103916399583387) (lf 136905641107641) (lf 1135043458626453624)) (node (node (lf 99516339626131) (lf 91265639432200) (lf 99516339626131) (lf 99516339626131)) (lf 180326886850568) (lf 3326211) (lf 981870486713860124)) (node (node (lf 1269911) (lf 8560136018197622521894) (lf 1269911) (lf 1269911)) (lf 1892581) (lf 3482023) (lf 1116992771199516712)) (node (lf 4094107701) (lf 202318730371176) (lf 13087014952) (lf 138546787237952))) (node (node (node (lf 172037) (lf 122607895134264) (lf 172037) (lf 172037)) (lf 33539064438813) (lf 16980599019) (lf 83570400231448)) (node (node (lf 10268893319) (lf 103360267517960) (lf 10268893319) (lf 10268893319)) (lf 14497235092) (lf 3260709) (lf 8043591149838238384156)) (node (node (lf 1315106070263562244) (lf 9002839863767970807850) (lf 1315106070263562244) (lf 1315106070263562244)) (lf 860261) (lf 3416479) (lf 1117012562409111592)) (node (lf 1098981675520925874) (lf 2007157) (lf 138549404860460) (lf 117655261151318))) (node (node (node (lf 2885787659) (lf 122608834658374) (lf 2885787659) (lf 2885787659)) (lf 139100905971869) (lf 16980549821) (lf 810731502253277208)) (node (node (lf 101165338640532) (lf 828760191729549324) (lf 101165338640532) (lf 101165338640532)) (lf 14564384921) (lf 3473729) (lf 1134992876326354972)) (node (node (lf 7046766601) (lf 9003056040948131495986) (lf 7046766601) (lf 7046766601)) (lf 16040911015) (lf 963859940656201752) (lf 102262098051116)) (node (lf 1515577) (lf 16980549813) (lf 107214598307894) (lf 122608834625544))) (node (node (node (lf 12013707411) (lf 81365202731016) (lf 12013707411) (lf 12013707411)) (lf 614467) (lf 1153058960071049438) (lf 8043744270026546003992)) (node (node (lf 8043618171440365453450) (lf 7305712375291212873748) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 1567320846489067610) (lf 3424599) (lf 119852807585832)) (node (node (lf 11289920813158069854226) (lf 1044953873423073340) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 1925227) (lf 107212853477404) (lf 1116991671687970868)) (node (lf 66524279119897) (lf 2039929) (lf 136352529055808) (lf 1004403881905946644)))) (node (node (node (node (lf 1204363) (lf 1044957720505810986) (lf 1204363) (lf 1204363)) (lf 1126003273486450858) (lf 136904835801273) (lf 7895909108658213191704)) (node (node (lf 10537345173) (lf 891806189405683720) (lf 10537345173) (lf 10537345173)) (lf 1728595) (lf 3293453) (lf 810733698323677212)) (node (node (lf 2214830105) (lf 1044953871946678310) (lf 2214830105) (lf 2214830105)) (lf 1876131) (lf 3309941) (lf 1135009369000722472)) (node (lf 4094074901) (lf 8255332403) (lf 98966985670700) (lf 119854284357696))) (node (node (node (lf 1105927) (lf 122608163520572) (lf 1105927) (lf 1105927)) (lf 35738221977629) (lf 16846250203) (lf 819738698689380376)) (node (node (lf 14429642899) (lf 134148203773960) (lf 14429642899) (lf 14429642899)) (lf 1761367) (lf 3162411) (lf 837755296893321244)) (node (node (lf 10847144912192706764806) (lf 891806189674348586) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 1908965) (lf 3441023) (lf 136347495825448)) (node (lf 1499191) (lf 13724936101522781798452) (lf 878304193998700596) (lf 1135026961187209306))) (node (node (node (lf 11476885643) (lf 1044957722384859206) (lf 11476885643) (lf 11476885643)) (lf 138551150198940) (lf 1007727) (lf 819738699360550936)) (node (node (lf 118759605084308) (lf 945857082320945164) (lf 118759605084308) (lf 118759605084308)) (lf 1794139) (lf 3178821) (lf 963856088607408156)) (node (node (lf 10994736881380184383498) (lf 118759604387896) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 9076870068535266164902) (lf 107212585041944) (lf 6442975276)) (node (lf 66524279136309) (lf 8121147479) (lf 107214866481210) (lf 14966030344))) (node (node (node (lf 12013756563) (lf 108856348868616) (lf 12013756563) (lf 12013756563)) (lf 1459221259480481796) (lf 8658067521) (lf 9298122867041077215256)) (node (node (lf 51129237020685) (lf 828743699860488212) (lf 51129237020685) (lf 51129237020685)) (lf 778331) (lf 3277149) (lf 138546786959400)) (node (node (lf 102816485367955) (lf 127557845188676) (lf 102816485367955) (lf 102816485367955)) (lf 1925291) (lf 13086588968) (lf 963869282746941492)) (node (lf 66524279021593) (lf 13872528070710259417144) (lf 13087014990) (lf 122605479215124)))) (node (node (node (node (lf 1597587) (lf 122607492481074) (lf 1597587) (lf 1597587)) (lf 1548349) (lf 9187586568371679461560) (lf 9150287705672744402968)) (node (node (lf 10537312389) (lf 846777889042399240) (lf 10537312389) (lf 10537312389)) (lf 14698602707) (lf 3293461) (lf 981870486713892892)) (node (node (lf 6509830169) (lf 6936804527508742930474) (lf 6509830169) (lf 6509830169)) (lf 1892515) (lf 3449251) (lf 6442975272)) (node (lf 103916265447603) (lf 16443662547) (lf 10939269164) (lf 136347495825472))) (node (node (node (lf 4765048839) (lf 1044957721713770556) (lf 4765048839) (lf 4765048839)) (lf 68723839311901) (lf 68727329235005) (lf 83570400264216)) (node (node (lf 1253401) (lf 127557845188616) (lf 1253401) (lf 1253401)) (lf 119311441649815) (lf 3522871) (lf 9150422815860589019164)) (node (node (lf 1035927981061849222) (lf 1098971775351996458) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 7047274567) (lf 107212584583192) (lf 98962489376812)) (node (lf 101717107957911) (lf 16980549875) (lf 981891933230809140) (lf 14965374984))) (node (node (node (lf 1206988890263601156) (lf 127558314950730) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 516155) (lf 2105591) (lf 9297978751853001097240)) (node (node (lf 10537361555) (lf 1098979471933243404) (lf 10537361555) (lf 10537361555)) (lf 137453853434066) (lf 3424585) (lf 981870488190664732)) (node (node (lf 3020251149) (lf 1044953873154637880) (lf 3020251149) (lf 3020251149)) (lf 7584161833) (lf 107212853018652) (lf 1135026961187029036)) (node (lf 31339772715033) (lf 16712130775) (lf 1135014320964337722) (lf 122606686879756))) (node (node (node (lf 29139004497941) (lf 801722100888010760) (lf 29139004497941) (lf 29139004497941)) (lf 117661100425350) (lf 8657969249) (lf 83570400690200)) (node (node (lf 103364630364308) (lf 9002839851673342902292) (lf 103364630364308) (lf 103364630364308)) (lf 1827031) (lf 3440993) (lf 98962489376808)) (node (lf 1482805) (lf 1957999) (lf 107214866432040) (lf 100063074844726)) (node (lf 101717040857240) (lf 136905775456473) (lf 119859854442586) (lf 1044957719029415956))))) (node (node (node (node (node (lf 1138821) (lf 122606687174694) (lf 1138821) (lf 1138821)) (lf 94905178124558541550600218) (lf 141303956283577) (lf 136352529055840)) (node (node (lf 10182836931262867980292) (lf 828753594659684360) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 4765294601) (lf 3162371) (lf 837755296490520604)) (node (node (lf 270351) (lf 6936804525309719674918) (lf 270351) (lf 270351)) (lf 876645) (lf 3162467) (lf 963870381587218472)) (node (lf 3557187605) (lf 202317723713640) (lf 119857706909736) (lf 102262098100282))) (node (node (node (lf 4630585349) (lf 1004406083345154104) (lf 4630585349) (lf 4630585349)) (lf 33539064504365) (lf 8389615675) (lf 83567179005976)) (node (node (lf 5838675991) (lf 103358656905224) (lf 5838675991) (lf 5838675991)) (lf 16443400341) (lf 3522847) (lf 6862999529118679597084)) (node (node (lf 3557138473) (lf 972878685990748202) (lf 3557138473) (lf 3557138473)) (lf 8929278100447367282850) (lf 3219847) (lf 981902372551442472)) (node (lf 103916265447573) (lf 16846315699) (lf 13087014956) (lf 981902374027870294))) (node (node (node (lf 2751668233) (lf 14966030404) (lf 2751668233) (lf 2751668233)) (lf 103916399665309) (lf 16980598973) (lf 810731501045317656)) (node (node (lf 119307280507029) (lf 1044926379994693644) (lf 119307280507029) (lf 119307280507029)) (lf 9076798002144061472918) (lf 3375425) (lf 85768349941788)) (node (node (lf 57727112241161) (lf 9002857882564526833714) (lf 57727112241161) (lf 57727112241161)) (lf 15638257863) (lf 878304192119652376) (lf 102258876825644)) (node (lf 1107986675685277846) (lf 16712114405) (lf 107214598045750) (lf 122607894986760))) (node (node (node (lf 3422724115) (lf 134155385634932) (lf 3422724115) (lf 3422724115)) (lf 11806492703664705568800) (lf 2056415) (lf 1116976278525181976)) (node (node (lf 12550627467) (lf 127557845188620) (lf 12550627467) (lf 12550627467)) (lf 53332555816989) (lf 3490127) (lf 100059182366760)) (node (node (lf 1958055) (lf 1044938474622844988) (lf 1958055) (lf 1958055)) (lf 136355080093924) (lf 107212853215260) (lf 9150404814656219037748)) (node (lf 66524816023605) (lf 16577781943) (lf 13087014976) (lf 1004393986301149204)))) (node (node (node (node (lf 1204359) (lf 1099000915765919782) (lf 1204359) (lf 1204359)) (lf 102816351084699) (lf 141303956185305) (lf 702645107706527768)) (node (node (lf 10537312403) (lf 1044926379994693640) (lf 10537312403) (lf 10537312403)) (lf 12175256455500754599946) (lf 3211529) (lf 85768349745180)) (node (node (lf 1826971) (lf 891803990382641190) (lf 1826971) (lf 1826971)) (lf 1925349) (lf 3506545) (lf 102258876825640)) (node (lf 3825639445) (lf 1990771) (lf 13087146024) (lf 981902372551442496))) (node (node (node (lf 4630683653) (lf 122610043519032) (lf 4630683653) (lf 4630683653)) (lf 68723570860077) (lf 16980599003) (lf 1116976278524985368)) (node (node (lf 12282175639) (lf 1044938474622779400) (lf 12282175639) (lf 12282175639)) (lf 134154915823764) (lf 3309861) (lf 810733701276532764)) (node (node (lf 1315106070263595012) (lf 891806189405896746) (lf 1315106070263595012) (lf 1315106070263595012)) (lf 7852564549) (lf 3506557) (lf 7516979240)) (node (lf 1098979476296319124) (lf 68727597867061) (lf 138551552344108) (lf 1117010363385905238))) (node (node (node (lf 5033271307) (lf 1004418178912763974) (lf 5033271307) (lf 5033271307)) (lf 103916332548252) (lf 1153060609606975676) (lf 810731503327019032)) (node (node (lf 118757524684948) (lf 846777889042399244) (lf 118757524684948) (lf 118757524684948)) (lf 136903762043033) (lf 3506497) (lf 963856087936253980)) (node (node (lf 1400875) (lf 972880885953560632) (lf 1400875) (lf 1400875)) (lf 16577781959) (lf 963877532842246168) (lf 1116994970222805036)) (node (lf 35737953558581) (lf 16443547829) (lf 1116999922186387510) (lf 14965882888))) (node (node (node (lf 14161191059) (lf 91262015340552) (lf 14161191059) (lf 14161191059)) (lf 680003) (lf 8658067577) (lf 963853889584152600)) (node (node (lf 1286173) (lf 8560090972305744085012) (lf 1286173) (lf 1286173)) (lf 1567305453124927516) (lf 3490135) (lf 6442811432)) (node (node (lf 11289920815357093109778) (lf 1044938474623041596) (lf 11289920815357093109778) (lf 11289920815357093109778)) (lf 7181262891) (lf 1116999920441557020) (lf 1135006070465888308)) (node (lf 35737953443865) (lf 66528306077753) (lf 138549404860480) (lf 1004406080929234964)))) (node (node (node (node (lf 1335435) (lf 1004403883919212594) (lf 1335435) (lf 1335435)) (lf 1126003273486450842) (lf 9445854497302812360920) (lf 8043483061248158040088)) (node (node (lf 10268876933) (lf 93463454760968) (lf 10268876933) (lf 10268876933)) (lf 12470512453668972421186) (lf 3326221) (lf 837755296490553372)) (node (node (lf 4362346525) (lf 1044926379995136038) (lf 4362346525) (lf 4362346525)) (lf 1925351) (lf 3252619) (lf 5235015720)) (node (lf 7852236853) (lf 7718199347) (lf 107214463729708) (lf 1135026961187029056))) (node (node (node (lf 2617319431) (lf 122608163569724) (lf 2617319431) (lf 2617319431)) (lf 68723839311925) (lf 16846119099) (lf 83567179038744)) (node (node (lf 12282159239) (lf 118760543928328) (lf 12282159239) (lf 12282159239)) (lf 12618104422856248672278) (lf 3326251) (lf 837755297832845340)) (node (node (lf 12282290311) (lf 8560181056392919564330) (lf 12282290311) (lf 12282290311)) (lf 16443580645) (lf 3473791) (lf 138546787516456)) (node (lf 93696104730989123407855638) (lf 13724936103172250566708) (lf 98966985769012) (lf 136347495825504))) (node (node (node (lf 11409768587) (lf 1099000917913403462) (lf 11409768587) (lf 11409768587)) (lf 1135011022429913244) (lf 974959) (lf 8043600154838469885976)) (node (node (lf 3959660571) (lf 118759604289548) (lf 3959660571) (lf 3959660571)) (lf 51133398278219) (lf 3260741) (lf 963856089681149980)) (node (node (lf 12550758539) (lf 1044936275599589432) (lf 12550758539) (lf 12550758539)) (lf 1908841) (lf 1116999920173121560) (lf 7516717100)) (node (lf 35737953558569) (lf 8121147447) (lf 102265520914490) (lf 127558314950664))) (node (node (node (lf 14161240211) (lf 14495612936) (lf 14161240211) (lf 14161240211)) (lf 1630279) (lf 8658034801) (lf 981868288093667352)) (node (node (lf 51131384569877) (lf 7305739396888977145876) (lf 51131384569877) (lf 51131384569877)) (lf 778327) (lf 3318163) (lf 819754091852234792)) (node (node (lf 8929043885775664726162) (lf 1099005860212703300) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 2072811) (lf 107214463729704) (lf 981883681256456244)) (node (lf 101717107974297) (lf 136905775554793) (lf 136352529055822) (lf 1004418175557320724)))) (node (node (node (node (lf 7158066364012550996100) (lf 1004418177570586674) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 35738222026805) (lf 9445854497302006923448) (lf 9297861658262689251352)) (node (node (lf 12147990677) (lf 101159633616904) (lf 12147990677) (lf 12147990677)) (lf 16309215443) (lf 3326229) (lf 85768349777948)) (node (node (lf 6510092321) (lf 828755794488393770) (lf 6510092321) (lf 6510092321)) (lf 1990891) (lf 3473785) (lf 7516717096)) (node (lf 101716973740181) (lf 16443662515) (lf 13086752812) (lf 138546787516480))) (node (node (node (lf 11208417415) (lf 122608834625604) (lf 11208417415) (lf 11208417415)) (lf 33538661785629) (lf 14020102025499227619388) (lf 1134990677302935576)) (node (node (lf 31337759285257) (lf 127550328897544) (lf 31337759285257) (lf 31337759285257)) (lf 135804250415255) (lf 3359035) (lf 9297996768450533867548)) (node (node (lf 3825541159) (lf 9003056036550084984874) (lf 3825541159) (lf 3825541159)) (lf 7047274535) (lf 89620398571544) (lf 1116991671687872556)) (node (lf 101717107859607) (lf 139104664576181) (lf 107214464090164) (lf 122605478772744))) (node (node (node (lf 9887652997285959254020) (lf 134155384815690) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 516151) (lf 2105583) (lf 963853888912883736)) (node (node (lf 10537361547) (lf 108856349327372) (lf 10537361547) (lf 10537361547)) (lf 122060489244826) (lf 3162443) (lf 85769423945756)) (node (node (lf 33538124898317) (lf 1098997068683182136) (lf 33538124898317) (lf 33538124898317)) (lf 8121032745) (lf 107212853051420) (lf 7516979244)) (node (lf 66524279136297) (lf 16712130743) (lf 13086867520) (lf 14965833740))) (node (node (node (lf 83417800140907063963435012) (lf 828743699054886920) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 126457193447558) (lf 8657969217) (lf 1116976278525444120)) (node (node (lf 10537353364) (lf 9002857866071852417044) (lf 10537353364) (lf 10537353364)) (lf 1585337444088922204) (lf 3473761) (lf 98963563118632)) (node (lf 3825639475) (lf 7584211023) (lf 10939269160) (lf 1116992771199598646)) (node (lf 136351858475188) (lf 136905775456441) (lf 1117012567442522202) (lf 1004400584578973734))))))
set_option maxRecDepth 524288 in
private def p14893 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xc12170c0eb05c1276624183c30835145e239851693af0f9c0e549d5814e0f5415b4459870a142422c41b983c202941eb81b893a70d64397475d93a61d7417386a493a70b94175869c93a302e416449cf85ca187a4e6c11d01851d161ea83f280ef0294053874480e701dc0398112851b0d7414640fd813e03f24e5c1031186037c0ac49c9823608dc23a81e504c5271e0708112938b038410c46838d060b9433c44c188fa10941728442840f081c26084c892e3092c4b84625823e18921b5c0e112f10da61b4830d06d5270e0458097003d26e608c89b8936b1094221477b81720b1a3bcc0b1058d145e179851708811db615082b08a3b11cc28e476b84e60b7a171c0e905c51cfe00780a28e03125c26d46b18996097a32dc0d70cb5037606e80df003d14c63bc8531023e1db2298c5310ef1196e11889b48a631dec23e865b13861ac4380876d0e7e14c428888c309a21dac110862493871dec23e87010eda1cfc29882390a22134431249c1814a030a4b8c0e112e126fe1f0846c87470e8c23649bd899e14041824999847a26624ddc46902d126e6175847305e526de06b89b5884e081a4d9c475135307542218507099114d629a8388934f11fc4d34759822e0bac3ac42e1886e0b824d3c97d134b14dc1c449a1815e07224ccc47503a9264607182e288a3025407f438d81d610dc1714387871a11441c3497d822e1dc623f81d48cb71de43b6821d023e1c0424081d5099a1424298877a8c4b12040ea4539866e0d9a29bc4d10a2114d629583048a67128c26745318ee20d741bf838a8a5b0bcc295c5010a1d149624584d68a3b0bcc22185178a0e13ea1b1c33506c5144e03c83a902f11436312865a8a1704844d3450384b6269227bc02f1351139e1b789a089a700b44c84087805e021a133c4831331097e12d82668373097c0dc429984b625f2131c25b04c5098612d826084df09bc14c429784de0a5a085c4d30215134626984d08987134c26144bd89a612f2262c50309cd128e28184a28007131400144b1898a12c224bc4c5092d125627b84948a13143428544ed8a3a13b226ec51d09b9141e296852a898314b426044898a661222272c53309c913d6284851289d3142427a44938a2e124a185c52506150bde29282f6894f149427444598a6e1162252c53908b1123629a8458891314c422c430b8a0e0c2a085c4a70215121e252810a8007123400143038912000a17bc4870005081e12e820685b30bd416c42b785ee0ada15cc2f705710a4e17c8292851f09b4147429184da0a4214dc26f05350bce179830285ff0bcc17f430185e60c02382c11f0e0926c6240842c93370ea44cd499384d2264a16ec2fb05b9074609281d0827b048409e4159824605620bbc12502ed0a8613982a0850309c414042c985fa0b22163c2fd058d0b1617e82c482f704940bd4179824a05e213fc27104fd09ee138827a84fb09c413e42c185fa0b02161c2fd05850b8617d82e085bf0bec16f42e385f60b8a141c2710505263e17e898e932b04944ca4789818213f4250c51d094113be28184ee8977147425d474f8766136428a470d893a1452141c04306a60a0a382c2f309020c0a365c11f0eb10c1617983048d7b0d241b341c3815e070a32ac4fd0a37147428d46258caa1af431381db0c491af60f981e10e0919560fa81df03e2195232dc70d0cb51a8e3a786cb0d7a0884351475985e61204181899d03a91d3e3c4875904461d3a3bfc10d019912de26284b68e1b1dfc0f781d90e191dfe39081dd0efd196e32d862f03ae199a1a6c351069a11b23c4c22d04721e224bcc431042d25d612588c292e310c410c48c381c2040a0a8c04d02a10e061c18381064d055602681548ecf1d9c4ba828912e11d9e145828712f1194646b80bf11851906275849083a7074c32086510eca07cc3b3465183b207843b6464183a6194432081db0c8926be231845b083d26b608680ce89b313dc26c49ab821a034a24ec4f7093926a613480f51326021c26d849f898a127a294c3530a51269e19a8349085504ee232813b02d10996239825b023e08ec13249a588ea098a4d1c42b090611b2208c3ff082211b24d0c05302a512e629284b8933701e415041b784be06da216c25b133510ae216842b064d14a60908528933f0cdc2058362933b133c280c5030a01266e08f826693330f0c2274995875201e40bb40878316019c0434527865a04b2247c527091d25564aa833512b9255645184218516255220ec42108ba107213ac26904e912d64ca84b4932f0fa405c81c689bf137c4cac52509a9264e197802f04e92646198819b025d263e1f480b905892636043849b895a142424d498b87ee100c236498987fa103c2364981824a06944c04987872605b24c2c0af03ee03324c1c52509bd13ae29284b48917122c27544b38a4a12ca059c0b70166007a055c0ad0156007a294c043027912fe25f85330a51075612d826483a3067c0368176839f07440f381cf03c61c320e8c1d50efe074439041d583aa07ac38241d39306074c0f681d50ca9074e4c1877f03a6199a4c1c1e7039e079432d498180da0e7c0bb4945821a040a45bc285051622da4a0c945128206440bf8946928b06344a24941928225160cb8185128925064a0818912a125fe0f281e70aad21b6012802d005221b24bec11f04c5) (q (ReplayFast.packedGroup 6 0x2a44ea806109da121a147c86910d60cbc13a84d5094e0e4414d80690ffa0e5c411829709ae13d426d84b100c60bec14783b5076610f441e81a10eee04b40fa89de851f1f5c197827509aa129c1c8829b00d201940318297014e135c2748191051e10ec0be87fd00c602f417e89dd05de03bc14380a30c922152147c4e909ea0cbc17689df07610206152886480c7018c3f1407f8c860aaa031c28f00c62184151886480c71444434885d05ae01fc0878451109200ac027826d070a0bf417d87fd01ea01a43688081093209e4031428f90d221ac42e804f09ee0a3c23387fd01ea017c24a84af09a5119e27b828f10d601fc424832f04ea136c2588467025e064415580cb106113de0158848851f21ac03f82fd05f613dc424832f04ea135c27a828f10c209cc4cd8823013202541c98161031220f41da843904b10a3e4358849065e09d426a84a713062174027807f070a0a541c882d7051e0a6c1cb80651046026415580cb0a2a09e442a451582220bf4235828304f6072418c817689ef1ff442480f509ee264c41184db0c86127c43080690101119e17e82fb04e6266c411884900560cbc0c489ee81b7283426d406390aa09f401a82f680c3018403182f680ff043c17d886901b6185c07f851100fd03f61ba837a80ff21a406d886b00fe116407e87e30312208c233815d102a0824128446790d2119c28a82e50c75145617d863888cf21a417d80db00fe1164435867b0312208c321886102030b5c42e40fd90d2036c03f845910d6065c41e407f80fe1ff443482fb01b6027c30b407f90d621a417d80db0c2e03bc07e810f00f60404233817d033a208c0338393005a0cc403f8499093a12e428a816d076606d44fd446790d2036c435819b08b30bec4f340db8c8e119c30880ef01b61ff40168615087221a41c287bb10d60cc40cd864d0112191424e84810a2a11641ea83b68c23036c3fe861510d20bec323886b0336193432582e70c21191e22684668c870bf417d8a1481b7144443587e30c2a119c06d88690c86191c173864d0c76049c315464785f6192c31c81270c51190e308860f0312057441188150412093a06dc6471046119c3f1824b043a185407e81cd01b60624288886a81b70bec326864b0c86191431980db0852120408f815d040e098a323c4670fc6092c30a843900da05e41c7839f10d60cc4014864707da0ec428a84d904ea2122323c20301f9119e323846708c214442274649800a09f2323c61508ce11842278653107a06543fe461581fa119c2308615079a113a30ac17d0872067422681a7104621ac3fe806707260cc401680850e1a0ed222cc2f105f6192c32382e70c22092c321864f08520dfc22c40fd88c211ac07e841905fa192207ec86905f6185432980fd079a185e30b86570cee0bac33d465785ce0ba434040fd8c2a194c4188869021e03f4088846b05f609340d181c70cb2195c33081db079219e232cc2fb0cba198c32c81db079219fa32ec2e50cd219740ed83c90d05194e43482fd05f6193432582e50ca60f0c324c2d310c91856418818f0a571ff4288c2a910c90e1617e82fb070a20c4288866d0cde21a417382e50c2a19d432483c3079a14ac339464988ce118417e846b0832113c339824d0a5719240f3865e8a230e1441882fd05f621a433887fd0a221e9429586d505d21ec4355818f0ee914ae08784508a23043c22883850ce21ff443485110a561aae1c28671079a0bf417d81af0d172854158452b9062063c295467190d220c417e82fb012a026433885110a56064443583c30d160b9c3d481eb0e4d1a2e36c81eb0d1514ae17e82fb0ee60b9c35545118a220bf417d852a8ce3026441882fd0eea19c4154819110d519c623082fd08d6107c3d781eb0e5119ae08c842d05e514ae3d582e70db5144617e82fb05ca0bac369442d8a560e2a1c2c66b039a0bf408782fb10d20e1410e842d0f5a1e9c17384510dad10b617e83870a221344216879108fe0982216c2fd021e0bec4d8878f05ce1144361438590d21f8c17e810f107a040c07c86d50d9e1b0c36b8481085a0dfc29b83848cd7073417e866b0cde19c41bf847d0716144426889b10cbd273e4e787e2942f01bc1504a1584e6266a3f0c19b02591f763f082830fb9273e14587bc843310dc0758218935311d421289a8872b0e54213816e92f309244bc46178c2e273c30c413382f205ec0e481f703f20b4a01ec03d026527fe02789fe90fb06240cd887c94270d1c13f4a1182c20654079898d025d283e0648112941b127c0424a0b87d22742504c031025d281e014802510e514962928274940b280c1f949ef93de04ba1cbc06b072e0a6a501c4d10a45014608d825e807708f43a8400380a200ec0014a01825a27be4f784ae93ff0b5c14849fd8546107a4fdc3ed040127e616881fc93ef0aa420f49f5863e0f424f9c04d00b9126e0338187093527c6016818f017e126a029c05306de0a424f7c4d904e927b6118874680f301e41d4817a8927124c02e44ab809a017a249c4930955126e042849b0a4d27ae01689e9810a126c09649e78c9a192c172865293cb13d41d94489825e0ecc221c4f509590e9e077825284bb0974213848887470e9c1d143cb884e110a1dec3bd07960e024f1c3d507e1278605880ce93bf029c23c89dd823a276e06084a109fa) (ReplayFast.packedGroup 6 0x22e4460828511690a0602082bd050119c610581788c9b1cbc326871e8cdf11bc1d783f28cdb11e408e83048cc30794375465f837e04f232ec20d02b1196608d864c8caf047c030465584f20ae2329c11f0c99193e036817685331c144ce82988c9b12044de82988c9701cc1504649813206ca030c0610609191e1eb83f48c731954182422b845608dc10f875084571d1c115875a8c2b1bac37a82250dd11846391822f0e1d153e39b823b0e3d153639182450d1114ae03389868a4f1bd4342823d0dd514560178274893700b424d448d86861232181c32d060509b6016826c805700ac13a43f187d20fc2288c23912f913de0188a0689e7045c4cc429989020a620b7c16f101913c6128825909d3038410d439d86660e72271c3e90ef5138619b84090d79134e1a1834508d906de1eb81b68987011c0ee89cc8977010413e44b7821a03fa246c371066a0c9a245c34b04fd121e2438189030e2402243c8ed0336252a233c467129a066c47744678312061c481443d85160a1c48943a3874605e221dc11b01810fc64e880b905460b1a1d3c54d0a9e0c9a1cec03113dd0e5e2418416872b0f2420e438588f21d1219fc4d1136106e60dc818b02d909be253826e85b301a4033881e85370bf417d828f873a0a820dcc35703720a3c19c832d0546210c14d8069005a1f7c5088835089a0b64176817d031e061c4148819081a0cf61cf83d085db00b44c6812c85b303d4423429b851e05343e5428f850a05b2136c18f025905be0b68285100505b61ab816d004209b20b6c28f02de0a6c17e838502da0a0c145883e851f01a4033833f05b20ea4176416d900a09c414d814d004a0cb409684ad09ea0bf44f889e9051e02f416983ed081a05b419e83b2870b05bc14d817d0336063c0c3816d051e0bb4206836f0516200a1b7c1bb03fd0cfe17e82fb00ca01a415082d8867b0bf417d839107260b644cd82ec861300c45004063867e0cf4031829a85db0bf417640638516018a181c14d02590bc6221812c85df00b404242ed90360a0c3ff42d985fa2024141884e85370bf43e682830f810a3e17e882b05062002136c2fd0fb9095e0dd819f03f906e615481a48357273c3ef41a580421f6a0c5c2851089060e0f280c10a66098a045c6e30f6a0b9c3dc408780da028a03fc1a704b101ae1ba81588043000c01087f105161efa02ec86707de20ba010c08700ba000c03f82a5004209a4195802b00d6022c42c885f072209d426a830b05fa0cfc19e880705062132045c0030656060c145808a830700ac4ff84df04e9022e15287d080d7021c02e807f0042000c152806b05161f42035c08700ba01fc010800300d60a2c3e7406b810e017403f8021000601ac14587d880d70c2402e808700fe00840158003065609d426a84a705ae0a6c032804f01b20dbc26b84f509b6125c1b6808b07620ecc21e819103060a2c3e287c90f8601ac104800702b1060e0c1800281170fbc0458183819604ce14587c681170fb417e82d280d70ecc0be80a301de016a02fc3ed05a5008600182fd1082212c01083ed07de017c414406385fa0cfc19e8803050620fa010c84b054a210c16b800308c211ac0458419004220fc14487ca8043032c152884305ae013c08882fd021e11ac17d828304f609f44018319000a00d400787cb0042051c0318819033e04cc051810304121bb40ae881080c709b406c806b00c5022e17e82fb0f461ea416982790132022c065883f0a6220a428a8183103101fe422805d00060cac015827509b612c4433818b0286149c0c4807f1041062e001828502df0bf4405828310a105b617e880f0506215a0aac2fd05f6285a085c06d02f1021e001884705161f5202fc0cb05a50176001810f00ba1fec3fa80ff009e042c0aa87f1065600ac13a84d509b6125c02f80f9010e1fba0aac17d065a00a409584af09b209d43f8412b865a00a4097410b80ba042c0b087ee82170ce4226815d01fa1fa206cc2d7072d021e22684a71306095c04387f705ae27fc1cb836f0fd608243f4408785461fe202ec2a910c6000c15382a9010e204c42d836f00ba210c16b89ff09c6138425b848b072e206406c810a80bb0dbc026832b005609d426a84db09d6125c06c815d00ba017c22681ab074d042e1cf806d034a05e206cc20502ba0552043c3750672000c06c82a70552021c08782fb0206042c4218841108e20d416b80f90d39042e014832d04ea0176014832d09b6125c2588a090256052c0a1810b009e0172085c837030a201c416881d03762602043c161020220ea001c0870fc6000c0b0815d107a2054080c37501e30ce406cc44d06f5021e001852b010e1f8c07a8868810f212419987e3005609d442487e30056136c24b805f009e2172040c3f10a361232001c0031091018e2458302800700c400140618caa0fd2001c00300c20404434400380c221ac197827509ae13d426a84b909b6018c3dd82fd05e20bec43082731336208c00180810ff9000e1c9849f065e09a40c5808700ce0ed41d9811501b20e540b7816d05d20b6411880a509e213cc25d84c3021606e400189b680c321ac197827509ae13d426d849f09aa12e413480630f760bf417d828f10c209cc4cd8823072621a443282a50ffa062c043806707660454078816d00c20bac1da406185fa0bc417d87a50f42))) (q (ReplayFast.packedGroup 6 0x126a29cc4090a71216617e885890a7055415548478692267a3eac8470faa0bf4145828700062164429480786320d92178c33105e2201a3a8c33506f5140e23a81e70a06132c3a884c8878f0bac08c851687770f1c1dd832690b30d1c13d4855865e00aa428c14b04d9213e1ef846c86a7010c1a94489925e24cc144889288cf032c233435386a609fa163c3e5058d0e96198848887430e941d0846c909b0d2409e439b87360e64236482f905e044a424c4810e690f661ed83d9064d07ee0fd89a08bdb0f7416584168a6714cc2f6483d83e626c241dc3dd058d20de1a7846c906b134c1b04831935a03fa411c3590dfd207e0908168902b26ec0e5428f85660a3c15645cf88ee173a400c0af01991ff61ac83f484c3280c13047a7863a1e9a3e7c37f02511ece186831706f51e861b9837a8f270f0c1cb477388f61cd608f88008e1f02bc10140898372000a041c47f134a0982000c0890002020a368c34706c919ae23e866a8d0f089434346b98d121c8c118870e8d3b11f4239879e8d231e6c17487928c9b1ecc3dc82e90dbd0e1e1ae83868c5b0f843d0461988ee1f3a0dbc1e1036d0c0e01283028a6f0fa4368436b84960daa221c4810e410ede22183b689d713ac0a68141122d14b64838141113912a623e852d0711124629b85ec89171bac31081f30de50e0645e8143111500de2348343006e19d413887b509160de400880410f420e02180c11d0601123e35c8618877f050448a43838d2208e437840498e3a1a3c11c86ee806f00dc02441298a6e1dc201bc24d043a0d0c01b87fd02ce04a4406837d08d20e0c40f82b91342030c38e870903b61cc2061c11f01850e0e39a871f0d3a07cc4d0862c82530d0c0b38037049a08741be880d0c9a04a438e81170d1d04a632980c382321a2202cc047018500de01b8049879a1d8a01bc1cd02ce0d0c1b8817d06fa0874126844d033a069c4368379070605941df8037009219cc2758331103a206c248805901ea21ea024c14d0ee500de436864d057202f401b8673066204b425784d900921bac32986ee80930cc413a8822806f00dc024848f095204b440a812889232074248881a8c9b207c32643bf84e2122c13d801105760efc19347f590ea0a1443c443d85160a1c4bd4037807200dc21e890e8ee705043b945378a6e1fd2416c6a10ead208e439815d1125016627b881b025e12bc24a8059009a013c44b481f903e14d4347481f8a6a269c38e44eb911a050c45f44e78282231a248c9f30922125427584af09ce04ac45d481d90360574404481b90de050c43c4815865a0cc4474815d127d02ae05580cc902320441004813836620460dd81b0901b2044406814b027e223a406c80d114920460a4814d0282242a407c1a7056520360a18886876b0e4c1da48099132050c442480787220ed2402c805115e050c444480582820534486434386861f2619a83648f0b228c0a089088d3b1a7439a474d8e5e1b2c38f46bb829a050448246198d761b1a15cc61905711aee3c2822d0ea90ae63e482b88d431d3435082210d75173e1ac838a8b8f171c2e743bf88ca11a41df45ed88fe097a2e3c5ed03e6171a400c9bd13611ffe14388e48a6b11f429a474b823e18962408305133a189235cc74b0d72088434f47fd88be11a43fdc3c508311fde1e2841a8e9b08e4111874c8e9708e4111874a8feb11fc1c446198f92046c08b86188b9f173c2ab463988f218e41c247e9821a015c055465b813e04121e5c3cb0cb51e960f387a48d8b0b9436247e3823e0c123eec47907aa01823edc09301991ebe04981b2842f05c43d782168faf0f5c0ed86768caf11ec32b47d1822e08d433b406f80de0aaa2f6c5c703b615122e7c5ed03b2173a3e7c47908f61e6233bc47b0ced1f2608f8119023a184a3ddc96d12c60a2c45547b5869609ea05bc0b700891e5e36682e70f2d152e2a5897f0a6207cc2a1454b8b7217b40f6854a8573198c08a86c682130f5413c810905711ec60b889790f5f04340e347ab852a0b8225fc28b10ed0f2e25f83ca877f0efc1d545c78a9607842e347a986860d923d3c01104fd1e9608b823504c51b4e0f386d28e73079429846978d2e1a5411187388d2f08d410f86968f231e440e547a383e627241d78a048f430a7c1624791821a086a3c7c37106f5091e070824702e2085a3b1c46508be113a32ac6a1047a1d8a121c2430d31168605486548b3309cc13885a114161662149c12504e60ea41934107820e0a4a29fc53f0a820c9a2d4c5a90b560c9a2d3c5a50b4e0c9a3c4c0af03f6034a3bdc35906be1bc2261c0a509851dd611d81f30a051d4628d85070ea119660f986588ea30ebc3a84773887a24423b3c23d0d3d0c063c483008d5705c44cb44878172072a233c467090e0a243554751887e114c1f9429985d608f414c4745823a10b2393c07b05611c360b889788e1705c44bc810d039506de05281b68dd308cc32946db84f20f5415c45198a0e146236cc47d06091b5e1ac842c8213042414946758ece19d236ac03104e910b623e842d06091b4e11a82988da302e40e44341806204b201ec341007919c603a86708d9f045c11e85028d8710541b446ab90fa220c0c3889a8d3b1c7c0ed870a8d0700fc09e468188f2018233dc0eb0435197e01f865e8cef098c50183f48ceb22f445b88b08ce7) (q (ReplayFast.packedGroup 6 0x7405182b505a609cc156410780c2006404085430a96006404085bf014e09cc23c811d0c72276c1d68726810309cc1e6887c80c305f403085550a96004c192831306420c6c374853e80c3029c0f683d5002611ec08d80610d6207b4250851b018206641f94061823611ec0f6827304c6060c265807b0a360fcc1d682b08033041c2d78081020e170c30680610ab20064192831307a209cc009847b023608cc393818280c30204083860d0b86004c0f3847b016217ec1ea8609023e01841af8592820f020408380130a960bcc0ef85310a86046c3ba84cf0a0216fc38282e5053216f443a856083bf020408380130a96077c189832507a209842ab89c9099e140417c856f10ea181c2ff82e50e090be600e800b04e603bc05182b084c311d417c82ff04c219ba17fc32506260c8418d827104e60f541eb83a71416151217cc11b0a050bce23a832506260c8418d85970a8216a42b587a284a707a40fa8530820f020408381df802608dc11d8596820f004c040832506260f4400e8273020e0b8443a817904a6077c4a082730556032c15841df8b7e1d642b04107864a0c4c04083d104e6077c083826f812a0ac20efc6cb0c0e16fc2fe825d03ce0ebc28785190cdd02a623989bd04c902060ef860d010202a42c9835f016217ec1ea847904de0fd4009833f0a4509be179859283bf02a404080b1013211cc0ef887504de16442c482e50b0a0f544c2857905fe13f427685a10b0509be43a826f0bfe0b9423980130e0a13fc284860b06ba0e241c5426f81020c4c18d835f06ce0bcc07780b1013202f40be801304de07dc08f86570fba0f5c2e4426f823e09cc4ad88fb00d2000432b87dd09320f4c13741df815202040ef855d0ade02c42b4801306be047c0f887dc83bf15c405482eb0b3d02a604080b10bf2182404c86070b1a181423789850b9a02a40ef87fd0a4213bc36d85f485e707c400940b1859a02c2164c35f0b190976138827307aa0f5c442408185e609742b6809f0c0a159c304860708de096c138827306b221ec43a82b105a617f41d68a0b05ea109404083d70b990976179860905e61554303846f04e209cc00985f5047a0e1417c84c70992141c3028567078e17f417082dd0bb21dac231825d021a0b241ea85f8878f0ba44da438583e61b3a179c3c7070a0bac239811905e6141426884f300250e161c28273088221f429d4441870a09cc220887d0add110622084a109fa19b2220c38504e209cc2208a0b0a2f0b4c2164441888207d40f085788883047413982b100f6027c06080a50ac50f1e2ac80190c1a04741c2827104e60aac158807b0cda13f425080c103c2174450582d2803309c413980a7014a00621c2c3c70c1a15641d684410a420e140fa859288831404336438588f209c413983f3070a0f5c00c43c7875a110428b80130b02157c139823d05320bac1e381f30846109416e85508b0309cc2b7823d05d60f1c211842505ba17fa2b5c3d507ae166228bc3ad0a2e11cc138827305d615ac29d856f0ed60b7408e810d08c60b242b483d500261dd40f98a048a2f004c139811f04761c1428b84fb0a0a108c212850709a20b742c0855088830eb443a844105ca168c2ff8551002608ec32c444188e616ac17f887508e613ec282850709a2110408e80130b0308ec3ba850f0bfd110643a8551084a160422045ab88e60c941898321063614fc2d5811d05e61414268883d0025168e43a82e50b4516e60f980128b3f1b2c00945818476004a1e3c3c70a2e047429d4571847a004a12dc25b0025159e1bf85f48a5f0c4c18d83648a4b24b40ae88dc8a1f109423a8440816309c413980b08683043c23640d980620ccc29280d8838b0ccc1a041b587be071209ac177036a04d2262c9430312257a216c313063609c41b2867487130dfc2fb427988c6116c20d412789061fda029c2d700a500662e88a0b0bf5004e00c80130be209e42ea8427024e159c43485e684f3006400985f10bd611c413982e10bc6159c1748127136a14bc28089b90bcd049e00980190be2159c122859e820f15ac3008570803300642ba85e28033004c2b385e705ce04642ef88870bd5004e13882730026282c2f085df0b0217ac1bf85e708fa0e24287835d04f21314083842c8027167c009801906420c6c2c0813d10ca25d40ac8169006e049c2dc486586260c841bd47ab90ca1eaa443c37f0951139e0a684e6910b173450585f888ef11dc303847d0c1511de23b84790c0921ee192831304e60ab443d82aa8c031824173860091070dfc29a456b8ad60ba417585fc8ad715b4172856a816302c4161487d813e0ac243dc09f07a115d6139842f05b9122e245857490eb038c3b541c782e2071a245c577046616021eec48b07b90f2e11883ca90df047408f866490d7079c329486985d6046428e476586e20dcc236441f83da1be21eec6ef0dd61a1414c86f487830c3c4fa43b988d2117c20f42cf87720f0419342c581620f7416782c489bb077c3b2428d8db213f426e828c890f02bc34143e987d2121a432c189032e066c47547ab8f56061c0ca89468f5723fc0c288f0856f1eac15b41fb87be07ea3fec3d50ff9218e0ec89c090c30c64188836690bf0bf44df4207866600aa0b9c1730405035e111897d01ae081a380c70100b52176091881e838f0f7c0e3485b8286) (ReplayFast.packedGroup 6 0xd40e482b3079a05b20d5c035101600842358111039204fc09a886703220cc4184884483170084088810f026a20ba0b6c111021e074c417413593022114410833302fe0c2201ac34906ca0cdc0dc4021804204c401a818b02da000c1a481ab0269062e01a81c50316000a0e2c02103560d2401a813483730c4419141ab8262211c04441358646018e1888364806b008409886c3000605b414482850f95008601a80030042102c1b4403583560cb401081b902860bf417d81c50546103416980bd10b600d4421806913d6065442082d70e561c6c435872c806b0cb40dc814300c60bf414286d506120a2c26a817d0f9a1f14259827d073e00d40078134838b01ec19682ad108a190c193830883570d5c01081a50552211414587d2833f0b94346415586460e3c433834b1089008601081ab02220bf423582fb02aa072c50a819f067e0aaa0aac15505561054065820082ab0cd440381548357008436182b282df0cc40c483b4804305bc001832d028606ac42587df004203d403d819b05620bb432183208357000c19682fd05f61b5426d84b1038a06ac3f2802100f61a2c19241ab833600840d5436793f207fa195c32b0a29036e4c9802f01b50d6e145800286970cbc3a786d4867f032c20a8202864f061c41043258336061c41240f781ee20e2191c85305650c860338818863b190c40c42c385f600dc241842f08da0b061bb837904cd02d616080b505850c6e35782e90eed0c4e38781ca85ff11f41c540418082044a17cc0dd01fd0bd6365871885e71414268883c859f08e436542c18582138c1f08176859311a422f841884e70d241b24271869620da005c00b059d09be00583ba81bb002c06e426780160f62055c00b0155098e00587e884c3002c246425f80160ef212ec00b1385096e005850a848f002c4d1421f801610aa059c00b0165007e005801e842f002c19341fb8d7620220f6c32d10a102b605680d28387120434e412186fe1d1208fc3c30405041e0c483930749030606085e5020e03042f981250242180c1bf858b023e046c2a98083039a075c0e185ca823f03042f9837f0252041e060821d03da175c2f282210b49030642e80c1043a07b4083859d0ba607ec11380370b6d041e0838221047608cc2ed80370b65041e2cd8225043e16b401b859481831d2c060885d06fa0484092831506460c742f487a706ca2034402835d0e8a03c42a4837b0cea00dc23385b68183217423285730afe030408f81070af5030606081ed042e161c10e855b05ce1b2a10dc09f01fd085e092812309d107ee2ce85ef045e174a0f6c12502460854232885c83bf139c40d41c7918a050443841af88e210fa075c099035d030607580c0836f11e4323416b87f21014236410988d2117c20b40c1824a048c21b821a8027004c453828912cd004e1438285115d002e084800b064a0c4c190831b0b4d002e00980c10015028e08d85330875002e0518313063605ac1b2800b0b1a159c023835d10f205840418012814704240518554833311f44ee41838512254a0b5c01301821812084c0130183002c424409391420a144524061850e0a2c4ac400b814601842aa806102d60304084801300c20734005821d047208cc110809303ae14f4245855d078a1eba049c10900c2024c21881830a76150c1238544830704240e6800b030616c42b081fb02c625c20c1c3c50c91024e00585470b6a17142b283c503f6024c40941098026047c03081cd001604240c185930ab2078c0eb86250b86174411080af038e17720c1c0130153047c054416b8e96004a084c0610181028e051800a8183002c21682d10a81028e168842c80c3004c03080a3023607942df85b5020e165a051c0a300c20734005831306360f7c009811b03de16341b2857d016203042c940a38146004a083c2210c49030611286248163120c3fd40a383b207bc2bc4081851624da030c01303b207bc030857880fb10c4124826680c3004c08d81ef039a002c1ef80610f62164c23a827300160b842c483df0f62164c2c7852f0b1a0c141e484fb0832141c22d8217043a1302030c01303de07942bb405187be072200ec37f0dad0066231844e8017004c005832506260c8418d85a90016181c24087e30a0a134408f81d50016006411982390a6202042b7400b8016007402880b10b0a004c0f8877280a309c413985171416007423c80130b8e1cd200ec00b003209c4139825d0bf2282c05885cd0aaa078423b86050ace00742b68051094614841fa835b0b1901460588555022a09c41398a0b0b9a029400c80c100f601f42df83cd056100762e685750bfa0bd412d825d064a007404085bf02ee0dac2ec842902d6129425e81b68017018400c800b014609cc009810700a216fa083c1e707aa15b416487d08147018400580190102041c1d685bf00260f5423d81e707e6147c28486050ace173a030c00b003211e403080130fc613f428d80a30212158408383ad13c60d7c2bb410988f21f8c28284d1023e079c12f410784e609ba051c4790fc61414268857501461e942de40a388f21f8c27c84e509fa13b417386d30b7604241bf85c080c309cc028c3cd01320ac2005c2b5003201840058543079a09cc16982aa8017002c25084cb0b72004c23d80508017006400583cd014e09cc2dc80130e4e10ea005c1070016)))) (q (q (ReplayFast.packedGroup 6 0x8fc12086cc81b7015432e40d181a2036a197c05502b10c8619a8320865b0cd41b187b30896111c07b408b81160bac17286dc865711a422f841a858f0d1c16340918122007a193c267082d0c9617586c48647113419c832182420dea18ec07905610c6e21b867a86130ce41e0837a86070de41bb82d88177003405d42fd85b2017217dc255006e093a179c2f30fea0a2c3ff42f787be07e4058413d890602fa034c06902790bce46f88e3051221ca178c1c100b902d64ca80b485df0dcc219821685db217c1f2821681b7036c15842e78ca221da16dc3530ce90b661f383e3042d0b0e0ac831f02f50abe1fd840700b90a6e1f5805c852b0dd410b40bb802a02ea146c20d049d09fe106805500d509c6060844b06ee0de406d821684db111c225805c84d71004209805c848f0914334421b806e1e3a031c12106f600dc03142138d9208b43c340818912084c040889484270a141438898838b099c20c4013802607144b041ed91ce12fc470406380c60dea0f0c46308b610620edc8110405074e2a6823904761a4a0e2c96b051622a20dcc951033623ca031c26700c506ae15e827c805b0cc401687e080fb094410d82548023003c008800d00fa0b0c07641a585b60d020c9c21302b1062e289838d1429060607380e5003d05fe455828712d105de057803c82db0bcc336416b823a011c146415583ee1f6a0a3c29d05c1051619986d4807f00fc01e413580aa00f2099c33504b61e82020c1cf0dee14c40ed86f8800300040204131800209c2095c00102d504860008764822700044c441118002283a087c001074503de000883481b700041d040d180020e6a05fc001109d02f600084d2811300044e34073800201ca034c00106990196000841080c70004123405f8002262a02ec00108d900f60008112807300041d0864a806b0004020827e804f124c09540238632018a010c37f0cd5000e002873e80031f54088846b0042008c000803d006a022415481310392000c01381e90315000e01a80230112000c010803910520cb40a18308807300842358111004600d40448131039200f41548003028a062a01ac001017a00f401a82fd05a6017401c819110cd00e602e802110660aac0c4803880bb0084011800300ba055201ec0270046000c00081a5017e1f2c19584db096207b2013c0211052008c09980028003008400080270f8d0006010846b0222008c01e8089026207240018143000206941548134800300842358111004600f404481310392000c0a1832d04da063c4f584af00ca127414d82d900020e7c0bb403d8046000c196803d0296017c03d818f09360ac4184831c80bf00f40138023034a017c0c887d880bf008c001803d029611ac010846108320cb417d830910960fbc2988099013e187433c82e70cfd00f601380210f8d00e63218816804f008c0018021004e0a2c41440278046009c0d2803505fa00f41698099007201a40c88023004e069401c805f000501a601180030a620fbc02fc28b109500f601180270006069401c832d006a0084088810f05f6034c02e86790cfe20bc43382e503220edc18140398046000c010811108d602241548131028e07240c5403580460084230846b13ee1062013c023004211842358027006a00e44fe8418807301ec0888021019a008c00182fd05a60a2c422403580460d6c42140278222008403d80cd0046000c14a80270112051c01a82d700460d6c42040358042044403d80cd05f618a2013c0230042118417e846b08320b4c1574023806a008c15480271096008441481910072009c3e5803500460aa442582a510860e44010882905fa00941988149025a12b427a805f076500e601387cb006a008c154884b054a210c010882905f6025404c802503220524178802f86360bac17286ac804f009c01a802305520344199802f0612064401e402f804e00d401182a9027e05243ec8191073a1f043de815d02c61f0a013c02100d20342011c023005e0ac4068802700720a1c3df4039804200e4034c2870f8d00e632180390326060441240398c8600e403382870f8900e60348039093213540428993017e1f62034c7c5104a02fc06d4039897200f41c980390a5500f614387d880730cbc4c980db09ae07844f24023804200bc158864301a209ac41487f1109620640c9806700461f2c01c80bf010a126417b8841009e1f7a017c03d004f008c01780270f7d008e3f880230f9500f607b87f1006a0a8c4218069004220a420480d105fa063c16980bd05de138424c8803096604fc01e40f7824205b419986d50612136c24f803508120cdc151802102220bf423582d30d7a218405e81c901ee05de177806505b2068c0bb416d824205f401a8409066e00840bf818f030e05b440b417f82fa00d4204833700421fb40bf87eb02db113419e4121804204840b687ed031a1fba0b6c18f032a209a090c03508120bf416980350546008405e84e10242136c24f84b1066604b400080f78fda04fc3f3400185de000403480f682430ccc13a40d1806a216441f802110560ccc018827509b612c4068826d06121fcc0c882a910ad03460108859105605243e6403580420444087882f006a0084088880b035603443fc816d027e063c1ab802108c211ac1b4841b0792116437e86fb02421bfa0b6c46b004227640d5811101a2) (q (ReplayFast.packedGroup 6 0x65208bc1b7022e186422141b7822e030c32983d7036e1c8208bc7310d1e1c743978359022d0b6642483d285371e3c3d9829a836f0c143ee84fd0e0e146c0db42c585d20bac395423b844208ec38a42ad8dda1bbc17286f484670c943cb40b589c602d20c2c3e7073d00be27581df100a061401780f90d6507ce184837703e508ae119822a852b048c14a400d801a0d6a14dc3d90f42121414d42ab871a10bc171806a847f1d8c3c74153809a12ac3208152844f08fc16f82270d6909063a0869505d61cf2119c233044e09043c5409d80ae023e04e808f003d07a60b0838a83730b7c3b4839b0e7506563db88490f3906360c681950371063e22e81e8831b063c0c6819111fd015e06f805680df0aac03782a08513111422480f680df01bc1594197855a0e34144414d8a260ac20a1c2fd040105060a181971182050448c4143832e05340a18890833f067c04e810485131a2c0d8401988ba0062067c263019d09e618981fe84cb065c0d74185830a201212dc3350da1091e05e8362816702cc0e54185830a065c44d814d129908de4568965051625ba0ecc1d904b60e5a104c2c5131e07fa08ec11d1105028e384862b0e5e1c7405280a283e7097c17e41eb83620ac41ea82ac83d3118c23482ec835f19cc21e8973051225da0c1c3b503061e6c12286c6830708ec11c86e082ff05fc0c1861282ff08e4123409382fe0184049419f928a0d340814127824e1b9411b86ea830708ec30f40d1859603443b6417f92ae060c44f4127824e1c8c1198702824f090411d86f881ab0bac0cf40d392ae053444f40ad82fe258a036c353024d017e02f80ad03d2034c20e8339135e0ee406080d5064e120c1ba806c81ab07a4069841d0672017c1dc89ab0f6603f41e3816881a7017c06a809901a602bc02081af03d30da402f833503d61e24056884d03d107ae091837501fa099c24181650836048402e41e982d20cac19b87a883cb21c40a688da817f1bbc42486ea80db02fc0b4405f83ca017c1ca806d03c9072616c81c883cb0da416d8369035e19d428681278a6e09ec25d834f039103b604f82b28143083c076406d80da017c19a812707b60d92048c0a1012105b629886fd0c4605b437c414b8a521a0c41d406d83ba1d4202fc05f03ce06bc1b4805f80da052c02f81af914610844ae405f87ee100c19b87a90242017a0a5c06d035e0e9c0a4814b117a0cdc13941af80da06bc37286fd0c461bfc08e86d90a0a13440f283c30e05079613286f8835f01b40f181af0c5607a4120874b0c4d06be1d681e50e3a0f0c0d782410e4506be0f2811d0e3e1c8c36c84fb0a6a141c22a81ae83d30f0c318406d83d607cc13c806d12aa0ebc35e87848337011c1ae88a480db0d144aa895f03d2066c26288f900da235c0ae892701fa08242258165021d0d16379877b06d2257213cc1e703e707ac195841d03ba0cd41bd8365068a09b20f5c1f303ce07ac0f441f3883a077413c81d90ea107ae4a7819712bd07a61b481e912b905e6038817883c707cc0f181ea87cb058c38543d9863e0f621e9c9d30e6106f60de820b00790bf6224844505f90d561ef835480e301c41e942138d42084c41640e381c603fa1ebc3d707c9048619c8121088a0dea1f4c6f910921bf20f9c73b0c6607bc37241e98a620d7c41141e383d2078c31b41eb8cc218820f3c1eb03ce0fa40f9873887d3107c39040bf817e01a21f3c24504721dba137c40704dd0f5e1af83d70f390f961eb871e838b120c0e241d98906113a0ebc1d703b1077618b830f06c9075e0eb874303ba18da1f1c38d04a90ede1db863687c3118c22d8416864f120c19343d986220dea1ebc35d06b21c821c7c303067f00dc136426f87f6048413742df85be1a5a11ac33f04690b7e119838e81d303a416f4155815e05520cac195032e23f21eac2191429002e005841a87a701d401e43d1873a255a1dec3d10779045e08b87d70cee0f5438343d18d7208f41118714877b1a4c3438688863b25b4455828912d10ab618e81b0851f0ab4039828e846f08dc37a42ed85da0172121c741077a1cea11ac23504861d6a1e4c2670f250a6614c873c878f121c01e43b5876a1d521e0c04504b90c9e1338327088a01721dfc2d3054a282a1d9c3b30c6d094612c808904a1075e0f781d70c6900ee111803a877b08f434a43bb83de21221dbc8490c750ed63b3876087030e040a683be876718fc11e860e846b08dc11a86a4827f052409f888885331cec3a082990d290ebe4ae814d1145009e0148026830303740c041d98dd618840ec86e6874f052409f888a874b1cf4424873a874718dc02386ea8743043402b80b2873f0cfc354823b0d650e6e11686a882bf207435d815f09cd0e3e11082390d4d0e2e467815d12390d56059801f007a01d40e5425380720aaa0f8c62b0e3a076438441eb84a607c40f181eb0ccd07c60f8853083eb0f941aa41f183ea07c4322435b80ae03740738254839f247c0ae88d08083073c020433d83460cf20c0c18104a90d5e12c8255033a0c6a117c35706b61ad411786cc87131ccc108c74b0e4506ae108826a800300040d5803c870b0fa41a984e283cf188c31381e70c5d0106020853103e213721b9c2cd13c10dae09b801e86b7088411d86be86af08e4122822d0f150aee15d82a0869b011406e433f8466) (ReplayFast.packedGroup 6 0x77c436835d008e22ec4598881009e00ac07a8700816f01f401782b906ea1d440b180b7071a095406140b780fa00bc15c80e501761d2c39787cf0e4901fe1ba875102c601f405b807f054a03a411940c38192201203fc0d3101a073403f88050186060a069c2ad03a60e2406a82c50d1d02de1ba875102c613ac03e802f0572039405d823707c602da05dc1d301ba08f437a40b78d960e244d4872a814706cc0d880ab02e2034a044c18f04ce0b4a03ec089005e01f41ba810b088e036c01e80b905a6059409e408980fa00bc1ba810b01b6092c01e806b01760afc0b2826c80fb0dd408580db0ea21ecc01e812301fe058c1408089016e023c0ab807c811303fc03d821d005e022440680e50e96028a044c08903f9042e1ba89ca82130ce40178375024603f41e1810902ca050a084c165067203f41e18449088a00bc1ba812305da0b4c02f410181e6112c223824d04920bec089824680f31094172851c803b0ae43518079091e0074109408b8116193207cc339051103ce19a87b306c2103c1fe832081db026c02f40e5805e039431340eb82d20dd409a815881cf08ec30a40e58e3e1c7408e8716817702ec09a4025912e0394012893d126224e4143828b126a24ec1a3853881cb039c072893a81cf225c145893081cb1b0c49c40259246009425784d9126221544654025866200940c88149025903861a487c881bf109c1188868819b080c38682008197040c06f80ca814b01b450540a182ba24aa037c05f061a0cd403780e106f203940fc83390212073418781ed01ce05a4066867501ba00bc13b803501b61eec1d98183014203cc0b580a4819b03ac01a80db019903ae40782e881cf14a433a40e586f203840378339066a203c01780e505b60e02072c0cd07b9038e27580f901b9038602f802f00de0ce419a820303fa0f84084813d04b2027602487ba80df017c19c80ed00dd022607f81a7020501be1bc8339066a0c54188830f061a00bc10181fd07c22644044803500dd02261ef810d01c20cbc1288089020a04dc04e409b805e07f204bc09b00650226044809681bb0374017860e81bb1a7c34283bb0d3101660538058814b00bc31086f10dce1bbc05281988017120c16083770015021e017817d031a25040818086814707c405140d3840206ac0bd40cd8f7605840f6406f89c601ba065c0c1011d032610980791106123a063c4570d01031606082c1072d02be225844706ee0bb2055c01502ea01aa050c6550ead01e603c80a10d6e088436040a1845a08e43c1409985be089c0c981b8812f05e40e5409593da1d6a040c3d7032a0b62020c1ad128201041f440798ea61a6c111874880e30154038820f058501860b382f0805f00bc04a8831005e025403c8155015e00cc1b9803d0182037409b8061008901e6017809500f21dfc2284079819200bc04a803300f200f406080dc80f3003c017809501c60dcc0828367049a06a415883d905410186082827b0f6a09441a7826c809308d4030402f809200bc02f4061830a090a024c049005e02644c282d1059a01e40c081b2809300bc024817700da0b441b4802f10020aa4057807901820444040813704ba039c030408193762682030c01304ca06e2024c2d1059a00bc1b480410092034c0ca880d114a0a0c030407980f2025c0504079805e02040608801019a00cc055826302ae040404c82b100f203aa050c02f00be031c01e4081805e017c16882cd10020da410e8080812f00bc4d582d106d200bc3bf89ab05a20b3404b8099021a087404080c101c902060208117101a0a0c049403981020574179402f8072042c06280cb005e0b1c3e4402f807203140658099012e042c3168209007a0a9c14e819703b21ecc05081ff03a2052c01740a189c60e141a980a10f76049c11a815f036d076601c8099018a025c085803d019608241538197053a1d8c00c879303fe07641b780a102d1076601c80cb0132025c0858209054e031401e819700321e4c3bc835304f1065e060825901ca112c2f681fe83271d1c1148698805f00bc09387ba822303040c9803c8217042c01c80c5018200f40c98039021604441b480cb0182065c20583ff03ba0d0c3a881d902d1065e062803d01320964127843101ce019412e81670089064e0b180550781044601c80cb0cea042e01c80c5007a033c0b28055021607740c98240821700e404c80c5007a033c14680c10196042c13d830d062e0f243dd8235030a0a62085c0390132031401e80cf0182015412e81ff04f60b7418c820f0215033e14187b502d100e601c89e10066030406782b3051e0ce415580fc80730304168811103ee0b3401c819703030f341e7829a80730b4408882cd019200f401981a904fe0ac40c0816703e612141ab803883e70cfc1a88270830305a43da8037008a0602072c24f041a0394073820b06d62052088c2d102220b8419c81f28243118c22d8120844f089c0dc411182220b441b480c9059a073415882e103160b8c3d583a505ba09f4174c2f302c2004a16ec13713ae0b72171c24f04b2111c225827f06060d040b3879085c30b440ff40a182ee01c405041178082045a16ec27b0089028602a80a08533073414c424180ca0da2119c2e102b210d416e41b7848213aa061c8490465012608b80490186212438c872107ae1f720cac35f06ba))) (q (ReplayFast.packedGroup 6 0x1cc00287b3000e021c32f801f007a04dc1008401034a0072002c003000200bc22584470045000e0b3800305f6081422f846906460d0c1be821d005e00040e68005002e020c37583a306ba07ec0ef88b31182054425a8854800b059c1be821d039a001401a800981060392002c343000207ec0ae81de80070dc422f84690646119400081670182000c1ec837b00de001c4c880050136069c004809705f212dc15882bb00890016002819d012e02ca002c08b09e1000e01780c102ce117c23483230002092c12681fd0406015c0018005011e00ca001c0c1005e0d541d080b300060532011c0c10052008a01ac71f0e5e00d41c1874a806b00d439b8043043a08944618712806b00bc035803480871d2c397403590921cba001c08d000500c6000802f08d20de41bb881f011100b600580be802f00bc31e87570de20eec3af400f843a271411540098012003a003c017000d00ae122811905d612a422a88688053120c160805c801700b40f4802d0052073c0ae89290016149407882a706da2494491820709be27fa005c029039e00b40ae89290016028402f885509ae13d426a84a702ba00ac018831907b210e4491816f12360ea4492828505ae248414b82b504f500c60ae82a5124a0a14490892301b2246c036807e80570e44152892480170cd400580f3065a111c3d481128017248c027885509ae13d426a8983005624944ff80d906da246c3a88125088e112c005402b9246260c01a836d063e0a4401882d50726285c015891a806b0cd43a88439088e112c0b780bd0526246a018c92313060ccc134829106160b5419d803107da0d8a018c33306960ec40c4843912360f6450a802b834201fc05a85370086284a014c02d039e0ccc038815d125200ac26d849701ea00a4012c02500b500b646b88c90062236446888c911a600b4038814509aa260c02982a511a900b646888dd1326136c258802d03ca03840e340318672234c46c812111a2056c1998031119e11341ec87b30f1e024c13a84d51306014c46a82a700e2019c46681a30ce2062c01a80b480cf00c4199827509b6127c0c3806705ce0212049c12b067a0a8c46680d911a9023607d803c811706f40bc40878826121203fc1a10c9d01f60e9852680eb039c308861480e321fc03888f511f60a2c43f407191ea0a1c12d88f680d70de41bb806b0786073400080c1038a0d0c139816880d7079c126865a80cb032c0824061805e080c0fe83df037e09b4128401b888a112400d805d0182097a00dc39901820ce422283c3005e0ddc00d818f01f20b4c33a4023804605a2028c1fd027205a2026c02f03c5008e030820080370ce422483770262085a006c1cd00362034006802f03ae058c2948039003703840e6805f004600bc006850d08120304000801b02d10096026804f004900360068139026e0304017835300a2027c01982f880a3058c0f187c90071003601781cd0a6e017c03682d300a206d425b800d013e20340118179049603ca01fc03f00d100ee117803a80ab046c431403b81ba00ec04a40418dae0d64063401b84c20b22007c01b001e023417c401d81a20aca006c0c1033d001e003800c802b05fc1d9400b86f203dc05e800a8003000403780fd0082042400c801500aa040c00e40158002042407e8065018a01c400a802f00d5007607e810900820064038800100ca031400a802f00ea0074035c06b07ca080200ec001021203f403280c500e200bc02a80cd003901d600080410f76019603880fd002a086c0208375000200bc1b4806504b610c419781030572032405640718002017a020c00106ea0054017812302ca017c02080fd04da0e3c1338200808300040374015800200bc00a816500be07f410183df04da010200ac015000203b200ac123021201c41bc8303002a0aac11f80b9000200bc02f82030906094a00ac02f06ea048c0b281630392072c1018483027a10c40358015021d01c6000804180de03f2000c07d011601fc0b18165021200bc091837905a602bc04985370082058c017807f00fa0b4c049853700e2028c0b281f50632048c1bc80af01160424000800900ea02ac043816c800305ec1078000812700bc03e82d302c6028c0b2807103ea0af4100820313ae05c4075407182460dd4017807f06f2022403e82d30212087c14a829f075601c40b9820080e301fc1bc82950212048c10f8375005e022403e82d3053e0eac05181630a6e143403880010125028e1b4807d811601fc0b2807d005e053c091848305820ae402e842308620324072874b0d1e1cbc06b8710811701fc0b1816500fa00bc05380a30116111c05b8415100a0ae406440b780fe05940b180a30116111c053807d005e0ae4064813f0a59028e0b180a300fa029c01782b902c6032403f81230402080c1b4838f1009029e084816502c601fc218808b005e029c10082030492006438540a782ca058c03f84310116028e1b4880c8117044c135880c80ff01f401783d906ea1d440b181650212053c03f808b09d602dc05180a70176039415c86cb08fe1ccc34789a907961cac0a3871081770bd439440a3843a012405183bc814f00bc15c80e50d9611fc3b887330d1e18ac26589a9079626cc05384ed0e561c4422982b6816f1bc42a7874c811701fc07e832906ea1d440b1807d005e02dc045861701a6) (q (ReplayFast.packedGroup 5 0x141e68007000a00dc001826d0062017a003c0030366017c1528001000a004401782d302fa0294286800b000d00160068017000a1ee400486df048a00bc33e81150f3211d40ea84cb094200d40f7804700b21eb400780550f0207e435582551139003e017867d006a011c0f787b706d20d7c00188a4801b00140048183005e0ae4006847f03aa04a4266837f0a120e1c392400d830600bc38e86c70cc60d7402387b30f9222bc45f8255071a1a42002c0050012005400989b909fa128401582eb059e037c3c3800d006a0914261877d02e2003c000831a802702a400986c8800b00240178019000a006c30f83bb0d99006e0048019005e0ae400a81c3060a13fc282850909a214441ae82ff06fe1e3200cc07d0421005600a86f50eb600bc1dd863e802b002406e801713720bac28284d109e61bac3a9835d0041004e01782b90026005401588830f19005644187528027220c3604005800a1d2c3cf400d805e005430d867d0eb21992004c65b0012000c02f800d005e027c000800b002e004c1ae88a502020412008c00309060f1400d82f70162078400c824d003e01a4008803e803f00dc00e401b806e006c00ec00102d1006e01b81330225002610e80088027011c1db400f805e21bc3cf80790f290026017803501ca1d2c315872502361f3a003c36901020f42002c0170dc608e43cf4003800200140b48353000200140b4802f00120804001800706d204e400781cd0572004c18e83bf05a60fc40ed40138426123c02086a2801f06ec0608001005e0854177812103b60efc037400980120004002816903f214a4007824104d619d2007c02f000600040028169000e00240fc8529001e04cc1f082cb08c6030422d801b00c607ac03d81cd06f2004c01d80150306086417480770eba0c02009c001000a05a400481f90a52000c09980128037000400281690266003c1f0802f000600240fc852905960fb40be80c1027607ac12b8091009613dc01c81af05e6041c1ce80271291003e09082ae8013000400280c1005e080c028826f0002001401780510f92080c0038003001209ac16580cf002602642188048801300bc0038001000a01443e4816903fa07041018003072e0272003c001000a05a4001802f000e07f409b8064800f000c32d4005800607340028007006a000423289c506fa003c03a8008801f006c3b14007800a0004001846501de059c1a1802f100a07ec0af81df09ee00940a98495060e12bc097817d0282047c007400580060d0c0b38005100a00040af80e303bd00161be802f039a00d415c849101c9000e001802f000205a442e80610352069c15880330566) (ReplayFast.packedGroup 1 0x419a827306860072000c00100060014017805f000e002c1db802d0336005a003c1e7009a0b2c0678038800b)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14893 : (runProg 6 (evenMask 217) (s14893,get4 s14893 0) p14893).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  intro h18 h36 h44 h82 h84 h86 h88 h96 h102 h104 h106 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u100 := (R u36 Z1818 36)
  have u38 := (R u102 Z1924 102)
  have u101 := (R u118 (R u104 (R u102 Z1953 102) 104) 118)
  have u98 := (R u118 (R u104 (R u102 Z1962 102) 104) 118)
  have u110 := (R u118 (R u104 (R u102 Z1964 102) 104) 118)
  have u70 := (R u118 (R u104 (R u102 Z1966 102) 104) 118)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u120 := (R u118 (R u104 (R u88 Z2901 88) 104) 118)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u87 := (R (R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96) u120 120)
  have u72 := (R (R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96) u120 120)
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have u103 := (R u104 (R u102 (R u72 Z2060 72) 102) 104)
  have u112 := (R u104 (R u102 (R u72 Z2071 72) 102) 104)
  have u71 := (R u87 (R u79 (R u72 Z334 72) 79) 87)
  have u8 := (R u72 Z353 72)
  have u68 := (R u104 (R u88 (R u72 Z398 72) 88) 104)
  have u80 := (R u104 (R u88 (R u72 Z399 72) 88) 104)
  have u23 := (R u87 Z1129 87)
  have good : Claims4 f s14893 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z6248,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z1445 u84 84) u96 96),Z3107,Z4708⟩,⟨⟨(R Z481 u42 42),(R Z6745 u68 68),(R Z481 u42 42),(R Z481 u42 42)⟩,(R Z1815 u100 100),(R u63 Z3274 63),(R Z5053 u112 112)⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z7144,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,(R (R Z2476 u40 40) u44 44),Z3762,(R Z5233 u84 84)⟩,⟨Z1291,(R u127 (R u87 Z2847 87) 127),(R (R Z4212 u84 84) u96 96),(R (R Z5647 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z6432 u44 44),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1502,Z3123,(R (R Z4921 u84 84) u86 86)⟩,⟨⟨(R u106 Z505 106),(R Z6820 u68 68),(R u106 Z505 106),(R u106 Z505 106)⟩,Z2135,Z3434,(R (R Z5085 u86 86) u120 120)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z7425,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,(R u113 Z2535 113),Z3863,(R (R Z5266 u84 84) u96 96)⟩,⟨Z1320,(R u113 Z2952 113),(R Z4292 u86 86),(R (R Z5828 u103 103) u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z6540 u98 98) u101 101),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1518,Z3200,Z4966⟩,⟨⟨(R Z588 u44 44),(R Z6882 u68 68),(R Z588 u44 44),(R Z588 u44 44)⟩,Z2236,Z3591,(R (R Z5140 u96 96) u103 103)⟩,⟨⟨(R u18 Z973 18),Z7567,(R u18 Z973 18),(R u18 Z973 18)⟩,(R u49 Z2610 49),(R Z4060 u86 86),(R Z5339 u86 86)⟩,⟨Z1376,Z3002,(R Z4412 u120 120),(R Z5968 u68 68)⟩⟩,⟨⟨⟨(R u15 Z315 15),Z6664,(R u15 Z315 15),(R u15 Z315 15)⟩,(R Z1628 u24 24),(R u127 Z3251 127),(R Z5007 u96 96)⟩,⟨⟨(R u79 Z647 79),(R (R (R Z6996 u44 44) u70 70) u98 98),(R u79 Z647 79),(R u79 Z647 79)⟩,(R Z2344 u110 110),Z3666,(R Z5189 u112 112)⟩,⟨⟨(R u18 Z1093 18),(R Z7688 u98 98),(R u18 Z1093 18),(R u18 Z1093 18)⟩,(R (R Z2694 u100 100) u120 120),Z4136,(R (R Z5414 u86 86) u112 112)⟩,⟨Z1404,(R u127 Z3056 127),(R Z4532 u96 96),(R Z6068 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6272,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1478,Z3111,(R Z4720 u112 112)⟩,⟨⟨(R Z485 u42 42),(R Z6768 u68 68),(R Z485 u42 42),(R Z485 u42 42)⟩,(R u36 Z1828 36),Z3323,(R (R Z5062 u84 84) u96 96)⟩,⟨⟨(R u15 Z735 15),(R Z7338 u44 44),(R u15 Z735 15),(R u15 Z735 15)⟩,(R u49 Z2518 49),Z3823,(R (R Z5243 u84 84) u112 112)⟩,⟨(R u18 Z1297 18),(R (R (R Z2883 u24 24) u40 40) u54 54),(R Z4236 u84 84),(R Z5661 u96 96)⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R Z6456 u98 98),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,Z1506,(R u63 Z3140 63),(R Z4932 u84 84)⟩,⟨⟨(R u15 Z531 15),(R Z6830 u68 68),(R u15 Z531 15),(R u15 Z531 15)⟩,(R u106 Z2178 106),Z3489,(R Z5104 u96 96)⟩,⟨⟨(R u18 (R Z885 u17 17) 18),(R Z7430 u110 110),(R u18 (R Z885 u17 17) 18),(R u18 (R Z885 u17 17) 18)⟩,Z2541,Z3873,(R (R Z5299 u84 84) u112 112)⟩,⟨Z1327,(R u113 Z2958 113),(R Z4306 u86 86),Z5855⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z6560 u98 98),(R Z162 u8 8),(R Z162 u8 8)⟩,Z1533,(R u118 Z3214 118),Z4973⟩,⟨⟨Z601,(R Z6934 u70 70),Z601,Z601⟩,Z2241,Z3615,(R (R Z5145 u96 96) u120 120)⟩,⟨⟨(R u18 Z984 18),(R Z7594 u98 98),(R u18 Z984 18),(R u18 Z984 18)⟩,(R u113 Z2624 113),(R Z4078 u96 96),(R (R Z5355 u86 86) u103 103)⟩,⟨(R Z1392 u95 95),(R u106 Z3007 106),Z4448,(R Z5988 u68 68)⟩⟩,⟨⟨⟨(R u1 Z415 1),(R Z6692 u110 110),(R u1 Z415 1),(R u1 Z415 1)⟩,(R u49 (R u1 Z1669 1) 49),(R u127 Z3257 127),(R Z5011 u96 96)⟩,⟨⟨(R u79 Z659 79),(R Z7035 u70 70),(R u79 Z659 79),(R u79 Z659 79)⟩,Z2358,Z3697,(R (R Z5196 u84 84) u86 86)⟩,⟨⟨(R (R u87 (R Z1181 u71 71) 87) u95 95),(R Z7700 u44 44),(R (R u87 (R Z1181 u71 71) 87) u95 95),(R (R u87 (R Z1181 u71 71) 87) u95 95)⟩,(R (R (R Z2698 u84 84) u100 100) u120 120),Z4168,(R Z5521 u96 96)⟩,⟨Z1408,(R u127 Z3063 127),(R (R Z4542 u96 96) u120 120),Z6112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6312 u98 98),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1491,Z3115,Z4907⟩,⟨⟨(R u106 Z495 106),(R Z6778 u68 68),(R u106 Z495 106),(R u106 Z495 106)⟩,(R Z1896 u38 38),Z3372,(R (R Z5070 u84 84) u120 120)⟩,⟨⟨(R u79 Z753 79),(R Z7359 u98 98),(R u79 Z753 79),(R u79 Z753 79)⟩,(R u113 Z2527 113),Z3832,(R (R Z5254 u84 84) u112 112)⟩,⟨(R u18 Z1303 18),(R u49 Z2920 49),(R Z4248 u84 84),(R (R Z5739 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z6484,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,Z1510,(R u127 Z3154 127),(R Z4936 u84 84)⟩,⟨⟨(R u79 Z545 79),(R (R (R Z6843 u44 44) u68 68) u98 98),(R u79 Z545 79),(R u79 Z545 79)⟩,(R (R u106 (R Z2187 u98 98) 106) u110 110),Z3496,Z5113⟩,⟨⟨Z917,(R (R Z7445 u98 98) u101 101),Z917,Z917⟩,(R u49 (R u18 Z2550 18) 49),Z3880,(R (R Z5308 u84 84) u112 112)⟩,⟨(R Z1339 u82 82),(R Z2986 u42 42),Z4372,(R Z5859 u112 112)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z6584 u44 44),(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1548 u86 86) u96 96),(R u63 Z3234 63),Z4977⟩,⟨⟨(R Z614 u80 80),(R (R Z6972 u70 70) u98 98),(R Z614 u80 80),(R Z614 u80 80)⟩,(R u106 Z2284 106),Z3619,(R Z5167 u103 103)⟩,⟨⟨(R (R Z1044 u17 17) u23 23),Z7642,(R (R Z1044 u17 17) u23 23),(R (R Z1044 u17 17) u23 23)⟩,(R u113 Z2635 113),Z4104,(R Z5362 u86 86)⟩,⟨Z1396,Z3013,Z4468,(R Z6008 u68 68)⟩⟩,⟨⟨⟨(R u65 Z446 65),(R (R Z6719 u68 68) u70 70),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u113 (R u65 Z1701 65) 113),(R u63 Z3266 63),(R Z5044 u120 120)⟩,⟨⟨Z678,Z7106,Z678,Z678⟩,Z2401,Z3737,(R (R (R Z5205 u84 84) u86 86) u120 120)⟩,⟨⟨Z1262,(R (R Z7736 u44 44) u98 98),Z1262,Z1262⟩,(R u118 (R u113 Z2727 113) 118),Z4188,(R Z5564 u103 103)⟩,⟨Z1412,(R Z3092 u44 44),(R Z4552 u96 96),(R Z6132 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z6412 u98 98),(R u65 Z30 65),(R u65 Z30 65)⟩,(R Z1497 u95 95),Z3119,(R Z4917 u112 112)⟩,⟨⟨(R u106 Z501 106),(R Z6790 u68 68),(R u106 Z501 106),(R u106 Z501 106)⟩,(R Z2107 u42 42),Z3412,(R (R Z5077 u86 86) u96 96)⟩,⟨⟨(R u15 Z762 15),Z7396,(R u15 Z762 15),(R u15 Z762 15)⟩,(R u113 Z2531 113),Z3859,(R (R Z5262 u84 84) u96 96)⟩,⟨Z1307,(R u113 Z2940 113),(R Z4264 u86 86),(R (R (R Z5747 u96 96) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6512,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1514,Z3177,(R Z4947 u86 86)⟩,⟨⟨(R u79 Z557 79),(R Z6855 u68 68),(R u79 Z557 79),(R u79 Z557 79)⟩,(R Z2214 u44 44),Z3553,(R Z5134 u112 112)⟩,⟨⟨(R u87 Z961 87),(R (R Z7463 u44 44) u101 101),(R u87 Z961 87),(R u87 Z961 87)⟩,(R u118 (R u113 Z2572 113) 118),Z3886,(R Z5328 u86 86)⟩,⟨Z1366,Z2992,(R Z4380 u96 96),(R (R Z5870 u112 112) u120 120)⟩⟩,⟨⟨⟨(R Z268 u8 8),(R Z6608 u101 101),(R Z268 u8 8),(R Z268 u8 8)⟩,(R (R Z1552 u86 86) u96 96),(R u63 Z3247 63),(R Z4987 u112 112)⟩,⟨⟨(R u15 Z622 15),(R (R Z6978 u70 70) u110 110),(R u15 Z622 15),(R u15 Z622 15)⟩,Z2318,Z3639,Z5181⟩,⟨⟨(R Z1074 u86 86),Z7657,(R Z1074 u86 86),(R Z1074 u86 86)⟩,(R u36 Z2664 36),Z4120,(R (R Z5371 u86 86) u96 96)⟩,⟨Z1400,(R u127 Z3045 127),(R Z4500 u112 112),(R Z6028 u68 68)⟩⟩,⟨⟨⟨(R u65 Z452 65),(R (R Z6728 u68 68) u70 70),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u36 Z1770 36),(R u63 Z3270 63),Z5049⟩,⟨⟨Z691,(R Z7113 u44 44),Z691,Z691⟩,(R u63 (R u15 Z2421 15) 63),Z3758,(R (R Z5224 u84 84) u96 96)⟩,⟨⟨Z1286,(R Z7788 u44 44),Z1286,Z1286⟩,(R u118 (R u102 Z2796 102) 118),(R Z4204 u84 84),(R Z5582 u112 112)⟩,⟨Z1424,Z3100,(R Z4680 u112 112),(R Z6152 u44 44)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R Z6256 u98 98),(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,(R (R Z1446 u84 84) u96 96),Z3108,(R (R Z4710 u112 112) u120 120)⟩,⟨⟨(R Z482 u42 42),(R Z6747 u68 68),(R Z482 u42 42),(R Z482 u42 42)⟩,(R Z1817 u103 103),(R u127 Z3291 127),Z5056⟩,⟨⟨(R (R (R Z721 u70 70) u80 80) u110 110),Z7171,(R (R (R Z721 u70 70) u80 80) u110 110),(R (R (R Z721 u70 70) u80 80) u110 110)⟩,(R Z2477 u44 44),Z3763,(R Z5234 u84 84)⟩,⟨Z1292,(R u127 (R u87 Z2850 87) 127),(R (R Z4224 u84 84) u103 103),(R (R Z5655 u96 96) u103 103)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6440,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1503,Z3124,(R Z4923 u84 84)⟩,⟨⟨Z506,(R (R Z6824 u44 44) u68 68),Z506,Z506⟩,(R u106 Z2165 106),Z3437,(R Z5086 u86 86)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z7426 u101 101),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,(R u113 Z2536 113),Z3864,(R (R Z5267 u84 84) u96 96)⟩,⟨Z1321,(R u113 Z2953 113),(R Z4296 u86 86),(R Z5830 u103 103)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6548 u98 98),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1519,(R Z3201 u54 54),Z4967⟩,⟨⟨(R Z590 u44 44),(R (R Z6896 u44 44) u70 70),(R Z590 u44 44),(R Z590 u44 44)⟩,Z2237,Z3596,(R Z5142 u96 96)⟩,⟨⟨(R u18 Z974 18),(R Z7573 u44 44),(R u18 Z974 18),(R u18 Z974 18)⟩,(R u113 Z2621 113),Z4068,(R (R Z5341 u86 86) u96 96)⟩,⟨(R Z1388 u95 95),(R u106 Z3003 106),Z4420,(R Z5972 u68 68)⟩⟩,⟨⟨⟨(R u15 Z318 15),(R (R Z6676 u44 44) u110 110),(R u15 Z318 15),(R u15 Z318 15)⟩,Z1629,(R u127 Z3253 127),(R (R Z5008 u96 96) u112 112)⟩,⟨⟨(R u79 Z648 79),(R (R Z6998 u70 70) u98 98),(R u79 Z648 79),(R u79 Z648 79)⟩,(R (R Z2345 u101 101) u110 110),Z3670,(R Z5191 u120 120)⟩,⟨⟨(R u88 (R u87 Z1156 87) 88),(R (R Z7692 u44 44) u98 98),(R u88 (R u87 Z1156 87) 88),(R u88 (R u87 Z1156 87) 88)⟩,(R (R Z2695 u84 84) u120 120),Z4140,(R (R Z5416 u86 86) u120 120)⟩,⟨Z1405,(R u127 Z3057 127),(R Z4536 u96 96),(R Z6092 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6276 u44 44),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1479,Z3112,(R Z4724 u120 120)⟩,⟨⟨(R u106 Z489 106),(R (R Z6774 u44 44) u68 68),(R u106 Z489 106),(R u106 Z489 106)⟩,(R u36 Z1834 36),Z3324,(R Z5067 u84 84)⟩,⟨⟨(R u15 Z741 15),Z7340,(R u15 Z741 15),(R u15 Z741 15)⟩,(R u49 (R Z2524 u17 17) 49),Z3829,(R (R Z5244 u84 84) u120 120)⟩,⟨Z1298,(R (R Z2884 u24 24) u40 40),(R (R Z4238 u84 84) u112 112),(R Z5662 u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6460,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1507,(R u127 Z3151 127),(R (R Z4933 u84 84) u112 112)⟩,⟨⟨(R u79 Z539 79),(R (R Z6834 u44 44) u68 68),(R u79 Z539 79),(R u79 Z539 79)⟩,(R (R u106 (R Z2183 u98 98) 106) u110 110),Z3491,Z5109⟩,⟨⟨(R u18 (R Z887 u17 17) 18),Z7431,(R u18 (R Z887 u17 17) 18),(R u18 (R Z887 u17 17) 18)⟩,(R u49 Z2544 49),Z3874,(R (R Z5303 u84 84) u112 112)⟩,⟨Z1333,Z2961,(R Z4308 u86 86),Z5856⟩⟩,⟨⟨⟨Z194,(R Z6568 u98 98),Z194,Z194⟩,Z1536,(R u118 Z3218 118),Z4974⟩,⟨⟨Z607,(R (R Z6938 u70 70) u101 101),Z607,Z607⟩,(R u106 Z2271 106),Z3616,(R Z5146 u96 96)⟩,⟨⟨(R u18 Z985 18),Z7604,(R u18 Z985 18),(R u18 Z985 18)⟩,(R u113 Z2632 113),(R Z4080 u96 96),(R (R Z5359 u86 86) u112 112)⟩,⟨(R Z1393 u95 95),(R u106 Z3008 106),(R Z4454 u112 112),(R (R Z5992 u68 68) u98 98)⟩⟩,⟨⟨⟨(R u1 Z426 1),Z6708,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u49 (R u1 Z1675 1) 49),(R u127 Z3258 127),(R Z5030 u103 103)⟩,⟨⟨(R u79 Z660 79),Z7096,(R u79 Z660 79),(R u79 Z660 79)⟩,Z2364,Z3703,(R (R (R Z5197 u84 84) u86 86) u96 96)⟩,⟨⟨Z1236,Z7702,Z1236,Z1236⟩,(R (R (R Z2699 u84 84) u100 100) u120 120),Z4172,Z5530⟩,⟨Z1409,Z3068,(R (R Z4544 u96 96) u120 120),Z6120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z6332 u44 44),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1493,Z3116,(R Z4910 u96 96)⟩,⟨⟨Z497,(R (R Z6783 u68 68) u98 98),Z497,Z497⟩,(R Z2002 u40 40),Z3375,(R Z5072 u84 84)⟩,⟨⟨(R (R (R u79 (R Z757 u71 71) 79) u80 80) u95 95),Z7367,(R (R (R u79 (R Z757 u71 71) 79) u80 80) u95 95),(R (R (R u79 (R Z757 u71 71) 79) u80 80) u95 95)⟩,(R u113 Z2528 113),Z3847,(R (R Z5255 u84 84) u120 120)⟩,⟨Z1304,(R u49 Z2921 49),(R Z4252 u84 84),(R (R Z5743 u96 96) u112 112)⟩⟩,⟨⟨⟨(R (R (R (R Z87 u68 68) u70 70) u82 82) u98 98),Z6492,(R (R (R (R Z87 u68 68) u70 70) u82 82) u98 98),(R (R (R (R Z87 u68 68) u70 70) u82 82) u98 98)⟩,Z1511,(R u127 Z3163 127),(R Z4938 u86 86)⟩,⟨⟨(R u79 Z550 79),(R (R Z6845 u68 68) u98 98),(R u79 Z550 79),(R u79 Z550 79)⟩,(R (R u106 (R Z2188 u98 98) 106) u110 110),Z3498,Z5114⟩,⟨⟨(R (R Z940 u17 17) u23 23),(R Z7450 u98 98),(R (R Z940 u17 17) u23 23),(R (R Z940 u17 17) u23 23)⟩,(R u49 (R u18 Z2551 18) 49),Z3881,(R (R Z5309 u84 84) u112 112)⟩,⟨(R Z1340 u82 82),(R Z2989 u42 42),Z4374,(R (R Z5863 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z6588 u110 110),(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1549 u96 96),(R u63 Z3237 63),Z4978⟩,⟨⟨(R (R Z616 u68 68) u80 80),(R (R Z6974 u70 70) u101 101),(R (R Z616 u68 68) u80 80),(R (R Z616 u68 68) u80 80)⟩,(R (R Z2293 u100 100) u112 112),Z3620,Z5178⟩,⟨⟨(R (R Z1046 u17 17) u23 23),(R Z7643 u98 98),(R (R Z1046 u17 17) u23 23),(R (R Z1046 u17 17) u23 23)⟩,(R u113 Z2636 113),(R Z4106 u112 112),(R (R (R Z5365 u86 86) u96 96) u103 103)⟩,⟨Z1397,(R u63 Z3019 63),(R Z4470 u96 96),(R (R Z6012 u44 44) u68 68)⟩⟩,⟨⟨⟨(R u65 Z447 65),(R (R (R Z6721 u68 68) u70 70) u98 98),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u113 (R u65 Z1705 65) 113),(R u63 Z3267 63),Z5045⟩,⟨⟨Z688,Z7107,Z688,Z688⟩,(R u63 (R u15 Z2411 15) 63),Z3741,(R (R Z5206 u84 84) u86 86)⟩,⟨⟨Z1265,(R Z7740 u98 98),Z1265,Z1265⟩,(R u118 (R u113 Z2731 113) 118),(R (R Z4190 u84 84) u86 86),Z5572⟩,⟨Z1413,(R Z3094 u44 44),(R (R Z4634 u103 103) u112 112),Z6136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6416,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1499 u95 95),Z3120,(R Z4918 u120 120)⟩,⟨⟨Z502,(R Z6817 u68 68),Z502,Z502⟩,(R Z2108 u42 42),Z3417,(R (R Z5080 u86 86) u103 103)⟩,⟨⟨(R u15 Z764 15),Z7411,(R u15 Z764 15),(R u15 Z764 15)⟩,(R u113 Z2532 113),Z3860,(R (R Z5263 u84 84) u96 96)⟩,⟨(R u18 Z1308 18),(R u113 Z2943 113),(R Z4266 u86 86),(R (R Z5749 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z6516 u44 44),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1515,Z3189,(R (R Z4948 u86 86) u112 112)⟩,⟨⟨Z562,(R (R Z6860 u68 68) u101 101),Z562,Z562⟩,Z2217,Z3575,(R Z5135 u120 120)⟩,⟨⟨(R u87 Z962 87),(R Z7465 u101 101),(R u87 Z962 87),(R u87 Z962 87)⟩,Z2594,Z4052,(R (R Z5329 u86 86) u96 96)⟩,⟨Z1369,(R u106 Z2994 106),(R Z4392 u103 103),Z5942⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z6612 u44 44) u101 101),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,(R u63 (R u15 Z1563 15) 63),(R u127 Z3248 127),Z4989⟩,⟨⟨(R u15 Z634 15),(R Z6979 u70 70),(R u15 Z634 15),(R u15 Z634 15)⟩,Z2340,Z3641,Z5182⟩,⟨⟨(R u18 Z1081 18),Z7675,(R u18 Z1081 18),(R u18 Z1081 18)⟩,Z2665,(R Z4122 u84 84),(R (R Z5372 u86 86) u96 96)⟩,⟨Z1401,(R u127 Z3049 127),Z4510,(R Z6032 u70 70)⟩⟩,⟨⟨⟨Z459,(R Z6733 u68 68),Z459,Z459⟩,(R (R Z1812 u100 100) u103 103),(R u63 Z3271 63),Z5050⟩,⟨⟨Z703,Z7115,Z703,Z703⟩,(R u127 (R u79 Z2443 79) 127),Z3759,(R (R Z5227 u84 84) u103 103)⟩,⟨⟨Z1287,Z7795,Z1287,Z1287⟩,(R (R u118 (R Z2801 u86 86) 118) u120 120),(R Z4206 u84 84),(R Z5584 u120 120)⟩,⟨Z1430,Z3101,Z4692,(R Z6156 u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z6260,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1447,Z3109,(R (R Z4712 u112 112) u120 120)⟩,⟨⟨(R Z483 u42 42),(R Z6764 u68 68),(R Z483 u42 42),(R Z483 u42 42)⟩,(R u36 Z1821 36),(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R Z5057 u84 84) u86 86)⟩,⟨⟨(R (R (R Z723 u70 70) u80 80) u110 110),Z7304,(R (R (R Z723 u70 70) u80 80) u110 110),(R (R (R Z723 u70 70) u80 80) u110 110)⟩,(R (R Z2479 u40 40) u44 44),Z3764,(R (R Z5236 u84 84) u96 96)⟩,⟨(R u18 Z1293 18),(R (R Z2880 u40 40) u54 54),(R Z4232 u84 84),(R (R Z5659 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z6448,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,Z1504,(R u63 Z3127 63),(R Z4924 u84 84)⟩,⟨⟨(R u15 Z518 15),(R Z6826 u68 68),(R u15 Z518 15),(R u15 Z518 15)⟩,(R u106 Z2166 106),Z3463,(R Z5087 u86 86)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z7428,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R u113 Z2537 113),Z3866,(R (R (R Z5288 u84 84) u103 103) u112 112)⟩,⟨Z1324,(R u113 Z2955 113),(R (R Z4298 u86 86) u112 112),(R Z5853 u112 112)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),(R (R Z6552 u44 44) u98 98),(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,Z1520,(R u118 Z3208 118),(R Z4968 u96 96)⟩,⟨⟨Z594,(R Z6920 u70 70),Z594,Z594⟩,Z2238,Z3613,(R Z5143 u96 96)⟩,⟨⟨Z979,Z7577,Z979,Z979⟩,(R u113 Z2622 113),Z4072,(R Z5346 u86 86)⟩,⟨(R Z1389 u95 95),Z3004,Z4424,(R Z5980 u68 68)⟩⟩,⟨⟨⟨Z406,(R Z6680 u44 44),Z406,Z406⟩,(R Z1630 u24 24),(R u127 Z3254 127),(R (R Z5009 u96 96) u120 120)⟩,⟨⟨(R u79 Z656 79),(R Z7006 u70 70),(R u79 Z656 79),(R u79 Z656 79)⟩,Z2351,Z3680,(R (R Z5194 u84 84) u86 86)⟩,⟨⟨(R u88 (R u87 Z1159 87) 88),(R (R Z7693 u98 98) u110 110),(R u88 (R u87 Z1159 87) 88),(R u88 (R u87 Z1159 87) 88)⟩,(R (R (R Z2696 u84 84) u100 100) u120 120),Z4144,(R Z5510 u96 96)⟩,⟨Z1406,(R u127 Z3061 127),(R (R Z4538 u96 96) u112 112),(R Z6100 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6284,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1481,Z3113,Z4732⟩,⟨⟨Z491,(R (R Z6775 u68 68) u110 110),Z491,Z491⟩,(R (R (R u36 Z1843 36) u40 40) u44 44),Z3327,(R Z5068 u84 84)⟩,⟨⟨(R u79 Z747 79),Z7350,(R u79 Z747 79),(R u79 Z747 79)⟩,(R u113 Z2525 113),Z3830,(R Z5245 u84 84)⟩,⟨(R u18 Z1299 18),(R (R (R Z2885 u24 24) u40 40) u54 54),(R (R Z4240 u84 84) u112 112),(R (R Z5731 u96 96) u103 103)⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R Z6464 u101 101),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,Z1508,(R u127 Z3152 127),(R (R Z4934 u84 84) u120 120)⟩,⟨⟨(R u79 Z543 79),(R (R Z6835 u68 68) u110 110),(R u79 Z543 79),(R u79 Z543 79)⟩,(R (R u106 (R Z2184 u98 98) 106) u110 110),Z3493,Z5110⟩,⟨⟨(R u18 (R Z888 u17 17) 18),Z7433,(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,(R u49 (R u18 Z2545 18) 49),Z3875,(R Z5305 u84 84)⟩,⟨(R Z1336 u82 82),Z2965,(R Z4310 u86 86),(R (R Z5857 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z6572 u101 101),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1545,(R u118 Z3221 118),(R Z4975 u112 112)⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R Z6959 u70 70),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,(R u106 Z2272 106),Z3617,(R Z5147 u96 96)⟩,⟨⟨(R u18 Z986 18),Z7631,(R u18 Z986 18),(R u18 Z986 18)⟩,(R u113 Z2633 113),Z4098,(R (R Z5360 u86 86) u120 120)⟩,⟨Z1394,(R u106 Z3010 106),(R Z4456 u112 112),(R Z5996 u68 68)⟩⟩,⟨⟨⟨(R u65 Z440 65),(R (R Z6713 u68 68) u70 70),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u49 (R u1 Z1678 1) 49),(R u127 (R Z3263 u95 95) 127),Z5042⟩,⟨⟨Z669,Z7098,Z669,Z669⟩,(R (R Z2369 u38 38) u42 42),Z3719,(R (R Z5203 u84 84) u86 86)⟩,⟨⟨(R Z1259 u17 17),(R Z7724 u44 44),(R Z1259 u17 17),(R Z1259 u17 17)⟩,Z2700,(R Z4176 u112 112),(R Z5540 u96 96)⟩,⟨Z1410,Z3071,(R Z4548 u96 96),Z6124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6340,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1495 u95 95),Z3117,Z4915⟩,⟨⟨(R u106 Z498 106),(R Z6784 u68 68),(R u106 Z498 106),(R u106 Z498 106)⟩,Z2083,Z3378,(R Z5074 u86 86)⟩,⟨⟨(R u15 Z759 15),(R Z7389 u44 44),(R u15 Z759 15),(R u15 Z759 15)⟩,(R u113 Z2529 113),Z3848,(R Z5257 u84 84)⟩,⟨(R u18 Z1305 18),(R u49 Z2930 49),(R Z4258 u86 86),(R (R Z5744 u96 96) u120 120)⟩⟩,⟨⟨⟨Z88,(R Z6496 u98 98),Z88,Z88⟩,Z1512,(R u127 Z3164 127),(R Z4939 u86 86)⟩,⟨⟨(R u79 Z551 79),(R (R Z6847 u68 68) u98 98),(R u79 Z551 79),(R u79 Z551 79)⟩,Z2189,Z3517,(R Z5127 u96 96)⟩,⟨⟨(R Z941 u17 17),(R Z7453 u101 101),(R Z941 u17 17),(R Z941 u17 17)⟩,(R u118 (R u113 Z2568 113) 118),Z3883,(R (R Z5310 u84 84) u120 120)⟩,⟨Z1341,(R Z2990 u42 42),Z4376,(R Z5867 u120 120)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z6592,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1550 u86 86) u96 96),(R u63 Z3238 63),(R Z4980 u96 96)⟩,⟨⟨(R (R Z617 u68 68) u80 80),(R Z6976 u70 70),(R (R Z617 u68 68) u80 80),(R (R Z617 u68 68) u80 80)⟩,Z2295,Z3632,(R Z5179 u112 112)⟩,⟨⟨(R Z1048 u17 17),(R (R Z7647 u44 44) u98 98),(R Z1048 u17 17),(R Z1048 u17 17)⟩,Z2645,(R Z4108 u112 112),(R (R (R Z5369 u86 86) u96 96) u112 112)⟩,⟨Z1398,(R u63 Z3024 63),(R Z4472 u96 96),(R (R Z6016 u68 68) u110 110)⟩⟩,⟨⟨⟨(R u65 Z449 65),(R (R Z6722 u68 68) u70 70),(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1737 u38 38) u42 42),(R u63 Z3268 63),Z5046⟩,⟨⟨Z689,(R Z7108 u98 98),Z689,Z689⟩,(R u63 (R u15 Z2417 15) 63),Z3746,(R (R Z5207 u84 84) u86 86)⟩,⟨⟨Z1267,(R (R Z7760 u44 44) u98 98),Z1267,Z1267⟩,(R u118 (R u113 Z2733 113) 118),(R (R Z4192 u84 84) u86 86),(R Z5573 u112 112)⟩,⟨Z1414,(R Z3096 u44 44),(R (R Z4636 u103 103) u112 112),(R Z6140 u101 101)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6420 u101 101),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1500,Z3121,Z4919⟩,⟨⟨(R u106 Z503 106),(R Z6818 u68 68),(R u106 Z503 106),(R u106 Z503 106)⟩,(R u106 Z2110 106),Z3418,(R Z5083 u86 86)⟩,⟨⟨(R u15 Z765 15),Z7423,(R u15 Z765 15),(R u15 Z765 15)⟩,(R u113 Z2533 113),Z3861,(R (R (R Z5264 u84 84) u96 96) u112 112)⟩,⟨Z1315,(R u113 Z2946 113),(R (R Z4270 u86 86) u96 96),(R (R Z5750 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6524,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1516,Z3196,(R (R Z4949 u86 86) u120 120)⟩,⟨⟨Z565,(R (R Z6875 u44 44) u68 68),Z565,Z565⟩,Z2224,Z3579,Z5136⟩,⟨⟨(R Z967 u84 84),(R Z7467 u101 101),(R Z967 u84 84),(R Z967 u84 84)⟩,(R u49 Z2597 49),(R Z4056 u84 84),(R (R Z5336 u86 86) u112 112)⟩,⟨Z1370,(R u106 Z2997 106),Z4404,(R (R Z5956 u68 68) u70 70)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R Z6620 u101 101),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,(R u63 (R u15 Z1569 15) 63),(R u127 Z3249 127),Z4990⟩,⟨⟨(R u79 Z645 79),(R Z6981 u70 70),(R u79 Z645 79),(R u79 Z645 79)⟩,(R (R Z2342 u101 101) u110 110),Z3654,(R Z5184 u120 120)⟩,⟨⟨(R u18 Z1082 18),(R Z7679 u44 44),(R u18 Z1082 18),(R u18 Z1082 18)⟩,(R u36 Z2666 36),(R Z4124 u84 84),(R Z5411 u86 86)⟩,⟨Z1402,(R u127 Z3050 127),Z4512,(R Z6040 u70 70)⟩⟩,⟨⟨⟨Z471,(R Z6735 u68 68),Z471,Z471⟩,(R (R Z1813 u100 100) u103 103),(R u63 Z3272 63),(R (R Z5051 u112 112) u120 120)⟩,⟨⟨(R (R Z718 u70 70) u80 80),Z7117,(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,(R u127 (R u79 Z2446 79) 127),Z3760,(R (R Z5231 u84 84) u112 112)⟩,⟨Z1288,Z2806,(R Z4208 u84 84),(R (R Z5605 u96 96) u120 120)⟩,⟨(R (R Z1441 u84 84) u96 96),Z3105,(R Z4696 u112 112),Z6160⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z6264 u101 101),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1471,Z3110,(R Z4716 u112 112)⟩,⟨⟨(R Z484 u42 42),(R Z6767 u68 68),(R Z484 u42 42),(R Z484 u42 42)⟩,(R u36 Z1822 36),Z3317,(R Z5061 u84 84)⟩,⟨⟨(R u15 Z728 15),Z7332,(R u15 Z728 15),(R u15 Z728 15)⟩,(R u49 Z2510 49),Z3765,(R Z5241 u84 84)⟩,⟨(R u18 Z1296 18),(R (R (R Z2882 u24 24) u40 40) u54 54),(R Z4234 u84 84),(R (R Z5660 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6452,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1505,(R u63 Z3128 63),(R (R Z4926 u84 84) u96 96)⟩,⟨⟨(R u15 Z519 15),(R (R Z6829 u68 68) u98 98),(R u15 Z519 15),(R u15 Z519 15)⟩,(R u106 Z2172 106),Z3467,Z5103⟩,⟨⟨(R u18 Z875 18),(R Z7429 u44 44),(R u18 Z875 18),(R u18 Z875 18)⟩,(R u113 Z2540 113),Z3868,(R Z5298 u84 84)⟩,⟨Z1326,(R u113 Z2956 113),(R (R Z4300 u86 86) u112 112),(R Z5854 u120 120)⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z6556 u98 98) u110 110),(R u36 Z161 36),(R u36 Z161 36)⟩,Z1532,(R u118 Z3212 118),(R Z4971 u103 103)⟩,⟨⟨Z595,(R Z6929 u70 70),Z595,Z595⟩,Z2240,Z3614,(R (R Z5144 u96 96) u112 112)⟩,⟨⟨Z980,Z7587,Z980,Z980⟩,(R u113 Z2623 113),Z4076,(R (R Z5352 u86 86) u96 96)⟩,⟨(R Z1390 u95 95),(R u106 Z3005 106),(R Z4428 u96 96),(R Z5984 u68 68)⟩⟩,⟨⟨⟨(R u1 Z414 1),(R Z6688 u44 44),(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1631 u24 24),(R u127 Z3255 127),(R Z5010 u96 96)⟩,⟨⟨(R u79 Z658 79),(R (R Z7028 u44 44) u70 70),(R u79 Z658 79),(R u79 Z658 79)⟩,Z2352,Z3686,(R (R Z5195 u84 84) u86 86)⟩,⟨⟨(R u88 (R u87 Z1162 87) 88),(R Z7694 u98 98),(R u88 (R u87 Z1162 87) 88),(R u88 (R u87 Z1162 87) 88)⟩,(R (R Z2697 u84 84) u100 100),(R Z4148 u96 96),Z5519⟩,⟨Z1407,(R u127 Z3062 127),(R (R Z4540 u96 96) u112 112),Z6108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6292,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1490,Z3114,(R Z4905 u86 86)⟩,⟨⟨(R u106 Z492 106),(R Z6776 u68 68),(R u106 Z492 106),(R u106 Z492 106)⟩,(R Z1893 u38 38),Z3352,(R (R Z5069 u84 84) u112 112)⟩,⟨⟨(R u79 Z750 79),(R Z7353 u98 98),(R u79 Z750 79),(R u79 Z750 79)⟩,(R u113 Z2526 113),Z3831,(R (R Z5247 u84 84) u96 96)⟩,⟨(R u18 Z1302 18),Z2912,(R (R Z4244 u84 84) u120 120),(R Z5738 u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6476 u44 44),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1509,(R u127 Z3153 127),(R Z4935 u84 84)⟩,⟨⟨(R u79 Z544 79),(R Z6836 u68 68),(R u79 Z544 79),(R u79 Z544 79)⟩,(R (R u106 Z2185 106) u110 110),Z3495,(R Z5111 u112 112)⟩,⟨⟨(R u18 (R Z889 u17 17) 18),(R Z7444 u98 98),(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,(R u49 Z2549 49),Z3878,(R (R (R Z5307 u84 84) u112 112) u120 120)⟩,⟨(R Z1338 u82 82),Z2978,(R Z4312 u86 86),(R Z5858 u112 112)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z6580,(R u1 Z201 1),(R u1 Z201 1)⟩,(R (R Z1547 u86 86) u96 96),(R Z3226 u110 110),(R Z4976 u120 120)⟩,⟨⟨(R (R Z613 u68 68) u80 80),(R Z6971 u70 70),(R (R Z613 u68 68) u80 80),(R (R Z613 u68 68) u80 80)⟩,Z2278,Z3618,(R Z5166 u103 103)⟩,⟨⟨Z1023,(R Z7638 u44 44),Z1023,Z1023⟩,(R u113 Z2634 113),Z4100,(R Z5361 u86 86)⟩,⟨Z1395,(R u106 Z3011 106),Z4464,(R (R Z6000 u68 68) u101 101)⟩⟩,⟨⟨⟨(R u65 Z441 65),(R (R Z6715 u68 68) u70 70),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u49 (R u1 Z1679 1) 49),(R u63 Z3265 63),(R Z5043 u112 112)⟩,⟨⟨Z671,Z7104,Z671,Z671⟩,(R (R Z2370 u38 38) u42 42),Z3722,(R (R (R Z5204 u84 84) u86 86) u112 112)⟩,⟨⟨(R Z1260 u17 17),(R Z7727 u110 110),(R Z1260 u17 17),(R Z1260 u17 17)⟩,(R u49 Z2719 49),Z4184,(R Z5541 u96 96)⟩,⟨Z1411,Z3086,(R Z4550 u96 96),Z6128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6404,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1496 u95 95),Z3118,Z4916⟩,⟨⟨(R u106 Z500 106),(R (R Z6785 u68 68) u101 101),(R u106 Z500 106),(R u106 Z500 106)⟩,(R Z2104 u42 42),Z3380,(R Z5076 u86 86)⟩,⟨⟨(R u15 Z761 15),(R Z7392 u110 110),(R u15 Z761 15),(R u15 Z761 15)⟩,(R u113 Z2530 113),Z3854,(R (R (R Z5260 u84 84) u96 96) u103 103)⟩,⟨(R u18 Z1306 18),(R u49 Z2932 49),(R Z4260 u86 86),(R Z5746 u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6504 u101 101),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1513,(R u127 Z3166 127),(R (R Z4941 u86 86) u96 96)⟩,⟨⟨(R u79 Z555 79),(R (R Z6851 u44 44) u68 68),(R u79 Z555 79),(R u79 Z555 79)⟩,(R Z2212 u44 44),Z3525,(R Z5130 u103 103)⟩,⟨⟨(R u87 Z960 87),Z7458,(R u87 Z960 87),(R u87 Z960 87)⟩,(R u113 Z2569 113),Z3884,(R (R Z5311 u84 84) u120 120)⟩,⟨Z1364,(R Z2991 u42 42),(R Z4378 u96 96),(R (R Z5869 u112 112) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z244 u70 70) u71 71) u101 101),Z6600,(R (R (R Z244 u70 70) u71 71) u101 101),(R (R (R Z244 u70 70) u71 71) u101 101)⟩,(R Z1551 u86 86),(R u63 Z3241 63),Z4986⟩,⟨⟨(R u15 Z621 15),(R (R Z6977 u44 44) u70 70),(R u15 Z621 15),(R u15 Z621 15)⟩,Z2300,Z3637,(R Z5180 u120 120)⟩,⟨⟨(R u87 Z1063 87),(R Z7649 u98 98),(R u87 Z1063 87),(R u87 Z1063 87)⟩,Z2647,Z4116,(R (R (R Z5370 u86 86) u96 96) u120 120)⟩,⟨Z1399,(R u63 Z3025 63),(R Z4498 u112 112),(R Z6020 u68 68)⟩⟩,⟨⟨⟨(R u65 Z450 65),(R (R (R Z6726 u44 44) u68 68) u70 70),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1765,(R u63 Z3269 63),(R Z5047 u112 112)⟩,⟨⟨Z690,Z7109,Z690,Z690⟩,(R u63 (R u15 Z2420 15) 63),Z3756,(R Z5222 u84 84)⟩,⟨⟨Z1285,(R Z7767 u98 98),Z1285,Z1285⟩,(R u118 (R u102 Z2787 102) 118),(R Z4200 u84 84),(R Z5577 u112 112)⟩,⟨Z1423,Z3099,(R Z4644 u103 103),Z6148⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z6428,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1501,Z3122,Z4920⟩,⟨⟨(R u106 Z504 106),(R (R Z6819 u68 68) u98 98),(R u106 Z504 106),(R u106 Z504 106)⟩,(R u106 Z2112 106),Z3420,(R (R Z5084 u86 86) u112 112)⟩,⟨⟨(R u15 Z768 15),(R Z7424 u98 98),(R u15 Z768 15),(R u15 Z768 15)⟩,(R u113 Z2534 113),Z3862,(R (R (R Z5265 u84 84) u96 96) u120 120)⟩,⟨Z1317,(R u113 Z2947 113),(R (R Z4272 u86 86) u96 96),(R (R Z5751 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6536 u98 98),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1517,(R Z3199 u54 54),(R Z4951 u86 86)⟩,⟨⟨Z579,(R (R Z6878 u68 68) u110 110),Z579,Z579⟩,Z2225,Z3589,Z5137⟩,⟨⟨(R u18 Z972 18),Z7487,(R u18 Z972 18),(R u18 Z972 18)⟩,(R u49 Z2598 49),(R Z4058 u86 86),(R Z5338 u86 86)⟩,⟨Z1375,Z2998,(R Z4408 u112 112),(R Z5960 u68 68)⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z6628 u101 101),(R Z272 u38 38),(R Z272 u38 38)⟩,(R u63 (R u15 Z1572 15) 63),(R u127 Z3250 127),(R Z5006 u96 96)⟩,⟨⟨(R u79 Z646 79),(R (R Z6992 u70 70) u98 98),(R u79 Z646 79),(R u79 Z646 79)⟩,(R (R Z2343 u101 101) u110 110),Z3661,(R (R Z5187 u112 112) u120 120)⟩,⟨⟨Z1084,(R Z7681 u44 44),Z1084,Z1084⟩,(R u36 Z2667 36),(R Z4128 u86 86),(R (R (R Z5412 u86 86) u112 112) u120 120)⟩,⟨Z1403,(R u127 Z3051 127),(R (R Z4524 u96 96) u103 103),(R (R Z6064 u70 70) u98 98)⟩⟩,⟨⟨⟨Z480,(R Z6736 u68 68),Z480,Z480⟩,(R (R Z1814 u100 100) u103 103),(R u63 Z3273 63),(R Z5052 u112 112)⟩,⟨⟨(R (R (R Z719 u70 70) u80 80) u110 110),Z7127,(R (R (R Z719 u70 70) u80 80) u110 110),(R (R (R Z719 u70 70) u80 80) u110 110)⟩,(R (R Z2475 u40 40) u44 44),Z3761,(R (R Z5232 u84 84) u120 120)⟩,⟨(R u18 Z1290 18),(R u63 Z2814 63),(R (R Z4210 u84 84) u96 96),(R Z5606 u96 96)⟩,⟨(R (R Z1442 u84 84) u96 96),Z3106,Z4704,Z6244⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14893 ok14893)
