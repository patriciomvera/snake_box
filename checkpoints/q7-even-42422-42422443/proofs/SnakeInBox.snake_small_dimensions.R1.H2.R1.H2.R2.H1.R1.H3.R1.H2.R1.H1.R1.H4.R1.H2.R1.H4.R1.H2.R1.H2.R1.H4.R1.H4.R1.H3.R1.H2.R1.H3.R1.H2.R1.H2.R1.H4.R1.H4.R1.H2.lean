import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1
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
private def s15810 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 747678908379611156) (lf 90117) (lf 90117)) (node (lf 94905178124558541550665754) (lf 9002893914660080746552) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 112434676557187077582389300) (lf 107212853280796)) (node (node (lf 9346855575561) (lf 972858892499451912) (lf 9346855575561) (lf 9346855575561)) (node (lf 12175328513094792527882) (lf 1044953874899468370) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 114852675792889672121417788) (lf 864790088797028368)) (node (node (lf 14698111115) (lf 134148203708428) (lf 14698111115) (lf 14698111115)) (lf 1567320846287716380) (lf 3408159) (lf 1135002771930857512)) (node (node (lf 102816619602099) (lf 891794097328144404) (lf 102816619602099) (lf 102816619602099)) (lf 66527500754985) (lf 3408215) (lf 9150548929844295155764))) (node (node (node (lf 1409359877) (lf 134148203995178) (lf 1409359877) (lf 1409359877)) (node (lf 11658900734477227950108) (lf 990899676335603772) (lf 11658900734477227950108) (lf 11658900734477227950108)) (lf 16577880247) (lf 107215269199936)) (node (node (lf 14161207443) (lf 8560117987306438590472) (lf 14161207443) (lf 14161207443)) (lf 1089988771729391762) (lf 2105583) (lf 1116998268757737488)) (node (node (lf 270359) (lf 8117315071340380995604) (lf 270359) (lf 270359)) (lf 942181) (lf 3408175) (lf 102262098051112)) (node (node (lf 64325524332597) (lf 9002812839971183280166) (lf 64325524332597) (lf 64325524332597)) (lf 7181262891) (lf 3178857) (lf 102262098165818))) (node (node (node (lf 4765048839) (lf 108858899685446) (lf 4765048839) (lf 4765048839)) (node (lf 11806492703664705568800) (lf 1098999263142838332) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 136905641107641) (lf 136352529055822)) (node (node (lf 3691175943) (lf 8117459179931387346952) (lf 3691175943) (lf 3691175943)) (lf 47834326425623) (lf 17249018049) (lf 85769423487004)) (node (node (lf 15302295684) (lf 7305712375291212873748) (lf 15302295684) (lf 15302295684)) (lf 7315726437) (lf 3277117) (lf 136347495546920)) (node (node (lf 65424633258023) (lf 1098986069003108394) (lf 65424633258023) (lf 65424633258023)) (lf 131407344877742) (lf 3424627) (lf 1116998268758130752))) (node (node (node (lf 2885787659) (lf 1099005860212703327) (lf 2885787659) (lf 2885787659)) (node (lf 98531217821735768226848834) (lf 8560280149878373056580) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 16980599003) (lf 85766739034128)) (node (node (lf 14564139145) (lf 828743699054886924) (lf 14564139145) (lf 14564139145)) (lf 51133398278219) (lf 3260685) (lf 9297978754052024352796)) (node (node (lf 10994736874783047434250) (lf 882786895388966932) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 7047274535) (lf 3342661) (lf 819754095744565300)) (node (node (lf 66524816023605) (lf 9002920932959310135346) (lf 66524816023605) (lf 66524816023605)) (lf 16846332147) (lf 3416479) (lf 9298276023513268551766)))) (node (node (node (node (lf 77978150488493595035746308) (lf 882786897200971796) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 137451705688218) (lf 972892980581646392) (lf 137451705688218) (lf 137451705688218)) (lf 1135043461982863540) (lf 107212853608476)) (node (node (lf 1204243) (lf 9002677715489687502856) (lf 1204243) (lf 1204243)) (node (lf 1810635) (lf 9003056058540317540434) (lf 1810635) (lf 1810635)) (lf 140754468946140) (lf 1116991671687872528)) (node (node (lf 15944730714125) (lf 1044942872669356044) (lf 15944730714125) (lf 15944730714125)) (lf 16980353243) (lf 3211559) (lf 98961281417256)) (node (node (lf 133603213631667) (lf 972892978165727252) (lf 133603213631667) (lf 133603213631667)) (lf 66527500509225) (lf 3391835) (lf 9297996782744185028662))) (node (node (node (lf 4630683653) (lf 120952655151164) (lf 4630683653) (lf 4630683653)) (node (lf 516151) (lf 118760543928380) (lf 516151) (lf 516151)) (lf 66528440295481) (lf 1135014321366990912)) (node (node (lf 1220629) (lf 891787497708158984) (lf 1220629) (lf 1220629)) (lf 7852499027) (lf 1958079) (lf 138546787188752)) (node (node (lf 1269911) (lf 81367887331348) (lf 1269911) (lf 1269911)) (lf 106994141370981130044981282) (lf 3162419) (lf 105558351282216)) (node (node (lf 11363716799950966136852) (lf 118758396362790) (lf 11363716799950966136852) (lf 11363716799950966136852)) (lf 1639371844329750628) (lf 3244397) (lf 105558351347776))) (node (node (node (lf 13355786375) (lf 111057922941002) (lf 13355786375) (lf 13355786375)) (node (lf 581699) (lf 972886384317087812) (lf 581699) (lf 581699)) (lf 9445854497302812229816) (lf 1117010368419266646)) (node (node (lf 1499287) (lf 8117513223126915891208) (lf 1499287) (lf 1499287)) (lf 119311441748167) (lf 3219847) (lf 783712102304301084)) (node (node (lf 88859811120682653817520134) (lf 8117369114535909539860) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 7315693637) (lf 3375425) (lf 119854284357672)) (node (node (lf 7010591510958326464662) (lf 1098999263142838314) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1657395039200723052) (lf 3277173) (lf 7516831816))) (node (node (node (lf 13624369291) (lf 882780298318807048) (lf 13624369291) (lf 13624369291)) (node (lf 98531217821735768159698950) (lf 9003056050843736145988) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16846119099) (lf 85769423388688)) (node (node (lf 118759605059720) (lf 990873288056143884) (lf 118759605059720) (lf 118759605059720)) (lf 138003542139091) (lf 3457297) (lf 864776897878818844)) (node (node (lf 11142328850567594819598) (lf 1044916484390223892) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 16040927463) (lf 3293511) (lf 864790089736650804)) (node (node (lf 12953526455) (lf 1098976173398786098) (lf 12953526455) (lf 12953526455)) (lf 16846315731) (lf 3383707) (lf 882780300131205128)))) (node (node (node (node (lf 1597573) (lf 118757188689940) (lf 1597573) (lf 1597573)) (node (lf 33539064504349) (lf 1044953873154637880) (lf 33539064504349) (lf 33539064504349)) (lf 8121147507) (lf 13086818344)) (node (node (lf 5570224147) (lf 118756382949384) (lf 5570224147) (lf 5570224147)) (node (lf 12322920488879339913230) (lf 1099005866923688040) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 1056887) (lf 1135007169977434128)) (node (node (lf 51131384569877) (lf 1098989367538040844) (lf 51131384569877) (lf 51131384569877)) (lf 16980353181) (lf 3457321) (lf 864791188308672552)) (node (node (lf 1089973376620322962) (lf 118757188796436) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 136355080093924) (lf 3277149) (lf 9298023804341949300790))) (node (node (node (lf 1220741) (lf 909834883244310596) (lf 1220741) (lf 1220741)) (node (lf 1564855) (lf 1098989367538040892) (lf 1564855) (lf 1564855)) (lf 113643749955258445950943288) (lf 7516782627)) (node (node (lf 10537312403) (lf 1044909887320457224) (lf 10537312403) (lf 10537312403)) (lf 7852417045) (lf 8658067569) (lf 783712100156768284)) (node (node (lf 2214830097) (lf 118757188255764) (lf 2214830097) (lf 2214830097)) (lf 1876163) (lf 3375413) (lf 1116998268757737512)) (node (node (lf 16443154611) (lf 1044953871946678310) (lf 16443154611) (lf 16443154611)) (lf 1957999) (lf 3285391) (lf 1116998268757803072))) (node (node (node (lf 13355901063) (lf 120960775348316) (lf 13355901063) (lf 13355901063)) (node (lf 1630403) (lf 972888583340376132) (lf 1630403) (lf 1630403)) (lf 2056315) (lf 1135026965952036954)) (node (node (lf 12282159239) (lf 118756383490056) (lf 12282159239) (lf 12282159239)) (lf 1108004270019068054) (lf 3293443) (lf 810733699665920028)) (node (node (lf 126455515504774) (lf 828743699323617300) (lf 126455515504774) (lf 126455515504774)) (lf 1908965) (lf 3506497) (lf 1135043453861691432)) (node (node (lf 1515577) (lf 882803388063383602) (lf 1515577) (lf 1515577)) (lf 7852679251) (lf 3424633) (lf 119854284357704))) (node (node (node (lf 1206973497100812292) (lf 1098953083653816328) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1035945575395639430) (lf 8560235114981610897478) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 68727732019293) (lf 105557411561488)) (node (node (lf 3959644179) (lf 134148203560972) (lf 3959644179) (lf 3959644179)) (lf 990912328639266970) (lf 3178773) (lf 1134992876326420508)) (node (node (lf 1581231) (lf 972885281584218132) (lf 1581231) (lf 1581231)) (lf 16040911047) (lf 3244363) (lf 98961281581108)) (node (node (lf 16711688377) (lf 1044936275599523896) (lf 16711688377) (lf 16711688377)) (lf 2007157) (lf 3539327) (lf 81370235961356)))) (node (node (node (node (lf 1204363) (lf 882796792805621798) (lf 1204363) (lf 1204363)) (node (lf 68723839311925) (lf 9003056044246666379320) (lf 68723839311925) (lf 68723839311925)) (lf 7986667575) (lf 107214866546746)) (node (node (lf 10403094675) (lf 7231952413996934955016) (lf 10403094675) (lf 10403094675)) (node (lf 63228026216531) (lf 1098999263142969436) (lf 63228026216531) (lf 63228026216531)) (lf 974959) (lf 105558351282192)) (node (node (lf 121506572230805) (lf 134148204101644) (lf 121506572230805) (lf 121506572230805)) (lf 1810649) (lf 3260715) (lf 1135007169977434152)) (node (node (lf 33538661834773) (lf 9003001981259928535060) (lf 33538661834773) (lf 33538661834773)) (lf 16644907238) (lf 3195235) (lf 1116992771199713334))) (node (node (node (lf 1543577607) (lf 1044942872669577284) (lf 1543577607) (lf 1543577607)) (node (lf 11806208975238779568160) (lf 1098993765584617532) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 13872528070710125199416) (lf 138551552344136)) (node (node (lf 12147925125) (lf 8117450172732132589576) (lf 12147925125) (lf 12147925125)) (lf 7852302357) (lf 8657969217) (lf 864776894657396764)) (node (node (lf 352291) (lf 1098959680723828756) (lf 352291) (lf 352291)) (lf 1990891) (lf 3506487) (lf 7516782632)) (node (node (lf 134702591025301) (lf 127550328635434) (lf 134702591025301) (lf 134702591025301)) (lf 7584210991) (lf 3457393) (lf 1135012667535769664))) (node (node (node (lf 40134926016521) (lf 120953527591004) (lf 40134926016521) (lf 40134926016521)) (node (lf 11953940559313576148996) (lf 990910678431400004) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 8255332411) (lf 810733698323546128)) (node (node (lf 14563860629) (lf 9003056017858387312648) (lf 14563860629) (lf 14563860629)) (lf 1777879) (lf 3293449) (lf 9297969746852769595420)) (node (node (lf 57727112241161) (lf 8117396136133673811988) (lf 57727112241161) (lf 57727112241161)) (lf 1892455) (lf 3195205) (lf 1135002771931119662)) (node (node (lf 35737953558569) (lf 972885283597484082) (lf 35737953558569) (lf 35737953558569)) (lf 8255332435) (lf 3187075) (lf 138546787516488))) (node (node (node (lf 5301985295) (lf 666607515668217864) (lf 5301985295) (lf 5301985295)) (node (lf 57729259970569) (lf 9003056051943247773766) (lf 57729259970569) (lf 57729259970569)) (lf 68727329366077) (lf 136347495235600)) (node (node (lf 14698127515) (lf 118759604289548) (lf 14698127515) (lf 14698127515)) (lf 8389369947) (lf 3473693) (lf 9150566931048665137180)) (node (node (lf 63225878454323) (lf 9002893894868871446548) (lf 63225878454323) (lf 63225878454323)) (lf 15503777959) (lf 3490127) (lf 1135006070465953844)) (node (node (lf 67624059232307) (lf 7748515317645549535288) (lf 67624059232307) (lf 67624059232307)) (lf 68727597867061) (lf 138551552344080) (lf 14496292876))))) (node (node (node (node (node (lf 155653) (lf 81370236141588) (lf 155653) (lf 155653)) (node (lf 104466155454618) (lf 972886383511781432) (lf 104466155454618) (lf 104466155454618)) (lf 136905641320629) (lf 107212853329948)) (node (node (lf 18143082815497) (lf 8117233999950018412552) (lf 18143082815497) (lf 18143082815497)) (node (lf 12175328519691862294538) (lf 1098997070428012626) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 141304224719069) (lf 98960878764048)) (node (node (lf 14698373275) (lf 891820483057057804) (lf 14698373275) (lf 14698373275)) (lf 1810651) (lf 3440927) (lf 819754091852234792)) (node (node (lf 133602945179827) (lf 9002902902068126203924) (lf 133602945179827) (lf 133602945179827)) (lf 66528037642313) (lf 3424599) (lf 1116991671688364084))) (node (node (node (lf 4630585349) (lf 1098979471933562936) (lf 4630585349) (lf 4630585349)) (node (lf 11658900736126696718364) (lf 1044942872669356092) (lf 11658900736126696718364) (lf 11658900736126696718364)) (lf 16577781943) (lf 107215269249088)) (node (node (lf 12013756563) (lf 828737105475076104) (lf 12013756563) (lf 12013756563)) (lf 1089990970752647314) (lf 2056439) (lf 1135012667535654928)) (node (node (lf 221207) (lf 9002758786880050085908) (lf 221207) (lf 221207)) (lf 876647) (lf 3440943) (lf 1116994970222805032)) (node (node (lf 64325255864341) (lf 828753594928267302) (lf 64325255864341) (lf 64325255864341)) (lf 16040943819) (lf 3211625) (lf 1116994970222919738))) (node (node (node (lf 9597689991) (lf 1098987168514957382) (lf 9597689991) (lf 9597689991)) (node (lf 140750441922744) (lf 127550597431356) (lf 140750441922744) (lf 140750441922744)) (lf 136904835801273) (lf 138551552344142)) (node (node (lf 5838921751) (lf 9002902895471056437256) (lf 5838921751) (lf 5838921751)) (lf 65426781003799) (lf 2105537) (lf 1116978477548240924)) (node (node (lf 1368103) (lf 7453286327881157722132) (lf 1368103) (lf 1368103)) (lf 7852597349) (lf 3309885) (lf 138546787237928)) (node (node (lf 93696104730989123407855638) (lf 1098989367538040874) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 62129856946281) (lf 3506547) (lf 1135012667536048192))) (node (node (node (lf 5033271307) (lf 134148204101727) (lf 5033271307) (lf 5033271307)) (node (lf 98530627489893313900199942) (lf 990899677409542212) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16980598971) (lf 85767141687312)) (node (node (lf 101165137297544) (lf 81367887151116) (lf 101165137297544) (lf 101165137297544)) (lf 104576584825608357357961242) (lf 3293453) (lf 837755297430192156)) (node (node (lf 10994736881380117200906) (lf 891794094777925652) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 7986798663) (lf 3162439) (lf 837768491569725492)) (node (node (lf 66524279119913) (lf 1098997068280528946) (lf 66524279119913) (lf 66524279119913)) (lf 16443662547) (lf 3506557) (lf 9298276025712291807322)))) (node (node (node (node (lf 1106053) (lf 891794096455729172) (lf 1106053) (lf 1106053)) (node (lf 35738222026805) (lf 8117513249515194957880) (lf 35738222026805) (lf 35738222026805)) (lf 1117027414004498612) (lf 1116999920441557020)) (node (node (lf 1543675923) (lf 747672308961034248) (lf 1543675923) (lf 1543675923)) (node (lf 1810629) (lf 1044956074325377116) (lf 1810629) (lf 1810629)) (lf 139105000128732) (lf 1135006070465789968)) (node (node (lf 18143888187405) (lf 107759387836428) (lf 18143888187405) (lf 18143888187405)) (lf 2072797) (lf 3309863) (lf 98963563118632)) (node (node (lf 837769598330101906) (lf 8560235087493820203028) (lf 837769598330101906) (lf 837769598330101906)) (lf 108807751488355205487820872) (lf 3490139) (lf 864791188845625398))) (node (node (node (lf 10000343173) (lf 127550328660028) (lf 10000343173) (lf 10000343173)) (node (lf 516143) (lf 990900775847247932) (lf 516143) (lf 516143)) (lf 70926621122665) (lf 13086867528)) (node (node (lf 1946329107) (lf 945830694041911304) (lf 1946329107) (lf 1946329107)) (lf 6241804309) (lf 1153058960071049406) (lf 1135024762163740688)) (node (node (lf 1269903) (lf 882786895388819476) (lf 1269903) (lf 1269903)) (lf 1892581) (lf 3227955) (lf 963875879145439272)) (node (node (lf 12416622771) (lf 1044926379994873894) (lf 12416622771) (lf 12416622771)) (lf 1639378441600868458) (lf 3260781) (lf 963875879145504832))) (node (node (node (lf 11208351879) (lf 1098989367538212938) (lf 11208351879) (lf 11208351879)) (node (lf 614467) (lf 8117459212916736180292) (lf 614467) (lf 614467)) (lf 9187586568371679461560) (lf 1135024766928781398)) (node (node (lf 1761431) (lf 8560235080896750436360) (lf 1761431) (lf 1761431)) (lf 135804116164807) (lf 3227907) (lf 7895990175650529263644)) (node (node (lf 100617059360903) (lf 8560090972305744085012) (lf 100617059360903) (lf 100617059360903)) (lf 7852564549) (lf 3408193) (lf 1117012562409111592)) (node (node (lf 9076653869361651925142) (lf 828760191998033970) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1657395039200723048) (lf 3252619) (lf 138546787237960))) (node (node (node (lf 111061010333835) (lf 891787497707765768) (lf 111061010333835) (lf 111061010333835)) (node (lf 126458200121538) (lf 1098986069003436100) (lf 126458200121538) (lf 126458200121538)) (lf 9298289549712696230074) (lf 1134992876326060048)) (node (node (lf 118759605043336) (lf 81371108376588) (lf 118759605043336) (lf 118759605043336)) (lf 121510733439131) (lf 3490065) (lf 9150449837458353291292)) (node (node (lf 11745419407) (lf 81371108704276) (lf 11745419407) (lf 11745419407)) (lf 16577798375) (lf 3342663) (lf 864790092018352180)) (node (node (lf 16711622839) (lf 882806686598266936) (lf 16711622839) (lf 16711622839)) (lf 16846315699) (lf 3408255) (lf 990866691188293640)))) (node (node (node (node (lf 1138823) (lf 990873288258060308) (lf 1138823) (lf 1138823)) (node (lf 68723570860085) (lf 118759604715576) (lf 68723570860085) (lf 68723570860085)) (lf 8121147479) (lf 107214463893556)) (node (node (lf 3422773267) (lf 6789203534629336137736) (lf 3422773267) (lf 3422773267)) (node (lf 1728595) (lf 134154915053676) (lf 1728595) (lf 1728595)) (lf 1056879) (lf 864793387331960848)) (node (node (lf 51131384569869) (lf 134154915053580) (lf 51131384569869) (lf 51131384569869)) (lf 778331) (lf 3162411) (lf 100060390408232)) (node (node (lf 1482805) (lf 1098997066267262996) (lf 1482805) (lf 1482805)) (lf 136355080093924) (lf 3318163) (lf 100063074910262))) (node (node (node (lf 13221666949) (lf 945863680263340100) (lf 13221666949) (lf 13221666949)) (node (lf 1564847) (lf 118761349333052) (lf 1564847) (lf 1564847)) (lf 13872528070710259515448) (lf 7516782659)) (node (node (lf 12147925139) (lf 1098953083654209544) (lf 12147925139) (lf 12147925139)) (lf 7852499013) (lf 8658067521) (lf 810733698323644444)) (node (node (lf 4362346525) (lf 990873288056324116) (lf 4362346525) (lf 4362346525)) (lf 1925351) (lf 3424565) (lf 1135012667535654952)) (node (node (lf 134702322573461) (lf 1098976173398310954) (lf 134702322573461) (lf 134702322573461)) (lf 7584211051) (lf 3375473) (lf 1135012667535720512))) (node (node (node (lf 13356032135) (lf 14496399455) (lf 13356032135) (lf 13356032135)) (node (lf 1663171) (lf 972892981386952772) (lf 1663171) (lf 1663171)) (lf 8389615731) (lf 138551552344176)) (node (node (lf 14429642887) (lf 1098997065461956616) (lf 14429642887) (lf 14429642887)) (lf 1108004270018969750) (lf 3326211) (lf 810733700068573212)) (node (node (lf 126456052375686) (lf 7231952420594004721684) (lf 126456052375686) (lf 126456052375686)) (lf 16443547845) (lf 3522881) (lf 810743595270570030)) (node (node (lf 35737953558581) (lf 1044932977064640562) (lf 35737953558581) (lf 35737953558581)) (lf 7852679219) (lf 3449251) (lf 1117012562409111624))) (node (node (node (lf 1206980094170578948) (lf 666607514460258312) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 57729259987013) (lf 1044953874094161990) (lf 57729259987013) (lf 57729259987013)) (lf 70926889558125) (lf 4832165904)) (node (node (lf 6107389979) (lf 882803388063301644) (lf 6107389979) (lf 6107389979)) (lf 1126020867820241050) (lf 3326229) (lf 981870486714171420)) (node (node (lf 1573038) (lf 8117450179329202356244) (lf 1573038) (lf 1573038)) (lf 16040911015) (lf 3342667) (lf 963869282075738164)) (node (node (lf 1116998273120780468) (lf 101162318004280) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 8389566579) (lf 13086818339) (lf 6375833612)))) (node (node (node (node (lf 1597587) (lf 990883183862710310) (lf 1597587) (lf 1597587)) (node (lf 68723839311901) (lf 891820483057057852) (lf 68723839311901) (lf 68723839311901)) (lf 16712130775) (lf 107214866595898)) (node (node (lf 12013707411) (lf 7305739390291907379208) (lf 12013707411) (lf 12013707411)) (node (lf 63227757748243) (lf 1099005860212736104) (lf 63227757748243) (lf 63227757748243)) (lf 115457138689183988937637950) (lf 963875879145439248)) (node (node (lf 120956816408724) (lf 6567788569145960087572) (lf 120956816408724) (lf 120956816408724)) (lf 2105561) (lf 3309867) (lf 864793387331960872)) (node (node (lf 64325524299827) (lf 1044916484659019796) (lf 64325524299827) (lf 64325524299827)) (lf 16644907236) (lf 3260771) (lf 9298276005921082507318))) (node (node (node (lf 2617319431) (lf 107759388057668) (lf 2617319431) (lf 2617319431)) (node (lf 11806492703664705601592) (lf 127557845188668) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 136905775456441) (lf 117660831105102)) (node (node (lf 810733704834072708) (lf 8560172030501967134728) (lf 810733704834072708) (lf 810733704834072708)) (lf 1531287651155066948) (lf 2105597) (lf 85766739132444)) (node (node (lf 417827) (lf 6789203541226405904404) (lf 417827) (lf 417827)) (lf 1990851) (lf 3359035) (lf 136347495497768)) (node (node (lf 16443154581) (lf 909834881834975274) (lf 16443154581) (lf 16443154581)) (lf 7449731119) (lf 3482023) (lf 963875880890449984))) (node (node (node (lf 9740205138888510980100) (lf 1098999263142862940) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 125357547602052) (lf 1044953873959944260) (lf 125357547602052) (lf 125357547602052)) (lf 8255135803) (lf 819740897712504848)) (node (node (lf 12416360585) (lf 1098953083654602760) (lf 12416360585) (lf 12416360585)) (lf 16711885015) (lf 3326217) (lf 7084369465202851627036)) (node (node (lf 57728185999369) (lf 8560117993903508357140) (lf 57728185999369) (lf 57728185999369)) (lf 7449944167) (lf 3227973) (lf 7084369478396991160372)) (node (node (lf 66524816023607) (lf 8117450195821876772914) (lf 66524816023607) (lf 66524816023607)) (lf 7718199347) (lf 3219847) (lf 1135043453861691464))) (node (node (node (lf 11745222795) (lf 7231790284410349322248) (lf 11745222795) (lf 11745222795)) (node (lf 1663051) (lf 1044953874362597450) (lf 1663051) (lf 1663051)) (lf 68727329235005) (lf 138546786926608)) (node (node (lf 12550627475) (lf 990893079265738764) (lf 12550627475) (lf 12550627475)) (lf 6241869853) (lf 3490077) (lf 1116978477548830748)) (node (node (lf 63225878437907) (lf 7453376399873705295892) (lf 63225878437907) (lf 63225878437907)) (lf 1908841) (lf 3539279) (lf 98963563331636)) (node (node (lf 33539064422427) (lf 972885284000137272) (lf 33539064422427) (lf 33539064422427)) (lf 8121131061) (lf 878300893853155356) (lf 120952655151116))))) (node (node (node (node (node (lf 286725) (lf 81368088805396) (lf 286725) (lf 286725)) (node (lf 137451705688242) (lf 8560181064089500958776) (lf 137451705688242) (lf 137451705688242)) (lf 136905641205941) (lf 963877533110681628)) (node (node (lf 1224996691971784716) (lf 8559955857719852957704) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1053962173196812426) (lf 8560280157574954451026) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 140754468946164) (lf 98961281417232)) (node (node (lf 8043618171440365453450) (lf 909834881834975244) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 16980353243) (lf 3490079) (lf 864790088797028392)) (node (node (lf 102816485367955) (lf 8560199058696801173524) (lf 102816485367955) (lf 102816485367955)) (lf 66528037642281) (lf 3490135) (lf 1135006070466281524))) (node (node (node (lf 1409392645) (lf 107758515421244) (lf 1409392645) (lf 1409392645)) (node (lf 532543) (lf 107759387836476) (lf 532543) (lf 532543)) (lf 16577650871) (lf 981891934036115520)) (node (node (lf 14161240211) (lf 9002839845076273135624) (lf 14161240211) (lf 14161240211)) (lf 8929206034056095482002) (lf 2056431) (lf 7516782608)) (node (node (lf 188431) (lf 801722100888190996) (lf 188431) (lf 188431)) (lf 942187) (lf 3506479) (lf 1135009369000722472)) (node (node (lf 64325524299797) (lf 972878685722312742) (lf 64325524299797) (lf 64325524299797)) (lf 137454927306954) (lf 3309929) (lf 1135009369000837178))) (node (node (node (lf 10134560903) (lf 118760812568650) (lf 10134560903) (lf 10134560903)) (node (lf 1597507) (lf 1099005860212703292) (lf 1597507) (lf 1597507)) (lf 9445854497302812360920) (lf 981902379597906006)) (node (node (lf 1237139) (lf 9002920909869565952008) (lf 1237139) (lf 1237139)) (lf 12618104422856248672278) (lf 3162371) (lf 1134992876326158364)) (node (node (lf 30239724216359) (lf 7748434233061047418900) (lf 30239724216359) (lf 30239724216359)) (lf 7047258181) (lf 3326269) (lf 117655261069352)) (node (node (lf 93696104730989123407757334) (lf 127557845188650) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 70926084186217) (lf 3539315) (lf 9298276011418640646208))) (node (node (node (lf 2885902347) (lf 666607512983797768) (lf 2885902347) (lf 2885902347)) (node (lf 98531217785703672605851654) (lf 9003002007648207601732) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16846315707) (lf 963856087935844368)) (node (node (lf 118757323341960) (lf 909808493555515404) (lf 118757323341960) (lf 118757323341960)) (lf 104576584825608357357895706) (lf 3326221) (lf 9150422815860589019164)) (node (node (lf 1433647) (lf 909808493555843092) (lf 1433647) (lf 1433647)) (lf 7986798631) (lf 3211591) (lf 9150422829054728552500)) (node (node (lf 66524816023593) (lf 9003001997752602951730) (lf 66524816023593) (lf 66524816023593)) (lf 16443662515) (lf 3539325) (lf 1135043453861691504)))) (node (node (node (node (lf 1138821) (lf 909808494965243924) (lf 1138821) (lf 1138821)) (node (lf 35738222026781) (lf 8560235107285029503032) (lf 35738222026781) (lf 35738222026781)) (lf 1135041812513980596) (lf 1135014318951071772)) (node (node (lf 3422724115) (lf 972868788104249352) (lf 3422724115) (lf 3422724115)) (node (lf 14765605060) (lf 1098999269853921372) (lf 14765605060) (lf 14765605060)) (lf 140754468896988) (lf 864791188308672528)) (node (node (lf 33537050976269) (lf 1098986069003108364) (lf 33537050976269) (lf 33537050976269)) (lf 1810589) (lf 3326247) (lf 1116991671687872552)) (node (node (lf 1089971177462849682) (lf 990910675210174484) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 108807456308923179341512744) (lf 3539291) (lf 864791189248278582))) (node (node (node (lf 1122437) (lf 134148203995196) (lf 1122437) (lf 1122437)) (node (lf 1581247) (lf 1044943972181000252) (lf 1581247) (lf 1581247)) (lf 66528306077753) (lf 117660831105096)) (node (node (lf 3557007381) (lf 118756383096840) (lf 3557007381) (lf 3557007381)) (lf 7852417093) (lf 2105473) (lf 136347495825424)) (node (node (lf 1237135) (lf 891794094777778196) (lf 1237135) (lf 1237135)) (lf 1925349) (lf 3277107) (lf 981890277923356712)) (node (node (lf 101716973740181) (lf 1098969576328626214) (lf 101716973740181) (lf 101716973740181)) (lf 1639378441399517284) (lf 3309933) (lf 981890277923422272))) (node (node (node (lf 13355835527) (lf 990907373118521426) (lf 13355835527) (lf 13355835527)) (node (lf 680003) (lf 8560181070686570725444) (lf 680003) (lf 680003)) (lf 9445854497302006923448) (lf 119859854573658)) (node (node (lf 12282159251) (lf 9002956938666584981512) (lf 12282159251) (lf 12282159251)) (lf 1108004270019068102) (lf 3252619) (lf 9297942725255005323292)) (node (node (lf 100067236438150) (lf 801722104780570644) (lf 100067236438150) (lf 100067236438150)) (lf 16443580645) (lf 3440961) (lf 136347495825448)) (node (node (lf 9076653869361651826838) (lf 972878686527619122) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1657395039200706664) (lf 3375481) (lf 117655261069384))) (node (node (node (lf 15944059559947) (lf 118756382703624) (lf 15944059559947) (lf 15944059559947)) (node (lf 117661100425350) (lf 972892981521170502) (lf 117661100425350) (lf 117661100425350)) (lf 2072701) (lf 98959536488464)) (node (node (lf 3959660571) (lf 1098959680723648524) (lf 3959660571) (lf 3959660571)) (lf 120410684874907) (lf 3522833) (lf 85769423749148)) (node (node (lf 16040452239) (lf 1098959680723976212) (lf 16040452239) (lf 16040452239)) (lf 15638257863) (lf 3162443) (lf 9150449850652492824628)) (node (node (lf 12953526453) (lf 118759604322360) (lf 12953526453) (lf 12953526453)) (lf 16309182643) (lf 3441023) (lf 74774039224328)))) (node (node (node (node (lf 1204359) (lf 1044916484390510612) (lf 1204359) (lf 1204359)) (node (lf 68723570860061) (lf 1098997068683182136) (lf 68723570860061) (lf 68723570860061)) (lf 8121147447) (lf 981891933365026870)) (node (node (lf 82814444134824463330082835) (lf 9002812823478508863496) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 6107619411) (lf 1044956067077619804) (lf 6107619411) (lf 6107619411)) (lf 1007735) (lf 1135009369000722448)) (node (node (lf 85837127663781805736280084) (lf 1098999263142838284) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 778327) (lf 3195179) (lf 100063074762792)) (node (node (lf 31339638579221) (lf 8560280123490093989908) (lf 31339638579221) (lf 31339638579221)) (lf 15638249700) (lf 3514795) (lf 1116992771199664182))) (node (node (node (lf 1613957) (lf 118760409915460) (lf 1613957) (lf 1613957)) (node (lf 1581121) (lf 1044950569250865212) (lf 1581121) (lf 1581121)) (lf 13872496543863466164280) (lf 13087146056)) (node (node (lf 10537312389) (lf 7748515291257270468616) (lf 10537312389) (lf 10537312389)) (lf 6241689621) (lf 8658034801) (lf 819740897712603164)) (node (node (lf 4362346513) (lf 1044916484390076436) (lf 4362346513) (lf 4362346513)) (lf 1990887) (lf 3359031) (lf 117653516124200)) (node (node (lf 12416622741) (lf 101159096746026) (lf 12416622741) (lf 12416622741)) (lf 7584211047) (lf 3408241) (lf 105560633098304))) (node (node (node (lf 7305658333200028598407) (lf 134154915053663) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1728707) (lf 8117513256112264724548) (lf 1728707) (lf 1728707)) (lf 8389615707) (lf 1135043458626453624)) (node (node (lf 14429905047) (lf 8560280116893024223240) (lf 14429905047) (lf 14429905047)) (lf 1108003719927611542) (lf 3350935) (lf 810733702350274588)) (node (node (lf 31338833174537) (lf 7305739396888977145876) (lf 31338833174537) (lf 31338833174537)) (lf 2007269) (lf 3547567) (lf 1116988373153153070)) (node (node (lf 31339772813353) (lf 1098976173398392882) (lf 31339772813353) (lf 31339772813353)) (lf 7986896979) (lf 3506553) (lf 1135026961187029064))) (node (node (node (lf 3154255887) (lf 6567707497755597504520) (lf 3154255887) (lf 3154255887)) (node (lf 40136939708425) (lf 8560280150977884684358) (lf 40136939708425) (lf 40136939708425)) (lf 70926889558077) (lf 5234819088)) (node (node (lf 10537361547) (lf 1098976173398310924) (lf 10537361547) (lf 10537361547)) (lf 1126020317460381850) (lf 3375389) (lf 9150548916650155622428)) (node (node (lf 1466419) (lf 8560172037099036901396) (lf 1466419) (lf 1466419)) (lf 16577781959) (lf 3359055) (lf 98963563282484)) (node (node (lf 1531963) (lf 1098979471933276216) (lf 1531963) (lf 1531963)) (lf 7852679221) (lf 107215269134352) (lf 107758515421196)))) (node (node (node (node (lf 873778601320824964) (lf 1098969576328912934) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 68723570810909) (lf 909834881834975292) (lf 68723570810909) (lf 68723570810909)) (lf 16712130743) (lf 963877535123947578)) (node (node (lf 14161191059) (lf 972878683709046792) (lf 14161191059) (lf 14161191059)) (lf 1089990970954113218) (lf 2105595) (lf 981890277923356688)) (node (node (lf 14765236378) (lf 747678906030800916) (lf 14765236378) (lf 14765236378)) (lf 17181671640) (lf 3326251) (lf 102259413696552)) (node (node (lf 64324987412501) (lf 9003056024455457079316) (lf 64324987412501) (lf 64324987412501)) (lf 7315742795) (lf 3309923) (lf 864793387868880954))) (node (node (node (lf 4764803079) (lf 1098986069003329604) (lf 4764803079) (lf 4764803079)) (node (lf 96718788228421268288241696) (lf 134154915053628) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 136905641238745) (lf 119859854393422)) (node (node (lf 3691175955) (lf 9002893888271801679880) (lf 3691175955) (lf 3691175955)) (lf 1531287651155066900) (lf 17249050817) (lf 85767141785628)) (node (node (lf 1482885) (lf 801722101559345172) (lf 1482885) (lf 1482885)) (lf 1089999768121016514) (lf 3391803) (lf 138546787188776)) (node (node (lf 1098979476296319124) (lf 118760409694250) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 16040943791) (lf 3506545) (lf 9298122889031309770816))) (node (node (node (lf 9740205152082650513412) (lf 127550597431391) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1630279) (lf 118760410021956) (lf 1630279) (lf 1630279)) (lf 16980599027) (lf 837755296490422288)) (node (node (lf 14563844233) (lf 81366679191564) (lf 14563844233) (lf 14563844233)) (lf 2040025) (lf 3178765) (lf 819740898920677404)) (node (node (lf 1333122668064743432) (lf 828743702544842772) (lf 1333122668064743432) (lf 1333122668064743432)) (lf 7986815079) (lf 3260741) (lf 819754093060210740)) (node (node (lf 66524279136297) (lf 9002893911361545863218) (lf 66524279136297) (lf 66524279136297)) (lf 111830139851395719213236274) (lf 3375485) (lf 136347495825486))) (node (node (node (lf 11745222791) (lf 7305577260705321746440) (lf 11745222791) (lf 11745222791)) (node (lf 12175328519692063694914) (lf 9003056054142271029322) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 68726792364093) (lf 1135002771930857488)) (node (node (lf 14698111123) (lf 107756703416332) (lf 14698111123) (lf 14698111123)) (lf 68725718605853) (lf 3522845) (lf 9298275991627431346204)) (node (node (lf 92487031301390908245950482) (lf 8117459186528457113620) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 66528037642343) (lf 3375445) (lf 1116991671688085556)) (node (node (lf 32439015923739) (lf 8117450199120411656248) (lf 32439015923739) (lf 32439015923739)) (lf 8389566565) (lf 878304192388087836) (lf 7248535564))))) (node (node (node (node (node (lf 155659) (lf 81370236289044) (lf 155659) (lf 155659)) (node (lf 1126004372998078618) (lf 972888582535069752) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1135043461982863588) (lf 981891931620196380)) (node (node (lf 1224996691971784712) (lf 666607518889443336) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1663173) (lf 9003002015344788996178) (lf 1663173) (lf 1663173)) (lf 1153060609606975708) (lf 98963563118608)) (node (node (lf 1286173) (lf 990899676335603724) (lf 1286173) (lf 1286173)) (lf 14832853149) (lf 3162407) (lf 98960878764072)) (node (node (lf 133603213615283) (lf 909808495837659156) (lf 133603213615283) (lf 133603213615283)) (lf 62129453998121) (lf 3359067) (lf 9298276004821570879540))) (node (node (node (lf 4630618117) (lf 14496292924) (lf 4630618117) (lf 4630618117)) (node (lf 516155) (lf 1098986069003108412) (lf 516155) (lf 516155)) (lf 2039929) (lf 107215269527616)) (node (node (lf 14161436819) (lf 882780298319200264) (lf 14161436819) (lf 14161436819)) (lf 6241804357) (lf 2023663) (lf 136347495497744)) (node (node (lf 86441664369572614215221262) (lf 828743699055067156) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 942115) (lf 3522863) (lf 105557948629032)) (node (node (lf 11363716799950966136882) (lf 882796790993616934) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 13429788193594314408036) (lf 3178861) (lf 9298276008120105762874))) (node (node (node (lf 11208302727) (lf 990902975072010314) (lf 11208302727) (lf 11208302727)) (node (lf 565315) (lf 134148204101692) (lf 565315) (lf 565315)) (lf 9445854497302812360888) (lf 117660831318102)) (node (node (lf 1237127) (lf 972892977360420872) (lf 1237127) (lf 1237127)) (lf 12618104422856248573974) (lf 3187075) (lf 783712101901647900)) (node (node (lf 56628003282983) (lf 972875385979420692) (lf 56628003282983) (lf 56628003282983)) (lf 7852630117) (lf 3350935) (lf 1135024762163740712)) (node (node (lf 101717107859607) (lf 134154915053610) (lf 101717107859607) (lf 101717107859607)) (lf 1657386792662171752) (lf 3178869) (lf 119852807864392))) (node (node (node (lf 5033517067) (lf 828737101985054728) (lf 5033517067) (lf 5033517067)) (node (lf 98531217821732469624815622) (lf 1044942872938086468) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16846250171) (lf 981870486713761808)) (node (node (lf 118759605059732) (lf 118757188075532) (lf 118759605059732) (lf 118759605059732)) (lf 121510733439179) (lf 3375377) (lf 864776895194464284)) (node (node (lf 25841409253391) (lf 118757188403220) (lf 25841409253391) (lf 25841409253391)) (lf 6912794663) (lf 3227975) (lf 864790089333997620)) (node (node (lf 12416639157) (lf 9003056040948131495986) (lf 12416639157) (lf 12416639157)) (lf 16577880275) (lf 3359103) (lf 666607518017028104)))) (node (node (node (node (lf 1204357) (lf 945837291984273428) (lf 1204357) (lf 1204357)) (node (lf 68723839311931) (lf 990910677626093624) (lf 68723839311931) (lf 68723839311931)) (lf 1135043461982748852) (lf 107215269134376)) (node (node (lf 3422740499) (lf 828737101985300488) (lf 3422740499) (lf 3422740499)) (node (lf 12322920488879339945998) (lf 127557845221480) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 1056891) (lf 1116992771199516688)) (node (node (lf 51129237020685) (lf 1044943972181000204) (lf 51129237020685) (lf 51129237020685)) (lf 16980353181) (lf 3424553) (lf 1135006070465789992)) (node (node (lf 1089973376486105234) (lf 1044953870738718740) (lf 1089973376486105234) (lf 1089973376486105234)) (lf 108807751456828358694338600) (lf 3178845) (lf 9150449851752004452406))) (node (node (node (lf 13221568645) (lf 891820484734795844) (lf 13221568645) (lf 13221568645)) (node (lf 1564859) (lf 1098987168514752572) (lf 1564859) (lf 1564859)) (lf 13872528070710259515496) (lf 119859854393416)) (node (node (lf 10182836931262867980292) (lf 990866690986704904) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 5570600981) (lf 8658067577) (lf 138546787516432)) (node (node (lf 104463940632718) (lf 909808493555695636) (lf 104463940632718) (lf 104463940632718)) (lf 1990885) (lf 3326259) (lf 105560632983592)) (node (node (lf 12148170901) (lf 972885282792177702) (lf 12148170901) (lf 12148170901)) (lf 1639378441600868452) (lf 3342701) (lf 105560633049152))) (node (node (node (lf 11208417415) (lf 115455969452114) (lf 11208417415) (lf 11208417415)) (node (lf 1614019) (lf 9002902928456405270596) (lf 1614019) (lf 1614019)) (lf 9445854496202495295672) (lf 1117012567442522202)) (node (node (lf 14429642899) (lf 1044953869933412360) (lf 14429642899) (lf 14429642899)) (lf 972895731106496662) (lf 3285391) (lf 7084360458003596869660)) (node (node (lf 126456052433063) (lf 9002812830075578630164) (lf 126456052433063) (lf 126456052433063)) (lf 15638241477) (lf 3473729) (lf 138546787516456)) (node (node (lf 9076653868811560468630) (lf 9002839868166017318962) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1990771) (lf 3408249) (lf 1135024762163740744))) (node (node (node (lf 15944059559941) (lf 1044909887320064008) (lf 15944059559941) (lf 15944059559941)) (node (lf 126457193447558) (lf 8117513257211776352326) (lf 126457193447558) (lf 126457193447558)) (lf 68727732084845) (lf 100059182333968)) (node (node (lf 6107144219) (lf 882796790993436684) (lf 6107144219) (lf 6107144219)) (lf 1126020867820241098) (lf 3391763) (lf 1116978477548503068)) (node (node (lf 1071961176664227982) (lf 7305793440084505690132) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 15638257831) (lf 3195211) (lf 9298023803242437673012)) (node (node (lf 16711622837) (lf 990893079265771576) (lf 16711622837) (lf 16711622837)) (lf 9224480056519836713138) (lf 3506559) (lf 1098953083654496264)))) (node (node (node (node (lf 1597575) (lf 81371108990996) (lf 1597575) (lf 1597575)) (node (lf 35738221977629) (lf 9003002001051137835064) (lf 35738221977629) (lf 35738221977629)) (lf 7986896983) (lf 1135014320695902262)) (node (node (lf 10134659219) (lf 828737102253850632) (lf 10134659219) (lf 10134659219)) (node (lf 7718232147) (lf 9003056064037875679324) (lf 7718232147) (lf 7718232147)) (lf 1007727) (lf 105557948629008)) (node (node (lf 85837127663781805736280076) (lf 1099005860212703244) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 778319) (lf 3244331) (lf 1116992771199516712)) (node (node (lf 64325255864371) (lf 990873289130475540) (lf 64325255864371) (lf 64325255864371)) (lf 136355080093924) (lf 3162467) (lf 1135007169977581622))) (node (node (node (lf 1105927) (lf 990899676537126980) (lf 1105927) (lf 1105927)) (node (lf 70922862567457) (lf 115455969345596) (lf 70922862567457) (lf 70922862567457)) (lf 13872528070710259417144) (lf 136352529055816)) (node (node (lf 12147990677) (lf 972885280778911752) (lf 12147990677) (lf 12147990677)) (lf 7852498965) (lf 8658034753) (lf 837755296490520604)) (node (node (lf 319523) (lf 81371108556820) (lf 319523) (lf 319523)) (lf 1892547) (lf 3424567) (lf 119852807815208)) (node (node (lf 16443187381) (lf 118759604289578) (lf 16443187381) (lf 16443187381)) (lf 7584211023) (lf 3441009) (lf 1116998268757852224))) (node (node (node (lf 1122313) (lf 1044956066809110620) (lf 1122313) (lf 1122313)) (node (lf 1613893) (lf 8560235113882099269700) (lf 1613893) (lf 1613893)) (lf 8389615675) (lf 85764591550480)) (node (node (lf 12416376981) (lf 9003001974662858768392) (lf 12416376981) (lf 12416376981)) (lf 16711885015) (lf 3178761) (lf 9150395794262824747036)) (node (node (lf 57728185999399) (lf 972878684514353172) (lf 57728185999399) (lf 57728185999399)) (lf 1876165) (lf 3178821) (lf 1135002771931070510)) (node (node (lf 66524279136309) (lf 7453367409167124955186) (lf 66524279136309) (lf 66524279136309)) (lf 7986896947) (lf 3539321) (lf 136347495825480))) (node (node (node (lf 5301739535) (lf 6789068426640514777096) (lf 5301739535) (lf 5301739535)) (node (lf 57729259986953) (lf 9003002008747719229510) (lf 57729259986953) (lf 57729259986953)) (lf 68727329366109) (lf 7516520464)) (node (node (lf 12550643867) (lf 101159096745996) (lf 12550643867) (lf 12550643867)) (lf 1810525) (lf 3391773) (lf 9298122869240100470812)) (node (node (lf 32439284441139) (lf 882786898073387028) (lf 32439284441139) (lf 32439284441139)) (lf 16577781927) (lf 3440975) (lf 1116991671688036404)) (node (node (lf 33539064487979) (lf 7305793459875714990136) (lf 33539064487979) (lf 33539064487979)) (lf 8389599349) (lf 117660831105040) (lf 111057050353676)))) (node (node (node (node (lf 872488965) (lf 107758515421226) (lf 872488965) (lf 872488965)) (node (lf 11658630518499585720348) (lf 118760409694268) (lf 11658630518499585720348) (lf 11658630518499585720348)) (lf 16577880279) (lf 1135014320964337722)) (node (node (lf 12013723795) (lf 8117396129536604045320) (lf 12013723795) (lf 12013723795)) (lf 981902380672499858) (lf 2105591) (lf 105560632983568)) (node (node (lf 14765236372) (lf 7231871355800711905300) (lf 14765236372) (lf 14765236372)) (lf 876645) (lf 3359023) (lf 102259816349736)) (node (node (lf 33538930286613) (lf 1098959680724369428) (lf 33538930286613) (lf 33538930286613)) (lf 7315742763) (lf 3342691) (lf 981886979388538938))) (node (node (node (lf 2617434119) (lf 990900776048754758) (lf 2617434119) (lf 2617434119)) (node (lf 11806492703664705601568) (lf 1044956066809086012) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 136905641238713) (lf 13087146062)) (node (node (lf 5838659603) (lf 972886380290555912) (lf 5838659603) (lf 5838659603)) (lf 1761367) (lf 2105593) (lf 963856087935942684)) (node (node (lf 1876149) (lf 7231925398996240449556) (lf 1876149) (lf 1876149)) (lf 1876069) (lf 3178813) (lf 7516831784)) (node (node (lf 1499191) (lf 990899676335603754) (lf 1499191) (lf 1499191)) (lf 16040911023) (lf 3539313) (lf 981890279399964736))) (node (node (node (lf 9195012228) (lf 1099005860212703295) (lf 9195012228) (lf 9195012228)) (node (lf 47834058006599) (lf 1098997069488488516) (lf 47834058006599) (lf 47834058006599)) (lf 16980599019) (lf 864776894657298448)) (node (node (lf 14564139157) (lf 801722100888010764) (lf 14564139157) (lf 14564139157)) (lf 1794139) (lf 3244301) (lf 9150404801462079504412)) (node (node (lf 10994520702000933650442) (lf 9002839851673342902292) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 7047274567) (lf 3293509) (lf 819754093462863924)) (node (node (lf 35737953542185) (lf 9002902918560800620594) (lf 35737953542185) (lf 35737953542185)) (lf 16577896691) (lf 3391869) (lf 138546787516494))) (node (node (node (lf 95667109314694) (lf 7748299118475156291592) (lf 95667109314694) (lf 95667109314694)) (node (lf 12175256455500754599946) (lf 990910679370924114) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 114852675792889672658288700) (lf 819754091852234768)) (node (node (lf 12550627467) (lf 127550328635404) (lf 12550627467) (lf 12550627467)) (lf 8389369885) (lf 3359007) (lf 95662343831592)) (node (node (lf 92487031319405306755432466) (lf 8560181044298291658772) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 66527500755017) (lf 3490133) (lf 1135006070466002996)) (node (node (lf 67623924949035) (lf 8560172056890246201400) (lf 67623924949035) (lf 67623924949035)) (lf 8389566517) (lf 878307490923020316) (lf 134148203995148))))))
set_option maxRecDepth 524288 in
private def p15810 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x8122c9c22515cd162e1238ade8aab0e845724241844a09020b1c13902c5058609c816084c3092413042678492099a0e2c2290389052609b814882d308ac0b4428184960a020afc13902bd05fe09d817e847b089411e423b844a08ea11cc22504710966123825884c70924131426584920992134c24904d10b9618982e4851f0c5c14745538aaa154a293c5550a4d13b62aa84ec824f1654093457f8b2a15fa27dc59509f515e62ca85788a8f16542c544eb8b2a13aa004c547001115162a3854489cb151c27244db8a8e136a297c5470a5d132e2c984ca89c7164c27145b98b7616e2288c5bb0a2116662e985988a67174c29945838ba6160a04ac5e10129170e2f085de8b1317842c4453d8bc214f22cdc5e90b3513462f484d08b0f17a42c345758bd215d229dc5e90a7514d62f485348b6316c42e445918b6216422a0c5b10a8115c62e5857089bf172c26f45038bb2140a171c5d905c5126e2f8849a8b8317ac24d459f8bde126a2cec5ed0935166e2f3849a87bb17141ee45998b820f722cbc5c307b90ca62cd83288a0b166419445038b2e0ca227fc59f065113be2ce8328824f141409344d38a06049a268c4ff024d025627780948013134c00444cb89a20022262c4cb00110b8e26280088403089c10042c786260b8a162c31505890a4618a82c685070c5c148427f849609fa13ec24b0505096e125827c845f08bc12d402f849e00ba121c22d04852ad61178ab486ef09541bb4b1183da2b4a577c3a115dd2afe1138abe899b0924266416f846605ba142c2530509073611881cc839f08c40e7429d84aa0a72587c22f0409080e1178202854b0954152429f84aa0a7a0e5c231039509c6128827084df0944137426b84a209aa136c25104d90a8e12a82a294a707ac5294ae186aa2b82562c2311589140628081268a1f174c28745858b2a161229bc5d30a6d053e0a6814f00160cac0a0407d80fa01ec00e4b0d866e005c0a84a538462107406481ca9313262415882ad12e126264c482b914a50a8612a82a0961704cc10680ed02292c2615c82b114ad16060768315160e0a542c385890bd2178427a8581022a048416244fd8aaa13f2583c0f308b60a54171425b88c60812017c02f04b5072611880c9039117462e985d0960b1eec14a87be87270dbc1c942a187da0a8251cc96d14720abc51342a1814e0a82581c337002e054a103c22f040d14762a3851c86ef0274151437386ee0dcc255417d827605f2580c2af116d2bfe12a809d05412ad62318206848712f4121451f84aa0a8226cc59309b1135606481cc87af2ad428f436580ea05a20e0c36507ae0704194814909aa167a104c22f041103de07b811c95fb12bc1fc847e95f70d141c74af9877e0ef419e4a73827201840b14a4994e6296c13b8a4894e709e413a8a7295ef128c24e844c95eb032c1684af382520392578c22f07c20f941024aef8272019c0b1455f8b26157a576c12901d1235e1ab8035028113ce2a384f29193232446b82ad117111ae196832f08d5103e1bc840e95d702b408a4ae9845a130c1214ae7896608f2570c1bb15c114b61a3852c95cb019c0b045298bb214a2571c1b515c300c40a041c38452070a56fc02304b12b762f4851e89ef178427b4adb819603a2561c41515852b661e58ad7956a15d256ac45f08ba0cf2569c22d04852b461dc83ca959f0ee40a28168958708a40a283b902d204940e24abf88b603cc1004abd87da029c0c6495786522b3c1d644cd86ce010413343af875e2b0a227c03d00b90ebe5098355142a2af41d7889d12ae1334503824b06ae27ec13c833f14260e74564444b889e127c225495780462afa266c4cd050e27ea266c355142a0ae415982ad12ae283c504809d09992b062638556899b0cc419782ad15810ebe266833f06ae27ec4db88f9004e0eba567c5a70bb2165a566c39d075113362668331005a00741ab89fb06aa285415c8957055a02745044acb873e0ea2266c4cd06ae27ec01388f8899b26dc1ab89fb14260e7c0248a0304e609241aa8a15067e1332564c259075a2b1e2ad85a98b9616a255fc35713f5144e55f8512958b109406a81ca95870d445084ac194120b9c151456d8ada2afe2ec8556875f004c006835114220d5c4fd8abf04f20eba55fca13073e0d5c4fd824706aa2854266c2590ab613342d483ad157b11e44f643af80be22721d5c013001a017a0e3c42501aa0b42027c1c7009e054a18fc3af063e0eaa55dc0d7025d2ae61ce83ac891b25b40db8950800b00140018ab8812f026404b812e8917122c24e848c95730f4c0be450d8192079c07144d589aa14322b4c5930ad12aae5558512956f126c1e585e7156b17a42d94ab38bb215b22b1c3550281131e26385629563176428949bb819604ba2d1c39f073a26ea264c4c90b4514b623c83ac899f133c296456589921592557c3ad155b15b4555c5d90b4d176e25883ca8a13176c2844aa9813602ea553c24f04b5141e2ec85068f1f14ac28bc5cb0a2d13a604e80ba81a316ec27440cd81a2033400e4717818e031400e440f80a6054a11fc225047d06b60d6809b03191026207832f081107560ea81e103a6077c38b41d5954e1e3c0ea8730954f075c0f18710954b0f940c64aa382520472550c0c901d12a7e095811c917f09cc13c88be953b026c00e833b031d) (q (ReplayFast.packedGroup 6 0x54069811901752fde107845717eb0fdc23f42bd87fe02b415e40cf85a6033c1664bf38fb60fec3bc428381860a0a5f8c45501de2fbe23f84fd02292fb61ff83cc8507097c20c828297d7006400a807e8aef030c16242838aee0a0a067c0cf05452fa6005826e9493170c2e74125824a0a0a45fca49117d2f9e1b38268839b040c07d82a281ab03540e64be585ae11325f1c3f708712f86099821b0b252f7e2c4854a8887110c1cc4bdd8e5e076c38a4bdb8e2a074c3854bd983e20e625ebc05302a122fe46788bf116d230e46188d904e622f25eac97517822672285c50b0ad213325e9c2d916852f465588554979f17442db4bcd809209ba589cb1304b105f6046817c96e3092c5b845c5869217125e5c061175d266617f899896a30d2455c4ae585f62b92567c22b159d2d1e0ac8b4689270b645a844678266124a102c4670409155609c8554962312f45884bab868a2eaa5e4c061073e058204bc09701752d162128b4487270d3421e8392978f0da41b584aa838710540e14a8194f62a2c1708a80978b0cdc198839087470e8c14244a986e209ba069c4a9094e034c1698bc3809a04ba5e0c2b305722652595c3b700ee15442a784eb0af216e45958086977f01dc1db8282977b130c18e417d87a605f25ddc047177300b402f4bb786aa2eda035c28900d52e161aa81b717092ede0db8140976b0d5c01a8aa69767064c46b4bb18ab616a41d34b6982720d045b4418f813606bc0c7832f02812ebe0898072975b0d545714bab84f2162a02ec27900b92ea612c856109ca01ca5d3c33504d52e9604d818e83670f9404d81b3031d10be217859d8ba21672152c33905492e8e25c83b7026a2e8658a8240973f12e411d4b15962a153a5cecb3508fd2e6e024826c861f12ec187831c973311a40818208963f014c58f4b1396260e325cbc443072d2dee0318b7a87b30f641ed8200972b018c038428180c60a02132c35f04ee00f41324281873a0a025c9c46309092d1e1b08b4697230d7c13b838e95330c6454c4b8f81960b3a16ac42505a92abe031839d155e0a0207fc0ff04052e3625b823d0bae10ca5c5c49309a215225c4c00702fd2e1e1cf83ac970b110420545d78aa6175a5c1c4b70866175c2a98240970312dc1204b7f866a0cbc1cb4b7d873e0eb410a8aee96f70b8413e4b7984e609625bbc277089d2dd65af851b09c62d82116c233045a05ca5b9c3e30a3d2dc61d085e915dd01760ad802300b92dae0118b6a8a27144c12c4b6f85ce0a725b6c06100e12dae12c805d8ac2136c02e4b69873e140a344c689022909861af826096cf01241384b6580ce0e8413e4b638b660f2a24dc52709352d86030807296bf07dc5aec39f14e52d6e13b835f007a099a57dc27306be2bea5acc2c915fd00be1a7802e96af0f8c1bb4563805a158a5aac22708ae166a3b1cb550ece083c3b14b55842608643ce4b538da21de410a876296a3032c18e849f05a52d3e209842e957b01e455e4b4d81960392179c10308d20bca5a5c4bf08912c6658c8240838b106406181c496930edc1e44b3187061d42564c38515910b5606a82d495d7104c21940a1814a0284097476581862cc21cdc0ef05f62baa1ccc39906560e6a068c3b900ea13d427c8add01a216e43b24b47807605225a2c0d505a52d0e06582d285e3095412982f0966310640e1499987fe02b44cc4577966215da561cac3010d17be2f7811489df00ec1b084ee968303bc1634b3f80e213942b04b13899215623c1ca3d12ce0ae450f478181f20c1c08e477d865a0ce42054777869a102a3b6c1e915d11a2627d8550895b0d441cb43cd8f060f341868689095a12e418e876d0e1b2ba406f811e8d131e0c3be83b70eee0f341868689167e04d43b684c3063a1c3416c83870f020f2c56b8b12967f1a243be80770f060edc3bb870d16770e1c02c85d886230c4459d4b3d89ca16ba59dc11f15c2122a592c575051d2af61dd828e8f0f0a1414646d7804e01ca2e9c461060a1222249c21b16490bd655e82f4879b1a2436b870d0ba61e0c3bb876d070e01642618493079a139c25885750f0e2c4c185878116730b6418e476595a20d940ac80868ba71e0c09884b90ba62c6c106821b0eca1e1c59bc46309760c2c2444481896608fc2408b358b86152a599c0b501620072598c58305212cb616c8ada8ba7153c2dc85510af213ac59685d2819b03340e64b2f88d20bd20e5c0c903952cb63bb877d076e2cae03b828304ee0f2a2f7c4f70a0113f627e85e4822f045c2f78084965304b40724b27808e0542592c4b3047d2c8e1db828e964301640434b1f86f209c2172c0ef05fa115417244938d1204c402c85d2879b04c42e9877d09d60edc2de83ca878f0f3424983c6963b04cc58dc4b9047d2c662758550962f00b40a04b158b720f2a589c77d0f0601dc583c3b704be0a0a2dfc5530b7d2b9e01685e0808b011402f4ae581de115414a82c695bf0e1c564c3b707952b0e2ba84e68be30eec0b445d9810e17641e545ef81a213e22f6c455058d17ae09680e88bd3147427f45e7806217861a88140808b010c022812e89df132c27745df824e167a2ecc4ed0b7d174e3be85cb80ee021a2e4c00b002a02ea2c0c2fb0b0117161238ac889ab08c426a41c1826e07022ddc1dd158516561898b0686cb08ac1b242058466) (ReplayFast.packedGroup 6 0xb4261ecc3d187e2a440db8a10987f0ae44c74c3d836a284261dc02904b130e61e9817e8cdf19c40ed866e971307dc5c481629847032c20d82db05a12fa61fb8a188eb707743ad424d807a093426382e305362d6a5a4c35115c52ab6260817281eb064c07a428f80ee04cc1128317121e2e8c2a88be9051d10d620e8434851f153c2dc85510af213ac25c813516920edc03b8341051e02141ce806d075a2ab458c4bd3893e06045294baf8826308a555c3ad15562bba260c4c117a5272e0318bae886f0d440c9814082ef05dc4e5415182d60542175c02b05d50e4625a854d0a9e17442dc8391086d2b0e03b8ac3177d30de19583350819070e10981c2986b10742264c3387ee1c3a618c29514190d2e1a4834506962a6a616cb45119a0352614c025021a01ca60fc4e50b5e14b2600c13900c20b8a59fcb3f0b15070e0eb817708ae0fe40e18531034d070e29a853b03852d0617d8b40859b106c166410186da09aa07ec10101f920a64148825056a201a5f9c47f166a30025f6c10308d2081a5e9c1f115a52f3e2f28bc78aa608fa2ebc5d708612d0e0f8817281fb03f400e4b2f82062cba553c033154d2cce15988508adb009c58d856d04b12c9e20d844496430b2414e4b1b862e0c4c58d425b862e0c4c1ce825a84c30c5c18a82609637018c13f42eb813a0072032cab100ca058c07882e2853f0bac151829f083e2d0a58cc39d04f9017601d805c95d7109c1fb840915212b3e16d832c893701e424d4aa3962e0cac5934a9f808e017a118c231083a12aa54ec05306f209ba524cbf313770fdc5f643e787d20f9c255478794922bf21efc3e107be12aa3c0c135096e2bac1204763826a2c822f8c0790be11c3625d8ac505b2071c18e8305014d13de27b854b04710f5e09a83d68c272f3c55e449f8192107452981eb01ce06cc5a5446b826a01dc25c83b70bb1117e0f78398886b07ac26a43d79632021a1d1c385096a01d456883d7159d0e4624c83ca865b106c169430f877201d459d41cf869e2a9a0b6c26b06e20dd4255411d978e0e4207ac3fb01e9046e25f82dd063903de6108b0917a903d61e683ff0ea103661c1870a81630c34058870d177902d61c18119157902c618680b1185a235a058c0b106361d8c18680f501ee046c06c80b481ef04a405a811e81eb0c343c0811d09120a3407a845f050902d605a8c2d046603dc25381cf02d604bc07c80f502820cb43c340f7846603dc0b6812f01f203d41d1828c81ef30b405a80f7046612ac0e7816b025e03e42358140839f047405bc12b02dd02c63b18233061a0c7424f84a1023e02c405a80b7086a2f4c03e89bb01ea2ccc029816e816f0c343b1811f163602dc18e84bf093e0c3c07b8781023a2a8c54f861301ea2bb40f980b5016e073c0a58b32839f073c54e8ba5174e015258dc30d0ec60c74250811f016a2a7c02f804702dd1d8e1868b1b177a05ca026c04d04d9184e2048251049e307c31c87630c2630a43174c2f826a08fa616c0b7023d2c6e58d8172983b0e0c1dc8c1d169d30ae09a84b9165608fa614c3ff05f2290260cc3b902d20f5c55e4a7d94fa2a5c1708a8896370c3438643c987720f241eb8168957b12d458d449b87762af460c816884570c5c11583bb093605a2092c3b7096a0e0c1e585b70b7a160c0924a5794c20aac52b41258af20492613c3e30539309619a839098470e0c21b4c21982629a260fcbc5117d30765e783ca85070edc1414c1b8092017a60cc5790a491ade10786b6982f1c7435d820d0e4d2f5e35c8733042a1c6a0c1c4210305035621280d4919b0de45eb4795919a1e540ee81e50f151e563ca81d90f61143e287854c8c8f191c14a864c982b01a4176810498272a24157899c94f304345ba48cd8e4e1cec0ed871290df304c397436986d20d441ca486b90d609cc43748b584f209d453c487f916a21ec43f82ad111122d645a82b9055e233245ac8bd056222d20dcc1b901c9304e390820d0d812f765ee874c98230d041a48a5a87db1c5c07440a787da029a58ec4a50942122258ac4b9162a2c723cfc0ef01da1e7a58dc3830795243e25c82408f4f09d448746fd8b7e2c6a163c45501de0bf416346e58dfa083c10d86e48dfb1bf410687a68403197435141c38386048c1004c0f85ee0a32606c6a3043a1a020a4c0410291197632e865f042a1a4a27ec21d09f91976107821b0cb92bae2eb8aea98170b640734a9995322a4a053c0a705452f9e0208be69813302410c821b0cb1302633582170d15301e10986e2980b280c508827313f5300e108879c980312dc11e4bff841e1b8a5fec21d0f892fee51d8a1f04f222b21b8c37104d506660cc89ce93eb27d44a8819d139529de10b82190df929965328a9704e629da5fcc38311aa2afe53a827514c10a46005800d00fd0496209825f024a0a42069c4a1094e0b645e9831d06e2034a0bac175157d2fa6077812689fb115417e80ef09f904665e781188737085c1cd459386d20e52069cbe901a510ce09982170479060e0f38182878304cc10d85930bae10ca19cc33506720f0227ec11509fa2bf25f7c2ff17dd17760c082068b83177423f4589862a2b9422a84398b121702219c4af07ee10ca21ac25504a20b320c1c183039503ce22d80f3058d0a0e03b8282823310e4248843481a72f34135826f169a))) (q (q (ReplayFast.packedGroup 6 0x5de10581d302ed17d61d08aaa8bc7009c5b0459581da0b822bdc0cb159d0f5e03b83d68af304d448742d583ca0e1416a457785f61652243c20f185d11c62308486877b0ef40b7442f85922c7a191c32317610cee58f8c4309a90cc615a82af14150c1e25384a1088908ee2598b9d04750bc601185c485ab12e45d04017802e229c13b8a22802f09d413988b08023005c16e801081ef0b7407b425584ee27da129c89b04e62282128c27504f22812127c2dd17a503e620c857681ef0c2c3124087844a03bc5c5401b87f607843c040118bea0044043801b18960bc412a862b0616180c31e863f178a0bec1c18a84810f004400d8c4b0c5e18f2008c01b189603e41858647178a094c05882f10706006c008824f04a20c1c07b825f1622178c2fb8605010e0bec235805717f1094e008862281f303e400d8011166e186207cc01b002203e412f8b370c3903e612a825114da0c64537801b18960bc40588bc514e20e0c32682fb0c11006e00882f104a2094c12a801b01f2187c59786510bea192c14a8653178a18e41c1825f14e103e6008857905fe03e416a857905fe02c430342d585e20cec198840707ee0be454c857905f211c417f82f107ee12bc00d831706760cc42038011178a15ec07c82d50c9a0edc1c1885f085d03e61298255165e03e42fe45e384a609543084579802e17d417883f706320cec19884070022093c1288255150e2f14532862285df0edc55e42b188260a54091c2c5024617b200dc62b06760cc4203801105e2094c12a863f178a190c30d838307ee2cbc548863d063229f2008c0b100220ac4127857905e20fdc043820f06760cc42038255147215e40088087041e0bc417783f706760cc41588407049e094451e8a2f144e037445982750c010046276857905e20bbc1fb833b06620ac4203801b049e004412a80bb0bf6084c51c457985620bbc058860c88b7083411f42ef85e20ac42f182ef0af212d432942ef84a60954228845b0ca20c0c17745798562178c32182b10bc6194c15885e30bf20c5c17882b10bc617fc11383b70b3e15e403b85f50c962c1c31c45e385fe178a305c3190519178e19d83310562101c178821507ee093c12a8a3908ae0bc4257821507ee11fc2f184fb01522c2c31480868563312c305863705e218ec18584bb05f617d431682b1063918b622d8313044e18d431684b5076e104c21c85948563182c31d830b0bea0bec5e2833b06620ac42058b11010e08343208c4901ba3112320c2f1049e095452a8a610706191a31dc63705e20c2c5e285f50162182430086050706097c18346378c6e180e05886028c6f182c178824f04a2094c12a82fb061618fc5e2862b07062fe45408a6101ba3122317c2950c75163625b8595178e1632305c2f10c9a0c2c5e2862f0c7a0e0c183825f0bea19122bbc2950aed0b5612882550826105416a42f186760cc431b8bc50c92101c32a86410c9e03e430582ff06060ac6127825104aa299417882b101ba2324623827904ea0c1a320c6410c6d192631b8c4b0c9e190632486408f1f22e4460827311a9192612882550bea192412f829514da0c6453782fb0162182a344c4b5183917fe1288255082610542ff4615961e127456942d58c8a0b5430a41298252039a314c3310022130c56981ed0281189e25c83ca8c2f1a2461746118c3a2cbc32245f388aa12cc23f433783ee05fc3c78aee8613244c15c88e6848b28a41398a3a802f005c198824f066e09441228395117d0916314830906620cdc1228b030be60e5430b86111362055461e46178c22056c0ac8617134917ce3088627111a233c0ab8617113909163088629048a17cc31388cf068a055c4468b0d02ca21b44688891004e144c5e445f38612079c44e42458c520c2401186110be6091412882550c4e232c61e86171412280c47c8a13136e0d7c0308bab0aae09345b4461786622b8c0db86169197093c129815b02aa271453d8a8f136230442c58b0d0aae05945e846298612093c45b86110c5227ec0ad862714b518a63088331049e0cdc0f381ef16060e5c4d7815914b5189e19883370729189625f831c8c4718b414a857a8c430d241d48ac70b1505261b381488c2f093c12a860f9312297c4c982af150517fe30b82d50c9517d606585f48bb312d403b83b7070a17622fac25104aa0b64167457b84a6095430c8b2f0c5d13b60f68ae886130cc40088140860f093c128825514ea29341538a7085c302b41ff8bee81ef0cec00d8331049e004412a80bb081603da043c0870c1d03e618380f8810f188c31383b70bea01dc0438629096217fc59d8620810f094c12a808706121892043c0170bea021c02c8620810f189c311807705c22c8c2bd84ed010e17fe09880b10bfd0b863138331066e09541858621072a0e1c46a82e11195005e00b801100bd312e12982550613118418482ee85e3093c12a82f08563093c12a8c4914aa0ac44b94c4984a2095453f827314de0abc4be4a7f950a0abc4ca42f194fe29641568a8c81f303e41784c47849e094453088b9149709dc5254c45849e09445108a2b04ea22ba2e0c45515ca12bc1fb85870b81310e1ba842516cd03560f480d497271c740e1873c952701a41424233894e1284226407b846601ec034812e897b12f45c9499193220ae45494c4186aa06ec2064c3f8836) (ReplayFast.packedGroup 6 0xe9e37e860486530d1c29584cf0a5216a419485c7074e0df420048b586da09ba313c43d0c4d2246007801500bd21b639b82fb0d7521961c387e48f4b22cc5138279148902d61dc80b48eef2dfc3bb4791892a10c23adc789015a0362105c75b042e082a3c4c6190d761bbc1c286ec86a70d4c553461b93fa0cc44ac432b8656186a1a5c34b0f1229a41a38a668f130d041a18a6a8eb7300c37343718ca22242142c2b31489029658f837102dd01a6052806905da0a12051c0a306e50e461c183908e07147c43646fb947622b40ac89a88317062c06246e3804e2192155c2ab13f118de10180ff0c6d094e25f8252822f04c408b4627869a189a1dac46d15d50ece1d983b50a051a56238811302222382238c95113de043c47b430589760c142384195832a27d232ec1e503ba1a3204bc031012d0806100865d0d2a083433545bf8b7e0f32122c245143d0fae5158a3f04e628820c5c18b07d6082202ac8d3055a231a00ec05500391b8614e860e80ff172404b807f017508ee1f3823a82bf07dc0af46df8f121e4410686e0891b0ad4159848c880b2d4c2028c070de1101610e82110f490f1e20283c70df607d410a84048db71ebc3ec821b0dd916fe53b875a85d31f6c10e86ee8417082c37142cb8eba0e8c383423b86ee0ba416585be841f083c11d45bf87ce2bfa1f4cb310e9d0f1e38187b2866b0cd448741cd9846071c0f940a79732029c587820307d207320d6c385078d02de0c382030c2202da062c1ad031a031407243a9814a305219ac5bf078d06060c0862309462c3a199c8c90751072e1958333066a2e940e5464d98422c244c582ad12e9182646188b5149e09dc534425581ea30cc1e641a38c9a065e36d81e503b21b7a0cac1950346065c49e419592da06544ea40558c120152096c12d09a9094e20d8be484a30954128825291a3220415c88d290d73024606865e8da321ac36846438ce2195c10d867a8c83190c4a9864112bd09564ff82551131232e56588c9958e096231ec19b034a24ea191c259064618f2460ca11113a09e44fd48a987ce0a72450ca3d143e0ab451940cd80a6033244dc28b1779225e0eb87068cdf19bc33c4891912e05644d1488d92b627fc15c8a18839f00cc0e7488b95ae2efa43ec36d072921ae43587b3043a1b9a436c7b1070a1eba435c219042e1bc21d2c113021a25ca051c4a70749027e04f80a290bf1c4c5c9873a8f3b12fc61a451f90d61e7206cc3cd01b21c1c1c2877481b30e2406c423197aa147c42f41538462054a435c38910d61f023cec86b0e5d147e5ea8bc1056a2a5a24ec51f0c1d111652d898f05722a42201c4a3093a11121dfc4a1077e100a37dc21b0f39186630c86fb07121b02435c38707061cc242fca69056e29822cac4b307ad0af617f82bc8427084c2ca447f843a11fa043c133010d181e25a860688cb12e456f418f8062063a0c3c465030d185e09886168c43008c59f40878626021a170c21d05c10c9e1cf8620849b0c9c1264065827201923d3c4b51591170617d85c0853f029414f476392620ae44e345f794b2297c15b89708a2314442fb475b97fa1baa392c4af17e5028e051812e830f061c58747198d761cf410d87268db71bac0ee86da8d6f1adc5eb821b041a1c9235bc6c50d6e1ae20c2c18504051c5e25783f908611c0e10687a4845701e411546d18da21d9c10d87788457115c115465582660902329c1df03ca0f32328c651116205544d5465182b6055c44540b3817202cc00e464f80f208aa311c18106e507560ea86228c9b1b0c35a81db0d71192e1958335080d074e39381d30e25188e31183cd03ca1d6a255c7190e66076c3a841cb825a072a165c2cb09550e9625183a502591926028827080ff006403f46478c8e21ac13c87a686e7079c0e5415386e6054a323c903121209dc4344645933625dc13c88868c87190c15a82b71401190e4fe82b9142d1906159895888470ae415b8a58884310844ba888504ea25fa210c42104f209cc43e442190f609dc4b7433d92fa25cc13a8882825b108c210833c81c704b431a80e28c7f27b451d842d1479005e00b863f1435111e251849d088d18fe516827911510f7e1ef833c8c7b0d14589463b876e2c5231cc193031913862a084e0886b135421a836b072d18de07d801c8c6b02cc05c807c8c5f12ec182831c837306e4074462d89760c2c18e461f85fe187a315c0cb1815067603e816e82fb06740be462980ee0edc59d4627984a101a311c1d50e060f340ed87048c3f12bc5fa44f78266085c27b839a80e3001c001807085af12fc16b8b268c3b0cd419783948c370cd420542a5805602ea142c2a5050918661c183870d85101620286f080bb01745d5447f87fe0bfc23f440597fe1b9a201c40508060cf2206c0ad09f90bce1a6840c80a301445e142a1820611a42ee4207820611a417982a1040d165622b85948a17073455a44a1894e1284223436f8a160522175c36f0729004600882ea81fb004407e40cd802203321f6c01107d918460088af88c1b004456a460980221c5a00ec01100390cf6008833c8c0f0e0c5a744878966121a302c3b90c4d180e25a8bae8c0301dc3b1449f85ba127a03ec01100f917fe17e8bf08bfb12cc5fb45fb895e2f8a2fcc13916e10e6e099839a8ba712ec2e944c58b5213122fbc54f0481)) (q (ReplayFast.packedGroup 6 0x2e1c2d38ab10a5201c2047c94b130a24d40fb85f481030acc033407187a62e22003c1b5000e03844b34007836a001c01fcbb512c1001e0da88e3125221e40db8067035624f4159800703fe07f40308347100a201c038803f0c4101c613c8070807f020c0408061068e091c1cf801f07a604ec2c585c5099e05ec2ab8473022a0ecc55884f517922b74268859b01a20d9401f81c080e325a42218966800f06d44718879036e019c0d5893d07a6201440383470326095c159800717561b844b4878304ea234c4b140078aae158429484e502fe001c047807101261b5c04080830bdd042e3268b211879042656e85350b75022e2478790807301841a48247073e042c084801f0b8a05ec2c586210962155c0408ab117920ee41e585bd024e022c01c8c0082a3069404683d3066d05361a48acc8097012c0a84047808e053207dc0fb0309069e1a0832282f70d2419941798616122a0b0c59d086100ce01984e882b7217c3834121896a12c43ed40f185462822055c6e30e661c3c10b86c4814b1a5423888fb021a2562042c2d1059e0dd4137406780ce22245da8979133e0d2449c8085124602ac4ce8351072a23b41b6898304ea02944b640ab80760d2413c809582b22daa042c06711120de44ce8143010a2a744c14085976a25e44cf834904ea162c2ad85a90aae131c558839f048e0d7c1328b5b16d2105c4768085179229cc1e2822b170d02461a48b6a80cb2da403284530bbd019e033899d133e0d044b6893911da025404880a58c7a052204ac02d00be01244c18067133a09cc048cbb512f1021631e88ca80cf264c16e8398809b0134052405b82b609dc01e83210742019c1af8317044e11640bd80f10122021409081610a36146428a856909b215042648b5b017e105c2cb859f08ea10ac1c584b9044602ac04a805b02621402090c121071e069a090c53909ae131c2838b5b0eca2d1c0d3408582b602442c28085098e0482042c58502b602441d08067010a058428d856902432d6c05f84170589021626e84d70a8e13ac0ad809104ee00f40bc8121017e016c5ad80850ace272c2b880f316c905e62d085570a7e135c2bf80f102f611641138277007a0c841af8317024e05e4227805b02b20d9409a852704460fcc1ee849108220e2c1e4858b08fa0aea048c0f108b2089c13b803d0642019c1af8317049a024414d83d509ae14fc2d08b5b0ad614742aa838f034e049c0bc864f046e088c25784b10715069e29285f082f3089c18b81a682b709dc01e832100ce0d7c09c824909960024171851b0b4a15ac26b8aef0aaa2d6c1138459082e0e342738531071e193c2f8852702b607dc0bc838b08560a5c1ee41798492019c09c803d0996146c57781f703f615542f885250a4600242b58b5b082e116432782e309ae15cc2a18277074212c425c8179052e0fd42cc41798a8e1164113803d062e088c0bc82c1034f049c098805a82f32d0413e415b8492019c09c803d0996146c2aa83210be2148429e85250a8e00242b58b5b082e2bbc22c864f0ae6169413b835f034e0e2c1e2815b01da0f64284415b8492019c09c803d099616941908b9102b6146c5778179049204e4033803d05c600242b58b5b057e13c42b983cf074202bc14c8a3715fe25aa14ccb5b053209f20d3c24900ce04e401e84cb0a3615542f885250a8e148c004856b16b6105c57784590c9e0b8c26b82770856016c1248067027200f42658583082e146c577845905c613740048573034e0f6c1628121010a2d84284cb4116c9069e20b8459052e16620bcc17907ea069a1c7c15916ed0e3613b835f062e2b742cd85f102b20e3c25a838c81fb03f4151437986a20baa19fc2a3053a0ddc4488b4c82a72bdc119815284e30b24080405380a623d20a4c25909be156a029c05304e2225457389e7005a145c4e7814902ae2a7c4d0414980a609c444a8ae713ce00b446b8b1713ba0cfc013805f029201242ac8b7913bd0526264850900a6235c4ee8ae713ce00b428b89cf00be011c02489a113be09cc0a4889715f509c64d9801f13aa27a45da89dd0692137c2ad8bab04b2279c1a8890e80a723f402989df11ea239c44a801f13d20d2413a858b0ab624ec4ea405d86a221f2029c8e7112a145c4e78053134209c44f3805d11f909c609f887c80a7145c029840f06f22b14138490f84ea0e541b689de91cf145c0de80dd13c5145e28b889511ce243c48989e711ae277413a89df11a6278a489c90f11ce145c44a82791225243e473891313d2243c5a489e70682145c44a80230b16156c4ea88f51277137c4d9490f921e2752489c8d713b9243e4a789e911ea043448789dd0692133c03089b2921f235c473c8e711fb2ed44ee48e7836a253c4ea88f5021a27a428b889513c6239c13c827513ce234c4ef48e78692253c2678063056a278414489e491a70d441b68b968a2f03844f1414d829a079c55144df80c2145c26f85a916ba01cc10a8b869193234c52f827915211b8e371821d04361c12371c6b304321ae2370c2590b161b8a31ec029004e23b20ccc63d0332257a1efc0cf0dc10cae195835507bd230e1a782ea8c1b122c244832b06aa183237ecb61167a2e1a302c02d1835048e2ea85850a8e048a2e3c1e91859154e1c88578890f154c2434163873e058a295c90d08f223f2267c0271751) (ReplayFast.packedGroup 6 0x2ed41a580d1005200940108035015e043451089d1144a289c5118289027602341e98a1d0496018c1ce84ef134e002427f835f01e50026046813b0a5e00240be803d037e103c50d40af976a03440148907176a00a40db845f069606ac144890d1216242447989050a5604ec1e9824b073a255c1b0835f11de2a744814035914e04344344021976a0344014802114c60c6452e402183562ed406880290042276c510890716ea26fa010c1b703560004003845f176a00a4010834b03260a2401a8a1d13a2288c125839d027602341e980af09fe0d841af89a701e72a7450d4035851206dc0d58001000e2ed40148021006a23cc4eb8063073a307c0394035836e06ac0008007176a00a40108193051202342d1852d015e16ba010c053144e29ac45e802101e62432014c193036e0004003845f01a204440d58053011a2ed401a81450052042c520891516ea2722085c193036e0004003845f01a204440d58053011a2ed401a814500520a240858917024e21c2085c001035606dc029808d027600a4123845f0696001c0da810b118a018c36b84cf10fe1374464860905c60b2401b826c821700040d581b700a60234014845f0696001c0da81d1021628c45ba89c2821700a40c98063015e15842b9858b055e2eac58c88c90c122a2416f810b05922e9a0a2c0291536236c093cbab0ac202be27980ae806b00d4523810d123100d6029808d027600a4123834b006a0a2409387a5120222cc5188c3b00c61584004803b007a26b454e8a2e824f0434488891710e22eac2ab855b156216a45be88f0806b00d4520411f870a1cf2088c2b9000103460db8bb5000e00040d580d1056a009415b8053144e243453580f396ea2702068c1b7176a00040da81d1022203442468a2681a30adc0004093947e2a5c23c8a94811f0fa439e4025804a00840148868808f05bc0b94007836a00040708bb5008e06dc0d58289000d01e660d829f0089016e0998b80808f06d40db800101c22ed42fb8423056a2a3201ac111021a2452003c783000e00a415c899106121d8c53c8052800f276452f8a5102a226f2002c51102b9000e287815c800306d40018001110e23ac00f896b035625340db80670326001449b81f7000e0a2c4cb400788f6044c5e584e10441001600081b511d606d4001845f0002191444381b7133606ac0c98067068625dc00f8259126e01844b5894d0aae2ac40af816502e625ac4a6893703ee155c5588aef130e15842a28235043e044c14489968007000c0da8001036e019c0d5894d07a6117c4cd8343126e00b460d898106be25ac0fb85f9050e261a001c0e1000206dc0da899112ed00060db81b500ce064c1a3800708f20004001800504ae00d401382b300b60c7c2d685ab0abe16c412c8401084e01e41a8839716fe0dac1b6804701c20a2419e4079836e06d40338005000e11e402d831f0b5a157c159800100f203841448bc11756220a03cc1b7036a019c00282b300f2000202dc1b7036a019c00282b30002016c03cc2891319016e02d845f000a06dc0da8067000e11e4159800101c20a2454e848b1782220c490827902b21cf202dc45f000a06dc0da80670326001c23c8003006a009c12b834701c210842e28259073e15842ae84db0b621004496893510e60e14227404780ce26244c682e707bd00d60028001036e06d40338289056623a2002c1b5000a064c0db8067000e06ac46f807111b900160008287036a00d44ba81ab127e00140018001036e019c0038479068e038443d804712de09241af892b02760e7c2f48b5e808f0a2454e811f09160e9448f81590d8900d62218005800a06d40db85f705120002002c2870001000e0db81b500ce06ac1e9800100060a1c49f4003864a06dc0da8067068e001c23c81ab07a6237c1d685ad0abe0f444a283cf0002009c15982591292251c0028b6e800306dc0da8067000e11e41a381ab0006000419283cf07a60f441d688df128624fc4a285a70b5a018c0138ab30abe09f412c82df053a251c002c2c901c2250413a88748003000c60781b5000e06dc03381ab0326000401a8942800300040da8007036e019c0d5819301c2251c0388930800306d400181b700ce0d1c0038479073a0eb42d6855f0356000449f88751756251c221894a8003064c1a38479073a0eb42d585b10802109c125813b00e2255c1ac8479068e0004256808e800706dc0da8067000e11e41a38193000600140388047073a21cc46e801f075a16b427189cb051624ca023c193036e06d40338007000600d6038892e800b06dc0da806700060f4c09d8035000e0d1c0d58193183600bc00288e5130a24bc4bd839f16be09241af85e8800b0f4c09d8479068e092c1ce807112ae023c1af892c800706d40d5800711be250c0db8067068e11e41ce83ad0b5a138c00185a715622abc125819303a224942fa8bc902ca0eec03c808f000a246c02388cd10ea250400f835f00b62da2002c00703ea06d40d588df036e019c1a38479075a169c5588bc90b5e15140c9828b023e122c4a4811304461b1411a814503ce1b7a001c02f10ea007c4e5828b129100064018925125e24ac12383d3027611e41a3839d16a20ca44ab85a70b560d6c1ae8ab30b621004156842b07020df41bf81a70002000c002827d187208a40fc843901e501c623c8347073e)))) (q (q (ReplayFast.packedGroup 6 0xa2c4a9410d91c2009c086887700ca05144ad4065805a0d441758064821b009c0a6895b06a20e541b6895504ea04320a6c027028b051408640a591c22ed44a9802712ba0d24470895912a2029423e86fd124d051613c827310ee18144aa410d92ba2544470892701e70d240a440e789760c72067c8811602231a024c0310376310418880ba8023032c56d8af501ce01241d58010819b004c0664081859a0f8c0674015802a058201cc0150071017600a8ab680a300545aa403b802a134a01bc08504d900be21e8398802b03cc144805d01020ad442882af109a014441f8015006e215a00ac05d01020ad442882af109a014441f801507c603cc0178027069a10f4313840b0162053408684c70aae00ec13a81b10fd6142c01683a90089043600a81450726206a040c08100ba00544098811054e203c028880b006e2054086858f098e05141c9880080a30144079403780ba0d14017802704e600dc12c410d802a020402e88131022095c189862708da0c040a8882881e70434040805d01e6211c15a880c81e704340a9802f021a2c6c5598557010201740ab8813054e203c0798815068a2eac2b687e704e6055440540f381e600520abc10d00ba005415a82af109a055c42b80f381e60b646134157821a01741a28bab18761fac139883f02ab0b245cd40f386360d34313843d08c203ca0a9c08100ba214415a8810821b0c0c086831706260c34379410d86320204408802f021a209a0a8c081005e04340898812829b020402e8817056a21620a3c0b10b9101765da802f029a054441c8837002a0d341758819104a20ec0a3858f098e051402e882e82a3053441b802f10760d04412847d028e16442d58b87103d053641d8015005e0a24418814d15c220220a6c317050215cc2728063185220920a3c313022611f4180402f805e1fc4040cae1002900be01787fb056a2ed43fa402f86321fe200acbb5010200bc3fa802f002a0acc3fd4081805e0a243fe87f7073a096c55985a7005e1ff400a852d0fe500be00a8081005e051c5998bb5106d051e0178151002a0d1c18b8289108a2abc23c8826828b0c5c18a8be6805f0c645da8081002a05441a38837005e0ab44268147029a009c2b68259108e155c02884c7028a20fa0a6c27504f220fc13888568103005415982a9056e05340408bb5106505361598bb5106902060a8801505ee02045da882f00a20a32040c47706262ed440480810602163c263814d007a0c5c18a826504d220e41b383791031054600a831706260c540a8883b10a60a2c42c82a9056e213c40b8aa7050e073c197884910ba2d64031827f108215bc2b28b5b01ba1fb20a8c15110a50146164826d00d201420a8c01506320acc42c414d81ba1fa20a3c0dd0fd502060898824806f2b04130402f85660ae4409401590c600bc4258015062e0c4c3e3830505121f2c42d847d105900be00a8bb5107a0d242b687fe802b005402e8861005e1fbc13c8036805f181400ac843002a00bc4308273006d00be3ff8843002a00bc3f78275006f2ed441e402f90860c5c18a802d005e017c41e8bbb006e207442a836701ba09a42b385710502212c040828910b500560a387ef029a131c2ab8015005e20f43ff8053804e00ea00ac1470fde054440e8861002a055c41180e110a900560a387ef029a054440e836710c20d040a98015026e15ac28e856504920c541b781bf105a1ffc4108b5f073e2d74029850503ea0f3c0c84153828e2ee43f74151828e2eec3f7414d805a0c5c18a8263006e017a0a3c7ff062e0c5401e8263098e155c2b38571003e0a04425803b050e20f20a2c317062a00f413a826282771a0c3b8876717461dd2097cc2b0e1101e61168078824f08b4195411d845a054a04bc22d012d0456116823a80ff08b403f4111845a22a204fc22d013d042e116864880a308b402840f3845a0472068c22d02d9028611680a0817f08b40974081856a0202057c22d06720f9a04ac4c30c5a05e4185848915a60f845c2409194a607ac20e84bf049e0b7424f84490f3a0624179408d8e06147c3934083848a0c641f54045845a011201fc22d157500a600081bc804b00fc0148879177600a443c802506a200b4032c8910b260674020caad073100960148879005a25a40208273004901064b488e3005221e40168c1b12c625ac1a4802704b2156c2d4856109ca155c263891d06c22014403804104ce24a4558802706c20d24123839f15962f242f18b6d16d230045c383c3078a059c0988417017e019201dc34904b100a6014896b0692238c2c5855b0b52158427285571566131c0118805100e00ec4b2839d00c60a045ca814d16a209f42678077076e020c25882fd01de115408a84f509f215d42c384d10b3616e45df85ed05862d6c1e5403b92d60d24471858b0ab616a42b084e50aae131c558802304f600ec48e892917922b2c5b68b8702ca01d41dc849b096223340b4896315ba09945b1403b92d60d24471858b0ab616a42ab84c71562091c4028807026e02344b4803b02aa254422f85e11252002c1cf8bc915962d745c388b5028e0ee422b84b112c6140c55b8417099900ee01d809112d5023601d896b0692025201ac34f10f900a613c827512d201744b140259836258a010c4b90ca9002600088d6800f2ed4511400188be001c00081ab036e) (q (ReplayFast.packedGroup 6 0x2fec00b8441095203b201cc061069200e4267405d800e27c4000856301b605d452240538012288c1428053004a001c5d689f080a70174004c009000f28ec5da8a23000e009418c805280bb0ad45114053856a28fa003c0070306290c0b3865111fe26e41cf813915c229140bf88b11056091c12b82ad146a029c0c789d314760f4c2178a2d002e014c19382f10aae0ecc239846f0a060d8c02e4167830a288c0e88ae102ce29141598319147d06161ab8aa682eb05d4012418381ba28ea0bacbb502e905fe1a38a4282eb0ae45114009801227c20b3c63f02cd05a615c8024824f05a40ee81e50f19043e3208b73021903b6087877d024d032607680c9012a1f62064c7d10192052e05886ec81931f5c35280c9029613b43ba414b8262115425782e081db1f5c04a87d9095e2e643d08ae9012a1f6435281310002084c3ba40c981da03bc051c7a117321f42028c0b1096e08d435d805109461144064846108c61cdc3cf886d0e3a305c30b80a3015a1524383853b02ea0dca064c6bb046a1cf438c8467166a187a028c0b10d7604d425b8427046a032438381e7029601ec01d86ff0772060c0c2873d0e32119c17f80f3074e152439b842900a20a840bf4185846a032438381e7016204d438681810e6a174c38e8c170e6e21b42c64183846a109c03d86ff007610b41d38181182d052e01182d90e6a1e041f883f70e7a12ec24240c981621aec09a84b703c20fec00d843309ee2e0c39a854b0e6e125416c85c30c5e11fc39e40a38266116a03ec4570c3d01ee03e87950a1a03240e881af027e07240a580b300f6028a03ecbbb0f2a074426a84a7112200b403e804682ff1c740f287a282fb04c409a86e680331e3c55f82791495003600c800d033905ee46888b68103106c040417787060e1c01f4105912201141d5810482db05340178ae100ca03aa0b4c79903b21eda0a6c001087e1dda087c483081104360a680a4821704d4099866882070edc56c8b22819b060c08640b9877212d41e54033816200ca01ec46d0079028616c8b4c806f172405d809d006d020e5b38aed021500ee01d80b10d8100ee05c872101421d1401d803f0826041c0b6872f10de03340e881e117ba1c2c081874905f61604054850d0e720e6419d8bb50105040e01d816d007e1cbc05c87210cee174c3a782ff0bfa121c2f240cd807600fc0b6872f096e041c05c886f0e4202843a284130cee04c411e83c1171a15443a783f10a8e0c142bb8748817302843a2803b007e104c33b813101721c2c1fd816d0e5e085c0f08b8c817302e43a780a10e8a00ec01f841302da1cbc1e0821b17ba170431187490946040c2ee40b989762c44397846301421d1401d803f082619dc098818117ba2e0c1f88484807705b416e872f017218b401d809117b500ee050874502da1cbc112811b0cee04c4127871501860c0c3a4803b0e7d02e616e802302da1cbc16e81ef0e1602e4316874e8173085c0568be107fe02e42a640a182da0b64397810f0e9e086c050841b002207440f78be10e16153405683ff017314cc0d440a182da1cbc16c80cb007e05dc0e881e117ba18ac38581690306109461681c7019a02e431a80a082ef19dc098816d0e5e043c3a782ff07ee086c3928495171905b6260816d09da1c2a0b6c76d02da1c840c9803f0cee04c41fd80ad012a1d3c204821d09fa0bfc3a48a4117da040c234828905e905b601f876d0e2a070c04a874e82d30b645a240fd8f62086c37740bf83ca1cf201ac0b10069028605f80a101f9059e225803e8137026c05880ba82c3115c107403b81f203bc01d415f81a60452087c2d90c59009e0138194815f043c057415d83ca0e1416a82410932175a0abc46717be0b920aac4ab0d6a086c38841538526308a0a8c8650fb5052602a88b680e3066c03841459526080a013c027033104de25c8144819b002c06640f581ea26544ba82a7131503d652b82b514fd00fe0a48751026e02c433c86c30e9a04c425884ed079a087420480f5015a084c03385ff0e461d2c0b88bed02062ba45548291007d052604a81378e6202c436181330e9a12e40a4813701621b0c398820d166e1c8a09bc0b1026d052611f873b0e621d3425c867916561d0209bc7510d861cec3a68731043619e46158740825304cc09a8658815f02bc151410f97d60282079c4b3179e17ca078c0f101d604a402240f1805a00c4075408982e21d4a039c2e907990046065801105a5018e38387270e2605dc38e4049813a0f8c024403b80ee160c01d403d881226ec03340278342067c0334023804622740328a130046227430288f9176a27ec6028349004e26dc0a489ec806b22441524023942623e400f80231422015c0398035136e27b407989fa8047015c1bd8a13004623e400f89b713da00f446b8ae10362029453c89cc804727ec509834100462eac2ad88f9136e137c4f6403d913a285450888f90686007c1458287141e281c5098477157216b427189cb13d900d644e83af006a280c01e828711860e6430e839511f20a2c50389a506d6007c5078a13073a04dc0318b4a80e72ed40a8406380c6092c1a980a5021e01cc26e8ab305c609f45bd808905be03c20a8c89d13f60ebc13a8279140621f4508414d8c360cc41554145896e12cc3f2410d8cde197433c86a103b21a3a052c0a5021a) (ReplayFast.packedGroup 6 0x6438740b3800a1c1a051c03b000b024c09a80050ca6076405184b901460144049875d0c521d7a051c0510ec1001604980a3000a02ec00d8059016502ee04984b90af20e1c2a687710a6e0f5c02b815900ee01443b981c50eb902ce04980190f0a16543bd4005812608d409d8059014604d400c806b09660012051c093026a00641e6839901b22e04058855109d6028c300877f0da6086c00340a3803204dc1e68093026a006c524815c8127024c26080690d0e006434580b10cb2028c5f0854f0b7219b434184650d09028e04980510cfe130403481d90cd9024e3368093079a1a1c00c868b01460e1417b8bbd15d2110c0e8800708fa11ec08c81ac81270f3434386830706028c01780190d1610240598092816f2a5c059c3190769028e03483cd00321a2c0588129137601a434380190d1612c40ae866c8137184c3014095845210642c4407f819e05ec0408c2680fb0c6446a404382e202c4276803100fd00be260839880330c2c2e984bb163a2ce4088817901ce00bc244845d176a025407b80b100fa00b45c281bb02e61434026809b0c8e005c12880430031026e03d810c81070e24041408f815a19a2042c08b011e0e240a8406f81620b6406580a11672034c2e48115010901ae016806b03de01dc16e84bf00de09ac0688101186e100a03bc2dd019601dc050406f82360c0c0358bb505ba022c45f843b0c3a05345a483de80d70b7425f808b00d600b459680e900de031c04d406b82360b741d585eb15da01aa04dcbb5117e03ac05985e6811702443d9809b014601440458796814702443d9809b017e1f6a04dc0910f661aa400d80b706f6026c04887b301621bc4354801b01461f6c02882530f2e1f3c3e580c3051d026e35480910f66006c0e8809b016f2e8c3e5409b81361f6c051c11f0035026e04887b30d52006c0e885790aa213ec05886f1023607bc3bc8303013502760b2817281370e6c3ea409180361cf42768ae903a207a40f887970fb6048420a8385149210c40b885cd02121d5a045c1d90e79021e33983850d4d020e0bb803a80fb03dc18584bb0c1901c61aa8af1080e03dc1aa8071036208ba038caf10815018633382950cc9008e0118bb51131008e45182571132018415a802280c32264433888f0692018426e85a70bc62e1c17f8023913e0c640114061814a01c44528867111e0184558816303ea06cc4498b5f009101c6447807d00e2029203ec2b9113101c602e889300e2012201ac4af070a00d424c84970f0e10c201ac4af079616dc2da85d10b8600d203cc0db009101de08d84bf065a057c61f406f81060db41ba844c80db046c1cc8a8a80d31dac3b387690d0202c4367813100d21a043b380f7079a1da43b584b5070601dc5da830b051a09ec08140698ede12c4314870480270974561400b8016004c1f64065842a01f202fcbed0289014616e81eb154201943ce404785de09744454045815a17fa021c113034500d60458afc805b00b403680e115d100b6016804502820cbc46b856300be010c448806500da038401a8bbb008e129c25084d503aa063401380d91119011603680e115d201e401d803500da03845da862b00de00b40228065010e01440bb83190c1601a407a4051807e1c9c33980510f29021e01a806d01c22ed43158891010d01e601a806d01c22ed431580b100de00b402f804311222eec0b98047027e0ef41d88611025a01e4043c319021d01e602b8197019a049c09885cb00ee182c273827b164901be016805f0086019403680e1177613040b98047077a0efa036c035005a2eec302805f1122010c0368ae70ac60504197806f00f2021c1838046810f235c0434079805a01b446b8563006a2ef403c860e810f07cc5a2849c80df00d4078406d806a00040784035806a037406d8ae9016200b45dd81bb035e04fc5da805f008a010c0238173094e129405b8611020a0fbc1768079051901260248bb5114d01264568319115e01b445982b5054e009402488aa80db0acc457405d806206bc04d405383be078401f402b816205f200dc01b0162046c01587d90606014a015c0f7003701b400d8775005601ec0b9402b81621bb403687af02661f5c25b802b0152017418583030fb21b6c3e883f70bfd017603680b10dda017403787d90db60bfc4f7406f8fae01b43d786a50c5a0b643e6878107e205e2015c0b10dda01b43d781330fae017431587cd08262e0c1e083f10fb20c2c5da8640803702c4376806d0f5e1a943eb805d015a078400d80a509ee1f343e88b2d060600ac60d849280db2ba402ec05d03a207b40f781e70d4a1ebc3eb8793026a2e042a6854b0b06170c05886ed00da1f6436d82ff07ee01f407980a280db174c31687d105b203e43e6405d82961dd402e82170f5e08443d0821d0fb212f40368441019101b63ba805d042e1ebc10887a1043a1f6425e806d07ca07a45528891018901b63ba805d043a1f64108822f0f4101763ba80ad020e009406f8bb500622b8405d809d1141014e3e886ed05fa115407787c908da18c431980910d4a1e4c098807700a6045c036806f09821ebc0ab80f3010e12041fe80c1017a1314566405389821b6a004c209040606c42234007800e27c400480df1475002602e88b111fe26e400389f10002014c51f80091446290c415802502d229145db800b0072))) (q (q (ReplayFast.packedGroup 6 0x5401d84ed000a078c1fd84091522286407080df11b2019c02c808e8043130c02240158006130c00a802109da05c4015804580d200b4037402b816213b400281e3003200ac02286cb024a1b22022c4ed000a0fe4276800503c602d2015c6cd0dee0ee404d4021802a12d4001802900320e6401580590262176418784ed02e200843ac402b802a12d40018029003213b40b8802b0cfa011435582d915a216cc08485c70d2101161dc800503c6026a015c00309da00140148399008900860228004802b000c0148019073213b400a804704aa10243448a9105b21d1a00ac4ed000a00540148044802b00a405880190cae1b142768171000a1ac405c83f900ea16dc3448c190ba21afc0a180d50d6a10540eb8716800700a4058801100aa015c00180150cae11ac35e401580060e6401480070022079402b84b7044a00a4058801900420864002802b040206045cc865b0cce105422a83f7002a0edc331402b83ca12dc09a815d08f20cd2010c01103ca02c400c85530cd5000e02a8057002200a4015805b03ca000c010405b8022086c00c867b08d61d0a02bc011096e00a405880190076042c0f282410a9a15442e884eb00ae18042fd87de80af079400c85fb0d5d015600884b7005202c400c80550076042c02c81e504821abc2a685d10bf5015602a81d100ae02c40e8801100320e445cf800110d5015e2a9801080ab015c008839900aa01642a9839900aa016c00884b7005202c400c81db00ca1adc6178c2b0a96170c03040658022014c002818102aa001a030c71f00ca1d0a02dcb2d01621afc09286bc80ab2cb400880290162006402a81e500da2e7c02d886b04022e6407d818705460184506406d965a00642a685d10c0617ec3554055802200a405880190c86195c31d8674805700a4015404782e21c02015c399000d004e00080048023004400c806d0026015c058802b070e0164351865f05fe01541cc86a107ee01dc34d86070baa173c2c285470b860ac403280470d3901de1fb82d901960ed40dc8a9080ab01b400c8013002200ac02c86a3096202c432f80570236014434683030d321a741db80950d3601f403b402b8026015c036805500a21e2c08d8019011612c405886e70d2e00ac18187a90f5a0edc22a80ef012a0b843d5800500fb07bc59640558032022c3d883f7011a01b4258869700221ea404487a704ba16dc03485d1169e1eaa009c07d023600b403e82dd060601fc009825702e6015404088bf009a308c5ab8b4c80ab18740b6833f00a9020612b82d7097e0c6445f840301a101fe056806d00fa006404584b10d2e00ac08d805106061e2c3d487ad076e2b0c04a825d0af61eaa03ec07d00fe02c4375407f80fa1ec403686a100321f142588011026218a43db407d805a01b4008807f011a0e6403e8ae111b20204036801905b20fdc3dc81250f7901f60468399110a020404982b500f902060468399119d01fe34b802b0f6217643d440138026024c145862480270204016809300da004405188bb070e1a5c015862506061ea4009807e814700b4040809302da05ea040c0930102187431280a306060dda051c081005a024c312828b02da0522040c051002201b401680930c4a0a2c45d83870f16006404584b10d2e00ac14580b10dce0c0c3d487ad01060edc56188bd012a097404087aa812700b404980a30032022c17f80ad81621b9a049c09301470c645da88b881270bdc008806d070e046c1cc8bb5117501b604987bf0f6a0c0c34f80110036016400c87c30162046c3748399011a01b416c87bb04be0bfc53a8b9b11a901b604987bf0606046c04680b10dd200643e182ff00d9024e34f80110036016400c87c301621ba409880930f6a172c273858715ca0b1c0a987ba812700643e182f905be1a7c008801b00b21f0404684af07ee024c3dd8b05169e104c09140938732006416c88cf1522192c5e6806881130edc5df8ad70bb5011e5cc86928023004400c87328023011c395803b0022109c04684b501621ae41fb82ff169e17542e785850a8e170c15880650e5a1c6c1818206808f00ec338872700221ca4023806985b2032c1698493171e107c181833e80230044395803f00a21c44393867100760a0c3944011807e15ec12e86710076022401f8c2305260b6c20d80b10d7200643998069002102262be8575177e1ca2034c2bd00d1020e1f883ff089601a60f780048053109c0414027804e00a40024045843a001a01ac4c10032001401a831901be10240228059007e0fec0568066808b130400c8409000a266404840358262130400c81d100ae00145de82f70606226c5ec840900d2016400d80911492048410e8035008a1f4a034c4c1003200fc1fd88c90122103439b403587f200d2002c00500d22ba4057800500d2130405183cd012607a41658088815f02bc059800500d213041e680a3070626ec058801908121acc1cc82ff016d02ce002806909820f34051838313760064204809300b20e6401688d8815f02c4002806909820f3405184b50126006404586d9026202ec314877e814702c40028069098200643c289bb08121b5417f80a3000a01a4260839901b22a5a051c00500d2130400c83190f0a26ec20484c302e2226c18180af0732036453480431825001605880b30146024c002812f000a08d400c80aa8177) (ReplayFast.packedGroup 5 0x4404e8225043223dc4f989b5000e27ac1bd801f00720292002c02d000602c40028bb30016003c5748012801f03dc2608011013a077c015800d00a2074a005c35102da18741bc8437003e10d4013800f0c710016001800b15d20012005c015005a000c260809d00620074005400d97f6005c16d802480170b7425f83ed0466002c08e800c800700b4001802f013a110c5a48b29003b0074010400580520012018c02101c60012004c0090009003600680208057064c0554025809a008200fc1930bcd006e0c98c08802b04f4002400791ee007c47b89b5000e27cc4f58bc90682144a009c0530021000e01680130066000a009c0b10006004c00c80910982006c0c981e9002a01cc10e86610d761b740b883a30041000e05880130326009400180d700562ed445f8031006d00ae01280130326000c05481d100321b440458035002200ac2a68533010606a201ac1930da2074452481a90a6600442a6802a804b004c5da80250032000403582dd002208645fd402580262ed40c981d100321b440458007004a00443ad81eb02360b7417b8af31652039401a878304060fc461b8161009e1bec38e4035813e062a019c1f1000100ae11c8b9f021500a60b9800100f500860b98021016200a45a181ed0002001402086c70056001c10e8019011500ae3aa8385003500a65748172804305cc26080010dfd00761b4837902dd000e001814705b209b200ac01b000e01243c48035010d000e00180df01621724018805d012e18dc0b5804b0396053a001c00305ba0002001c05d0bce005406f80dd016207240b9824309821854202800302b500562f380dd01be05c40e480b10062005410180ff0256026400e4015800a082c031800386e2001a000c015005a01a400084c309da01ba000c015005a2cb40008015005a028459682d90732000c0e6803317f5000e00a80030162006401085be802b00b400a81730732000c02680b1003200a42df88d7002d00a600a839902e6000c026802b002202c400c81af00522ed437288bf040a017c305402b802a000c0588019005600ec00085be807700ac0588399000e0094000875a805700540088003007e02c400c839900521b942df81811732029c015803b04361f843cd87e303b230c201dc6f5034630c437c402b810a086c30c4029802a004400180b10732001c01f801902ee021430c86ad08ce154427586010fb900560588019002a021427680290eb600f2014c0b1002a186400c808509da001410e8003007e05dc356805900f22ba200ac04309da00642048399002a2ed41184015863200641cc889b09da10242224003816200641cc80290006)) (q (ReplayFast.packedGroup 2 0x8c0458bb5000e0f1c10d80fd00e21e245f44009805a000c0588005004603dc260809d0016022c0078031176a007400383c700120b74576400b8982027400880f7005a000c05880050046004c5d9800b001a00ac02c801a8027130404e8005005a000c0188bb5003a094401282db1181003e5d9802d0046) (ReplayFast.packedGroup 0 0xc5748019013a00440048001073200b400180b1000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15810 : (runProg 6 (evenMask 217) (s15810,get4 s15810 0) p15810).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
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
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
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
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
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
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h42 h44 h76 h82 h84 h86 h88 h94 h102 h104 h106 h112
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u112 (R u79 (R u76 Z791 76) 79) 112)
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u82 Z1103 82) 86) 88)
  have u70 := (R u88 (R u86 (R u82 Z1114 82) 86) 88)
  have u118 := (R u88 (R u86 (R u82 Z1115 82) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u112 (R u104 (R u102 Z2058 102) 104) 112)
  have u100 := (R u112 (R u104 (R u102 Z2067 102) 104) 112)
  have u120 := (R u112 (R u104 (R u102 Z2070 102) 104) 112)
  have u72 := (R u112 (R u104 (R u102 Z2071 102) 104) 112)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s15810 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z6107,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1470,Z7651,Z1470,Z1470⟩,Z2987,(R Z4152 u100 100)⟩,⟨⟨Z354,(R Z6743 u44 44),Z354,Z354⟩,⟨(R Z1894 u38 38),(R Z7834 u44 44),(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z3201,(R Z4815 u72 72)⟩,⟨⟨(R u79 Z659 79),(R (R Z6991 u70 70) u94 94),(R u79 Z659 79),(R u79 Z659 79)⟩,(R (R Z2372 u38 38) u48 48),Z3462,(R Z5221 u84 84)⟩,⟨⟨Z1262,(R Z7143 u118 118),Z1262,Z1262⟩,Z2656,Z3718,Z5575⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z6347 u85 85),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1525 u22 22),(R Z7693 u94 94),(R Z1525 u22 22),(R Z1525 u22 22)⟩,(R u127 Z3057 127),(R Z4516 u100 100)⟩,⟨⟨(R u65 Z447 65),Z6826,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z2133 u106 106),(R u127 Z3250 127),(R Z4857 u72 72)⟩,⟨⟨(R u15 Z727 15),Z7064,(R u15 Z727 15),(R u15 Z727 15)⟩,(R u49 Z2511 49),Z3538,(R (R Z5255 u84 84) u120 120)⟩,⟨⟨Z1301,Z7331,Z1301,Z1301⟩,(R u49 Z2719 49),Z3793,(R (R Z5669 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6595 u118 118),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1631 u24 24),(R Z7729 u94 94),(R Z1631 u24 24),(R Z1631 u24 24)⟩,Z3113,(R Z4644 u103 103)⟩,⟨⟨(R u15 Z529 15),Z6852,(R u15 Z529 15),(R u15 Z529 15)⟩,Z2204,(R u127 Z3297 127),(R (R Z5070 u84 84) u120 120)⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u84 84),Z7098,(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,(R u49 Z2542 49),Z3602,(R (R Z5290 u84 84) u103 103)⟩,⟨⟨Z1356,(R Z7452 u85 85),Z1356,Z1356⟩,(R (R Z2855 u103 103) u120 120),Z3837,(R Z5750 u120 120)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z6707,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1786,Z7763,Z1786,Z1786⟩,(R u127 Z3153 127),(R (R Z4758 u72 72) u100 100)⟩,⟨⟨(R u76 Z611 76),(R Z6889 u70 70),(R u76 Z611 76),(R u76 Z611 76)⟩,Z2300,Z3376,Z5126⟩,⟨⟨(R Z1046 u22 22),(R Z7118 u94 94),(R Z1046 u22 22),(R Z1046 u22 22)⟩,(R u49 Z2598 49),Z3641,(R Z5518 u120 120)⟩,⟨⟨Z1407,Z7611,Z1407,Z1407⟩,(R u113 Z2943 113),Z3875,Z5862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6131,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1497 u85 85) u94 94),(R Z7673 u44 44),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,(R Z3014 u106 106),(R Z4180 u120 120)⟩,⟨⟨Z406,Z6747,Z406,Z406⟩,⟨(R u104 (R u102 Z1952 102) 104),Z7841,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,(R (R Z3227 u94 94) u118 118),(R Z4824 u72 72)⟩,⟨⟨Z676,(R Z6998 u70 70),Z676,Z676⟩,(R u102 Z2382 102),Z3500,(R (R Z5227 u84 84) u103 103)⟩,⟨⟨Z1274,(R Z7158 u44 44),Z1274,Z1274⟩,Z2667,Z3735,Z5597⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6519 u94 94),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z7700 u44 44) u94 94),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z3080,Z4552⟩,⟨⟨Z459,(R Z6830 u94 94),Z459,Z459⟩,(R u42 Z2142 42),(R u127 Z3261 127),(R (R Z4867 u72 72) u100 100)⟩,⟨⟨(R u79 Z747 79),(R (R Z7071 u85 85) u94 94),(R u79 Z747 79),(R u79 Z747 79)⟩,(R u49 Z2524 49),Z3553,(R (R Z5260 u84 84) u103 103)⟩,⟨⟨(R Z1314 u18 18),(R (R Z7348 u44 44) u94 94),(R Z1314 u18 18),(R Z1314 u18 18)⟩,(R (R Z2776 u22 22) u38 38),Z3813,(R (R Z5709 u100 100) u103 103)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z6623 u118 118),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7736 u44 44),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z3120,Z4688⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z6870,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,Z2217,Z3320,(R Z5094 u103 103)⟩,⟨⟨Z941,Z7103,Z941,Z941⟩,(R u49 Z2547 49),Z3614,(R (R Z5304 u84 84) u120 120)⟩,⟨⟨Z1388,(R Z7485 u85 85),Z1388,Z1388⟩,(R (R Z2883 u24 24) u40 40),Z3847,(R (R (R Z5765 u100 100) u103 103) u120 120)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z6721 u70 70),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1791,Z7767,Z1791,Z1791⟩,(R u127 Z3166 127),(R (R Z4765 u72 72) u120 120)⟩,⟨⟨(R (R u76 Z616 76) u80 80),(R Z6897 u70 70),(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,Z2327,Z3395,(R Z5145 u120 120)⟩,⟨⟨(R Z1154 u24 24),(R Z7125 u94 94),(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R u113 Z2621 113),Z3649,(R Z5534 u103 103)⟩,⟨⟨(R u76 Z1426 76),(R Z7632 u118 118),(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R u113 Z2955 113),Z3881,Z5991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6151 u44 44),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1506,(R Z7679 u44 44),Z1506,Z1506⟩,(R u63 Z3019 63),(R (R Z4216 u84 84) u100 100)⟩,⟨⟨(R u1 Z421 1),(R (R Z6788 u44 44) u85 85),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R Z2002 u40 40),(R Z7847 u44 44),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u63 Z3233 63),(R Z4837 u72 72)⟩,⟨⟨Z690,(R Z7015 u70 70),Z690,Z690⟩,(R u102 Z2394 102),Z3512,(R Z5236 u84 84)⟩,⟨⟨(R Z1287 u81 81),(R (R Z7165 u44 44) u118 118),(R Z1287 u81 81),(R Z1287 u81 81)⟩,(R (R Z2694 u100 100) u120 120),Z3746,Z5607⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z6539,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z7711 u94 94),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z3093,(R (R Z4577 u100 100) u120 120)⟩,⟨⟨(R u76 Z486 76),(R Z6836 u94 94),(R u76 Z486 76),(R u76 Z486 76)⟩,(R u42 Z2146 42),(R u63 Z3266 63),(R Z5058 u84 84)⟩,⟨⟨(R u15 Z760 15),(R (R Z7077 u44 44) u85 85),(R u15 Z760 15),(R u15 Z760 15)⟩,(R u113 Z2528 113),Z3563,(R Z5266 u84 84)⟩,⟨⟨(R u82 Z1323 82),(R Z7389 u44 44),(R u82 Z1323 82),(R u82 Z1323 82)⟩,Z2806,Z3823,(R Z5715 u100 100)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z6675 u44 44),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7743 u44 44),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z3124,Z4708⟩,⟨⟨(R u79 Z555 79),(R (R Z6876 u44 44) u118 118),(R u79 Z555 79),(R u79 Z555 79)⟩,(R Z2238 u111 111),Z3325,(R Z5105 u100 100)⟩,⟨⟨(R (R Z966 u81 81) u84 84),(R Z7107 u94 94),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,(R u113 (R u82 Z2571 82) 113),Z3618,(R Z5312 u84 84)⟩,⟨⟨Z1394,(R Z7578 u94 94),Z1394,Z1394⟩,(R u49 Z2920 49),Z3860,(R (R Z5780 u100 100) u120 120)⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),(R Z6730 u70 70),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1817 u103 103),Z7784,(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z3185,(R (R Z4773 u72 72) u84 84)⟩,⟨⟨(R u15 Z630 15),(R (R Z6945 u70 70) u85 85),(R u15 Z630 15),(R u15 Z630 15)⟩,(R Z2343 u111 111),Z3412,(R Z5156 u100 100)⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),(R Z7132 u44 44),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,(R u113 Z2632 113),Z3665,(R (R Z5543 u100 100) u103 103)⟩,⟨⟨(R u76 Z1439 76),(R Z7640 u94 94),(R u76 Z1439 76),(R u76 Z1439 76)⟩,Z2965,Z3886,(R Z6031 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6255,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1513,Z7686,Z1513,Z1513⟩,(R u63 Z3037 63),(R Z4476 u100 100)⟩,⟨⟨(R u65 Z437 65),Z6819,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z2095,(R Z7851 u118 118),Z2095,Z2095⟩,(R u63 Z3241 63),(R (R Z4851 u72 72) u103 103)⟩,⟨⟨Z704,(R (R Z7036 u70 70) u118 118),Z704,Z704⟩,(R u112 (R u104 Z2491 104) 112),Z3522,(R Z5246 u84 84)⟩,⟨⟨Z1294,Z7169,Z1294,Z1294⟩,(R (R (R Z2698 u84 84) u100 100) u120 120),Z3767,(R Z5630 u103 103)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z6559,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1627 u24 24),(R Z7722 u94 94),(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R Z3097 u44 44),(R Z4588 u100 100)⟩,⟨⟨(R u76 Z499 76),Z6844,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u42 Z2156 42),(R u63 Z3273 63),(R Z5062 u84 84)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z7081 u85 85),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R u113 Z2534 113),Z3578,(R (R (R Z5274 u84 84) u100 100) u120 120)⟩,⟨⟨Z1330,(R (R Z7441 u85 85) u94 94),Z1330,Z1330⟩,(R u63 Z2815 63),Z3829,(R Z5731 u103 103)⟩⟩,⟨⟨⟨Z160,(R Z6695 u118 118),Z160,Z160⟩,⟨(R Z1735 u38 38),(R Z7759 u44 44),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u63 Z3137 63),(R Z4754 u72 72)⟩,⟨⟨(R u76 Z595 76),Z6882,(R u76 Z595 76),(R u76 Z595 76)⟩,(R u112 (R u76 Z2275 76) 112),Z3357,Z5114⟩,⟨⟨Z980,Z7114,Z980,Z980⟩,Z2594,Z3633,(R Z5487 u103 103)⟩,⟨⟨Z1399,(R Z7592 u44 44),Z1399,Z1399⟩,(R u49 Z2929 49),Z3866,(R (R Z5787 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u15 Z320 15),(R Z6737 u94 94),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1834,Z7795,Z1834,Z1834⟩,Z3195,(R (R Z4782 u72 72) u84 84)⟩,⟨⟨(R u79 Z648 79),(R (R Z6977 u44 44) u70 70),(R u79 Z648 79),(R u79 Z648 79)⟩,(R u42 Z2354 42),Z3455,Z5185⟩,⟨⟨Z1242,Z7136,Z1242,Z1242⟩,(R u113 Z2636 113),Z3686,(R Z5550 u100 100)⟩,⟨⟨Z1454,Z7646,Z1454,Z1454⟩,Z2978,(R Z4048 u72 72),(R (R Z6083 u44 44) u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6111 u85 85),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z7655 u44 44),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,Z2995,(R Z4160 u103 103)⟩,⟨⟨Z364,Z6744,Z364,Z364⟩,⟨(R Z1896 u38 38),(R Z7836 u44 44),(R Z1896 u38 38),(R Z1896 u38 38)⟩,Z3215,(R (R Z4816 u72 72) u100 100)⟩,⟨⟨(R u79 Z660 79),(R Z6992 u70 70),(R u79 Z660 79),(R u79 Z660 79)⟩,(R u112 (R u102 Z2376 102) 112),Z3463,(R Z5222 u84 84)⟩,⟨⟨Z1265,Z7144,Z1265,Z1265⟩,Z2664,Z3719,(R Z5584 u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6491,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1526 u22 22),(R Z7694 u94 94),(R Z1526 u22 22),(R Z1526 u22 22)⟩,(R u127 Z3062 127),(R Z4524 u103 103)⟩,⟨⟨(R u65 Z449 65),(R Z6827 u118 118),(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z2134 u106 106),(R u127 Z3253 127),(R Z4858 u72 72)⟩,⟨⟨(R u15 Z731 15),Z7067,(R u15 Z731 15),(R u15 Z731 15)⟩,(R u49 Z2514 49),Z3539,(R Z5256 u84 84)⟩,⟨⟨Z1304,(R Z7332 u94 94),Z1304,Z1304⟩,(R u113 Z2738 113),Z3794,(R Z5670 u100 100)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6599,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R Z7730 u94 94) u118 118),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,Z3117,(R Z4648 u103 103)⟩,⟨⟨(R u15 Z531 15),Z6855,(R u15 Z531 15),(R u15 Z531 15)⟩,Z2205,(R u127 (R u112 Z3300 112) 127),(R Z5071 u84 84)⟩,⟨⟨Z917,Z7099,Z917,Z917⟩,(R u49 Z2543 49),Z3603,(R (R Z5291 u84 84) u103 103)⟩,⟨⟨Z1364,(R Z7467 u85 85),Z1364,Z1364⟩,Z2860,Z3840,(R Z5751 u120 120)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z6711 u118 118),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1787,(R Z7764 u118 118),Z1787,Z1787⟩,(R u127 Z3154 127),(R (R Z4760 u72 72) u103 103)⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R (R Z6890 u70 70) u94 94),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,Z2318,Z3378,(R Z5128 u100 100)⟩,⟨⟨(R Z1048 u22 22),(R Z7119 u94 94),(R Z1048 u22 22),(R Z1048 u22 22)⟩,(R u49 Z2608 49),Z3642,(R Z5522 u100 100)⟩,⟨⟨Z1409,(R Z7626 u44 44),Z1409,Z1409⟩,(R u113 Z2946 113),Z3878,Z5868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6135,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1501,Z7674,Z1501,Z1501⟩,(R Z3015 u106 106),Z4184⟩,⟨⟨(R u1 Z408 1),(R Z6768 u94 94),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z7843 u44 44),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,(R (R Z3228 u94 94) u118 118),(R Z4825 u72 72)⟩,⟨⟨Z682,(R (R Z6999 u70 70) u118 118),Z682,Z682⟩,(R u112 (R u102 Z2388 102) 112),Z3505,(R (R Z5232 u84 84) u120 120)⟩,⟨⟨(R Z1282 u81 81),Z7160,(R Z1282 u81 81),(R Z1282 u81 81)⟩,Z2668,Z3739,(R Z5598 u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6521 u94 94),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7701 u94 94),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z3082,(R (R Z4560 u100 100) u103 103)⟩,⟨⟨(R u42 Z466 42),(R Z6833 u94 94),(R u42 Z466 42),(R u42 Z466 42)⟩,(R u42 Z2143 42),(R u127 (R Z3263 u111 111) 127),(R Z4893 u72 72)⟩,⟨⟨(R u79 Z748 79),(R Z7072 u85 85),(R u79 Z748 79),(R u79 Z748 79)⟩,(R u113 Z2525 113),Z3557,(R Z5262 u84 84)⟩,⟨⟨(R u82 Z1316 82),(R Z7350 u94 94),(R u82 Z1316 82),(R u82 Z1316 82)⟩,(R (R Z2777 u22 22) u38 38),Z3814,(R Z5711 u100 100)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6627,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7737,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z3121,Z4692⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z6871,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,Z2229,Z3321,Z5096⟩,⟨⟨Z960,Z7104,Z960,Z960⟩,(R u49 Z2549 49),Z3615,(R Z5305 u84 84)⟩,⟨⟨Z1390,(R Z7567 u94 94),Z1390,Z1390⟩,(R (R Z2884 u24 24) u40 40),Z3854,(R (R Z5767 u100 100) u103 103)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),(R Z6722 u70 70),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z7768 u118 118),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,Z3175,(R Z4767 u72 72)⟩,⟨⟨(R (R u76 Z617 76) u80 80),(R (R Z6899 u70 70) u118 118),(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,Z2328,Z3397,Z5146⟩,⟨⟨(R u88 Z1161 88),(R (R Z7126 u94 94) u118 118),(R u88 Z1161 88),(R u88 Z1161 88)⟩,(R u113 Z2622 113),Z3651,(R Z5539 u120 120)⟩,⟨⟨(R u76 Z1430 76),(R Z7633 u94 94),(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R u113 Z2956 113),Z3882,Z6015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6155,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1507,(R (R Z7680 u44 44) u118 118),Z1507,Z1507⟩,(R u63 Z3024 63),(R Z4384 u100 100)⟩,⟨⟨(R u1 Z423 1),Z6806,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z2083,(R (R Z7848 u44 44) u118 118),Z2083,Z2083⟩,(R u63 Z3234 63),(R Z4838 u72 72)⟩,⟨⟨Z691,(R (R Z7030 u44 44) u70 70),Z691,Z691⟩,(R u63 (R u15 Z2417 15) 63),Z3517,(R (R Z5237 u84 84) u100 100)⟩,⟨⟨Z1288,(R Z7166 u44 44),Z1288,Z1288⟩,(R (R Z2695 u84 84) u120 120),Z3756,(R (R Z5614 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6547,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z7718 u44 44) u94 94),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R Z3094 u44 44),(R (R Z4579 u100 100) u120 120)⟩,⟨⟨(R u76 Z488 76),(R Z6838 u94 94),(R u76 Z488 76),(R u76 Z488 76)⟩,(R u42 Z2153 42),(R u63 Z3268 63),(R Z5059 u84 84)⟩,⟨⟨(R u15 Z761 15),(R Z7078 u85 85),(R u15 Z761 15),(R u15 Z761 15)⟩,(R u113 Z2530 113),Z3566,(R Z5267 u84 84)⟩,⟨⟨Z1324,(R Z7422 u85 85),Z1324,Z1324⟩,(R u63 Z2808 63),Z3826,(R Z5716 u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z6683 u44 44) u118 118),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7754 u44 44),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u63 Z3125 63),(R Z4728 u120 120)⟩,⟨⟨(R u79 Z556 79),(R Z6877 u44 44),(R u79 Z556 79),(R u79 Z556 79)⟩,(R Z2240 u111 111),Z3327,(R Z5107 u103 103)⟩,⟨⟨(R (R Z967 u81 81) u84 84),Z7108,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,(R u113 Z2575 113),Z3619,(R Z5421 u100 100)⟩,⟨⟨Z1395,(R Z7585 u94 94),Z1395,Z1395⟩,(R u49 Z2921 49),Z3861,(R Z5781 u100 100)⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),(R Z6733 u85 85),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1821,(R Z7788 u44 44),Z1821,Z1821⟩,Z3188,(R (R (R Z4774 u72 72) u84 84) u100 100)⟩,⟨⟨(R u15 Z634 15),(R Z6961 u70 70),(R u15 Z634 15),(R u15 Z634 15)⟩,(R Z2344 u111 111),Z3420,(R Z5167 u103 103)⟩,⟨⟨(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u120 120),Z7133,(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u120 120)⟩,(R u113 Z2633 113),Z3670,(R Z5545 u100 100)⟩,⟨⟨(R Z1442 u84 84),(R (R Z7641 u94 94) u118 118),(R Z1442 u84 84),(R Z1442 u84 84)⟩,(R u42 Z2971 42),(R Z3934 u100 100),(R (R Z6059 u70 70) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6279,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1516,(R Z7688 u94 94),Z1516,Z1516⟩,(R u127 Z3050 127),(R Z4484 u103 103)⟩,⟨⟨(R u65 Z440 65),Z6820,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z2099,(R Z7852 u118 118),Z2099,Z2099⟩,(R u63 Z3247 63),(R Z4853 u72 72)⟩,⟨⟨(R (R Z719 u70 70) u80 80),Z7055,(R (R Z719 u70 70) u80 80),(R (R Z719 u70 70) u80 80)⟩,(R u112 (R u104 Z2497 104) 112),Z3524,(R Z5247 u84 84)⟩,⟨⟨Z1295,(R Z7170 u118 118),Z1295,Z1295⟩,(R (R (R Z2699 u84 84) u100 100) u120 120),Z3771,Z5652⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6563 u118 118),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1628 u24 24),(R (R Z7724 u44 44) u94 94),(R Z1628 u24 24),(R Z1628 u24 24)⟩,Z3106,(R Z4628 u103 103)⟩,⟨⟨(R Z510 u106 106),Z6845,(R Z510 u106 106),(R Z510 u106 106)⟩,(R (R u42 Z2157 42) u44 44),(R u127 (R u112 Z3293 112) 127),(R (R Z5063 u84 84) u100 100)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z7095,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R u113 Z2537 113),Z3589,(R (R Z5275 u84 84) u100 100)⟩,⟨⟨(R u82 Z1334 82),(R Z7445 u85 85),(R u82 Z1334 82),(R u82 Z1334 82)⟩,(R u63 Z2826 63),Z3830,(R Z5740 u120 120)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z6699,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z7760 u44 44),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,(R u63 Z3140 63),(R Z4755 u72 72)⟩,⟨⟨(R u76 Z605 76),(R Z6883 u118 118),(R u76 Z605 76),(R u76 Z605 76)⟩,(R u76 Z2278 76),Z3359,Z5116⟩,⟨⟨Z990,Z7115,Z990,Z990⟩,(R u49 Z2595 49),Z3635,Z5510⟩,⟨⟨Z1401,Z7593,Z1401,Z1401⟩,(R u49 Z2932 49),Z3868,(R Z5788 u100 100)⟩⟩,⟨⟨⟨(R u79 Z340 79),Z6738,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1871,(R Z7809 u44 44),Z1871,Z1871⟩,Z3196,(R (R Z4783 u72 72) u84 84)⟩,⟨⟨(R u79 Z656 79),(R Z6978 u70 70),(R u79 Z656 79),(R u79 Z656 79)⟩,(R u42 Z2355 42),Z3456,(R Z5190 u120 120)⟩,⟨⟨Z1254,Z7137,Z1254,Z1254⟩,Z2647,Z3688,(R (R Z5563 u103 103) u120 120)⟩,⟨⟨Z1455,(R Z7647 u44 44),Z1455,Z1455⟩,(R u42 Z2981 42),Z4136,(R Z6087 u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z6125 u94 94),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1495 u85 85) u94 94),Z7657,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,Z3006,Z4168⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z6745,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1923 u103 103),Z7837,(R Z1923 u103 103),(R Z1923 u103 103)⟩,(R (R Z3225 u94 94) u118 118),(R (R Z4818 u72 72) u103 103)⟩,⟨⟨Z669,(R Z6993 u70 70),Z669,Z669⟩,(R u112 Z2377 112),Z3465,(R Z5224 u84 84)⟩,⟨⟨Z1267,Z7149,Z1267,Z1267⟩,Z2665,Z3722,(R Z5585 u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6495 u94 94),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z7695 u94 94) u118 118),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u127 Z3063 127),Z4536⟩,⟨⟨(R u65 Z450 65),Z6828,(R u65 Z450 65),(R u65 Z450 65)⟩,Z2135,(R u127 Z3254 127),(R (R (R Z4865 u72 72) u100 100) u120 120)⟩,⟨⟨(R u15 Z735 15),(R Z7069 u85 85),(R u15 Z735 15),(R u15 Z735 15)⟩,(R u49 Z2518 49),Z3542,(R Z5257 u84 84)⟩,⟨⟨Z1307,(R Z7338 u44 44),Z1307,Z1307⟩,(R (R Z2750 u85 85) u118 118),Z3799,(R Z5671 u100 100)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6611 u44 44),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1659,(R Z7731 u94 94),Z1659,Z1659⟩,Z3118,Z4676⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z6862,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,(R Z2212 u44 44),Z3317,(R Z5072 u84 84)⟩,⟨⟨Z922,Z7101,Z922,Z922⟩,(R u49 Z2544 49),Z3604,(R (R Z5300 u84 84) u120 120)⟩,⟨⟨Z1366,(R (R Z7480 u44 44) u85 85),Z1366,Z1366⟩,Z2870,Z3841,Z5752⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z6713 u70 70),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1788,Z7765,Z1788,Z1788⟩,(R u127 Z3163 127),(R Z4762 u72 72)⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R Z6893 u70 70),(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,Z2319,Z3380,Z5136⟩,⟨⟨Z1129,(R Z7120 u94 94),Z1129,Z1129⟩,(R u49 Z2609 49),Z3644,Z5530⟩,⟨⟨Z1412,Z7629,Z1412,Z1412⟩,(R u113 Z2947 113),Z3879,(R Z5872 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6139,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1503,Z7675,Z1503,Z1503⟩,(R Z3016 u106 106),Z4188⟩,⟨⟨(R u1 Z414 1),(R Z6774 u44 44),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u118 118),(R Z7845 u44 44),(R (R u102 (R Z1975 u70 70) 102) u118 118),(R (R u102 (R Z1975 u70 70) 102) u118 118)⟩,(R (R Z3229 u94 94) u118 118),(R Z4827 u72 72)⟩,⟨⟨Z688,(R Z7000 u70 70),Z688,Z688⟩,(R u112 (R u102 Z2389 102) 112),Z3506,(R Z5233 u84 84)⟩,⟨⟨(R Z1285 u81 81),(R Z7163 u44 44),(R Z1285 u81 81),(R Z1285 u81 81)⟩,Z2670,Z3741,(R Z5600 u103 103)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z6531 u94 94),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z7702 u94 94),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,Z3086,(R Z4568 u100 100)⟩,⟨⟨(R u42 Z478 42),(R (R Z6834 u44 44) u94 94),(R u42 Z478 42),(R u42 Z478 42)⟩,(R u42 Z2144 42),Z3264,(R (R Z4901 u72 72) u120 120)⟩,⟨⟨(R u79 Z751 79),(R Z7073 u85 85),(R u79 Z751 79),(R u79 Z751 79)⟩,(R u113 Z2526 113),Z3559,(R Z5263 u84 84)⟩,⟨⟨Z1317,(R Z7352 u94 94),Z1317,Z1317⟩,(R (R Z2778 u22 22) u38 38),Z3816,(R Z5712 u100 100)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6659,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7738,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z3122,(R Z4700 u120 120)⟩,⟨⟨(R u79 Z550 79),Z6873,(R u79 Z550 79),(R u79 Z550 79)⟩,(R Z2236 u111 111),Z3322,Z5101⟩,⟨⟨(R (R Z964 u81 81) u84 84),(R Z7105 u118 118),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,(R u113 Z2569 113),Z3616,(R (R Z5310 u84 84) u120 120)⟩,⟨⟨Z1392,(R Z7573 u44 44),Z1392,Z1392⟩,(R (R Z2885 u24 24) u40 40),Z3858,(R (R Z5776 u100 100) u120 120)⟩⟩,⟨⟨⟨Z249,(R (R Z6726 u44 44) u70 70),Z249,Z249⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z7782 u44 44),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,Z3177,(R (R Z4770 u72 72) u84 84)⟩,⟨⟨(R u15 Z621 15),(R Z6900 u70 70),(R u15 Z621 15),(R u15 Z621 15)⟩,Z2339,Z3399,(R (R Z5154 u100 100) u120 120)⟩,⟨⟨(R u88 Z1165 88),(R Z7127 u94 94),(R u88 Z1165 88),(R u88 Z1165 88)⟩,(R u113 Z2623 113),Z3661,Z5540⟩,⟨⟨(R u76 Z1432 76),(R (R Z7638 u44 44) u94 94),(R u76 Z1432 76),(R u76 Z1432 76)⟩,(R u113 Z2958 113),Z3883,(R Z6023 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6159,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1510,(R Z7681 u44 44),Z1510,Z1510⟩,(R u63 Z3025 63),Z4452⟩,⟨⟨Z429,Z6817,Z429,Z429⟩,⟨(R u42 Z2084 42),(R Z7849 u118 118),(R u42 Z2084 42),(R u42 Z2084 42)⟩,(R u63 Z3237 63),(R Z4848 u72 72)⟩,⟨⟨Z694,(R Z7033 u70 70),Z694,Z694⟩,(R u63 (R u15 Z2420 15) 63),Z3519,(R (R Z5244 u84 84) u120 120)⟩,⟨⟨Z1291,Z7167,Z1291,Z1291⟩,(R (R (R Z2696 u84 84) u100 100) u120 120),Z3763,(R Z5615 u100 100)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z6551 u44 44),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1606,(R Z7720 u94 94),Z1606,Z1606⟩,(R Z3095 u44 44),(R (R Z4580 u100 100) u120 120)⟩,⟨⟨(R u76 Z496 76),Z6842,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u42 Z2154 42),(R u63 Z3269 63),(R Z5060 u84 84)⟩,⟨⟨(R u15 Z766 15),(R Z7079 u85 85),(R u15 Z766 15),(R u15 Z766 15)⟩,(R u113 Z2531 113),Z3572,(R (R Z5271 u84 84) u100 100)⟩,⟨⟨(R u82 Z1328 82),(R (R Z7423 u85 85) u94 94),(R u82 Z1328 82),(R u82 Z1328 82)⟩,(R u63 Z2811 63),Z3827,(R (R Z5729 u103 103) u120 120)⟩⟩,⟨⟨⟨Z139,(R Z6687 u44 44),Z139,Z139⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7755,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u63 Z3127 63),Z4732⟩,⟨⟨(R u79 Z557 79),Z6878,(R u79 Z557 79),(R u79 Z557 79)⟩,(R Z2241 u111 111),Z3328,(R Z5112 u120 120)⟩,⟨⟨Z978,Z7109,Z978,Z978⟩,(R u113 (R u82 Z2576 82) 113),Z3620,(R Z5471 u100 100)⟩,⟨⟨Z1396,(R Z7587 u94 94),Z1396,Z1396⟩,(R u49 Z2926 49),Z3863,(R Z5782 u100 100)⟩⟩,⟨⟨⟨(R u15 Z308 15),Z6735,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1822,Z7791,Z1822,Z1822⟩,Z3190,(R (R (R Z4776 u72 72) u84 84) u103 103)⟩,⟨⟨(R u79 Z646 79),(R Z6970 u70 70),(R u79 Z646 79),(R u79 Z646 79)⟩,(R Z2347 u111 111),Z3451,Z5181⟩,⟨⟨Z1235,Z7134,Z1235,Z1235⟩,(R u113 Z2634 113),Z3680,(R (R Z5548 u100 100) u120 120)⟩,⟨⟨Z1447,(R Z7642 u94 94),Z1447,Z1447⟩,(R u42 Z2975 42),(R Z4008 u72 72),(R Z6063 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z6291,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1519,(R Z7689 u94 94),Z1519,Z1519⟩,(R u127 Z3051 127),Z4492⟩,⟨⟨(R u65 Z441 65),(R Z6824 u44 44),(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z2130 u106 106),(R u127 Z3248 127),(R Z4854 u72 72)⟩,⟨⟨(R (R (R Z721 u70 70) u80 80) u94 94),(R Z7057 u94 94),(R (R (R Z721 u70 70) u80 80) u94 94),(R (R (R Z721 u70 70) u80 80) u94 94)⟩,(R u112 (R (R Z2503 u80 80) u111 111) 112),Z3525,(R (R Z5248 u84 84) u100 100)⟩,⟨⟨Z1298,Z7171,Z1298,Z1298⟩,(R u49 Z2706 49),Z3773,(R Z5653 u100 100)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6567,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1629,(R (R Z7726 u44 44) u94 94),Z1629,Z1629⟩,Z3111,(R Z4632 u103 103)⟩,⟨⟨(R u15 Z524 15),Z6847,(R u15 Z524 15),(R u15 Z524 15)⟩,(R (R u42 Z2159 42) u44 44),(R u127 Z3294 127),(R (R Z5065 u84 84) u103 103)⟩,⟨⟨(R u86 (R u82 Z907 82) 86),(R Z7096 u94 94),(R u86 (R u82 Z907 82) 86),(R u86 (R u82 Z907 82) 86)⟩,(R u113 (R Z2540 u81 81) 113),Z3591,(R (R Z5276 u84 84) u100 100)⟩,⟨⟨(R Z1337 u94 94),(R (R Z7448 u44 44) u85 85),(R Z1337 u94 94),(R Z1337 u94 94)⟩,(R u127 Z2847 127),Z3831,Z5742⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z6703 u118 118),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1765,(R (R Z7761 u44 44) u118 118),Z1765,Z1765⟩,(R u127 Z3151 127),(R Z4756 u72 72)⟩,⟨⟨(R u76 Z606 76),(R (R Z6886 u70 70) u85 85),(R u76 Z606 76),(R u76 Z606 76)⟩,(R u112 (R u76 Z2287 76) 112),Z3372,(R Z5117 u100 100)⟩,⟨⟨(R (R Z996 u18 18) u24 24),(R Z7116 u118 118),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,(R u49 Z2596 49),Z3637,(R Z5511 u100 100)⟩,⟨⟨Z1403,Z7596,Z1403,Z1403⟩,Z2935,Z3873,(R (R Z5835 u103 103) u120 120)⟩⟩,⟨⟨⟨(R u79 Z343 79),Z6739,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1892 u38 38),Z7816,(R Z1892 u38 38),(R Z1892 u38 38)⟩,Z3197,(R Z4812 u72 72)⟩,⟨⟨(R u79 Z657 79),(R (R Z6982 u70 70) u94 94),(R u79 Z657 79),(R u79 Z657 79)⟩,Z2358,Z3458,Z5192⟩,⟨⟨Z1259,Z7141,Z1259,Z1259⟩,Z2652,Z3707,(R Z5564 u103 103)⟩,⟨⟨Z1464,Z7648,Z1464,Z1464⟩,(R u42 Z2982 42),Z4144,(R (R Z6095 u70 70) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z6127 u94 94),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1496 u94 94),(R Z7662 u44 44),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R Z3012 u106 106),Z4172⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z6746 u118 118),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z7839,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,(R Z3226 u94 94),(R (R Z4823 u72 72) u120 120)⟩,⟨⟨Z671,(R Z6997 u70 70),Z671,Z671⟩,(R u112 Z2378 112),Z3498,(R (R Z5225 u84 84) u100 100)⟩,⟨⟨Z1268,(R Z7150 u118 118),Z1268,Z1268⟩,Z2666,Z3733,Z5586⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z6515 u44 44) u94 94),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7696 u94 94),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,Z3071,(R Z4544 u120 120)⟩,⟨⟨(R u65 Z452 65),(R Z6829 u94 94),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u42 Z2141 42),(R u127 Z3257 127),(R (R Z4866 u72 72) u100 100)⟩,⟨⟨(R u15 Z741 15),(R Z7070 u85 85),(R u15 Z741 15),(R u15 Z741 15)⟩,(R u49 Z2522 49),Z3543,(R (R Z5258 u84 84) u100 100)⟩,⟨⟨(R Z1310 u18 18),(R Z7343 u94 94),(R Z1310 u18 18),(R Z1310 u18 18)⟩,(R Z2774 u38 38),Z3810,Z5707⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6615,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7732 u94 94) u118 118),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z3119,(R Z4684 u120 120)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z6869 u44 44),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,(R Z2214 u44 44),Z3318,(R Z5092 u100 100)⟩,⟨⟨Z924,(R Z7102 u44 44),Z924,Z924⟩,(R u49 Z2546 49),Z3613,(R Z5302 u84 84)⟩,⟨⟨Z1375,(R (R Z7482 u44 44) u85 85),Z1375,Z1375⟩,(R (R Z2882 u24 24) u40 40),Z3842,(R (R Z5763 u100 100) u103 103)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z6719 u70 70),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1789,(R Z7766 u118 118),Z1789,Z1789⟩,(R u127 Z3165 127),(R Z4763 u72 72)⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R (R Z6896 u44 44) u70 70),(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,Z2326,Z3392,(R Z5138 u100 100)⟩,⟨⟨Z1141,(R (R Z7123 u44 44) u94 94),Z1141,Z1141⟩,(R u49 Z2610 49),Z3645,(R Z5532 u100 100)⟩,⟨⟨(R u76 Z1423 76),Z7631,(R u76 Z1423 76),(R u76 Z1423 76)⟩,(R u113 Z2952 113),Z3880,Z5959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6147,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1504,(R Z7678 u44 44),Z1504,Z1504⟩,(R Z3017 u106 106),(R Z4212 u84 84)⟩,⟨⟨(R u1 Z420 1),(R Z6781 u85 85),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z2001 u40 40),(R (R Z7846 u44 44) u118 118),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u63 Z3232 63),(R Z4836 u72 72)⟩,⟨⟨Z689,(R Z7006 u70 70),Z689,Z689⟩,(R u112 Z2390 112),Z3510,(R Z5234 u84 84)⟩,⟨⟨(R Z1286 u81 81),(R Z7164 u44 44),(R Z1286 u81 81),(R Z1286 u81 81)⟩,Z2671,Z3742,Z5606⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6535,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z7704 u94 94),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R Z3092 u44 44),(R Z4572 u100 100)⟩,⟨⟨(R Z480 u12 12),(R Z6835 u94 94),(R Z480 u12 12),(R Z480 u12 12)⟩,(R u42 Z2145 42),(R u63 Z3265 63),(R (R Z4902 u72 72) u120 120)⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u111 111),(R Z7074 u85 85),(R (R (R u79 Z757 79) u80 80) u111 111),(R (R (R u79 Z757 79) u80 80) u111 111)⟩,(R u113 Z2527 113),Z3561,(R (R Z5265 u84 84) u120 120)⟩,⟨⟨(R u82 Z1322 82),(R Z7357 u44 44),(R u82 Z1322 82),(R u82 Z1322 82)⟩,(R (R Z2779 u22 22) u38 38),Z3817,(R (R Z5714 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6667 u118 118),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7740,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z3123,Z4704⟩,⟨⟨(R u79 Z551 79),(R Z6875 u44 44),(R u79 Z551 79),(R u79 Z551 79)⟩,(R Z2237 u111 111),Z3324,Z5104⟩,⟨⟨(R (R Z965 u81 81) u84 84),Z7106,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,(R u113 Z2570 113),Z3617,(R (R Z5311 u84 84) u120 120)⟩,⟨⟨Z1393,Z7577,Z1393,Z1393⟩,Z2912,Z3859,(R Z5778 u100 100)⟩⟩,⟨⟨⟨Z258,(R Z6728 u70 70),Z258,Z258⟩,⟨(R (R Z1814 u100 100) u103 103),Z7783,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,Z3182,(R (R Z4771 u72 72) u84 84)⟩,⟨⟨(R u15 Z622 15),(R Z6922 u70 70),(R u15 Z622 15),(R u15 Z622 15)⟩,(R Z2342 u111 111),Z3403,(R Z5155 u100 100)⟩,⟨⟨(R Z1181 u85 85),Z7128,(R Z1181 u85 85),(R Z1181 u85 85)⟩,(R u113 Z2624 113),Z3663,Z5541⟩,⟨⟨(R u76 Z1436 76),(R Z7639 u94 94),(R u76 Z1436 76),(R u76 Z1436 76)⟩,Z2961,Z3885,Z6027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z6163 u118 118),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1512,Z7684,Z1512,Z1512⟩,(R u63 Z3030 63),Z4468⟩,⟨⟨(R u65 Z434 65),(R Z6818 u94 94),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u42 Z2086 42),Z7850,(R u42 Z2086 42),(R u42 Z2086 42)⟩,(R u63 Z3238 63),(R (R Z4849 u72 72) u100 100)⟩,⟨⟨Z695,(R Z7035 u70 70),Z695,Z695⟩,(R u63 (R u15 Z2421 15) 63),Z3521,(R Z5245 u84 84)⟩,⟨⟨Z1292,(R Z7168 u118 118),Z1292,Z1292⟩,(R (R Z2697 u84 84) u100 100),Z3765,(R Z5616 u100 100)⟩⟩,⟨⟨⟨Z88,Z6555,Z88,Z88⟩,⟨Z1622,(R (R Z7721 u94 94) u118 118),Z1622,Z1622⟩,(R Z3096 u44 44),(R Z4584 u100 100)⟩,⟨⟨(R u76 Z497 76),(R Z6843 u44 44),(R u76 Z497 76),(R u76 Z497 76)⟩,(R u42 Z2155 42),(R u63 Z3271 63),(R Z5061 u84 84)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z7080 u85 85) u118 118),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R u113 Z2532 113),Z3575,(R (R Z5272 u84 84) u100 100)⟩,⟨⟨(R u82 Z1329 82),(R (R Z7429 u44 44) u85 85),(R u82 Z1329 82),(R u82 Z1329 82)⟩,(R u63 Z2814 63),Z3828,(R Z5730 u103 103)⟩⟩,⟨⟨⟨Z141,Z6691,Z141,Z141⟩,⟨Z1712,Z7756,Z1712,Z1712⟩,(R u63 Z3128 63),(R (R Z4751 u72 72) u84 84)⟩,⟨⟨(R u76 Z594 76),Z6880,(R u76 Z594 76),(R u76 Z594 76)⟩,(R u112 Z2274 112),Z3351,Z5113⟩,⟨⟨Z979,(R Z7113 u44 44),Z979,Z979⟩,(R u113 (R u82 Z2577 82) 113),Z3632,(R Z5472 u100 100)⟩,⟨⟨Z1398,Z7589,Z1398,Z1398⟩,(R u49 Z2927 49),Z3864,(R (R Z5786 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u15 Z309 15),Z6736,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1828,Z7793,Z1828,Z1828⟩,Z3194,(R (R (R Z4781 u72 72) u84 84) u120 120)⟩,⟨⟨(R u79 Z647 79),(R (R Z6971 u70 70) u94 94),(R u79 Z647 79),(R u79 Z647 79)⟩,Z2348,Z3452,Z5182⟩,⟨⟨Z1236,(R Z7135 u118 118),Z1236,Z1236⟩,(R u113 Z2635 113),Z3683,(R Z5549 u100 100)⟩,⟨⟨Z1452,Z7643,Z1452,Z1452⟩,(R u42 Z2977 42),(R Z4028 u72 72),(R Z6071 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6311 u85 85),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1521 u22 22),(R (R Z7692 u44 44) u94 94),(R Z1521 u22 22),(R Z1521 u22 22)⟩,(R u127 Z3056 127),Z4512⟩,⟨⟨(R u65 Z446 65),Z6825,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z2131 u106 106),(R u127 Z3249 127),(R (R Z4856 u72 72) u120 120)⟩,⟨⟨(R (R (R Z723 u70 70) u80 80) u94 94),Z7058,(R (R (R Z723 u70 70) u80 80) u94 94),(R (R (R Z723 u70 70) u80 80) u94 94)⟩,(R u49 Z2510 49),Z3536,(R (R Z5250 u84 84) u103 103)⟩,⟨⟨Z1300,(R Z7172 u118 118),Z1300,Z1300⟩,(R u49 Z2707 49),Z3774,(R Z5667 u100 100)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z6587,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1630 u24 24),(R Z7727 u94 94),(R Z1630 u24 24),(R Z1630 u24 24)⟩,Z3112,(R (R Z4640 u103 103) u120 120)⟩,⟨⟨(R u15 Z525 15),(R Z6851 u44 44),(R u15 Z525 15),(R u15 Z525 15)⟩,Z2189,(R u127 (R u112 Z3296 112) 127),(R Z5067 u84 84)⟩,⟨⟨(R u86 (R u82 Z908 82) 86),Z7097,(R u86 (R u82 Z908 82) 86),(R u86 (R u82 Z908 82) 86)⟩,Z2541,Z3598,(R (R (R Z5289 u84 84) u103 103) u120 120)⟩,⟨⟨Z1341,(R Z7449 u85 85),Z1341,Z1341⟩,(R u127 Z2850 127),Z3832,(R Z5744 u120 120)⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z6705,(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1770,(R Z7762 u44 44),Z1770,Z1770⟩,(R u127 Z3152 127),(R Z4757 u72 72)⟩,⟨⟨(R u76 Z607 76),(R Z6888 u70 70),(R u76 Z607 76),(R u76 Z607 76)⟩,Z2295,Z3375,Z5125⟩,⟨⟨(R Z1044 u22 22),Z7117,(R Z1044 u22 22),(R Z1044 u22 22)⟩,(R u49 Z2597 49),Z3639,(R Z5513 u103 103)⟩,⟨⟨Z1405,Z7604,Z1405,Z1405⟩,(R u113 Z2940 113),Z3874,(R (R Z5836 u103 103) u120 120)⟩⟩,⟨⟨⟨(R (R Z349 u72 72) u103 103),Z6742,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1893 u38 38),(R Z7833 u44 44),(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z3200,(R Z4813 u72 72)⟩,⟨⟨(R u79 Z658 79),(R (R Z6989 u70 70) u94 94),(R u79 Z658 79),(R u79 Z658 79)⟩,(R u42 Z2367 42),Z3460,(R (R Z5212 u84 84) u100 100)⟩,⟨⟨Z1260,Z7142,Z1260,Z1260⟩,Z2655,Z3713,(R Z5565 u103 103)⟩,⟨⟨Z1465,Z7649,Z1465,Z1465⟩,(R u42 Z2984 42),Z4148,(R Z6099 u70 70)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15810 ok15810)
