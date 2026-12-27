import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1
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
private def s24843 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 107214061027352) (lf 90117) (lf 90117)) (node (lf 100617059360903) (lf 9298140897932261146678) (lf 100617059360903) (lf 100617059360903)) (node (lf 62128917192783) (lf 129757338239056) (lf 62128917192783) (lf 62128917192783)) (node (lf 13872528070710259515448) (lf 8117414162626811232298) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 2885787659) (lf 1080969474624847936) (lf 2885787659) (lf 2885787659)) (node (lf 1071961176664260774) (lf 666607518017028104) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 2072797) (lf 8117396129536604045320) (lf 2072797) (lf 2072797)) (node (lf 8658067577) (lf 1044938474622943292) (lf 8658067577) (lf 8658067577))) (node (node (lf 87970662170760) (lf 819734302790434832) (lf 87970662170760) (lf 87970662170760)) (node (lf 9076653869361651925142) (lf 1044916484390510612) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16577798375) (lf 8707610881700160389140) (lf 16577798375) (lf 16577798375)) (lf 3522871)) (node (node (lf 51129505521685) (lf 119853210615832) (lf 51129505521685) (lf 51129505521685)) (node (lf 565315) (lf 1099000916571226162) (lf 565315) (lf 565315)) (node (lf 16040911023) (lf 6789203550022498926628) (lf 16040911023) (lf 16040911023)) (lf 3309929))) (node (node (node (lf 1597575) (lf 878307490923020316) (lf 1597575) (lf 1597575)) (node (lf 3825524745) (lf 8855365002464456196160) (lf 3825524745) (lf 3825524745)) (node (lf 16309248211) (lf 1099008066416705644) (lf 16309248211) (lf 16309248211)) (node (lf 16846250171) (lf 8117414167024857743410) (lf 16846250171) (lf 16846250171))) (node (node (lf 7453250302387237781643) (lf 138551552344150) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11289920815357227327522) (lf 122604673957896) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 876645) (lf 1062924286098440200) (lf 876645) (lf 876645)) (node (lf 3219847) (lf 129749620490308) (lf 3219847) (lf 3219847))) (node (node (lf 15944596496403) (lf 9298023783451228373008) (lf 15944596496403) (lf 15944596496403)) (node (lf 1531963) (lf 90166329475108) (lf 1531963) (lf 1531963)) (node (lf 7449976939) (lf 8707664924895688933396) (lf 7449976939) (lf 7449976939)) (lf 3227973)) (node (node (lf 8117414157133615890572) (lf 7084387479601361141788) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12027736550504854511682) (lf 122608163618876) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 140753663541484) (lf 891802890871013412) (lf 140753663541484) (lf 140753663541484)) (lf 3342709))) (node (node (node (lf 11074084997) (lf 927848737299611694) (lf 11074084997) (lf 11074084997)) (node (lf 10994736881380117200906) (lf 113256140816462) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12618104422856248672278) (lf 6125057697579801018376) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 114852675792889672658288700) (lf 846777889579302968) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1140973575) (lf 837748699420622864) (lf 1140973575) (lf 1140973575)) (node (lf 12685041813) (lf 1004403881369075724) (lf 12685041813) (lf 12685041813)) (node (lf 1925315) (lf 6125057699778824273932) (lf 1925315) (lf 1925315)) (node (lf 3326229) (lf 9003056064037875679324) (lf 3326229) (lf 3326229))) (node (node (lf 5838675991) (lf 1080943083460100112) (lf 5838675991) (lf 5838675991)) (node (lf 1423205656265465884) (lf 860290894061338662) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1941613) (lf 8707709960891962720276) (lf 1941613) (lf 1941613)) (lf 3244369)) (node (node (lf 1564815) (lf 85769960816668) (lf 1564815) (lf 1564815)) (node (lf 12175328519691862294538) (lf 120952655151172) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846315731) (lf 9003056033251550101540) (lf 16846315731) (lf 16846315731)) (lf 3383707))) (node (node (node (lf 13355786375) (lf 107214598307894) (lf 13355786375) (lf 13355786375)) (node (lf 15906152589) (lf 119854821277786) (lf 15906152589) (lf 15906152589)) (node (lf 8191345281055680184474) (lf 8707610875103090622472) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105595) (lf 1044936275599687736) (lf 2105595) (lf 2105595))) (node (node (lf 1187857) (lf 702640713149677584) (lf 1187857) (lf 1187857)) (node (lf 1098981675520901268) (lf 1004393986301149204) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 6778560549) (lf 1044912086343778316) (lf 6778560549) (lf 6778560549)) (lf 3178789)) (node (node (lf 3959660571) (lf 864791188308672536) (lf 3959660571) (lf 3959660571)) (node (lf 516155) (lf 122606955561002) (lf 516155) (lf 516155)) (node (lf 16980484325) (lf 8707908119275567382548) (lf 16980484325) (lf 16980484325)) (lf 3490139)) (node (node (lf 12953329809) (lf 864786794020339758) (lf 12953329809) (lf 12953329809)) (node (lf 15839494284) (lf 1062972120894373958) (lf 15839494284) (lf 15839494284)) (node (lf 2007269) (lf 1098969576328691750) (lf 2007269) (lf 2007269)) (lf 878304191582781456)))) (node (node (node (node (lf 155655) (lf 113262784528408) (lf 155655) (lf 155655)) (node (lf 819750800901554310) (lf 864793389479493690) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1513271053890756686) (lf 1044950569250971730) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2056315) (lf 1044928579018194986) (lf 2056315) (lf 2056315))) (node (node (lf 2885902347) (lf 113260637192270) (lf 2885902347) (lf 2885902347)) (node (lf 532527) (lf 1004393985495842824) (lf 532527) (lf 532527)) (node (lf 794719) (lf 846751501300236296) (lf 794719) (lf 794719)) (node (lf 8658034801) (lf 8560280145480326545468) (lf 8658034801) (lf 8658034801))) (node (node (lf 5570207763) (lf 7084387473004291375120) (lf 5570207763) (lf 5570207763)) (node (lf 4362543159) (lf 1099000914557960212) (lf 4362543159) (lf 4362543159)) (node (lf 16577781927) (lf 7453250299084138692628) (lf 16577781927) (lf 16577781927)) (lf 3506491)) (node (node (lf 51131384569869) (lf 8053850136) (lf 51131384569869) (lf 51131384569869)) (node (lf 1630403) (lf 1004413779926663224) (lf 1630403) (lf 1630403)) (node (lf 62129856946257) (lf 828752495953510436) (lf 62129856946257) (lf 62129856946257)) (lf 3260781))) (node (node (node (lf 872488965) (lf 107212853477404) (lf 872488965) (lf 872488965)) (node (lf 303113) (lf 1080969471202082880) (lf 303113) (lf 303113)) (node (lf 1810643) (lf 630578719186059272) (lf 1810643) (lf 1810643)) (node (lf 68727732084845) (lf 909824986230325298) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1206980094371930122) (lf 1135026965952036954) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 12282388627) (lf 1044909887320743944) (lf 12282388627) (lf 12282388627)) (node (lf 876579) (lf 1098953083654373384) (lf 876579) (lf 876579)) (node (lf 3326211) (lf 1098999263142838340) (lf 3326211) (lf 3326211))) (node (node (lf 1243006692703223812) (lf 927820696129224720) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 94905178124558541550600218) (lf 1044925280483532836) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7449960523) (lf 7305739396888977145876) (lf 7449960523) (lf 7449960523)) (lf 3162439)) (node (node (lf 86441664369572614215221262) (lf 7600923335263932383260) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15503843527) (lf 1044957721713770556) (lf 15503843527) (lf 15503843527)) (node (lf 7852679251) (lf 1044925280483311652) (lf 7852679251) (lf 7852679251)) (lf 3449251))) (node (node (node (lf 738671712145571973) (lf 107214061436974) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 12550758539) (lf 113257751511118) (lf 12550758539) (lf 12550758539)) (node (lf 67626206978131) (lf 738665110243147784) (lf 67626206978131) (lf 67626206978131)) (node (lf 141304224719085) (lf 7748479288848530505784) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 5301723143) (lf 981863889643962384) (lf 5301723143) (lf 5301723143)) (node (lf 16443138197) (lf 122604942295052) (lf 16443138197) (lf 16443138197)) (node (lf 1597603) (lf 6936777489418304241676) (lf 1597603) (lf 1597603)) (lf 3490073)) (node (node (lf 100065692762246) (lf 837755296490422296) (lf 100065692762246) (lf 100065692762246)) (node (lf 1548475) (lf 1004411579695415334) (lf 1548475) (lf 1548475)) (node (lf 1639371844329750628) (lf 1062930883168206868) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3162451)) (node (node (lf 2214830105) (lf 1134992876326813724) (lf 2214830105) (lf 2214830105)) (node (lf 14698504331) (lf 127558314950724) (lf 14698504331) (lf 14698504331)) (node (lf 2007157) (lf 6936804525309719674918) (lf 2007157) (lf 2007157)) (lf 3506559))) (node (node (node (lf 13356032135) (lf 878307492936286266) (lf 13356032135) (lf 13356032135)) (node (lf 129753781928076) (lf 1135026961187274842) (lf 129753781928076) (lf 129753781928076)) (node (lf 1810525) (lf 8560054936911655288840) (lf 1810525) (lf 1810525)) (node (lf 2105535) (lf 9003002001051137835064) (lf 2105535) (lf 2105535))) (node (node (lf 44531361898505) (lf 6715398548333900709904) (lf 44531361898505) (lf 44531361898505)) (node (lf 1499191) (lf 846758098034458644) (lf 1499191) (lf 1499191)) (node (lf 16443613413) (lf 9003056020057410568204) (lf 16443613413) (lf 16443613413)) (lf 3244331)) (node (node (lf 10537361547) (lf 100063611633688) (lf 10537361547) (lf 10537361547)) (node (lf 1564859) (lf 1004423674591936554) (lf 1564859) (lf 1564859)) (node (lf 7584211023) (lf 6936723459416915230756) (lf 7584211023) (lf 7584211023)) (lf 3318163)) (node (node (lf 352291) (lf 9298140893534214635566) (lf 352291) (lf 352291)) (node (lf 61028331806791) (lf 1004423676739420234) (lf 61028331806791) (lf 61028331806791)) (node (lf 8121147447) (lf 1062940778772955174) (lf 8121147447) (lf 8121147447)) (lf 927831143100301328)))) (node (node (node (node (lf 1106053) (lf 13087014936) (lf 1106053) (lf 1106053)) (node (lf 8486322024707295297670) (lf 8855419042361449857082) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1513271053890756624) (lf 1099000918718709842) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 8255135803) (lf 9003056036550084984874) (lf 8255135803) (lf 8255135803))) (node (node (lf 10403029131) (lf 1080977173353726030) (lf 10403029131) (lf 10403029131)) (node (lf 7583834159) (lf 846751500964691976) (lf 7583834159) (lf 7583834159)) (node (lf 1827035) (lf 8117414143935113560072) (lf 1827035) (lf 1827035)) (node (lf 8657969217) (lf 9003056046445689634876) (lf 8657969217) (lf 8657969217))) (node (node (lf 10134659219) (lf 8855274904083629555728) (lf 10134659219) (lf 10134659219)) (node (lf 8120639543) (lf 1004400584444756004) (lf 8120639543) (lf 8120639543)) (node (lf 66528037642343) (lf 9002776801278559600660) (lf 66528037642343) (lf 66528037642343)) (lf 3375425)) (node (node (lf 85837127663781805736280076) (lf 138546787581976) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 178125514752004) (lf 990893079265796152) (lf 178125514752004) (lf 178125514752004)) (node (lf 7584194641) (lf 8560118002699601379364) (lf 7584194641) (lf 7584194641)) (lf 3285391))) (node (node (node (lf 1409392645) (lf 819750800632234030) (lf 1409392645) (lf 1409392645)) (node (lf 7046733833) (lf 9298140903429819285568) (lf 7046733833) (lf 7046733833)) (node (lf 14832787605) (lf 6567707497755597504520) (lf 14832787605) (lf 14832787605)) (node (lf 70926889558109) (lf 1098976173398458418) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 9731940491) (lf 13087211616) (lf 9731940491) (lf 9731940491)) (node (lf 16308920467) (lf 1099000913752653832) (lf 16308920467) (lf 16308920467)) (node (lf 1990885) (lf 9003056017858387312648) (lf 1990885) (lf 1990885)) (node (lf 3260685) (lf 1044946171204337738) (lf 3260685) (lf 3260685))) (node (node (lf 1220755) (lf 1134986279256768528) (lf 1220755) (lf 1220755)) (node (lf 9224227824150620029082) (lf 1098968476817285156) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15906726091) (lf 8707691946493453205524) (lf 15906726091) (lf 15906726091)) (lf 3162443)) (node (node (lf 1564833) (lf 9298023790048298139676) (lf 1564833) (lf 1564833)) (node (lf 1630345) (lf 122608834625604) (lf 1630345) (lf 1630345)) (node (lf 8255332403) (lf 990882084149657636) (lf 8255332403) (lf 8255332403)) (lf 3219847))) (node (node (node (lf 4764803079) (lf 107214061633582) (lf 4764803079) (lf 4764803079)) (node (lf 12684976293) (lf 119853210615894) (lf 12684976293) (lf 12684976293)) (node (lf 104576584825608357357895706) (lf 8117306057544056471560) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445872513900345000124) (lf 9002857885863061717048) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 11745239183) (lf 1134986279256260624) (lf 11745239183) (lf 11745239183)) (node (lf 12416491669) (lf 1004423672578670604) (lf 12416491669) (lf 12416491669)) (node (lf 7852597349) (lf 828739302619283468) (lf 7852597349) (lf 7852597349)) (lf 3440925)) (node (node (lf 31337759285257) (lf 85768349646872) (lf 31337759285257) (lf 31337759285257)) (node (lf 16980123837) (lf 1004423674323501094) (lf 16980123837) (lf 16980123837)) (node (lf 16175177963) (lf 9002902902068126203924) (lf 16175177963) (lf 16175177963)) (lf 3342675)) (node (node (lf 2214797329) (lf 837765193974366254) (lf 2214797329) (lf 2214797329)) (node (lf 15906611403) (lf 134155384815684) (lf 15906611403) (lf 15906611403)) (node (lf 13724936103172250681444) (lf 8707691956389057855526) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 119859854393379))) (node (node (node (lf 1677860873) (lf 107214866743354) (lf 1677860873) (lf 1677860873)) (node (lf 1433647) (lf 1135039055815180400) (lf 1433647) (lf 1433647)) (node (lf 68725987057693) (lf 801715505026449416) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056383) (lf 990895278289092668) (lf 2056383) (lf 2056383))) (node (node (lf 5435957261) (lf 783705505771405328) (lf 5435957261) (lf 5435957261)) (node (lf 101717107957927) (lf 122605479165972) (lf 101717107957927) (lf 101717107957927)) (node (lf 7449944167) (lf 738671708118220820) (lf 7449944167) (lf 7449944167)) (lf 3162419)) (node (node (lf 12550627467) (lf 981890277923356696) (lf 12550627467) (lf 12550627467)) (node (lf 4362575929) (lf 1004403883919212594) (lf 4362575929) (lf 4362575929)) (node (lf 110620845065368920025317422) (lf 8117315080136474017828) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3473761)) (node (node (lf 1400995) (lf 9298239972726016966702) (lf 1400995) (lf 1400995)) (node (lf 61028197556239) (lf 1099000918181838922) (lf 61028197556239) (lf 61028197556239)) (node (lf 7986667575) (lf 9003001991155533185062) (lf 7986667575) (lf 7986667575)) (lf 89619862126608)))) (node (node (node (node (lf 1597573) (lf 783715955829489692) (lf 1597573) (lf 1597573)) (node (lf 7046750245) (lf 9298239979323086733370) (lf 7046750245) (lf 7046750245)) (node (lf 12470512453668972421186) (lf 1062977062656868447) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16980598971) (lf 9002839868166017318962) (lf 16980598971) (lf 16980598971))) (node (node (lf 13624270987) (lf 10939531350) (lf 13624270987) (lf 13624270987)) (node (lf 925713) (lf 122604673859592) (lf 925713) (lf 925713)) (node (lf 12987084341976450695200) (lf 74772159954952) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17248952513) (lf 1098989367538040900) (lf 17248952513) (lf 17248952513))) (node (node (lf 14161240211) (lf 864770299064221712) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023577) (lf 122606552907812) (lf 66524816023577) (lf 66524816023577)) (node (lf 16175145191) (lf 7453286327881157722132) (lf 16175145191) (lf 16175145191)) (lf 3522881)) (node (node (lf 8117288054694580748428) (lf 8855220867485170778140) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1630279) (lf 122608163520572) (lf 1630279) (lf 1630279)) (node (lf 141303419347177) (lf 8117414159328276348964) (lf 141303419347177) (lf 141303419347177)) (lf 3178869))) (node (node (node (lf 4630683653) (lf 864786790262095907) (lf 4630683653) (lf 4630683653)) (node (lf 7046897673) (lf 1080969471739166784) (lf 7046897673) (lf 7046897673)) (node (lf 134155184259220) (lf 666607517010395144) (lf 134155184259220) (lf 134155184259220)) (node (lf 68727329235005) (lf 8707854092572713254962) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1187981) (lf 138551552344184) (lf 1187981) (lf 1187981)) (node (lf 12416606373) (lf 860278797688422412) (lf 12416606373) (lf 12416606373)) (node (lf 1990887) (lf 6936642381429482881036) (lf 1990887) (lf 1990887)) (node (lf 3178773) (lf 1098999263142838352) (lf 3178773) (lf 3178773))) (node (node (lf 1237015) (lf 9298140877041540218896) (lf 1237015) (lf 1237015)) (node (lf 68723839311931) (lf 860285396503117862) (lf 68723839311931) (lf 68723839311931)) (node (lf 16846250187) (lf 846758099175309332) (lf 16846250187) (lf 16846250187)) (lf 3457359)) (node (node (lf 1564827) (lf 1080949679992782876) (lf 1564827) (lf 1564827)) (node (lf 1663051) (lf 6375997508) (lf 1663051) (lf 1663051)) (node (lf 16443662547) (lf 8560280132286187012132) (lf 16443662547) (lf 16443662547)) (lf 3441021))) (node (node (node (lf 4765048839) (lf 878307492667850806) (lf 4765048839) (lf 4765048839)) (node (lf 15906349227) (lf 8053850198) (lf 15906349227) (lf 15906349227)) (node (lf 121510733373595) (lf 6936723444023752441864) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056887) (lf 1044936275599589432) (lf 1056887) (lf 1056887))) (node (node (lf 11745222791) (lf 7084252365015470014480) (lf 11745222791) (lf 11745222791)) (node (lf 16443220133) (lf 1098955282677751820) (lf 16443220133) (lf 16443220133)) (node (lf 7315693637) (lf 846753701128798220) (lf 7315693637) (lf 7315693637)) (lf 3408159)) (node (node (lf 10330428896601853558792) (lf 864786790262095896) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1548445) (lf 1098983323579875366) (lf 1548445) (lf 1548445)) (node (lf 16175177957) (lf 1062930883168305172) (lf 16175177957) (lf 16175177957)) (lf 3539287)) (node (node (lf 6509830161) (lf 7600923345159537033262) (lf 6509830161) (lf 6509830161)) (node (lf 15839494346) (lf 1004418178912763974) (lf 15839494346) (lf 15839494346)) (node (lf 2007283) (lf 8707709970787567370278) (lf 2007283) (lf 2007283)) (lf 878287698908119056))) (node (node (node (lf 79174032212100) (lf 927848738507571264) (lf 79174032212100) (lf 79174032212100)) (node (lf 96218744414351) (lf 122608163479612) (lf 96218744414351) (lf 96218744414351)) (node (lf 1810651) (lf 6936804508817045258248) (lf 1810651) (lf 1810651)) (node (lf 1958079) (lf 891816085681651772) (lf 1958079) (lf 1958079))) (node (node (lf 720655664502898824) (lf 783705508053106704) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 135801968418983) (lf 122605479264276) (lf 135801968418983) (lf 135801968418983)) (node (lf 7449927751) (lf 6567788569145960087572) (lf 7449927751) (lf 7449927751)) (lf 3326259)) (node (node (lf 15944730714125) (lf 1135012667535654936) (lf 15944730714125) (lf 15944730714125)) (node (lf 9445602264933595545760) (lf 122607492530226) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16175194287) (lf 7453250307880231714852) (lf 16175194287) (lf 16175194287)) (lf 3162467)) (node (node (lf 1351813) (lf 8855301946572114755638) (lf 1351813) (lf 1351813)) (node (lf 999912930287337614) (lf 122610311200848) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 66528440393785) (lf 9002812842170206535722) (lf 66528440393785) (lf 66528440393785)) (lf 107212048367632))))) (node (node (node (node (node (lf 155653) (lf 107214597963800) (lf 155653) (lf 155653)) (node (lf 127005875364007) (lf 1080963974181027894) (lf 127005875364007) (lf 127005875364007)) (node (lf 53331750412305) (lf 134148203995216) (lf 53331750412305) (lf 53331750412305)) (node (lf 13872496543863466164280) (lf 9002857878166480322602) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5033271307) (lf 1080971125838446656) (lf 5033271307) (lf 5033271307)) (node (lf 1071961176664260750) (lf 1004384089891045384) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1810589) (lf 8560117987306438590472) (lf 1810589) (lf 1810589)) (node (lf 8658067569) (lf 1062952873400860732) (lf 8658067569) (lf 8658067569))) (node (node (lf 87970662154376) (lf 819734303461523472) (lf 87970662154376) (lf 87970662154376)) (node (lf 9076653869361651826838) (lf 1044957719029415956) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15638257863) (lf 6567806583544469602324) (lf 15638257863) (lf 15638257863)) (lf 3359035)) (node (node (lf 33537050976269) (lf 119854821228568) (lf 33537050976269) (lf 33537050976269)) (node (lf 581699) (lf 1004406083345154104) (lf 581699) (lf 581699)) (node (lf 16040714415) (lf 801730898994544676) (lf 16040714415) (lf 16040714415)) (lf 3178861))) (node (node (node (lf 1597579) (lf 927848736091652124) (lf 1597579) (lf 1597579)) (node (lf 7046897703) (lf 927847084408291392) (lf 7046897703) (lf 7046897703)) (node (lf 14698569875) (lf 5460866824533992112136) (lf 14698569875) (lf 14698569875)) (node (lf 16846119099) (lf 8560136024794692288562) (lf 16846119099) (lf 16846119099))) (node (node (lf 1155085) (lf 119859854442586) (lf 1155085) (lf 1155085)) (node (lf 11289920813158002606098) (lf 945830694914506760) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 876647) (lf 1098953083654275080) (lf 876647) (lf 876647)) (node (lf 3260675) (lf 134148203872324) (lf 3260675) (lf 3260675))) (node (node (lf 15944596496389) (lf 927820693847523344) (lf 15944596496389) (lf 15944596496389)) (node (lf 33539064487979) (lf 122606553006116) (lf 33539064487979) (lf 33539064487979)) (node (lf 8255283307) (lf 9002812830075578630164) (lf 8255283307) (lf 8255283307)) (lf 3260741)) (node (node (lf 270359) (lf 837755299040804892) (lf 270359) (lf 270359)) (node (lf 12027664488512300269574) (lf 1004418178241675324) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 140753663541480) (lf 909817289648930852) (lf 140753663541480) (lf 140753663541480)) (lf 3252619))) (node (node (node (lf 10000375941) (lf 107214061355054) (lf 10000375941) (lf 10000375941)) (node (lf 12550791339) (lf 981897974907617358) (lf 12550791339) (lf 12550791339)) (node (lf 12618104422856248573974) (lf 6272631650169745866760) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 114852675792889672121417788) (lf 7305757431078695960632) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3154255887) (lf 864770297587499024) (lf 3154255887) (lf 3154255887)) (node (lf 16443220147) (lf 846753699987947532) (lf 16443220147) (lf 16443220147)) (node (lf 1925283) (lf 738667310071709708) (lf 1925283) (lf 1925283)) (node (lf 3375385) (lf 9003074078436385194076) (lf 3375385) (lf 3375385))) (node (node (lf 5838921751) (lf 9298239956233342550032) (lf 5838921751) (lf 5838921751)) (node (lf 12953559227) (lf 1004406082137194534) (lf 12953559227) (lf 12953559227)) (node (lf 68727060930661) (lf 81369229721620) (lf 68727060930661) (lf 68727060930661)) (lf 3260753)) (node (node (lf 1826959) (lf 1134992876326617116) (lf 1826959) (lf 1826959)) (node (lf 14698537163) (lf 122610311200836) (lf 14698537163) (lf 14698537163)) (node (lf 16846315699) (lf 9003074047650059616292) (lf 16846315699) (lf 16846315699)) (lf 3408255))) (node (node (node (lf 11208351879) (lf 1080971125167358006) (lf 11208351879) (lf 11208351879)) (node (lf 15906349197) (lf 1135026961187078234) (lf 15906349197) (lf 15906349197)) (node (lf 9224371956933029675162) (lf 6789167505832317108232) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105591) (lf 1062950674377605176) (lf 2105591) (lf 2105591))) (node (node (lf 9346855575561) (lf 8855139796094808195088) (lf 9346855575561) (lf 9346855575561)) (node (lf 1098979476094877844) (lf 1004396185324437524) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 15906709733) (lf 1062926485121695756) (lf 15906709733) (lf 15906709733)) (lf 3309861)) (node (node (lf 6107144219) (lf 981884780365135896) (lf 6107144219) (lf 6107144219)) (node (lf 516151) (lf 1004411579963850794) (lf 516151) (lf 516151)) (node (lf 1941733) (lf 9003056024455457079316) (lf 1941733) (lf 1941733)) (lf 3539291)) (node (node (lf 105563922071696) (lf 9298023799943902789678) (lf 105563922071696) (lf 105563922071696)) (node (lf 1695823) (lf 1099000917913403462) (lf 1695823) (lf 1695823)) (node (lf 2023543) (lf 909818389563260966) (lf 2023543) (lf 2023543)) (lf 864780748316999696)))) (node (node (node (node (lf 286727) (lf 10939449368) (lf 286727) (lf 286727)) (node (lf 1035927981531652258) (lf 8855301948771138011194) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1513262256791076880) (lf 1044957723190165586) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 8389615731) (lf 1062942977796112426) (lf 8389615731) (lf 8389615731))) (node (node (lf 5033385995) (lf 113262784675918) (lf 5033385995) (lf 5033385995)) (node (lf 385041) (lf 1004396184519131144) (lf 385041) (lf 385041)) (node (lf 778331) (lf 7453331357280361742344) (lf 778331) (lf 778331)) (node (lf 8658034785) (lf 8707854098070271393852) (lf 8658034785) (lf 8658034785))) (node (node (lf 3422740499) (lf 7600896307069098344464) (lf 3422740499) (lf 3422740499)) (node (lf 35737953558553) (lf 860278799299035172) (lf 35737953558553) (lf 35737953558553)) (node (lf 15503777959) (lf 765693305882492948) (lf 15503777959) (lf 15503777959)) (lf 3522875)) (node (node (lf 85835946946058649289785356) (lf 138546787385368) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1663171) (lf 101161445752888) (lf 1663171) (lf 1663171)) (node (lf 62129722695761) (lf 828752496758816804) (lf 62129722695761) (lf 62129722695761)) (lf 3309933))) (node (node (node (lf 1409359877) (lf 1080971123422527516) (lf 1409359877) (lf 1409359877)) (node (lf 860197) (lf 1135012667535835200) (lf 860197) (lf 860197)) (node (lf 2007251) (lf 8117197971152999383048) (lf 2007251) (lf 2007251)) (node (lf 68727732019293) (lf 97861904138290) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1206980094170578948) (lf 131948912312355) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 16308953267) (lf 1044957718224109576) (lf 16308953267) (lf 16308953267)) (node (lf 106994141370981130044981282) (lf 8560280116893024223240) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211529) (lf 1062977062656868420) (lf 3211529) (lf 3211529))) (node (node (lf 1243008891726479364) (lf 9298086833846011674640) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 102816351084699) (lf 1044957720103157796) (lf 102816351084699) (lf 102816351084699)) (node (lf 7181262891) (lf 7453313349478921994260) (lf 7181262891) (lf 7181262891)) (lf 3211591)) (node (node (lf 1319067) (lf 8043645193033766928412) (lf 1319067) (lf 1319067)) (node (lf 13893165191) (lf 1062972120223285308) (lf 13893165191) (lf 13893165191)) (node (lf 7852679219) (lf 1062939679261229092) (lf 7852679219) (lf 7852679219)) (lf 3506553))) (node (node (node (lf 1105927) (lf 1080959579020197934) (lf 1105927) (lf 1105927)) (node (lf 15772115115) (lf 1135020364117311566) (lf 15772115115) (lf 15772115115)) (node (lf 51133398278171) (lf 7305649318299359805448) (lf 51133398278171) (lf 51133398278171)) (node (lf 139104664527037) (lf 8117414170323392626744) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 5301985295) (lf 79171279847440) (lf 5301985295) (lf 5301985295)) (node (lf 12685090981) (lf 909804096918732812) (lf 12685090981) (lf 12685090981)) (node (lf 8929278100447367282850) (lf 801717704049704972) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522841)) (node (node (lf 13745439023113) (lf 864776894657298456) (lf 13745439023113) (lf 13745439023113)) (node (lf 16980091067) (lf 1004413778718703654) (lf 16980091067) (lf 16980091067)) (node (lf 1639378441600868458) (lf 1098959680724041748) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3227987)) (node (node (lf 2214830097) (lf 7084369475098456277038) (lf 2214830097) (lf 2214830097)) (node (lf 15772246155) (lf 129749620613188) (lf 15772246155) (lf 15772246155)) (node (lf 68727597867123) (lf 828753595465138214) (lf 68727597867123) (lf 68727597867123)) (lf 3539327))) (node (node (node (lf 7305658333200028598407) (lf 927848738104918074) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 129754989936780) (lf 131949449314400) (lf 129754989936780) (lf 129754989936780)) (node (lf 68725987057755) (lf 9002776794681489833992) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056439) (lf 8707908139066776682552) (lf 2056439) (lf 2056439))) (node (node (lf 18143082815497) (lf 6862972500923845558288) (lf 18143082815497) (lf 18143082815497)) (node (lf 31339772796967) (lf 846758100181942292) (lf 31339772796967) (lf 31339772796967)) (node (lf 15906676901) (lf 6125057704176870785044) (lf 15906676901) (lf 15906676901)) (lf 3309867)) (node (node (lf 14698127515) (lf 1135007169977434136) (lf 14698127515) (lf 14698127515)) (node (lf 1564855) (lf 1044957720505810986) (lf 1564855) (lf 1564855)) (node (lf 7584210991) (lf 747687702660694052) (lf 7584210991) (lf 7584210991)) (lf 3375457)) (node (node (lf 417827) (lf 1080959575597514798) (lf 417827) (lf 417827)) (node (lf 44535523106831) (lf 1044946171204460618) (lf 44535523106831) (lf 44535523106831)) (node (lf 7986896951) (lf 1098969576328790054) (lf 7986896951) (lf 7986896951)) (lf 927848735286345744)))) (node (node (node (node (lf 1138821) (lf 131954482479128) (lf 1138821) (lf 1138821)) (node (lf 319525) (lf 1080966172667281466) (lf 319525) (lf 319525)) (node (lf 1728595) (lf 1044957723861254236) (lf 1728595) (lf 1728595)) (node (lf 16980599027) (lf 9003074050948594499626) (lf 16980599027) (lf 16980599027))) (node (node (lf 11476770955) (lf 113262784872526) (lf 11476770955) (lf 11476770955)) (node (lf 7583686673) (lf 846751503112175624) (lf 7583686673) (lf 7583686673)) (node (lf 1827023) (lf 8560136001704948105224) (lf 1827023) (lf 1827023)) (node (lf 8657838145) (lf 9003074060844199149628) (lf 8657838145) (lf 8657838145))) (node (node (lf 10403094675) (lf 837748703581650960) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136281) (lf 1004403882979688484) (lf 66524279136281) (lf 66524279136281)) (node (lf 8121032807) (lf 6936777493816350752788) (lf 8121032807) (lf 8121032807)) (lf 3408193)) (node (node (lf 86322065875085) (lf 6862972507520915324956) (lf 86322065875085) (lf 86322065875085)) (node (lf 1459221259480481796) (lf 1044957721445335096) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7584161873) (lf 8707691955289546227748) (lf 7584161873) (lf 7584161873)) (lf 3441009))) (node (node (node (lf 2483134469) (lf 878301994572759086) (lf 2483134469) (lf 2483134469)) (node (lf 466953) (lf 1080969471202164800) (lf 466953) (lf 466953)) (node (lf 2007261) (lf 6789068426640514777096) (lf 2007261) (lf 2007261)) (node (lf 70926889492573) (lf 990889780731052082) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1155211) (lf 138551552344160) (lf 1155211) (lf 1155211)) (node (lf 133602945163411) (lf 1004384090159480844) (lf 133602945163411) (lf 133602945163411)) (node (lf 1876163) (lf 9003074032256896827400) (lf 1876163) (lf 1876163)) (node (lf 3293453) (lf 9003056054142271029322) (lf 3293453) (lf 3293453))) (node (node (lf 10537312389) (lf 981863890047156240) (lf 10537312389) (lf 10537312389)) (node (lf 9224227824150619963546) (lf 1099000915631702052) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15906726059) (lf 846758098370002964) (lf 15906726059) (lf 15906726059)) (lf 3195211)) (node (node (lf 1826977) (lf 927827291588378652) (lf 1826977) (lf 1826977)) (node (lf 15637995657) (lf 111057050353732) (lf 15637995657) (lf 15637995657)) (node (lf 7718199347) (lf 1044925280483409956) (lf 7718199347) (lf 7718199347)) (lf 3375485))) (node (node (node (lf 2617368583) (lf 1135002774548742190) (lf 2617368583) (lf 2617368583)) (node (lf 11476967565) (lf 1080983764853276758) (lf 11476967565) (lf 11476967565)) (node (lf 121510733439179) (lf 8560027915313891016712) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445872513899808129212) (lf 101160439021624) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 13892722831) (lf 6420169578360718196752) (lf 13892722831) (lf 13892722831)) (node (lf 16443187365) (lf 1044912086343999500) (lf 16443187365) (lf 16443187365)) (node (lf 7047258181) (lf 846753700323491852) (lf 7047258181) (lf 7047258181)) (lf 3490077)) (node (node (lf 84626873552489231146975240) (lf 1080949679992307736) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12953559197) (lf 1044957720237375526) (lf 12953559197) (lf 12953559197)) (node (lf 16175177963) (lf 8117477200926966628372) (lf 16175177963) (lf 16175177963)) (lf 3359063)) (node (node (lf 4362346521) (lf 837765194645454894) (lf 4362346521) (lf 4362346521)) (node (lf 14832722061) (lf 1004413780866187334) (lf 14832722061) (lf 14832722061)) (node (lf 1675405039932162148) (lf 846767993974652966) (lf 1675405039932162148) (lf 1675405039932162148)) (lf 13087014947))) (node (node (node (lf 9739988966106397196292) (lf 1080971125435793466) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3154468903) (lf 122606552866852) (lf 3154468903) (lf 3154468903)) (node (lf 1567320846489067610) (lf 8560090965708674318344) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 2023663) (lf 1044938474622844988) (lf 2023663) (lf 2023663))) (node (node (lf 5435957257) (lf 8043564121643404345360) (lf 5435957257) (lf 5435957257)) (node (lf 101717107859607) (lf 1004411578487455764) (lf 101717107859607) (lf 101717107859607)) (node (lf 7986815079) (lf 8117306064141126238228) (lf 7986815079) (lf 7986815079)) (lf 3227955)) (node (node (lf 14698373275) (lf 105559559241752) (lf 14698373275) (lf 14698373275)) (node (lf 96718788228421268288241696) (lf 1004406082942500914) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16175194347) (lf 8560036937906308562980) (lf 16175194347) (lf 16175194347)) (lf 3490145)) (node (node (lf 1466531) (lf 7084387493895012302902) (lf 1466531) (lf 1466531)) (node (lf 61028197523471) (lf 115455096930384) (lf 61028197523471) (lf 61028197523471)) (node (lf 16577880247) (lf 8707908129171172032550) (lf 16577880247) (lf 16577880247)) (lf 107212048171024)))) (node (node (node (node (lf 1138823) (lf 878297595318222876) (lf 1138823) (lf 1138823)) (node (lf 466983) (lf 1135009369001230394) (lf 466983) (lf 466983)) (node (lf 12470404365078690807826) (lf 1062977070374420584) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16846315739) (lf 846774591044419634) (lf 16846315739) (lf 16846315739))) (node (node (lf 11476885643) (lf 13087014998) (lf 11476885643) (lf 11476885643)) (node (lf 7583834129) (lf 1004411577682149384) (lf 7583834129) (lf 7583834129)) (node (lf 106390194929471084095471648) (lf 945830694041976840) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 141304157569216) (lf 115454224498756) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 14161436819) (lf 864770299735310352) (lf 14161436819) (lf 14161436819)) (node (lf 8120639513) (lf 1004411579561197604) (lf 8120639513) (lf 8120639513)) (node (lf 16175145189) (lf 801722102901522452) (lf 16175145189) (lf 16175145189)) (lf 3547567)) (node (node (lf 8117414157133615939732) (lf 9297942725255005323292) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 56630687948871) (lf 1004411581171810364) (lf 56630687948871) (lf 56630687948871)) (node (lf 1153054011731837160) (lf 8560136017098110894116) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3228021))) (node (node (node (lf 4630814725) (lf 864786796906020910) (lf 4630814725) (lf 4630814725)) (node (lf 1400875) (lf 9298239982621621616704) (lf 1400875) (lf 1400875)) (node (lf 65426781003847) (lf 8117233999950018412552) (lf 65426781003847) (lf 65426781003847)) (node (lf 68726792364093) (lf 8707908135768241799218) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1155205) (lf 702640708586242064) (lf 1155205) (lf 1155205)) (node (lf 12416606357) (lf 1004393985764278284) (lf 12416606357) (lf 12416606357)) (node (lf 1892547) (lf 666609715228344332) (lf 1892547) (lf 1892547)) (node (lf 3195157) (lf 1062977062656868432) (lf 3195157) (lf 3195157))) (node (node (lf 1677910035) (lf 1080943082923098128) (lf 1677910035) (lf 1677910035)) (node (lf 68723570860061) (lf 1004400584578973734) (lf 68723570860061) (lf 68723570860061)) (node (lf 16846250155) (lf 7748479269057321205780) (lf 16846250155) (lf 16846250155)) (lf 3490127)) (node (node (lf 1826971) (lf 8855419025868775440412) (lf 1826971) (lf 1826971)) (node (lf 12175328519692063694914) (lf 14965932100) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16443662515) (lf 8707854084876131860516) (lf 16443662515) (lf 16443662515)) (lf 3506557))) (node (node (node (lf 9597689991) (lf 927848737836482614) (lf 9597689991) (lf 9597689991)) (node (lf 15906201741) (lf 138546787385430) (lf 15906201741) (lf 15906201741)) (node (lf 138003407855819) (lf 747672309497905160) (lf 138003407855819) (lf 138003407855819)) (node (lf 1007735) (lf 8117459206319666413624) (lf 1007735) (lf 1007735))) (node (node (lf 13892706439) (lf 7600761199080276983824) (lf 13892706439) (lf 13892706439)) (node (lf 16443023509) (lf 1099000914021089292) (lf 16443023509) (lf 16443023509)) (node (lf 7315693605) (lf 8117414146134136815628) (lf 7315693605) (lf 7315693605)) (lf 3440927)) (node (node (lf 10330428900450345598984) (lf 95663954444312) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 2072765) (lf 1099000915765919782) (lf 2072765) (lf 2072765)) (node (lf 16980517101) (lf 1098959680724140052) (lf 16980517101) (lf 16980517101)) (lf 3359067)) (node (node (lf 6510092321) (lf 864786791738638382) (lf 6510092321) (lf 6510092321)) (node (lf 14765605004) (lf 1004423676470984774) (lf 14765605004) (lf 14765605004)) (node (lf 16980549861) (lf 91264834371622) (lf 16980549861) (lf 16980549861)) (lf 783715955024183312))) (node (node (node (lf 1138699) (lf 107215269314624) (lf 1138699) (lf 1138699)) (node (lf 131403384971431) (lf 14965932095) (lf 131403384971431) (lf 131403384971431)) (node (lf 16980353243) (lf 828737102790721544) (lf 16980353243) (lf 16980353243)) (node (lf 1827007) (lf 8117459208518689669180) (lf 1827007) (lf 1827007))) (node (node (lf 720655664502898824) (lf 9297942718657935556624) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 135801968320663) (lf 1004418175557320724) (lf 135801968320663) (lf 135801968320663)) (node (lf 7986798663) (lf 6789149498030877360148) (lf 7986798663) (lf 7986798663)) (lf 3359031)) (node (node (lf 33537051025429) (lf 113256140750872) (lf 33537051025429) (lf 33537051025429)) (node (lf 1153027620231151776) (lf 1004418177570586674) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16040943823) (lf 765702101975515172) (lf 16040943823) (lf 16040943823)) (lf 3309923)) (node (node (lf 1876133) (lf 864791192066850870) (lf 1876133) (lf 1876133)) (node (lf 1071978770998050958) (lf 127550328922192) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 70926621122665) (lf 6936804527508742930474) (lf 70926621122665) (lf 70926621122665)) (lf 1135014318145765392))))) (node (node (node (node (node (lf 548869) (lf 107214866432024) (lf 548869) (lf 548869)) (node (lf 127005338427527) (lf 1135007169977974838) (lf 127005338427527) (lf 127005338427527)) (node (lf 62127843434513) (lf 134155384815696) (lf 62127843434513) (lf 62127843434513)) (node (lf 13872528070710259417144) (lf 909820588183814186) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 2885804043) (lf 107215269593152) (lf 2885804043) (lf 2885804043)) (node (lf 1071961176664227982) (lf 738665112055087112) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16980353181) (lf 8707691939896383438856) (lf 16980353181) (lf 16980353181)) (node (lf 8658067553) (lf 1098981670956695612) (lf 8658067553) (lf 8658067553))) (node (node (lf 1204243) (lf 8855256889685120040976) (lf 1204243) (lf 1204243)) (node (lf 9076653868811560468630) (lf 1062930883168428052) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15638257831) (lf 6789167512429386874900) (lf 15638257831) (lf 15638257831)) (lf 3391803)) (node (node (lf 51129237020685) (lf 1135026961187029016) (lf 51129237020685) (lf 51129237020685)) (node (lf 614467) (lf 122607895085112) (lf 614467) (lf 614467)) (node (lf 1974385) (lf 9002812838871671652388) (lf 1974385) (lf 1974385)) (lf 3195245))) (node (node (node (lf 7158066364012550996100) (lf 107212853395484) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046750217) (lf 9298086860234290741312) (lf 7046750217) (lf 7046750217)) (node (lf 16309182611) (lf 6789032397843495747592) (lf 16309182611) (lf 16309182611)) (node (lf 9298289549712696230074) (lf 8707709977384637136946) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 9887580933094851559428) (lf 1080983770423492698) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11289920815357025861650) (lf 1004418174752014344) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 942183) (lf 990866690986868744) (lf 942183) (lf 942183)) (node (lf 3285391) (lf 1044956066809086020) (lf 3285391) (lf 3285391))) (node (node (lf 10182728842672787832836) (lf 927820694518611984) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 67624059232307) (lf 1004418176631062564) (lf 67624059232307) (lf 67624059232307)) (node (lf 7315742795) (lf 6936804515414115024916) (lf 7315742795) (lf 7315742795)) (lf 3293509)) (node (node (lf 221199) (lf 8855274910680699322396) (lf 221199) (lf 221199)) (node (lf 12027736546106338197510) (lf 990895278289051708) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 140753663525096) (lf 90165322743844) (lf 140753663525096) (lf 140753663525096)) (lf 3375481))) (node (node (node (lf 11074117765) (lf 981891932828155950) (lf 11074117765) (lf 11074117765)) (node (lf 11745452171) (lf 8855419053356566134862) (lf 11745452171) (lf 11745452171)) (node (lf 1794139) (lf 6789140484234552836104) (lf 1794139) (lf 1794139)) (node (lf 114852675792886373586534460) (lf 7453331383668640809016) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 5301739535) (lf 927820693310210064) (lf 5301739535) (lf 5301739535)) (node (lf 12013838485) (lf 1004406080392364044) (lf 12013838485) (lf 12013838485)) (node (lf 1990851) (lf 8560027917512914272268) (lf 1990851) (lf 1990851)) (node (lf 3408153) (lf 9003074085033454960744) (lf 3408153) (lf 3408153))) (node (node (lf 12282159251) (lf 1134986279257047056) (lf 12282159251) (lf 12282159251)) (node (lf 12953559227) (lf 105014501081126) (lf 12953559227) (lf 12953559227)) (node (lf 13429788193594314408036) (lf 990873288056537108) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3293521)) (node (node (lf 8191210140627507527822) (lf 1080949680529866780) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15772278987) (lf 127550328700991) (lf 15772278987) (lf 15772278987)) (node (lf 16309182643) (lf 6789167522324991524902) (lf 16309182643) (lf 16309182643)) (lf 3441023))) (node (node (node (lf 13355835527) (lf 107214598504502) (lf 13355835527) (lf 13355835527)) (node (lf 103365502861452) (lf 1080983765390327898) (lf 103365502861452) (lf 103365502861452)) (node (lf 9224371956933029609626) (lf 765686708812726280) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105583) (lf 1098979471933440056) (lf 2105583) (lf 2105583))) (node (node (lf 1140973581) (lf 702640714760290320) (lf 1140973581) (lf 1140973581)) (node (lf 1098981675118133396) (lf 1004400583371014164) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 16443580645) (lf 990868890010124300) (lf 16443580645) (lf 16443580645)) (lf 3326245)) (node (node (lf 6107389979) (lf 100062001020952) (lf 6107389979) (lf 6107389979)) (node (lf 516143) (lf 1004413778987139114) (lf 516143) (lf 516143)) (node (lf 2072813) (lf 9003074038853966594068) (lf 2072813) (lf 2072813)) (lf 3244381)) (node (node (lf 303139) (lf 8855364992568851546158) (lf 303139) (lf 303139)) (node (lf 44535523139655) (lf 111057050402890) (lf 44535523139655) (lf 44535523139655)) (node (lf 8121147507) (lf 8560199068592405823526) (lf 8121147507) (lf 8121147507)) (lf 878307490117713936)))) (node (node (node (node (lf 155659) (lf 13086933016) (lf 155659) (lf 155659)) (node (lf 1035923583015338118) (lf 9298023806540972556346) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1513271052884099088) (lf 1062964968028889170) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 8389615707) (lf 990885382684540970) (lf 8389615707) (lf 8389615707))) (node (node (lf 5033517067) (lf 1080977167783411747) (lf 5033517067) (lf 5033517067)) (node (lf 925743) (lf 1004400582565707784) (lf 925743) (lf 925743)) (node (lf 778327) (lf 846751502105542664) (lf 778327) (lf 778327)) (node (lf 8658034753) (lf 9003002003250161090620) (lf 8658034753) (lf 8658034753))) (node (node (lf 3422773267) (lf 837748701299949584) (lf 3422773267) (lf 3422773267)) (node (lf 66524816023607) (lf 1004393987374891044) (lf 66524816023607) (lf 66524816023607)) (node (lf 9076870068535266164902) (lf 8117333085738890510356) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3244349)) (node (node (lf 85837127537679366701088780) (lf 131949449314328) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1728707) (lf 122607895183416) (lf 1728707) (lf 1728707)) (node (lf 7584194665) (lf 7748461263454904713252) (lf 7584194665) (lf 7584194665)) (lf 3342701))) (node (node (node (lf 2483101701) (lf 107212853674012) (lf 2483101701) (lf 2483101701)) (node (lf 3825508361) (lf 981890278326222912) (lf 3825508361) (lf 3825508361)) (node (lf 1728661) (lf 8707493781512778776584) (lf 1728661) (lf 1728661)) (node (lf 68727732019261) (lf 1044932977064706098) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1206980094371930116) (lf 131952334995552) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 12550824083) (lf 1062924286098661384) (lf 12550824083) (lf 12550824083)) (node (lf 1892581) (lf 8707854069482969071624) (lf 1892581) (lf 1892581)) (node (lf 3326217) (lf 1099005860212703300) (lf 3326217) (lf 3326217))) (node (node (lf 1243008891927830532) (lf 79171280355344) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 7010609527555859234970) (lf 1062939679261450276) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16040960235) (lf 828743700665794580) (lf 16040960235) (lf 16040960235)) (lf 3227975)) (node (node (lf 1319063) (lf 864776896805077020) (lf 1319063) (lf 1319063)) (node (lf 1035941177349128326) (lf 1099000917242314812) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7986896979) (lf 1098968476817063972) (lf 7986896979) (lf 7986896979)) (lf 3539321))) (node (node (node (lf 1006706695) (lf 1080971124630487086) (lf 1006706695) (lf 1006706695)) (node (lf 15771984011) (lf 1080977168320561230) (lf 15771984011) (lf 15771984011)) (node (lf 67626072694859) (lf 7453223270889304653832) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445872513900345131228) (lf 8560136028093227171896) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 9731956875) (lf 1080943082922508304) (lf 9731956875) (lf 9731956875)) (node (lf 12685090965) (lf 76972189941772) (lf 12685090965) (lf 12685090965)) (node (lf 1876069) (lf 8707664920497642422284) (lf 1876069) (lf 1876069)) (lf 3375389)) (node (node (lf 31337759301653) (lf 927827290380009496) (lf 31337759301653) (lf 31337759301653)) (node (lf 1581245) (lf 122606687223846) (lf 1581245) (lf 1581245)) (node (lf 1639378441399517284) (lf 8117459186528457113620) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3277139)) (node (node (lf 4362346525) (lf 8855256906177794457646) (lf 4362346525) (lf 4362346525)) (node (lf 129207314800843) (lf 129757338239044) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727597867109) (lf 828753596270444582) (lf 68727597867109) (lf 68727597867109)) (lf 107214061027363))) (node (node (node (lf 1122313) (lf 107214866661434) (lf 1122313) (lf 1122313)) (node (lf 1062952877562298508) (lf 1135039055815114848) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 53332555816989) (lf 6789203534629336137736) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056431) (lf 9003074058645175894072) (lf 2056431) (lf 2056431))) (node (node (lf 1140957193) (lf 7084333429808762830864) (lf 1140957193) (lf 1140957193)) (node (lf 93696104730989123407855638) (lf 1004406080929234964) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1099008067021611172) (lf 6789140490831622602772) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3326251)) (node (node (lf 12550627475) (lf 864793387331960856) (lf 12550627475) (lf 12550627475)) (node (lf 1564847) (lf 1098971775352168490) (lf 1564847) (lf 1564847)) (node (lf 7449927727) (lf 7453232293481722200100) (lf 7449927727) (lf 7449927727)) (lf 3408225)) (node (node (lf 1351843) (lf 1135002771931267118) (lf 1351843) (lf 1351843)) (node (lf 61028197556295) (lf 1044957722653294666) (lf 61028197556295) (lf 61028197556295)) (node (lf 7986798679) (lf 8560280133385698639910) (lf 7986798679) (lf 7986798679)) (lf 107212048089104)))) (node (node (node (node (lf 1204357) (lf 13087211544) (lf 1204357) (lf 1204357)) (node (lf 3825524773) (lf 1135009369001033786) (lf 3825524773) (lf 3825524773)) (node (lf 63228026216531) (lf 1062972122370768988) (lf 63228026216531) (lf 63228026216531)) (node (lf 16980599019) (lf 6936804531906789441586) (lf 16980599019) (lf 16980599019))) (node (node (lf 13624254603) (lf 1135020368882270286) (lf 13624254603) (lf 13624254603)) (node (lf 532497) (lf 1004406080123928584) (lf 532497) (lf 532497)) (node (lf 70925010313297) (lf 8707709954294892953608) (lf 70925010313297) (lf 70925010313297)) (node (lf 17249050865) (lf 1044946171204288580) (lf 17249050865) (lf 17249050865))) (node (node (lf 12013707411) (lf 9297996761853464100880) (lf 12013707411) (lf 12013707411)) (node (lf 4362543129) (lf 1004406082002976804) (lf 4362543129) (lf 4362543129)) (node (lf 8121098345) (lf 801722102096216084) (lf 8121098345) (lf 8121098345)) (lf 3440961)) (node (node (lf 88521223348365) (lf 7084333436405832597532) (lf 88521223348365) (lf 88521223348365)) (node (lf 1459221259480481796) (lf 1062972119954849848) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 111225898279995991999184976) (lf 846766894463025188) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3457393))) (node (node (node (lf 4630618117) (lf 837765199141748782) (lf 4630618117) (lf 4630618117)) (node (lf 860217) (lf 105561170116672) (lf 860217) (lf 860217)) (node (lf 1810581) (lf 6936642379230459625480) (lf 1810581) (lf 1810581)) (node (lf 68727329366109) (lf 1098976173398556722) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537279629) (lf 131954482544752) (lf 10537279629) (lf 10537279629)) (node (lf 8929061901273685835922) (lf 738667311078342668) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1876131) (lf 6567707499954620760076) (lf 1876131) (lf 1876131)) (node (lf 3326221) (lf 9003074068540780544074) (lf 3326221) (lf 3326221))) (node (node (lf 1286293) (lf 8855419019271705673744) (lf 1286293) (lf 1286293)) (node (lf 1548349) (lf 860280998456541222) (lf 1548349) (lf 1548349)) (node (lf 16040943819) (lf 7305757411287486660628) (lf 16040943819) (lf 16040943819)) (lf 3244363)) (node (node (lf 1269911) (lf 8855364982673246896156) (lf 1269911) (lf 1269911)) (node (lf 1908873) (lf 122609103093828) (lf 1908873) (lf 1908873)) (node (lf 16577896691) (lf 1062939679261327396) (lf 16577896691) (lf 16577896691)) (lf 3391869))) (node (node (node (lf 4764852231) (lf 1135014320159031342) (lf 4764852231) (lf 4764852231)) (node (lf 15906201765) (lf 1135026961187029078) (lf 15906201765) (lf 15906201765)) (node (lf 138003542139091) (lf 8707601867903835865096) (lf 138003542139091) (lf 138003542139091)) (node (lf 9335178535360133824700) (lf 945857082321043512) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11745222795) (lf 6715317483540607893520) (lf 11745222795) (lf 11745222795)) (node (lf 16443187349) (lf 1044957718492545036) (lf 16443187349) (lf 16443187349)) (node (lf 7047258149) (lf 7305757406889440149516) (lf 7047258149) (lf 7047258149)) (lf 3522845)) (node (node (lf 10330320810210796666888) (lf 85769960259608) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 16980123837) (lf 1062954526560845862) (lf 16980123837) (lf 16980123837)) (node (lf 16980484331) (lf 990873288056635412) (lf 16980484331) (lf 16980484331)) (lf 3424599)) (node (node (lf 6509830169) (lf 8855274920576303972398) (lf 6509830169) (lf 6509830169)) (node (lf 15906463885) (lf 108858027147334) (lf 15906463885) (lf 15906463885)) (node (lf 1675407238955417700) (lf 846767994779959334) (lf 1675407238955417700) (lf 1675407238955417700)) (lf 13087211555))) (node (node (node (lf 9731907719) (lf 107214866939962) (lf 9731907719) (lf 9731907719)) (node (lf 7449468971) (lf 122606687084582) (lf 7449468971) (lf 7449468971)) (node (lf 1567305453124927516) (lf 8707664918298619166728) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 2023647) (lf 1062952873400762428) (lf 2023647) (lf 2023647))) (node (node (lf 5436088337) (lf 783705506442493968) (lf 5436088337) (lf 5436088337)) (node (lf 135802102669479) (lf 1004413777510744084) (lf 135802102669479) (lf 135802102669479)) (node (lf 7047274567) (lf 8560027921910960783380) (lf 7047274567) (lf 7047274567)) (lf 3277107)) (node (node (lf 8043618171440365453450) (lf 1080969471201902616) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 869299194305118368) (lf 122607492431922) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16175194343) (lf 8707610890496253411364) (lf 16175194343) (lf 16175194343)) (lf 3514795)) (node (node (lf 1351717) (lf 8855274924974350483510) (lf 1351717) (lf 1351717)) (node (lf 100949364644900102929465358) (lf 122609640030288) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577781943) (lf 9003074048749571244070) (lf 16577781943) (lf 16577781943)) (lf 1080953530431176720)))) (node (node (node (node (lf 1204359) (lf 878301993364799516) (lf 1204359) (lf 1204359)) (node (lf 319497) (lf 927847082126590016) (lf 319497) (lf 319497)) (node (lf 12470512451469747699730) (lf 1099005867393450088) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16846315707) (lf 846774591849726002) (lf 16846315707) (lf 16846315707))) (node (node (lf 13624369291) (lf 131954482479190) (lf 13624369291) (lf 13624369291)) (node (lf 1369155863667130384) (lf 1004413776705437704) (lf 1369155863667130384) (lf 1369155863667130384)) (node (lf 12987084341976450596896) (lf 990866690986770440) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3162371) (lf 120952453726276) (lf 3162371) (lf 3162371))) (node (node (lf 7748434236364146507923) (lf 8855301925681393827856) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526455) (lf 909817291058266148) (lf 12953526455) (lf 12953526455)) (node (lf 131957033582820) (lf 8117369114535909539860) (lf 131957033582820) (lf 131957033582820)) (lf 3178821)) (node (node (lf 8117414157133615939724) (lf 819740902141902876) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 47834057990151) (lf 1004413780195098684) (lf 47834057990151) (lf 47834057990151)) (node (lf 1153054011731837160) (lf 8707709969688055742500) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3277173))) (node (node (node (lf 9463472261) (lf 864786790463569966) (lf 9463472261) (lf 9463472261)) (node (lf 32438747488267) (lf 1135012667536113728) (lf 32438747488267) (lf 32438747488267)) (node (lf 47834326425623) (lf 8707529810309797806088) (lf 47834326425623) (lf 47834326425623)) (node (lf 114852675792889672658419804) (lf 9003056040948131495986) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1286285) (lf 783705503086870544) (lf 1286285) (lf 1286285)) (node (lf 16443187379) (lf 1004396184787566604) (lf 16443187379) (lf 16443187379)) (node (lf 1892515) (lf 666609716033650700) (lf 1892515) (lf 1892515)) (node (lf 3277077) (lf 1099005860212703312) (lf 3277077) (lf 3277077))) (node (node (lf 1677910023) (lf 79172891050000) (lf 1677910023) (lf 1677910023)) (node (lf 68723839311901) (lf 860288695038050342) (lf 68723839311901) (lf 68723839311901)) (node (lf 15772246187) (lf 8117414150532183326740) (lf 15772246187) (lf 15772246187)) (lf 3178833)) (node (node (lf 1237135) (lf 981870488727535644) (lf 1237135) (lf 1237135)) (node (lf 12175256455500754599946) (lf 115455096930372) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577880275) (lf 9003001990056021557284) (lf 16577880275) (lf 16577880275)) (lf 3539325))) (node (node (node (lf 10134560903) (lf 107214598225974) (lf 10134560903) (lf 10134560903)) (node (lf 12684927117) (lf 131949449314390) (lf 12684927117) (lf 12684927117)) (node (lf 120410684874907) (lf 8117315064743311228936) (lf 120410684874907) (lf 120410684874907)) (node (lf 974959) (lf 8117477220718175928376) (lf 974959) (lf 974959))) (node (node (lf 13892968591) (lf 702640712478588944) (lf 13892968591) (lf 13892968591)) (node (lf 846777896962130068) (lf 1004392886789505044) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 7852564549) (lf 9002857861673805905932) (lf 7852564549) (lf 7852564549)) (lf 3490079)) (node (node (lf 10330428900450345582600) (lf 1080959575597105176) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 16980091037) (lf 1004403883382341674) (lf 16980091037) (lf 16980091037)) (node (lf 16980517101) (lf 8117513229723985657876) (lf 16980517101) (lf 16980517101)) (lf 3391835)) (node (node (lf 10805813393) (lf 864786792409727022) (lf 10805813393) (lf 10805813393)) (node (lf 15839346828) (lf 1044957722384859206) (lf 15839346828) (lf 15839346828)) (node (lf 16980549861) (lf 1044926379994939430) (lf 16980549861) (lf 16980549861)) (lf 878297594512916496))) (node (node (node (lf 1006739467) (lf 981891934036115520) (lf 1006739467) (lf 1006739467)) (node (lf 131403384971407) (lf 127558314950719) (lf 131403384971407) (lf 131403384971407)) (node (lf 16980353243) (lf 7453313342881852227592) (lf 16980353243) (lf 16980353243)) (node (lf 9445859000902036996286) (lf 8117477222917199183932) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 79724123619464) (lf 7084369458605781860368) (lf 79724123619464) (lf 79724123619464)) (node (lf 7010591510958326464662) (lf 990873288056496148) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6912794663) (lf 6936723450620822208532) (lf 6912794663) (lf 6912794663)) (lf 3424567)) (node (node (lf 51129237069845) (lf 1080977167783411736) (lf 51129237069845) (lf 51129237069845)) (node (lf 1153027620231119008) (lf 1044957721042681906) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040943791) (lf 8117333094534983532580) (lf 16040943791) (lf 16040943791)) (lf 3342691)) (node (node (lf 1368103) (lf 9298023804341949300790) (lf 1368103) (lf 1368103)) (node (lf 1071978770998018190) (lf 127558314950736) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 66528306077753) (lf 828755795293700138) (lf 66528306077753) (lf 66528306077753)) (lf 107212852920344))))) (node (node (node (node (node (lf 90119) (lf 107215269134360) (lf 90119) (lf 90119)) (node (lf 127005875298439) (lf 7600923351756606799930) (lf 127005875298439) (lf 127005875298439)) (node (lf 62128917192721) (lf 1004423677276291154) (lf 62128917192721) (lf 62128917192721)) (node (lf 13872528070710125199416) (lf 93463857627178) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 5033287691) (lf 1135014321366990912) (lf 5033287691) (lf 5033287691)) (node (lf 8781505959233624260750) (lf 1004392885984198664) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1826911) (lf 9002839845076273135624) (lf 1826911) (lf 1826911)) (node (lf 8658067521) (lf 8117513251714218213436) (lf 8658067521) (lf 8658067521))) (node (node (lf 3422724115) (lf 819734305072136208) (lf 3422724115) (lf 3422724115)) (node (lf 1515577) (lf 1062972117538930708) (lf 1515577) (lf 1515577)) (node (lf 16040911015) (lf 6936741465019331723284) (lf 16040911015) (lf 16040911015)) (lf 3440955)) (node (node (lf 51131384569877) (lf 131948912312344) (lf 51131384569877) (lf 51131384569877)) (node (lf 680003) (lf 1004411580903374904) (lf 680003) (lf 680003)) (node (lf 62129856946281) (lf 6936804524210208047140) (lf 62129856946281) (lf 62129856946281)) (lf 3244397))) (node (node (node (lf 1089541) (lf 981891931620196380) (lf 1089541) (lf 1089541)) (node (lf 466981) (lf 105559559422016) (lf 466981) (lf 466981)) (node (lf 1089990970752647314) (lf 6936606350433440595976) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2072701) (lf 9002857882564526833714) (lf 2072701) (lf 2072701))) (node (node (lf 1206973497100812292) (lf 119859854639194) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12550856883) (lf 990866691188293640) (lf 12550856883) (lf 12550856883)) (node (lf 942187) (lf 1062924286098538504) (lf 942187) (lf 942187)) (node (lf 3318163) (lf 1062970465587003460) (lf 3318163) (lf 3318163))) (node (node (lf 1243008891927830546) (lf 8855364976076177129488) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 94905178124558541550665754) (lf 1004423674189283364) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315742763) (lf 828743699860488212) (lf 7315742763) (lf 7315742763)) (lf 3342661)) (node (node (lf 188431) (lf 837755300651417628) (lf 188431) (lf 188431)) (node (lf 12027736550504384708614) (lf 1004423675799896124) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1990771) (lf 990882084149559332) (lf 1990771) (lf 1990771)) (lf 3424633))) (node (node (node (lf 11074183301) (lf 95668451147822) (lf 11074183301) (lf 11074183301)) (node (lf 15772016811) (lf 981897976518230094) (lf 15772016811) (lf 15772016811)) (node (lf 51133398278219) (lf 6936714436824497684488) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067245805) (lf 846777890384609336) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 5301723147) (lf 79170608758800) (lf 5301723147) (lf 5301723147)) (node (lf 16443138213) (lf 76972189843468) (lf 16443138213) (lf 16443138213)) (node (lf 1990819) (lf 8560036924712169029644) (lf 1990819) (lf 1990819)) (lf 3424537)) (node (node (lf 12282159239) (lf 819740897712504856) (lf 12282159239) (lf 12282159239)) (node (lf 139101174472891) (lf 122606687125542) (lf 139101174472891) (lf 139101174472891)) (node (lf 13429788193594314408036) (lf 1044916484390289428) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3342673)) (node (node (lf 1318945) (lf 9298239962830412316700) (lf 1318945) (lf 1318945)) (node (lf 13893197963) (lf 127550328922180) (lf 13893197963) (lf 13893197963)) (node (lf 9224480056519836713138) (lf 8707664934791293583398) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3473791))) (node (node (node (lf 11208417415) (lf 1135014320695902262) (lf 11208417415) (lf 11208417415)) (node (lf 129754989936804) (lf 9298239996915272777818) (lf 129754989936804) (lf 129754989936804)) (node (lf 9224371956382669815962) (lf 8117333079141820743688) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105567) (lf 8707854095871248138296) (lf 2105567) (lf 2105567))) (node (node (lf 1140973577) (lf 9297861653864642740240) (lf 1140973577) (lf 1140973577)) (node (lf 1098981675520786580) (lf 1004403881905946644) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 15638241445) (lf 8560280119092047478796) (lf 15638241445) (lf 15638241445)) (lf 3162411)) (node (node (lf 10537361555) (lf 1080963973643681816) (lf 10537361555) (lf 10537361555)) (node (lf 1581247) (lf 1004418177033715754) (lf 1581247) (lf 1581247)) (node (lf 1957999) (lf 6789149506826970382372) (lf 1957999) (lf 1957999)) (lf 3277149)) (node (node (lf 319523) (lf 1080959575597432878) (lf 319523) (lf 319523)) (node (lf 61028331806795) (lf 1004418179181199434) (lf 61028331806795) (lf 61028331806795)) (node (lf 8121147479) (lf 1044926379995037734) (lf 8121147479) (lf 8121147479)) (lf 927820693310300176)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119859854393368) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035927981061849222) (lf 8855364999165921312826) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12396716473473078771728) (lf 1062972121699680338) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 8389615675) (lf 9003001993354556440618) (lf 8389615675) (lf 8389615675))) (node (node (lf 9597722763) (lf 1080977171206242382) (lf 9597722763) (lf 9597722763)) (node (lf 4362461201) (lf 1004403881100640264) (lf 4362461201) (lf 4362461201)) (node (lf 778319) (lf 7748479262460251439112) (lf 778319) (lf 778319)) (node (lf 8657969249) (lf 8707908141265799938108) (lf 8657969249) (lf 8657969249))) (node (node (lf 5570453523) (lf 837748701971038224) (lf 5570453523) (lf 5570453523)) (node (lf 3825655833) (lf 1004396186398179364) (lf 3825655833) (lf 3825655833)) (node (lf 1908841) (lf 8707628896098669903892) (lf 1908841) (lf 1908841)) (lf 3350935)) (node (node (lf 85837127663781805736280084) (lf 1135039055815114776) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 178127595151426) (lf 1004418177973239864) (lf 178127595151426) (lf 178127595151426)) (node (lf 70926084186193) (lf 8117396144929766834212) (lf 70926084186193) (lf 70926084186193)) (lf 3211631))) (node (node (node (lf 4630585349) (lf 1135014318951071772) (lf 4630585349) (lf 4630585349)) (node (lf 7046897701) (lf 8855419045659984740416) (lf 7046897701) (lf 7046897701)) (node (lf 16443482323) (lf 9002641686692668473352) (lf 16443482323) (lf 16443482323)) (node (lf 70926889558125) (lf 1062947375842623538) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 9731940491) (lf 131954482479200) (lf 9731940491) (lf 9731940491)) (node (lf 16308986035) (lf 1062972116733624328) (lf 16308986035) (lf 16308986035)) (node (lf 1925349) (lf 8707908112678497615880) (lf 1925349) (lf 1925349)) (node (lf 3178765) (lf 1099008059235991620) (lf 3178765) (lf 3178765))) (node (node (lf 10537312403) (lf 1080943082923016208) (lf 10537312403) (lf 10537312403)) (node (lf 9224227824150620029098) (lf 1062972118612672548) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16846266603) (lf 8560117993903508357140) (lf 16846266603) (lf 16846266603)) (lf 3293511)) (node (node (lf 1319055) (lf 8855301932278463594524) (lf 1319055) (lf 1319055)) (node (lf 1908935) (lf 108858027065412) (lf 1908935) (lf 1908935)) (node (lf 8255332435) (lf 8560199067492894195748) (lf 8255332435) (lf 8255332435)) (lf 3187075))) (node (node (node (lf 2617319431) (lf 95668451344430) (lf 2617319431) (lf 2617319431)) (node (lf 8633913991695749628042) (lf 9298239990318203011150) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 104576584825608357357961242) (lf 738665111048454152) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445872513900345131196) (lf 8707709980683172020280) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 9731956871) (lf 79172890460176) (lf 9731956871) (lf 9731956871)) (node (lf 16443220153) (lf 1004418175020449804) (lf 16443220153) (lf 16443220153)) (node (lf 7315726437) (lf 9002812825677532119052) (lf 7315726437) (lf 7315726437)) (lf 3391773)) (node (node (lf 18143619751945) (lf 981870486713761816) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953559197) (lf 1004418176765280294) (lf 12953559197) (lf 12953559197)) (node (lf 1639378441600868452) (lf 8707754996888236507156) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3293523)) (node (node (lf 6509830173) (lf 7084387489496965791790) (lf 6509830173) (lf 6509830173)) (node (lf 8634058124478159274122) (lf 134148203995204) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13724936103172250681444) (lf 8560118003799113007142) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 107215269134371))) (node (node (node (lf 1677795333) (lf 981891933633462330) (lf 1677795333) (lf 1677795333)) (node (lf 129754989887628) (lf 138546787582048) (lf 129754989887628) (lf 129754989887628)) (node (lf 68725718605853) (lf 6936777487219280986120) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056415) (lf 103359462277180) (lf 2056415) (lf 2056415))) (node (node (lf 44531361882121) (lf 7600842263873569800208) (lf 44531361882121) (lf 44531361882121)) (node (lf 93696104730989123407757334) (lf 81370236354580) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1892455) (lf 6936714443421567451156) (lf 1892455) (lf 1892455)) (lf 3326257)) (node (node (lf 14698111123) (lf 102261024309272) (lf 14698111123) (lf 14698111123)) (node (lf 1581121) (lf 1099000916034355242) (lf 1581121) (lf 1581121)) (node (lf 7449731119) (lf 747687703466000420) (lf 7449731119) (lf 7449731119)) (lf 3440993)) (node (node (lf 1368227) (lf 1080959576134516782) (lf 1368227) (lf 1368227)) (node (lf 43435743043599) (lf 1062972121162809418) (lf 43435743043599) (lf 43435743043599)) (node (lf 7986798647) (lf 8707854085975643488294) (lf 7986798647) (lf 7986798647)) (lf 981891930814890000)))) (node (node (node (node (lf 1335429) (lf 138551552344088) (lf 1335429) (lf 1335429)) (node (lf 2617548809) (lf 1080966173204283450) (lf 2617548809) (lf 2617548809)) (node (lf 63228026183699) (lf 1099000919389798492) (lf 63228026183699) (lf 63228026183699)) (node (lf 16980599003) (lf 828760192534904882) (lf 16980599003) (lf 16980599003))) (node (node (lf 11476787339) (lf 119859854393430) (lf 11476787339) (lf 11476787339)) (node (lf 925761) (lf 74773166587912) (lf 925761) (lf 925761)) (node (lf 12987084341976450695248) (lf 9002857859474782650376) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 17249050817) (lf 1062960569982206020) (lf 17249050817) (lf 17249050817))) (node (node (lf 14161191059) (lf 7600923328666862616592) (lf 14161191059) (lf 14161191059)) (node (lf 8120705081) (lf 90166329376804) (lf 8120705081) (lf 8120705081)) (node (lf 13282196226605860044900) (lf 7305712375291212873748) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3506497)) (node (node (lf 6936696433977169445004) (lf 783712103512260636) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1459221259480481796) (lf 1099000916973879352) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 132507192107241) (lf 846766895268331556) (lf 132507192107241) (lf 132507192107241)) (lf 3482023))) (node (node (node (lf 2483200005) (lf 878304193596047406) (lf 2483200005) (lf 2483200005)) (node (lf 860169) (lf 1135012667535917120) (lf 860169) (lf 860169)) (node (lf 2007189) (lf 666607516205088776) (lf 2007189) (lf 2007189)) (node (lf 68727329366077) (lf 8707809056576439468082) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10537279629) (lf 1135039060579942512) (lf 10537279629) (lf 10537279629)) (node (lf 12685090995) (lf 1004392886252634124) (lf 12685090995) (lf 12685090995)) (node (lf 1925351) (lf 6789068428839538032652) (lf 1925351) (lf 1925351)) (node (lf 3457297) (lf 1062970465587003472) (lf 3457297) (lf 3457297))) (node (node (lf 1220741) (lf 981863891657768976) (lf 1220741) (lf 1220741)) (node (lf 35738222026781) (lf 1004396186532397094) (lf 35738222026781) (lf 35738222026781)) (node (lf 16040943787) (lf 7453331363877431509012) (lf 16040943787) (lf 16040943787)) (lf 3293515)) (node (node (lf 1269903) (lf 981870486714236956) (lf 1269903) (lf 1269903)) (node (lf 15570878600) (lf 5369266239) (lf 15570878600) (lf 15570878600)) (node (lf 16846332147) (lf 1098968476817162276) (lf 16846332147) (lf 16846332147)) (lf 3416479))) (node (node (node (lf 4764917767) (lf 878304194132918326) (lf 4764917767) (lf 4764917767)) (node (lf 12684976269) (lf 131948912312406) (lf 12684976269) (lf 12684976269)) (node (lf 138003542139083) (lf 6789149491433807593480) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445872510601273245884) (lf 990893079265837112) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 13892706443) (lf 6862891436130552741904) (lf 13892706443) (lf 13892706443)) (node (lf 12684927125) (lf 1062972117002059788) (lf 12684927125) (lf 12684927125)) (node (lf 7852630117) (lf 7453331359479384997900) (lf 7852630117) (lf 7852630117)) (lf 3359007)) (node (node (lf 10330428900450345598996) (lf 1134992876326060056) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 139101174472861) (lf 1062972118746890278) (lf 139101174472861) (lf 139101174472861)) (node (lf 1941739) (lf 1044916484390387732) (lf 1941739) (lf 1941739)) (lf 3490135)) (node (node (lf 4362346513) (lf 9297996778346138517550) (lf 4362346513) (lf 4362346513)) (node (lf 15906611341) (lf 122608834707526) (lf 15906611341) (lf 15906611341)) (node (lf 16980549875) (lf 8560136018197622521894) (lf 16980549875) (lf 16980549875)) (lf 107212047581200))) (node (node (node (lf 9731907717) (lf 1135014320964337722) (lf 9731907717) (lf 9731907717)) (node (lf 61026049777679) (lf 122607895044152) (lf 61026049777679) (lf 61026049777679)) (node (lf 1567320846287716380) (lf 9002812823478508863496) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 1958111) (lf 1098981670956597308) (lf 1958111) (lf 1958111))) (node (node (lf 82209907356971112272592904) (lf 8855220860888101011472) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 100617327796375) (lf 81370236452884) (lf 100617327796375) (lf 100617327796375)) (node (lf 7047274535) (lf 9002749779680795328532) (lf 7047274535) (lf 7047274535)) (lf 3309875)) (node (node (lf 1286173) (lf 105561169854488) (lf 1286173) (lf 1286173)) (node (lf 1153027620231151800) (lf 1004411580500721714) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16175194319) (lf 765702101170208804) (lf 16175194319) (lf 16175194319)) (lf 3539297)) (node (node (lf 1315106069256880132) (lf 864791189785149494) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1071978770998051014) (lf 120952655151184) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 66528440393833) (lf 801734197529428010) (lf 66528440393833) (lf 66528440393833)) (lf 1080971122617221136)))) (node (node (node (node (lf 1335431) (lf 878304192388087836) (lf 1335431) (lf 1335431)) (node (lf 860199) (lf 927847082797678656) (lf 860199) (lf 860199)) (node (lf 12470512453668770955282) (lf 1099008059235991647) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16846250203) (lf 7748479285549995622450) (lf 16846250203) (lf 16846250203))) (node (node (lf 13624500363) (lf 13087211606) (lf 13624500363) (lf 13624500363)) (node (lf 1466419) (lf 74773166686216) (lf 1466419) (lf 1466419)) (node (lf 843877) (lf 1044909887320522760) (lf 843877) (lf 843877)) (node (lf 3187075) (lf 127550328799300) (lf 3187075) (lf 3187075))) (node (node (lf 1220629) (lf 864770301345923088) (lf 1220629) (lf 1220629)) (node (lf 12886417590) (lf 1004413778584485924) (lf 12886417590) (lf 12886417590)) (node (lf 1925227) (lf 8560090972305744085012) (lf 1925227) (lf 1925227)) (lf 3195205)) (node (node (lf 8117414155484147122316) (lf 9297978754052024352796) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 56630687883271) (lf 103360469008444) (lf 56630687883271) (lf 56630687883271)) (node (lf 132507124990184) (lf 9002857874867945439268) (lf 132507124990184) (lf 132507124990184)) (lf 3309941))) (node (node (node (lf 10000343173) (lf 878307492130979886) (lf 10000343173) (lf 10000343173)) (node (lf 10994736874783047434250) (lf 981897974504931406) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 65426781003799) (lf 9002677715489687502856) (lf 65426781003799) (lf 65426781003799)) (node (lf 114852675792889672658419772) (lf 9003074055346641010738) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1171471) (lf 819734300642705424) (lf 1171471) (lf 1171471)) (node (lf 12685041829) (lf 1004400582834143244) (lf 12685041829) (lf 12685041829)) (node (lf 1990891) (lf 8707529812508821061644) (lf 1990891) (lf 1990891)) (node (lf 3293461) (lf 1099008059235991632) (lf 3293461) (lf 3293461))) (node (node (lf 3691192343) (lf 1134986279256850448) (lf 3691192343) (lf 3691192343)) (node (lf 1423205656064114716) (lf 1004403883113906214) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 9224444023324234301610) (lf 8560136008302017871892) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3211601)) (node (node (lf 1826967) (lf 1080949679992864796) (lf 1826967) (lf 1826967)) (node (lf 12175328513094792527882) (lf 122609640030276) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16577880243) (lf 8707908128071660404772) (lf 16577880243) (lf 16577880243)) (lf 3359103))) (node (node (node (lf 11208302727) (lf 981891933365026870) (lf 11208302727) (lf 11208302727)) (node (lf 15906349221) (lf 1080983764853325914) (lf 15906349221) (lf 15906349221)) (node (lf 9224371956933029675210) (lf 8560036922513145774088) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 115457138689183988937637950) (lf 945857082321141816) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 7600842263877932630150) (lf 8043483056850111528976) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1098981675520901284) (lf 860278798225293332) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 7852564517) (lf 76971183210508) (lf 7852564517) (lf 7852564517)) (lf 3522847)) (node (node (lf 1269787) (lf 837769590141796376) (lf 1269787) (lf 1269787)) (node (lf 532543) (lf 1004406082405629994) (lf 532543) (lf 532543)) (node (lf 1974509) (lf 8560280123490093989908) (lf 1974509) (lf 1974509)) (lf 3440987)) (node (node (lf 12953329821) (lf 8855301942174068244526) (lf 12953329821) (lf 12953329821)) (node (lf 129757137682572) (lf 1062958370959122502) (lf 129757137682572) (lf 129757137682572)) (node (lf 2072821) (lf 1062940778772856870) (lf 2072821) (lf 2072821)) (lf 878301992559493136))) (node (node (node (lf 1812045835) (lf 107215269396544) (lf 1812045835) (lf 1812045835)) (node (lf 855780147877691534) (lf 1004379691844468744) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14832853149) (lf 828737103596027912) (lf 14832853149) (lf 14832853149)) (node (lf 2105473) (lf 990895278289190972) (lf 2105473) (lf 2105473))) (node (node (lf 87970662170764) (lf 7600878292670588829712) (lf 87970662170764) (lf 87970662170764)) (node (lf 9076653869361651925158) (lf 1004423673115541524) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16040927463) (lf 747678907372978196) (lf 16040927463) (lf 16040927463)) (lf 3506487)) (node (node (lf 18143888187405) (lf 131948912230424) (lf 18143888187405) (lf 18143888187405)) (node (lf 1597507) (lf 1062972119552196658) (lf 1597507) (lf 1597507)) (node (lf 16040911055) (lf 9002776810074652622884) (lf 16040911055) (lf 16040911055)) (lf 3211625)) (node (node (lf 3691372583) (lf 1080963973643943990) (lf 3691372583) (lf 3691372583)) (node (lf 8781650092016033906830) (lf 129749620613200) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13872528070710259515496) (lf 846770193803214890) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 95668450738200))))))
set_option maxRecDepth 524288 in
private def p24843 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1da4359474f8ed21d3a3cac7970f291ce63cb87388eab1ea43aa479d8f6e1ed23aec7b70eb91c163db87048ef31f043bc46a98f821aa23adc7c10eb51d4e3e087528e071f0438146fb8f821bea3c8c7910f391d9e3c887668ecb1e8c3b247418f461d0239ac7a30e691c363d1870c8ae31ec42b8473f8f621cfa255c7af09551a763d7869c8e931ebc3a4465f8f8e197a3dfc7cb0cbd1e3e3e1865e8efb1f2432f477b8f8a197a3bcc7bf0cbd15c63c7857089571de425546df8efa12aa36ec77b095506a636e81a88db71b7c0d446d78db606a2354c6d70351003e354800e8d471a8c007469d8d3a003a193c361064d0ca61b08328889f122c2274441891a1102221c48d08850ef61c283bc87830e141e043bb870a0eea20fc387083d3e862448498892f122424b4f8383b63e0a2d2c4910b493dae0f78f6a9ee307c47b84f3b83b23cea373c52b0dcd3d060f08f409e5717147954ef387023bca78fc4db1ded3b962488f1e9db30db477249fb86d23b62140c36d05010a1e1b6828687ff124c1ff445f8922117a1e7c38b079d0fe624983f887ef124c1fb43fd89260ff217fc36b05fd0c0e1b58302860b0dac182432f86d20cba196c3690659083e0f7820e841707bc105421183de0842213c38d084d08260f7820885fb0dac17e430186d60c0215ac1f30569093e0f8824e86ef0d9c1bb437986ce0de21bac36706e9119e248846688c71244231446189221182232c49108c90eb61c483ac899313244fd435783be0d5a2a7c1ef0a9d3e7e01e80789f3b055c7cdc76f0d8f1ea436342838412083c28382829f3309fc06c80d100f11b6636c81a89f2f00e41ca4f9582563e4e7a383949f2304244b446bf8ed21afc09447578eea1d5a37ec7a90df93e3e121832c9f1b174c1ca8f8b8e4a1e7a7c4c10712d13e1e7a7879e875b01a428583ac81ab036406a8024872b0e041ca4f85897600841064f8389121a4c24c4f81839a0cdc7bfc161031d3dee0e78777031e1b5638d86d4893b122424e45758aea15cc2654c3b8ede1e9e3d487a692c30c6c188831712c130ae7bd8c2b030e06246114c2b9876060c6154f7d8a0a14727bdcc35184e06146484f7980be3dde01f80789eeb040c38e4969870200e40948f4707290c264b483089ee71a542ae864e9ee30e2c29e84ca93f712ec010820e86630da419849778082017c03c46ed8a4e0204255823f0efa1c3c3764969862a0c3c4fd430992d20c244bb40198032008403c4f6f9ed23daa7b6c01d00f13dae02f820e9ed31424283867c9ecf090c19742a383d60a8a7b2c29313c13d8e29381e91e113d860f7850504150cce1b483329ebf077405a80fe850b0db41424f5d86ce077c1ba4f5b850215f62c0857d09950e461c083909eb307a404082409eaf134c1ca4f5581e203cc6124f53846e08746634f518d0619021c9c03507251b9e0f4808d04810e5e26c8527070207a4040803504821b9c1cb47258ed21c927a7c7690d7d3d3618d85d29e970e040c28ef31e933c647a3c7270d831c3c3604f45896e12e43124ed38a163b4a7a1c6970ca53d0606880fe86af0d5c79fc69706f53cf634383729e771224347840709353ce60f0837a9e6f0e041c9c4d907253cd601681f69db7135c76d4f338712124c1d646f1811a08fa081c7af0de103f608181af01f93cc6146829711d93cbe79784df09b63aba797cdab09ae36b2796c229043a35aa751cea31d42137475f4ea389ae13647514f2b8236109a176c36305d93ca6017839300e61aac38f4f27805e0e4a032c38900ca03741d64df783d207ac6fb4f25804a3b5c15983008d9f1db430ac7b70d9d184e30a8613099508360f7820c9da707bc769437d86ce0df2791c4e50a393c860b1845087f7124c06e83fa9e3f186c21084629e3b1c5c3b9c7750ee53c6e02181130049068624883690c4619f207cc1e101f1067e0cf81ab03413c262558f090a993c66083812a8d571ec43554f178af2168278ac4a70ba93c4e3a987c10d853c4631a854c9e1f00a407780a69e1b1a7c38e4f0b8a4e3bd2784c7830f5e1de2783c6350ba93bde0f28ef69e0b162c781c5250a9107de0f281f69e03149c2a44eff8c6e152a77ec3930a9a3bee39087878f461e1a77cc6370ba91b9e77c86e68d4b1a943ce85d48e631cc477cc7af0e393bde01981f69deb16342a44ef389ba00e41cb4ef1821204aa777c4df03ed3bb60e781a909321b5c3e0876a8d7b1e4435e4eeb8e621ebc3574ee98282179c0ad86051dcf1b243ba87aa9dcb15e41424ee386c604fc2f482ef0c0a3b8637d87c10f49169630b84628a9f14141798067041d152e2a784a10a95167e2cf86650b493b66310832e8227044c08881c487f7160c1fd465786da0a0a32ac6550cc2195a002c00500023b6276fc49307f51cbe3b4872e8e6f1cdc37347298f5e1cc234fc69f0e5135e629385251af13b763d786e69db718dc2a6474d8d4a1d323bfc4f507491a86350877e8deb1a9437a472b8d421caa76cc525077d330e016802919851cde3d7878284ff0db413f46a78d4e1cda374c6f30f461ba235bc7710f2e1ada76bc147028a00921bdc36706f53b562d084e30b453b4e034820e9da31c0c3e087b29cd7164c2c88e6a9d9f199c332838907160ffa766c1af036e0672765c5910b263a3a764c291053623e2763c1db06e5) (q (ReplayFast.packedGroup 6 0x1e647a6812893e70c3c18881291f0e174a0dccb3d15be2ae40e081b103720db41b3833503060dc40cb8995051603fc46c49a192da2b7c55c867106d206c40dc836d06ce0b2c16982b91682065c5ac8b39030627f44d0899506460a3459a89af04aa3dcc4f98b5493fb2d041b4836d13fa095459a83230512264a4fecb59168219c4334836d16aa193c31b8289133527ce31b89b092db0b5c5a082c516720b4459e82db06d20dac1b3837113fa095459a832313e60c3c4b649fd96822cf45ac86710cd20dac1b38b550c9e18dc4fe830f12f13bd62678ef4a0fb02040554f598a4e3d6283dc725072941e60c2812aa0ef01441d350758b66043c20e50738b56174a838c36b06da41be02f8208a0db0d843078778a0d707c40f782808b7f170c2df50698c1e190a815c02501aa40aa833c1af1dbd41962a083dca0c7198c339859c87eb076406283f5093941862f381410d1607540ab86c30d921d4c3d584430c0a0e6482fc50f076d41760b9862308c53ea63428fa8819f03340678024864f05843078326a0b717d4182505986a60dea82bc14305dd41562388190a0a705042f38440a0a336741148c94a09f0a7c2e482e48cbf16543ca865e9fc30cec7f0504da09a08dc1148d90a09b320c1158c44a0971dbc3b887a70f2a181432e8594a0934114380c7010eed411e76b802505520c02156c2ad06613d0605c8f409e37024c0f88f1a9f87073c0b1846d1f863e827e8c1cf1fa140f6189903ca08b0c4c09f85e905dd255e2358956a08718347ec504183aa056a81fc5e70c0140f609f868b1fef07547fb4a118c1e1834508501781b615dc80b4937948e100c49b4a4d932211ac4c14a49949229ac4a084031499292681e8407080a292281ec93d080224a2817c58301ba0ff27e7c0d71f9d3f7638287129fa30584308846d065240bc0c845db8902185c1e18fd10bb6117c1ec81b7084215547ee83f89f4b03641008284831712240a08fa50939039e0b083610396039c0c580e501da1b5c363815281cf1b4436686c70d52039c0a950358b0640d281dc1bd060940e630686428e7340bc0c743f587ea1ce43b84fa99f423ea43204fd98d0a3f6281bc0d5050911861c6838b08c140d606e8284a06719843328465206306dc76f46d58daa0642817c6d30e113f860b0860f1fc206427f1cfe3031d40b62698394a057091432b50278652409c228502986c21c0c354832702720a7c18050278e1e1c2237ac1b708c90d161a286f49f6303747d85025806a0e54811c0a720431ad4393501f876a168a80ecf8f00f1406e7d48fa09fa3185c7e8501982e60cc280bc3ab07f9400e7f98394a0031a542ae8f169ffb143c03683b68deb400c121837b035606bc80046a38cda3f9209ec6991e7104ee09e813b05461bd4351416982c23ff20b3c16702d200927fec33b1ff93cfe0f08f3ea02b1ad43c650138ade0fd22dfc5bf0cf940460ef900f8d320dea806c6650509402e3b9849ca01300d40555007817a09aa2b6c1cb200a0cec2b6500588e21a1424d5003848619843328333036e3f92800cfe50cda0cca7ffc1611ffb183c1944ffb8d32168a7fcc6430f3a1c4a39dc73b0ef93fde24e8ff59f36056a7d5c68f1f563cea7f9c6e50e4d3ee61b98fb902b53fc676b83029fdf188c23345598ab2132a7f6c5f11fd7050c2214fe98abe167a2b6c60f02c20d842388685039e12243b5876d0e0618543ce8329064e063c0c886430c823bf404085270b56041c2a487831dba040c255823f054617bc2b687789fcf03447f2c2430cad3f8e30a86d89fc3190c36ac6d50f793f7e0688f5e9fbb0ea42654fdb80be08327eccfab09353f5e282820c9fab058c237860d08a13f4e38787ba9fa30f0c2324fcf878e02827e6c3c307f53f2e0b9862308c93f2605c80fe9f8f1b2c3b14fc581a2195a2edc5610bb619327e1c6cf03213f060b181909f7f03447d94fb78d263eda7dec6150d893eee183815a9f731b2438b4fb7862a1c6a7dac0d104863ece2bc86569f63160c32b4faf8e9a1c8a7d6c60d089d3eae3218fa98f3a1db27d3c7250db93e96354876a9f47077c1be4f8f80b601740e24f6f89c614727b3c1a90ef93d6e2bb83fc9eaf006c03c4f4b89ba3e3279ec4e31ef93cc6306877e9e531a14793c4711f413c962af8f169e4315e41404f118e161dda77ec64109ae190a376c1e90dd93bbe1b58f249ddb12247764ee387023bf2141c1ef05053b1e1b68f5a8f9707bc7b747c987023ca224cc68b09311f1e26b8f068f8b135c78847c386263b8a3e0c3691f1d1ede0178f568f6b0db47b3430992c20c223d8c2991e611ebe1af8f3c8f530e0479347a380723d2a378c52b0de11e5e34c85a08eff122c790477587061dfa3b4c0371ddd1d8601c8f18848307a4120423f83d208fa24dc48909350e861c183a0874f0e0c1d342ef86c60bba1dfc385077d0a960f582a4854307ac150471b86be3b1a1b9c35f06e50e3e1c0838e883b0e1c20e43a387060e8a1d2c383074910661c3841888370e1c20d4451891611421fac48f07e91b6e38d86da8e331c6c38c470b8e361c2a380c71b0e011b2e38d86ca83531dd40d446d38eea1b4a39dc7750e751c3e3ba87608d931dd4364400f8e1e003a377c70f0ddd1b9638786e48d6b1c3c35a46ad8e1e1ab237cc70f0df11d163b487448d67) (ReplayFast.packedGroup 6 0x2aac0a882bd17250e8624383a70742015c02a83e9183a296452b858f0bfe1dee3d3877a983b075436d8982949b2f241f88437160600e42198c130856302c084844708361d341ae498387d212543df405980b213f41d2475f8b5217e477843f1979230741f88039160610b460585a9006a2b5400184dd086a304c1c7871d0e461d243c8841f088e2fb41ea8f0718350fc660e84dd072a1c8c3c8875f0b52174c60e875f1306047c2098a4d07e210e27c3c1d518771a2c7d089f3987618121f8c469069616a426e83950e3a1d24084841d0bce050439187910e4e1b043948a7d090e3bc42ea81c90c1a1a041f8831b0c0914a615f837887e3058c3d587a50e1e06a43bc877f010e0fc429483be930730743af85a9149a13741ca87230f221c9c35a8b030baa3e1c2488493088e11bc31a8bed18360f5429883cf13e62b523afca4d183a13741ca87230f221c740818727069629f4243849118160e347958b7d13061c2e2d586c109ba0e043b081070baa174c0e481630b620a94151846f089e0cec09f875f0ec61bf438586db208a014c7ff4a4d983a13741ca87230f221c9c360871d02060e041a58a7d09222934605838d1e562df40f585ab0852304c2168b030ec2041c2e981c902fa0a8c36b84710ba91b5e243849109262944521814320a6031c3aa86d69f3b16ac2ea4a4d983a13741ca871d0e9216a420f8109160629347c3c43518252ea60a081d50d0a3e747d04a4d949a3072595c31b1dd1293626e83950e3a1d242d4841f02122c0c8538b7d0e461e442ea863905822ea24f4c5250e961d3439a87230782000479b498989b20e3a352c6a50e450fb61f68128930b028c1ed4983885a2c0a4bcc4bf084d25c614889e892930b5c32946bd89b23b8a32fc4910926193604f853d079d0fb635e835d8e460e421a5d0d90695032621e843b07de0fb47b340c7818e032434e434b8c9a304c248835d129e0d2c0d981bb0cbe0b540cd465f8c9a0b3c1a5464d8c9a2c0c609849106ba04d44a7464d983a304c248835d129e05dc1a581b30376047c0cd82b705960d3c5be8b2b020e16ac01b81250d72040c15182e9063d192e24890d286bb0d2c337866706ba192c2ef86508c97189c15b864b059a0b2c5be8c1d16062cac08385ab09be00dc09485f99f0e17521aec66f0cce194c167864c8697304c337866709222e4c4bc89850ca20d741a889890696260c23689548697304c5c9866712f22614337864d0ca20d741a889890696307453e84910d1617e432f831712e1197e2a08487092611b44a689490c22156c32f89529313262418b89728cbf15a4200865e930b304c248894f036606ec09a80bd033125e6609849112f226062ef894f929e29344c0847113092936236846f131525e65c98c13036606ec4bc8135033525e60df867509220d74161834f060225e44b18971061a260a4bcc49112f225cc4b2830d131125e6235897912d60c3452650d9979210d421484331606302c60e90d78212434626e8968a0f742d43934a53806a41ea4dbc49108d611c44db4a3f8922124c5288a53080228fa867c117084d42c624881050212041c5678abf0b8a109a3c0d07b0f012b1656a90d1158a134c11a8ac12162433a86ac6c1025542c616882d305722acc56d8abf007216ac08383950e3a1c9c39181030d8242c2869c38d1e55434611a8ac10596433e1158ab68c8b1a1432250cd8a4a255e26c90928b6316c430782a4929f253c4ab8950a197141485c50c982561af4358474fa14e1d3c37b50c783063bc2862c61708bd430e07780aca183020c05350bf82d6119a85ec0830a4a0efa85dcef903061e7c7a78ef0a1730bc410750b78c32193a85ac6c1025117762ee864ea16709240b8832ca157043c15290ab03ed42c63c890af854a1d84856c33b0ba942ae08186e0a14f043c85350a989c200ec0fb50a78b66107a852c2730de1428e5a0877ca1430034152509f89c2427601d8394a1371c643d650998f221e2236fc2a50df21b7a029c1e7010a014c00750978a4e153284ac2a320f61bda849c39521233bec2a44ef98b523be2847c5fd0ba53f1e7e3815a8f8b149c3e2508d811a14ac1f283be8ce30c8c3384b398f161acc80149278b4603fc2c980f1124d06e60dc90711671422e149829b12b12ce60dc908b16720eda845c1b906d60db47b05089897e093a843c26f04ca14cc127472f8e5e1b72842c18702550da617382df06d20dac841c115056942067738156a0ff1e442e9500b8126093a801c081014d3d3629e809f049d2d6629384aa96ab14ac1df4b45a0161bfa5a0c48f019606a259ec8bf061a230a59cc36b06da142c0348210837306e45a24b3581e2029a4fec4e113f92c2e37281f6837306e45858adf89c200ec4fe4ab989ea0e82506c58b0a9127f680181f693e701ec05549a18236171415a496d8f0e151a338c0010006090437482a4837319c41b4866906da0d9c0dc825304c2097459a8b55168225b459e82d305722d643278b390c6e0c8c4eb8289141925b60dc825d1682094c59a826106d219e4334836d06ce0dc44b682c716720c8c4e7828d0b42282a4b6cb4106e22d5433886790cd20db41b38b590c9e18dc4f1828d0b4228ea0dcc96d15be268459e81b916820afc16c825f16722d645aa84d7157200c42d5810713e60a8c37b81031e9e))) (q (ReplayFast.packedGroup 6 0xfc431a86390f7d0fc660a863705ae2e9a1b8c449033a00cc02986770cde199c0d981bb0b3a16bc2c78ad1182a0974129858d06f62e9c5b48333147628641b8832307e116be33b81c30cce06cc2488a670b1a2b5c12e825306f6195c4b88a308b1f163c2c689268b1f04d451f89c68a2329144e3444995fe067458380331566014c33b866f0386199c0d9825d04a602e457686530cae16741bd863b0b1a28ec4f8828f12850676019819d04c22aca164c10f0b661b7a0cec255033a0b5c0dd866f0666014c3338b6117862e6416d82c505a22f443288b75170a18e419185fd143506761308ac48067014c24884930892197c01982c907a214c41e7807b0b1e06742888b0f16d22d8416b902d0b5e2d7a0cec0a300a619dc0e18667036606ec248803516322f0c5dd80ff0b460b5c0788593126a24ec0ce846d11c5144624884930a620f3c03d83d100a614445918bf917760b5c8168ba10b5f1c9c35a85ae8a230f4402985cf0a2240b22e7c0a3036606ec58c8bc305ae2e640ce818901e2028c02981c30366157c07f859311c516be0c480aa8b1f2b8c57c8af109a600d41ca85118e4e1ad41cdc0f120050b26224865f00a6291c26782c908762b8c0f48527073610a42198afb16122bc41c386328737014c52382c90892197c5718aff0a4e133c1cd8b0908562bec2c78af087371f1457842c9948e00cc22482c900a6197c5878527099e2c6401a83950e421e1c5068b2285931124523843500a6133c32f851105922da45b08381085a2d9c1c987230f2216bc2d4839a8b5f197c16d8b6e873718d42e742c983d2014c267865f085a0e6c2d785e5177e0e1c164878313091796029842d073616bc26785e505b630442d982c5170116be2d780528bcb0e0429381e90c550e6e29381e9099e17941c087c50736301c319c5a90c573e9c1c945e58a4e07a42678bbf07ce17945e1451180a6133c32f842d05b614445b08bbf07ce2f0c5e881e90a4e17961c386350b523c22288c65f077214445b785fd1499144653e8a650a4e020401a84cf090e12442498ee30a220e54319862b0bca1c7439387211dba1ad43c38f59047e41f48018a0d0a920d8423784710186161c521873b202529f601a842d0f8a301c2d485108f8b0e043e28efb0725299616d8c16949b0b445ae45118a4e07a42678381072a1c7439084ab0f0e14442a44a478066014c5838b2f148e13442f64a47948e00d45e64a4780a600cc5838b2f179a10b460782db184216a41688f8d0bfa2e52164c527095616cc2d48b7505922f42522ca67147f11b453640338066014c26a84490922124c1a586e30d661c9451f8531079e0e5403d8b35177528fe224865f03ea028c1344985979a3c2c5b049838456014a493c59318011efe16b8baa80b30f9402c475985ae2eb22f6c2db184116be27b84f505b60e82224c985086a11222c7c3870b1a42441c945898b5218dc7b1449589ee13d4225cb0d075a2c6a224caf508922be41f28af90146014c33b81c30cce06cc2498926882f1a7420b84aa8893014c2498af3075a0ec45708225150510ee24984f709ea2b8420ac3ad15e50fc616282d116e10f9e24984f709ea0f065a383ad17610e862498b5b075a2f8a1cfc491219d0e6e24984f709ea2d441d68bda8697135477b4089888e429a029c3f108662f240298ad5006a0e441f8834b0856302c6098b030e4e1b04044434b886e0fc2045c39121aa1c9a044c05315aa2f2401a81851de1014e5fe8bc907e210dc58180390866304c1c8871d0e921ca42158c0b0212014c0448bed088e0f9420f84a7077502265e483f1086e2c0c01c843318260e44029871f0e7e1c743a4872706960e840a0842b181604241c08a7d090e197c5b581e90112022c252839f0736107c007844b010a1b6c0ea81d10815022e0448bc909220f5460d84d90cbe2dac29381e90cee199c2cd83f10856302c1d08437160600e42198c130722014c21d87230ece1c741a5814102120e042e48a7d090e124c20a84ab0b5e022c1e08475148607240be80c70db50f062438491092612543bc87a50bfe29942008a468117124424983e9078102265e4849107aa306c26c865f16d6149c0f486770cce166c1f8842b18160e8421b8b03007210cc609839100a610ec38f873f0e461d9c38e874902120e0453e84870926022420a84ab0b5e022c24a89830f7e0f062c48a448117121c248847314be18cc2c487be811310ec25284f90736107c22487bf092a163c20440538e4e1c741a583a102820fc42198c130856302c2498bdd075a2d4c0f38089088e10545f685ed00a61d64221408989262f741d68b5303ce1c8c3b3871d0e921ca4393834b074205045e483f1086e2c0c01c8433182610ac6058109070229f4243841f094e16bc2d684430eb21d5c0298bed07760f0406383e701161df436d8495039211d2029c493075a2d4c0f3834b074205045e483f1086e2c0c01c842b181604241c08a7d090e197c5b583b100a62aac0a7804f0db60224007441587420fc42198c130856302c5e48381088e10545f6865f07aa2dac60d852709b212aa1d0cbc907e210dc58180390866304c2158c0b021217241a58a7d0cee199c2488493149a2fb41ea809518360f3c5fe859b1e6e12dc51f871d0896112434f8749083a12942d685b316fa0e845ee8f3300c2) (q (ReplayFast.packedGroup 6 0x1e2a5a5c10709e5177633686650bb92d2625884ad05e242e400e82b485930e1c1644b418b6642aa59fd06b2055062e0ea818a966f13147774b1589a2423a581c4d721752bfe01490c2941b133c5064ad588d6410a1fac40307e92b160e790548f9741c43e54757839e1d5a55fc4d31f2d2aee01890c6955700d41ca4a89899e3c1253ec36516811266244849894eb1a2c3e14a678d320df2193c33b064d29960e7900487270e041c947b787021eda378c1e90de11da60f287688e371a4c38d45af823e16ba526c00b16a5291e0d581b701fd29168268227046a314a51fc0810a4e08fa518c4dd072926161e380d707f125c627f85010cf925262388faa924f077c82c42ed8bd20bb2406c093011e195a405c6730cda171c2ba47c5846641323dfc1d302ad1d5e2368fa08e77202c40684ca8af715ec26546ff81a607847e446df839e063a36bc0c5018e1abc05345458d1640fa295cbf10cbe2dba279c5ab0545112e084810716f5111e32b820c81130224215800b088e0b6c5df844b046e2a62223c089069708ac58c40898a1e134c044834b09e614ac1178447162a2adc0198031030604247ca444789a6143c0ce803902120e5438e872702061b0427b82c716e6111c55f452b85b213cc117834b0112134c2878ab7006600c408483950e4e1b0409584330a5513de08485b312d20c3c15144f389e60b3c27b452b956e061459344f78696143c2798437082a0424044803909a60e5439386c104560b4c55b8447162913ce1a5808909a6143c5608033006204241ca87270d8208ac58982d91706111e0c1812a86970224269842b0a1e2b3c0198031072a1c9c3728447171e0d2c1698b2489df1d4c3d244478a1e00cc01884d3072a1c9c360822f164a0b641638ba316f6060c78c4089846a02242158b8f05a608ac592408981120b4c2878089086e105408482cf088d127e255851f0bc912563458fc2888f143c21b84150072134c1ca87270d8204ac219822b02fb2c9c0c38b14811308d4005867b038606fc33a823704562a3c589805f058e094c24a400b8a1e002c20a803315760674586842d169e13540f283a107060f9c2238b5b0b5205f45a384ef072a1c7421a874909562d4428f85e516961b7c0448b3a82fb143c005819d02fa2c32223c50f001610dc20a417d845e2cfa005c00b16ae0e845a3850f09de134c1ca871d088e2d440be8b4f08662d6c2d484f316961c9c360872907ae2aec5a690c701060f945a183bf0a56096459b400b82fa2d3c1d08b470a1e13bc26983950e3a111c5a8843316b616a42798b4b0d3e0e0c1f385250956002c24f877489e70e841c183e70cbe0f4459b837116ad111e0be811f08d210e41d08b470a1e13bc26983950e3a1d24394817d169e13cc27b8b4b088e107c253849f077513de0be8b4f0a1e2d1c27783a109a60e5438e87270d8213dc390878707060f9c32f83d50bca2cdc5a68b570a3e0dc42c585450b6618ec59d82c3168513de2799079157505f65a383a10706143c26984ef072a1c8c3c887270d821c740818491071a3cac59d81eb082613cc53a8487085210ac5a88b5b0b5605f2279c4910212041c5a790d3167513be01c803b033a2c3224fc3e51699112e0f684130cee06fc0dd86750082017c16982c706020474264902b041106061bc830882fb1d847c689690baa0a8c0be81810e1611c436b43a1874208dc493443b8926112a1e0c49307810e861d883a104562c6c16982350eb10e861d8873b074213441f3850f033a08d43ac82b9059610ec2d5810717362ec41c08039093e1c741ca449f83d6040c25582a506462d8c32f825517a614945f0449586020a0a21dc4930f890f9e1f3849509ea13dc21d830709e6127c252849312920e8427783ad0762249c37f82bd167513be24a8039093e10ec27a84f712920e841ca871d02060c1c27984a509de2d244b88f6b124e1bfc15e8b768dff00e41ca871d0e92040c08389690546052c17786ff08561d5c3df8443083925c617482f116ee041c1514949892a00e44a4496d80720e5438e8103020e0a8c82289689293127c2528948892b13d427b849f094a143c0ce8415092a10dc01d83a11293144c7c6493592da1c823e2cb77075a2cea3dfc493169e0eb45ec443b89ee13d43ac849f094a1f1421d89490f7e0e842fe8f8d07cd1efe49a84f509ee1d6416387be929300e41f3493589ee13d43ac87c5087624d45a481bf0cea0c042778f6b09ee13d43ac8239124d24d627b849f09260eb41d88b3b1512041c0a8896907cd249e2498a9b075a2a223e2c4f709ea1d64287811f0b5e1efe11784948eb3124c5c383ad167d1cee1158b1a8dbf0aec20a449589261252329c1e9214918ce5628ac88c57162c2a245e58922124c224c095079d10560ce898315b90676029819d089216bc21d8415085e2bec57884d307ae2c1c1e98af50a4a0e1c16c82c715da2b940f585b3021e1b7c191825315c510562d78b090b5e179402984d1087611240ce86770cce0f4c1eb8af515e22c1c2cd8af9070a14942c5862b0926079c4468ae107ca1052315c6dd0e4a0e3a2f2c4910b5216ac2e7cafb21a62b922d7c4350339163e0e181b3020111260198ab305a22b041f8c23500a50dc60f484cf16b106763378667033a11244a48449033a0dc416d83f11842305c31d875887e3) (ReplayFast.packedGroup 6 0x2c0a0b8c24902e128562a08a14a1ab074486a50198d124382802c5f320090bb618982ec97b7188c80c44178a162f6a1c3c387082d032624780c88daf01f436b413b827e04ea88cd0590605445e1c5899ca22b3bec1c747858e7e1e126eacdd51b2e0864740510980be4422889c47322231d94390510d813a42a622e817482e305c47b24f7386b63dca6f6c73f0f0a152a6b9c6b50f1a152a2cac5e90a2a165262ecc5d1ae608c410b8dec9fe7141c105484d909a0a2414b89ea9f73139c27f4c6198c2364c7dc8c5498c33fcc7dc821518c13fce64282171ba13ee611682211ae932be7dc8df31b7e085c6574fb99f72315410c8c609f7308c48864b55811a2d52655cff32151317662e8c51043232aa6b9cdb9044a35c25e9cd731f722f4a6e0c4dd1b81443e1468297107544366ba82251b7d442e17382f105c94426283820ca20f00bc7a551058b521752881d1031926311c10c8c58a207440c6cd82251ad1440e10b82311bad1cc639883be909b28cc14689dc8bbb1774441828d107d177614b82891099175e33686650c9e17742eb8574a20300e47a550cf806e30da50ac4d91e5d252e50a90ce8617252c18550cfa1ba433a4a5c31912951b7e0b1846d0dbd423e3368673211d02be12280af04d1285686e81d3039a25424e1c9c306720cf44d149c3942a0cdc4e1499d81720f724aac1bd04fd0c2e4ce830b12a93c46121834904cd045e08b85c6943729947888168934f286c19c833d134d286e4e4833714353c6678c82e6a1d33b4449040978cf219dc29b824f21d2025c0e250ff86b609ba87ec55f04d543ee66880ed18fd40fe814876a98a70504629903ea1f304d40cf5043826a410a793c6811e4d43de24685e71ecd3b4687b88d906762422148ced102d10a3e1478290a1ef0ce419e88d6a1ab074c0e488d89ecb0d2419949ab88d626aa7a1c3551e850a3e7b2829b051d3d0e2b28f42a1570d542b284811e8503de07b849a91fb19b486a855d11fa15d24f9c68b0bce27ca7b2cf6513f13c661a48f18967b0a9c8558330861b17a41868ba691fb0d6c2ee429191fa0a444824907920e2cf418c831311f9241e48f88cf0616241a7b2c29313950a3e14789cc85230a4447449db93b643dc47849e793ce43e24edc9db05260a3c51449e79eca0a6c87e49db93b60a6c4f350f9a1f224ea87bc919052224ba7b2ca33051e27aa764d0f71d9228e414789ee9d933b247b250f7a1ee2502845d0fb2116230c14888bca1fb0a4c4ee49018bce240287dc975119a0a3c4ae50f991ea0a4448d50f79d92247a87ac26706f6024c0d590dea1e70eac03550f18b2629d2877c359025e065a4a5c94b061a251a7e4c4711f9143b61a482a7216543ae1ac826ea1d3026c86d50e7935a282419d8a36931f3c144c750e59d06163474050e381a60fe2870c68b0d1a28ca5d3c68d174d437e33682570662436a5e4c68d179127fe2f385e913fd43760ed81cf03aa252a86dc537049d436651d89af0676282a86ac35b0bae3dca867c973039226b2863c1f103da09a2861c26101f942ee05c80fc812309ac198824e811f024404781c4a173050c84a50ab836a0c02852c4330852202a82cc1ad20b1426e1da859e9da33b44834509588da058c7765091871a41744544f1d88e23c74562508f8bae171a6b7c2291add42060ec8403093940661579018a0f30c0417f8147041941660de80fea0ab06ac1bd4f9b9f363e82826c4210786117a821c483033d40ae0f781f305fd13fe27f851c8af715fc2bd501b855e0cc2809c1f3071a1714265500585560c02522c1d51f1a02b43b7460783e207bc3ca46038c0e196430147c58f8a29125f6c14117d93ffe24183e09f93406c8344fb98456084c62f4db39f7236cc1098de69f7308ac10f8d6e9ae708dc10e82291ae53eae84086009f1b1a2c24e4f7b869e4042322c1c90d0211c480d86449ec73af41158db69eb3050c22040ad827e1b1c3d3815b046e02b2799c07120793cae7bd849a9e3b1b3c7d046c58d021b14364879d0f5618fc32d86009e330ad41714f1380c20fe2785c2a705c93c1e789815a9e0b11c419e871a8b2b1a242ca4ef7827e3fda777cda90452327a176c13f05d92d163458b448887179c2214b4583aa2d12771c13f02ad307660e86c29cd70eb41db4b45968a4112089c113029139a62f483130c091dc63478771093917862f084ec98a73b9c0ad4c418c7618dc73446b78d16056c773860081ef1adc07b4c1d8df60bba60dc1cd0dab0cf43d741a38eba1c4a0aec1630daa40e20acc15d03460562032c3ad00ca09fa60bc235043635ca609c68d17d930467358e630b1a3982605ca33135e12545174c07863625d2600cc011906087c62b4c01846e08746e74bfd8466086c6204bed83a63ee25eec6270ba92f6e034820c97a7310410f8c52944328842018a329793074c5d3c373213618125c9c141027e27fa5bec41308712dee2c68ea096e717a409f8f6696df33d410f8cea96d7017c02e830496c71a2c0ea849c96bf3bec79b46bd805e1af25acc5ab020e42523c9cb590f2636fa5acc58d16b11c6e7c18f1d0e3527ce4f9849c815b17a430240a9815a000405447938b2236ca2cac5950c0a1e9c3c9479581a209fa3b8c7710f2a16525acc5931b6907760ee819696a705047fb4b518b56041c1524a5394a6)))) (q (q (ReplayFast.packedGroup 6 0xc741ba42a18b560c8c15042a3821e0a8a554c67322120c0a089c1130389029681080a4954f0f6c89783e09547136426984dd1d892a5e2698dc0950b2c5c2084a81862e301a52dc98d062a28e252cc4b7095e147225ac4bd096a14724c4c1f121dd075e01881830155074e0e981d7119522661c78f8b16291e164c48c1517862fe444c8b2704c22b4407880350f0a40841c8498997862fe426c8a5915a216444c487210f0e226459382531e022da24c4c989178529662a080a307c107a60f480810d39226656f8bc28f0b029c801808316d2197c5f44747a0461ea2398c731213d1d0e5558f8b22091d0608487338b52107a37ac16f02391b4634c859c8c4711c40e78fa88c3706b41be40b5816a3d7a025c48d0912123c0258a4088cb0b641638330879b07841ba404b8c46122424688991136122c528804b08ca1b441e183d909d215ec81883cc88cb122c244848d14a20f0c2458489091a29441d48420879b186c26583cd08c9188e2468489091611e4528461f87860f620b9c1730c460cc22edc30706f10f161c583c48a630e2c274853088f73fe41b943c5878a132a210c3f707f219b437a441982e63fba025c48f091a12245208a8500961ccc24684891136226452d847b2066176a207ce691dc20bb2025c733081e012c3c2848f09161234244889b14a2290444c8a590b9a187c336857b0842106423381b707f1187e24684891132123c520848b14a2226c399840f00961e1476f83f7036e0ea420c861f156a1084232852f0995187e2078785075e0ec420c8bc715a62aa230dc61b0c3e132a39ec4df0c724412069c0d307f91cce245848d09122a04528441987620ebc5548bc7181200bc26e9142881f1ccc3c2840f08322c12399c785081e10642c5848f09122ebc55c872d0e821022395c6350a9510662688aac881f1e1420784d117960e3c38e87490832303454284291569103e395840f04c22b62207c3d5081d1cae39e872b081f1e14553840f0f091cae5638bb30ed21ccc395873f15962a5c1d88b008e7b1e14268848f09122a8c3c283d1091612245638bc10e8e2ebc1d88a9715961cf43a187490ece106423a8bbd030a10b45774acb891e122456545318a62132a565c0ef08152a9e268848f091244e4247848b091200041de8b6d0e65103e2688aa7159600d42078b178b6e0e52553c26115be2c723a3cab90e5a1d04207c48f0912164c078840e87471cfc399404b80960e8c2758b1709c608ac5e343a3954e012c247848917961d1c594873d07452ca6394913b07a62eca3a3c04b17962b1c3a38bc7091e12245e5858b08121cf434f8ab9175e2c1611b83b1152d1d1e2738b1701e2123c244840b0e8e1b9478f4aa780961e145538bc709c62f2c5e08635091e12242c88ded08112a9e0258aa70f092c0655c8bae954f2f045538bcb09d62b661158b16954f123c244858b08121d0c3b3847280972a9c0254aada27e2ab255ac3d915030f0c5404aad891e12245e74aa7899a123c2448aa3a26e0e3a542c48b091a12245284a81891e12342448a408ed3123c245913080971e140258b0509c6139c5808727154e1b9455a8aad150a00ec89e8aa308621da45404ab58e3e1cfc38e8729091e122456c913b081603bc6558ab507a62c72580c4cd0f522ab4542803b1e6d2a9e391876716022ab42398aa6960313345804ad9965203cc56c4b05899a2aa4580c0f322812b4e247848b08a62fac3d4871d0e5244ec1de8c1901060f5c569404b8f0a1334025848f09120e3c38f873f07471644204404ba28a2ca484f871d0e4e1b9434f8b0109c6012c7bb87691609012e247848d009601841d18bde96032ca484f87270dca1da458084cd0076450c2168c0896532cb460c84eb1651451607084cd2281450e1ca8faf0833122c24685a908312cb627184e7165945062478489081644fe2db838e88e7122c2448472a27b122c24685a9227a3cda239c63508e544f67d78418a277123c245852507752ae6247848d157144e61ca91378e3e2db639f8b6ca263020c1de4c1f830a11d220dc48b091a042420d4bcf8b1610225b6c59308111e163c28bce966301441d14ad9891e122484f85b708151e163c28b31091e122484f8ad90e3e1cfc14c840a95b3123c24491308f0b44dc56c848f0912094c1308b6d183e149c2c884d90a921e14204513781e200d4247848908161d1c39f86b50e3e3cdc60f825520062db2151c5b3054544d634b8376a2671a3c24d45598aa61562595c1d100e22caa39cc1610e7205a2774c1d100e23ba22e0c20f1db116f62e085bd0cf944c684f85b708114136282820e8e2710442dbc7410e4116d62db85b50cf91b4630d904c8cb30cf436f42ef827e063c36886150d8e1bf4389815306e6087432c82eea223179c3024eeba1823bac85e44438282110a23bcef3222211da897c531079d44b6835802501aa017c1424dcf8426089c6e750ef83de0a1a0eec56b0ef102d60d781b7016a07748778133019d44ae2ef912989021952893c0bd033d44960fa826ea2470d6c32a4f818cda19842d0412d823e3e02044c08900a5049e0968003024d44862928ef4a23f027c7a682ad004944764d48a0706762892873c339138d270e4e190e6a23709ec88450e18d1e1a1451d4ef9935a28dc2378a2c9bcf086c11a8de69607135c77c42498062) (q (ReplayFast.packedGroup 6 0x50445a867f063622bc8988ff6898b077c88444b3903a077c1a78299201e218a233c80302861ff437680f6828703dc1ab848508d21f840a18467068a408c259889510ee219c45980c506c205847fc8403114222dc347818a8967408c259885b1ff20a6444844b389660d3426288611ff244e2262c33b0c1e072c2018bcf14ca286c2a0876d0476185413580a3160112ce1a288571ff221ca233c143068a12140e59023004212ec1c5838d05d20d8c09f834d096613144358871091e03142018a650ed61aa40af816310de119c330866d06f6083c5fc44c5827e0d8c0e584692046058419d84c511161a1477680e51e39131619d8161027e0d8c17481cb004212ec24780c50b9a1aa40d487bd0d9a1c245808169014608ec1358541041e41a479086830d0a22ba259c1cb112a21dc459848f018a058420185cd0eee2d8c45c4143890a408c0a180c51011050e81184b3068a12140e584690286205c40188050c1e0cec0b0834d1ff20c741bb88111026198c81f8f3a8287408c25983450286058440244b38912123c4454143a046050c3bb8809102e2b1c408414386c6072c26284b3098212ec36d81430e752ab63398280924f0e2c1ee47e189020d5a24dc141113512163f984851e4a1fda242c7f90d1e11a424287d9039e408c3f5840109361dcc2b4848f068a1f841b0892714cf1df42f387ec924f0e2c1c686090c1e18443fd87ef0d2e0d5482a8466914b06ac1bc4485a0461fac247846907160e3437687df06c61fe434585e91ef61fdc2b48401114a1dac3bc8609217e1fbc30684850ff5229634584968ddb077c556435781ee1bb44528699124e0d5c3ec831d0ff222943eb831b07121fb40a087f30d16408c3f5838b14ce06ac23087ef08da058c72d8e5d17220fbc77643578fbe40443fc88a506ae43143ec87ef06a21fcc345900f035e1f5c76c81fd20921d5a808c7df0ff222943f987fb069a404480787d9038e06bc3eb8f271db21dbc0fe86fd208917060d785c0914b1fe43fb85150ff21fdc81187eb0fe610043eb87ed03aa0c6c4f946ed81ee1bb44524ee99dd222c434788b49dd31a2434588ae9d9b22c44578811113614547744caf995e317431d9102955b0d3c55646ed817a249c33281df06a60dd401084bb1d9a1bb414248a581ee400c873911f227e3c9414c88a4a1b3436445948a5915e11b4452513fa006408c89b838b07b23a7413090ef95be36c2873d0e704ae43ba792c6991e4921ce14c8872a2730a64457513787160f642af9131115e101444551318806101c448511f87160f642af9109853220aa877c38b071a118422f81b70cda195a873c38b071a118422f81ab21cb19841bd4ecb86763b2a86cc46d115143161c5838d218942e685c846f08e2228a85cc82908d6209a850d065207121ee2f3887a81ef42841c580f72171201e09a843881ef42842af8469204621e43f290a110fe100c0ec80c507163c5c1ee867f0146201c07b50b98abe0f6285bc24304c9428644182990fc940ce19d9068a047160c811503190d2183420c887ca0470e241c580dd07fd201e3f28071100d40861c4838b0aee0ffa80fc57707ed05ae0b58460a03702f4801c38b07b51c060ea8f270e020bb27fcc34d063a2b2a7f7ced320693ebe7d7841e9fbb05a47ee8c1a9e0f13a47834cc786760a422dbc5b7081933066cd821f1ad1305e1539086979f11c40e78fd8813b02741e74bcb9796305c5e74beb9982084c5f54cc1998e08ac6604feb88b610e2297c2b505b914b6296852f0cf93e5609f831320813e4e5fc837a9f1b0a6414b88c29eef158c2ab84ca9ebf250c14a8a3a9e3f0a545194f078afa132c2998656833f0d640cf4efd8cc2171a770c2a902393b2e342847105213b1613d82689433436476289a5067a2862762c33721cd37ce0d786650cad37b612280b304d1169623e85a48f271e4c56f8b7a9bcb233414a89749bbb3d341a4911e9b9f0d341374b7b9b9e164c5bd4dcf9d3e164475543cd869a0f326e6cdcd05320a5c48f4dcd92820a5451c4dc1859609aa6dfcecb21c936be34b90b69b230e4c01a90229aeb364410f822b1ae936466df82131be535b625382a49ad718dc2d58cc598321752655d1150a95306684c854a982b03c40c180a8941b1e0c506439b806a0e6a606cc0d1ad6087c6d44c0d8456084c6ee4c09981208ac1098de4981336bc10f8d6c980f13747c44b17897e2c5a5f5c21f1989277e3d88beb13bd2fe60d7828497d70a2c144891c93bf23dc14a89de97d30d3c7ae4bdf808201e25e7cbcb1ace087c6c84bcb8456373a542c03501e22a125e1c21f1b992f061a68aca977b09bc04982668b47198c33985a297670c8c8508240975f03c45b6c0350102029c35786b51dba1c9c11f84a107292da620b8fb107592cb601c8f9492fb100c4be444d82823c1c2214441877217c47f58441073211341ff85670ef12ca633b8667203d2c9e0ec8f8c963b3e4c0934b17848e3b1a582c20f1ec2018c32b47378a9a1cdc3734b0182c20cec0c8415d88de0572577c29705322482376c31d041d17be2af85a08bd71c0c238860f02c205a419d906d20d23bf456285eb0bde1bb22e6c363027e1b6a2a1c5cd0a8618f256cc1b506612b4e2f982ab06092b4634590b895971a641bb4ac78806299255cc61d20352ad61aa9134955b) (ReplayFast.packedGroup 6 0x42043ec80b907b5008e1c5838d067a3c14238839706321824306845f101d00861c5838d105a0cf423883970c12183422f88a68033008c08784330d0a17241c5838d0042117c2338019016e43747c1876f0eda1ddc3d3879d0e3205ec41688a7067a19020bdc17b0ffa084418c860082f70cf436a86410632203a00cc38d0716117c34285c909120b2419a80190cc61a640bd8815101e1ff440088130c1a1d5c19d83650ad61dac3bc85e70bd216c4401417b8d320cd41c6838b08be1a1424481d51f421dac3b6879d03ba0cec0bd84fb114e214445a860d052618f43fc854101720f7a27dc1d51f421dbc3d3866309f6151430085e90bb721742d8c31d167a21b227dc663060e0c4c0a684fb106e2cf441944fb8cc60d9477680bf01963b3c4358b3d10b50776416881b104e20ac10883650c1a077200cc5c905921a1425d81d51f421dbc3d38019105a084418d86008033172416484bb066a1a140bd8f39003213ec0ea8fa10ede1b1c2d888510fba0c6c038815a8b630d940ea8fa10ede1e9c2e4801909f63bb405f80c301961fe43f5831b0c06408428a87f689f705340a58c81193a0b4c27ccadf18a112ee19a84f9100100862e486090cc200842308467072e0cd425d87fd10020cf405b84f99e720a2c3eb44bb8b9218241cb83350cc21a1424481d51f421dbc3b5876d0f4e1e7431e854109760cf405b84f910a23ce414587f889f31a142e481d51f421db43ce863d0a821dbc3d385c90636180c2878f391f0a006465782d306ed12ee3368609105a206c1b282110c021de42ff83190ad6143c05b86d1105508462f38824804319b4304868509120e241c5815f036e0ffc01084710ffa20b440d8825104607541b281410bce1302010c1ab0cc218242e48397004202dc7c1833d0ede1ff441688250f4e0c642a24021866a008425d837905a60c741088f39201e00647918c5c898315bc85142c987160e341cb86090c1e1834305845f10de229c413880f068619140908e711cfa3a1c4f4841e821f008c241811f021d008e2198023033f04d4087c0bd033d008e2e4838d086e008c19a82c3059e0b242338d5d1a3a043c1cb860d0e9e16c21cbc6231f5207543fe42c98d0a0e2c1c6846108be06d433586090602188c412881d0ffa20b40a085e7062607547d540238d0a0e241c5838d004634dc69a8ae91a7634f423890b90ffa118422f81d502be06dc304866d07fe2094064882280471a142e4848907120e2c1c685db08ce35746a28d531a9a008c19083970ffa209c0ea860d1f421dac3b6879d059218f21cbc3891a9a0e2c6a98d45071a357434285c90912073c7d0876f0ed61db43d3879d059218f432d860d114e180418d880e85932bf4316852509b22b7c67982c71a3a07ac16484f909f61de2011c4671a8a1a142e48023098220fc402881f10de07540b1833d0eae03dc3b6824f0c2a1e74686818d072e1f9241fc4671a8a008c260833901ee093c68683231a3a0b1c56f8cf28bb71a141c5838d0832118422f81ab0cc2176c19d83390ffa20b441280b7028207542f38379060e3eaa2edc68510ea201440f886d0bce05040ea833d1f56176c05b48219cae2b7c6c748078ff605ac44a46e78b661b9a3f2c63d0fc3183c306886e8f9f0d7c1b280f7109115a62b4856b0f7b222c81188488e77120c240882e8c83183434386408dd313742d582a30df21e842e946e7821e1b3619182a50dd21b9a347c0a3124d17ae3429094873b043c1c8871d0e521d2434e83bf073a41d22f1c2a705fe0bf43358ad88bbb13643d444c989b2152477d87a8890b0d8c1b28832816f02dc44383578716159424083d882d70e241c590e2816f0d5c41080bd016e150449340b790fe1a141ab8821090a02dc2ee816b10fa11ac2f184c90c79178e2ee835710420e342e488068bbb0d5c241882089931eec3b98496816f1324441887f06ae20841c5814310f2100c3f280b70b83157c1ee44c98b0a03dc2ee44c5817a0f6a1abc35710fd12161c5838d0c1e40c21abc357110a1a0443d80f7107e0d941c5838d0912073c2388fa10ed61dcc3be906d20610d5e07b883f07120e2c2b3856f07ee21e20a1c3890716407a07bc35701ee050c7a08887099221a4307882102c2131424288830d06408c43c8569091e1f3c138837f017221fc0e78471080244cc7958a1b179e1dac3b6823b0a821c0c83686150f3a09a413583270bc62c042f582cb020e00c442c86d72051132607b814306ae3d042628887090a220c410902310f20e341c5841910fa090c1a480b910fe09ac0e784010a822b52262c0f702860d5c7a088871042034419a833b10d23f9c121827f0cda0cbc15384c8896702e4132448586ae03dc0a18f41110e2084242833b1f6a21a2242c14301ee0d5c7a0882110fe073c7df823b110e0e2c1c688851e4e1dac381848502d221f420c8868890b073c793876d0f3a11c4342838b092a028c8504467a172436441743578aca445c07b41439fbe03de07b83570286119c1748485204612cc2628f7b104620bc41484030d0a1ff4038830f1ded131624284c5221212141a790231eba3ba41838ecd22620a6479988b4898b121414c8812896712cc1a88697004212ec2e0837a896712141a88697098a0dea233c14301ee0d5c2428467204612cc18e8ff9053220ac44e8fa300e2))) (q (q (ReplayFast.packedGroup 6 0x73c79341238cd6198c1a188a5066102d600780b4824317a409f86c70dfa1e9c0ab82ed0c02047c827410f8a0a3daa07cd11109de110a07bccd91cfe061469c40cb839e07340e5891a818b3e346f240c39fca06dc3e040c18abe099a05bc66d0ca1008e3428fa0801f0d5c007402189a62afc27a8fa680330d2415382dc801f003c00c88290906406a00cc00f1166003c40888b100321fcc010884902d6222c065856f0045008600c87f30d02072424d87d306fe0e2c1c6902301ee222c19e8319016e123c60987150e2e1c4403686c70da61c3c38187bf0242048c06088af0ad2008c0d280c70d5e030c451841910e2008483640c388de3cc48608190818303dc19e817707160e347df823b01fa05a405188710832119c7e088a28033126c1c48019004619742b488af0286222c2b7884901ee0cf418c8bc91ffa304a05bc3191835008e34081c909361f3c1c5838d0046228c23c846108be057c30490f71135008e34081c909361f3c245860d02c606a43be80218bce226a00cc0c501861ef2007c13d0042043c00c800f004603dc05b84710d0a073c7d0876b0e061dbc363817709120dfc06088a70fa221141b2812d023e048c0a687e110de0cec193816902c20e5c2d5823d02760d3435480f901861fba0a6c4710d0a073c7d0876f0f4e1bf4363814d10be41147ca82251cd105361a1831d054e0b82096c47106362ea444b40e586763dfa060c4710d0a073c7d0876d0c2a0e2c1c6841908f210e4230845f023e057c0d58661031e0cd419d886d06f20c1c5d4402388e21a140e78fa10eda18541c5838d1e0a0c64453841908f221d40968438801f11c434281cf1f421db43ce876b0eb60dfc30681631e6205540908123001e02dc1af833d1e0a3c7432183190faa05ec36b80e51dd5003e007833508e21a140e78fa10eda1e7430686430a82058c3478f1c801f0dbc07b8155023e048c09084710c1a1a140e78fa10ed61d6c0b1844f1e621dbc3aa848906fe062c011818d090a053405f81a7010e030c06280c10f9a20cc420800f0e0211043a89074831b11c434281cf1f421dac3818ff9063a0b8414f82a7064e21ca0a6c1cf08e21a147d0877709121734242818c80470dbc07b84710d0a073c7d0876f0d8e1ddc24480230fba078407c83750b9a0c744194023824211c434281cf1f421dac381876f0f4e1b1c3bb848906ca077477685cd02820534011841d0ea21be415183270fda3ce433186610bb5077606580bf07120e2c07c83f90fd503e60d380bf03c202e407c837500da3eea0c5c36f01ee21441b2817b0196030c44986ff0ff105ee7768141113d05560b184710d0a073c7d0876d0c2a1ddc24486590dbe03dc05b833502aa21440bd87f901860a4c2e688b51ff221920aac4710d0a073c7d0876d0c2a1b7c19a8659016e03dc0b1860d0ede1b1c0c5815503ba04fc189815683bb121441980c3031b3bb40a0885c82ab1a142388163039e3e843b686150cb203dc36f860d016e0cd40c5818d0ede1b1c7fc81dd028203b40aa41dd913a0a4c421418b8d0a3e843b786c7031605ec3fb8acb1ff20c1c77187de83171a147d08773091205ec3ee83650ad6299a0bdc1e10d0a3e843b786c706ea0c1c18e8157175204fc42e413d8042043c2388685039e3e843b686150ed61d6c3b98019091220540ee880f0c1a058c0bd844f0fae062c32c86df01ee02dc19a880103c204f41b288130ad60dd43be831d0bd2200a0c5c81508e21a140e78fa10eda1e74084818b066a0cf40c180b701721bfc09e8809102610042a1896919bd062e34281cf03163c720eec38b071a106423c880508720cec0b0811f031d05ee2388685039e3e843b686150c1a05ec051818b0cb203dc400838b05261704409418b814611c434281cf1f421db43ce838b03064194321417b8d0a3f0c19e80f7016e200425d82930d32204a087c019071a05ec08787fc82f700641c6817b021e20b20bdc1d500421a1400c848907120e2c1c6817b0d861b1c3a9876f16c63e842348439026a084485c84190842207c411906d07d2110c412417b804200641c6817b021e07543428389071a084441281412082055c036811f087211a47d0876f0f4e417c302417b860e0c6407b80b717d205ec1e687d882f7206c183834d15960a4c415410f826a120c21c40238b5a172c300402180421cec1c5838d0046058c0b088a9083221da011c81703aa22e4345802108d23e843b787a70d8e1dac40b810f11721a2c0ea84891142008c42a80f70632410411b911080470d9435480c30196201a010c81711721a2c00c838d0872047c09a882f00421db430a9003105e008c0ea838907160e34051818d08da119c05c909108c2117c3fd8877036e19b41b083ff1142225489b80c50315008e0af816308c222a2010c68b03aa12241c4838b071a1d5c5b188a92122118422f88770842057c3048361112a0f641ed90810802096c45087fb116e05042f38fbf0982215200cc38b0032120c2624019803222e440b85c9105e10cc01080f710aa05ec3d5831b004505ee34581d507120e2c3b9875711521184210815f112a29f4087c1411141008634581d506320084011c545114100863d587ad0ee61c643ab837321220cdc43b40198b920e2c342810f0866006481180f70042008c3fe821110460c6430087ab0ee6) (ReplayFast.packedGroup 6 0xb341bd430d9d92422c4f3906113b50a3e035861b0aea066433786750a321304143c42d03cb0aec2e3419980d615942ff84690872192c17283350c360ed40d981c300d6124c26183d501f606ec0cc865f0cee0a1c0f28675037e0c14209850f060e0e7c2af834d1492279c147894b08d611b418689b0873f12441cf44c380d611a421c864b0bfe0f6c13182e4873f130c1cf8a51136e2952261c491092624dc530439f8922179c1cf87530f4a180c302868b0c62298a1cfc55d20a6258a0f2c5ff1646084c5a6406b8c36079403583af17c501ae0f2861b00d60ebc5d8406b83ca186c0358635075e2f82035c63d09be427439187910c8a186c234849f073e10e41d7806a873f11a43258ae50cb60e7c32e83e0893f137c7ce41e58c7a191430d84690732079424f84df00d62bc421c909d0c9619c42d58ae480d711a41da806b07c20f6402180950bca130c341c131004919c626f86a4893f186c24f863c83cb186c31e81e5093f2d6c1da82171561079631e86450ce2138401d83950e3a0e0c0f284690c6a2d5c58384fd085a303c2d483e1093e0f62338cbd10c6a2f3231ec6450c3617fc586863d15b9196e23483d88c7b2ccc59786350c7a135c32d83af1635197625f85e48cb7196c0f3865c8c8b186c2ff864516662c3459784d703ce18d432d862d075e2c6c32ec38309fa3c22316c5a90b5618b4592465b8a4a149c58f865f161d191632284db09be3082322c64515be2f4232cc4690871191608f846916fa00dc3228b4f16ae192c59d85ab0f8e2c2c3d04645806e047c30d84690872192c1da8217155e2a6454685ab0af519062488b7f21a6303a31fc5d5094e3b6a31ec5a70b520e7c592462d8c962c4230dca4d0c27087c029460b91ce237c23588e08bff19d40df82b9060a0c7c33381b305960dea2edc2210111175e02780510741135626884d5166517062d485ab177e192c5ba45b388ae3faa2d8c44f09dd15762f88f5882470ce438d401f863a048c59e83010cc2007a259c695096502d61ac80b48967157425985a08b5b16ac26b86370a4e17543cc8edd02062eca2bec109083915ee26e86350d4a3cda2bac017069a15d407341a388de068a2bac57505121f8a2bac28b01cd01ae0df81c300d515a60fe8f690a0a02222acc0db0049068e0b18fad0346306a2a2c72f0749150e084841e897b12f4282850300d60092011c60d08d61de43b58022801f003c6ee44fb801e3c1a27ac00f1eed13be00790368997003c58b44c7801e44b20b3c00f02cd13160078ff08983003c2ac44bb801e175a259c00f11f9126e007857a890b003c852447f801e202a233c00f167d033e00780ce88c3003c823445f801e3c6a227c00f0af9110600785748843003c7634419801e184a1ffc00f1dad0096007802487d3003c26543df8b2243321cbca4701410e360188eea871713643e4415582aa0f721c4c463154d063e0e7818e831b1a2c0c6437f806a0e421b0c09321bd05ae263816a86bf1374555435789c22a5a0edc6991e2d074e0ed81d286ab1a4c870404b80962bda1a8c04b17710d3e0258a9e8633012c5fd430b80962fda176c04b17150b260258b2084db012c566423d80962ffa108c04b17c9077e0258bf283bb012c60141a780962f5206ac00f04e2039c06a41a589161c2a0c8c36316e502b618780ac831f1a147e4418d862629120c5c36f061505ee18c8c1282d717cc59b415f83923c9a0abc0db21e501967d8806482ab0f8423f83ce82430c4c090876e829b012c5cf4143828622040738271221d050e14480e6818316cc3388b40802f053400b401f835a0de200bc017018207b40f784b517a5005e00f801700f104ee0a086850636179c35b90410c723e6a060c1ed03e20302073c0e703de07c479080e70276181c0aa815702861fd4201888e82af07bc0f684b51b6505560738607115a0a643f8414381ce04ec0aa81430fe10556073813b080e1014444414388021fa209dc0dd0b062622073c13b0abe431c05c87db01ce0a5441d413b81ce20ec14b884a81cf039c429835503da07c42b2826681cf04ec0ab881906a6077c807884b0d06039c0a188350c1e05ac31f87b90ffe05343ed81d102be055441881ed0242213a0b5c1ed03e2150405e826c82af0d340ab415f82aa20c418787fe82af050c41a860f027607b40f8814d04ce1f6c2a088471292157c4254155863a07cc0f7815385fe0bf4331861a8277054c183833503e607b418e883102aa214c09d811f0bbe0b920aac7ff109e0cd40a1883503e6007c0f88017067620640ef814d201e1f6c03c884b096a01c428a8c69064631ca0a9c335028620d40f981ed05be0b742ef8853067604d440c40e783e607b42e480e7066a0b7c18380e7066a17240f981ed05ca0c7408f883102771ffc09f884f066a050c41a801f03da07c400b814d0fb601e4038813b0d861bec17690450646084c621414d83da07c4259413b83a201c40a940e781ce20642e481f303da0d3c09a82e481cf17240f981ed0276214c3ff835105be0b94183831d023e20c409f8f3f0ffe050c41a801f002e1f6c03c80711526039a09dc5c90ffe213c1a6831b03e607b416f82e50276211a0a1c1f303e20d0c09ec32d03564394197413b823e04ec3bb81cf1e4e213a09dc1cf0e321b2c60d883b063a20c477187fe825b)) (q (ReplayFast.packedGroup 6 0x1ac01b822f00a501ae00580370b5e014c035822b1625002e0058101006e04d420a812702a2014c01c822300f5002e0808037026a1054093815100a62a64111800a826b04d432c864b00d60b8a09ac037024e014c1118088824f00dc0298127043e0222093c037082a014c0358b85157e1c8c3c88659172e192c5b887a30b562b043e38b9504c20b8a080c03700a608ac0358037024e0224080805304462e12093c037026a06742d7810100a601ac2348b8508722f443258b750b560b8458a879f1e9e049c0c2825d159104d658c8101820200e401b819d0269040601b805309a6040409a85af033a01ec0be8b1d02ee12444c0417d806e014c269806b08d210e432582231f122dc203dc037033a16bc0358469011210e4005807b151d002e01b8053001625dc02f80b902f904d60358b13006e0fc2080c03700a608e401b8101033a014c03582311625040608f8101026a192c01b805300d606945c28b7109a63e220d2c037030308e4029413580d600dc32c85db171d040601b8053023e104c32c8225011103065cb8313161100de1da80c100d62e1454c8037045a2c6201bc037026a10dc0608bd100d62e14234866f037e199c0d981bb0cea12440d282c505ae0c0c5a38b7506f219445cc833105d618e44e18a0108da267a060c3b50302040401b806b037e199c0d9867504c6069418180c084c708cc54341a58a0a07bc216843700d619dc33781c3037e19d427382c50602171c7b083e9048e195a0c5c103054506061138101806e10dc0358b9709ba10b45c783b5151e1ea43918791220a18e45c182d704522c4a01bc3b5006e06fc035867508d2062c21c864b060206040e18667036606640d28ae715062be41be810101e6241a0d2c64b082601ac248849300f629dc5cb8b7109ba3bcc2d587a3020e022c7c4871d0e4e1c8c2bd8ac102061e445ca83d5171a17540d28b8907ca11c4521407b8c96124403d8105020e109c5468b810b4e054426e8ef3163a1c8c0bb879117ba253a03dc26300f61ae438e81291de60c4e0a88ab084c72a345c081e582a2434203dc10303ca16ac03d8b4a83cb2ac40a883ec80f7137477990d10e460c4c83f4037837e01ac33a8469031610e4325830103020e0c2488493170a2bc45e88b7503d6041c2d5803703ca2a64028815102521ae47a7869d0f3e01ec3e38bcd225e2ed4041808d1592096c5b041e580d62e14087821b168d00de578803700622c64564825d05c1062e0c583b50333066401c802f15050666578802b1531062e215818100d611a40d981bb0926062c5c28af1177e04240cc8b1905b2066c5cc818702561aec35583b517762a64028815100e62544201894c8333062c0358b85076a08b454c418b885601ac0c5819904c6138484e871d02060ed40f28391089608a4547444b89c208b427b82c315190e465c7822d1549098e2158b2515ba04240358b13076a0e44543872702a242d20ccc42b15be06620f2cae7045a2a0a0c5c2d9072219bc0dd85df08ca0b1c0df806b0cea0c0423481b30376066c33383790e4e1b0438e8749085607941318afb15da2b944e190a708d611b40c589b084c710ac2258129025605440c383b5152907960358ae71706112c0c3808a83030ebc0358b871762079421b842b15e62f6401c8109030241ec1d78af300720e420c0c3af02a206020f2c3af03ca2c6c5d8806b170e11a45f184dd04c610e4579864b1de62ddc38e8723020e16ac081879121a22d2c18985d284c713741d7842d17b2098c1ca87230f220b5c88286391735098e1d7802f0301079603583af170e08b40c0c3b51535030616b818081633df426085a080d7098c169806b08560794167819880d702c403581fd04c602242728f7d085619bc33d86670ad207bc23480370bb20af416784c107d20f6428f865f13fa2efc5ba8b99179a2d8426d8323018102c613182d303ca2b740f280b104522a0a131c0b1092601ac1d68263076d112633b81c313be111e1298656851f25e41e7426383ca11a4058806b0cee070c24884930a0a098c1ed8aa70cbe006c22342638a0a07f4234826307b23dbc1308585051e0e7e1148adf15310a3e599843b150e2c645918b1f15ba3bcc1f280f30b6d098e33b86670922124c04a83cf07aa168452c41e5816201ac23486770cce12442498437085a079413185a107b20f8452c844884c701ac05884931cd5079624983ad076e07bc33786750a0a3dbc0f284c0816301ac0fe83b5011211a413184391ef200fc02f81ef038606cc07f80b10d05098e03581fd076a014c1d0808900be11a433b81c30922124c216841502fa00f403c80e10162098c1ec865f079e195c25b8fda84c709841ea822b16662c645918b1f1de60f942c985b682fb11a40e181b30922124c553801301fe01e2035c28f04c62934029806b0bfe0b5415e8415043211a458c8b1102fa134c1c780391e910c3601c8b1c851f0b3c0354263876a01ac21584370bfe0af4167819904c62d1c10b8a9884c7427c01d87270d82098c147844b21090a3e5a182171529098e5708217150506662348add16322c940be8109011700e4045406b838606cc30d806b076a0402035c28f033201ac2348677038612442498285061a00fc03c801b154e199c0d989df04c60dea186c199038619dc142828f023e0c1c33381b3061a) (ReplayFast.packedGroup 6 0xe4029902d0e3a1a7c1f3858b0a2a2cbc10c83a101120f9461083a52202001c253873080af040401b803900a640b438f873f00f6164c10f83a1149a0f9420680e112ed002608080370072014c81687270d6a058c00482610c66020c59a40099306014c10f8a73020200dc01c8053205a1c7c39f87230f221c74394869f09a60f9c1d0808907ca2ccc1d2862d000e002402b8055220217541de808b0a2a17ac2044163806e00e4029902d0e4e1ad40b18983163d058e080803704c20954319839b16c9040601b807b076a014c26983b117ae29ec036800b0f0a121c21a8af9007205dc2198429072a30145fa871d0e4e1c8c2d481090d3e1d243608791083a1ccc0958b15220a10f40b181c902b61b0c3ad86a91faa01541f7877480d7017c7eb40378192014c1a5800b0f0a00dc1eb806b0cee070c33381b304aa03fc12f865706f6277a035cb2900f500de5dd803717a2170403d83b100d62ec40808bb5179a135c29283e500f619dc3338493076a014c2cd83e70b16223436e85450d4e001c1df4101977601ec1d8806b006e2f442e0800b0f0a197c1e88b61179a149c1da805307ce0dc450640fb82823fd424c40c9876a01ee1cf807b00161e14064843515b9032603d8a870192002c3c28151006e2ccc2148b1921ae2c92064c07b073e2c6403d839f150e040455b819900a60ebc58d805102fa2b741c0802914e6002c3c281c30366124c219842916662c9426e862d146204247c891010e3a1c9c39181e9029e1d243608791161e15f420f8ef1220a197c0b1860d0d022c7c59180fb0106032407787e70d3906660be8add070200a4539800b0f0a175c2698199029e10cc214839516662c9438e87270e4618b408487290e921b043c891010afa107c2ea812b03d217ec0b1860d161e197c58f80830d3a12a40f383bf019210ea0cec0ef0f9106062d4910682030404550810100f606020ccc00b0f0a2c642698f91164a10bc3258b33180e2c420c0c229164505f600584350f0905de00587851f222fd4217864b180a301c5bc4101820204d454e807b04522c7a09ac00b07a61e12080c07b092604041db8129875a2f4a080c07b02022a641148b18820301ec0808adf150d040603d858f01e60ebc287800b0f0a124c1148b1b00a20f94491892512520f5c2f3868b0c0a2cbc3d5838b0ee607547d040e989621472060c4910b9d02c60058785164a10c456e407b80f6002c214878480f702c403d8b8f006e02c403d8b970b522a3c0058785086a2e14573819909ba3d2c51881090e3a1c8c4b487490f2215f42ea868101820e643ac822501f103060058785006e02c403d8b970b522e1426e8a8f086a066451887230f22175457381090e4e1b04095871d0e92150c7a5868102c615f42f389690296053c38f873f170e0edc53b800b090e143c3028b8d0f561dcc0d48fa101d20fac205407b80f606040588677037e199c0d9867509ce0304130837d0b420c247be8302818300dc0058785085210d4060810100f602c40e181bf0cce06cc33a80fb025203bc4678311062e22fc4618529060104a65598ac915b642c40f2410195f230145fa90d7177503060058785086a0664214807b006e02c40a880c115e22bec2d4831b1e9501ee01b8ab100161e14214843503322a645528a8309ba04242d48969063601ea058c2d3016204040be82d10596002c3c28429026a2f42058c10102fa02c4029800b0f0a19dc337866709260b2c1698bcd17322a643278bd10c6e0f4c2cd8bbb176a162c0bb8a4e820302c4029819d02fa04a4169800b0f0a10a40d28101021208dc552410180a6134c0ce80390cce0b4c16583950e461e4439386c10e3a040c051838100161e1433b812b07a6166c0808bab181e16a485682a505722dfa080c7210f0e04045f38ba317ea149431b862a82031c9c360812b0e461e4438e874907ce16a4581873302022e745d084950a4a162c45584aa834b002c3c28ab118421edc390878707a630145448bf0825302c4029838102fa0f9c0058785086610a40948a7f15b62b5c56787b70b521c741b88abd0cbe0f72094c1290cbe02c4029817d0702002c3c284330852069438e823707ce2ac45528aaf151616a41b841a58f6e0e4c557412981620674029817d00161e142198429059600e40d285d70f6e1c7439386c10d6a06ec3a4872909a600e41f38a7917562e745d68ba3217a020c29285a902121d0c77887330afa0e1c88081290d0218a40e4817903ce03241d0417d8162067402982d100161e14243854107a20b2c13081990c6605f41c084d3086610a40d285d70f6e1c7439387290e921b0435a81bb14f22e745d68ba3010616a408487431de21ccc2be90d122021a74340860d039205e481c814b0bce12a40f387bb0f661de41df83a107e606a20ddc183025600340eb41a5952a2a9455d8f47157d05f60d981bb032e124c005878507a2014c0e1863317322a645da818301f62eec07788db02ef08941f283c081630b2c0d982b905a6139c0f6866706f602c209acb9915e22b245e68249177d02c600587850cee19bc0df86670cea0c7c21483050b8e141405841278aa21682080cb991e962eb203dca991e962ac2035c38107062ec201bc00b08661e12005c037086e002a01bc00b006e16bc02984d5085a01ac03d8b19164a2ccc2d4889880f7))))) (q (q (q (ReplayFast.packedGroup 6 0x16ec27e45899c1a3adc71985ad1d7115f6180902b07fd10f621e81ef05f915be01280cf072d151e84c85468ad331fc1148d8a8abb165c2cc8505012515566c3822b1c99154664882371d11131681584c48a8b31e410e8dc88a870abc1974539a17614be1da8fe8867b393411b8c7886730cf419c452d9b92087c726452b9786398219ec289067a0cdc4eb43398512264c19c899a8a53262c4b9896f0c1e11ee343847a87df0fbc17245179e9a2ae47b8441588821052288c33b031d14262708c45043a359a27ec5b9023913de2bc8ff289c3084c114822718ad015e0f7866b0736015a26fc51b07d1136e214843502ed06fe0df83e889ab0aa418244c384562b7c72c44b1882e0eda254c61700a5117e59c8f00842b085411682211ad10856623821518b100860108e7886ff136488a8548837341bc1d8850c80b306e402c40c180a603042d9845e814b00d4052837e892b0c7c297414989a61e0428b407b80f60522249c30305720c12248c713155500861c18e6f1bfe3a0469c8e851bee008470e448787fe0c7a010c527004111961e7845907c10e8e1f2840d07462d52151cf750545117e29c862481270dac1f4839b012641e2229c2bf05960c02225c2a706091126058809305c9111e180843d0cc619cc76a443d87360c0221dc1bd0a9e0a1220fd03b1db1107646888bb1196231446088cd0802286a20ac53f07d1102e345868114d9102626e84e1142a370a1fac2b7059a04721f9c51108e211ac4dd43f188e226aa1f7c9a108710fb61e38ede87d70e6c02943e780c6083a008c01b00210f2e18182b70609039e13880e706da014c142839b0a12083a189c42b07110046008831287832fb449643bf83aa230a1dec065076d0ece078834a874b12fc0b143a188a619321cfcf7107b10e6e2fa85f307d10e464728913127a286c4a24387920a23345a2893a86fb43c45a2412b8bf204aa1bcc37506ee06bc806434b91c6244449d818f128508be1a58cd8804316ac0104087829a2b0c65c8cd319ba335c664822f010d0d2e07880ed19190d0e00b869509761672198c1fd0372024c17c80e107d10c4e00e84c6833706dc0d7819a85d736942c98da88293052401b42918bb20b9a131ced3076d08e61158229192508be66b8cd507ca3362111c1150049086602d8f12838315bc1fa41b18362070407f41e98cc619cc2d041e78c7618e475f41e591ea0a2448d41d7894e147c20f8445079d07162c8872a83870f2c01241278ae6049a0dfcee5079d02460bc82cb012106ee01890c9015106ce31d854a834b149c39b41999f96434a0bec0ff148e04740674179856e0ae4137416d82da00920bbc1450239007e1538343003d058e7b8853307b905760338063006d04d620088ca810f041c2d584dd1de6434438e87270e46040c39486c10f222d2c1528b550ec241cc2ea813f02c205a40e486810e1205740d480870779015626e80350b560e0c0838ef3180e043c38e872303923d2c0bc81030f222d2c15285d5027e183c340864305221e740f480550db1044e2d4857c821f1d847a38a3082131a2c7348ee71f290406307833b0c450026004901c81c3002429640c98012044a047c009011d030600485bc816300242da40a7801225c2049c0090b7d0226004845e80f700247c7405980123da202bc0090f95014e004867c806f00240e2403385120a2c48c4003801a000c053400b801207bc32386490aaa3da41f440098012002c06480328017015c0298009006e016426c84dd00162b741308b068017002c13085ec8017002c3c283d7165d0166004800b0f0a016421a841480b301ec1d98135007a002408080370cee0164087806b05d2022458d8b1f15ba02c41c783e50e3a040c39482a316aa2c4458781150126131a044c07b00d619dc0e1844680b301ec1d98009018201645798089163503060048ae101122c3202cc135001213f402c826104a60974070810901122c245838ae315da16b406041098012002c3c2842f05b62bea070c25d04a604d400480e1058e0b6c5728af515c61b9c57640e184ba094c1308009006e0e040448b0715c62c242c48aec80b3040401b8b1f071e3c3402c4089826a19dc33381b305a209842d0837d133a112202bc00900161e1421a8ab280a72b7c01b4009819200dc01c800b0f0a014c81687210f0e00241dc865f07a20224111821900ae00dc269810101c204246108b9505a62cba070c52b16ba0b4c58740898012002c3c283d10772040401b803900a640b4390878709a602240708c210a5604262c58f0081c3015c01b803900a640b439187910bfa2c542d4810880af0024005878507a2197c01b803900a640b4390878700ae0384084c00b0f0a00241e88101006e00e4029902d0e3e1a8426983e70a2e44042c585ab0c81038601b84d300161e1428a842916ce3c04607405780120ee401b803900a640b439187910e4e1b0438e874909a601ec03680e08013040401b803900a640b438f86a10e461e4439386c10e3a1d2426983e700f601b400587850012015c5f7858b0a2e184c0448bf10bfa10a45f380e1821216a47788733220a3e442be81c91faa05047e3405780a601ec02b80e1074208641d88b1a81c3002402b8163020200dc01c8053205a1c7c39f871d0d3e01ec02c83e5149a103402f83dd01c23e7a0b1c101006e) (q (ReplayFast.packedGroup 6 0x330467a8183014904b6294812d01e22faa096c94311c61074380890482030ec400a806d03fa41bc7b58345205e12e415a82e50b92410c096810103460a641c841a38816068c0d882990816107449681c918a506c60e7849d0a2a175a0d1c1a3053223820d1c299083a40f446a41018346271450b8a6b020229c20d1c40b070e27fc30087ab0f4a1dcc3818b27036a068a096ca49025a102c28a8299083a1f0c481840111fd04b620589ff0c021eac3d287730e06068c0d8812d036b29b40b48a12825b100c0968a4e8363250c096893a834726d44719081137d065e24d83fc831f113c142413980b604e400883fd210e2f6c21a8aa6827319cc336842d0b8d03062ec84f480af002c02ac34d04c9002e02a805704be13ac020825503da002c1d8852f0aca1a6c2ab806d076a01d45239059016a030402c83090506213429681390a863d9427a866b0cda143209cc309143214ac19c828d0b2625644f081091395030682c805903622aa4802843d07360a9c154846100a615bc1e4862480b31e547e28283200a113a02ac05705720b44169831f060e097c275804104aa07b4005852f076201d45239059016a0cb42ab856507361a6c24980591296291c19685411f8a3ec42b3866d089e171c2d38413084a00942b783d1079201544e18a19052e447417580c10802145474e8d5522023ae202ac1a3029a0a5c02a8ef901830bac1f88515147901667ed84b900b2189406081770b6615ba060c45b08aa0f6a02bc565001604e402b80c1002e0ed405a818f20de2f2a0c7c3b104ca090c81783090a5e155450c89c3052e447426184011b15030612c800b00ae0a0c09c83b51795015e005813900ae03020bdcfa508cd03061328533002e158c1cd911900be01dc230818f013e0b9c21983da80af04e4005852f0ac6155c02b911902860e6a02bc5570ac60d6c1a482590a5e07bc02f805700ee41642309005087a0e5c27a82c305820f4428380c08273002c09c817b063e0c1c1328533002e158c1cd856504760ec42a0852f076a06d482c80b521da091404f898515a6252c42683db09ea0d54234850d1f42159c3bb871905ea0a5c17581970b26375217ac35514320dcc4d78a3b1d96282a0bdc31f05e2099402f801700ee063c0bd41b580ea01dc82c84d5004904e618f800b0a5e0adc09c81430ac6155c1cd9059060904e600583b500ee155c18f82f305ea017c0f7835b06920d6412c82cd056e0b3c19a83070a8214bc4a581391fb613d47e28fb10b4e159c33685c7082610942b7802507720f240d181b5052e0bac4d68a37141228d45168fd50d0211bc7e9903285d71dc42008a251352144450341b58b2608ac28a82eb1ec6440467841a3836a068c5198a3b0a22282a0d1c3f514da068c52f43f587e61c6a0dac9c7137e26bc50883f308f5065e82c8ad3016a158c27a839b0896143450c849b1b6614544e189a70802288a0c7c43507b6027c341417b948e005c885842b086605dc1ed8141813e009209cca47097207bc34d80590c4a04e401283c90add04e621183f4801714bc4ef800b00820954070c9771f31002e0c783b501c2002c5e540e18a5e277c12c80e1007e3de47cc40e1831e14bc09c8309018a0d6486a83350aca0ed400a854100da038425c8f6b179503866e68f190b9203840a0813f17260a5c4fb41398a5e03141ac90d5066a277c2b285570ac637342ba854100da0e6c2b085ff040613d42fc900505c604e42e4831b01c305ec0ad40c186d61a6c06084388017002c070418f831e13ac2ab83c0831f0c7c18383b1076a16e42ba85410a5e01b40c789df018a37342b185570aca0e6c2b085ff04ca13ec12185c9057a0c1409c81b5035a065c86a815b0d921eac301817b0a2a28620bdc17b0d8a2bbc51d45ff84b225541e5418f863e15d42a0852f13be158c2ab8565040613d418f852f13be080c17882f51ef20dac1d885b900da1a6c0c78265223611220c7c9df205e0c1c19a82cf06b20d242ba818f07b610e4553845d037d063e4a58dcd203211a42148479031e171c30485ff05320a5451d8fd9146517fe14c80f1052a302a13cc20304f10a0e838805f20de034414145fb84060fa217cc39b0989038600a8f7920de3dac16e84b9216e0ad2005c36b0b7215d42978f79221616fc16e84e900160a9c17c869b01c20fa410190868bf30aac27a4015802a3db227dc0170736442c17282a70556421c1f485810a1909e613c84fa8bdb14941bf45619ef215822f5c4c120c515862dc803f00f2131415d8b6a801715840054397819a0e5a27dc5df09f5015e3318056821f00e408744efa0d613ba265c4af099510862ef84208a8718742a1440b8d12102a2f2c1cf1e51177e303857480b307f402c42ef862a0bba2edc02f0e8d175e344904a8ba70d8c56845cf86761ce2230d02b08c112ee00b84ba87f70fec20b45c19bc6087c75843c18aea0c7c1cd83c080ab39c473d8e211d1a336c5d280551a7914a66d98c0d17d60d5c54243c1863e16e42ba804112ee121c249418f9296063c29483c11235063e38d89091242063c46c45bf85560b722dec31b123d16e60098f5681bf037c01b45b79342092c80944158a7215d420a45b58f2e15cc220834d201e09bc13381ab1572402a2d7c3490b3b3d341ee446588ca0f722cdc3dd079e163e23c83e089fb) (ReplayFast.packedGroup 6 0x1742ba82bb063e005c2b08ad301c109e601e8193032a002207fc2bd09d9038682d85ea8033002c01e807900b6017c02e801500320384181852f13be09fc129825704860b9c16e85bb09290066005803d00f2016c02f805d063e2b4c0708019092614bc15e80ff13be13b412d827e838702f400540e1801600f433985a301c10066005803d00f2017c02e85750032416c260859e82fb14542eb8b6282f3355c10f8cfe82b333447298b6d1bf9054e34b84a882870acc182414182b207547cd4135919a04d4462409787f20fdc81781af037a025a068c31d01a103fe03c805f00ba15d418f8ad301fd03d6660822b0426375a073c36b07d501ee73f8ce50306355202cc0a501e901067f7902e807f39fc6728e9d1aaa3ae41568e32802f00fc15d80188017005c02c83cd01ce01041d883b5002e016400585b912ee01e41a6805b06ee09ac1bc86630cca01ea073c27900b1034626281530cc60afc1bb40cf8656422415a40b5848e17ea03dc3dd0a7a14341fe846502f901de02f8bca80eb12dc25783a480b314bc0a1801700160ed403d807700ea416402c830904fa0f74073879280b3002c1ee80d1002e0ed403d9059148e01d403b852f02860ec40738059016a003c0be866b019d02d61ee853d013e06e202cc00b002e14bc0a1807b00ee01d482c80d107ba0ed460883e101ce02d44a581fb08d20164135884d066a0d6c1aa81791f421c6c3b78a39015a27e2073c1fb01ce027c29e839b08c1039e0fd805904d60afc22982fd0bea3f6a068c00b0a5e01ec00b83b507c20f7482c8a4700ea01dc0a1814121fe1a6c5e583b120de0a0c7b5902f01a23b1412384ad0c9a115c07341418bc210d421481c304d20aa40a0407b8762002c29785b913be40bc16a800b0a5e0f742dc8143002e010402b897703f6038429e82f900f50b561ee82690a7a166a0e1c43d02ee070a13eca8114b509e60058dce82fb07ec128851682ab16e401f8f79098901ee29b86790b7200544ef827d0b06119403d815503c505e64a9898f12e9034e6e08268819b0a6406640af84f23d3200cc17d13bd005e00580af04de0b440fd804104d605e41d8801701a60f7400c80751e82291c79c80918cc2003a00cc26b07ba14f404f826f05a607ec0bc801712ee2f7c02d80191e9a05cc1e783fd0cca19b41bd81ab0121006602d902f0022063c0f086730031034e1d8831f00820f7404f853d090e0f041cd8075148e124c012911b01a605da156c183021d034e06981e084f305cc32640af815e0b2c00583490b3a09a20e0c34d13bd02be1d881c11e820c7c03b80750bbe0b3415b82cb0016291c8178269015e00940bb81e187ba0e841f041c1876216e4165800b04d2091c0dcd02f0b3505f600a85b900f2131c3398b6a81d312e407440ff93be113c070c5b9002a131c4ef40cf8cda06e2066c2971235015e02080e113bd006633685c68017002c00c83cd076a002c02b825f00323ce4332866305720b4402081ed1e820c7483781e120b203fc0be80cf0762143421284f480af002c00c81e11e8214bc02b84b500ee291c07f834d1e72033c0668661055a421a02bc00b063a0ec400580191e8241bc1a68f390cc61994286801703c2291c07f80cd0382421a00cc3b50762002c02b834d06ea06bc0d581c706ee1994330866317d22ad400a85b90a5e006402084eb12ee095427784c50a1a0ccc06083b10b7215d42a0806d07fa155c17583db08f20bd409d40198762002c02b834d06ee199433180150b7215d413282d50a660b9c16e829109d20fa413c850d210e006483742f586220c6c4a3896512be14444b542eb87a206fa13cc34506f209e415a42d580160d3402b837503560ddc3328663002a16e42ba803f1ef201e42778061210e14340e0cab909e906d621985d90a620f6a0d8c1b111c503d6043812d03620a2c07880f51fc227520d8c34b06762442043c1b5051a0a6447d40578016015c12f82b90082095409e8bdf12ee3e642b282d105a60c74183904300b601841b3852f00da030404383db087206c41fe83c30cca0dec0e3813b82760a3414c851511d222f408488f48277102c09d83f3034506c61ed83b90b7201b4553845d0012071c14281b1050a102c09d81b5038203dc238833b142507064da899911c607044df428588160294096813b036a11c40d141b592860a2c4f840878816018400a85b90a8201b423483d108f208640ba8009038e021c09d81b1851a0a6428a88f113e623d209dc13b034727ac145893a810f102c052812d010e04ec509833b14d904ee4ff8fa10ede1b1c37e87a7020218144b3897f043e415a043c3b3010d04e64a989c7137204ec4df412d936a238c20189be82032e4c8204057876a015a060c0c1051a0a6447c40c193de0a2c4a040a5851a0a64477840111e9015e0058563076216e41a6857500ae00fc7bc82d5057601e402d8139031e04b48438435085a068a02bc00b00ae15941d885b9069a08ec18e83070aea15042978101014a421c0d880c11b6506c60d885d9025b158c09684f4836310cc21581a3a0ba2a9a096c49b07fa14340d7866306f503066068beb06ae2b7c1c78cc10e4e1ad460a8b6e814b15942ba8345025a03040528db2825b160428686631f2502968178a4905ca0a7c82183ef07a204b42c98c0d17d6302414c8adf0106))) (q (ReplayFast.packedGroup 6 0xf1411b821d1ea606246eb40cf827a410c1db839908d2159420585630a820194067844303960a640808a57130e01c422641019f421dbc363875508b601c4080445b92fe3fb44b34443881611bc0e78fa10ede1d5422d8443121a144449840cf881601640788299019d016646e88bb00b2238a1f9c27b053226fc1f98952878b15446158237078912065e98129063a098a067c0cf00e2254a23dc4f9193911be47a828d12750fce1f989b888bb0a2c4cc445b917e3fb4463444985320a2c4f543eb91ea24ec2b583ea84f7238445d818d11a9080e11b822b189104a685d89df0252080c12a827b17a504a64ef85650d360edc101825504b207c41b6824502520ea41d580f9089213d2179ced317a5080e10180b90ac6277c03283b6840703f410140df82ba0bcc06f406596d2019222bca1915de0a6476843bd846e3222132c07112b5019621084b900c9080e4ef8265063e07e4275814304060ef2132c9df0ac6099416680491f6239ac18f8143955a050a08bc281084209fc339866d01aa045408b445581aa195a0a1c42104fe06f40a180d48107020c2ed43cd82ae0f32225c401080e245a20fcc4f15be32621f8c3f1145510162028a1e883b04d44bd8405130d106649f893308de238206bc0d70ab1104e6e9821719110fee7be84b0816f199405b43f98802236a1fac9ff140617c452e43f380e22d4a1f5c9030b2a24f21e6cfcf0049029e0538f6e878b357c0c18ce6878336b465182171bc1046608c910c876704b4470840513650eb6490847111b10e961cd89568743047425e439b807200bc61a43918832193a117c43507c103c611780f101e6309a1abc6950976168217fc23304363162126cb5f0a9508b631a82f482c7310473686391ccd039e1358f4d055e02ba049c55f0b3e08b429c857517820c240b185190a36165c2cc85530982024c1cd80e70b86107a0b1cbc1045a14e42ba83090a32146c7c081e905fe0aac22083e902c60afc10c416386120bfc155824d02c609aa126c3090606051c126827981761182116c55f0b3e0e442c283a10a1208b413c825109b20e94780878b0e4a1ea41ab8394874b318c10e8dc487430e4412e8508872f17a47c34391872209bc273826b0a3207a47c083e107ba027c29e8f710b3610cc21490350b8e0abc12743918b0a0e4463d8c8518ae0dfc2938c6304a6084c622439184f216141168229005e255c10e85271ace094c6e24387806a255a1b9c52712ad0d86201911c86af00d46124355817a3ffa1a5c1cb11950cce0ec81cf11750cae2378a60862b10d421982e685fb00bc01d8c4485eb136449a8f3685d70bac18a85bc85d7230c18b88ce82f715e40bd42d584963d92159c2df21060b9a126c095049a14fa156c2270466313a142c0bb00910a0e2bc84ee84f3321410e8dd0845b31ec10e8dca82eb00740ba422187fa036c7eb42198a1213845fe41c79eaa43ea0e1c39b060506662828b0482eb006c0ba815c82f30e6c17f4155a0f23d820a0c22d044235c209dc02f00e504e60178039186503fe1fd83ac81f304dc34140f588de24ca070c49b07ed033e09c88e303a2254a03cd0ed02da0cb203bca3b08d628ba036c3491e1500de1ad803680c318d473b405da1de3a72008c01100b7016c49f84051495016e20084071255016628a80f8807b0ea41e24009876a002201bc565225500662028407149229044bd86891655005e09a840712f900464a18a6d0806293a005c25705b9002600580b9001600f403c801706ce002413c852f069a016c02f806100da10dc216843500322ad41ba837906ee071c0d580c10cc61984332815508c60ff4008813a8033002c1b38279069a0c1c18e82d105760062010c47102810066005803d00f2017c6d98c0d01ea2b7c1ab838f0e421e1c00c87931aea3bfc2a5863b1b790066005803d00f2016c02f806d0a82159412d83d504fe04f410c80c1014a021c142812d039606c200ac30f1409002600b800b007a01e402d805f00ba0184036834d0a5e002455a8be906ea0de41bb81c70182198c332830307fa0044142852a8023379c188831b014a259a004c00b007a01e402f805b002e14bc1a6806106ce01b4183831d0386004416982610572094c09e827f018200641ec800907fa0f0c332837b038e195409d400980f201841ec865500be021c0048059004218ec2c4400980da00542dc8439050a42a40e380088033002c2dc8015007a01e402f805b0a5e09fc060813d060e018403683d3006e08640e3801902f23a8c2e080590042149403b878b0e4a3e5c74f821f1bb501de76d8ef51d7901666f4821f1d75006624082848023002c01e8079002e070c18e85b9002a017c02d852f069a018403b80590f26099c1ec8db3002206ac00c812d181a03d456f80cf043e33d40c38db8819f33ac0c38d7080b3005c005803d00f2017c02d852f063a070c03b834d0a82159412d83d504fe0864060840b01ea36cc04380a5025a0cec06782bd027a01642388a12819f0b941f78199087101de005803d00f2017c1e983d70f2630346ba85ed181100de1b3805b00ba00dc23c817480af0f641fe809c803340bc1fe857f06c203fc28b401186ce016c02e8061006e0dec332801107fa033c05740178016005c129852f00ad005e00c8017001600f403b8078802f002c01e807900be) (q (ReplayFast.packedGroup 6 0x88c12980b3065e0ffc24980bf02f63ecc0db84db02ee0f6421181bf0a3e037c08c8259129e01ec08080f319120e9464a410188320eb47db8ba70e2e179c3b9810084b33a2c1bf8e708233270c182829506c1037e0be807b01be39bc1d28e8281bf270c18289f3052a0fc205fc36b01be02fc23c843902320f62111c26b040f163c32683dc84071e5c80785770882121423f81ab084a3b941ec83e101660a3a0e1d0171eb603740de8fd709250706751841f045233c46db8da516b2360a0dac1db0b6905f62c48e7e82e300642cf415784063bba070c0e11442101c202412983b20efa08dcfb307ce0a0204ec2ad0ad1006608d8575003209640d8809d09c60e5c0e0409d876a138c2a985190b32165c04981990aba02747d981bd088d046e00480190362097c3e240c98516278200cc565003206c42af84e900120324130832a8193002400c8433085606c42af84e90aea43e40da80c90236024412a832a823700642af842b086643e42ba81b501923cf428783db0aae00242ec81b109d20ddc1ba83790cfe19840d581ad035e118c0e1817d079e19340b88157149204b4008811b0251032600481b10abe00641db850b0752081c3e2800909d209540fc80c91801081e1ed8557001206c42af801909d215d41bb837506f219840d581ad0712070c0b8809f02ae29240968011023630020d8c55f00a90686217811c8033157c00c416d865a42cc0b6417d8752065a0acc62105a9054e1b3815282870d1c6d741378bbe132a09ac009217503de0f9822281a30e0c1ce40238916008a007c1f1001d033e0e682ee813b07cc198406580ca04d203dc0cf1382272423589bc80cb0eac0ba40198aca02741308009003215d4032809d04aa03dc03d84eb04c2034409b81430a820ddc1ba80a10cc606b40088a49025a00240ac4137801215041e8805506ee0dd409b80a10cc606b40968a49002205661fd83030236071c05281b082370bfc18d83110676257a03dc09d04c2002412a806500f60064050c3771be60dd203dc065013a09540688261014213ac07b8157063a0b4403d80c1023609ea0abc54106ee0dd433181ad00120fec18180870182046c01f81b106360a340ac40d1827a0ae41bb83750cc206ac7b240a1813a019407b83d107ae09542a0857500aa0ddc1ba86630cc219940d581ad035e3d9405080d10cae021c060811b007e06c418d817d07d5050e13084eb03f200247d883fb07b601541e3837706ea19940d581ad035e0f340ab83fd007a0ac407c82e0826f0ddc1ba866520cd046e1458299089227340c6895c81a307e40688461200a081c27a411585e60eda04ec0550ac60024195409991ae269420389a280cb02642b1809d04aa01944ef40c98612277c5b48142813b02641d883af00aa1f1204cc09900120954275809c814f046c2e28398813302642b1825b001202761db80919efa024204cc05505ce0b7c08a85650d36158c2ab80f703c615d418a8137014e0f6c1d9851d01d213fc2808369056605d40d08aa7013a006c04c80c8814f159434d85630aae15d41b582a7055613d41ed83b31efa029c17c83c91e890ece00483b6825b04b41d98407025a0fe41d940f7817a410a067c0cf08e211b4534407b81ee01ea199cd8b15be394a0eac1d506650fb625c85f320f10e6606a844f0cad0e5e7be80e908410cde00487c486571f147be82188627361c56f8e40860b43a47688915066e239a0e5c3a90afe0fda03cc54300f2081c1f4418989363b7a07bc18901ed063e5778f5e80ab002402a417581ae0ff209ac02501ae0fb2070c397123902fe0ba820c80b3104c6ca405580aa02e402a80bd00aa096c130856500b2138c2878307017e0c7479e8f6f09fe0f54281828107ee0304205808702520dea05fc05504b601642718f3d012313fc14089de80ab42ec00c403f919a0a3445e4019860a159402c84e30a1e1504183834d063a3cf427f904300320b4412a82d305720a0409e803f00aa2924008840b025101562a0850f1e7a00fc7b7850301d215d427180e1032e0f441e180bf018201541e280f31855015604381b1051a113447a88e911a6174c478403f88960304043840b07e600fc234805501e2112414581cb067627cc4e84055881606c41cc83ea807f00fc31c80f6803301641828f6f0a060d342b2904301d2138c27f8f3d063a15d42878541060e0154048837b149200442058443003204a605289ff025a18143d587730bca068a00cc05504760d348218575068a063c1228f93036e198400c846906260fba00cca49081600440948019025a331c1958a12825329242058011036204d40948cc7121610044874443886a0aec098813707b613bc057437b883e110c6b7409180aa0d3481a80e1130a065c06d81b7035e03e41bd804901211136146829911e5112e654821d1bd5110e10e8213189d0e662eb8496860b03f418240979e9a025a182c05909c63cf47b784ff13be0c7c2808304872f112c48d4305850210ec12a830505760aa402484ee8313061c0c48cbc82532394470839711a90166094834d217601641db826102520c74179432b880e100c50741019262179446e40cf865629ba02cc129060e0c74240825505720b4402c83b70ac60194060405984aa158c2b2840b04c6033c89383b7073201940808059078b0a6422e41019856) (ReplayFast.packedGroup 6 0x294c2a640ed8f0e16442a540eb8f22144c2e840838646069202ec25305a6020c16880f5001a18dc15c80eb00ba152c6818d191a361e0c76e87290ca61bc45aa8cf904e20f9420b8d1680bb18dc2d585ad00ba149468440eb8b22342c2d68d1a81070b4c16880f5001a18dc26b82b907a6020c07585ab0b5a17543cd87870a96162c1298d0a81d734541098d1a81070b4c16880f50572020c68f8d1d1a2a346c12983b51a0630c42c88527005e08b2041c2d305a203d4006863709ae16ac2d685d50f361e1c2a582530b22342a02ec4d70a8e1752006c00d05960b440418d3700120b4c07a82b91a2616ac699839b0af60172067c59112ad020e16882cb1a660b2c16880090736003461a808304a6341c04685250bba255c38e85851dba08fc139827b19f9020e11b8d3e80bb0f4c69e400d801200342a080d2801b0b2c1688cb9186a017469982d305a203d416582b91a26135c076800d010634da006cf4d04e234e407685ab005215ec26b8f37204a164438e8727000e003403f81030d6a1bbc0ce84f315fe033c14e405d85a20b2c1908d3305960b4465c8c3500520b4c07a82b91a2616ac5748aeb09ae15ec02e871d0e4e040c35a82a5001a042c001810d2012038c0758fe283e317547c587b6830330f463a8cb3021e32820bcc18d139905c608385ab0d99059630881648003137400040df89b23c0a044c2df011101ee06f807a817f073c05f4057836e015a011c6850045029e0f980a6816b07c405a413b837e07a207ac0f502760ebc6b1413b81ea0ec411b8c3e81eb096c6b28d4b1ab613646a88009187e00bc3d480510e3a1c9c38f87210d3e1ab439f87870b2208dc07989570a9610446b1813b01ea128c11983e1074e11a45d440f5876a30fc12d8d651a96164407a411789b2117a07ac4d9005e424c2938d1104a608a467b40d99c5a3ab45a88d4681a306f418083e6816f11c407a40a185de094c130825d0aea010c16d800905a207ec16280a101b202f403c8171022e02dc22b817916d203420b8c25d04a60b440fd82c501420364177817102f302dc0c741718c4e010c2ba825d04a60b440fd82c5014201e405e80d905de09f422b857505de0b440fd82c5014205b412e82611b7d05b67be8a5902f101e64fd80790bc503660b68375096e06b421e40a185a20b6c177825304c2097406c8ab5014205c200ac181002a26420c0c31b062225aa0b8c08702e210d40b1417181820c6c01f83110532259a06cc2c505a2002416d82ef04a6098412e8575008602f408b80b713be3b4c06c8457031e03440b88233192d05c60b88181046632420c0c635046632520b8c961086205c40e98e1b0302387a0b8c961018a08cc187817081a338546fd81631c9e149c0f58c791c860f4c2188e411c8a3924017808d01a105b61bb80a1058a198c83c40d982da036414142ef85a20b141298261008602cc177859f03d215f40cc85791ec10bbe004809285bf04d416f836d06ce277a16fc6790cd217ba16ac13513bd058e0b18e511c9618d4727416582ca409a159c0bd21d50ab608382ab830e2cb2147c4dd0ba90a1e4ea81ff13e908167318cd11c8e399469682491cbd04de15583ec8263033449d41178262277c0fd82db008e045c12180b705a207b400482d7026e04bc2d880e9180104de00484570a8904c64ef81fb05a20b140f6813702f20c2205bc2db13be07b416b82c503f602dc0fd82c505ae011c0f6813109de11542338255048e081432a839107d210c40ba40b7889e02dc218908e85071a8c3da4281867a08d41198c9284f7139c7be42418482361412f822b1c79097e1da8c77048208a46c24241801231dc120825e82d707b40fd81f9048a05ac05a425f8466386212dc1350031090612082610012096607e8018848338c41688d230596389c1208ccf030638fc0048c7709b21ea439386b515fe38d2120ce351c7e094c6fc8527001231dc1688d23005616444ab8e308447183c19d8bce80bb0e543d4805c842713642c58caa8407006413741e3a0fa405484b41d398ea31bc31b8c7683a3162c84940018b5200340008faf0729016629c8058825716ac083812a8387149c12041c18d2a3e0432741bf8a7200620dac1b701ad05de2f4806e82eb198c77e4171991e1ba4644412988123cba08ccaa302323ab426b8eaa8233133c2688eae820327ec2a183e881bf074c094407b83a601ec0e8891a81bb17a448040d7837a047406b40bf83920d2a03dc1d3025225ca037c1d5187501b67968c490426316a02ec0351845016600c909b003205c41aa81e90a3614641d7857501be06d418f805900ba405c7ad80dd037a3f5c1e5405d803205c41d785190a360d5406f8575036a0c7c02c805d04ae081a02ec2cd050a0d2415b83350aea06d418f82e91296078c0f484b30a1e161418380d301660ffc1e580bf02f63ecc78b81b70cfe136c0bb83d9084606fc28f805d00da253c03d8101052a2cac50e8403144d01b623d82291b760dfc6d3405d883e01740e0806f129d01662ba81b503d212cc7c0858504de099c5de80bb03860b94885806d05520dec14190db2016147c02c817502310166828837f00b1070e21a8287073d037e00c817103d215d4259851b0a320ebc28782d103f20ae41658203063e070c00c83550aea080c4a581e3063e07a47c08585060e)))) (q (q (ReplayFast.packedGroup 6 0xe47788e37001a10a471c400d8116041431c800d08ee169c22284268057013c01f800904b6001c16582b905a6010403081191cea32847178639030e00ac09540839d1e08dc64a4061809e010431a84d7000e00fc00482cb057201840c380830b5604ac3e3802b1932327c2c58c1881070ae4004803f011a38b2030ce731c3616ac3e3879b0f0e39bc2c5872a808300241658061077a01040048c9d046e0182020c00704b6020c02082b91c5e0f4c74b804f02e2094c7054083808200fc00483d300c2013c12d82b9011a2dec04c82530105026631b85250b560e140f584d10a961e0c3c480eb0955023611b8c70810738142d68e2880c30104027803f04b60b2c15c82d31ce604647528eab1c5a0f4c31b8082808300fc165804100c239cc003803f03063382030c041011a001c0c182b91996018402784d119be162c6b5408d80120b2c1de406184b60b2c73a800704b600240c1823718590106020800705720b2c70d810719a600fc73980091912013c1db8e6f044a374c034850b041e0ba427986f70d662bfa020c0070012018412d82d3007e046402782b90082332c671863702550106003800904b60ae416982d10082060471781071d4203bc0dd4041800e0024169803f009e0ae4168830700822f1c64f80d91d3d010612d80070012013c12482b907c201042148c9a809f00fc1698099011a0b4c165800704b600fc04c8119009e3e5c39382370d6a3a44674818315fe3af2027c25b05a600fc08c8099000e0ae412081070596013c04682ab0155023611b8eac809f013c12d82d3007e046404c808d0e3a1e0c3d48ead1d520f4c8908e98811b029476e804f007e0b4c15c824105963a4476083d31d66035c1298e10809f00fc00483b705a6096c08c8099000e0ae4120810705963abc74982ab1d860f4c046804f01fe37d2046c1071d260aac76183d31d6a3e5c38e8381005607ac34e808d04a6384a055c2371d21029611b809985a6002465482d3001200fc658825b1966133c1658c97000e0ae41208107060e328c04c80a3014a022a04cccb3099e328c7cb87210f0e1c8c3c88241020e0264045404187ba00ac26886370ebe0d440f18101176e38ac74d8e07020e16ac03a81e100821bdc37981031e9e1acc38687870f32049405480ab067e0d042a585d10296053c071807f064a1a442c385f71ecd010604f8b5116960c841748041049d04062c58d7315fd036671685ab0c6e2f1426b8aff0d5e1ac435a81030f221e3406c8b4b0ba23b6c2a583250bd21a2430285210ef5035e191808d038502967cb871d0e4e1c8c08186c10f22029464a8cb3005231d2052cf970e421e1c39187910e3a040c01c858b014a090464b810701ad02962c58039014a18d40e98c0716962d440e4813f02b63ef458040d78a960cec6b681d0814b3c5417a4099830630b402a8c2e81073a5404182531c1102467128183199901960328c6e80e713c48364065846e388a030c03101ad00fe1d784e70a1e002412d800705960ae4169830700e6011412980bd01720404048831d027a14741cb806108d20f4c0e580c1007e02941fa806f034500fe01f80c080c3139c1cb8f7d1f7207b432a806100ca021c0f3817c80cb1954043810b00ca0cec04c8cad043a37ba04cc6370b220a1c6f84065821604b404c8065020a043431b825f0646383a086c08b1d4d042e0c3863b0c720264709832304bd01860858655010e01847388e011d1600e408e4061821a018473a410d807204347018e93023b149c067410d8c6a325410e8dd8821719547378e851cfe3a0c06080870072172c2bd409189ce01cc08080b904a60242080c2d300b1035e0158039185101ce169805900e500fe01f809b8136035c14688f5031a23a206bc905031a24ea04dc44905160a640bc403f82020a6401f407384b6026c2738f7d1f7203a403982b905a207b40fc80d68203259c4c38177131903b62e687ad1cd1035e1ee80d31e9a40bc2d8843b03c2047204dc4e701d201cc12d82cb05720b441f0832d02e607b41ee864d0852065c0fc80d680e7096c1658073013609aa039c1b709ce096c03984b9097e11941fe85770a3901ce273825b07c20f7422c81b703da065c32680d280bb278c145892080ab18dc26b863e8053137408385ab215d00362688028800f0b44003800d04b635840048237187900a631c81f0801b003400382d1005201546a4402985a2001c00681bf1a910036168800705a603d426e83af076a139c28782cb057207b4014800d0b0a14e428c81bf187a34846a08d4f1ab232fc3d4805104a61c7438f81011a1e040c39f80f306460a843e4821d082229d4489400d89ce3df41da8055001a30f2014c3b5014609641da8c3d00b23df4006c21d1a01001e16982d101ea001c0068637021600a426b85d51f160e4a014c2d100ba0b4c07a800d000e18dc26b80290a961e2c39287a90012308a014c2d100ba164465e400785a2001c02e8cba800f042c16982d101ea003431b80071a8e350c26b858b1989001e16883b5186e143c08582d301ea003431b82b91a2a135c6a180ed0ba203bc2c8854b0f061e2c3c681030d661d1400380030822087453a84f2800f03bc01486ad0d6a01cc0038f0e81db03b43cd410b85a60b4407a82b90b56345425382d305a203d426b800d0c6e0ae402e85ab196a) (q (ReplayFast.packedGroup 6 0x45a039c62100e500b601d802c8203134c0e84025800e009207ec579023503d62ef85b081c70d4c5f4800701ab02f401f40c3826a3732044c51909bd01ce125832e8093012461281bf190a01cc129805280e7318c0248c250a4e31ec26c85851e021e2c39285390b0a255c84f813901423112024c5850092157c6318c7b006a0dcc642404980a609541288c791596024c29c80a3038e3e041ee804911b20a24469824320020c12029cc4515be31ea024c00b0a0a14e427382511ee22b2c63c818300a20b6c7b99005058a0c1410584f70185011e33290f4804f105c7f983fc804b08040b54017836e035427e80f48027005c20e400b80160094033854f0a0a083c0a282f70a0a083c7eb82e309ce07e40bd851c8017019c826800b09ca0bdc2a780291ef9002e0238013004e0bdc0a280250a9e002c004802500ce141402484670419004e272814500ce153c0de8f7d1fae16640bd8fb300260114123808d0b35011e0f7850505f6014c039853b004f019c0de80e2804b019c7eb8025075e06f40d68fb301120914123855f0082166a012c0250a9e019c282820f05ee03f4023842d099a009c17481011b1236346c082a3072904060fb8adf0dc2385c0c58e5481fb019c282854f041e07bc17b816c804b153c03381110a0a083c17b8fd703de00940b684e309ce37b204bd02f012d03de74186351cfd03d6158804c81df0c247d2846080a334b4693805104b634c2028c59100a232dc0778d0504a62b7c67640ef81de002407b8c3281df03bc0048c3281df00bc077811d1a6103be0288261196d01460808d2f00a20ebc6944051801230cc1148ced00a234c4082800918660404697822919da0144698810b09ba03d405180fd0aea03bc5d7821d074609c467d8d2b0a0a14c409b820a821703bc8128081020b09546824051801230cc02880ef006a028c2a084d91e6e033c1c583e109221c7439084a308d21a7c3c390771752152a080c009046e30ca07fc31d156903de114823319d9035e00c8fe880370d6413540198a7215d418380090126006c07b835901fe07e400c8579040205ec0b3816b028a0aa406b819b0cad006629c830701fe00641ac80f7026e040480341039d6e18dc75c410180120c1c049850503f614e400c8f7104a60f7207fc30706b203dc00d80090126141429c85750b7e1304159401b860e002404980f70a7200640f48133025e141405e817b06b20834015801b058a305a07bc30717d20c22076c31b0bd23e5409f81ff183903ae1ad80c8812302440f240e38cae3f5a06cc4f71ff60c7a06bc1a10099034631a863b1ced00b601690ce816f182c05b893908da24fa064c1bf06ad031e14a80c8817314e42ba84408097012c36d40b180961e3a055c04b0ef1029607b857c8133020c107408f81a2195c015407389ca01cc1f4404b80960ebc047404b8156012c16482310631012e1a880a5086602ac05883190132029416c82ed029a0c2c02584d302a2061c186409985a60292047c1a700120d441a7802f011e1cb434f87350e3a02e4247848b072a128426c83bb013208f205cc35101722b7c16440b9814a02e416d804a8173029405c81df085e09b41a8803509161224185818508ea1d9c1ae40b984da0d4420d874b0e9a1cd43b28723072608f424584890ed208441e88c1f061502c616d80a586a202c4052826d04b608f40ee8009069e00bc26b83950e3a1ca489d83d3042102c60ee825b047a135c185835108e61d9c3918395005e02ae004834e814b096c0ee823d01560c2c31a80a506a102ae0ee825b047a02ac21481de81570d4401a913c814b122c244911306bd02661ea821081230a5414589dc811f123c2468b30811b0ebc020808b876a024a042c50f009d020e16f815c80f30b7c047407385be02c2029c2df00a5019623881cf14ca1b3c580406184a609740fc81fb000e07b4153807880bf31ac1148d7e807b00f40c4404f8012017c5e9806118be086c027406197a608d4027405f97a608cc027c00718010136172800705c101062bb902f0441000e69980411a7e000c1158cee8007000c61a804d00be04d45ef404d99fa010410f8d3e8083000c1da8c34800734e40208d41045233bc01780cf0a4e341c00182531971000e0208d41005e033c2928d370a4e341c07984d90f521c7c39f8591081a0f8c04f87270d6a1c743a480a3000607840eb8d3a808300640d88d25044e33bc00490c2807f04d4101402b8a0a0552014c1ef088215e41f684f6801b02e4050400784b6001c169803f009e00ac5518f970e461c843c88787001a015418382cb000e002401f804f0056096c1698aa3001a00a415c806480533e5c39187910e4e1b0438e81030e3e00a40a685ab051e18a4839868102062d2c2f48c07027e043c0e48b5102c200a41c0804d192601040ad83290d8601cc1b8404d821e301c0e4810316a205845a585ab020e07ac01c838100820ca429384ab009a03b42788190809b0134042869c808317a41b1813f020e07ac01c83810e0e1c2438286fd0f4e06a43c7896d1cd2031c27885870a4209dc2b8400d8596096c004800d007e020a006c03f04b60b4c0158aa3000e3e5c39187910e4e1b0438e8103009e002416582b9005238ec63a800d030e024471c822507a6371c07f83b6801b3e5c39187910e4e1b0438e81030052) (ReplayFast.packedGroup 6 0x2661da80930a323c5c1058fd7028e4014093802881072f0403cc00f00b1002e0218505032a064c005809900f2020c05240cd8262033478f4089826a0482014c0290111024609a809080bb04d402e409b826a026a098c135026101ee09a807a817f04d405f406f826a01ba06ec13501b9038609a80e0802704d400940f9805203e20aac13503a9054e09a83ac80b704d402d4151826a0baa0a7c1350609004609a8010819b04d40664087826a021a060c135018100ce09a8032819704d406540c5826a03120a6c1350f61052e014847e829304d45244145826a23320a0c13511d504fe09a8910827b04d44844133826a2302097c13511a504b609a88e8825704d447d4125826a23b208ec13511e9044e09a88d0820704d449740f7826a24ea07ac135123903c609a890281df04d447840e7826a22f206dc13511f1033e09a88ca817b04d445f40bb826a233a058c13511b102a609a88e2814304d445d408f826a241203fc135128501f609a88f680eb04d44614061826a2462025c1351235010609a891e807304d4490402b826a2322014c1350ae9000e000823700810006030854100ea311c0038003000201d46238c79007214640498acb03d214e427380290056023c129802501e2241a01cc075188e000c63c827b05fd000e03a8039188d000603a8c47058a01d4623800104b632541638c97000e31e402085fd008232342c5800319120e6c88084a50291000612d800f19120e6c05080bb07a632241cd8c97000632546468ef301760ee439386b5014211a45488c2701e216446c880a912ae01fc03e817f0a4602c402587630efe00042148c8e8163325464b8003191a322477987210f0e02841cd871d017616442a5862f12ae148c2908c2701e2364403f83b90e9211a45488429191e044c3a0843f08a21d7405840bb992a323464483df191502866448c95191a324403a8c4707363cdc3908787038a0b1c64b4075991a01d4644803b04b632540078c97014232445188721014f1e1c0e240a181423224646825b192a0f4c645803b07bd028612d912480eb08ac020406184b63252020c009008208e46cd4041801200e60038280803314bc00c80bb00b2027200cc0bb00ea00e400c8fe90abe14e402084e704a6011400380a11f0207045e0804d01261414053820b026e018420a83d31cfe015c19c805c814f15e4053865708aa03f40db81bd1dc101d605e807481433fa429c80a1008100e601c803c8177003c7f4409f8c76093201ccadf0b0a157c01c8db50032365c04f81b2807301d429c82530142001c05d80cf046600e40048c38807300642c2803906e6093431d8dfe819f16140288dfd00720dca05dc55f000e398c11980e680eb157c03a826f00333fa42af858501760064067852f001e02bc6da8db1189e36dc661872b0f161c94518803c819f033c2af80db0452039e0048ca681b700f40678257003214bc06d80e704523192073c03b1fd216142938229045a003c65440db84523292067c03d04ae02ec2af85851b6a35ec26c8f01013f1e2c39280090abe36d426c87a9189d006605780bb0abe027c00c85af0abe09a204fc0bb007a157c6da852f04ae0f4c04f8d7a81773fa412e8040813f149c2af858507ba09742648c4e80af015c07b4019803201d60208fe880333fa41d7855f003209a412281b88083001c04f83b50176094429c85750abe024c03a83dd0082039c04440bb89ce146404f83b501263d8409b80b9017643f204fc1f90a32157c0f48f170af2076c1da84e7001e001c046809307ba02ec135809f1ee2078416281748177157c12882bf011d027e1ee826b013e07840778204815f2b7c01e409787261ea46124095826a063a02bc1e7020500f601e80071ca6015c7298235076a3a7a02bc233193100f66d2800904523262016c02d03ed005601780ce801f10ac1d78095026a139409284331e4613fc0748f7d14b2140412d83d907c2027c00a80bb001e04741e780f502de1692007c3d90aea40bc1e1803d012e036c02b8619001d0056092843304b60f8404a83d904ae094c791850114b213947be80e909fe0ed409a8575086e0a1400a82bd015e06d401e40af813e0f3c05780f508761bd2092c25b0bb2146404a84e51ee210cc1ec41218516236208ec3cf02a6277a05bc25b04cd02562ec825b076a04d42ba84e5012a0b6416780b707d2141410c40b7812a0b3c161843307b20ed425b8a590a6a024c047c1e9011d025608e82c704cd005621983e107b2025421b83b5026a0d5414284c5002a037c028882106260ccc0c3812d0786253c03880b6802b005463082150c76050423d411d89ca10cc1f083d9012a10ac21b83b5026a15d408e82dd008a04841f48089072e277c1ba81ab035a06bc1d0412194b214d404981e90afa066208ec00704cd037e12d843301bd046e60a8c7e81bf0f8406f83d30235037e63f8c7b18fa096c64285250b22037c3c5872512ae427c09c82db1889046e6408c7b07aa321426c80bd0092046c62282d905b60b1c63c8051055a31b208dc4e503ea0caa00cc07504d1002e00c800a81a7096c06940278412018c01340d981b2013a08cc483033d045e34081c90242057a088c55b0685043e7b882668083105c020404784de011c3cb403d807a065a086c4790c3d03de07b8e848217129c2bd4105806a))) (q (q (ReplayFast.packedGroup 6 0x2c09f4047801603d2022c00b0151010e0058a38807f002c519403b8016023a01cc00b00fd00d600589748067002c514401784ce0036005825300063ec4022825d001a07ec00b8397001239aa017c00b005e26bc14a80a8805f0a6414b80b0805302cc00083b701f201a402740018002009e006825b045d001681780028003096c117825b000210d41ec40018016001412b825b001e0ebc1e986550052000401d8dc318aa36ec6ce80f30c7201fc043902f00b5000600783d30caa009c0008adf01a200d2000c00b0b220f4c007854b00fe1e2c3c480f30e4a1e44000909f006a00e439e842d1935009e00585910caa04a4017878b0e4a0e3c624802701e601fa017c54b005e1cac0d98d9e805f366431b8dbc8053096c007803d00ae02bc6da8c4f1b6e36c4017810b0d790016002825b04ce0b3404e400584b6003c09483af00520f4c13382cd0066001400ac229044e0082002c5911af215243c18729000a36846bb908d1b4500162c8801512ae312c62683e5000900ce01d8c550466364a014c25b005200cc01dcadf04523282019c25b18aa08cc6c982cd04cd00a612d8267005216440078129006608a401d909f06e61c8402f80a718cd00ce0078035006600e61148ca2806b08a464e4033838a18d43c687890dca1e4479a849f058231c2014c00b0b22003c09480291892369c6d680f30c6a448c03f40298b220e3c39087871e0235fc0e28d7c80173fa4021800b0abe0f742c7864d000615e47d98f21027609a40cc826b037a114a013cd951b5a18dc6d54019800e0062005cfe9076a3fa403c80931fd21414001802701fa095c12382530052002c14840278006024c10080030af2203409d8278804331ec010825b190900860198027004100ce0198020804f014c16b8027000100ce0068052804f014c26c80970e421e1c0108033004e3bfc16d8c868067136404b87210f0e00cc64387230f220152019c00f009d00860298035006600840288c7b184a0e4c39386b5023500d60298c7b00a200d4027800f007100d6029805118f600d401ccc871de61c8c39087910f0e015412e8000806b014c63d8139006a0b646408001004e027a01ac00f07a631f42928c8318f600d400682fd020231fa01ac00f07a631f42928c8318f613640288f970e421e1c77a403398f6309463184d9006628fc3758725012d00ce0198c87001e320c6128c6318f600d42c68104806b318c6128c7b0a4e00d414989568067318c01c80510066014a01ccc2518c602042938c7b1de60e1c6c8871d1dba0a4c51f4033858a0b5c63685ad0001009e2c2858d04f6320a010c2510001006612d8dce8017157c005400380423fa4010800300320b54060828d0516013c07b814503fa0c740478a75046e03b2010c059004e0b5452c80c10042000c007825b0032001c18e8267177a093c0a18087051a0a2c07b80a9028a045c047402780f2000a010c003000e016406a400380320a2c00c80590512008416a8003019200e2001c02105aa157c0018059004e035c007848302c5009e01080910042054400c828900ea189c02080030a1e054c7c385e70065008600c828d0006143c02c8acb17d200fc07b80c101520514238831b1f0e179c081400380b2009c00180c115960102001c0470d02006402c828d00422b2c5f480f701520554004814502be000c3b7833b015a04fc00f808e808f009c02c803f05aa044401c403f959644d4043402786de00867f482d48033009c7f480270042022c013801901b601640108acb024a0c5c2af8f61019204ac007816308d207a47c08b3d0282048c08e4021804e157c2cf8079004d0066013855f00b20084027801915963fe4007800704ce146428d80470f2e16dc01f401980c60a54013804313b2100c00c4021804e0084079801880430a5402c802700ce3d847fc806b0042032402e855f000201244ca80d7190a037c31b8c8680930164033806b00020a540138f611ff20084064805d026e0cec4e782a700e600a2010c06300b2009c0338f611ff2031c34582950abe0c1c075800f000e0bc402e804d023e0acc024899500e20082033cfe9004d018e0138059012203ac7bd900f1596002413289ed132e06ac000833b13a63fe455c815900520362013c02708920472013c0c100c60a644ae807100ce026c4e6840302122794013808480cf0b5403780590012018c14c895d00e2000416a831d003e2fa44ea833b0789018e06082d500fa039c033812d0dda030403e80e700ce04b416a806300df03fc04340678a2a042410e837c80c704bc07380c1063601f428a847100de179c0774059869a0b540a6835906920d6c02c8063052a265402e89cf012220f441c856d0806010c4ec406380b20d6c1ac812f024a04ac06d8317024a306c38b87730bca047202cc35b06920d64144828b00ba022409e80410d0200cc2f380590ed6032c04881530931016630783650e0602ac13a8168802f09fc21081bd002d012603a828b12b1010e7f48079011900fe00385730af202e40a582af056e00fc80580b68017003c02c83b50126010c11781e90015010e1178083076a024c28d8519008602643318665086a0124106820f101a0292024c0eb001a024c00c801d00c6019c1ec810f0612082c0cc80491fca095c079814f0625043e006804302f641e480282c1021d) (ReplayFast.packedGroup 5 0xdc183804d053e0ebc287802b000a0fbc02a801308d20f4c02f801101ba007a008c29900e2005400885ed00390086007834d009a014c0158b488037001c01080d5003500861ac801b860e00dc01640038012009400d802104b60d3400b804f00060cda012c263009d008600d831d000e002408a401f881e3e1c078401b8046009412d8337001a008400f805b00b2013c14b8237043a01c434687c30076000c00d802f002d0096000800704b6178401282cf0bb2005c18f8027009d00960198025009900ce1ac802f86b600b600f8073005e3c140374025807e0c7a001c0250005009e05a800280230044624401d8022313200acc550023005400081f5003a0044004804d001e00e200ec335060e0d641a6834906b6007c0178073052a0a5c0e687af0092009c38b816104761b4c06980a3158a01ba008c00304b607d47888011007a0054031800905760af40fa825b025200b43718725056a007484f90cb00d9004601e8033000600541d7902f057a0bc4008403d801207d401ccadf02ad00d6000800f05cd004612d800903ea2b7c01a83c1007a00e431b9129002100fe178804e8073002465082171bbd00d6004841280670adc00ac009002900c60019035040d00ae1a2800280530de40014027808a012401c8fdd008d0006013800100121f14004825b004e0b34014826e8047007c033829b02a1007e02c802300b600ac28a807b003e0c6c14c89f300c100ae14c804a8047010c02b803f008e007c02e803500e22d4c019401f803e010c01f804703b201ac12d8023006a01c40868037006601a407d402380ce007e011806f080e010428a801f023200dc0a98f870bce0182011c06f080e054200fc065003e00c40158079014211b4067401f80ea01dc08980cf00f205540288075068a039c2b58365006200ac05d801f004602f203ac079014202fc099834d006e044c03c80a10676096c018802b00a2005c067823b00ea3b2c0b285cf1fa210041c640318062000a03aca650eda1e7430a876b0e0611c4307833b064e03947a8829f023e17241a6804c806300c4089861708fa3d0c032c075052e0142018c0cf00623f34009403180b201e40508a650eda18543b5870308e205541388345026601941118a1b01ca0c9c51f86eb0062041c35f407981c6016203bc6192155008e2f48022804300240104017802e09aa000c3b50001002e005827a80e7002c04a406f80160332035c00b01c1004e005801280d3002c03b401180160042033c00b04f9018e00580e880bf002c205405d80162a0202dc00b0185016600580c480af002c80c405580160522029c00b1ef9014600581448093)) (q (ReplayFast.packedGroup 1 0x1e0048003001a096c0038017001600c2004c005000e00d4001400786b20d6c011802c800b002412d8003001e006c1a6831d000e0004010837b0032) (ReplayFast.packedGroup 0 0x3001e00040018005000e0d34173800b0051))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24843 : (runProg 6 (evenMask 217) (s24843,get4 s24843 0) p24843).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [30] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 45] [30] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h24 h86 h88 h90 h100 h102 h104 h106 h108
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u20 Z970 20)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s24843 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4064 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z960,Z5646,Z960,Z960⟩,⟨Z2038,(R Z6648 u104 104),Z2038,Z2038⟩,⟨(R Z3094 u44 44),Z7440,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u1 Z200 1),Z4542,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1177 u88 88),Z5959,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6825,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u63 Z3265 63),(R Z7715 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4832 u107 107),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1390,Z6159,Z1390,Z1390⟩,⟨(R u113 Z2622 113),Z7066,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3579⟩,⟨⟨Z684,(R (R Z5047 u76 76) u112 112),Z684,Z684⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6448,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z2850 127),Z7215,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4148,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z978 20),Z5729,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u106 Z2115 106),Z6712,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3165 127),Z7584,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z244,(R Z4692 u107 107),Z244,Z244⟩,⟨(R Z1257 u26 26),(R Z6004 u104 104),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u49 Z2510 49),(R Z6846 u98 98),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3320,(R (R Z7752 u98 98) u104 104),Z3320,Z3320⟩⟩,⟨⟨Z460,Z4858,Z460,Z460⟩,⟨Z1447,(R Z6207 u104 104),Z1447,Z1447⟩,⟨(R u49 Z2701 49),Z7105,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3635⟩,⟨⟨Z723,Z5127,Z723,Z723⟩,⟨(R Z1786 u36 36),(R Z6508 u104 104),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z7248 u98 98),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4340,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1048 u22 22),(R (R Z5824 u107 107) u112 112),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2212 u44 44),Z6748,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3200,(R Z7633 u98 98),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z305 15),(R Z4739 u76 76),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u90 Z1320 90),Z6056,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u113 Z2535 113),Z6901,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3420,Z7850,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z519 15),(R Z4901 u124 124),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1526 u22 22) u26 26),Z6250,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨Z2753,Z7126,Z2753,Z2753⟩,Z3691⟩,⟨⟨(R u79 Z754 79),(R (R Z5188 u112 112) u124 124),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1896 u38 38),(R Z6555 u98 98),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2955 113),Z7291,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4456 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u86 Z1121 86),(R (R Z5864 u112 112) u124 124),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2343,Z6777,Z2343,Z2343⟩,⟨(R u127 Z3248 127),(R Z7670 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z353,(R Z4764 u112 112),Z353,Z353⟩,⟨(R u90 Z1337 90),Z6108,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u49 Z2551 49),(R Z6998 u98 98),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3488⟩,⟨⟨(R u15 Z621 15),(R Z4980 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6312 u98 98),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u102 Z2796 102),Z7170,(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3739⟩,⟨⟨(R u79 Z792 79),(R Z5462 u124 124),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u104 104),Z6596,(R (R u102 (R Z1976 u98 98) 102) u104 104),(R (R u102 (R Z1976 u98 98) 102) u104 104)⟩,⟨(R u106 (R u90 Z3011 90) 106),(R Z7361 u98 98),(R u106 (R u90 Z3011 90) 106),(R u106 (R u90 Z3011 90) 106)⟩,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4092 u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z964 u84 84),(R Z5659 u112 112),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z2051 u36 36) u38 38),Z6663,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z3124,(R Z7450 u98 98),Z3124,Z3124⟩⟩,⟨⟨(R u1 Z211 1),(R Z4634 u112 112),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u24 (R u20 Z1187 20) 24),Z5968,(R u24 (R u20 Z1187 20) 24),(R u24 (R u20 Z1187 20) 24)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6829 u98 98),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3269 63),Z7727,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4838,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u20 Z1399 20),Z6168,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u113 Z2635 113),Z7074,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3595⟩,⟨⟨Z691,(R (R (R Z5052 u76 76) u112 112) u124 124),Z691,Z691⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6464,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2862,(R Z7228 u98 98),Z2862,Z2862⟩,Z3814⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4176 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 (R u20 Z982 20) 24),(R Z5740 u107 107),(R u24 (R u20 Z982 20) 24),(R u24 (R u20 Z982 20) 24)⟩,⟨(R u108 (R u106 Z2163 106) 108),(R Z6721 u98 98),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨Z3182,(R Z7589 u98 98),Z3182,Z3182⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4708,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u90 Z1264 90),Z6019,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u49 Z2520 49),(R Z6868 u104 104),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3327,(R Z7765 u98 98),Z3327,Z3327⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R Z4881 u124 124),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1471,Z6223,Z1471,Z1471⟩,⟨(R u49 Z2712 49),Z7109,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3642⟩,⟨⟨(R u15 Z741 15),Z5140,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u100 Z1797 100),Z6524,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2920 49),(R Z7254 u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3861⟩⟩,⟨⟨⟨(R Z87 u98 98),(R Z4356 u112 112),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u86 Z1057 86),(R (R Z5833 u112 112) u124 124),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2301,(R Z6754 u98 98),Z2301,Z2301⟩,⟨Z3214,Z7637,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z318 15),(R Z4746 u76 76),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u90 Z1324 90),(R Z6064 u98 98),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u113 Z2539 113),Z6960,(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3437⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R Z4909 u76 76),(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨(R u90 (R u86 Z1531 86) 90),Z6260,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z7135 u98 98),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3697⟩,⟨⟨(R u15 Z759 15),(R Z5192 u124 124),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1906 102),(R Z6560 u98 98),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2965,Z7332,Z2965,Z2965⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4472,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u86 Z1125 86) u88 88),(R Z5868 u124 124),(R (R u86 Z1125 86) u88 88),(R (R u86 Z1125 86) u88 88)⟩,⟨Z2348,Z6790,Z2348,Z2348⟩,⟨(R u127 Z3252 127),Z7684,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z360,Z4800,Z360,Z360⟩,⟨Z1341,Z6125,Z1341,Z1341⟩,⟨(R u113 Z2572 113),Z7035,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3521⟩,⟨⟨(R u79 Z646 79),(R (R Z4989 u76 76) u124 124),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6336,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 Z2814 63),Z7177,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3756⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5502,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1983,Z6616,Z1983,Z1983⟩,⟨(R u63 Z3025 63),(R Z7381 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4108 u76 76) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z969,Z5699,Z969,Z969⟩,⟨(R (R Z2056 u36 36) u38 38),Z6672,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u63 Z3140 63),Z7487,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z225 65),Z4640,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u24 Z1191 24),Z5985,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6835,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3273 63),Z7731,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4846,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u20 Z1403 20),Z6184,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2652,Z7081,Z2652,Z2652⟩,Z3614⟩,⟨⟨Z695,(R (R Z5056 u76 76) u124 124),Z695,Z695⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z6477,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u24 Z2875 24),Z7235,(R u24 Z2875 24),(R u24 Z2875 24)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4318,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z986 20),Z5746,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u106 Z2169 106),Z6735,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3189,(R Z7596 u98 98),Z3189,Z3189⟩⟩,⟨⟨(R u102 Z277 102),(R (R Z4716 u112 112) u124 124),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u90 Z1271 90),Z6028,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u113 Z2527 113),Z6882,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3376,(R Z7800 u104 104),Z3376,Z3376⟩⟩,⟨⟨(R u106 (R u90 Z495 90) 106),(R Z4893 u107 107),(R u106 (R u90 Z495 90) 106),(R u106 (R u90 Z495 90) 106)⟩,⟨Z1496,Z6231,Z1496,Z1496⟩,⟨(R u113 Z2732 113),Z7116,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3661⟩,⟨⟨(R u79 Z745 79),Z5147,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z6536 u98 98),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u49 Z2930 49),(R Z7274 u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4364 u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u86 Z1107 86),(R (R Z5853 u107 107) u112 112),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2319,Z6760,Z2319,Z2319⟩,⟨Z3226,Z7642,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z334 79),(R Z4750 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1328 90),Z6088,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u49 Z2543 49),(R Z6975 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3454⟩,⟨⟨Z579,(R (R Z4917 u76 76) u112 112),Z579,Z579⟩,⟨(R u90 Z1539 90),Z6280,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u102 Z2782 102),Z7144,(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3706⟩,⟨⟨(R u15 Z763 15),(R Z5448 u107 107),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1958 102),(R Z6568 u98 98),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R Z2987 u26 26),Z7341,(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3954⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4500 u112 112),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1129,(R Z5872 u124 124),Z1129,Z1129⟩,⟨Z2364,(R Z6808 u98 98),Z2364,Z2364⟩,⟨(R u127 Z3256 127),(R Z7693 u98 98),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4807 u107 107),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1369,(R Z6132 u98 98),Z1369,Z1369⟩,⟨(R u49 Z2595 49),(R Z7046 u104 104),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3553⟩,⟨⟨(R u79 Z658 79),(R Z5007 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u24 Z1617 24),Z6404,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2829,Z7184,Z2829,Z2829⟩,Z3761⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5507,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1993,Z6628,Z1993,Z1993⟩,⟨(R u63 Z3037 63),Z7394,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4034 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4130,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z974 20),Z5706,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z2104 u42 42),Z6703,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3154 127),Z7577,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4678 u107 107) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 (R u20 Z1201 20) 24),(R Z5992 u98 98),(R u24 (R u20 Z1201 20) 24),(R u24 (R u20 Z1201 20) 24)⟩,⟨(R Z2477 u44 44),(R (R Z6841 u98 98) u104 104),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3299 127),(R Z7747 u98 98),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4853 u107 107),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1413,(R Z6196 u98 98),Z1413,Z1413⟩,⟨(R u100 Z2679 100),Z7099,(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3619⟩,⟨⟨Z719,Z5099,Z719,Z719⟩,⟨Z1765,(R Z6496 u98 98),Z1765,Z1765⟩,⟨Z2896,Z7244,Z2896,Z2896⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4325,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z990 20),(R Z5750 u124 124),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u106 (R Z2187 u98 98) 106),(R Z6741 u104 104),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨Z3196,Z7628,Z3196,Z3196⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),(R Z4732 u124 124),(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨(R u90 Z1316 90),Z6038,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u113 Z2531 113),Z6890,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3412,(R Z7829 u104 104),Z3412,Z3412⟩⟩,⟨⟨Z512,Z4897,Z512,Z512⟩,⟨Z1504,Z6242,Z1504,Z1504⟩,⟨(R u113 Z2743 113),(R Z7121 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3684⟩,⟨⟨(R u79 Z749 79),(R Z5180 u107 107),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1871,(R (R Z6543 u98 98) u104 104),Z1871,Z1871⟩,⟨(R u113 Z2946 113),Z7287,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4428,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u86 Z1111 86),(R (R (R Z5858 u107 107) u112 112) u124 124),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2330,Z6768,Z2330,Z2330⟩,⟨(R u63 Z3233 63),(R Z7649 u98 98),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4757,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1332 90),Z6099,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u49 Z2547 49),(R Z6985 u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3462⟩,⟨⟨(R Z589 u44 44),(R Z4955 u76 76),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u90 (R u86 Z1543 86) 90),Z6290,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u86 Z2792 86),(R Z7156 u104 104),(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3724⟩,⟨⟨(R u15 Z767 15),Z5456,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u104 104),Z6580,(R (R u102 (R Z1971 u98 98) 102) u104 104),(R (R u102 (R Z1971 u98 98) 102) u104 104)⟩,⟨(R u106 (R u90 Z3001 90) 106),Z7351,(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩,Z3980⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4524,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1167,Z5910,Z1167,Z1167⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6818,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R u127 Z3261 127),(R Z7698 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4811 u124 124),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1382,(R Z6144 u104 104),Z1382,Z1382⟩,⟨(R u49 Z2606 49),Z7055,(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3561⟩,⟨⟨Z676,(R Z5011 u76 76),Z676,Z676⟩,⟨Z1655,(R Z6424 u104 104),Z1655,Z1655⟩,⟨(R u127 Z2841 127),Z7194,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3765⟩,⟨⟨(R u90 (R u86 Z907 86) 90),Z5605,(R u90 (R u86 Z907 86) 90),(R u90 (R u86 Z907 86) 90)⟩,⟨(R Z2025 u104 104),(R Z6640 u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3075,Z7422,Z3075,Z3075⟩,(R Z4044 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4072 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z961,(R Z5650 u124 124),Z961,Z961⟩,⟨Z2039,(R Z6651 u104 104),Z2039,Z2039⟩,⟨(R Z3095 u44 44),Z7443,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u1 Z201 1),Z4544,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1179 u88 88),Z5960,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6826,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u63 Z3266 63),(R Z7716 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4834 u112 112),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1392,Z6160,Z1392,Z1392⟩,⟨(R u113 Z2623 113),Z7069,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3589⟩,⟨⟨Z688,(R (R Z5049 u76 76) u124 124),Z688,Z688⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6452,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2852 127),(R Z7220 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4160,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z979 20),(R Z5730 u124 124),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u106 Z2116 106),Z6713,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3166 127),Z7585,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z247,(R Z4696 u112 112),Z247,Z247⟩,⟨(R Z1259 u26 26),Z6007,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u49 Z2514 49),(R Z6847 u98 98),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3323,(R (R Z7753 u98 98) u104 104),Z3323,Z3323⟩⟩,⟨⟨Z470,(R Z4877 u107 107),Z470,Z470⟩,⟨Z1452,(R Z6208 u104 104),Z1452,Z1452⟩,⟨(R u49 Z2705 49),Z7106,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3637⟩,⟨⟨(R u15 Z727 15),(R Z5134 u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1787 u36 36),Z6512,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z7249 u98 98),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4348 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u86 Z1051 86),(R Z5828 u112 112),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z2214 u44 44),Z6749,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3201,Z7634,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z308 15),(R Z4740 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1321 90),Z6057,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u113 Z2536 113),(R Z6910 u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3432,Z7851,Z3432,Z3432⟩⟩,⟨⟨(R u15 Z531 15),Z4902,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 Z1527 90),Z6252,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2764,(R (R Z7130 u98 98) u104 104),Z2764,Z2764⟩,Z3692⟩,⟨⟨(R u79 Z755 79),(R Z5189 u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1899 102),(R Z6556 u98 98),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2956 113),Z7292,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4460,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 Z1122 86),(R Z5865 u112 112),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2344,Z6781,Z2344,Z2344⟩,⟨(R u127 Z3249 127),(R Z7671 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z354,Z4765,Z354,Z354⟩,⟨(R u90 Z1338 90),Z6112,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u113 Z2568 113),(R Z6999 u98 98),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3495⟩,⟨⟨(R u15 Z622 15),(R Z4986 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6316,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u102 (R u86 Z2798 86) 102),Z7171,(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩,Z3741⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z5463,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1977,Z6600,Z1977,Z1977⟩,⟨Z3018,(R Z7370 u104 104),Z3018,Z3018⟩,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4098 u76 76) u107 107),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z965 u84 84),Z5660,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R (R Z2052 u36 36) u38 38),Z6664,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u63 Z3125 63),(R Z7451 u98 98),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u1 Z212 1),(R Z4636 u112 112),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u24 (R u20 Z1188 20) 24),Z5972,(R u24 (R u20 Z1188 20) 24),(R u24 (R u20 Z1188 20) 24)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6831,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3270 63),Z7728,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u1 Z420 1),Z4841,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1400,Z6170,Z1400,Z1400⟩,⟨(R u113 Z2636 113),(R Z7075 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3596⟩,⟨⟨Z692,(R (R Z5053 u76 76) u112 112),Z692,Z692⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6467 u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2871,(R Z7231 u104 104),Z2871,Z2871⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4180,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 (R u20 Z983 20) 24),(R Z5742 u107 107),(R u24 (R u20 Z983 20) 24),(R u24 (R u20 Z983 20) 24)⟩,⟨(R u108 (R u106 Z2165 106) 108),Z6727,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z3185,(R (R Z7590 u98 98) u104 104),Z3185,Z3185⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4709 u112 112),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u90 Z1265 90),Z6020,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u49 Z2524 49),Z6878,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3352,(R Z7766 u98 98),Z3352,Z3352⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4882,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1490,Z6224,Z1490,Z1490⟩,⟨(R u49 Z2719 49),Z7110,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3644⟩,⟨⟨(R u79 Z742 79),Z5143,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1798 100),Z6528,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2921 49),(R Z7255 u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3863⟩⟩,⟨⟨⟨Z88,Z4358,Z88,Z88⟩,⟨(R u86 Z1058 86),(R Z5834 u112 112),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2302,Z6755,Z2302,Z2302⟩,⟨Z3221,Z7639,Z3221,Z3221⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4747 u76 76) u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1325 90),Z6071,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R u113 Z2540 113),(R Z6961 u98 98),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3439⟩,⟨⟨Z567,(R Z4910 u76 76),Z567,Z567⟩,⟨(R u90 Z1533 90),Z6264,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z7136 u98 98),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3701⟩,⟨⟨(R u15 Z760 15),Z5432,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1907 102),(R Z6563 u98 98),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2966,(R Z7333 u98 98),Z2966,Z2966⟩,Z3886⟩⟩,⟨⟨⟨Z139,Z4484,Z139,Z139⟩,⟨(R (R u86 Z1126 86) u88 88),(R (R Z5869 u112 112) u124 124),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2351,Z6792,Z2351,Z2351⟩,⟨(R u127 Z3253 127),Z7685,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z364,Z4801,Z364,Z364⟩,⟨Z1343,Z6127,Z1343,Z1343⟩,⟨(R u113 Z2574 113),Z7037,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3524⟩,⟨⟨(R u79 Z648 79),(R Z4990 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6340,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 Z2815 63),(R Z7178 u98 98),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3758⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5503 u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1984,Z6619,Z1984,Z1984⟩,⟨(R u63 Z3031 63),(R Z7382 u104 104),(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4112 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 (R u20 Z971 20) 24),(R Z5702 u112 112),(R u24 (R u20 Z971 20) 24),(R u24 (R u20 Z971 20) 24)⟩,⟨Z2083,Z6692,Z2083,Z2083⟩,⟨(R u127 Z3151 127),Z7488,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4644 u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1192 24),Z5987,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6836,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3274 63),Z7732,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4847 u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1404,Z6188,Z1404,Z1404⟩,⟨(R u20 Z2656 20),Z7096,(R u20 Z2656 20),(R u20 Z2656 20)⟩,Z3615⟩,⟨⟨Z702,Z5090,Z702,Z702⟩,⟨(R (R Z1735 u36 36) u38 38),Z6484,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u24 Z2878 24),Z7236,(R u24 Z2878 24),(R u24 Z2878 24)⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4320,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 (R u20 Z987 20) 24),(R Z5747 u112 112),(R u24 (R u20 Z987 20) 24),(R u24 (R u20 Z987 20) 24)⟩,⟨(R u108 (R u106 Z2174 106) 108),Z6736,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨Z3191,(R Z7614 u104 104),Z3191,Z3191⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),(R Z4720 u112 112),(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1277,Z6032,Z1277,Z1277⟩,⟨(R u113 Z2528 113),Z6883,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3378,Z7816,Z3378,Z3378⟩⟩,⟨⟨(R u90 Z502 90),(R Z4894 u112 112),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1497,Z6232,Z1497,Z1497⟩,⟨(R u113 Z2733 113),(R Z7118 u98 98),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3663⟩,⟨⟨(R u79 Z746 79),(R Z5168 u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1854 100),(R Z6539 u98 98),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u49 Z2932 49),(R Z7275 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4366,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u86 Z1108 86),(R Z5854 u107 107),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2326,Z6761,Z2326,Z2326⟩,⟨Z3227,(R (R Z7645 u98 98) u104 104),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z335 79),Z4753,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1329 90),Z6091,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u49 Z2544 49),(R Z6982 u98 98),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3456⟩,⟨⟨Z586,(R Z4918 u76 76),Z586,Z586⟩,⟨(R u86 Z1540 86),Z6284,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u86 Z2783 86),Z7148,(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3716⟩,⟨⟨(R u15 Z764 15),(R Z5450 u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1959 102),Z6572,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z7343 u98 98),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,(R Z3958 u112 112)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4504,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u24 Z1130 24),Z5886,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R (R Z2369 u38 38) u42 42),Z6815,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3257 127),(R Z7694 u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u24 Z372 24),Z4808,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1375,Z6136,Z1375,Z1375⟩,⟨(R u49 Z2596 49),Z7049,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3557⟩,⟨⟨(R u79 Z660 79),(R (R Z5008 u76 76) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1629,Z6408,Z1629,Z1629⟩,⟨(R u127 Z2834 127),Z7185,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3762⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5587,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1996,(R Z6631 u104 104),Z1996,Z1996⟩,⟨(R u127 Z3057 127),Z7395,(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4036 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4132,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 (R u20 Z975 20) 24),(R Z5707 u124 124),(R u24 (R u20 Z975 20) 24),(R u24 (R u20 Z975 20) 24)⟩,⟨(R Z2105 u42 42),Z6704,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3162 127),(R Z7578 u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4680 u107 107) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1202 24),Z5996,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2478,(R Z6842 u98 98),Z2478,Z2478⟩,⟨(R (R Z3316 u112 112) u124 124),(R (R Z7748 u98 98) u104 104),(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4855 u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u20 Z1414 20),Z6200,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u100 Z2685 100),(R Z7100 u104 104),(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3620⟩,⟨⟨Z720,Z5101,Z720,Z720⟩,⟨Z1782,Z6500,Z1782,Z1782⟩,⟨(R Z2906 u104 104),Z7245,(R Z2906 u104 104),(R Z2906 u104 104)⟩,Z3845⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4326,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1023,Z5751,Z1023,Z1023⟩,⟨Z2203,Z6744,Z2203,Z2203⟩,⟨Z3197,Z7630,Z3197,Z3197⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R Z4733 u76 76),(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨(R u90 Z1317 90),Z6040,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u113 Z2532 113),(R Z6891 u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3413,(R Z7830 u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z513 15),(R Z4898 u112 112),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1510,Z6244,Z1510,Z1510⟩,⟨(R u113 Z2744 113),Z7122,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3686⟩,⟨⟨(R u79 Z750 79),Z5184,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1892 u38 38),(R (R Z6544 u98 98) u104 104),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2947 113),Z7288,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4440,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z1112 86),(R (R Z5859 u107 107) u112 112),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2338,(R Z6769 u98 98),Z2338,Z2338⟩,⟨(R u63 Z3237 63),Z7656,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4760,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1334 90),Z6100,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u49 Z2548 49),Z6988,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3463⟩,⟨⟨(R Z590 u44 44),(R (R Z4962 u76 76) u112 112),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u90 (R u86 Z1544 86) 90),Z6292,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u102 Z2793 102),(R Z7157 u104 104),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3733⟩,⟨⟨(R u15 Z768 15),(R Z5458 u107 107),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R u102 (R Z1972 u98 98) 102) u104 104),Z6588,(R (R u102 (R Z1972 u98 98) 102) u104 104),(R (R u102 (R Z1972 u98 98) 102) u104 104)⟩,⟨(R u106 Z3008 106),(R (R Z7355 u98 98) u104 104),(R u106 Z3008 106),(R u106 Z3008 106)⟩,Z3990⟩⟩,⟨⟨⟨Z194,(R Z4532 u107 107),Z194,Z194⟩,⟨Z1168,(R Z5926 u104 104),Z1168,Z1168⟩,⟨(R u106 Z2380 106),(R Z6819 u98 98),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3262 127),Z7701,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R Z401 u104 104),Z4812,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1387,Z6148,Z1387,Z1387⟩,⟨(R u49 Z2608 49),Z7056,(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3572⟩,⟨⟨Z677,(R (R Z5032 u76 76) u112 112),Z677,Z677⟩,⟨(R Z1656 u88 88),Z6428,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u127 Z2846 127),(R Z7195 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3773⟩,⟨⟨(R u90 (R u86 Z908 86) 90),(R Z5606 u124 124),(R u90 (R u86 Z908 86) 90),(R u90 (R u86 Z908 86) 90)⟩,⟨(R Z2027 u104 104),(R Z6643 u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3082,Z7423,Z3082,Z3082⟩,Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4076 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z962,(R Z5652 u124 124),Z962,Z962⟩,⟨Z2040,(R Z6652 u104 104),Z2040,Z2040⟩,⟨(R Z3096 u44 44),(R Z7445 u98 98),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4548 u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1180 u88 88),Z5963,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u102 Z2394 102),Z6827,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3267 63),(R Z7717 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z406,Z4835,Z406,Z406⟩,⟨Z1393,Z6163,Z1393,Z1393⟩,⟨(R u113 Z2624 113),Z7070,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3591⟩,⟨⟨Z689,(R Z5050 u76 76),Z689,Z689⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6456 u98 98),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2859,Z7226,Z2859,Z2859⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4168 u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z980 20),Z5731,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u106 Z2119 106),Z6719,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3175,Z7586,Z3175,Z3175⟩⟩,⟨⟨(R Z269 u38 38),Z4700,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1260 u26 26),Z6008,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u49 Z2515 49),(R Z6865 u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3324,(R Z7763 u98 98),Z3324,Z3324⟩⟩,⟨⟨(R Z480 u26 26),(R Z4879 u112 112),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1454,Z6212,Z1454,Z1454⟩,⟨(R u49 Z2706 49),Z7107,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3639⟩,⟨⟨(R u15 Z732 15),Z5135,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1788 u36 36),Z6517,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R Z7250 u98 98) u104 104),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4352,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u86 Z1052 86),Z5829,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2295,Z6752,Z2295,Z2295⟩,⟨Z3203,Z7635,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z309 15),(R Z4743 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1322 90),Z6060,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u113 Z2537 113),Z6914,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3433,Z7852,Z3433,Z3433⟩⟩,⟨⟨(R u79 Z550 79),(R Z4903 u124 124),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u86 Z1528 86),(R Z6254 u98 98),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R Z2774 u38 38),(R Z7133 u98 98),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3694⟩,⟨⟨(R u79 Z757 79),(R Z5190 u124 124),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1900 102),(R Z6557 u98 98),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2958 113),Z7295,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4464 u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u86 Z1123 86) u88 88),(R Z5866 u124 124),(R (R u86 Z1123 86) u88 88),(R (R u86 Z1123 86) u88 88)⟩,⟨Z2345,(R Z6786 u104 104),Z2345,Z2345⟩,⟨(R u127 Z3250 127),(R Z7672 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u24 Z356 24),(R Z4766 u124 124),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u90 Z1339 90),Z6120,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u113 Z2569 113),(R Z7018 u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3496⟩,⟨⟨(R u15 Z634 15),(R (R Z4987 u76 76) u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6320,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u102 (R u86 Z2799 86) 102),Z7172,(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,Z3745⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5485,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1978,(R Z6603 u104 104),Z1978,Z1978⟩,⟨(R u63 Z3019 63),Z7374,(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4100 u76 76) u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z966 u84 84),Z5662,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6667,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u63 Z3127 63),(R Z7470 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z213 1),Z4637,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 (R u20 Z1189 20) 24),Z5980,(R u24 (R u20 Z1189 20) 24),(R u24 (R u20 Z1189 20) 24)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6832 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3271 63),Z7729,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4843 u107 107),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1401,Z6172,Z1401,Z1401⟩,⟨Z2645,Z7078,Z2645,Z2645⟩,Z3601⟩,⟨⟨Z693,(R (R Z5054 u76 76) u124 124),Z693,Z693⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6468 u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u24 Z2872 24),Z7232,(R u24 Z2872 24),(R u24 Z2872 24)⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4184 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z984 20),(R Z5743 u112 112),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6729,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3186,(R Z7594 u98 98),Z3186,Z3186⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4710 u112 112),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u90 Z1267 90),Z6023,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u113 Z2525 113),Z6879,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3359,(R Z7767 u98 98),Z3359,Z3359⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R (R Z4890 u107 107) u112 112),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨Z1494,Z6227,Z1494,Z1494⟩,⟨(R u113 Z2727 113),(R Z7111 u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3645⟩,⟨⟨(R u79 Z743 79),(R Z5144 u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1817 u107 107),Z6532,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u49 Z2926 49),(R Z7256 u98 98),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4360,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u86 Z1059 86),(R Z5835 u124 124),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2312,Z6756,Z2312,Z2312⟩,⟨Z3224,Z7640,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z328 79),(R Z4748 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1326 90),(R Z6075 u104 104),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2541,Z6969,Z2541,Z2541⟩,Z3451⟩,⟨⟨Z568,(R Z4913 u76 76),Z568,Z568⟩,⟨(R u90 (R u86 Z1537 86) 90),(R Z6268 u104 104),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R (R Z2778 u22 22) u38 38),Z7141,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3703⟩,⟨⟨(R u15 Z761 15),Z5440,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1911,(R Z6564 u98 98),Z1911,Z1911⟩,⟨Z2976,(R Z7336 u104 104),Z2976,Z2976⟩,Z3914⟩⟩,⟨⟨⟨Z141,(R Z4492 u107 107),Z141,Z141⟩,⟨(R u86 Z1127 86),(R Z5870 u112 112),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2352,Z6806,Z2352,Z2352⟩,⟨(R u127 Z3254 127),Z7687,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u24 Z365 24),Z4802,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1364,Z6128,Z1364,Z1364⟩,⟨(R Z2593 u98 98),Z7041,(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3525⟩,⟨⟨(R u79 Z656 79),(R Z4991 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6347,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 Z2824 63),Z7180,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3759⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5505 u112 112),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1989,Z6620,Z1989,Z1989⟩,⟨(R u63 Z3035 63),Z7392,(R u63 Z3035 63),(R u63 Z3035 63)⟩,(R Z4028 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4116 u76 76) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z972 20),(R Z5704 u112 112),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z2095,Z6696,Z2095,Z2095⟩,⟨(R u127 Z3152 127),Z7567,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z227 65),Z4648,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 (R u20 Z1199 20) 24),Z5988,(R u24 (R u20 Z1199 20) 24),(R u24 (R u20 Z1199 20) 24)⟩,⟨Z2468,Z6837,Z2468,Z2468⟩,⟨(R u127 Z3292 127),(R Z7745 u98 98),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4848,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u20 Z1411 20),Z6192,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u20 Z2665 20),(R Z7097 u98 98),(R u20 Z2665 20),(R u20 Z2665 20)⟩,Z3616⟩,⟨⟨Z708,Z5091,Z708,Z708⟩,⟨(R (R Z1736 u36 36) u42 42),Z6488,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2880,(R Z7238 u98 98),Z2880,Z2880⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4322,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 (R u20 Z988 20) 24),(R (R Z5748 u112 112) u124 124),(R u24 (R u20 Z988 20) 24),(R u24 (R u20 Z988 20) 24)⟩,⟨(R u108 (R u106 Z2175 106) 108),Z6737,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨Z3194,(R Z7617 u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u86 Z287 86),(R Z4724 u124 124),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1287,Z6035,Z1287,Z1287⟩,⟨(R u113 Z2529 113),Z6888,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3380,Z7817,Z3380,Z3380⟩⟩,⟨⟨(R u106 (R u90 Z504 90) 106),Z4895,(R u106 (R u90 Z504 90) 106),(R u106 (R u90 Z504 90) 106)⟩,⟨Z1500,Z6234,Z1500,Z1500⟩,⟨(R u113 Z2738 113),Z7119,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3665⟩,⟨⟨(R u79 Z747 79),Z5169,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z6540 u98 98),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u113 Z2940 113),(R Z7276 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4368,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u86 Z1109 86),(R Z5856 u107 107),(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨Z2327,Z6762,Z2327,Z2327⟩,⟨Z3228,(R Z7646 u98 98),Z3228,Z3228⟩⟩,⟨⟨(R u79 Z340 79),Z4755,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1330 90),Z6092,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u49 Z2545 49),Z6983,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3458⟩,⟨⟨(R Z587 u44 44),(R (R Z4919 u76 76) u124 124),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u86 Z1541 86),Z6286,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u102 Z2787 102),(R Z7154 u104 104),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3719⟩,⟨⟨(R u15 Z765 15),Z5451,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1960 102),(R Z6575 u104 104),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z7346 u104 104),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,(R Z3966 u124 124)⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4508 u124 124),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u24 Z1133 24),Z5890,(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨(R (R Z2370 u38 38) u42 42),Z6816,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3258 127),(R Z7695 u98 98),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u24 Z373 24),(R Z4809 u112 112),(R u24 Z373 24),(R u24 Z373 24)⟩,⟨Z1376,Z6140,Z1376,Z1376⟩,⟨(R u49 Z2597 49),Z7050,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3559⟩,⟨⟨Z669,(R Z5009 u76 76),Z669,Z669⟩,⟨(R Z1653 u88 88),(R Z6412 u98 98),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u127 Z2837 127),Z7186,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3763⟩,⟨⟨Z864,Z5595,Z864,Z864⟩,⟨Z2001,(R Z6632 u104 104),Z2001,Z2001⟩,⟨(R u127 Z3062 127),Z7397,(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4140,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 (R u20 Z976 20) 24),(R Z5726 u107 107),(R u24 (R u20 Z976 20) 24),(R u24 (R u20 Z976 20) 24)⟩,⟨(R Z2107 u42 42),Z6708,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3163 127),(R Z7581 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4684 u107 107),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u24 (R Z1206 u22 22) 24),Z6000,(R u24 (R Z1206 u22 22) 24),(R u24 (R Z1206 u22 22) 24)⟩,⟨(R Z2479 u44 44),(R Z6844 u98 98),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3317,(R (R Z7750 u98 98) u104 104),Z3317,Z3317⟩⟩,⟨⟨Z455,Z4856,Z455,Z455⟩,⟨(R u90 Z1421 90),Z6203,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R (R Z2695 u84 84) u124 124),Z7103,(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,Z3632⟩,⟨⟨Z721,(R Z5125 u124 124),Z721,Z721⟩,⟨Z1783,Z6504,Z1783,Z1783⟩,⟨(R Z2907 u88 88),Z7246,(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4327,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1037,(R Z5752 u124 124),Z1037,Z1037⟩,⟨Z2204,Z6746,Z2204,Z2204⟩,⟨Z3198,Z7631,Z3198,Z3198⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R Z4736 u76 76),(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨(R u90 Z1318 90),Z6044,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u113 Z2533 113),(R Z6894 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3417,(R Z7831 u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4899 u112 112) u124 124),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1516,Z6246,Z1516,Z1516⟩,⟨(R u113 Z2745 113),Z7124,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3689⟩,⟨⟨(R u79 Z751 79),(R Z5185 u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1893 u38 38),(R Z6547 u98 98),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2952 113),Z7289,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4448 u107 107),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u86 Z1119 86),(R (R Z5860 u107 107) u124 124),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2339,Z6775,Z2339,Z2339⟩,⟨(R u63 Z3241 63),Z7663,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4762 u107 107),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1335 90),Z6104,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u49 Z2549 49),Z6991,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3465⟩,⟨⟨(R Z591 u44 44),(R Z4963 u76 76),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u90 Z1545 90),Z6304,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u86 Z2794 86),Z7159,(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3735⟩,⟨⟨(R u79 Z786 79),(R Z5460 u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u104 104),Z6592,(R (R u102 (R Z1973 u98 98) 102) u104 104),(R (R u102 (R Z1973 u98 98) 102) u104 104)⟩,⟨(R u90 Z3009 90),(R Z7359 u98 98),(R u90 Z3009 90),(R u90 Z3009 90)⟩,Z3992⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4536,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1171,Z5942,Z1171,Z1171⟩,⟨(R u102 Z2382 102),Z6821,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3263 127),Z7708,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4827,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1388,Z6153,Z1388,Z1388⟩,⟨(R u49 Z2610 49),Z7057,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3575⟩,⟨⟨Z678,(R Z5033 u76 76),Z678,Z678⟩,⟨(R Z1657 u88 88),Z6440,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u127 Z2847 127),Z7198,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3774⟩,⟨⟨Z917,Z5607,Z917,Z917⟩,⟨(R Z2028 u104 104),(R Z6644 u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3086,(R Z7427 u104 104),Z3086,Z3086⟩,(R Z4052 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4080 u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z963,Z5655,Z963,Z963⟩,⟨Z2050,Z6660,Z2050,Z2050⟩,⟨(R Z3097 u44 44),(R (R Z7446 u98 98) u104 104),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u1 Z207 1),Z4552,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1181,Z5964,Z1181,Z1181⟩,⟨Z2401,Z6828,Z2401,Z2401⟩,⟨(R u63 Z3268 63),Z7719,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4836 u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1394,Z6164,Z1394,Z1394⟩,⟨(R u113 Z2633 113),Z7071,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3593⟩,⟨⟨Z690,(R (R Z5051 u76 76) u112 112),Z690,Z690⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6460,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2860,Z7227,Z2860,Z2860⟩,Z3813⟩⟩,⟨⟨⟨Z35,Z4172,Z35,Z35⟩,⟨(R u24 (R u20 Z981 20) 24),(R (R Z5739 u107 107) u112 112),(R u24 (R u20 Z981 20) 24),(R u24 (R u20 Z981 20) 24)⟩,⟨(R Z2135 u107 107),Z6720,(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨Z3177,Z7587,Z3177,Z3177⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4704 u124 124),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u90 Z1262 90),Z6015,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u49 Z2518 49),(R Z6867 u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3326,(R Z7764 u98 98),Z3326,Z3326⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z4880,(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨Z1470,Z6220,Z1470,Z1470⟩,⟨(R u49 Z2707 49),(R Z7108 u98 98),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3641⟩,⟨⟨(R u15 Z735 15),(R Z5136 u124 124),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1789 u36 36),Z6520,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2912,(R Z7253 u98 98),Z2912,Z2912⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4354 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u86 Z1053 86),(R Z5830 u124 124),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2300,Z6753,Z2300,Z2300⟩,⟨Z3208,(R Z7636 u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4745 u76 76) u107 107),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u90 Z1323 90),(R Z6063 u98 98),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u113 Z2538 113),Z6929,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3434⟩,⟨⟨(R u79 Z555 79),(R Z4908 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1530,(R Z6256 u98 98),Z1530,Z1530⟩,⟨(R Z2775 u22 22),(R Z7134 u98 98),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3696⟩,⟨⟨Z758,Z5191,Z758,Z758⟩,⟨(R u102 Z1901 102),(R Z6559 u98 98),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2961,Z7330,Z2961,Z2961⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4468,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R u86 Z1124 86) u88 88),Z5867,(R (R u86 Z1124 86) u88 88),(R (R u86 Z1124 86) u88 88)⟩,⟨Z2347,Z6789,Z2347,Z2347⟩,⟨(R u127 Z3251 127),Z7683,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u24 Z359 24),Z4767,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u90 Z1340 90),Z6124,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u113 Z2571 113),Z7031,(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3517⟩,⟨⟨(R u79 Z645 79),(R Z4988 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6328,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2806,Z7176,Z2806,Z2806⟩,Z3746⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5496 u107 107),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1980,Z6608,Z1980,Z1980⟩,⟨(R u63 Z3024 63),(R Z7380 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4104 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z967 u84 84),Z5684,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2055 u36 36),Z6668,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u63 Z3128 63),Z7485,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z221 65),Z4638,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1190 24),Z5984,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6833,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3272 63),Z7730,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4845 u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u20 Z1402 20),Z6176,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2647,Z7080,Z2647,Z2647⟩,Z3613⟩,⟨⟨Z694,(R Z5055 u76 76),Z694,Z694⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z6472,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨Z2873,Z7234,Z2873,Z2873⟩,Z3820⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4188,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z985 20),Z5744,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R u106 Z2168 106),Z6730,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3188,(R Z7595 u98 98),Z3188,Z3188⟩⟩,⟨⟨(R u86 Z276 86),(R Z4712 u112 112),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u90 Z1268 90),Z6024,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u113 Z2526 113),Z6881,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3372,(R Z7768 u98 98),Z3372,Z3372⟩⟩,⟨⟨(R u90 Z491 90),(R Z4891 u107 107),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1495,Z6228,Z1495,Z1495⟩,⟨(R u113 Z2731 113),Z7115,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3649⟩,⟨⟨(R u79 Z744 79),Z5145,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z6535 u98 98),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u49 Z2929 49),Z7269,(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4362 u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1075,Z5836,Z1075,Z1075⟩,⟨Z2318,(R Z6757 u104 104),Z2318,Z2318⟩,⟨Z3225,Z7641,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4749 u76 76) u124 124),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1327 90),Z6080,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u49 Z2542 49),Z6970,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3452⟩,⟨⟨Z576,(R Z4916 u76 76),Z576,Z576⟩,⟨(R u90 Z1538 90),Z6272,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R (R Z2779 u22 22) u38 38),Z7143,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3704⟩,⟨⟨(R u15 Z762 15),Z5443,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1923,(R Z6567 u98 98),Z1923,Z1923⟩,⟨(R Z2986 u42 42),Z7340,(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3930⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4496,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R (R u86 Z1128 86) u88 88),(R (R Z5871 u112 112) u124 124),(R (R u86 Z1128 86) u88 88),(R (R u86 Z1128 86) u88 88)⟩,⟨Z2358,Z6807,Z2358,Z2358⟩,⟨(R u127 Z3255 127),(R (R Z7690 u98 98) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z366,Z4805,Z366,Z366⟩,⟨Z1366,(R Z6131 u98 98),Z1366,Z1366⟩,⟨Z2594,Z7042,Z2594,Z2594⟩,Z3551⟩,⟨⟨(R u79 Z657 79),(R (R Z4998 u76 76) u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1606,Z6348,Z1606,Z1606⟩,⟨(R u63 Z2826 63),(R Z7181 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3760⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5506 u124 124),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1990,Z6624,Z1990,Z1990⟩,⟨(R u63 Z3036 63),Z7393,(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4120 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z973 20),(R Z5705 u124 124),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2102,Z6700,Z2102,Z2102⟩,⟨(R u127 Z3153 127),(R Z7568 u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4676 u107 107),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 (R u20 Z1200 20) 24),(R Z5991 u98 98),(R u24 (R u20 Z1200 20) 24),(R u24 (R u20 Z1200 20) 24)⟩,⟨(R Z2475 u44 44),Z6838,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3294 127),(R Z7746 u98 98),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4851,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u20 Z1412 20),(R Z6195 u98 98),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R Z2668 u36 36),Z7098,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3618⟩,⟨⟨Z718,(R Z5098 u112 112),Z718,Z718⟩,⟨(R (R Z1737 u38 38) u42 42),Z6492,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2886,(R Z7241 u104 104),Z2886,Z2886⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4324,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 (R u20 Z989 20) 24),(R Z5749 u112 112),(R u24 (R u20 Z989 20) 24),(R u24 (R u20 Z989 20) 24)⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z6738 u98 98),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3195,Z7621,Z3195,Z3195⟩⟩,⟨⟨(R u102 Z288 102),Z4728,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u90 Z1315 90),Z6036,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u113 Z2530 113),Z6889,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3395,(R Z7828 u104 104),Z3395,Z3395⟩⟩,⟨⟨(R u106 (R u90 Z505 90) 106),(R Z4896 u124 124),(R u106 (R u90 Z505 90) 106),(R u106 (R u90 Z505 90) 106)⟩,⟨Z1503,Z6236,Z1503,Z1503⟩,⟨(R u113 Z2739 113),Z7120,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3668⟩,⟨⟨(R u79 Z748 79),(R Z5178 u107 107),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R u100 (R Z1867 u98 98) 100) u104 104),(R (R Z6541 u98 98) u104 104),(R (R u100 (R Z1867 u98 98) 100) u104 104),(R (R u100 (R Z1867 u98 98) 100) u104 104)⟩,⟨(R u113 Z2943 113),(R Z7277 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4424,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u86 Z1110 86),(R (R Z5857 u107 107) u112 112),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2329,Z6767,Z2329,Z2329⟩,⟨Z3229,(R Z7648 u98 98),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z341 79),Z4756,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1331 90),Z6096,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u49 Z2546 49),Z6984,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3460⟩,⟨⟨(R Z588 u44 44),(R Z4920 u76 76),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1542,Z6288,Z1542,Z1542⟩,⟨(R u102 (R u86 Z2789 86) 102),(R Z7155 u104 104),(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,Z3722⟩,⟨⟨(R u15 Z766 15),Z5453,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1970 102),(R Z6576 u104 104),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u90 Z2998 90),Z7350,(R u90 Z2998 90),(R u90 Z2998 90)⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4512,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1148,Z5906,Z1148,Z1148⟩,⟨(R (R Z2373 u38 38) u42 42),Z6817,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u127 Z3260 127),(R Z7696 u98 98),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z375,Z4810,Z375,Z375⟩,⟨Z1381,(R Z6143 u104 104),Z1381,Z1381⟩,⟨(R u49 Z2598 49),Z7052,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3560⟩,⟨⟨Z671,(R (R Z5010 u76 76) u124 124),Z671,Z671⟩,⟨(R Z1654 u88 88),Z6416,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u127 Z2840 127),(R Z7192 u98 98),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3764⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R Z5602 u107 107),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R Z2024 u104 104),(R Z6639 u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3073,(R Z7416 u104 104),Z3073,Z3073⟩,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4144,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 (R u20 Z977 20) 24),(R Z5728 u112 112),(R u24 (R u20 Z977 20) 24),(R u24 (R u20 Z977 20) 24)⟩,⟨(R Z2108 u42 42),Z6711,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3164 127),Z7582,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4688 u107 107) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1235,(R Z6003 u104 104),Z1235,Z1235⟩,⟨(R u49 Z2509 49),(R Z6845 u98 98),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3318,(R (R Z7751 u98 98) u104 104),Z3318,Z3318⟩⟩,⟨⟨Z459,(R Z4857 u124 124),Z459,Z459⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),Z6204,(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨Z2700,Z7104,Z2700,Z2700⟩,Z3633⟩,⟨⟨Z722,Z5126,Z722,Z722⟩,⟨Z1785,(R Z6507 u104 104),Z1785,Z1785⟩,⟨(R (R Z2908 u88 88) u104 104),Z7247,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4328,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1046 u22 22),(R Z5823 u107 107),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2205,Z6747,Z2205,Z2205⟩,⟨Z3199,Z7632,Z3199,Z3199⟩⟩,⟨⟨Z300,(R Z4738 u76 76),Z300,Z300⟩,⟨(R u90 Z1319 90),Z6052,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u113 Z2534 113),Z6899,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3418,(R Z7832 u104 104),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z518 15),(R Z4900 u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1525 u22 22) u26 26),Z6248,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2750,Z7125,Z2750,Z2750⟩,Z3690⟩,⟨⟨(R u79 Z753 79),(R Z5187 u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1894 u38 38),(R Z6548 u98 98),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2953 113),Z7290,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4452,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 Z1120 86),(R Z5863 u112 112),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z2342,Z6776,Z2342,Z2342⟩,⟨(R u63 Z3247 63),(R Z7667 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z349,Z4763,Z349,Z349⟩,⟨(R u90 Z1336 90),Z6106,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u49 Z2550 49),(R (R Z6994 u98 98) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3467⟩,⟨⟨Z618,(R Z4979 u76 76),Z618,Z618⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6308,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u102 (R u86 Z2795 86) 102),Z7167,(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩,Z3737⟩,⟨⟨(R u79 Z787 79),Z5461,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 (R Z1975 u98 98) 102),Z6595,(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨(R u106 (R u90 Z3010 90) 106),(R Z7360 u98 98),(R u106 (R u90 Z3010 90) 106),(R u106 (R u90 Z3010 90) 106)⟩,Z4000⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4540 u112 112),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1176 u88 88),Z5956,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u102 Z2383 102),(R Z6822 u104 104),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3264,(R Z7714 u104 104),Z3264,Z3264⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4830,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1389,Z6156,Z1389,Z1389⟩,⟨(R u113 Z2621 113),(R Z7061 u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3578⟩,⟨⟨Z682,(R (R Z5044 u76 76) u107 107),Z682,Z682⟩,⟨Z1659,Z6444,Z1659,Z1659⟩,⟨(R u127 Z2849 127),Z7201,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3794⟩,⟨⟨(R u20 Z922 20),(R Z5640 u107 107),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2029,(R Z6647 u104 104),Z2029,Z2029⟩,⟨(R Z3092 u44 44),(R Z7437 u104 104),(R Z3092 u44 44),(R Z3092 u44 44)⟩,(R Z4062 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24843 ok24843)
