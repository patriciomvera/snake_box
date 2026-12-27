import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s31180 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3482023) (lf 945837291111841812) (lf 57349)) (node (lf 57727649128485) (lf 7084387473004291375120) (lf 1098997064119550032) (lf 57727649128485)) (node (lf 1663051) (lf 113262583201856) (lf 1663051) (lf 1663051)) (node (lf 16846332147) (lf 127550328922192) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624254603) (lf 107213658325020) (lf 1062958370958917668) (lf 13624254603)) (node (lf 91277957943850287122169870) (lf 1015832) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12544308436063486623764) (lf 115461539487826) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 136904835801273) (lf 93461709930504) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12013723795) (lf 1597530) (lf 882806686598234160) (lf 12013723795)) (node (lf 1515577) (lf 7895981175048344272936) (lf 1515577) (lf 1515577)) (node (lf 7047258181) (lf 105013293219860) (lf 7047258181) (lf 7047258181)) (node (lf 3293449) (lf 1062977062656868360) (lf 3293449) (lf 3293449))) (node (node (lf 1319067) (lf 13087244378) (lf 7969903268128231079992) (lf 1319067)) (node (lf 516143) (lf 864785692092792876) (lf 516143) (lf 516143)) (node (lf 16846250155) (lf 115461539381296) (lf 16846250155) (lf 16846250155)) (node (lf 3350935) (lf 9002902897670079692812) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335431) (lf 3187075) (lf 882796790993436708) (lf 1335431)) (node (lf 32438747504683) (lf 963849491134988304) (lf 32438747504683) (lf 32438747504683)) (node (lf 1941701) (lf 14362034262) (lf 1941701) (lf 1941701)) (node (lf 13724936101522781798484) (lf 1099008059235991647) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 11611021453) (lf 136352529055772) (lf 6936741474914936373286) (lf 11611021453)) (node (lf 62125695688745) (lf 117653784674328) (lf 62125695688745) (lf 62125695688745)) (node (lf 1777753) (lf 108858027065352) (lf 1777753) (lf 1777753)) (node (lf 68727329366077) (lf 118753161773064) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10000416900) (lf 107214598258742) (lf 891820483057057840) (lf 10000416900)) (node (lf 136901614297257) (lf 11274977320) (lf 136901614297257) (lf 136901614297257)) (node (lf 7047274567) (lf 107764957872164) (lf 7047274567) (lf 7047274567)) (node (lf 3424537) (lf 891789696731217932) (lf 3424537) (lf 3424537))) (node (node (lf 4362346513) (lf 774698303697944592) (lf 7969885255928744820796) (lf 4362346513)) (node (lf 1153027620231119008) (lf 102266258800686) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 132507057823917) (lf 1098983324385181746) (lf 132507057823917) (lf 132507057823917)) (node (lf 3424585) (lf 972858889278357524) (lf 3424585) (lf 3424585)))) (node (node (node (lf 2483200005) (lf 13086916643) (lf 103358119936036) (lf 2483200005)) (node (lf 1417261) (lf 819747494782369816) (lf 1417261) (lf 1417261)) (node (lf 113813011087502) (lf 864793391358541882) (lf 113813011087502) (lf 113813011087502)) (node (lf 16712130743) (lf 828743699054886920) (lf 16712130743) (lf 16712130743))) (node (node (lf 13892706439) (lf 819749701120606252) (lf 1098969576328790054) (lf 13892706439)) (node (lf 91882494582086001678942224) (lf 94566321848348) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 778327) (lf 860268902083624972) (lf 778327) (lf 778327)) (node (lf 2105595) (lf 882808885621522440) (lf 2105595) (lf 2105595))) (node (node (lf 48932092846101) (lf 105564055748672) (lf 115454224498736) (lf 48932092846101)) (node (lf 103916399583387) (lf 1080956277062533160) (lf 103916399583387) (lf 103916399583387)) (node (lf 8121032807) (lf 860288695038050342) (lf 8121032807) (lf 8121032807)) (node (lf 3178789) (lf 7969759128750899150860) (lf 3178789) (lf 3178789))) (node (node (lf 10773348923200854310916) (lf 9150341744470226436112) (lf 8707755023276515573828) (lf 10773348923200854310916)) (node (lf 6912794631) (lf 7896071250339426730030) (lf 6912794631) (lf 6912794631)) (node (lf 16040911023) (lf 909834889686761540) (lf 16040911023) (lf 16040911023)) (node (lf 3293523) (lf 1044916484390125588) (lf 3293523) (lf 3293523)))) (node (node (node (lf 891803995751956615) (lf 963859940119330832) (lf 1062950674377408548) (lf 891803995751956615)) (node (lf 59926672416781) (lf 11677319192) (lf 59926672416781) (lf 59926672416781)) (node (lf 133605092909203) (lf 113258019897422) (lf 133605092909203) (lf 133605092909203)) (node (lf 113643749955257345633878072) (lf 103358119837704) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 87970662170764) (lf 1080971124630487086) (lf 882798990822244394) (lf 87970662170764)) (node (lf 8929061901273685835922) (lf 1015836) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1990885) (lf 945832893937762316) (lf 1990885) (lf 1990885)) (node (lf 8657969217) (lf 108857020432392) (lf 8657969217) (lf 8657969217))) (node (node (lf 15944730714125) (lf 10939482196) (lf 9002902918560800620594) (lf 15944730714125)) (node (lf 68723570860061) (lf 105564659515436) (lf 68723570860061) (lf 68723570860061)) (node (lf 1117020816129425576) (lf 945860936517435434) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3178801) (lf 7231952416195958210572) (lf 3178801) (lf 3178801))) (node (node (lf 8486285992611741450374) (lf 9150368766067990708240) (lf 7748542346939895201862) (lf 8486285992611741450374)) (node (lf 5973270537) (lf 1116988373421981742) (lf 5973270537) (lf 5973270537)) (node (lf 111225898279994892218925104) (lf 108858027147334) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3228003) (lf 8707709960891962720276) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 548869) (lf 3228021) (lf 1098959680724140052) (lf 548869)) (node (lf 31339370061833) (lf 7896071233846752313360) (lf 9002984000946279481426) (lf 31339370061833)) (node (lf 12175328513094792527882) (lf 131954281152576) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16577880243) (lf 972892981051457618) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624500363) (lf 1335324) (lf 1098989367538040868) (lf 13624500363)) (node (lf 131403384971431) (lf 864793387331960856) (lf 131403384971431) (lf 131403384971431)) (node (lf 103367511432038939215151126) (lf 105013292728328) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9187586568371679461560) (lf 891806189405683720) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14161436819) (lf 16107724912) (lf 945857082320945200) (lf 14161436819)) (node (lf 31339772715033) (lf 774711503206318120) (lf 31339772715033) (lf 31339772715033)) (node (lf 7315693605) (lf 972882532805312532) (lf 7315693605) (lf 7315693605)) (node (lf 3326221) (lf 666609713886167052) (lf 3326221) (lf 3326221))) (node (node (lf 1269911) (lf 756683904919994384) (lf 1098979471933440056) (lf 1269911)) (node (lf 1564847) (lf 864785694777147436) (lf 1564847) (lf 1564847)) (node (lf 68727060930661) (lf 129749620613168) (lf 68727060930661) (lf 68727060930661)) (node (lf 3473729) (lf 1044912086343876620) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1597579) (lf 3416479) (lf 1062940778772611108) (lf 1597579)) (node (lf 90068884478223274941366282) (lf 9150666003643397701648) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129755929673868) (lf 1015898) (lf 129755929673868) (lf 129755929673868)) (node (lf 136355885498596) (lf 76969035268104) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1140973579) (lf 878297596123529256) (lf 1044926379994775590) (lf 1140973579)) (node (lf 35737416605737) (lf 774711497837576220) (lf 35737416605737) (lf 35737416605737)) (node (lf 5973401625) (lf 6375997448) (lf 5973401625) (lf 5973401625)) (node (lf 14020088513050675347516) (lf 97861903990792) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 3691192343) (lf 927843788759089210) (lf 1044942872669356080) (lf 3691192343)) (node (lf 136352328261814) (lf 7084369471799921393704) (lf 136352328261814) (lf 136352328261814)) (node (lf 7986798631) (lf 12818448420) (lf 7986798631) (lf 7986798631)) (node (lf 3375389) (lf 1062926485121433612) (lf 3375389) (lf 3375389))) (node (node (lf 303139) (lf 837748699420655632) (lf 8560199080687033729084) (lf 303139)) (node (lf 614467) (lf 11677679662) (lf 614467) (lf 614467)) (node (lf 1957999) (lf 1062954527768805432) (lf 1957999) (lf 1957999)) (node (lf 3244363) (lf 7231871355800711905300) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13221601413) (lf 774708755769425936) (lf 118753161773092) (lf 13221601413)) (node (lf 59926672416811) (lf 1080956277062172696) (lf 59926672416811) (lf 59926672416811)) (node (lf 7583965263) (lf 9150512907644345892928) (lf 7583965263) (lf 7583965263)) (node (lf 16577781943) (lf 909808493555515400) (lf 16577781943) (lf 16577781943))) (node (node (lf 9346855575561) (lf 94568939421740) (lf 93463857463338) (lf 9346855575561)) (node (lf 63225878470707) (lf 95663149137948) (lf 63225878470707) (lf 63225878470707)) (node (lf 2105505) (lf 860280996711710732) (lf 2105505) (lf 2105505)) (node (lf 2056439) (lf 945859281344233480) (lf 2056439) (lf 2056439))) (node (node (lf 84628054252200188107210772) (lf 1116999922857476160) (lf 134148203872304) (lf 84628054252200188107210772)) (node (lf 138001260109995) (lf 95669054717996) (lf 138001260109995) (lf 138001260109995)) (node (lf 8121032745) (lf 972882534013272102) (lf 8121032745) (lf 8121032745)) (node (lf 3309861) (lf 828739301008605196) (lf 3309861) (lf 3309861))) (node (node (lf 30239724199943) (lf 6715389541134645952528) (lf 945863679390908484) (lf 30239724199943)) (node (lf 963883583311200390) (lf 864786794288775214) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 62129856946225) (lf 107758515519556) (lf 62129856946225) (lf 62129856946225)) (node (lf 3408215) (lf 7231952420594004721684) (lf 3408215) (lf 3408215)))) (node (node (node (lf 2751668233) (lf 107212048400400) (lf 972880879511109668) (lf 2751668233)) (node (lf 59927477723149) (lf 1080959575597105176) (lf 59927477723149) (lf 59927477723149)) (node (lf 133055068520594) (lf 136347495645268) (lf 133055068520594) (lf 133055068520594)) (node (lf 136905775456473) (lf 5369004040) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10738606222) (lf 13087719478) (lf 8560181056392919564330) (lf 10738606222)) (node (lf 93696104730989123407757334) (lf 1080969471201902620) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990887) (lf 1062954524816015372) (lf 1990887) (lf 1990887)) (node (lf 2105585) (lf 1098987168514752520) (lf 2105585) (lf 2105585))) (node (node (lf 10477894764999764770828) (lf 136352529055828) (lf 9003056040948131495986) (lf 10477894764999764770828)) (node (lf 68723570745373) (lf 11543461932) (lf 68723570745373) (lf 68723570745373)) (node (lf 7449976939) (lf 1062954526829281322) (lf 7449976939) (lf 7449976939)) (node (lf 3195187) (lf 8707691942095406694412) (lf 3195187) (lf 3195187))) (node (node (lf 26940786663461) (lf 105562780467216) (lf 1098987168514834502) (lf 26940786663461)) (node (lf 5436383241) (lf 12214501430) (lf 5436383241) (lf 5436383241)) (node (lf 1153054011731837160) (lf 111063492853834) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3211625) (lf 7748515297854340235284) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 9002983966861419020308) (lf 77978150488493595035746308)) (node (lf 89464347826477860678582280) (lf 864770301614358544) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 13893197963) (lf 131955220676686) (lf 13893197963) (lf 13893197963)) (node (lf 9224480056519836713138) (lf 1098993770618060882) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 80999653353768227677749252) (lf 105564055535644) (lf 134148203872292) (lf 80999653353768227677749252)) (node (lf 1071961176664260750) (lf 105558753935384) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 119311441649815) (lf 105014500835336) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389615707) (lf 97859890708488) (lf 8389615707) (lf 8389615707))) (node (node (lf 10182728842672787832836) (lf 878304194132918326) (lf 1098979471933243440) (lf 10182728842672787832836)) (node (lf 66524816023593) (lf 783718699776720936) (lf 66524816023593) (lf 66524816023593)) (node (lf 15906709733) (lf 1098983322371915796) (lf 15906709733) (lf 15906709733)) (node (lf 3490065) (lf 666609716033650700) (lf 3490065) (lf 3490065))) (node (node (lf 1564823) (lf 819734300642705424) (lf 9002983986652628320312) (lf 1564823)) (node (lf 96718788228421268288176160) (lf 1116987273641623596) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 13429734148749317144620) (lf 882803389875388466) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3178821) (lf 8707908114877520871436) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1089541) (lf 3539325) (lf 882798990016725028) (lf 1089541)) (node (lf 129204361732267) (lf 229400) (lf 129204361732267) (lf 129204361732267)) (node (lf 61028197556239) (lf 7084387493895012302902) (lf 61028197556239) (lf 61028197556239)) (node (lf 8121147479) (lf 891789696731021320) (lf 8121147479) (lf 8121147479))) (node (node (lf 5301985295) (lf 878307491728326696) (lf 7305739406784581795878) (lf 5301985295)) (node (lf 62126769446957) (lf 92367298560028) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526426865689) (lf 118760074313736) (lf 66526426865689) (lf 66526426865689)) (node (lf 1056879) (lf 891813885987192840) (lf 1056879) (lf 1056879))) (node (node (lf 14429642899) (lf 102265520865338) (lf 108857020432432) (lf 14429642899)) (node (lf 1531963) (lf 7600923341861002149928) (lf 1531963) (lf 1531963)) (node (lf 15638257863) (lf 118760074313764) (lf 15638257863) (lf 15638257863)) (node (lf 3490077) (lf 747674509326467084) (lf 3490077) (lf 3490077))) (node (node (lf 1368227) (lf 79173158928400) (lf 9002956967253887303740) (lf 1368227)) (node (lf 1663171) (lf 7084369475098456277038) (lf 1663171) (lf 1663171)) (node (lf 7449731119) (lf 105015977574460) (lf 7449731119) (lf 7449731119)) (node (lf 3359055) (lf 8707628896098669903892) (lf 3359055) (lf 3359055)))) (node (node (node (lf 2617319431) (lf 13087408144) (lf 97861903990820) (lf 2617319431)) (node (lf 33538124898317) (lf 11543085080) (lf 33538124898317) (lf 33538124898317)) (node (lf 1513271052884099088) (lf 1116998268757901376) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 66528306077785) (lf 1044916484389896200) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 26939175837705) (lf 11678277678) (lf 6936804527508742930474) (lf 26939175837705)) (node (lf 102816619585683) (lf 95665833492508) (lf 102816619585683) (lf 102816619585683)) (node (lf 942181) (lf 860290892316508172) (lf 942181) (lf 942181)) (node (lf 2023615) (lf 1098981670956531720) (lf 2023615) (lf 2023615))) (node (node (lf 1269787) (lf 113262784577614) (lf 1062968266563715120) (lf 1269787)) (node (lf 9224227824150619963546) (lf 7600842279266732589100) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 136904835915945) (lf 105014769352746) (lf 136904835915945) (lf 136904835915945)) (node (lf 3424553) (lf 76971183046668) (lf 3424553) (lf 3424553))) (node (node (lf 88859811084653856798556166) (lf 8855211853688846254096) (lf 1098986069003206724) (lf 88859811084653856798556166)) (node (lf 5436399685) (lf 1080959575597416494) (lf 5436399685) (lf 5436399685)) (node (lf 62129722499121) (lf 1044942878508122180) (lf 62129722499121) (lf 62129722499121)) (node (lf 3359067) (lf 7969822183543728963604) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2885787659) (lf 100066497314840) (lf 107757508788260) (lf 2885787659)) (node (lf 130304812884109) (lf 12482723864) (lf 130304812884109) (lf 130304812884109)) (node (lf 48933972369429) (lf 1117024657037197402) (lf 48933972369429) (lf 48933972369429)) (node (lf 141303956283609) (lf 134148203511816) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1812111379) (lf 13087801408) (lf 1044928579018293290) (lf 1812111379)) (node (lf 135802102669491) (lf 117653784674332) (lf 135802102669491) (lf 135802102669491)) (node (lf 1925315) (lf 860278798225293332) (lf 1925315) (lf 1925315)) (node (lf 3187075) (lf 115454224498696) (lf 3187075) (lf 3187075))) (node (node (lf 10478020867438799912972) (lf 1080981571400237142) (lf 846777890384609336) (lf 10478020867438799912972)) (node (lf 12886450362) (lf 7084369473998944649260) (lf 12886450362) (lf 12886450362)) (node (lf 8255266891) (lf 105015977410608) (lf 8255266891) (lf 8255266891)) (node (lf 3424567) (lf 846753701128798220) (lf 3424567) (lf 3424567))) (node (node (lf 31339370061863) (lf 131951059927056) (lf 972888576092667978) (lf 31339370061863)) (node (lf 7047159889) (lf 136351656640566) (lf 7047159889) (lf 7047159889)) (node (lf 140753663525096) (lf 1044946171204460618) (lf 140753663525096) (lf 140753663525096)) (node (lf 3244397) (lf 891794095449096212) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 765703198936973348) (lf 1335429)) (node (lf 15570641062) (lf 927820696397660176) (lf 15570641062) (lf 15570641062)) (node (lf 13624713357) (lf 737364) (lf 13624713357) (lf 13624713357)) (node (lf 68727597867109) (lf 1062977062656868447) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 9887652997286160605188) (lf 13086916636) (lf 1062977062656868388) (lf 9887652997286160605188)) (node (lf 26941189365777) (lf 113255738097688) (lf 26941189365777) (lf 26941189365777)) (node (lf 972895731106496662) (lf 105015708942344) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16846250171) (lf 108856349163528) (lf 16846250171) (lf 16846250171))) (node (node (lf 10182981046451145187332) (lf 927848737836482614) (lf 972880879511109680) (lf 10182981046451145187332)) (node (lf 11511308765289750265880) (lf 100066832859176) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 15906676933) (lf 12818186276) (lf 15906676933) (lf 15906676933)) (node (lf 3293461) (lf 76969035464716) (lf 3293461) (lf 3293461))) (node (node (lf 2214830097) (lf 79170877194256) (lf 8560172059089269456956) (lf 2214830097)) (node (lf 869299194305118368) (lf 9150666019036560490540) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16175177963) (lf 972882534818578482) (lf 16175177963) (lf 16175177963)) (node (lf 3342661) (lf 81367081975828) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630585349) (lf 3441023) (lf 1044928579017981988) (lf 4630585349)) (node (lf 8633913991695816810658) (lf 8321728536) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 100949364644899552838074382) (lf 8855301946572114755638) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7986667575) (lf 1062926485121237000) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892722831) (lf 1116985074618228776) (lf 8707709970787567370278) (lf 13892722831)) (node (lf 62125695639569) (lf 864785690750451740) (lf 62125695639569) (lf 62125695639569)) (node (lf 16644776150) (lf 129755190755336) (lf 16644776150) (lf 16644776150)) (node (lf 1007711) (lf 972878680487821320) (lf 1007711) (lf 1007711))) (node (node (lf 963870385950048390) (lf 927848738507571264) (lf 1098987168514752560) (lf 963870385950048390)) (node (lf 94905178124558541550600218) (lf 8855301938875533361192) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16577781959) (lf 134153237332004) (lf 16577781959) (lf 16577781959)) (node (lf 3440927) (lf 6936741460621285212172) (lf 3440927) (lf 3440927))) (node (node (lf 10773096719422698307588) (lf 7084306408210998558736) (lf 891820483728162884) (lf 10773096719422698307588)) (node (lf 15369543813) (lf 819750798014988334) (lf 15369543813) (lf 15369543813)) (node (lf 16175194287) (lf 1062954528037240892) (lf 16175194287) (lf 16175194287)) (node (lf 3293521) (lf 882786895388868628) (lf 3293521) (lf 3293521)))) (node (node (node (lf 13355835527) (lf 878304191582781456) (lf 891813885987192868) (lf 13355835527)) (node (lf 26941055082509) (lf 94564040146968) (lf 26941055082509) (lf 26941055082509)) (node (lf 102157552558725185994768402) (lf 1080969472007602240) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 113643749955258445950943320) (lf 93461307228168) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 82209907356971112272592904) (lf 878307492130979886) (lf 846770193803214890) (lf 82209907356971112272592904)) (node (lf 837769598262853778) (lf 13825064988) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 942187) (lf 909832137485139980) (lf 942187) (lf 942187)) (node (lf 8658067569) (lf 972885277557686280) (lf 8658067569) (lf 8658067569))) (node (node (lf 6107127819) (lf 113262784626766) (lf 1099008059235991600) (lf 6107127819)) (node (lf 35738222026781) (lf 9150368781461153497132) (lf 35738222026781) (lf 35738222026781)) (node (lf 136905372803241) (lf 882798991828877354) (lf 136905372803241) (lf 136905372803241)) (node (lf 3326251) (lf 1098955282677366796) (lf 3326251) (lf 3326251))) (node (node (lf 100616656707719) (lf 6715398548333900709904) (lf 8707836088069808390212) (lf 100616656707719)) (node (lf 5973352519) (lf 1080959575597465646) (lf 5973352519) (lf 5973352519)) (node (lf 111225898279995991999184944) (lf 1098986074036666436) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3539291) (lf 7231970434992514236436) (lf 3539291) (lf 3539291)))) (node (node (node (lf 5033517067) (lf 117658683621400) (lf 1098986069003108388) (lf 5033517067)) (node (lf 129754989961356) (lf 14362001432) (lf 129754989961356) (lf 129754989961356)) (node (lf 64327403610181) (lf 12818571312) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905641107641) (lf 891803990382395400) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10134659219) (lf 1597524) (lf 846774590507466800) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 6715389554328785485864) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8929278100447367282850) (lf 860290892853379092) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293443) (lf 134148203872264) (lf 3293443) (lf 3293443))) (node (node (lf 221207) (lf 131952334995546) (lf 7969876246530466807864) (lf 221207)) (node (lf 1564735) (lf 9150404810258172526636) (lf 1564735) (lf 1564735)) (node (lf 15906726091) (lf 111063492804656) (lf 15906726091) (lf 15906726091)) (node (lf 3309881) (lf 8707745985290935238668) (lf 3309881) (lf 3309881))) (node (node (lf 57728185999399) (lf 819734302656217104) (lf 9002956974950468698186) (lf 57728185999399)) (node (lf 12101532535098593296452) (lf 12482936890) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 7852679219) (lf 115455096930384) (lf 7852679219) (lf 7852679219)) (node (lf 3375473) (lf 9002902902068126203924) (lf 3375473) (lf 3375473)))))) (node (node (node (node (node (lf 90117) (lf 3506545) (lf 972858889278717972) (lf 90117)) (node (lf 31338833158153) (lf 837748703850086416) (lf 1062977062656868432) (lf 31338833158153)) (node (lf 58829979639883) (lf 12885590080) (lf 58829979639883) (lf 58829979639883)) (node (lf 16443662547) (lf 129755190755408) (lf 16443662547) (lf 16443662547))) (node (node (lf 11476787339) (lf 94568939094044) (lf 1098987168514752548) (lf 11476787339)) (node (lf 91277957943850287122137102) (lf 864791188308672536) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1761367) (lf 118760074371160) (lf 1761367) (lf 1761367)) (node (lf 9445854497302812360920) (lf 828755793682972680) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14161207443) (lf 16107044899) (lf 891813885987192880) (lf 14161207443)) (node (lf 35737953558569) (lf 774711500924616744) (lf 35737953558569) (lf 35737953558569)) (node (lf 7047258149) (lf 81370236452884) (lf 7047258149) (lf 7047258149)) (node (lf 3178765) (lf 1099005860212703240) (lf 3178765) (lf 3178765))) (node (node (lf 1319063) (lf 131952335093872) (lf 945857082321141816) (lf 1319063)) (node (lf 1581247) (lf 7896071249239915102252) (lf 1581247) (lf 1581247)) (node (lf 15772246187) (lf 118760074313776) (lf 15772246187) (lf 15772246187)) (node (lf 3375425) (lf 909804095912099852) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597575) (lf 3219847) (lf 91264834125860) (lf 1597575)) (node (lf 58827026571307) (lf 1080943082923048976) (lf 58827026571307) (lf 58827026571307)) (node (lf 1613965) (lf 131955757547606) (lf 1613965) (lf 1613965)) (node (lf 136355885498596) (lf 666609712007053320) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 11610988677) (lf 10939760668) (lf 828753594659766310) (lf 11610988677)) (node (lf 35737416622097) (lf 1117010363385823256) (lf 35737416622097) (lf 35737416622097)) (node (lf 5973401685) (lf 111063492804616) (lf 5973401685) (lf 5973401685)) (node (lf 114852675792889672658419772) (lf 127550328537096) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10000416900) (lf 1080963977066709046) (lf 107757508788272) (lf 10000416900)) (node (lf 136902151184553) (lf 131952670539816) (lf 136902151184553) (lf 136902151184553)) (node (lf 7047274535) (lf 107758515421220) (lf 7047274535) (lf 7047274535)) (node (lf 3473689) (lf 76971182948364) (lf 3473689) (lf 3473689))) (node (node (lf 12953329809) (lf 783705503086903312) (lf 8560181066288524214332) (lf 12953329809)) (node (lf 1597507) (lf 105564793733166) (lf 1597507) (lf 1597507)) (node (lf 16175177901) (lf 909832140437930040) (lf 16175177901) (lf 16175177901)) (node (lf 3457353) (lf 1044916484390027284) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4630683653) (lf 117658683621443) (lf 107756703318052) (lf 4630683653)) (node (lf 26941055131685) (lf 864783491727163416) (lf 26941055131685) (lf 26941055131685)) (node (lf 130855776895118) (lf 927847081992372288) (lf 130855776895118) (lf 130855776895118)) (node (lf 16577880279) (lf 846758097832804360) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892968591) (lf 878301994438541356) (lf 846770192460939306) (lf 13892968591)) (node (lf 91882494649641645356941328) (lf 11677319196) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 778319) (lf 666609717040283660) (lf 778319) (lf 778319)) (node (lf 2105591) (lf 891816085010481160) (lf 2105591) (lf 2105591))) (node (node (lf 48932092846089) (lf 107215269347392) (lf 118753162035248) (lf 48932092846089)) (node (lf 138001394393259) (lf 1080956277062582312) (lf 138001394393259) (lf 138001394393259)) (node (lf 8121032805) (lf 882810541465698342) (lf 8121032805) (lf 8121032805)) (node (lf 3195173) (lf 8560054939110678544396) (lf 3195173) (lf 3195173))) (node (node (lf 1368103) (lf 756683910557270032) (lf 9002902928456405270596) (lf 1368103)) (node (lf 98531217821735768159698950) (lf 864786792007073838) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040714415) (lf 909834883244310596) (lf 16040714415) (lf 16040714415)) (node (lf 3342675) (lf 1062930883168043028) (lf 3342675) (lf 3342675)))) (node (node (node (lf 22541666230281) (lf 963877532305375248) (lf 882808885621522468) (lf 22541666230281)) (node (lf 33538124849165) (lf 819750793317302296) (lf 33538124849165) (lf 33538124849165)) (node (lf 133055269986498) (lf 117653784674388) (lf 133055269986498) (lf 133055269986498)) (node (lf 136905775554793) (lf 107756703219720) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 87970662170764) (lf 1116988376039227438) (lf 8560172049193664806954) (lf 87970662170764)) (node (lf 1499191) (lf 864791188308672540) (lf 1499191) (lf 1499191)) (node (lf 1876163) (lf 972882532268441612) (lf 1876163) (lf 1876163)) (node (lf 17249018097) (lf 972886377069330440) (lf 17249018097) (lf 17249018097))) (node (node (lf 18143888187405) (lf 13086965844) (lf 9002920932959310135346) (lf 18143888187405)) (node (lf 35738221912093) (lf 113261241024556) (lf 35738221912093) (lf 35738221912093)) (node (lf 1117024664621465768) (lf 972882534281707562) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3211569) (lf 7305739392490930634764) (lf 3211569) (lf 3211569))) (node (node (lf 8486322021408760414342) (lf 783705508321542160) (lf 972886377069412422) (lf 8486322021408760414342)) (node (lf 7047012361) (lf 102266795671606) (lf 7047012361) (lf 7047012361)) (node (lf 132507192107241) (lf 1044943978019749958) (lf 132507192107241) (lf 132507192107241)) (node (lf 3260771) (lf 9002857866071852417044) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 90119) (lf 3277173) (lf 7969939277134040809492) (lf 90119)) (node (lf 57728186064937) (lf 864770299332657168) (lf 9003074085033454960744) (lf 57728186064937)) (node (lf 12175328519691862294538) (lf 136352327729216) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846315731) (lf 1044950569250971730) (lf 16846315731) (lf 16846315731))) (node (node (lf 1155085) (lf 1597468) (lf 118753162035236) (lf 1155085)) (node (lf 131403384971407) (lf 1080966172666970136) (lf 131403384971407) (lf 131403384971407)) (node (lf 103367511432038939215052822) (lf 81370235961352) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9445854497302006923448) (lf 93463857414152) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1220629) (lf 1335420) (lf 972878680487821360) (lf 1220629)) (node (lf 66524279136297) (lf 95668786282536) (lf 66524279136297) (lf 66524279136297)) (node (lf 7852564549) (lf 1044916484390510612) (lf 7852564549) (lf 7852564549)) (node (lf 3375377) (lf 6789068428839538032652) (lf 3375377) (lf 3375377))) (node (node (lf 1269903) (lf 774698303697911824) (lf 7969939296925250109496) (lf 1269903)) (node (lf 1581121) (lf 927836086876094508) (lf 1581121) (lf 1581121)) (node (lf 68727060930605) (lf 134153237332016) (lf 68727060930605) (lf 68727060930605)) (node (lf 3506497) (lf 1062926485121794060) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1335443) (lf 3441021) (lf 93461709930532) (lf 1335443)) (node (lf 90068884532266470469812234) (lf 1080943083728535568) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1695823) (lf 136355548954736) (lf 1695823) (lf 1695823)) (node (lf 16443654372) (lf 828739301008310280) (lf 16443654372) (lf 16443654372))) (node (node (lf 3154255887) (lf 11275624488) (lf 1062940778772693030) (lf 3154255887)) (node (lf 26941055115281) (lf 11274616860) (lf 26941055115281) (lf 26941055115281)) (node (lf 66526426882073) (lf 115461539381256) (lf 66526426882073) (lf 66526426882073)) (node (lf 14020102025498824900668) (lf 1098976173398310920) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 5838675991) (lf 927848738104918074) (lf 1062957271447273520) (lf 5838675991)) (node (lf 136351858475176) (lf 9150404808059149271080) (lf 136351858475176) (lf 136351858475176)) (node (lf 6912794663) (lf 6375997476) (lf 6912794663) (lf 6912794663)) (node (lf 3391773) (lf 1098955282677268492) (lf 3391773) (lf 3391773))) (node (node (lf 319523) (lf 864770297587531792) (lf 1044938474622943292) (lf 319523)) (node (lf 680003) (lf 131953073193006) (lf 680003) (lf 680003)) (node (lf 7584211023) (lf 1098983324787834936) (lf 7584211023) (lf 7584211023)) (node (lf 3260747) (lf 7305658332095684329492) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13221666949) (lf 878296495001272336) (lf 127550328537124) (lf 13221666949)) (node (lf 33538124898341) (lf 1116985074618007576) (lf 33538124898341) (lf 33538124898341)) (node (lf 5436465169) (lf 927847084676726848) (lf 5436465169) (lf 5436465169)) (node (lf 16577650871) (lf 81369229328392) (lf 16577650871) (lf 16577650871))) (node (node (lf 26939175854093) (lf 963877534184423468) (lf 972870983906361386) (lf 26939175854093)) (node (lf 11289920815357227327522) (lf 95663551791132) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 17181638816) (lf 105012756086796) (lf 17181638816) (lf 17181638816)) (node (lf 2056431) (lf 972880879511109640) (lf 2056431) (lf 2056431))) (node (node (lf 84628054252196339615170568) (lf 107215269625920) (lf 1062964968028782640) (lf 84628054252196339615170568)) (node (lf 7010609527555859234970) (lf 6715398563727063498796) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 108807751488355205487820840) (lf 1044940128051331110) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3326245) (lf 846753699786522636) (lf 3326245) (lf 3326245))) (node (node (lf 56628540203047) (lf 7084324422609508073488) (lf 972885277557784644) (lf 56628540203047)) (node (lf 1035941177349128326) (lf 8855364992568851546158) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129722695761) (lf 945863686705791044) (lf 62129722695761) (lf 62129722695761)) (node (lf 3424599) (lf 7305739396888977145876) (lf 3424599) (lf 3424599)))) (node (node (node (lf 79790579942186610048679940) (lf 107214061027352) (lf 1044938474622779428) (lf 79790579942186610048679940)) (node (lf 103915460059277) (lf 1116988373152940056) (lf 103915460059277) (lf 103915460059277)) (node (lf 1089988771729391762) (lf 1080981565830021206) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 136905775456441) (lf 118753161674760) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10738606220) (lf 12483584058) (lf 8707755008982864412714) (lf 10738606220)) (node (lf 93696104730988573316399126) (lf 1116998268757737500) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1892547) (lf 1098983321835044876) (lf 1892547) (lf 1892547)) (node (lf 17248952513) (lf 111056043720712) (lf 17248952513) (lf 17248952513))) (node (node (lf 10478020867438799962132) (lf 13087244372) (lf 9003074055346641010738) (lf 10478020867438799962132)) (node (lf 11658900736126696767532) (lf 131952938975276) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 8255283307) (lf 1098983323848310826) (lf 8255283307) (lf 8255283307)) (node (lf 3277107) (lf 7231970430594467725324) (lf 3277107) (lf 3277107))) (node (node (lf 31338833174565) (lf 113259361976336) (lf 9002956972751445442630) (lf 31338833174565)) (node (lf 7047159877) (lf 117659958689846) (lf 7047159877) (lf 7047159877)) (node (lf 132507124990184) (lf 111057050402890) (lf 132507124990184) (lf 132507124990184)) (node (lf 3228009) (lf 7969876226739257507860) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1106053) (lf 3375481) (lf 8707908119275567382548) (lf 1106053)) (node (lf 128105521160359) (lf 927820694115958800) (lf 128105521160359) (lf 128105521160359)) (node (lf 1053955576127045770) (lf 136353267253326) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 2007157) (lf 1044953867785855064) (lf 2007157) (lf 2007157))) (node (node (lf 9887652990688889487364) (lf 107215269134364) (lf 1062964968028782628) (lf 9887652990688889487364)) (node (lf 1071961176664227982) (lf 1080969471201902616) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 135804250415255) (lf 105014769303560) (lf 135804250415255) (lf 135804250415255)) (node (lf 8389615675) (lf 101158828245000) (lf 8389615675) (lf 8389615675))) (node (node (lf 10182981046451145187346) (lf 864791194952532022) (lf 882808885621522480) (lf 10182981046451145187346)) (node (lf 66524816023577) (lf 8855220874082240544808) (lf 66524816023577) (lf 66524816023577)) (node (lf 16443580645) (lf 1098959680724262932) (lf 16443580645) (lf 16443580645)) (node (lf 3522833) (lf 8707529812508821061644) (lf 3522833) (lf 3522833))) (node (node (lf 1564815) (lf 864770297587499024) (lf 7305793462074738245692) (lf 1564815)) (node (lf 96718788228421268019740704) (lf 94566322176044) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 13429788193594314407980) (lf 105015306485810) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3227973) (lf 9003074034455920082956) (lf 3227973) (lf 3227973)))) (node (node (node (lf 872488965) (lf 3359103) (lf 891806189405683748) (lf 872488965)) (node (lf 102816082649227) (lf 102258473926680) (lf 102816082649227) (lf 102816082649227)) (node (lf 100949364644900102929465414) (lf 7600923349557583544374) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8121147447) (lf 909804095508938760) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731956875) (lf 927848736896958504) (lf 828753596270444582) (lf 9731956875)) (node (lf 62125695672337) (lf 783720896249823260) (lf 62125695672337) (lf 62125695672337)) (node (lf 8120901657) (lf 118753631862792) (lf 8120901657) (lf 8120901657)) (node (lf 1056863) (lf 909828284765110280) (lf 1056863) (lf 1056863))) (node (node (lf 12282159239) (lf 1080966176089964602) (lf 972886377069330480) (lf 12282159239)) (node (lf 33539064487979) (lf 864783493069537320) (lf 33539064487979) (lf 33539064487979)) (node (lf 15638257831) (lf 127556167467044) (lf 15638257831) (lf 15638257831)) (node (lf 3522845) (lf 8707610877302113878028) (lf 3522845) (lf 3522845))) (node (node (lf 1400995) (lf 6346436645261274316816) (lf 8560262131081817030716) (lf 1400995)) (node (lf 1728707) (lf 819750795330633774) (lf 1728707) (lf 1728707)) (node (lf 16175194347) (lf 945860937725395004) (lf 16175194347) (lf 16175194347)) (node (lf 3440975) (lf 9002776801278559600660) (lf 3440975) (lf 3440975)))) (node (node (node (lf 4764803079) (lf 819744752043212816) (lf 1098976173398310948) (lf 4764803079)) (node (lf 59927477723179) (lf 819749693805658136) (lf 59927477723179) (lf 59927477723179)) (node (lf 1728595) (lf 105561438453824) (lf 1728595) (lf 1728595)) (node (lf 66528306077753) (lf 1062930883167813640) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 44531361882121) (lf 13087653934) (lf 7305739408983605051434) (lf 44531361882121)) (node (lf 133603213631667) (lf 12214255644) (lf 133603213631667) (lf 133603213631667)) (node (lf 827459) (lf 882810539720867852) (lf 827459) (lf 827459)) (node (lf 1958079) (lf 891820483057057800) (lf 1958079) (lf 1958079))) (node (node (lf 1946378251) (lf 963883580894396494) (lf 1098997064119550000) (lf 1946378251)) (node (lf 9224227823600260169882) (lf 783720898799976492) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 136905372803301) (lf 860288695306485802) (lf 136905372803301) (lf 136905372803301)) (node (lf 3162411) (lf 972854491231944716) (lf 3162411) (lf 3162411))) (node (node (lf 88859811120682653817520134) (lf 9150359758868735950864) (lf 7969939303522319876164) (lf 88859811120682653817520134)) (node (lf 5973270597) (lf 1116988373153251374) (lf 5973270597) (lf 5973270597)) (node (lf 62129454063665) (lf 1044942872669577284) (lf 62129454063665) (lf 62129454063665)) (node (lf 3391835) (lf 8560117993903508357140) (lf 3391835) (lf 3391835)))) (node (node (node (lf 5033271307) (lf 107215269134360) (lf 972885277557686308) (lf 5033271307)) (node (lf 103365704237196) (lf 12885426200) (lf 103365704237196) (lf 103365704237196)) (node (lf 64327135158341) (lf 131949717749850) (lf 64327135158341) (lf 64327135158341)) (node (lf 141303956283577) (lf 91262686642184) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3422724115) (lf 13825761358) (lf 1062942977796210730) (lf 3422724115)) (node (lf 101717107859607) (lf 136347495645212) (lf 101717107859607) (lf 101717107859607)) (node (lf 1925283) (lf 860280997248581652) (lf 1925283) (lf 1925283)) (node (lf 3219847) (lf 118753162035208) (lf 3219847) (lf 3219847))) (node (node (lf 270363) (lf 117658683932758) (lf 8707709980683172020280) (lf 270363)) (node (lf 105565801365676) (lf 7600878308063751618604) (lf 105565801365676) (lf 105565801365676)) (node (lf 7181262891) (lf 107764957872176) (lf 7181262891) (lf 7181262891)) (node (lf 3506487) (lf 8560136003903971360780) (lf 3506487) (lf 3506487))) (node (node (lf 26940786663433) (lf 136349106503696) (lf 1044946171204337738) (lf 26940786663433)) (node (lf 5973352457) (lf 12214829110) (lf 5973352457) (lf 5973352457)) (node (lf 1990771) (lf 1098989372571549770) (lf 1990771) (lf 1990771)) (node (lf 3309933) (lf 7748524305053594992660) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 1597573) (lf 3473785) (lf 91262686642212) (lf 1597573)) (node (lf 127555698237606) (lf 79170877685776) (lf 127555698237606) (lf 127555698237606)) (node (lf 1941707) (lf 16107044948) (lf 1941707) (lf 1941707)) (node (lf 68727597867093) (lf 1099005865245966440) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9731940491) (lf 117658683621404) (lf 1099005860212703268) (lf 9731940491)) (node (lf 62125695688749) (lf 117653516222488) (lf 62125695688749) (lf 62125695688749)) (node (lf 1108004270019068054) (lf 107764957872136) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 138004951548090) (lf 111055640854536) (lf 138004951548090) (lf 138004951548090))) (node (node (lf 10000416900) (lf 100066497560630) (lf 1044938474622779440) (lf 10000416900)) (node (lf 11511308769138242289688) (lf 102265856147496) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 16443547845) (lf 105015306240036) (lf 16443547845) (lf 16443547845)) (node (lf 3326229) (lf 828739301008506892) (lf 3326229) (lf 3326229))) (node (node (lf 4362346525) (lf 1080943082922508304) (lf 8707746011679214305340) (lf 4362346525)) (node (lf 1153027620231151800) (lf 1080958476891324460) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 132507057873069) (lf 1044940128856637490) (lf 132507057873069) (lf 132507057873069)) (node (lf 3162439) (lf 828743699055018004) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1409392645) (lf 3506559) (lf 1062942977795899428) (lf 1409392645)) (node (lf 8633859947400709554314) (lf 774711497837576216) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 131405532717255) (lf 9150449851752004452406) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712130803) (lf 81366276538376) (lf 16712130803) (lf 16712130803))) (node (node (lf 11745222795) (lf 783720904101576748) (lf 882796791798988838) (lf 11745222795)) (node (lf 62126769446929) (lf 94564040146972) (lf 62126769446929) (lf 62126769446929)) (node (lf 12765696389844703002650) (lf 129749620613128) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 974959) (lf 1044936275599491080) (lf 974959) (lf 974959))) (node (node (lf 31338296188949) (lf 105564055699520) (lf 111056043720752) (lf 31338296188949)) (node (lf 103916399648939) (lf 9150449844055423057960) (lf 103916399648939) (lf 103916399648939)) (node (lf 16577781927) (lf 134148203995172) (lf 16577781927) (lf 16577781927)) (node (lf 3473695) (lf 7231889365801174908940) (lf 3473695) (lf 3473695))) (node (node (lf 10773348923201055662114) (lf 7600815242275805528080) (lf 7748524331441874059332) (lf 10773348923201055662114)) (node (lf 125357547602052) (lf 837765196524503086) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040943823) (lf 1098983325056270396) (lf 16040943823) (lf 16040943823)) (node (lf 3162451) (lf 891794094777827348) (lf 3162451) (lf 3162451)))) (node (node (node (lf 11208417415) (lf 878307490117713936) (lf 101160438923300) (lf 11208417415)) (node (lf 59926672416805) (lf 1080958476085461016) (lf 59926672416805) (lf 59926672416805)) (node (lf 102158438002440724053245970) (lf 113255738146894) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 113643749955258445950943288) (lf 3221520392) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 82209907429036952849072140) (lf 927848737299611694) (lf 8560136020396645777450) (lf 82209907429036952849072140)) (node (lf 1089973376620322978) (lf 688156) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 106994141370981130044981282) (lf 105012756348940) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067521) (lf 1044942872669356040) (lf 8658067521) (lf 8658067521))) (node (node (lf 6107389979) (lf 113262784905294) (lf 9002839868166017318962) (lf 6107389979)) (node (lf 68723839311931) (lf 783720901484331052) (lf 68723839311931) (lf 68723839311931)) (node (lf 1117024664621465828) (lf 891817740988891178) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3359023) (lf 801717704855011340) (lf 3359023) (lf 3359023))) (node (node (lf 100617059360903) (lf 7084333429808762830864) (lf 9002983993249698086980) (lf 100617059360903)) (node (lf 7047094343) (lf 1116988373153300526) (lf 7047094343) (lf 7047094343)) (node (lf 111225344864161882050265136) (lf 1098986069003329604) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 3318163) (lf 7453331363877431509012) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9597722763) (lf 117660831105048) (lf 108857020432420) (lf 9597722763)) (node (lf 1433647) (lf 737304) (lf 1433647) (lf 1433647)) (node (lf 48933972254741) (lf 105015306608690) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303956185305) (lf 91264834125832) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10403094675) (lf 14362632278) (lf 97861903990832) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 7084324435803647606824) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1876069) (lf 882810540257738772) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 1098993765584617480) (lf 3318163) (lf 3318163))) (node (node (lf 778267) (lf 131948912263235) (lf 8560172056890246201400) (lf 778267)) (node (lf 532543) (lf 819749698503360556) (lf 532543) (lf 532543)) (node (lf 15906726059) (lf 111057050353712) (lf 15906726059) (lf 15906726059)) (node (lf 3359035) (lf 9002893890470824935436) (lf 3359035) (lf 3359035))) (node (node (lf 57727112241161) (lf 8855256889685120040976) (lf 1098993765584617552) (lf 57727112241161)) (node (lf 12101532535097922191368) (lf 131953878499386) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 8255332403) (lf 118760074313808) (lf 8255332403) (lf 8255332403)) (node (lf 3408241) (lf 909808493958610964) (lf 3408241) (lf 3408241)))))) (node (node (node (node (node (lf 155653) (lf 3539313) (lf 1044916484390387732) (lf 155653)) (node (lf 57728185999397) (lf 7600923328666862616592) (lf 1099005860212703312) (lf 57728185999397)) (node (lf 12175328519692063694914) (lf 117660629778496) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16443662515) (lf 129749620613200) (lf 16443662515) (lf 16443662515))) (node (node (lf 11476885643) (lf 95668450738204) (lf 111056043720740) (lf 11476885643)) (node (lf 91277957943849737030778894) (lf 1116992771199516696) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 65426780905495) (lf 105012755791880) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445854497302812360888) (lf 846770192460890120) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12013756563) (lf 16107462768) (lf 909828284765110320) (lf 12013756563)) (node (lf 35737953558553) (lf 8855211866882985787432) (lf 35737953558553) (lf 35737953558553)) (node (lf 7852630117) (lf 945860935041040404) (lf 7852630117) (lf 7852630117)) (node (lf 3244301) (lf 1099008059235991560) (lf 3244301) (lf 3244301))) (node (node (lf 1319055) (lf 131954482577520) (lf 972878680488017976) (lf 1319055)) (node (lf 1564859) (lf 8855301941074556616748) (lf 1564859) (lf 1564859)) (node (lf 9224444023324234301610) (lf 127556167467056) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3408193) (lf 945832893065330700) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1204363) (lf 3375485) (lf 972868784883023908) (lf 1204363)) (node (lf 90067113590792198824411146) (lf 1116971880478883856) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15906414733) (lf 16107044954) (lf 15906414733) (lf 15906414733)) (node (lf 136355885498596) (lf 76968229961736) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 774698310208405636) (lf 13087244316) (lf 882796790993518630) (lf 774698310208405636)) (node (lf 62126769446959) (lf 131948912263192) (lf 62126769446959) (lf 62126769446959)) (node (lf 48934106603545) (lf 111057050353672) (lf 48934106603545) (lf 48934106603545)) (node (lf 14020102025499227619388) (lf 129749620228104) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1220740) (lf 1080971125167358006) (lf 945863679390810160) (lf 1220740)) (node (lf 105565532897448) (lf 136350717116456) (lf 105565532897448) (lf 105565532897448)) (node (lf 7449927719) (lf 108864469516324) (lf 7449927719) (lf 7449927719)) (node (lf 3490073) (lf 972854491231846412) (lf 3490073) (lf 3490073))) (node (node (lf 1319057) (lf 9663905808) (lf 8707755018878469062716) (lf 1319057)) (node (lf 565315) (lf 113261375242286) (lf 565315) (lf 565315)) (node (lf 15906676909) (lf 101161445752888) (lf 15906676909) (lf 15906676909)) (node (lf 3539273) (lf 1062930883167944724) (lf 3539273) (lf 3539273)))) (node (node (node (lf 4630814725) (lf 10939482179) (lf 108856349163556) (lf 4630814725)) (node (lf 33538393350187) (lf 927833887449874456) (lf 33538393350187) (lf 33538393350187)) (node (lf 130855776862350) (lf 927847082395025472) (lf 130855776862350) (lf 130855776862350)) (node (lf 16577880247) (lf 882786895388639240) (lf 16577880247) (lf 16577880247))) (node (node (lf 7600842263877932630150) (lf 864785697394393132) (lf 882798990016774186) (lf 7600842263877932630150)) (node (lf 1466419) (lf 819750793317302300) (lf 1466419) (lf 1466419)) (node (lf 2105561) (lf 105012755988492) (lf 2105561) (lf 2105561)) (node (lf 2105583) (lf 909830483788398600) (lf 2105583) (lf 2105583))) (node (node (lf 84626873552489231146975240) (lf 1080971125838446656) (lf 127550328799280) (lf 84626873552489231146975240)) (node (lf 138001394393243) (lf 9150666016837537234984) (lf 138001394393243) (lf 138001394393243)) (node (lf 8121098345) (lf 882796792805621798) (lf 8121098345) (lf 8121098345)) (node (lf 3227941) (lf 8707628891700623392780) (lf 3227941) (lf 3227941))) (node (node (lf 30239724216359) (lf 6420241635954756255760) (lf 909834882237677636) (lf 30239724216359)) (node (lf 127008023109831) (lf 8855301942174068244526) (lf 127008023109831) (lf 127008023109831)) (node (lf 8855513644349823500462) (lf 107757508788287) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3539285) (lf 1098959680723877908) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1677860873) (lf 89619862077456) (lf 891816085010481188) (lf 1677860873)) (node (lf 59927477723173) (lf 864786790262095896) (lf 59927477723173) (lf 59927477723173)) (node (lf 117661905731730) (lf 1117010363385823316) (lf 117661905731730) (lf 117661905731730)) (node (lf 136905775554777) (lf 108856349065224) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 9731948684) (lf 1116999921649516590) (lf 8707746001783609655338) (lf 9731948684)) (node (lf 31339772796967) (lf 864793387331960860) (lf 31339772796967) (lf 31339772796967)) (node (lf 1876131) (lf 1044940126306500620) (lf 1876131) (lf 1876131)) (node (lf 2105593) (lf 1044943972181000200) (lf 2105593) (lf 2105593))) (node (node (lf 33537050976269) (lf 131952334995540) (lf 1098976173398556722) (lf 33537050976269)) (node (lf 68723839311917) (lf 11543412780) (lf 68723839311917) (lf 68723839311917)) (node (lf 1117024664621449384) (lf 1044940128319766570) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3244337) (lf 828739302619283468) (lf 3244337) (lf 3244337))) (node (node (lf 8486322024707295297670) (lf 100065222246416) (lf 1044943972181082182) (lf 8486322024707295297670)) (node (lf 5973352517) (lf 105565330604086) (lf 5973352517) (lf 5973352517)) (node (lf 141303419347177) (lf 1044943972181205062) (lf 141303419347177) (lf 141303419347177)) (node (lf 3309923) (lf 7305793440084505690132) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 155655) (lf 3309941) (lf 9002956945263654748180) (lf 155655)) (node (lf 57727649128457) (lf 8855301925681393827856) (lf 57727649128457) (lf 57727649128457)) (node (lf 99740291233317385788735498) (lf 12885917760) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846315699) (lf 1062964973599031378) (lf 16846315699) (lf 16846315699))) (node (node (lf 15944059559947) (lf 100066497314844) (lf 127550328799268) (lf 15944059559947)) (node (lf 855780147877691534) (lf 102262903357464) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 119311441748167) (lf 12818087944) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445854496202495295672) (lf 1044928579017981960) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 46731190509587) (lf 1597564) (lf 1044936275599491120) (lf 46731190509587)) (node (lf 66524279136281) (lf 7084333443002902364200) (lf 66524279136281) (lf 66524279136281)) (node (lf 7852564517) (lf 1062954525352886292) (lf 7852564517) (lf 7852564517)) (node (lf 3440913) (lf 6936642381429482881036) (lf 3440913) (lf 3440913))) (node (node (lf 1564827) (lf 783705503086870544) (lf 8560262128882793775160) (lf 1564827)) (node (lf 35738222010417) (lf 94564040474668) (lf 35738222010417) (lf 35738222010417)) (node (lf 13429788193594314408036) (lf 860288695843356722) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3522881) (lf 1098955282677628940) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597587) (lf 3473789) (lf 828755793682972708) (lf 1597587)) (node (lf 102816082665643) (lf 94560953008152) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535523139655) (lf 16107143280) (lf 44535523139655) (lf 44535523139655)) (node (lf 16645005540) (lf 846753699786227720) (lf 16645005540) (lf 16645005540))) (node (node (lf 5301739535) (lf 13087604776) (lf 9002812839971183280166) (lf 5301739535)) (node (lf 62125695672361) (lf 864783491727163420) (lf 62125695672361) (lf 62125695672361)) (node (lf 8120901717) (lf 115455096930312) (lf 8120901717) (lf 8120901717)) (node (lf 1056891) (lf 846777889042399240) (lf 1056891) (lf 1056891))) (node (node (lf 5838921751) (lf 102265520816186) (lf 1098986069003108400) (lf 5838921751)) (node (lf 1116998273120780456) (lf 819747499480105000) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 16040927463) (lf 115461539381284) (lf 16040927463) (lf 16040927463)) (node (lf 3440925) (lf 747674507178983436) (lf 3440925) (lf 3440925))) (node (node (lf 352291) (lf 79170877227024) (lf 1062952873400860732) (lf 352291)) (node (lf 1614019) (lf 136351119769646) (lf 1614019) (lf 1614019)) (node (lf 7584210991) (lf 882810542942093372) (lf 7584210991) (lf 7584210991)) (node (lf 3293515) (lf 8560036929110215540756) (lf 3293515) (lf 3293515)))) (node (node (node (lf 107762072780933) (lf 878297594512916496) (lf 129749620228132) (lf 107762072780933)) (node (lf 24741897609229) (lf 92367298560024) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843434513) (lf 105559156752448) (lf 62127843434513) (lf 62127843434513)) (node (lf 2039929) (lf 945837291111350280) (lf 2039929) (lf 2039929))) (node (node (lf 26939175854089) (lf 94568939470892) (lf 1044928579018031146) (lf 26939175854089)) (node (lf 11289920813158002606098) (lf 1080959575597105180) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 843877) (lf 860285394758287372) (lf 843877) (lf 843877)) (node (lf 2056383) (lf 1044938474622779400) (lf 2056383) (lf 2056383))) (node (node (lf 84628054252200188107210760) (lf 113255335444515) (lf 1098993765584617520) (lf 84628054252200188107210760)) (node (lf 9224227824150620029098) (lf 6862972516317008347180) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 136905372803303) (lf 1062954526560845862) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162407) (lf 891789696731316236) (lf 3162407) (lf 3162407))) (node (node (lf 88858040197222780681601030) (lf 7600833256674315042832) (lf 1044942872669454404) (lf 88858040197222780681601030)) (node (lf 1035945575395639430) (lf 9150512897748741242926) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 62129722695729) (lf 945863680263340100) (lf 62129722695729) (lf 62129722695729)) (node (lf 3473751) (lf 7453313349478921994260) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1138699) (lf 1335320) (lf 1062952873400696868) (lf 1138699)) (node (lf 130304812884139) (lf 95665833492504) (lf 130304812884139) (lf 130304812884139)) (node (lf 48933972369477) (lf 1117010363385856086) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905775325369) (lf 127550328438792) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1204243) (lf 13087752250) (lf 909820588586516522) (lf 1204243)) (node (lf 101717107957927) (lf 105561438289948) (lf 101717107957927) (lf 101717107957927)) (node (lf 1892515) (lf 1098955282677751820) (lf 1892515) (lf 1892515)) (node (lf 2105537) (lf 972888576092618760) (lf 2105537) (lf 2105537))) (node (node (lf 10478020867438799962124) (lf 117660831137878) (lf 7231970454783723536440) (lf 10478020867438799962124)) (node (lf 106115557187757) (lf 136350985551916) (lf 106115557187757) (lf 106115557187757)) (node (lf 7315742795) (lf 105015306240048) (lf 7315742795) (lf 7315742795)) (node (lf 3326259) (lf 7305757406889440149516) (lf 3326259) (lf 3326259))) (node (node (lf 22542605918217) (lf 9664364560) (lf 8560262136579375169606) (lf 22542605918217)) (node (lf 5973254153) (lf 12214550582) (lf 5973254153) (lf 5973254153)) (node (lf 140753663541484) (lf 972888583004946506) (lf 140753663541484) (lf 140753663541484)) (node (lf 3342697) (lf 8560172037099036901396) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1138821) (lf 3408249) (lf 9003056024455457079316) (lf 1138821)) (node (lf 12349415590) (lf 8855364976076177129488) (lf 12349415590) (lf 12349415590)) (node (lf 1663173) (lf 13825441870) (lf 1663173) (lf 1663173)) (node (lf 68727597867123) (lf 1062968272133914712) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9887652997286160605194) (lf 113262784528412) (lf 1044953867785797668) (lf 9887652997286160605194)) (node (lf 26941189365801) (lf 1116998268757737496) (lf 26941189365801) (lf 26941189365801)) (node (lf 135804116066455) (lf 12818186248) (lf 135804116066455) (lf 135804116066455)) (node (lf 8255135803) (lf 103358119936008) (lf 8255135803) (lf 8255135803))) (node (node (lf 10182981044251920580612) (lf 878307492667850806) (lf 891816085010481200) (lf 10182981044251920580612)) (node (lf 66524279021593) (lf 9150368779262130241576) (lf 66524279021593) (lf 66524279021593)) (node (lf 15638241477) (lf 105014500835364) (lf 15638241477) (lf 15638241477)) (node (lf 3178773) (lf 9002677717688710758412) (lf 3178773) (lf 3178773))) (node (node (lf 855771900466610318) (lf 927820693310210064) (lf 882808886426894396) (lf 855771900466610318)) (node (lf 106115557171361) (lf 1116987273641672748) (lf 106115557171361) (lf 106115557171361)) (node (lf 13429788191944845590572) (lf 97862910869554) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3260741) (lf 747678904554389524) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1409359877) (lf 3383707) (lf 93463857414180) (lf 1409359877)) (node (lf 129205167055019) (lf 105557411463192) (lf 129205167055019) (lf 129205167055019)) (node (lf 100949364644900102929465358) (lf 864791189650931766) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7986896983) (lf 76971182751752) (lf 7986896983) (lf 7986896983))) (node (node (lf 9731956871) (lf 963877533915988008) (lf 8560118003799113007142) (lf 9731956871)) (node (lf 35737416572945) (lf 11543085084) (lf 35737416572945) (lf 35737416572945)) (node (lf 12691900403601495457816) (lf 127556167467016) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 1007735) (lf 101160438923272) (lf 1007735) (lf 1007735))) (node (node (lf 14429642887) (lf 1080971125435793466) (lf 1044943972181000240) (lf 14429642887)) (node (lf 67623924949019) (lf 7896071247040891846696) (lf 67623924949019) (lf 67623924949019)) (node (lf 16040911047) (lf 127550328922148) (lf 16040911047) (lf 16040911047)) (node (lf 3359007) (lf 765688905688498188) (lf 3359007) (lf 3359007))) (node (node (lf 1466531) (lf 6420223621556246741008) (lf 9002983988851651575868) (lf 1466531)) (node (lf 1613893) (lf 8855256906177794457646) (lf 1613893) (lf 1613893)) (node (lf 16175194343) (lf 972882535489667132) (lf 16175194343) (lf 16175194343)) (node (lf 3457359) (lf 828743699055116308) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4765048839) (lf 878301992559493136) (lf 846777889042399268) (lf 4765048839)) (node (lf 59926403964941) (lf 864785690750451736) (lf 59926403964941) (lf 59926403964941)) (node (lf 50033618231379) (lf 963875879414054976) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528305946681) (lf 1098959680723648520) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 44533509398541) (lf 878301994572759086) (lf 8707691958588081111082) (lf 44533509398541)) (node (lf 133602945163411) (lf 12482723868) (lf 133602945163411) (lf 133602945163411)) (node (lf 876647) (lf 882782499154460684) (lf 876647) (lf 876647)) (node (lf 1153058960071049406) (lf 107757508788232) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 3959660571) (lf 963883583041880142) (lf 1062977062656868400) (lf 3959660571)) (node (lf 1548349) (lf 7895990184446622285868) (lf 1548349) (lf 1548349)) (node (lf 132506789388457) (lf 860290894329774122) (lf 132506789388457) (lf 132506789388457)) (node (lf 3195179) (lf 1044912086343614476) (lf 3195179) (lf 3195179))) (node (node (lf 100617059377319) (lf 774698309066784784) (lf 9002956971651933814852) (lf 100617059377319)) (node (lf 7047012421) (lf 95665833803822) (lf 7047012421) (lf 7047012421)) (node (lf 70926083956785) (lf 1062957277017636932) (lf 70926083956785) (lf 70926083956785)) (node (lf 3473755) (lf 8707691946493453205524) (lf 3473755) (lf 3473755)))) (node (node (node (lf 5033287691) (lf 113262784528408) (lf 1044942872669356068) (lf 5033287691)) (node (lf 129754989961386) (lf 13825064984) (lf 129754989961386) (lf 129754989961386)) (node (lf 46734814781461) (lf 136347764326490) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905641238745) (lf 828753594659684360) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 5570207763) (lf 13826023502) (lf 8707836073776157229098) (lf 5570207763)) (node (lf 135802102669479) (lf 6420241649148895789096) (lf 135802102669479) (lf 135802102669479)) (node (lf 1990851) (lf 105013292957716) (lf 1990851) (lf 1990851)) (node (lf 3252619) (lf 127550328799240) (lf 3252619) (lf 3252619))) (node (node (lf 270359) (lf 117660831416406) (lf 7305793459875714990136) (lf 270359)) (node (lf 12685099180) (lf 819749695819005996) (lf 12685099180) (lf 12685099180)) (node (lf 16040960235) (lf 107758515421232) (lf 16040960235) (lf 16040960235)) (node (lf 3211577) (lf 8707709956493916209164) (lf 3211577) (lf 3211577))) (node (node (lf 57727649128487) (lf 9664692240) (lf 1062960569982255178) (lf 57727649128487)) (node (lf 7047094281) (lf 105565599039546) (lf 7047094281) (lf 7047094281)) (node (lf 7986913395) (lf 1098989367538212938) (lf 7986913395) (lf 7986913395)) (node (lf 3342701) (lf 7969885233938512265236) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 1138823) (lf 3506553) (lf 828753594659684388) (lf 1138823)) (node (lf 15570763945) (lf 1080943082922999824) (lf 15570763945) (lf 15570763945)) (node (lf 1663117) (lf 16643981396) (lf 1663117) (lf 1663117)) (node (lf 112434676557187077582389332) (lf 1099005860212703327) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 11610988683) (lf 117660831105052) (lf 1099008059235991588) (lf 11610988683)) (node (lf 35737416622121) (lf 6040485912) (lf 35737416622121) (lf 35737416622121)) (node (lf 1108004270018969750) (lf 107758515421192) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 68727732084845) (lf 5369102344) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10000416900) (lf 107214598209590) (lf 1062952873400696880) (lf 10000416900)) (node (lf 106115288719529) (lf 105564391079976) (lf 106115288719529) (lf 106115288719529)) (node (lf 1099008067021611204) (lf 105015708942372) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3375385) (lf 846753699786424332) (lf 3375385) (lf 3375385))) (node (node (lf 2214797329) (lf 1116971880478343184) (lf 9002893916859104002108) (lf 2214797329)) (node (lf 9445602264933595545760) (lf 1116987273910353964) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15906726061) (lf 1044932977064927282) (lf 15906726061) (lf 15906726061)) (node (lf 3342663) (lf 846758097832935444) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483134469) (lf 3539327) (lf 1098971775351734308) (lf 2483134469)) (node (lf 8633913990596238000266) (lf 783718697226534936) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 131405532684431) (lf 864791192335286326) (lf 131405532684431) (lf 131405532684431)) (node (lf 16712130791) (lf 747678904554258440) (lf 16712130791) (lf 16712130791))) (node (node (lf 13892706443) (lf 11544059948) (lf 972868784883367974) (lf 13892706443)) (node (lf 91880723694654925561987088) (lf 1080958476085461020) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12765696389844702937114) (lf 134153237331976) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 974943) (lf 1062950674377408520) (lf 974943) (lf 974943))) (node (node (lf 31337759285257) (lf 107215269298240) (lf 972888576092618800) (lf 31337759285257)) (node (lf 103916399648923) (lf 864783495753891880) (lf 103916399648923) (lf 103916399648923)) (node (lf 15503777959) (lf 105014500917286) (lf 15503777959) (lf 15503777959)) (node (lf 3490079) (lf 7305676342096147333132) (lf 3490079) (lf 3490079))) (node (node (lf 88255274378863047984037892) (lf 756683907872915472) (lf 7969885260326791331908) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 7600923345159537033262) (lf 1630279) (lf 1630279)) (node (lf 16040943791) (lf 891820491177246788) (lf 16040943791) (lf 16040943791)) (node (lf 3227987) (lf 81369229557780) (lf 3227987) (lf 3227987)))) (node (node (node (lf 13355901063) (lf 89619862028304) (lf 972878680487821348) (lf 13355901063)) (node (lf 33538393350157) (lf 1116987273641295896) (lf 33538393350157) (lf 33538393350157)) (node (lf 102158438020455122562727954) (lf 963883575995449422) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 113643749955258445950812216) (lf 97859890610184) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 82209907429036952849072136) (lf 107214061338670) (lf 8707709972986590625834) (lf 82209907429036952849072136)) (node (lf 1089971177395601554) (lf 16107044892) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1892581) (lf 76972189941772) (lf 1892581) (lf 1892581)) (node (lf 8658034801) (lf 1062957271447273480) (lf 8658034801) (lf 8658034801))) (node (node (lf 12550627475) (lf 117658683621460) (lf 882803388868755506) (lf 12550627475)) (node (lf 33539064438813) (lf 100067101294636) (lf 33539064438813) (lf 33539064438813)) (node (lf 9150666052579048063144) (lf 909832139498405930) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3457327) (lf 9002812825677532119052) (lf 3457327) (lf 3457327))) (node (node (lf 6715398561535624495238) (lf 783705505637187600) (lf 8707908145663846449220) (lf 6715398561535624495238)) (node (lf 5436399625) (lf 9150666020136072118318) (lf 5436399625) (lf 5436399625)) (node (lf 111225898279995991998988336) (lf 909835989198389318) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3514795) (lf 846758099175309332) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10403029131) (lf 136352529055768) (lf 972886377069330468) (lf 10403029131)) (node (lf 26941189349415) (lf 16107044888) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327403610133) (lf 105015709261880) (lf 64327403610133) (lf 64327403610133)) (node (lf 141303956185273) (lf 972868784883023880) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12013707411) (lf 14362894422) (lf 1098976173398310960) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 7600833269868454576168) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7315726437) (lf 882786897200971796) (lf 7315726437) (lf 7315726437)) (node (lf 3326211) (lf 1044953867785797640) (lf 3326211) (lf 3326211))) (node (node (lf 778263) (lf 131954482479194) (lf 891813886658396216) (lf 778263)) (node (lf 516155) (lf 7084387488397454164012) (lf 516155) (lf 516155)) (node (lf 16040943819) (lf 12818448432) (lf 16040943819) (lf 16040943819)) (node (lf 3506491) (lf 891789697402585100) (lf 3506491) (lf 3506491))) (node (node (lf 31339370061861) (lf 9150404794865009737744) (lf 1044953867785797712) (lf 31339370061861)) (node (lf 12101532535098593296392) (lf 136351925076026) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 7718199347) (lf 118753631862864) (lf 7718199347) (lf 7718199347)) (node (lf 3441009) (lf 7748542319452104507412) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 286725) (lf 3178869) (lf 1062930883168305172) (lf 286725)) (node (lf 57727112224777) (lf 864770298930003984) (lf 1099008059235991632) (lf 57727112224777)) (node (lf 12175256455500754599946) (lf 12885639232) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577880275) (lf 134148203995216) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624369291) (lf 107214061027356) (lf 1062960569982205988) (lf 13624369291)) (node (lf 96218744414351) (lf 100063880069144) (lf 96218744414351) (lf 96218744414351)) (node (lf 103366625961301253300994070) (lf 76972189384712) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9445854497302812229816) (lf 882798990016725000) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14161240211) (lf 16107044931) (lf 101160438923312) (lf 14161240211)) (node (lf 66524816023607) (lf 9150359772062875484200) (lf 66524816023607) (lf 66524816023607)) (node (lf 7315693637) (lf 945837291984273428) (lf 7315693637) (lf 7315693637)) (node (lf 3293453) (lf 666609713080860684) (lf 3293453) (lf 3293453))) (node (node (lf 1564833) (lf 79166716444688) (lf 1044936275599687736) (lf 1564833)) (node (lf 1564855) (lf 9150449846254446313516) (lf 1564855) (lf 1564855)) (node (lf 1941613) (lf 129755190755376) (lf 1941613) (lf 1941613)) (node (lf 3440961) (lf 972854491232206860) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335435) (lf 3391869) (lf 1044926379994693668) (lf 1335435)) (node (lf 90068884532267570048622626) (lf 79173159436304) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1941645) (lf 16643981402) (lf 1941645) (lf 1941645)) (node (lf 16645005554) (lf 765688905285599240) (lf 16645005554) (lf 16645005554))) (node (node (lf 1171471) (lf 774711505823563816) (lf 91264834207782) (lf 1171471)) (node (lf 62125695688721) (lf 136347495645208) (lf 62125695688721) (lf 62125695688721)) (node (lf 8120901719) (lf 12818448392) (lf 8120901719) (lf 8120901719)) (node (lf 14020102025499227553852) (lf 134148203610120) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 1237015) (lf 100066497888310) (lf 972885277557686320) (lf 1237015)) (node (lf 1116998273120780456) (lf 11275305000) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 7986798663) (lf 111063492804644) (lf 7986798663) (lf 7986798663)) (node (lf 3522841) (lf 1044912086343516172) (lf 3522841) (lf 3522841))) (node (node (lf 1581217) (lf 819734300642738192) (lf 909830484191166524) (lf 1581217)) (node (lf 581699) (lf 11677630510) (lf 581699) (lf 581699)) (node (lf 1080994218402152620) (lf 972882535221231672) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3162443) (lf 1098959680723779604) (lf 3162443) (lf 3162443)))) (node (node (node (lf 10000375941) (lf 878294295977984016) (lf 5369102372) (lf 10000375941)) (node (lf 26941055131661) (lf 92364614205464) (lf 26941055131661) (lf 26941055131661)) (node (lf 1071970524325265550) (lf 8855365002464456196160) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16577781975) (lf 891794094777597960) (lf 16577781975) (lf 16577781975))) (node (node (lf 1187857) (lf 878307491996762156) (lf 891806189405732906) (lf 1187857)) (node (lf 32439284424723) (lf 864786790262095900) (lf 32439284424723) (lf 32439284424723)) (node (lf 1777825) (lf 860278797688422412) (lf 1777825) (lf 1777825)) (node (lf 2105535) (lf 103359462211592) (lf 2105535) (lf 2105535))) (node (node (lf 84628054144109948558278664) (lf 1116998271643877440) (lf 129749620490288) (lf 84628054144109948558278664)) (node (lf 102816351084699) (lf 1080956277868068904) (lf 102816351084699) (lf 102816351084699)) (node (lf 7584161833) (lf 105014501179430) (lf 7584161833) (lf 7584161833)) (node (lf 3260709) (lf 9002776796880513089548) (lf 3260709) (lf 3260709))) (node (node (lf 56628003282983) (lf 94567664025616) (lf 9002920942854914785348) (lf 56628003282983)) (node (lf 1035945575865442498) (lf 9150449847353957941294) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1974385) (lf 107764957970500) (lf 1974385) (lf 1974385)) (node (lf 3359063) (lf 9002812830075578630164) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2751602697) (lf 107212048121872) (lf 103359462211620) (lf 2751602697)) (node (lf 59926403915789) (lf 95663149137944) (lf 59926403915789) (lf 59926403915789)) (node (lf 1089988771729391762) (lf 131948912263252) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 136905775554745) (lf 111055640756232) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 87970662170764) (lf 12215148598) (lf 891806190077001770) (lf 87970662170764)) (node (lf 93696104730989123407855638) (lf 102262903357468) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1925351) (lf 1044912086343999500) (lf 1925351) (lf 1925351)) (node (lf 17249018049) (lf 1062958370958917640) (lf 17249018049) (lf 17249018049))) (node (node (lf 85835946946058649289785356) (lf 131954482479188) (lf 9002983983354093436978) (lf 85835946946058649289785356)) (node (lf 68723839311901) (lf 117659287601196) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925227) (lf 1044928579018416170) (lf 1925227) (lf 1925227)) (node (lf 3162419) (lf 7969822179145682452492) (lf 3162419) (lf 3162419))) (node (node (lf 1384489) (lf 102264245534736) (lf 1062958370958999622) (lf 1384489)) (node (lf 7047094341) (lf 113261912113206) (lf 7047094341) (lf 7047094341)) (node (lf 1153054011731837160) (lf 1062958376529264710) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3342691) (lf 882786896194338836) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 155659) (lf 3342709) (lf 8707836061681529323540) (lf 155659)) (node (lf 57728185999369) (lf 9150449830861283524624) (lf 57728185999369) (lf 57728185999369)) (node (lf 15772278987) (lf 13825114190) (lf 15772278987) (lf 15772278987)) (node (lf 16309182643) (lf 1062964968028889170) (lf 16309182643) (lf 16309182643))) (node (node (lf 24740957921293) (lf 102265520603164) (lf 129749620490276) (lf 24740957921293)) (node (lf 1071961176664260774) (lf 927847081589604376) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311441748119) (lf 6375637000) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056315) (lf 1062942977795899400) (lf 2056315) (lf 2056315))) (node (node (lf 46731190542357) (lf 837769597188259894) (lf 1062950674377408560) (lf 46731190542357)) (node (lf 35737953443865) (lf 7600842277067709333544) (lf 35737953443865) (lf 35737953443865)) (node (lf 6778560549) (lf 1098959680724000788) (lf 6778560549) (lf 6778560549)) (node (lf 3457297) (lf 7231790286609372577804) (lf 3457297) (lf 3457297))) (node (node (lf 1237135) (lf 9663873040) (lf 8707836081472738623544) (lf 1237135)) (node (lf 96718788228421268288241696) (lf 1080958476085788716) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 110016824881924623630630956) (lf 882810542271004722) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3547567) (lf 8707836057283482812428) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 3506557) (lf 846770192460890148) (lf 7158066364012550996100)) (node (lf 96218878664843) (lf 95660598853656) (lf 96218878664843) (lf 96218878664843)) (node (lf 61028197556295) (lf 16644014200) (lf 61028197556295) (lf 61028197556295)) (node (lf 8121147495) (lf 882782497342062600) (lf 8121147495) (lf 8121147495))) (node (node (lf 3154239499) (lf 878301994170105896) (lf 7231952430489609371686) (lf 3154239499)) (node (lf 35737416605713) (lf 1080956277062172700) (lf 35737416605713) (lf 35737416605713)) (node (lf 5973385241) (lf 118753161895944) (lf 5973385241) (lf 5973385241)) (node (lf 1056887) (lf 882806686598234120) (lf 1056887) (lf 1056887))) (node (node (lf 12282159251) (lf 963872585778118714) (lf 909835981346619440) (lf 12282159251)) (node (lf 136352328261800) (lf 7084387486198430908456) (lf 136352328261800) (lf 136352328261800)) (node (lf 16577798375) (lf 115455096930340) (lf 16577798375) (lf 16577798375)) (node (lf 3473693) (lf 6936723446222775697420) (lf 3473693) (lf 3473693))) (node (node (lf 417827) (lf 1080943082922541072) (lf 1098981670956695612) (lf 417827)) (node (lf 1630403) (lf 11677958190) (lf 1630403) (lf 1630403)) (node (lf 7449927759) (lf 909832140706365500) (lf 7449927759) (lf 7449927759)) (node (lf 3342667) (lf 9002758786880050085908) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1105927) (lf 10939924496) (lf 134148203610148) (lf 1105927)) (node (lf 59926403964965) (lf 783720896249823256) (lf 59926403964965) (lf 59926403964965)) (node (lf 7583965201) (lf 1080969471202066496) (lf 7583965201) (lf 7583965201)) (node (lf 70926621122617) (lf 972858889278226440) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 18143082815497) (lf 1080958479508570156) (lf 1062942977795948586) (lf 18143082815497)) (node (lf 11289920815357025861650) (lf 1116988373152940060) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 876645) (lf 860288693293219852) (lf 876645) (lf 876645)) (node (lf 2023663) (lf 1062952873400696840) (lf 2023663) (lf 2023663))) (node (node (lf 84628054252200188107194376) (lf 113260637093966) (lf 1044953867785797680) (lf 84628054252200188107194376)) (node (lf 9224227824150620029082) (lf 7084333445201925619756) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 132506789404841) (lf 1098983323579875366) (lf 132506789404841) (lf 132506789404841)) (node (lf 3211559) (lf 909804095509233676) (lf 3211559) (lf 3211559))) (node (node (lf 88859811120685952419553314) (lf 774698306382430224) (lf 1062957271447371844) (lf 88859811120685952419553314)) (node (lf 8486466157489704943750) (lf 95663552102446) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 70926084186161) (lf 972885278027612228) (lf 70926084186161) (lf 70926084186161)) (node (lf 3277145) (lf 828743700665794580) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1006739467) (lf 1597464) (lf 891820483057057828) (lf 1006739467)) (node (lf 130303739125901) (lf 12214255640) (lf 130303739125901) (lf 130303739125901)) (node (lf 64327403610195) (lf 117656066408534) (lf 64327403610195) (lf 64327403610195)) (node (lf 141303956283625) (lf 129749620129800) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1543675923) (lf 12886237248) (lf 972870983906623530) (lf 1543675923)) (node (lf 101717107957911) (lf 113255738097692) (lf 101717107957911) (lf 101717107957911)) (node (lf 1990891) (lf 105013292859412) (lf 1990891) (lf 1990891)) (node (lf 3162371) (lf 1098989367538040840) (lf 3162371) (lf 3162371))) (node (node (lf 10478020865789331144716) (lf 1080981569252753494) (lf 7305757431078695960632) (lf 10478020865789331144716)) (node (lf 105565801365676) (lf 11543740460) (lf 105565801365676) (lf 105565801365676)) (node (lf 7315742763) (lf 105015708942384) (lf 7315742763) (lf 7315742763)) (node (lf 3359031) (lf 7453331359479384997900) (lf 3359031) (lf 3359031))) (node (node (lf 57727112241189) (lf 9664413712) (lf 8707908146763358076998) (lf 57727112241189)) (node (lf 7046995977) (lf 131953610063926) (lf 7046995977) (lf 7046995977)) (node (lf 140753663541480) (lf 1044946177043005514) (lf 140753663541480) (lf 140753663541480)) (node (lf 3178861) (lf 9002893894868871446548) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 9003074038853966594068) (lf 1204357)) (node (lf 127555698237606) (lf 9150512881256066826256) (lf 127555698237606) (lf 127555698237606)) (node (lf 15906463941) (lf 14362001492) (lf 15906463941) (lf 15906463941)) (node (lf 68727329415253) (lf 1098997069152944216) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 9887652997285959254020) (lf 10939432988) (lf 1062968266563715108) (lf 9887652997285959254020)) (node (lf 35737416622125) (lf 105561438289944) (lf 35737416622125) (lf 35737416622125)) (node (lf 1108004270019068102) (lf 105015306240008) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16846315707) (lf 107756703318024) (lf 16846315707) (lf 16846315707))) (node (node (lf 10182981046450943836164) (lf 927841589735833654) (lf 103359462211632) (lf 10182981046450943836164)) (node (lf 11511056563710617518104) (lf 783718702461075496) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 16443613413) (lf 105014769303588) (lf 16443613413) (lf 16443613413)) (node (lf 3277077) (lf 765688905285795852) (lf 3277077) (lf 3277077))) (node (node (lf 2214830105) (lf 79170474541072) (lf 7969876248729490063420) (lf 2214830105)) (node (lf 141300197728441) (lf 94566322225196) (lf 141300197728441) (lf 141300197728441)) (node (lf 13429788193594314358828) (lf 945860937054306354) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3293509) (lf 765693303332306964) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2483101701) (lf 3408255) (lf 972870983906312228) (lf 2483101701)) (node (lf 6862972516324592599178) (lf 131948911755288) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 100949364644900102929432590) (lf 7896071254737473241142) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7986798679) (lf 1044912086343319560) (lf 7986798679) (lf 7986798679))) (node (node (lf 11745239183) (lf 1080971124227833896) (lf 846767994779959334) (lf 11745239183)) (node (lf 62126769446953) (lf 819749693805658140) (lf 62126769446953) (lf 62126769446953)) (node (lf 16711885015) (lf 127550328922120) (lf 16711885015) (lf 16711885015)) (node (lf 1007727) (lf 945857082320945160) (lf 1007727) (lf 1007727))) (node (node (lf 14429905047) (lf 102265521143866) (lf 1062958370958917680) (lf 14429905047)) (node (lf 94902964506261946789871642) (lf 864783493472190504) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16040911015) (lf 129755190755364) (lf 16040911015) (lf 16040911015)) (node (lf 3408159) (lf 6789167508031340363788) (lf 3408159) (lf 3408159))) (node (node (lf 55528357437477) (lf 92368640737296) (lf 8707908141265799938108) (lf 55528357437477)) (node (lf 11953940565910645915652) (lf 9150404811357684154414) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175194319) (lf 1044940129527726140) (lf 16175194319) (lf 16175194319)) (node (lf 3490127) (lf 846758097833033748) (lf 3490127) (lf 3490127)))) (node (node (node (lf 11208351879) (lf 837759150552727568) (lf 882806686598234148) (lf 11208351879)) (node (lf 33538393350181) (lf 94563637493784) (lf 33538393350181) (lf 33538393350181)) (node (lf 102158438020456222141603906) (lf 9150666030031676768320) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 66527500640313) (lf 91262015537160) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 44533509398537) (lf 878304193596047406) (lf 7231970447087142141994) (lf 44533509398537)) (node (lf 133603213598867) (lf 12885426204) (lf 133603213598867) (lf 133603213598867)) (node (lf 942183) (lf 891817738975625228) (lf 942183) (lf 942183)) (node (lf 8658067577) (lf 945863679390810120) (lf 8658067577) (lf 8658067577))) (node (node (lf 6107144219) (lf 113260637143118) (lf 1099005860212703280) (lf 6107144219)) (node (lf 35738222026797) (lf 8855220876281263800364) (lf 35738222026797) (lf 35738222026797)) (node (lf 136904835899561) (lf 882810541734133802) (lf 136904835899561) (lf 136904835899561)) (node (lf 3309867) (lf 1062926485121531916) (lf 3309867) (lf 3309867))) (node (node (lf 96218610196615) (lf 95667175669776) (lf 8560262135479863541828) (lf 96218610196615)) (node (lf 4765294601) (lf 9150548926545760272430) (lf 4765294601) (lf 4765294601)) (node (lf 111225898279995991999184976) (lf 1062957271447494724) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3490139) (lf 9002839851673342902292) (lf 3490139) (lf 3490139)))) (node (node (node (lf 5033385995) (lf 13086916632) (lf 1062957271447273508) (lf 5033385995)) (node (lf 129753983303820) (lf 688152) (lf 129753983303820) (lf 129753983303820)) (node (lf 64327135158293) (lf 105012756471820) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905641238713) (lf 882796790993436680) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5570453523) (lf 1335380) (lf 8707908131370195288106) (lf 5570453523)) (node (lf 135801968418983) (lf 94569274638376) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990819) (lf 860285395295158292) (lf 1990819) (lf 1990819)) (node (lf 3285391) (lf 129749620490248) (lf 3285391) (lf 3285391))) (node (node (lf 778273) (lf 131948912263203) (lf 882806687403638840) (lf 778273)) (node (lf 12886450348) (lf 7896026213243641315372) (lf 12886450348) (lf 12886450348)) (node (lf 16846266603) (lf 108864469516336) (lf 16846266603) (lf 16846266603)) (node (lf 3277113) (lf 882782498147827724) (lf 3277113) (lf 3277113))) (node (node (lf 31338833174537) (lf 7084369458605781860368) (lf 1098989367538090058) (lf 31338833174537)) (node (lf 7047159817) (lf 113262180548666) (lf 7047159817) (lf 7047159817)) (node (lf 7852679251) (lf 115461539381328) (lf 7852679251) (lf 7852679251)) (node (lf 3285391) (lf 8560181044298291658772) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204359) (lf 3539321) (lf 846767993437601828) (lf 1204359)) (node (lf 1400875) (lf 1116971880478834704) (lf 1400875) (lf 1400875)) (node (lf 15906463885) (lf 1015892) (lf 15906463885) (lf 15906463885)) (node (lf 13724918087124272316500) (lf 1099008064269221996) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 9731940485) (lf 10939482140) (lf 765703199339659302) (lf 9731940485)) (node (lf 26941189333009) (lf 136347495596056) (lf 26941189333009) (lf 26941189333009)) (node (lf 1108003719927611542) (lf 108864469516296) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 70926889558125) (lf 115454224236552) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1220754) (lf 963877534855512118) (lf 1098981670956531760) (lf 1220754)) (node (lf 136902151184567) (lf 113260972589096) (lf 136902151184567) (lf 136902151184567)) (node (lf 1892455) (lf 105015977410596) (lf 1892455) (lf 1892455)) (node (lf 3408153) (lf 882782497342259212) (lf 3408153) (lf 3408153))) (node (node (lf 4362346521) (lf 79173158895632) (lf 891816085681651772) (lf 4362346521)) (node (lf 1153027620231151776) (lf 100067235512366) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16175177957) (lf 1062954527366152242) (lf 16175177957) (lf 16175177957)) (node (lf 3375433) (lf 81369229459476) (lf 3375433) (lf 3375433)))) (node (node (node (lf 4630618117) (lf 1597475) (lf 101158828245028) (lf 4630618117)) (node (lf 8633913991695749628042) (lf 11274616856) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 130855776895174) (lf 9150666024534118629430) (lf 130855776895174) (lf 130855776895174)) (node (lf 16712130775) (lf 81367081844744) (lf 16712130775) (lf 16712130775))) (node (node (lf 11745222791) (lf 13087637548) (lf 1062940778772955174) (lf 11745222791)) (node (lf 91882494649641645491191848) (lf 1116987273641295900) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 778331) (lf 134148203995144) (lf 778331) (lf 778331)) (node (lf 115457138689183988937637950) (lf 1098979471933243400) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 48929945329673) (lf 963877535526600768) (lf 1044946171204288560) (lf 48929945329673)) (node (lf 138001394393267) (lf 8855364989270316662824) (lf 138001394393267) (lf 138001394393267)) (node (lf 1908841) (lf 860285396503117862) (lf 1908841) (lf 1908841)) (node (lf 3522847) (lf 765688907835981836) (lf 3522847) (lf 3522847))) (node (node (lf 10773348921001831055364) (lf 8855193839290336739344) (lf 8560181070686570725444) (lf 10773348921001831055364)) (node (lf 5839118407) (lf 864786791604420654) (lf 5839118407) (lf 5839118407)) (node (lf 16040911055) (lf 891820484734795844) (lf 16040911055) (lf 16040911055)) (node (lf 3277139) (lf 945837291111579668) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13356032135) (lf 107212048072720) (lf 1044936275599491108) (lf 13356032135)) (node (lf 59927477755949) (lf 94566321848344) (lf 59927477755949) (lf 59927477755949)) (node (lf 102158438020456222074355730) (lf 1117005965339344974) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 113643749955258445145505848) (lf 101158828146696) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 82209907429036952849055752) (lf 963877534318641198) (lf 7305793452179133595690) (lf 82209907429036952849055752)) (node (lf 1089973376418857106) (lf 16643981340) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1925349) (lf 945860934504169484) (lf 1925349) (lf 1925349)) (node (lf 8658034753) (lf 1098986069003108360) (lf 8658034753) (lf 8658034753))) (node (node (lf 102264984453258) (lf 117660831105108) (lf 9002893911361545863218) (lf 102264984453258)) (node (lf 68723570860077) (lf 102266124582956) (lf 68723570860077) (lf 68723570860077)) (node (lf 1080992019110461608) (lf 105014769614890) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3506479) (lf 6936804511016068513804) (lf 3506479) (lf 3506479))) (node (node (lf 8486322024707362447522) (lf 8855220860888101011472) (lf 9003074065242245660740) (lf 8486322024707362447522)) (node (lf 7047159879) (lf 1080959576402952238) (lf 7047159879) (lf 7047159879)) (node (lf 111225898279995991730552880) (lf 108864469598278) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3162467) (lf 7969840197942238478356) (lf 3162467) (lf 3162467)))) (node (node (node (lf 11476770955) (lf 13087244312) (lf 1044943972181000228) (lf 11476770955)) (node (lf 61026184060971) (lf 16643981336) (lf 61026184060971) (lf 61026184060971)) (node (lf 64327135043605) (lf 107764958093380) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303956054201) (lf 1044926379994693640) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14161191059) (lf 1335386) (lf 846777889042399280) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 774711500521963560) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7852597349) (lf 891817739512496148) (lf 7852597349) (lf 7852597349)) (node (lf 3211529) (lf 1062968266563715080) (lf 3211529) (lf 3211529))) (node (node (lf 86441664369572614215221262) (lf 10939760730) (lf 7969885253729721565240) (lf 86441664369572614215221262)) (node (lf 516151) (lf 7600923344060025405484) (lf 516151) (lf 516151)) (node (lf 16040943787) (lf 6375997488) (lf 16040943787) (lf 16040943787)) (node (lf 3277117) (lf 8707754992490189996044) (lf 3277117) (lf 3277117))) (node (node (lf 26940786647049) (lf 819734305340571664) (lf 1062968266563715152) (lf 26940786647049)) (node (lf 12101532535098593280008) (lf 12483264570) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 16577896691) (lf 127556167467088) (lf 16577896691) (lf 16577896691)) (node (lf 3457393) (lf 9002920916466635718676) (lf 3457393) (lf 3457393)))))))
set_option maxRecDepth 524288 in
private def p31180 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x782390c8190e410a460ee81e30a6e0a4239bc73702fd1d4640c87508ee320643b8530980ae0652983c5b90bd14c1638c880ca3a7017c29e83cea01702fc05d802e804713ac01181e09fd30aac1568a0c88df402c237847d08f23fa2805d00b08ee11cc7f5500ba01611fc8e9446b876611aa981c389016e4932980c5110ac11cce3c78732a5ff056c34a845509752ca62998560950716d42d984f8902f206440b4a4195062ca4521830714812ca6189830d16512a0e18a830b06222a0a8edc5330ab92cae7f791db08e24752235c60f08d52a165958a84a3633f8c8d88475233945368968fc508ea453261dc3b10b0613e21a7c385069d1d663c08758965730ec1878305165530ee59d830918752a165428a4b06062a5229dc53b0a6e1b5297ec22d06990b360d782cca5f70a9c5e352f984be09a478c4467876603fc23352f78766119a380c7db0e014bd61d7853107954bce8e191c7085a474291fc1b10a66077a3adc5df247e1d6a978c0ab05050d461c28350a5df160c044823c85270e241494225835a01c411252ed851e4bae2e085bd09f14ba60d6807104554b9e5ca8af3011e28921d0c6ed07414b969728e9301a63d22972c0d501ae38aa971d2e325ca2f941898bf0a5cb0c141868c0aa5c729fc537830714e54b8636c86a48eaf0ea42b9875725b94b7e01f92daa5bb06b403c822aa5b7141c1db47978fb61e5a96cc0f5008211dc93292d7a4be045238cc7db0e311c6e3c0871aa5ab139c274869aa5a7137c270869a8c5b14f431652d18172110a1cec3830dda069c1ce52cf8dda069c1cf52cd8b5a0e0415380ab05014b2e36d838ea593068c1cf523b8a0a48ea963d23d0e814b162889076a5873b542e88e96a583410c2e89070a57f17e423e80f3022a0b340758714a57b069495352bb8dda477a95cc66b0cfa1b5295bc13f08fa04523b3c079045103ae410876681cb03ac0c280e4a56b0a8415b89daa3bf069c2655079a0f2143428491dea0f341dc2829078a04307fc0f99020a14b410c0f690a4a5674acc8e7850b240d4ace282850723a111ae084846a85cf0dfc17352b1875e016406183cea55f00bc91482d505f54ab641a875aa557061c0c980e28e5720a439552a983464a9e05b80e8a54b411c85381ed1d3907860d881e08c5b06c431652a387061b9c18f83a0a5430e0c1d05291834603aa946c157097949fe2d682a10bbd490e0619242a4fb02dc072527b834603a293cc3850d3216cc36a5277834e0e82936c60f02120b72070c0b7034603828c8c4db252216528c5c47f01e6045a7e8c503037d1bfe3a188230dfd1bd62dc85ec8d1b13ec346918d0a2a41748bc81a9008a1bd40e0868d231a4174288927e8df709940e046f58e921bec3cb868d231a14548bc85130a22463c93b8f67074a4174022919109f649ac7e880472316048a346ceb920ba081c95084fb24f614648c7927d037a1d1437a870524f24604946807324da024a344c68d0d861a22950c03720b949e693c841522f14a7e0de929d8b264a6e3f88744a5331f1c41a871ca52f0fbc8bc52958066034c049529389b64a463f788210fbd4a3e2e68590a51b108c7b35273835200f4939528b84ce4a262e592878ada16428c5c3a524d60edc7e8847301fe462a942c34103294a0e3c987f190221fc2940c6a10c4149fe8c7927d84b6442a93dd17924f30f9c8c25277a0ba099c01e9191035213ec0e083a509f6138c27087490df61e5c1db926b08e63f448c5927581fe11a2939c267038149c6325813705f51e9e3d388210f2149be75c926d81a2442a935c50b008611fc1db52698bca178c36a526788ee03d408b52658a1a0702931c64b026e126a930c11724bf1d1c38bc7f70e2d49763d388210e05496e331866f0da94966095863124af053492ac65f24a71c943ee881ca4a316dc2f6524f830a060c14986cf05f949362dc8292a4970dfc094863305d2197c092c76f106a204a08fc125002e047a924d24904b6096471c52499c4a0984737524780fe02922f8c6690cf61b522cbc53304260bcc02d81e28b27165c267859281f303e408d45eb8bd61b142f840fb8ada165207cc0fb01f20652922c5150a324262921c5c3088548e61c48290a46b170c22340098012000c91c4753a46a1d4a920c6bf0bbe20cc91fc8350ff11e6e41087a68de31bc43cd523d90421d4a003c007000615bc114523b8d4216523f4c0a50f7f009408d46f78dee1efa379c6f30fd11dae37b876aa47315b420447698f5220443de474f8e9e208c3b4475788121eb43ab52378f4e48d641087eea4671b642ef52318a26145483c428d87120a323d6c6fb0f591d563a788230ea948be78f85151e4d1d36410874c87770eb41dd522d81fe048a387c8010e1d48ae0988135005d48a6099812f005d0e7e1c1839ea44f02ac15180dca44b17b428885ee8c5b017c0f1439186f60e42313c62d09c2189a911cf451e6a099c8674f4584b609641218f44a4433c6482682552055487e84b904904c23c9290ed09d209e09847954f5984ce096c7ac521b8362008c27581e4837b06a40de5219836213a416981e4a42f485c2e885cb2235485e88e85d3236d485602b805b0329484e15282bb13c1484602381229c47483c7118033006e3c1a711d20f1c7600f4711520f806a00ec0208e24a41b094c12f82652055) (ReplayFast.packedGroup 6 0x1ba45928c13184e130c0ab934f06ee0e0c4009291063a4abc5d68a7f17e24cf41c080b102524d463958736a69f0284072534d882610a29a5c1a5185e2b7c1aa86d9268e02845b6858b14fe309c0cb8691267a4d2635388318e6620c29a3c0e7017211246095341834a02e4074532382da1cbc06d5319847e09da948c6eb01c2109c37a4b258b6e02e492880e7083e110a2eccc2f2522302c36d93410bb22c941aa8adf06ee0dc40cd931907221e0c956932313e6019c53f832f061e3ad29a2c53303c14d0e9998390a6834a446178c0b0db617643748b2506aa2b7c1bb83710336168c98c83910f064ab499189f32653112c994533f984e30740ab8691097605ac23b86a4a647168c37481a50142039c13b85ed0dea029c10f85a905022eb2948c5d906aa2b7c94892af832e29fa948c1a70dd24a8418092bb09422c9453f8c1d15be4cf4034810f0e5a1c840a7527f984e1a4456f85870d4e20bc398933d14fd20b699181468ff716ac21a40e38316038a35bc26724e61ac694d85948bb7113c4f945d98bb22c946158c2f0d621b641aa86b716da162c2a385db0ff6202c95786a68d6f176456f8b25185630bc35886d906aa20b460593370f161e243c087ff0a8e49fc2ef8bad0d6e16ac609924308022064613482d964a17844f980671d39178605092908bb32b7c5928c2b185e1ac41aa84490a8e113c60989f30172069461381570bb2162c2f08b6c8bb31a4436c86a7105e20b43c087ff097a176420085a925a14cf66138c1d02ae4cee087816aa6731b3c24e46b185720ab415b82a113e62db46058bad034602dc2f0c0a101cd176e2f086b10bb54cde0cd93358dc20e42999c7110f154cc605b9238a65f02dc98b532d8a261582995c7ff0bbd4ca69288c12a64f16ac1df8436a64b055c0a7816b26471cac38f53218e4a1e2a98fc1570d224c7622a84ba8e271c4c06e531b8f621c2a98cc2b7056a0a7461589f3175a02dc11693178b7248e298ac5c324714c4e2d88282a5ff14542988560a5fb037438985de8e5f1c3c39752f98dee1e52978c1fb20954bb63cb873c8eb31d6439f52db8a221572402c17f0fcd177606d85dd0e271c4c40243a187060e8296cc69110314b2e05680dca57f11cc7dc52b78b461bd295ac5b9051d4abe3488c26a51b042430782de8247004c00f8122a4ef16e4135828ea4cb202c35552598e420532927c6a50a0a1a9a925c387255d0a460d88290a44f0e24976518b835e4afa852c4ab24b12cae2378b2aa04340848524fe9806a4ada7e8c30d24952a161548fe8948312fc97f475780f21d5a41ec26525f120ee1c092f090730e2497e483794822a1241ac2b9256920a61bd92ca904f06a496c4823874a4b6a3b3c5730ecd208637585ec903312fc9464811830e493a400c6e924ed1f7602092648fb706a47e847d78086462a0dcc1a903710e4e1bd839285030e041404227835a089a115c1ad045508a60d68228881b0ea4206478f8342489a174c37f05d1074e0d581d2839f06ac0e741d1835607420e6c1ab03990a0e1c0828288130ea420442eb86fe0baa142c381050906fe0d481be837706a40dd41c183520702167c1af059d0b2e0d782ca871f0dec1c743b7874a0eda22dc3ab08b50f0e1d383c288af0eac22b445f8756117a22cc3ab08b112f625f84bc886b130c21a47398f1e1ce23c6c78f0f191c9e3c787268e271e3c389417f8fba05fa398c7dd0e611ede3ee87b68f031f743eb47118fba1c42392c7dd0e4900463c080108e971e043a547098f021c223b6c7810ed91be63ed86f88f731f6c3dc47078fb61c1a3e0c7db0f811ffe40087fe8f6b20043da47a390021e8a3aec8010eb91f2e40c87ca8f4320643d0480b9052209a3e9c8290fa51f8e41a87e28dfb20d437e47d1906a1f423e3c8350f8d1ec641a87b08ef720d43bd476f906a1dba3fbc7f710151f3e3fb87ce8eff1fdc3bf47778fee1dda3d4c8110f511d9640887648e0b2044382477590461dd23b1c8230ec51f7e41087de8ddf208437747bb90421eea35fc83d0d7d20ce41b86be8fcf20ec35f47e590721afa3f1c8330d7d136e3f184da8fc31f8426d47df8fbe136a39fc7e709b51cf63f284da82ff1cf40bf473b8e7605fa39cc73f02fd1cd639c817e8dfb1cd40bf40118dfa004237cc6f900211bbe37780108df706a428286fa866f0df419b433986fa0ce225dc4bf097512262608488890f1304243448b8982122a21cc4c3087110ce2618432886f130c21b44078752101a205c3a9081510161d4840488bb0eac22e43a1834e0e8261dc1b3187549d61d99274a58b145496252dd8ae64b72935c3a524d549ce2849272a49b0e2492653118a2a0eea147c389051d08de0d98236847706cc11d4239836608e2209c3b108250be61c382f885fb0e1c17e42ff870e0bfa231c3b308c50d4e1c28352869b0e141a6434b870a0d2a0f1c1b103c5077e0d881de83cb06c40f2423d836608f216cc1b505b10b760da82dc88cb0ecc23241dd836207721e6c3af07990bee1c382fa85c306d417042db836a0b6a16fc1b505bd08fe0d9823e879f0ebc1e743cb875e0f2a1e3c3af078d0f261d783c888d30ecc234439b87060e6a1ccc3830731474e1d791d2a5df06cc977526d836a49b2938c38724e1165e0d88596a61f144c312530d8b7217ba985c0e900ae)) (q (ReplayFast.packedGroup 6 0x174c4f85407822a497c3ed54058c9a0ca26a6cd4d04b617340dd87450e861fc4379859109aa152aa01c041022a497c0df4467891a119aa00c48d27ff14c41e653fd8bfa4fee07b845aa7f308546a053f78382187c9f6c7f70e8d35061c38d4107062f9458c838927d94fd602583baa7db4fb45cf4d41870e0e0c1928d40a7e717e430f4d3f870a0e1c07680f305b234fa6a0c38327de35029f8c60324e94fbe9f78303061229ca9f7ca3f060a2c729f6c29d1a794fae33b8d4ea7d30df434987e288c313a41e58460a7cf06cc0d8828e88c3118424f460d8dc615642f446098c1a18229f2c6930d4d4f8e02081b8a7c306640b653df8b5a113c15385dea7bb06949edc6e909954f6636785e8a7af1bfc0df53d58dca1a1a059c0b3016a00ba999d33307254f4e32482fea7a3068c9e5c32327954f3e3a5873ea79b080c82553cb8dce4a829a4c36126914f269e493cb20be07fc88653cb841a081c81f53c99d263aec1008e5e85d30c34094863305d14f1e9e3826704c2412a9e3cf5504b63c9a9e2d3c51e92096c78d53c584ce098481f4f699ed20964830521fa132455412c8f909f1f487c7c7826704b63d4a7c7d15104b23e3a9e1c137093d4f06318865ca77f041c0818194a5c31a4497053bd870e0c7440053bb8d821a5c34c922509f14e2e032938aa73f08ec2dd939ea773170c0618444a76f093468c53b5a0823d2c12690c2a76701fc9c3c57b0475159611d808300fe039a2b1c6050c51059e0d092cd0dc24ab43c18392828b158c26e856481b702fc0ed8292819b4e1c06d40cb82aa0df40cc80cd02ce032c06887350e420512066c72d0e521c8437e80cd02894ec602881d2a723170c9c853af851a063c17f53ad80ca05329d5c58104794ea634886a6a74f05343928772a74b03f416c539d826e12729cdc2b905662c1a9c9cea507ae44da35dc7b10f8e1aec21b500ba0160a4a9c8c0c305254e2692192ef14fd4df62d5870b0e221ec44019388a62b4c540a65371825201940a681552629177636c81990b16023c2ee5321a6421eca9b7c12d0c7220129b5c73102d54c6e98d80dca6b70c7495086c30d8a30aa9a8c83102d94d260aa8693269205b2994c70d01b14c563908734a4b34d440b54f0d90621a92617c0470149302e04582768a430754147828d0d9e302a205c437086a14849bc840a985707541498c0b831e0bf25d6c53d00be0f325b6c36d26d52b7e1168a7f81864c524f9c0930e121e622ecca7f13e6069453f89f30bb22b7c615938f181630bc5b680a127252db653f89f30bb22b7c615938f181630bc07380b726e22eb414b8b6c95bf29fc4f98c2f26b64dbc60582b116da069492c4a7f95be29fc9ce93911815307620d85ec94ff2b7c9cd8c2b26b630bc06a85d90dd229fc08f8c1d021e3c342139328a36b0e149be4fdfa36a3f7c23f9196a747062c07453a18e421e1c1c9539f8b06110a99fc539079930be6178adf26de302c0cd93750f0a202c3c587310f021b6c1b3933ea73b069c9cd8c2b0dd617641cf539b889e4d6a9c9cb6d052e4a9c5d6536d81fa04829adcc2f15be4db42ec935b16da0da49c98427235a096c83353939ee20964833535ba6de302c1b385d9272602849b8935b18554db656f85d927360d9c9b6539b8bb2445a9ccc39102da4e5e398878aa7274e4c9b78c0b13e617645b682af222e0d8c56f5395a22e451c1329046a7274dbc60589f327260aec1518c2b175a4ade37492b6a7272b7c9b78c0b0bb2445c9c8c367185d4dbe2ec92cea6d74dbc116839f030206149b54c278d96309a9c7c6eb25914da60aa836126d14e360508278a71704a40a65389886e0f7c2ef46bb8d76122a9c3c70f0e754e162a3806725f94e0e38487f4a703030c926537f8c861b529bec697069e182630486d4a6f71bac1cf42818b620a029bcc7ad0e794dde377874103814dd61b386db07214dce3d083fca6e3168c13c536f845a1b0436283510316309a9b6d2cf18154dae61386cb06a14da63498338a6cf15ec11c53658a360eea9b1c2591e7d4d8636d934aa6bf1bac2f7534b87221a9c9a3c80b0f094cf60ea82fd031e493299bc7b70fcd4c863e5848aa4ff019406e45bd851a0a4c2de823c8e1b1c84386525981424d1a609c38f264205325fed22905f92fc605884368bc309c407245db8b4617aa2eccc2f15be17641aa85db185617841bb838310024aec180831d094229fc5f88c1d032e4d2a2f0c6e906aa168c92885ed0dea304c3698bad098602c41c085e118161b6c0cd934f13e60a8c92c83908bc317641aa880106da0c745fe8a7f17e205540cb81290dfa1ca499e45db8bb630bc1aa86d90bc22db42c58adf14fe065c08f927f183a043c80345e1985e1b6456f83550bc2302c0cd935b13e60aec99b535d815a10dc1f185dea6b7066c36c81a50142039c05b8bad054a4cde99b92598f161e143c0873110164cfa2f0c5d906aa1bb40d392a106020c7453f8bf1032e04a42f089f32576128499e872d00ca49629accf231e7e090c7a85357802e0b729a9c69726a54d5605a80e8a6a7057416b8352984f08b491c45db95be17641aa8c2713e606642ed8c2b0dd24ca42d1837707064aec40084a106020c7453f8bf1183a4d2e99e8129021e1cb439081488bb7309c2ed52af8fa21ca2613cadf0bb20d540d2934b1856) (ReplayFast.packedGroup 6 0x134c1c28387070607ac0df87490e8e1d1438c87f70eca499c08a861f0c4204ec186864f062630c46b98dc72692096c2e882c299b350646e582c51ae633641208cff1aae311c65a8dd50ace134c0f48a151ab717446e34d2588ee17dc9404cff89a635cc0f48041058a50646e58cd9048206f43a0923d035609f43b3841d1b81336e162944499b3134c1c4940f1aae090c13e89c519360194413944499af0e141c393a4997b07a40f58d6e996b0e141c494429947325c0df4c93870a0e1c9d28c92993311cc30f4c93992632641f38d009933324c02284d303de1f6c3a4879724d6011426981ef0fb650641c2838719324ba47084c998e921e5c23a83b6992f508c3a44c93a832372c1d58cd309a6148c0f781ab070a0e1c1c482d9274a0b6c0128cfb0be613bc020823f0fb6355c3a087df0ade15cc6ea841f1b81324613e8d72988f0e141c4857b28852f2e13381bc942b06ec2c2d29b0b21134e69284230b0a32f464c8cb50a063244a1684d3179606f450a87451aee1fc4651856f0ada356ca208ddc979732d464c8201040e325250accb509a6161465e8c990a0606f43a287f107b635f4651856f0ada357ca208de889a733fc6928cb509a63244a1686d303261b1c0c383890706105c22280e70bde285466b8cdb19b250bc66585d3085a311c1518bca942b1b4c26986c71a4a17bc0c9818701ce105c2c28cbd193232d42818c91285a0e141c48a15040e50dc0de87490e0e1b340498c9300da516a649ccb5192250b46ad83e31925161669283b5193232446de8585192d36f664882412852326412c824d1aa1349665a8c91285a51a46924c9799220904a148c991992093c64b4585884a10642c28c969a4b36f41ed8dc6997b326401b8cb5192250b465e8c9e99ff324465a942d1bce0f6c7014cb589a632d42698c91285a378c1ee8dfe8eb701c43a087490e8a48f438387f10452024c94a85910b2a16b406886d90eb620ea65ec3e307b6329a642cc85007200cc6694c85993600fc6424cb985320abc5e24ca389fa32442e68591048209241309429199132662698d33192250b469283db1a511c0e381879b081128560c986d3088a327c64a8ca71946174c06a842d1429322615382bb14c9134e648942d09a6349464683dd1a51134ea358c91070e0e2429981e5002648fc0f38c891932143c2848c970372134c9888cfa992f32441209429192e35cc6c38d51084a09346654c9799220904a1482590486519c66484251ad1134e648946b070e0e2464c850d0a12143c2698c89035214cc0f2801f009e004ca16874128ca325c64d8cb90dde109420b8c8500e6328a644c0412876322264cccff19220e1c1c4853303ca004c91f8213285a51b464c8c9e9963180c97b4c9781e603d4a308c96993332f42898c990776326a64ccc9907a632c2a36cc91285a377c6488387071214cc0f28013285a5196988946499ff51ac1c38c91071248fc0f39471287606fca3594710e921e5ca368c91285a49ac1eb8cfea8db51b4a379471a8d632441c383890a660794009923f03ce322402081bf0e921e5c9359311193551be648942d28cb51946de546d99220e1c1c4853303ca004c988545d870a0e24a2e546b99220e1c1c4853302460792a34d46b28d23242a35cc91285a377e1eb83e91bbd51a6a168c9f07a2329aa33c241048650a46ab546587ba371aa31c6750ab551861c2838728320b843028e1099630e1c1c18cb1197a19d4971545f8c9a156aa2ec27904e6516e2bd823ea8b315cc3ac92dca8af0c341898b70a8ab271c5a482a316c150a61c28387071208e4a1482369ba3374428185011a4137466e8850f1a65514e57a82a315f5514607b86eea78304ac9e0944fa4a60522a26c2bb054e2efaa25c5170c4551263fb861ea7df4fbc58c544789de1892a22c385070e37649748d8ea88701fc11f46cd80e2024a2c2c6cd070a1b4c1c383890482510c273858503ca007411b5443870a0e24120825b049e08e46a85441870a0e24a1fc583011208faa1ec0370fb550ee01b803519dd50e63a081bea86f03440698d7ca86b1bfc0de5433898602c40bf543193220c1c4c946f98df21d22a17c6d30d8e17bc0c9844519ca335c66c8ccb085a174c50a542d870e0e24a15c53d00be0792a03c041027a501aa14c4e7003a0792a13c7410e921d143cd87070fe21024049844d0b2150860399420a84b172c2c854238f2e0edaa10c749283f1c1c04b541d8cea506e3018622a8330e141c394178212183c170541580964c42a09c7050125504662b830d1871503e1c283891a7950365c3830516f1502e1c2838926cd4c1618383051a2b0454982861e9923324468a53f998120a8c5d553eb89fa4a3a974c60505b5353e1ac8bfe9a930ccc2b792e88e0b1c143a24d4380964d926a0c3870706331e33c832899230e1c1c193f9198e352c6484cf1870e0e0c1944c91a816350c9fc8d41198e324401b81e719e21d240df850d1a9e34fe33b862699e3145438c93f51a9232441c3838319e234fc7f493eb0651502e9fc8cc71922502c1f68d48a8170e1c1c18d4b8d020ca2663cd4b198e350c1f78c90a813180c3154d4d82ca351e56b8ad506b62b8269ec07f046d331e6a5850327f235040f38387070634f4194864d1a9a34f46a586d303261b1c0c38425198e351c07385ef01aa))) (q (q (ReplayFast.packedGroup 6 0x10ac21683cb1c8d20263d7879b0e961fbc0de8d930b211f862b6851f0a621f8472387a9085a34b230ec50d1b1a193430e880f10121d2c3f881bd0b26364e0f385c70abd36362b0855b03ce171c94f4d61809635842108e529ac3012c72a804b1c76099c2fb850d03520eac7258d8d1ac215b420a8e489b1b099c28684d5284a1fd46b5c74b24e535a637193d90d05358694994249abf098c0e04d5d82ca49840e04d558fba09647524d5381a6026269cc073012534b6039856d081134966928165101a1c649334d2985da078a68dc2ed05b9344624184b88e371c6c08a4cff8bee03d40d482670fba1d043a387bb0fee116c30f8cf98906193425c4cf7a5ae49ca675c64b278533a601e80371c5d335e07b82cf09a20702667c1e9037933363a48797198f011428783b6992709f46c1474f8a1a17e40df82cd09a303ac3a041cf99261d040df84d1099a0b343a781ce99271d340758c92859333641644cc5a6ea1bf43c14cc1891a118a651c19b2731325e135940e98630e141c18ca28faf093c314c50f008a325a164c793059236b466880450a1e18a43a487970fae36e44118cf908ea11fc6d98dbb0c0630c46628d5498631f5c6dc80450a1e18a43a0923d09a606ac127841d1b5e30c43b34c91a8661f9a623c5170c551f5e022850f0c521d046238d55247a134c0d58d71048609f43b3841f1b5d18a626981bf03d235c2164c79300ea18a46698ccd198201142878c9103821d043a4874b0e3203cc1d284d319ae0b946678ce90fae331c19982c91991331e1d284d303560e141c48ba103921bbc036945c8593134c0d5838507120e0c16483591746072c0e4873f0dde159c036823e8faf0e1c1c18adb0fae11ec6758cc719c533a61c28383196b2d7c5b0835915693246120824b04ca3324a058ce88c531e4c03a862919f601d46c784d3070a0e2465a8d57066632445d04cb581e60104a208c47196a37046ea856709be13bc1d4850919ee1d043a580eb09a606ac1c4862b1bb217e4350873f059a072c5d74cf789a606fc0e081e90482092ca078d50992f325c0e046298c520e141c18cef97f2300c1ac8ada8c530e1c1c1862919ee11fc23d8da11b3233bc6638d8c99df33dc23f8da108ea365c301847b1b32143c02284d303d606fc3a186f309a6189c315864d0cea145c6cd8d9f0a46152c2e58d92998b32d426f862a8c53134c6628cef08ea11fc23d862905ca335a314cd1b0a1e01143148d1104ca07043a287f119fd346e6238d6b1ac2145ca044d119c3e36a47068e151ad2180c33c8d11196933fe2b68cfe8c53346ca208cb51be637b46d184df09de19e43144d1b883a3572688c4df0c5133fe67f8d6b1aa6358c682c6790c4d33fe2c885c7196a139c26f84ef0c5636ac6c58e17251e386c679c6810ab533be287804519e6503c6238cb5048234342b384df09de07043a287f1247618ac6884cc589a60e141c48333174209f467a8333070a31fe538810f15a931de3c6881e8f2701d41c383831a3634846628c771a3a336467f8cef0f2611fc23d8d39198e34c23c9cd1f1a42134c1c283890f26345c1998c7e8f27347c079879299ff0e1466c8d1f00ea346c6908cc518ee347467f8d170666134c1c48c7f98fe2e8267fd40f188e32d4120856709de346467f85fd24ea34b267fcd370a0e347c1d284d303560e1c1c18cff1a720ca433b8d330a464a4c9474cff89a606ac1c383890d422ebc8c881cb17e51e4ea0782410f25337e167876d0e7d1e4e6238cb51a6e159c283879299b70e141c1837299b30e141c1837099af0e141c3838317c62f941ac8ad2994709c41b74c7798ee3312649c1cf09ae0b3263bcd191a52346c26982e50da61b1c1c38c771a6e17b42e88bee98ef346c26982e5070e0e246238d1704fa2e7a03ac07518ed1e4e021838507060edc3cc87930e361fc408b859506ce0d845fa4c77a8320e141c382d9274a0b6c012838509de0e2411f8d171a5a3484677847509a631dc63fc27d1a3131de1c48ba6986309f46b8413b8e9a074203ac2c500ea143c286944480eb324c66b813b1862336409d8cd7192630c4660941919be11d407a8c77008a17dc63f81bf00ea1d243a387190fee045466d861e98ff134c0f48cca9863134c67f8c31194631fc0f48d8498ff011463f4ca3897a386a618cc310c9a0114a0c84d3194611fc93587990f2a1d2c3fb81bf0c3e07a42fb8d8099470114a0c84d319460edc3cc874b097a06fc0f48d8a997b15bc2c84ca388f611d470486751c2130c6a0c8c3108ea11fc25e8e10986330c465e8045194532f665e84d299570edc941859098630e1c1c18c31064e12f402281e71b16325c0de82410486503c6b54c31870e0e0c1938301008a50640f38c3119560fa46fb4cff870a0e1c16d94191a0a12f4688847319ea13bc65a8cf3008a134c0f482430c9d336e1c38383061a0c4c61a4cd9897a33aa63fc1bf0e921e5c9354c31837e1d043dd80f500ea17dc260845a8c9f325c0de407580ea06fa25ec385070e4ba209dccd7192650642698c7f19a6372c67d804119b2336c09d8075037e07a46b940758bee11dc07a83ab09a606ac1bc87410e921d1c3dd87190fee116c22e9267022a187c31084ab0c6204ac3488157032e1b5c32f90a5103a01443c0817f0dde01d425e413b8bee11dc063804101ea) (ReplayFast.packedGroup 6 0x516c5b754778c6651d62eb865f102e1ff2a39c0b70519517636586c5073e0c740c081a328ba0d441a782dd002e491c79480d1138d51c6606836915ad4916a13924520ee426473781450d0251be1f69096a8db0c4c53e546b85462d5aa34c5d3211d518614485c4a86750cc582545d96be41b2a2dc36715692d7e5b78b5f06c22ad2a13d42728b65174a30943704be0f9ca33c42320c5519605c8e0ca8bb14fc26f906d28c20914a1b903b00fe08ec1448218a8b7509ca2d945d04be51862e98b6aa8bb5184a2e8423286d51862e98b05041a3982a2ec3e720c5516e2e9906d28b6091481d9425205207d4591545b960a083473754598bf203cc1675445985a0da456e543d8b864a22a1dc3e3210150dea1b825f04ba3ca2a1bcf1d04c241b2a12c4df09ba5092a1acb3d06d22ab2a19c545160d50be0798e02a85b2c24554836715f550a615a8b84a84f419ca13825f211d509e84785cd16d5509614481e1003a08eaa11c0850475501e847825f20cd4fb620c8eee9ddb00dc7764789889e1e226d4c3ab1b5128562848a1499af17f466b53d9875251629e0c4ab27814eee36593baa6fb11249be524b89ea492a945c50925152a262538a88878300f41e04d538066354a230c01f08c14f1e1079406a43f4f1c90f538b833a4e2a5e5c03d17954f3602081be8e2b06a438a535d807e0eda07dc50701f535261c0943284a7094c6a441678576059a993c449264d095612a935ca32304cc8c84ce9808a33a29bac19b26e94b7e1d292de8ecf06b43b34801870620023eec1a90fb94ece13793b2a787095c12190d8a73b035406b8e24914f0a7c14c88a6a7334f240fe820b1cd94d76038856f045102f620880bd088136ee28080451b754d2e325939ca68f14b429786d485cf18cc173533780fe01ec91c532b8bd64b5e21280e4a58f1b3c365861115054a7e02e83c8a5274a4c1f483dd23794a4e77183d11db14a3e00f813108c115f62be8412a51314d41e552818da61b3c09a849d24c301640ca519183b20bf2782c209041e4f32777d2611dde46441f18f049ddf49847778ed507b63b6a930d2812322498478252819dde3b4a930d19107ea46e23adc56f0eb53c1678291cca3230fa48c84de981e637a28c8c3ef07ae4792782c3f507ba46fa777ceef1dea0f547704eef87ce0f447724eed83da50d40354e6789a607b40f48c949cbb182416f487b8172065243cc87910f613e24c3c19b0342067c4c34e4995ae300c0878a728f1316ac056878b0f121c443db87ff26ba0372717c5bb09f1386e056844d0b5610da708c07f047938360d280e69c0717e41664df780fe09ac6174df3857203726f4c04124c206fa6f3c7c71025378e0d487dd258e1d9a6eec0130775376692f8dbc9b9711dc30f4dc7a7da06fa6dec041022936ee10281be9b67081ca1e4dab80fe08ea6d4c0f70bfa337a6d1c03d0a06096410081bc9b43148c02881fb03a1367e2fe82e50599366e2bd823c9b2f18146234d93a66e10da6c6c519077535862bd85a68f7f00543df46598cb21f9640b87e49abb0c54852471b8e361e626aac0890b06104a694c01d014933fe15d8cfe8c9f01143274d2585fe0ca2140c0b1050133fe37085ab0342113467bc39326561e22657d3470d4932ae13e81d0951318c409586df06260e4c3c387210f96205c0a6894d89160f8c32f481986ce0d8454448098db61a449a548078ada1f862838caa8f831b8c34540e38302038a3d6c7190f820454255845a8ed701540e8473d8a6634a238ac2670fb9187693984db80e615b4a1343c184c63572008c0111ce20f0413384211e090f0600884151dde01cc738803108423be478285090ada509c939416386764bba008c4210fc211dc2fb80f50756004428f81631cde14141e0845b0f7a1bdc3d484151cd2399c2b68d2d09b610b40d58e650a7a395a1e0c4770bee03d400984830782187440343c189061414018801307821c5430ec4150f3639a47338d2d085610b41e48e648783120c30f81150c9a12ac1e041638a3e11dc2fb80f500620eac0d4850d02c633fc9398cf70e821d243a387bb0fbe1c643fb845b08ba15a42b6856b24ce188430f84c110321a7c25586310f0232bc3f341638a1a06a4018816280231f8401880111cde06a4286816382c61d1c6aa416388ee17dc07a87f70e2e1bdc30f811508b61934255848309723bfa008c7e108ee17dc07a80310a0a058c008826719fe49cc67b87410e8e1d143dd87f70fe2116c30f84ab1dfa105477992891dd9004673481631cda00c43f080150026105400843c1897239aa008c5051cce15b41e08d2d0f561e6c3f79289048209540088e5882c714143f080310026058c404861d082a39a47338073078234b43d7879b0e121fbc049844f0b2118763f081630c390f06215842d07963992008ce6700e639a42828d251cc211dc2fb80f507561dac37b845b09060f34732842d1a5a1ebc3d68d61046e490c4a6801107821cf26b0c33106760b3c72e48098fc2058c2b684151ccd18761308e5a82c714fc28284770bee03d41dc803104ce33fc30e927319ee1a7c3a087490e8e1eec38c87f708b6499c30f81630c9a12ac852855b062a171c20a8a150ada3bb23f0c3b9009600c400983ab1c7639540d4850d0bee35847288421082a392c7298e4904ce15b43f088091a5a)) (q (ReplayFast.packedGroup 6 0x2a6c10a821d0a2a137c83d939d28d232e29cec28929920fa49ce4cb999720ac4159829b13b5531610481f11cad2a6ea37948d1509129e25384ad15353ca6a628f28a917137c26e80e12916039a609c19f18254e769ce9076a98701f405254bda0ee098478f54a184c24202a41d4dd05660a6c15689b4950b520c54282b1056626e2a4fd08f04c23c8aa34c51509be03946d594c9296a530c1f4939d849240c2839d073273a0fcc1f28e62a73b41c41f68e68a0e739ac84583e920e548be91782b105360ab458652c187c63c8204cd48d013148bea638b39052e2c4a84ac05f03c1241e72b81f51cd915c602d94bc813351bc04c8571120d10d62e18435079d409673581f3204915c69608571212a084c95d85150a7e137465c85c328d241f413092f5079e004ca4f92491f1e0fb491750958a2a4b042b884dd290653741ca814520fa0c7c31683ce920f0264a3792c10ae24e74a508907064628a44cd94df096639ac1fa9094920f0264a3794a104324b0465c85c3120d4e7604c946f09be528410c939d29bf137c83d8218a73b035c9ce82892991528696085712576520a9cfd097049240da960c5712582025292ac63324aa4e2a794d03b048e3ca259fc0bb294115c61bb83950ae2137c59f85150d020514109939f28f2170ca6d539da73a035c6d594c99cde52de1248e58a8f327c42258c10a73f423ca5a82611e4636aca6494b2967f0ddc26f84dd167e0c7410c94790b8a0794009801d00ae017c9cf94b7014a531613082491e2d41ee84794b504c20a246d58f22967f0ddc1ca857129ba170c83d89f10556112c59f507b89ba39a484694b507c650941e7907aa96b423c1249034a95352a41c754b39cd252cc83854a998ee197aa3cc5c30432241e0eb8289251217eea5b8249207240d41fa8e588ae315c41ca80950d020a6c1598145042617ec481c5c313ad17ee04a851509be13742e294c90bf61744a3c45fba96a423a2b8c0950a2a0ab414d82b3056226e44ed82130b862814224908f04c252d479194c9086b4bd4009949e80ef531403b440b831652a41464077920e30b42ec890314fa2fbc60886d7033a0dfc094938b0c66130c056871d0e4a1dbc3d886fd0fc62074173843500ee15c42fd86910816197aa6ed4dd137e0a544ef54dd85320aac58954db93e20a645d5449180ba12441e654d998120abc4f854c58bb212cc53e528198120a5c5d54cb99972283414b89de879f4a04a6283cea98f0aa414a8bc4a907520c54289be879f170c36983cf25620074a6354d38b9a473a809d01329a5535e2d489e5131e1764a6ac9eb0c661b742a284b30892197c40d87ff0bae162c4fa52818b864a02a62c5c30da61244944801d017e5312809c5d30ba2404aa69d0070b9a4012a68c3a1170952c631981291009524e79180d11cd134a60098d28a8df2daca3783a1012a533c2ab94932961533e57b82b716c152eea5d82a1057227123f4c0470fd1532e34092baa9732bdca47c2a1169151be04a809929720e54a378213291e532aa3cd2c528f239baa47c4df09ba523aa65d4cb298553361538065149d532e2e88515296a53249225283a506208aa64c6d30b864bd400e80bf298f0174a62c5bd250a0a32a61d2c51cde53061f4908ea5034a241e3801d017e4a042de834105191d563aa81d0a97f09f457a54bd85e6078aa5dc9b3054e2bd2a4cc065293152e6a46909aa8df051434092c18a2a51a42e892c0a0fb41f4a378e6307a63992a37c3e107da41ba960ce6925820fb48455469a58a51bc7374095a8d2025484c54698b9a51a2a5bd099287639ba9b9cb4b054e27223d9d3730f6541f6735907307ae41f2a5ace69258252ce1eb907aa96341842e8905aa95f0c1c52954a5a94a2bf2a56c30506122beaa46c1a509be137495e948ca8ef1b74a3b54ab834a132aa54c341010a16f2a53c341047952961df8b00a94701a457d4cdf93160ae451d456b86260c5457d43358b9e16a44e38b5d248a06742e18b63015a0cd42588b64866b130c094863306fe197c7e8881d10261c943db817f0ede1f8c0a48e1b01e20b9c2b585fb0a560cd466f54a180fe0a32a4fc185248e0a325bbc12b025212dc5bb549d877e122aa4dca550576262aa4cc06913654e6e9cd89d2a92f525c15282b715e9525e57d82a1169d52562a48b04a9271764a48cb610626294207cc6d301f1523e954948d81d2522e05c85c4a3830f8c1f791c0a913068c9505485970e0aec4e9548193a60a9c5ac54279f16034477b524596920a9c4e35231a4620a9c15289caa4632d3c15d89c4a1372d8415d89c69ce30fa47304099a84e491404c851320d6097c5b580990a26025204cd48104be02645cd86a1213648c473883e921210266a4094850d420262a43c6330cbd026612f8b6e812b174484640038132000c04a54858ba24242a40d48120d54bb6976926aa9070abc1558b38a9031454a3fd0631cc251f61f49066a8f751ec4e582b7136551ee15c82bb15f551c61f491aaa88b2c2415c89d4a48b137c362906d248a0e6c830838d16c20914a1b903b00fe08ec2e18c01288a1124847545d862a2952922d06d09c2137c922945d048a50dc81d807f1c224d5ca3882b128894d5e36586c5073e0c740c081a3014a4d5c1a75471a8e241b2a3cc3d72101517683692451cde1384a2e945b96c2) (q (ReplayFast.packedGroup 6 0xacc4fc47e58d221f929ebc725103a521a5abd2c3000e144410e83230bb24b0c93280070a2208640e1821d063a2d5c5ae82b313c94c869eb8a92886f4c8421b53d7855e266a9b9c455091130fe1898305187d4b0e961937324ca53629b9d2c316d54d5e09590e725320532961d2c324ca0ac484d52c3a4ca531c84d5265800e137c26e80e781ce171405b91f2a4a71b74a3a5231826211a28f9c4271c19039e0d280b9084e039a873c4b30256439a8f3d1e7041a080473442e782520b9a8f3d08d03fe3bd2873c3bf091718c42454fd19016205271bcfb304863e9a5abc545096638da4e8ccb924622744a358b84968f2d1c9179497170a0a745ab4f9187de0f8c8374f439cd241c41f7908c9e03295452782a514b533a6674829b05622992674ca93052e29a24e6d3d700d5240e02380f88bab18cc186865e8b2b04140ca457da4ca1e12113c2a51691075ea458218800f523400341d18a560f0a0b9c27d0ecd02660a692530cb9001e04c8173044e001c0eb85c329b607420ebc09902e6089c26f84dd0b8a075c12d8f4504b2165226bc13705f910d625b868a866b389c79e83e31e85075e04c8173044e07465b5800783a20acc14d8903000e0e840eb855703a20acca6b800683af53b40e8c4fb03ce0cd428a8ce9037a1d143b287490f2e1d0421a80070afa174428a85130716079c26f84dd0b8a09ec15e81d101a24b0c77c926b023e392a0e8c27b0a2a38d47bb83ed1f0e074410a81d707ae4a247be41d18a2a3ddc2898f8d0f761d340f384e109ba0c741098f3100a2074426b852b1efa4bd41e3801f0906123416e8f851eb611cc9fd443589f60cd428a8ce903ce06f43a28765000e0e2c21a94250afb170c922443589be137477b9427239e0af41eb827b23ce171421d8428866b001c1c581e709f6086419a85d10b9e17342be87410e8a48f43b28f89086a09ec14482bd04aa034474643358432070c003821d06460c744e685d30baa50947808f910b86034419a49cd800e087419189cc9c6f1b747e849cda84e480c2a289d28eb701140df413b82761d02003c00704b63d1412c8cb90b2b492414482190a2a3de41f48f8a8afb06f45e580371c6d10ce256861b0cc1001e21984fb03ce165428a8ce90aae521428992310b86509413d8429000e4d5c87380890af9001e0de87490f2e1d0491e800704aa3e347bb861b104510ce2ca853f2462170ca1285a90aae521436e85d710061edc28a84328b2b13ec91885c3284a16542e6821903860a240f38ef51f1243c401b875b179510cea7b942708520ef44e6840108652abe7c88e3907c63dfa2cac1e71f165404a1386cc844f05cc04c94fb09be089c2ca825704b6090c8f98dab1d1e43cc1fa83e9155d47ce2e1947929f116561138b6a800f15bc0038594844f53fc113825b248910d610e82191dea0c7419181c3299a0cd69b994810e0a262a113d4ff0b9a174412d81e7035213ec8f985150aae10d41d28045037a1d0491e822726ae0cd2873d4df21cd4d5e2e1828903ae4a2487342278aae09ec2e6825b035213ec2b7822706624d5c19ac21506020c742ec833514a14d5e362821306ea0e6a21ac51504f6079c27084df09f613749618037037a1d0491e874d27da4384708807f05120854a5d843526ad4fb63b3841d238947ce2e1827b03ce086477a828903ae00dc8789289037a1d0491e876727da47caa7fd4ff0486137ca818dab1d1e43cc1f485d3155d540ea7f82b30486170ca8085570742535e180831d29ad540610c828921e6174c87b51ef9e0247741eb91eea9ff491427084df09ba170ca7f85152a02085459f942529ee10d4a6f93571c21540610983a0a9ef53dc77b54ff8b8608640eb928929fb108c77740078fde1fd491e874b000e06f2a7dd4f529b253d465c80990486096c12b817305620acc2e18a05089253e626e8ef7235a43cc14482190a2a10d4a7bd1cf07ae479a3b5c52b0ed553d684d8b6aa9e7060c265548b83aa0ca2a12c44f08922732873d0e121ce0f5c745470589663f420b9d4eb02e61c140d1948a8ec71d8c3a181bc9e67066c1b388288e0b05cc04c870503d23ccc382817329d650945c2829d24fa2d5aa78c7d30f09509693e94968e0b1c145a350e58c2e1f7a5a3d22f292e2c12382d4eb02e649f2366c03d0a3a1b32001c03d0006147638281bc82e705cc28e94ea955f43dc28a90e482e705cc55782a9055a3022557c1730132096c12b94251672022c5578b4703362d0c36d94ef82ae4d449d4542582e6026412b825b0562022c5568b3d166e2ccc36c93a9105e1cc40b7810f148505cea7581730a3b1b14a4492bb1a0a108c0b8851c82e7533c5b541718d0205120b7c16f02e605c2799c25b1e8a0964a128f32a9cb5394a7341758cc22074392814f829e05d40a554ed84b6096490f85d31f1505e60bc816aa9d7539ca7294e7055a53a615c89c6a9cf538c59154e596d60aac4f854e395ee0acc4db54e188fe18a2a5dd1b921763b54029852b03a151eea4194bb160a274414f8b56a8532a14a3d8b0528522742a6fc4df09ba1714a1ec3cb017e0a329ced09500be50f283dd39d056641eaa6ed4d929930ac4a63c2b313d151be124902ca8d32f7414c8a28a73b17644c7830d13c92a6e4e082b31689026604c83a1153541ee2ec8bef061a29f254dc09928de) (ReplayFast.packedGroup 6 0x130498f86910fa620caa6bd01529a314b42ad4227844e2d82a67c31d2911533605893269c5f16fc71754c78b8251129ccc4ab26af06749ab50e78dae186c32e509b86020c4ca6845c1a7324af42e04feb9fd63fd41eb8e4e8b831704873909b2797069c9e550e7a57a439c2ec94c7095a295aa63c5d90966439aa4ec12d2939439ea63909a8f8f1f1c87354c78b824d6c2ec85450dba29441d08301138e49545ae48bf917e22f427c54bb86420852a5cc1d5043152d60ea83210435525624d8497026a0f2aa2bc3b3075e125aa06d457281951ce0da83b30c1e13e29adc31d26b60754408539f8f6e4c9a83fc307290d17069cc85c1299d240e83f83d720e91f1e31887c71026197a2e0c5b916d64e7c0038af714a2151c2e085b90abe01a4a3580b7034603844818e50a73f16e49cf4437889602b421b539f95ee53a45b5539b8a8a52529ccc5b916d54c960d981b128e5212ea358a509093212c42484f8a4630b4c30851dfa7362e6283dd39904124f2259bd4bb17912c2614e8b529577274c1518b5895532aeca5a4285a7b20a12073c0e7155105d64e7829f15fd01de03b8b08800f001c83d9231166e05d42dc8a6d052a477c5265231966e05d452f51df8aaa17aa85ec49d2462125a5c9c08304752cde59b8175000e16e458b855520f617aa58bcb93162e0a5c14a8b3c962f2f241548b1697272d6c584829d17112cde362800723be05d459b93dd094252249c7907b0bd61554180835517260a545934b9396122e4c0348b0395822c0c5cb503da17a09f48774b8da3fa472c1ea91e2966f001c2dc8175175d2aee12d94b894972aec9cf456b821e2b0a0bad1df000e16e426f86c50ad64f742508175166e0a54992853f0a26178c2a98555171a292c9c7948906aa0c0458a861b148d10de0968436972b186c53b4b3782ea001c2dc8a60962b40f43304175800e477c9ee856b0b72137c5ca93250a7e144c2f185530aaa2c540ba8295052e2ccc36b861b155a50d459b81971fa3043c418c69102ae1a942bec83102d505d658a84a11fa21b5c30d81750afa40f612d903c82eb2c3418a806902ea043c56354bb978e186c5df457d8dae0d940cf857d21e93f465df82a916213d169b585d8972b001c5ca800723be4f743629489271e15ac2dc84df264a14fc2f185550bb234142508fd1052a52ec12d8249285a3d12a5dc30106aa50b43304fd19a0a12847e854b9a1e6090c8474fd186aa3f4412d824926d63d167a2921c9fa30c049b586618dae3f44330542d8c362c829b5c61b174d4c96a128006a1eb0d941898828a07b48741248f459b5640f25c6cb8d05520a545324b8d947a0a5c5214437877e18e421b4b15962a0aa414a8bc6962b2c5414b8b3a9577090c12d90f48ad7001c7a280070ad616e49928b8d172a2aea992c007172a29725c6c007171a2e562a99424971b1b148ef94890602001c9ee938f06aa12842b58b0700d22afc5c88b951607065c087932495772c1c5c3829d16b1296610081e91cfd15ae2b58f45000d15ae8ef80070b7241ec2f5853f14b24f742508abb0dae2e3452a8b8129462ae42b58b02971b1b5ca5c829d061e01a45598b531607043c30d8174957728ec2b5942d16052966003907b0bd614fc8ef86c5271e52240d183550996128418086d716061ff4330881510161a943488a59171a2aec034810f02e92c0e36b8a3b15522bfc5818197021e10cc0ab936b103952e651d829d149d526610681f303fe409aa4bc2431d1d477e00391df1e8b1554a124f299e8a3ca2a46c98d052e264aa45c10f02dd4d5e03293569fa33f443555485a89e1972a40c33b0471514e31993e8a84b167c2f549c5a84a514c4e282a9052a276a4e2c9cb053a2712a29d425136626d414b89b8a84b509415582b5053e2d3aa12d453055e0a645864e37821e186c71b539da1e20fbc87052c3826e0bfa8efc00723be16e466f51df800e16e43d04fa383fe3e8a83dc59f000d337e66f82ab052a275a66fc9b705322c2a3d0c9c715ee0a7c5a440e793420a7c559407793aa0a7c5ad400780ee29f400384df09ba039ca1282b30536001c28b85112586337c3d086c500ee161c2d4899d131a170c9ce899520f6264422491dea84b01dc52851dfa84a12848ef4489825a122266fc077000e137c26e8cdf055a0acc0738988a8ef1124a124cdf80ee001c26f84dd01ce337a2decb3f0b7951d656e810f183551ae55a810f16c95116922942785360acc4eb539d863a075410b5265863e1a1279bd03d048e3caa54dd39b055a2a6a1e7cad3021e2fa20a7d4b9055a0a6c5854077829e49945b594db000e4b0c93285c30a2e14441e787a10742053c18e830109f616a460889f1089601da1e7d2c3259e069c93280070a32144426e947b079e3bba781cb45055628a21e7d39d079d2d5e5ab8f1b04863cda5abc259048e40b24f5c2471e3d053e96180070a32144426e86c50b522d5c932947b0b8627ac0d384cb1e06053aa12c54528ed053e1d083010b0e5264a12814f273612dc9fdc3c71ddd494e71a8f8907de3dda4f5d26516ae4b0c00385110a2e0e8418f89eb1e070ab4a7149eba7365264a2285451e061ff630d8b648f431b1436783230d09175e14d82b313c10ffe227844913d5053e25985450dba175c92987fd0c661c843d08817029e0ffc330847f16ea))))) (q (q (q (ReplayFast.packedGroup 6 0x1f4498f8bd701ca03a4947809f016522163f2814f27ba12849c783550d8a522418081a315d6001c4cf8ad115922b2c36b861b0d221a94415881721ce18cc56293bd1109267e3f2814f271e2bac1aa8197175e3d145d38ba90dae3f420a7c5d9029e2bac03b8ad1158e2b2456586d7033e0d9487a861b0d2232ba0a7c7e515d601dc9ee84a1133e2f245ea86df0626053a4cfc1970dae0da44cf8bbf179e43d40ab878b0f0a1cc44058b3702d9267e36b8197021e186c4ca8831178526561898b968fcb2e145b4807705320a6c4cd85b7132a130c14a8989133a0e045758a650b52267c36b83a1277a0c044c88633132e4aec25090e70fca26625c2caeb16d22982532d48d05320abc5324b6995d62e145b485d8970b01dc4f08b8505320a5c50886d713560da40cb8a07021e186c4188a0a970b01dc4f08b8513b6278c18989a313ba2e5e2588480970b01dc1578ba296ef00741e549e196ee27841578bc696ef0a6414b8a0e96d30e841808aeb00ee2ddc14c8b69170727d44f289ed163e26925bfc4b30e3a4e2a5bbcaeb074201dc5b4830116e72ebc5cf8ac3163e2e9a5b4c31d19bd2cde13093a8960727741558b10910f3e5c1248fa4910b16d42d98887110a0dd427c856526162aea580c5d9160201dc14d8aeb05622f245df8b37158e2f0c0cb8369021e4b840ab857c960312cc96783550d8a2baca2294890602001c2e394ed00ee0a6c95d8d05175e0a6c2c5936b240e174c3304aeb80ee16e45808aeb16062a4c15792bd13352c0e5758b010b72170c03b800705622a54a688a8f08921514a768b03152d053e1b1810f029d2bae95e85b915d62c04a6c807696a3513c32f4aeb96a202dc00385b929da01dc1588b0116d22bac5b98c5096d3001c03b8b0105622d4405b85b929da2da45768c5316e7043ca6894f920252da60038b010b7253b403b82b1000e392408f862729ae2d7e30d8c0296a301dc15982b113d22c062dc8b0114fa176403b8b0116be001c36294890b7253b431382ad0602170c2d48a3f26b653445408a77095a2d425afcb010b7229f458080770566263a580c5d9160216e400394d10b720e841809475023e2d7c9ad8b5a96bf16e459180690a9239425adcbef15ba30b460d8b1f8dae2c7a5aac25b04b23c4a584cfa704b6405a580cb090d8a2c04a448301000e16e4a6885c300ee16a4a76854509661b743138b5117e62b8460f8129290e065c087944e96a315142c5920b0c362fa4a3b8c0e963f065c258810f0c36039a584c6c51602533c00385b929a201dc15685c329da2c7c593854508922c0e2c5920296032c041d0830100ee0acc2e185a929aa2792580c0770b724d6c2e04aff821e2c8257ac249205d2046144881095834f147b44abd84b6090c7d84a9b836606c40da93ae8b83539c15694e482972a6c781407780ee508c0a585590b8217ac4e7c42701c9212622a8ff28b83170403b814b27965152393c6cf232249c409b814da51251cc24f414b94a2273ca1185b50b6e16cc03b85c10d8a1b3c0a594890e4e12bc9ee81a5096e4c2c2b28849078e2af4560814d295a0c3c5b8414d80d2053414e8b7f16e20efc0e290b095832bec57a8af9294a0c14858827d21a52af60d2950105f9052e0a58abc829b04ac5a78b511696067c31c814d2532527255ec5c115ee2d2414e8b608297273ca11807715ee2d942578069271e0d5418f830127ba12dc5bb8b0328d6052c5b38ab516d21c743e8931e939f17043d049a18f6e1e2a4a6ce7b03fe408a45fc52d0abd229e01083ca90932e0c580829d16a9049609294868f8f07fc73e47c583360d9c4148c7721cd01de52880770bb11d863c6819f071d0d3636f87c682f304ac31884b3033e1b7c1b3882918261e1c3e588171299053e0cb8179071d01de03b814f0b6a16cc2e080070d960d32393cb0915fd1c865c08b530546273a1a6d49106ee047ca3586270ffa3f8c7eb8b5f069a0ca20a7c14f170a2af484d8b8f09622e6c240c10f033e0d9c41481798f0e1e2c390873102f10526944849e80ef069ca1184b30b6a16cc967838b029e170408f946b0c4e1ff41ba80770662031c2b28fb30292079c1618761247a4b747ff8175883a03920a4d30b29f652fc7d740778ffa189ca35811f28460e8418085c100ee0c740a489a115822adc0ce81748293343c68985b7032e12044ea8b5b16f602ac09481490e3a1bf40ab8b968903065c36b80e713922dcc225900882eb1b5c073c1290c66521203bd2cf06ea1ff4313946b28460d541d083010b821b2c367832b01ce05d403b81970dae4f0445f884905a6184422984810f8a1ccc3938178909316d42d985c1000e21244538a82a847053c5b548cb8306126a45fc3b3075e33ac465434d869a22fa099c2fb05f204cc0f0434d85a60d34a11834e96132c245c05501831e03a2a7dcfa703d23eba55dc6cb0d9e0b4ca7d82fe91772aec5c348a7914e22ea0bac17516a553fe2da8560829f29442e0814f044d53e60d280f981f2011c70654c7896e4d2a6d4c1af1b51053ea7c94c70b824f440a754fb83120d4aa7cd4c70b8e1704a7c84e909de4d042e254f98bb2001c31280070b8e53b4a35811f29ae1ff63fe8b6ea9af171c80b85cd29ad53b62ba85a6a9d306c40da82f8a9c715fc6d5417982f20522a6fd3e90d260d8441286a49067) (ReplayFast.packedGroup 6 0x21ae151886b11b6237c189939893ff14fc15181a114ce28bc5318a6d13f30d9c3198307173520c60ce85b70d9e01944fc86d7214a49544188c3315c630dc541844b251e30d408e810f1f9d27e6032819d187a2f245e18c4a886712cc15189f9062627f45628367086527e64fe8bb893ef0a8c5678bb717c20c1409480650db60d9c5e98c129323264c3878bd91321269e4fb84b313fa27fc4d3836713f127f636f870513f7070c10a4179a436085203ec07d096605e451582a7187105e625982bb05461b7c92a8bb480fb0c4c186817900f9074602a81d08e4f14b42aa85b30b6e1c9a4ecc9d913f51c3e387943113ef0c4c18689f68e1f283c4ce830513f905e61538bb0826f2b240a6830102f2128463b85b7026e0c745d992cf023e0db42ec870f14de2f9c1e780650896392a387c53f011618cc2db85a90e1e2a045188a7514e21b5c5ca84c329bd1c3e2db819d16e601949c580ab0e461c94387881d01b2521c22586d718292f0e9c580ab08964ca25d9c30118c92a8e4fa8367134904de63b814d15462f5c13581368867068436f82a317862e6c3c38633102e2ee42198bb2826f16dc2d98555042614b43678137075e0f2c0108bcf150527e669286df033e2f0c5cd87870c66205c4fc843313fd2f5e5518c770b6615542f1814d17ae09d2472c949054623925ebc52d0d9e2f5c1d781369a4b27dc5088a07163e26aa551c4b902f104de194813719d651cc5514d0f8dbe1b7450649d9854a276263bc17909420c0429f8c771a4a0c742ec8d491a1e29f26a4c2a716e62982692cc77195f4fe415d82a7174530e662c8caf187131de1808ac918a60c74632c5d91706263a515cc65178922864f182a5145505e695d817918ee29ac4508a6705462a462568a9094cf12b45334c7782f231dc5e684b311412f5613e8de2914314b463b85550d8a132c0c185b30b6e107495d8213029a0904367832911422a8c1e381b518a22a0c5eb82d50c0a48445ea8423252531461d68b68979b4aec2db8bcd17a60a8c2578c5097a712bc5e94bcd979a0a8c6928c48979b2f34692c06508963bca0bccac902f2263a55dc4ad132d05e63628c770996060c2d985b7257615542f18213060214b429f8ac9029a1b3c2ec84b30652228455181b502f209d41b885b715762a0c1a6c34d10b505e6180853f17ae05e442d4c77a57631da687cc2d17de32be9c586d727ad31de63b8ac919132f742598a6898ef2b245348c5318ee0a9c1518c0898ef314c5d58065089e3bca632c2bb0dba49545d84c53959230fe4eb89f1152b0a944f4499f8bc6267a535ca95054629aa5eecc3f18a6315c1518bdc98a7484c97d4c3f987e28a2534ca691912264c152898c94d32a4c4cd82a314d130fe9098a0e97b709d41cf807f03022e5a5ecc63317352f5e19486c50da61b2c9a386cf036615fc03f8b8509f20b4c5cb818915452c567798b1523092f56845903d21de47c48018de324012f3e1b88abb065116563698101820216525e3c08517092f0e36f838e975346b42e691aa973f02e42204b9b8dbe52a2030c0b500c12e5e365826b069e2e1203ecc3f2821016e02d807c96bf2d7c5cb83f507b63b8a5cbcefd07ba47b2551c2131a492a7e8d9919707de3b2a253c4a7095212cc2578c64894f129c54f84a315452e162bf823e96d34a4c77991cb07ae478a5afcef323fa0f8c8f14b379de6472c1f791fc962b04f48014b038a265342580c01526312bae29a83c68b8b13742e248a18d9e525424e94732512017c6928214913b23c42ec831310dd0d36437817982f22274450834d112905e62ec88fd02f22432568c1832a012b2e0d9827695934d3c0a6499f8a2253422e2c4df0b89053e56e835917f501f636986cb0d8a053a03dc07d00f60652489cb03053226f2471c05907952206a4b8e6e905715fc11d47e583e640a412490188bf717ec121825b21ee43ac1f18e8e8acb02140ca414f8a7607920a6caeb029e05345308077053629f20a6c07715d6053c0a68a73052e29820a6c00715d61f940d185b327ba15940a684b882d706049d1414f82d601dc0a7829516022c8c0b5807716022bac94085d90d8a1f94a448301299e05ac5808b5a8ee300b40159353150505ae0b585d8829b06949c7837501d216cc2da85b70d961b3c0c5818f016a05341a946aba786419c122903482d705ac03b814f052a1f9457588e315c21b5c9ee84a10d8a52249c78d05034616cc2b28355060201dc00386cb06ea244c4cf85870d5620ac3b8888123e6062c1a94881836a0b141738ad3277a0b4c4408a82933f17ac29f8b149227186c56d48e382d601dc0a7829715ad05ae3f281a515d616cc2b285b700ee053c14a86c502d64e3c08f835511c62c9ca678c1f032e0e040878c1518522fcc26180b102ae04a492c48e3a7ba1b14a448d050b6e01dc14a8e3718321b142d488e31642533c5f448e38d22055c25f86d7032e0e0409486330fce3524607416b80ee053c14b8c0d00ee053c14b816b06ee189c724811f16be3f8a442c30d163d20c6a74891282d70da4606414f829e2bac5808acd029e2c045758bdf029e2c045758bd100ee0da45808aeb029e2f7436b8197021e186c4188bd8829f22143f2814f15d6001c5f08acf11ca238c541938f06aa068c2db86cf17a6065c47188e5021e2f6c0ab816b0e52)) (q (ReplayFast.packedGroup 6 0x195e3b786550cae455a3c3d22117f2488c1268f568ea314b428a855e842308443a8878692fb25c44be845512cd0d1e1a391b907be47321a3c3eb07a64792082c085068e04140af4c4b87a60fac1f291e498732cac237847b08da40325e9c043008a3e7a435cbd310d6453261bc24d0c512f4614e82b717a12f3e29b81de8eb315cc3ac8766920f241c5e74c358a6e518260acafb160e0c1c57c4c1395f628ec1898b0697f34884127922297ef461475c83f523192a260cf8a8894b30cb40fc4907a93229644834be396222ccc1528b408dff1bfc0dc430b86220c2c5b8420f840639ca0fdc50d22b107e60fd820f1cda395c0fc8e5e841f083c10281eb1cfd083e5f18eba83f707ec10781f70406409a0fdcbf7203a07ec82f4bf7840e07b485a4beb8a6e07825f3d15908fe3f0a5f1c1ef1ce92f865f08e451c9a11cc72a4be197c211fc23a8efa97c33b7c23b8ed68c4317e43104bdfa196093c8a84bd9808e48b25e7cbd91d462f3c72d4bd997b24bc480d4bd9840e07b48544bd79d46081472d4bd3a29a11dc23f9124979f081c0f78e72979b17dc3104bc99d4a2f1e72d824f1d012aee55d9123178e3a5a55dcabb178e0f4474c4abb95763a725e3c3dd07d244825e1d0a31d2607b481f4bb997720fcc1f28e9697733a741f6912296032c048a14bb7a28e093c86448e18a5a22de288855e916322c445b89450542236245bc2b7053a2382458c8b711520a944584bb397662ed674e914507de448a5d9cbb307ce0fd474b4bb39d460fa48944bb195a205ac074887b11c52e6e0288eec972b42cc82d81ed1d692e0e8bb8eb507de461a5bfcfed07d23942393c7271d0e3a341f38e8a8e4f4e741fa872696e72dcc7668ec107ce3b1a5b9cb5b07ea0fbc8ca4b5ba8e2466258fc28910552c0675083e9224d2b667d0813d20b92b5694489a9003e11a2569c2670d612b3e78f83d71e412676307899c959314240df4ac78a0e41e2562ce83049e397a55dc3d722612a8e880910307ae3a4a54ad39322552a46a4f825b1f160964a4f4a63a08e099c7a84a2f94c628ba538cea307da44a2536d04b219a093c8aa4a6ba18a093c8214a67a08a093c863480194ce200489483d12269299e891913107aa4512531d20d219e092c8264a2fa18644741279040943f503452a4a11a81a52bc52e40e7861a039a4ffd3bf08c927de2a285de93531b3c29a949515d52396370839291b703cc3a7486ba57e3efa400c3db07ce44823b7d10b229e194c8a9472787d2438a366c24d0d991c763488157097515f62be86a688c3145c2b144339322284219bc8e50576236a062c2c5066d01f615188f080b710cc0a685a3086611849de92cf029a0db403e81a700b6053403e8acb159210cc2db93bd259e0db40d380c50da64aec3138277178e2e14041801d004a00a40ca92c7091e04e202dc5a100b51186230871d14c20a8c539471d9592263c230c433029a26a49de92cf10020db4180886b08c217644fb85b70b521b5c56c8ad309861dbc393871c93ef1184570476f89664e2a230c4330b6e05344d4886b00fa17644fb8801259e0db41aa81a7277a168c18085b70b6a16cc3678acb1602016c5b9838101561dbc26189ff143e2f8c47480cb00ca4e6427c812717d61184225811b1c95287e2618129163e032c5fc49ff89861b5c0ce85a9021e2fe40aa869329620f3a3b7cbf717ce1dbc5bf49f790020c04967836d277a27da062c2d9004a03124fbc19d175e30545ff8bf3070202ac26184b326e121ae564843313524ef42ec886b1001016e2da855504ee2f1c02d8218935326a456489a515ae0a8c56149a9886627fc4d485d913ee16dc600844b023e189c7248c030c364022500cf6501a23ad24ffc5d913ee26a41518995174d27de4d48c0d05462eba4d4c5d9159226a44fb89e893fb168c56549f7932a27b24d4cac913e9074e02a81d2932326444d5836114011dbe3b7877b05d209f49b440c585b2007c062407d886601f42ed814c93230d6c1b389a8914351344508c4e913b067c0cb89aa8867227421989910bb222744ec83a1063a35245ad49d986020e824c8ccaf1139239646d82a317bd22861518bd0913b2b242ec8c5307420c744c783a110d70c045c1472f940e287415289dc8e4f2b4ca298ad4826f2284508405b8da6016c98481e480fb04dc1d0807c8b2b1cbc06c443394c20a9c53e434d81fa4842062c0c50b29027615289a280fb10cc367814d026e01f48c8855529d20d34393886b113a0272435c8e510d612cc4c882a314cd21ae2db814d10d62764439893f26ae24e24ecc6cf29d20272435c5b70d9e53a4435809c91cb1b3ca74814d11ca0272219ccaf069b04dc367807d232214fc5648c530aaa1c9c41885b70d9e53a40a68433069a027654194e9013a028c925499d821211a2418c5d913d20c4c4c74179a3a247a41eb8ef880fb2b2403e8179086620c44c8c99109662a424c8c4a1179a29aa418c2a3106212cc533483193ee29aa219c43309662aea219c99d095e287a0bcc433026e4b8c03e85551322176429f814d02f2022c051883114e510ce4c885d9026e10ca4d3c8e3093d10ce29f843313fd264656489e91592176409b853f1546261c4d3899080fb04dc29f8ac914d22f7403e89d9141a2a544ed49d993fa2762515c2a7158d236e62c82a71791) (ReplayFast.packedGroup 6 0x338620d841d197e341c6708e0f24d61e643a587151a5d344e26184bf18b532de1f48cb6995b32b4647922b023a127c07e85310c2213e2656c01900560472647c52f0c8613e2645cc5f0c363182643cd35195a32fc27f83b908460eec20a80310096321c1fa8ca51916323c13384db0e2932b61f38cad1a2534d61f38d12995b108469a4c8787ea321a2b9c0490775103626184bf00f215cc20643b9997e32b428a85190772386469ac3f519750ee628a91fd1a6a0ee420a8df1080a1ebc3d5874b0dee482c70584231bea339a905c4bf098217dc22b845f08ee03b408e8d0aa3fb0fd420a8c8f194a10143cd87ef2516108c643458d8ada101491b858c9c431b8c2f34e1d8c7e1a0a6fac715245a342a6edc265247532b66568cbe880f130c25f840688af12fc26085f708ad32b66568ddb07d20f9c65b4ddb995a374c689c3f5193932b66568d131a7736fc1ee8c9c9a2714446568dd71a46344c6e68d3b19fa11dc90187c30f7a1d2c3d48715080a37d466a4d3b995a344c6e685111bae348c27d8c9d006e376c66a8d3b00be35140f694390f3610146fac41d1b85376e01b85f7097e1304069826724e61d043a487bb0e0e117c00780929a7700dc2fb84fb008e34ec3a092110bee12fc26080ed01fa117c6c887c30f7a1db43d481c1059e1014120824f0662370c9778d589a77139427184bf09821e6c3dd840508be370c0768081005d344e6568d131b9e0fcc64e4d1389c2137469d4cad87d20f941e88d131966138426e8c8f194201144118cad1a7712341e68ced803e4bda411c4bf098211cc2fb8ced1045344e2888cba99db4be422b4405898612fc2b68404840b08149e6440780e6101a65fcced1bb60fa465f4ceda3fa344c2618cbf07ea00d470e8515077601246768d3b01a6108420a8e211bea099c85a5203897e130407a8458a3fb32fc1fa83e91c3a50546ed51f38bfa0b32112c25d066609f41124ccf8a1e333a3acc1ad0eb147c61c386410da947960e18292a32312cc92a4d5d833a018c6ae4e7d8b7239f2813c2b50dc2409a8c3c05f2321438e2a9854d09f1437e0c284449e8f0a5414b8b1c9e6f3cdc12c82431e8d3e4690a81e49d0f437c87183e31d0d198637585b90cc217ba481d1871f22240a8f1c9b700ca28fa8c8c53d0795461e7368e6307aa39928abc06900ce263a8a6c647093944d61a193aaa11316e492687638ec60a3a7c0c4e709be1582330c6612575274e28693f68cc316e437585ed0b320e843308f8122a6084c9c046618b721bac91283a10d02274c33093e707063e04109854f249a063c25c9083142e13e2841c90d143223e27c0d2cf0b721bac2f6922507421a041c1914d0ac2168c9a3834306e93dee1479239017e078a05dc01d0176078c9264a198c361762303c60b0c0e1b5250bc6430daa182c24f49d3874216e437583832272274c33b930e93a71bac98646618b721bac33085ee8ec702ec11e4661a26a4b3c1aa83a1060216e413d86eb0b8e0e2c29f92bb0bda109c94884a10d02161c210841b0b46490c8a989d30ec619848448f2b085a035450b47639f1a47448488ef904b2143c3b146618cc20f447bd49d3a3d2420c7c0866181aa09644ea866113a5285e50c8661142d1d8e01b8762a2a74bd429888e300be49323b1c1ff057f1d8c15f514f8a66078a8a6c28f2472015c109853322520c7c0f151358dd61bd42dc86eb226a17ba89cc6010bfe1b5289ac3a10a224aec6828681229244a492680c3017e4bd4210913907a244b2894c213165143de0cc8369011e05b287ac6e30de943be05893129b4f369c0ca483b8b62071441d50eb8a22156a873c63d0c7613e2869c1a1060a4e849c550b3834242ca867c355259d43360d080ad0dc216ac22692fca18f18c4255865ea187063c22250b59a72497469650b3a6660372472c2bb11c942a62db90a58dd217ba245c12b0956122a84dc6e7291142560ce93aca0bf022c164503d80ba0f32814c63f0939409e2d680ab18b12ce6024931094e3139c2778a70962713742709495217a29c6234801f079526d65388ea1229e0fbc89348a1936a2c4c4df82a316711cbe450872e94e329c41fb83eb1d2d15e62bc8412a0330f1c575900d8a721b527cbd3470ab532be7cb8144987f14cc10a4b0d995e30fa4dacb0d05760a944da4b0d961a0a9c4dc4fed975a0a4c2e18aea9fa323c415d8908968b2cec4e082bb16890ffe1ff94789f7f06843708789072127de36e89f6822301040df925f02213ec6289855b09d24c3a7d0c517288e169a7cbc2150a66156a453c4ed114d037e9a180de9ed313a44714f4589ba139c2d344378b5610da789c06713e901661e6805908853c0e0cc8369011e53ba77dc5770b4d3bb690b91169dc71b2c36085ec9daf1edc3af4e8f8dca132a73ec5591cf71b8c2f746ff8a1e11d407a94028233034412c86ff00d5044e08c8005022533fe60d8c0313da33fc6074e4d8a62157a71bc51109ce15dc95c855c8df306a40f680510df206e26f1c21302e135260ff8bca9a4b15b412d93ea98a714b4a314b2f875e314a556caad167a0d8459747879e521e1a61ac57f18692b1e2c38ac6913b067444e42e7861a0b9a5f8c5b117e131de321928e979714245e544d78c96135a632c53d21291eb607a87ac98b3113c9c248e18bc62382629c53509f1))) (q (q (ReplayFast.packedGroup 6 0x104204cc09902ea12fc2608c62813305d402a84bf0932031c1dc84b71a4602641c1843a877312642658183018e05d402a84bf1a4616dc1fd843d0772188a24cc175097e1264a558a1a8933015425b8626813312fc25b8c69153a128402a86130d7a05dc0be86b3189a330c18983f501310c1e18387c482eb01540ba864d0c4d115e08783c5290a0d54180839c881b0d9c1e2417582ea12fc2608c6d154212bc20694ab0e562882206c4bf02ea130455080550c261ae40bd81770d6619e45788c6f078a0d541b3845682eb015425f8175030a064c05c840d099612dc512844f18e210ee2db9139289610ec31143b98c7e015424d8469002e4d941dc443d8a2e10ee28985e6881b193402a840d0876146c20a941b078510ee206843b193a0f44650443b87d20f746df440d82ea19340c98055087a44e4311851b0a261032208c62700a90f16786933a82eb0f1424c805502ea104422184410b7616dc1d7843b088b146c1dd801909f110ee02a84b71606103669a840c882301540ba83c5082210ea1e2c5bf078a111221dc49902ea12dc02a8d35261e103665b8dd282eb126420684b700aa10ec0ba84c9227105d625f85b718e2113c0ba8a2488771acc0be8177097e1af402a86030942184c24f84c9227216dc21d8b0319d61504a428aa50a8a1054635454194f60c345f644c98c0618142f984bf0982134c6408c7b01ee117c6a087c318fa1db46cf449f80aa1814250849f097e29ea24fc4bf021e127c180830d24e22fb224fc0550c261af425f817d0d66197440e8725212a05d44d6440d8932490c22185b700aa1384629849f097e13244bb897b096e31c41fa85430a8210342f98ca50ada4de4202440d80aa1384629849f07ea103465d449f80aa180c30285f3093d103602a84e118a6132425f8c710c0618142f983e70a9210845a18d9100b61032264c0550c0618142f9849f0b960f9c2e983f5197610846c8840d881a12fc2608dc31b9a335407b845f0ed2101a206c4bf098213242128dc31b9a356407b845f0ed21032264d3b31b11127e25f84c11be2367470580f708be1ef43d48405081a101c70c8d672766339a24cc05509321b3c24f860329e6126a24fc6cf0b76015485e83b90a360eec00c8b2e89330154221844507f60f141dc84118762146c1dd8019093d0fee89c86030bfe064424d43b98772373c1f48cb287730fcc1f28c9c81f30c348c8405580aa12fc0bd817702fa130495d80f918aa31bc1dc8c6d1d1e06945508a2115e2318c257810f00ca0d9c416933a8773130425f80f918de32fc30d8c6281f3132402a8c87077232fc24c871f075e163464583c50f3a0fec2ad93db0b6e060c221849b081e104420a86c9191e03e400c8cac8b1b3a3c31f88ca8933126402a84c90936060c26586e90d8a3a3c0c78497077232fc39183c50886156c20a858c8933015426184bf0d861b3c26581850932110c62d449980aa132436184cb030612641d786470c7e190c1dc8cbf097e1c8c4b0849e8e3f4aec26184bf0e3e060c0c2849d20521b3c2228c5b188a317c54c8aef021e12c45a8471f9d1e132c36186c5093a430c391458d80aa321c2c644c98f3a015464383b9197e1324a5593dd034a1b1436386e5277e1c8c23492d109d210542ad858d9c260f946e944c98f3a01541dc84c3097e132426581870e3e163454c8a1318b612bc395c065196516362db858c8e3f1c7c02a84bf1a462664552872b095e32ca4ccc055257612fc260844f144e288450589ad133218fc25793d506021202395ca2300ca2a9238fc0550992132c0c3879d077232fc25f87230e3e113c2c685b70e5516361d98607088a110c2318469078a103c01584f889931e7402a8c87077232fc25f86c50d8e1b9426486e90e461c7c9df84450886113c23283c518ce156c2c6479d80aa32fc25f81851d1e132c374872301721c7c227872b98ce31c430d8c728e47130c25f8c8b18b51c7e50d8a250c36289a2c6ce13082a11e46e9449f881e13e207cc0f91b9a11fc68340f988e603e21fdce0b08e611dc3ce43c3887e1104367818f093d03e623b8cfc80ab015425f84c11841015607c8cbf0942015425b8d2f19164b4421f83bd091a30a46438cbf097e05ec0bb817d18ea2a9c5798a25021e113c0328c71028e1c7c391872b0f464cec0b483fb0d424b9c1da85a3078503e665f83b9190e015425b8d2f097e16342638c8b0b6e30a46388aa715e6113c0878a251a1602e407c4c29997e12fc30d8c289917130c25f8c8a8b1b130c25f94d1133e14b42e385b70b72158402d8d7b1b1214142c6861b18bd34be25f8c189a47286c2278c6699c316dc2214b5186261af40bb817d0d662d42661c4a1097e344c6348a9d189a0c4c66180652682286a635cde507a2374a60ec0b908891e766e993f51a15015626184bf0982015420e841b18ba13143ce8c6b089e5194510479d897e1304261925118b9115e1ce8c548787375c2398e0e80ab105422b841b1bae107466a8c1d190e374c1dc84c3098212dc2ad81450a3e14c429981e71b7e351402a83c30f3a348c3a58bca983b115c64384151ba60ee425b8ce10ac230742dc805b1ae930762628c1c99c314c469d4cc38d7a05dc0be86b324ad115e22b848d07a20fa46504457823e32fc285841d19c211cc22b86f70f2a49ac1db803f1985) (ReplayFast.packedGroup 6 0x46724c5c2b5189d232e15c82bb166520f690b8ba8826304c424d48358c7e126a3ebcbd1177e0a8462747ad8f5a0a7c14e8a068f5b2efc15a89dc8d6f0a4c9268529800e53b21bcc57b06f113be1369386839f13bc0e74525906a14a4292464b830a0a4a294c29f053a2832292c9df056a2f1202dc5b900b50f0613c807f04e90e9623887ac86f3366c11c808305250cce05b829285b702e467042cb82522f9212ac57b04de3842129c6e5096e52aa115c3550456095ca1b422b907a41341318f56845308a44d98069131508a603380651475089632592c2839f08c491341cb8aa6439a0e4c4e909c2156a0c6c60308d1037e0d08363011e037a07dc15506c205b204bc2bb13d901c6038825280eb09f412a407180ea34240388091070a0e0c2118d4d19c501d66988385070e4e946cc8071012201d42108423082a38546718ded0a1200f404b40759c2e0e1403880910706108470a86a117fe30341ac8ae080e333640c68d3100ea3664022850f01f638541c283891b6a072413181c10e921c1c0388d630af608fc0368d83012603546fd407184c607043a080eb247a01c4199822b19ae136470482cf0c0603b423441c99a6201d46cc8db501f638540c68517008a143c1c48ce32766358c199824b19ae5024704418d9c2e34c403a8d9901f6385426983850712073c0c68ce32766358c6188db5066608a20c6c385070606340e584731c1203fc03a8d99008a03ec70a83850712232c3a0923d044a358c2bd81c9047d089626982251b05072e0e580fb1c2a132461b8d62839f34c403a8d990a1e0ed41c283831a120b2423f80f3078206361b88db480eb506470484bd1c2e17dc23983b500ea01142878191070a064c0c3818d070e0e241c193a505b60b6468484ef01da00945f48c03047e4c146b18da7049a073a0e5cdb504c618a207dc385070e03ec70b81cb25d23662114cc931741072e69881cb1ac6141c022822901160ed416480fb1c2e093c66c8db506660b2a114c1cb1ac6338c698822904a733646da422984a648f43a092728397072c0228d30839733646da8389070a50fc6f680fb1c2e141c0e5822919c634c404bc07304d215b493986b70e921c1c04b836105974fc466b8e0884530e241c2943f1bda15b4269940f1a6209046c181e9142a17446fd41cb99b236d41c48385287e37b41da8d0920be141c671826900e6059404b87070e92070469840fb8a0e0e9426981ab19060e141bc83890fae11cc70494191b3217e4698804501f636d40e58d63287e325c6f68ce30ada01cc2e5927304ce1adc3a087490d3a1a7c3cd87df0e0e34b429585290a4a024c0568d92839734c402287d708fe34242398e0901fe50646cc85f90a0e0e9426981ab0ade093c0e08741247a03ac3ef81cb1c06003c64982288397134c0e58255142103ee69880450fae11cc70494191b3217e428383a509a606ac1c283890d42099437d87410e8a03ac3f880fb1bda51046b1856f06660b2c3ef81cb177528469088ce28faf1f5c6b18a1119c64b7c3cc874b24e634c2508d40f048218a469847d78fae34c2505c4e909c215824d6c6e90b4617b24ccc0b71c1a25ee37484270bd925de2fb80f51a29232e2868d5e905b0dfc0948738903b134c64681f31a311f2636d815719451f160d082bb015a4c6c70d479d8b6e17ba3b4c6eb07351d568c3934a8e573d1496d47258dd65222391cbcf247e17ba38fc4dd09d218aa37cc2370d7b020c2b246b983d607b4749420f841e428a165c5f906660b2a32ec6410d15172e28485ca8c3b50b459345ff81ee47ca2f9c0f709a247ca2abc5510aae13e222bc457143d172e01e82670c3916ee27684e50ab9150e27384df0ab515069a58c6509ad13361c486e90b721b5224fc64105f509c654185e8839f11dca0289d28123024413881cf070a0e0c1b8827487f7034404942c78a1216145e542719ae6134c0e78d2103d209040488dd507120e14a1f8dc10ada356c50a41cf81220e140e792ef281e10a20e7c0911baa35cc6ab849f04921332048cd73071209c4048940b1aae127c1228b48812309c46b983850712073c24f857b04de08fc6698d21007a009426981e9048206e43a087490e0e15046c787bf0121072600a811a81230e241c2849f287e370403983a90482134c0d58387070633ec0b280f301221bbc15181c915c5073e690824104e20e141c483fb1aae50fc2bd826f1b8208fc66983a900e6334c01e80251ae6134c0f485411b1e0b1c0dc81cf0e8200343a681cc8a830e141c382d8858f334c1c283891742134c01e82c70df2326a1fdc355070a0e2410f8273011601d46c78333174109c66b984d31b5a13246ab849f193601440f98541048209c46698c8507f634822a0ccdb1b5913361c48b48899309b4a05449f89a609f46ab44998dc617b222bc38b142110f633a932c887706b403886ee882314346e38bcc87f701c41fd84cf099a1d5411443fb837a04ec3a084d5247a08a209dc13b03790ee637585e882f71f4c3e44099950617ba02ac4c10d6605f40bb817b097e130c35c86bd00aa184c04c83fb0942317468984b71532317c57783b90626311422b8c60881b14c41e343fb80aa026435c84c3097e05ec0bb86b318b64aec622861318c22bbc2068a988773043c258948487334d44352417583460e6204cc0990dca)) (q (ReplayFast.packedGroup 6 0xeb41d7908325e521f630c861525d921a61bd838111f1218e431896b075e0ec41d9886919d60f0c48e895110ee04a444c89630d22176436b863100aa055c0cb88670892112c46e896711da217a434c863075e0ec4434895111e22e7c4b3844f10bd21a6224844b12ce217c25c93dc90cf0e0443e486389ea138c311886310ce21a41e88475005a006c1d7811d1ff121a643183af10ce13d4271862307660f448f5486790c600b400d83af076611cc23f83d1023a3fca431cbed09ea138c31185d9075a0ebc1d9886323aa46ec30d842d12b6252c4788869089e2612431c3ad09ea138c311898107620ebc97985d9112a218c22a8959129623c449c886690c70eb41d883af25e625544a588f110c624e6227897c912b0ebc1d883b309060f0c43ac93912b62254442887493032fb427a84e30c461764016801b075e0ec41d9861b08ee260422a89750786256c08e8bc497db13d42718623075a0ec45f69083238d2fb61d783b107662fb423983d123c12fb627a84e30c4600b400d83b1076647e423a811d1ffd122648485ab11e905ee244817b14812f7e46988e9038a22b25e8c4f109721dea597c6dd0a8a03e2318c5d9075e0ecc3184aef9eee2bbc7c2448988aa1222318c6310c662cba5e2c42d16912efe80484731fcd2eee23983d120112d261d683af1ff211cc7f24b43875e0ec41d98ffd200210b47f94aef88e63e32566c06510a9235e1be838111ad292e348890093330ae462c40d98e1603624b4c4c1097e25b24a5c3af07622e7a4a4c3131e65251637485ec92730ebc1d9891919d625523fdc3af07661fea43ec5b1192121e61f891be8eb309e413b836d047d13c627884a9094621da278c4f10eb221e443b475989421d6449c8879895e12843ac84ad10f913c64af84f509c613c427584af10f1237e15d82a70052237a4a1c6410d0d24fe1d084ba927b0abc0478ca2927312cc4b4491594962f7c824480f901e3d0412c90ca901f090c1268f528eb7143c3ad476d8a1617e42ff876d101e326217cc64105f123e601488dc91b346841ea91b2916b2e341e883e723d9165626084bf08bd05be0b781990b2922ce0d4803d00e64dda449c1a90a1215b49e781c08c9f143c32748738dce4b2242dcaef1599212601b85090b0a06f23e3c6e707351ed645a83bf11651dee1d78c508e7340940f487c683a714ac0e94731a02211d490440df855e037a35fc58717f112ee25d894a8d53128461c44bb912612ec0cb887289772d244a181570976252436b8731005223641c087b5097e1afc354873910921dec49f4849875e0ecc6758915025221ca3dac02911b20ebc1d885a90b6210fc49c477b825621ca354c02911b20ebc1d880ab0162216c5cf8938897700a446c83af076212ec4a28ba9127e24f44a186a9263e216c3ea87b5173e533449c46a982ae12fc0cc802911b202ac2d686d907020ebc1d883b3263e115441987d50fa61dec39b875d0f6a0d8424292cd1c3647841b48756897700a446c8381075a0ebc1d883b311e224e443984c30162065c424885b0976250c214893d02ae022c08781690e521f4437e931f02521aa2424c87311e224e4016801b075e0ecc9ee84b7127a04744a1893f021e0efc42448f1875e0ec45a1402980524aa447848ed8b722662014c0291115231e0528786895706740318df2805323c4428802916da21bc46388e909ea00b416f88a9075e0ecc675935b15e612ac03188ac8957066447a88ed11fa22b42ec84c3015a0df40aa812b062a12ac98a48c790de00a45b6885111522434476812906fe06640aa836111ea130c05686fd0e524cec47c40298cc200a400d80a509c613c41d683b10b4e10a23fdc85519d6218a3bdc7d90e662eea3acc63f28ad1cc61d783b30c6618c4354c91519d624fa25dc94b12861a444498157127a00b41d6801b0b0e168c21388c706d2023c87b87290e621f4441784bb0d52047423b84731e1d16261b081550d260df436c85ab089a02b426180fb26920e6439485890ef61ec43f1861726d21fec70d85270eb12eee99d8872975318fc25b945696a30d849f248a98b8622a25a4c691128522a61d783b10186111a426c8a9056a0a7442648a9908e0a8c4544b45875e0ec42db8446968716dc21f4b41818648d2597c91d19d6257a581c31f07352bce18f864105f6060c951427189ba13a42a6827095e318b49c84aef86ce351a566cd4f1a8d2a9e0d192a2868b0d1496a4aa58bda17bc29893008f671ecc5f84aa1a396480423f90028827402423a91fa810f021c2094a998b020d0c11f440988561022513ca27163928a60d28e8e944f2c8c1528b0a944b15d42bb86d494472c744db82a31615283651e82a71311192e325839e8b4b16945064a0f941e0ae415b8992941b302450689f094432c8415c89ec8b4b16944f482b91639169615b82bb136d16762d2859d09f1052e0a591de943f0adc5034a1da5d613e42bd9238943751d453e4a11942229224d0c5750af64cc221cc9a10871285689a83970da926be4d782a315991d4e65e87530ecd284e5f78a7d060a3022508c99b056a2a4a507c98914860aec524468b8d9e1b1434545d3941e174ca694a0fa39a17448ee4a0d856a2c8a4efcb4513be0ae415b8a0e93bf28a415a8c56931728744c58b4093bb3f7c4ee8fd908f23f8a4eec47b08fa) (q (ReplayFast.packedGroup 6 0x225c48d815b0db206649b7417b91a24f9c3678a9b036206cc95a817b108a227c4bc8589833216220bdca4102f6056c3ec888d0e664f822d7c85310ae219442e817b10c1149648b894f12a624a40bd895689e323ec278888d111e227c0bd889689e313c449884f5921e24b4499893706fe18e436c883289e313c42c38485124625e40bd8964890b242c0aa837d0332130c34986d916a220bc41287b702fe1f8c2428e1a89e306cc3c38acb119a2304464817b8c7205ea0a4c6cf029113ae57a906c891706cc24584bb09c73c74123902e8977090c12c8f38891706cc9da4489836609d41398587011653ba243c587159511be1df86ba88ab12345d64441869e0d2c2c08daa8863431c6f3848a885f1b3c3628682880711bc59586a90e610ebe5b483ad875e0eb41f283d31dc10ece00d86970d32438a1d7c3ad1da60f6476a43ad87c20fcc1f691b887470d8460642858a4a2282141cc1f06ce2b6a107c98b1196287c4de416f8dc233da0b6ca0f1421049e37090d281630c8c2ac8216803702c4278877b003605bc1d683af1dde1a0408eceaf005b00b475840b1823a02c400d83ad07ae0f748bb411d89e21dec0b78681075a0ebc77740dd84d644d2058c01b075a0ebc8ba83e922f901f6749910d07c6440a016c3d11d6900a65628ebc803721bc00d894b02de2ea408e830109ea00b416f85af05f2070c014830f115a23f447a81d511a602c403e8909054a4c9c76b90ee80fb05bc1d683af0ab23bba014c16f0c8213ac01484bb27a204ca011c6b9041d006e03e8127003612ec1878065108d006e278801b0ef605bc0b6867b00fa049c09e80dd00460c0401683ad075e4a840c1811b07862f7c7d483d71f5505b6093813d00fa0374011830102de00b41d6801b075e05b425d86e72542060c08d83c317be3ea47d583d51f5905b606e807d075a0ebc4268800824f037403e84e3075a13ac1d781270abe05b4458880082db008c180816f075a0ebc37392a103060f0c5ef8e791cee0f5473f412780fa0374011830102de1b8c09384bb2542060c1e18bdf1cae39cc0fe88ac824f01f406e8023060205bc1d783b3060a0c3c42688af1d3233ac1e187b5031e2d1206ec07d00520c3c456407d823a0c040b784f5005a01f4014830501ba0a0c56640dd80520ebc1d980dd0ff605b4675812682db00a4454816f123e2554320933d12e2237c866853f2969037601488a902de037442c89111256190499e844b077e1f1449a40dd8052067c1bd88a902de0a1448c8855015a112c1df816d0f8a037449282af0dc6156498385a311850a160b784f5005a0a0e0ea828480fb0e8c14188d3080613c43bd816f0cea0b8c08e864d09ea00b41d683b305be01f47488e9f1d2e1db4753440391a60a0c1d683af100201f608e816f09ea00b416f885115e601f21d8c7750e850e8e0328850852f0fbc874428585be0be2141c3a3023a235c0b783ad075e0c144888acd10aa2354201816d0f1e113c7778559124905b60cf816f0e162ea448f84c102561bf40ad8920824f05bc4548919024e39f4492412790aa11340b78ba9123e2b341df87c4823b0e8c18288e9085e0e8c187830105062144456894b086223d446985b1075e0ecc67588fd025620fc480896902de067c1bd8331121a047436d8a4b11160f0c1b3861902ae070c142411d9116049c4b4819f06f604740ab86fd0e6a1ca43e5829706ce05b499d885e852f13c44ba896b08aa0efc243416d833e0dec09381570dfa1ca40c7836702da022c706411d805a006c08e83b302de13c41d683af12da258c08783bf1fea3f947f98b491fe219d41f38ff6850b1bf439b873b10ce0a5c41287d30eba18d431b924f050a4b62141c42f07460c3c1808283076210ac0b78641075e0ecc675838b11fa22b499e89091fa21224370844d273e200c2ef853f296a05ba1d8c42f0746234c1d983af19d625a447e812b054624040cf890d0c32222a141c42f07460c3c1808615115a234c47a83af076633ac47e812b12d205bc1d8818f0786070c1518901033e0dec141875f02fe055c445428382de0eb41d782830b5a24242ac880087630ec41d784408c330dec0ab8cc48c2b22a447a442f885e16be1d1830511d110be1d1830f085e0c04456843183aa0852217c42f0156234a217c85111a602c44a588f48807235405580b110aa252c48c43c38c820bf21d1c301127d05be1e188a5074605bc43184f509c6188c01683ad003621fc08e810f177e2d0a1e1c16f0bb2186c0b7886309ea138c31183c3005a0eb400d83b323a247ec23a811d17750f0e1d791e887470ebc1d883b307460f0c5e843a382de218c27a84e30c4617641d9895b0c3647ec4ac845510e905be43185d90c6225ac36b8963097e1a44434816f12a222a44a588f111ba217c4b382a70b5a1514920416f90c60ec427a84e30c4605bc84191f682df225443185d912d61b5c4b1869110d212fc318884109ea138c31183a30806196430c8615085e22643f385ab0b5e16c421889670fbe21f446e88ed0f2200a442f83b726ba0d9c01c816e8fcf21a44b18691097e176436b86310fce1f8c3db878317e22374014894910ed10be43483b312c612fc31885d909e20ebc21783d5077e1f8c4af881319d6197c48e830d10ed196627883af23d210bc1ea8658912b0ec427a84e30c46) (ReplayFast.packedGroup 6 0xc04782907b17ad039e08784b101cd058643183ca801f17441404005801e001404941178dca12dc70e40f181e2058408b44aba4e600f4a09448989d213842af43998a561f7a1c0c4e10ab90dfe2cc85ec86fb084c39e435ba4d61e4407580f30bf250bc285926b00861e5418694488503096c0ff8848844714cc2af42218a1a1882021d26b00861c6a0e3cccd0eb503660ce80d8836f2064519835b146905ee2cc859f09f105461808725106d0526632934a823714b428a8ddd079503e61359246816304f44bb402781ea11d422d4021803206cc0d88027019a0084427829f016222f407c88e7038a427c80d824d014a3cb207cc1b50362089405888bd00420334427829f09ee06d401581b1036621b40318e911cb63a0473981b70442088c0e38da925ee3a7a058c90b109e00840da81b1016203e4473822506fa23ec2ec886d0dae122448340f980420334427829f0362071443680631ce502c64858021019a213c14f88ef034223fc0bd88888043242c4558021019a213c15182a7120a02c44774021909e046c01080f90b6e26b207cc0f90042046c12080cd0856121c1aa890511de068499a878b0f061e0495692cd090e0dc444483310eae4b6447f40f9804222ac06680ab090e0db40588735120a222447585ad0db206641bf4021915600840588905117a222436c858b1e0623fa058c11b036216dc058935f0a7e08542ec886d063a1b5c07c88e6804305242e3811b0856121c1aa80270032029401088c5110623340d086db07221ed4348878b0f0a4d843c0880b25b2493c14040218b6e121c1aa802109da0544278889112820664047815721ee1ca43e892d90802056c4a386d70732186c49d4151890e0dcc1aa81b50366068436d83910f0a202c1c0889f127a12ac0a8868f06a512ae35f86a6870306842438355101206cc35f414989ca13cc2d3814911790a066969237250d06b631f868682b71b94221843f030a132c25b83cc8237213c0ad811a82f7121c1aa87b502f620220adc44b11e5046e444884f023606b414088f31216130c0cc80cd015616b436c815b11d60dfe349815507424f2c18e886d0bb20dfc473415b819a1b6405582a70b5a171c1c0837d1156056c29f85df10061fe438892ad09561dd44384381915616ec0ad4281835a0dc424341ad9216213c066811b0b5a0a9c05585dd117a121c1b681ad11e5046e48280cd036223cc427811b035a0df405888e71156071414f80671ce506b606685b1098622240cc890b090e0d541c0837706e223bc120833105461b6c9ba88ff0f161e0c3c2869110121e043db92ad0fc6202c352850525b22fc414085270bea06b208dc90b09ee139431285d9109e22240158019023621b403288f70c36043c72a48678a2618aa432c5110b4d218e02e9260811302242c1823a90c33194006d243230d0006000800d0229117607a845c90bf13b4272856090bb3bfc8ec83e923fd0186030802e90b71b3c362868481b302b4095806508de0362389c19d00ca1c4c4fb4859809648b242bc5330362144c42ac66f24b644e4429c58109f114d629a900c8037006c50e459d80361672138c01b04e1214600d900a8397006c0e541cf8036073a2abc01b0aad111600d8444909b006c647409980360262423c01b21cd211600d8bfc9087006c8714841803638ba41fc01b258d02ce00d80b29077006c975483380364eea417c01b1505209600d9226903b006c914402f803600ba27cc01b09f1175e2eb9468900f201c1219362900f40d41238f228fb31f6490e48058ba2201a3fdc60b25ed1f9e12c825b1ef11f6612c825b1f251f4e2fc89d28f971b2c2f747c985763efa3e2c38b10b51ed61b387c88d7307a435c478f808a333a3bdc1a1204d1dd614f883a8b8301fc2e0476d8dce2c0a3afc60b08c51d76733881c8e771bac37a42058a06081239bc1a111c9163625b858c81bb01fc06e405580aa340a39ac0551afd1cce02a8dc88e63015465446fd80aa380235dc0551b291aa602a8da48d2b0154695465980aa337232bc0551c0918e602a8dea8c6f01546fc463580aa381a318c0551bc1186602a8dfc86ff0dfca5846158602195a2e7c197267517065cb94e28b5f09042e041ad835a4f622c4c6df20fd1496011901b207e07dc72d44f5976e411a245cf3504963c62244c53f1ab9121e0d984f5091206c42458427090e13d424481b30a4a40bc86e825b145d14960668489036609f4517448b89ea122c24444f592161224967836506d22242278c6911281122645e84f112161b6c27a88890336122447f44f586ce2222278d2cf11dd0df60da81b106f9121e850901f049e42e2242c3230f8d0df618f82f882f7022c243415b8362241a0a4c241004e06cc00c88c6825b02b485940cd91a24c949f381b1272206cc95a828d014e06143678a9b036a062c3658353031e1b142d484f70056008401380190996128423481490a4a16bc278808b014a109c120827506aa03344ae8973125e210c44d858912dd033646893e7036206cc95a828d0d9e2a6c0da818b0d960d4c2d480cd126213d444740cd8482130c46893e7036206cc95a828d014e1b3c54d85a906fa056c4518983124e25fc0cc8155089a121431c812d0d2a03342e7880482b70df426188d127ce1b3c54d81b303620a3405385a9256a1a4c0bd896112ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1aac9819089249a4e447978233031606140f4937b097614442f280c7236a13e429885790f8e26ec1578b308d57000412b82591ee238b41f483dd1ed63db420b800c8977000412283178b724292122c0310af609044328257048a10945b94245800249f41224249a33e3b1c1eb9194848b00c42bd824110ca0914212825716e50916018857b048221941228241259e0864a144245806215ec12c8257048209144328f72848b096412b8001048a3dac20b8f712486461c1ed8f6c848b096412b83ef1c5900c612b8243097500061208001062e09141248383271e4dec3758181006250dc35594e31b5601fc11b924724f2110400b82f105b91aae0188317111600c418b84ea80630914124937b030a220c18b82410bc600c404493b3270e110c00e92f50d5609747918e2507ba3c82355ce610f82419a018c31709c61aac2128889006239c2124c77904be092418b94371cde530421190768ef30c5c12494371cc251f4a334249862e09249d984250d56222401887788107121c0414779862e092421293b3111239c43554249848a220c18b824109c620cc3bc80e51389091644183170492144443b84e3084a222444a86ab006309140184895862e220c1248e610a2221dc271842528fa2222124c883062e000412094370492091412f903b1a6e2252124c317286e220c00082411a3e41b4124902f112b538c6d584e709be160495c855a911f14c46794883862e220c447825f1123426473783f5211d223e18b888d90fe41aa445c24504be40ea271c4e3048a097478b4883862e220c9d984250d5622241f3906b048a40e2444d063048a40c2441c31706a30d4443f825d1e460fd4712487fa0ce0fd47304351a0d609747934317862e095c12d8ecf04b23dd48d683e90846466a18bc257062e03949d9824306a10c5e12c825b0486095c120831721ba3dd46d58ecf09be21f68d683e90ae6466a18bd2cf062d21de1208d60862f0c5c1218257000209044e289d104261de425dc4bb06a33a14212835121ad1de62f193870af60de404280c6862f1de412d8257062e4ecc43ad1ad236e0fd476743178ef2096c1218257062e43723bcc25704b23dcc7b8825704b20fd4716417585da50aa000c175042a09043bc887f10ee000443a417582ea1de4120887d10fd21de3bc800104b621fc9d98ecf02ea220c10a8241276621da441c24110fb36ac26f807f0ee905d63bc887f276621f40ba821d0bd648ba43fc0e510fb09043bc800110fa087410a887f106650dc43ace6120ce0fa41ee906310ea419243fc2411066096c12c8f751d9e09044198877a35a0fa41ee919b234a21d6024805f02b920ce2998487270e15ec288801d010a08e427c92190d2e0d3a3e3cf6f1eda10b47b8415d9b5601fc273815d046d1de60008779205e0924123906d1e3a1094a3f47c187ba41923bcc0010486096c25d90dd084a435c74283e921b10d461f486aa862f436c21290d707ce1aaa041c83306a1000612e824504ae000478b825f207640d4212903100630fa472c4001848200c4000938701064ecc706403190fa00c418b85590439175e3e086890a2e211a18bc87d00620904000857b04724e1c042814d043a031e243854f0a2217948da84f8806300042bd93b304ba095c43a824119720e6c37385a70bae144428b8f270ca63caa000c877048208ac03f82371b56160427394e310ea095c12f887f01120e343e38883018e05d410a8e6f1112004c0188047009207947d2907705c604f418b87790e321c04035805300020fb48408475212e1154849488984be095c843822b071a09040ae80b503b2017c2239081211e10b46248c33061a2a3a0aec487005e07940ae82d10881220e120822b00fe097c12b8875185e3e94737813d131e0a6453047c78c1a220c3e38cb89107183412f82571a6e21d40ba821d0be2425c737814319d121de43a825704be21fc43b887c90ff0824737487d848227143b4948290eb21d412b824504be0974816906127663c6a07ec0fd005d21de58581751e8d21d682a824304b60964868917327663d7a438c9ed131e043c4d24227844e2daa437d04f1eb24562436cdd927c521a65488a63228d214e7a2855a82f7153c0bd484fa1361c940a248198d861b3c2f6480782be0652230c6050aae11823fcc29f056a2e8a3e8ca67226d1ede82c90b103d2440a3dac50d27991e8626d8bca8e071424943929b0379133e12c84ce8a3b096428e44cf8a3a133c38147858a12143480b451d81aa00f428e87828e07035403987030f0700f469c44ab84ce12aa3c0c2670ada0b1a3bac23b0eea3e021bfc5b306fd1dd69c3823b1056139c24c855e8eaf20fc2f644f5955213d239ed3590116201c823824d21910b7630482dc842308441c9471b853e0ad45e046bf99be1e82353c38507661b52255c07309551a9621690b48d1f0e0c37593468c4316dc45f45f5a1ea2ca21fdc03307f5125624a933e868f0d1c5c645df97622aea2eed251083e0b6a2ddc3210a4115962888e4c804f11fc020850d037e1bfc20887410dae1eec2188026821304243078d1a804f17dc01342f387060bd41798565142916c632092648abb02b42d589988a5b09b4a4044f785122e12279c38315e647c4304885289e313c42798143027e3e6a279ce5f028238ea278cad91cd513b628481ba8963) (ReplayFast.packedGroup 6 0x15c614b85eb01ca0a5c43a805d2766000412080b586ea068ca12809b013e05ac294935f01d20d4c3b880b5036a00ba19ac4bb02d614a41bb857104321bac0d183348a531b043e54397a84e536a14bc05d0a52520c43a8571052d0d06191821c852f01742949483043a14a402e824100020dd4a418875072a0e5c3e0829710ea0e0c02e800104323ca41a0834306691f06000824106ea09047a2800110ea0e5402e9483052e0e0c10c942b1f220d0415945fb811e2b72294c0e5052f0a5c02e88750a5215c4a4145b18dce16c214bc87503460e0c21182968ae30c7410e4529884614a21e6c863079914a602e85710a52520a2d7d21503b915c643a81a307060a5e14b805d048213ac5d8824309ce36ac3934529843250ac14b440b84b252821a8c2430e4d0a5e02e890306a2090c9d9829687731b2419f82fe866b14ec7c843078c660c1a179c88104b652da156c503022101762d7805d256a0ab453f9187101e1094159c33504b2091c3e0889707c63962156c05d0bf50a1e1208f450a523dea130c05703c5052e15982ab055a266a02ec8750ae20004120805d0296053443e414b95e60cec1ba405d90ea0a1c070857100ba052c43a805d0ae20e240008241243e492413083f70c5a3e3c9c8840b034e0a2e25b88630791052e120814d0772052c90f92490a9215141598065137d0a1e43a800101ba0a2c40888a50482053406d828727220bcc45442878516090400080dd114a0a1c179c049248d0a1e120800110ea20440a6828705e615c406d88a906a24e245d6833b24e1204637392a3063e20448f842f3872a0bca452c28b10ea000412080b703462a9c0a6829305e60e82145c8750ae22294145887d877216be02e887d0b5d22a643a83891dde1bb432248a5914a0904000887d081621d41c48293029a491c0098017034e4aec0ca84b7027122962b8805d048218b443e924700920d42130d21f04c24922451c3250d15098613083e3155e096c790426184b2098490f943b24911ade2468aea8ae30c5c2b8805d0b5d0ace4c482b3149115c643a8241016e1adc144935f048202dc35b80010c1a0e2443a81a3032a01747a28571074122862dc827b019a0e2437188470da9227e1828b2c913714ec0f1489993d640c244bcf21048e40ca19ac33504861f049608e24912b035406b8e250486389a448c577111f1a5c27c405d80ba223633088748c8f4dfc32384f8911727a44c78887860a279212bc257158121fe1a1836e8c930e2429a92b080c3018472981411dfd191629a83ca8927192432284f880bb21fc1d0887f25760174249887d110d124e43e824110fe0c8c0a69337014a005c00087e904320e5402e8389097216f44418287142a124c0ca834102bd2226313860f0fb1221e2de811f10ed220e55e888690ff21f4a6e47e78fce52f243ed2a910e917ee53f91870bf50d46481825b06a121de5aa8f0704c23e92339c6670ce61b5233fcf6504b2416a02ec241043a21d419192a900ba14642128d610cfd01760008875043a0c8c1ca839704320904000880f0c1a0e2414381950af605342d388770daa0174777487786864b4a407ca7f230e203a43ac001106709041bb480f9206090c14b47c786f20a3a3e0d039048e3c9a3bcc80f1e4a091c81b467f84823e8479b860f8c1e27b41598c1a8c1f286461682b313e918361a080851b3516f643882b3143515e6336867f0da9138e4718292849309242718ec307a23b02271c3dd07d2464a24ace2b1ec20f5c7b1405d80ba125225dc187032603a2220c0e903262ec21efc44123320f7c8c9444187a60fac8d14351a3de470476e83d51dcd0a5e7438351052e3a221a8c3d507ae3a3217bc8470d090ac67ea8ebd027e463a12fc07f088208da12bc0950c1a4b8a119c6410d090256a648a12806300c4158932080c3050c09e900e8063264c1598a92801b070c269860905ee289427c400180c2003400082570af200c49678a850432085404a825f1cc20fa41ee83f320c641942718515111d02562bc80311cde0fa41ee83f3258a420444784e280c315e40189406800300040069391046615e425d807f0062121c12080b726062b440b585bd05260d443658007029a20ec1a7860f012a22fc10a868120e626a40248060812b241c10c80951645095e2bc85eb046600c4000877904be398483383e907ba418c12b90648ef317ac737908f07d20f7483b908104af106412b400d8af2000411980310ef21f0412f8e6120ce0fa41ee9063001a41923e0ce6f211e0fa483b92c50ae51de62bc80311122097c44646ab8d921b043424579884e08ca275cf4309d6398c1fa907489d70f9c1f48e6c89c700c484b825f20d112ee018888b09d5006e24380b7003616e4997816b236a09521a8c4870b7a0a4c3658007069e0b5c41d425da86a0d8c1b28ab084670d44119825d006250dc0008f230af23c7c71284e307ba12ec79044e380620d44a1b851110ee138a2bcc0310466097479183e91c490d460188350846700c42719437048208cc1228e61006250dc000906707d20f7483190650977105c12bd24322a509162888d60846700c4835887f006308cc12d8257006209647ba8ecf048a466c28a887c848b0fa48d6423384ae00c412d8874801b106400640c782720652018c427000209142dc80310af6096412b84870482)) (q (ReplayFast.packedGroup 6 0x52c2ac809900fe08540ea941525c619fc24a825910b904e65ab88950e1d026604c8421000d01861098061046a1f1a04cc08500fe001c02e80010482026409c823d8af621fc1c485e50a2222849a393008133021403f805d013204e653f9153052d026602e854f010a0e2400385110536008400082410af613e409c805d0536008400380850a9e14442bd84f90bca0e242f186072272100c04c414b8712178c2f2851122a6030c9c485711fd903e65f083e917c20f748e18fe508ee46ea042c007010a108403f8243000d021614d8241138a0174532855913c212cc07c80070042000404281398ab2178c2f288530271021614d8241138a0174042800682734dfc25c40f980fe001c02e82410ef2178c2bd93871726022400a801d08864bd46c683ae812b001c02e829b010b00840bd407f884e001a030c18f0b2e0a4a018c085294d001e018829b00420174000824100c201fc04a82a901f23ca409c866b063e001c1c48a15002a0074012914f10a104e61d0809481f30254330807e817708f484485330175025603f806100620a6c010805d00020904a1480950b7204e42a9854d0dc6492407c8f8f0cd20dba07cc29b006201a403284af137901fe030803100fe0a64018829b048201744e2924901f23e3c34083a081f300c414d8069095e244a03fc29b04ae0aac14a898c80c300c414d805d04820aa415780610d021fa403f8915110603e418f82f3027e052c98b92b5017e453a07cc03105520abc120829b21ea50a203fc00105360174340838901ba4ae42dc92bb1509018615783890552090402e80310536000412d86e7254203e40a5807f185e018437c866901ba001c36a407f80620a6c000805d05520abc12d86e7254203e40a581850712007403f8b3f0df20a441a68af280c300c414d800100ba0aa4157825b0dce4a8407c814b048230bc03040f9830a1b9c01085530a9a16e498b924d09e603e4009914e84b70abc1c482a904820174018829b000250a404a85b9266e30bc030825b0df10abe154824100ba00c414d8001138a0abc33586810fd20c7c4088883247e0bcc48a83b9027e095a157c031053609041d089c48553017401887c102890a6614d803104820534a3d88210271095e14d8a3d0532262209cc29b006209040a689452851025604a82af0556290a04ac29b13260aa44c4403185fe1f9414d803106465372018c3a102720254560805d05fe15443f2829b0062095c25b83c72492102c09e941510ed095e17f805d027219a404a83970536170c615825682730e8404a8f8f15821f9414d80310286492204ac3a1072e0904000805d05fe0a6c1c4821503aa1f94018860f0562025409c460f84820a6c3f480608b7b355421442ff85fe1f9414d888885ff0bfc376805d072e0e240008241029a0e84109828f01ba4cdc14d87e5185e3e5c28985bd0c1e2c2211ac23506510bfe3f2829b29b908d611a833b09260bfa1cbc7e505360e5a021c47f0085217e6638e5e90bb397c1f4905690a715542a786c906dd169e2d382148fcb01742ac87c1848205344a247758dca47c214dc29b01c90ee60ff87e485370904000805d05361dd43e083b910ea214c00383892662037495c4853829a4cdc05b8389029a0cac149933105ea2852427c73b065d20461c1807f10211f0614d83b9245e1dd402e94cb0f8120fe28883409023538c50a47c180ba0ee414d8144877320441dc8241000201743ba84250d0219ac2f185e50bba0dd435388a7075d0ee602e88110eea0a6c00082410f82026e195809f01360dd4288930110be2ca4347881d07711f063e087749023090402e8775102220843e5814c90231dd414d832f0eea01743e5c68127b91f0614d832e8eeb017443a829b109d001e00388be8ad736ac26f87748537047c072824110ea4f4402e87c10dfe1f04120887527a2053402e877104260ccc14d87cb11050a6e50d829b174e15ac53047e78a16143c563909c8f97150c6d547c1848221d49e88793829a25ea3b8c3a110e9102e20592488b4f14cc7c8436f8b4e0dba37fc51110a513c609e86fe8563037403f8b1f0be1096e06e85f080c313c412d806105611c9e14482148df30bcc09c813d11051a6636786c50d0d1a5e34b86990aad1a16298914c8b4f0e1436a9279111d06463688191093915c6448937e8a5b21742968edd07ca3bda296c3ed07e6473a275c4eb1d5e13be1f28eb489d70fb41f99176891f45e48c283e91d71102e3f383d708161f9c1eb8acf04b63dfa14bc2970f960f4439e4247a50a1be2121c2412816123c12182470f25123e68b825919910d463b880b2868328942d342b38b021f0214bc8970486096479e41398272435412190608273096ca37409998060abc4f6405d852e17ac1a0857100ba04e428b8297048227143758021013213a4210829700ba15c41208341138a1bac2f785b700023bbc27583cb048600742778726827301742b882410682271443e85b1052e1bac1c180210002167c2cc88470d0a1a0c1ca813906a20acc24785b7096e2baa247c3410ae201741208811052d0d46212835109d504e630693870a5a2e4c3e0801d004a065436a8139091e20fa43ec3410482053414b805d0ae220469af89c4901f49c45d64341852e21d412083408f97226412182591e751f061a1823886831bac2f783410299) (ReplayFast.packedGroup 6 0x534852440383ce02ec0a881f9000e0bcc0f3832d170e152488640bb8dc60f3405d87cb291102ee0f383cd01764c0c0fc800714aa2d3c5b88309038a006c9ee86811ce90f6e1e890ae879b1b8c1dc41f983ce0e2c1e6832d000e4f7447686e909421c8c0fc853f07b60a7458b8b5915662d2c0cd89f887b7079c0038397079a0e2c19688ed0dd21c8c5e143cd8dc6001c1cb838b03ce02ec98193dd09420ee43408bc3053a2c5c5598a4f09022d4a1dcc0070bd617bc03b8421176502ee37181b10e464cbc2dc90f513424c3491282ab01750e5e187830314a50d861b08b7c86bb0d745c8436f8dbe1b6c5ce435f877e3b821aecb8714ba2afc2408b9c86af12849ee43518c0a20ba1a7c3dd20dd0c2e1858b8706062de2188c311170e0c3c52e4311862251721a6cafb14760c1457c41498386077c041c4d30a7501fe29a83cc80bb0ea4449401ba9462952006c1490449001e072807f0002109455d807f01ca001c006801b276601740b5938f0a62020c042401b8bca144498185330035017600380011d2a039403f842500ba444a169c2d306490d1e1a49366866b2b5c1b28ae0816b2cf41848c3c800f001c120883326be4aa407294e301690c5625893c885ff44e431142f38dd60b6e195948885af0d1c16b88b5237a0f6c8eb42d798960f6443c42b3942e453427c42b18bb20c541888a72800f01fc00082410a2217942f1800701ca10942cc85dd06ea0aac4538aba8557211c353409ba262448c1e99142800f01fc41980e50bca522412080070135096e8108e9683b30f941ec912080ff01fc2f540c7806e2732058cb8301620fd41f4917a81633abc1f38eba80ff000412080e503b2154c87a807f0162096c2db94e32512413427a801304b20eec1f480c6816301fc0ec90f504820394000825b29c6411427a83dd1cb5020601a80b080ff03940008081055601fc20c8ea507d244aa12dc49903b101fe12081d921ea0ac416d807f25ea004c15580810aa6000475283e90776096a03fd2f5003a1b8c415807e856302041558001055f44dc1ee8ea48557020400091468103076487a80e5000e0aac04086e324a20aca040c1d921ea0ac40728081055d0ac615581d921ea039400382db05620ace97a801d0026093c2a98241000215ac74083bb07d24312158c1d925ea007487a80e5055f001c120856b09e90aae12781d90dc6090407280010bda43d4a7187d11d020f7427a41d9800e076400084f504b20f741f487d125fe096e000825a83b3001c7c0824101ca36ac39d9303165214541bb800103b20aac1f491132086099489542ab8002396c75282651d29076600093948367377497a407f8366153403f83c70c7e1a9a042c08503b22b941af8aec85530e1c27c84930c1204ca14dce2b1cbe099c75e4299a1fe40fc132910e852f00046658d8704ce346214ad187078e4a7c9e942918eaa0892143c3ef1d49096e063912a84b300045e4425780021f4454a80c707ae2f1a121d27125c508de00e92f483b30d5c1b28ae682bb06dc51c408586c60da41ae8c4080ff08e411b84e716ed01761f49116800f00040038559043a0864190805d2656200202ece7d2855001e003800d8bd602140724007800e0394212854f097600040d285de800f09040068213260601740008a2f000e0392013ce5b07d2410a006c0e500ba121c10e82150aaa153c01384250bca178c00d8ad102ba00342cc807e82bb0004a158aba804f08742a78555042a039402e81e700020904517802703b207540ae808900920b6c8c38aba804f00041218a2f1dc614fc013841905b6461c12b8e5b208a0f74823425780020994128cea50497451c1ee9136804f05ac9c7800104822aec1de918728560b6c9c4858318760d3ca3982d70c0a4b8c2ec9211222240fc8808fb5004e4422121d1171d2a090c1f491128487106416d918707ba4452115c0011aa2092c68c41fb800207ec115826304a240aa115c00109150256120940b012907ee00093b483cb000487f8f4904c640fa09cc001045641047a582672239017602e932f04820cd407280010a9e12ec09c84251066068c2ef413982d61554072805d04823b8c04f837506ee0d4c0d18821036a0d4407440c7800229aa04cd12707a244ca04ac0011aa24edc6654085884a00045d9405d81ca109c02e407f85f6031c36186cf2449017602e930300fe084c2f5407f84821c941bb40618a1207ea02ec0e50482001ea7189448003090402e829b000e00040309483150a1cac03f8771063e0a1a03fc00104820174122800680c3000402e8007048221d49e586fe8003025409c800100c20e5402e808500fe001c2f185e503ca1a04552809883cb01740f28006846b1824421409580c20e0c003805d0bc61794288829b0042000412085590a9e08d404a823d897215c41ba423580ba04e4003800100c20e540f2c5e50995052ea4a818f088504e61d08060818f124c17d4085911a001c2bd824100021834030838300ba144414d8021270e2e4c159801d004a49a43478493109a07940428395018d021614d821519bd01860038001010a01fc02e824100c208f453f91530133108414b4061810a01fc02e829b0ab2018495a873d0426075409c406180ba15640038001010a178c288829b00420904030824100ba0a6c0108007010a153c288857b09f2))) (q (q (ReplayFast.packedGroup 6 0x1ba492888190a821a3458984a68a83079429cd4ff13590dbe34284f9109a0dba0e0c5090b0a07021a8c515165109c62a9801b004209c437190f5103217b491f813306a21a1a188ca43054628f2181c4d710320ebc17e85312079028e0fe82091cd10136051804c855315b442441b786064fba02cc059081905760db815d152e0d6454641e5855214e40f284210cb90aa629c81e50c4621920f2c5390036008418885d70622006c01086e90a720794288854d11c20e847478229030a061c40e9239138a3a4c1a6867f05510c461d085410036079418882291d2601dc85245418dd2006c29c81e50a222ca41d084cb062208a40c287531d2514e629c85410d161b942f483150742079439245418a720c540f28b0707420c4451d84b30a8119761d081e50fb21b9432e834d295620423ecc3a103ca0c443ec8315147612cc583430b86163052328c547173114e60f283a10a721454328855f0a6607140a28725960a28a4a1489b30452113c74e46518dd217b40f2801b04520e8403b87251d2514e629c8145074228a4a1484b08a731ba42f6807709610d5e8878e93220e440c81f8f49220a4b9401b86a4848b3ad409f8fce83cb0d5c21081e4802338a40088e9e83cb00044da81e506ae109c47083a114523a3c01081870a722074122453986ee07ea1d8c31b076206fa1abc3a10a72108c1bb8138816b02d432883568a73000425841e583ca0e841bb4299a30e14e20f2c299084e0e740f24299873a0ac414c45d78b32175a40ec57b0dc6154c2a681cb10aa1a1a408c22928523a4a292d0471d3a080c88341c58a4a071401194c4900f4b945009106900b14548ed453989ae0f1c94f853905f91f9659b87e51dfa0f9c76c47e587ea0fa48eb47d99d724a5c8c647d7a7ea10a23e8c51504451f2e099923e8f833a9472d82671c511ede2bf858124b515f60ab857c86071edc539830314dd1ede187830917c91e4e90a93448f1f19bc89c88668a831e3c75c41358a82077463281df026a45323c7c229160e006c9cd814523191e36000910a8ef3145472640b7816e2e4a080c10105bd0a66000829883cb0ac40f2443f908210fa3b8c28318051dbe23f909085df07bc0dd419585de0cf40ca475980362d1c03b83328c1f183c2ec475580022bda3a9d429249a271232ec6e50cb91cf619783250dca190434142a18542289a395c2770d7209e2392cb6114a20c3c57b472387060e541b688068d8328645b742b790e20ae450d42a18d820adc1508ba28e1f2834524462b8c0a18aa044c08906da50fa37cc4170eb11b7e5108c1a8d83302414e8baa85630ac451f8b1d06270c4c2ec46b9845a0dc21b1c36906c63032353c6a7164626dc1538b0a8d4f1a9c14f82b917551a9e4f882a113ad19fe1c3864114490ace99c82b28ca30c3c1818a868c8f2bc49dc435786ae02d21adc47f06b50e5e53f92ef16810d361cb834c8c47139c26f855e872f0e5c5b8830914a918563eb8be28bbb1b24360868289373e3c24d847d0bb91346268942e870313a41c0460f8c2a1dbc88686512221183641d8292801b498c4ce800c825b1b6c09646098dc61a9a2eec7d910dd162600087d081cf065c073408188ee020206cc44b01b115d60008804823307fc08c417b800229b2003c00702f503c601d80f0839f137c0e74571800228ba161c55110490af600082bc8583000416141eb80020b0204dc1eb013515ae000878e800f001c0104551a64a0082041c1c301050f160cb83c48a930ea4459453b88ee25da15fc001057d046601b81188a6b141c3a942c784ce0b1a279c5751c6d12c65dc8b0080ef000403b449b80023e647e182671e110c461888c12892b09ac2144493974e0a7c4f644578f5a115c599448ba35e465423f8fdc88af26f41518b10881745dc7e7847f2311100e0ff8ef287b70beca74881c879b3ad40ff905a874709dc19d8278846b1b8c0da85e304690e4ea74884486df181c24d435da2da45c41e8916e83e334e49c1928683d7134c0f581f11a31026e04d84d2816b02d454b4357913e2932179c3a317e907e6a158218800f001c05089fc83b31f14556401ba69e001e0fc8725000e006c0ec835727ba069437484b9164a0b6c179845706ba0dbc52a8b8915722e044428b7086df001c374801b06ae07e439281d927ba12e40d28b2505b60bcc22b835d0a7e0dbc1e6819f07b6162440f80e50f1a25ec03b839287b72dec55b899516e90f3652f8a53145a0c1c52b42f3a4e2267467542dba6aa4bd200dc01b079a1564179401b8036001c16d855915ed0b6e0fc821705b50ee632386d484e31b8c138432d8386134c0b5921485e7069447686e9261614cc1dc41f983b20b6c2a7800703f20e1c18e81a501ca108c5d8837728b609220fcc1d905b615642a7832901ca108c0728383034607e216dc01b000e2bda0fcc7930bbd076637483b8838b008c81f8e5f03e640720a8c5b9179d008e01186b903fe07f473a409b9ade07a468e40998136076404c401b80360e1c00381510b6a01dc0d280e50846177a0a8c97b01c905368208629222502ee88b90d9234e42dc83391af17aa3f7200dc1e7000e07e405d81510806006c0a688ed0dd225145528421247e0b6c0f38b71065a2d3c0e28b9507b61eda00dc0bb03ce0bcc0f380bb02a207e4003832d00363a4a201c0bb0806) (ReplayFast.packedGroup 6 0x2ee17a884481670a1c895409f823e05d404f86811451027e0ba809f01ca028400d86fe813f03940ba8257013e4e3410981a5259e03a4953816b065202cc967880d034a03a495393410036150c16d8b930492006c406841906ca02ea12bc6c927a24d3c0ba801b0dfe0394364831d269e05d49e881a30036150c0b58ad124f64aa443d8b9305b6108c12b80e78bb2039c36b8b6e854b231415287e48d934d3c1bb417582ea03921b2cb6b08922d8a0bac21906ca4af40ba94fc86cb006c43c8365063a028440682e303ce52e411390f91d2a3edc88f86c920810d9643c80a108460d949e8887d901a2dca43cc0a106ee4aa40fc94fc90ef0f8c7be487587c644c206ec6cb01ba4cc2437c5cd03d520ee41d8fb890bb000400d8f00870319d41c0930e8a7314e44a642278002089a42ac50915a62f2a429c6c3295520f641e8eec90a3445488983d32231213696b81d690930fa48af4651971e11245c545a78b4e087212fc651221902ce24385710166097c1688d3c8fcf1f9c83c402f8362017c01745c58b8a22fa423c2691cc1211661a86d490830f5c7f8483b9f820fbc71f4833a06a408c13e9046901b0b74a2d4651a8664e6c32840e38706038c07085ae8ff3203438c8dbc8c1b1fe4306425b84b6408473181e91ced14968918525228520ae00088ba845708ac6b84363a5760dda19ac1d527210b761b1833485b30b6416e472180021c82324c64905252096936886a85ff145c17f481d930e28d2292c47b1f7904de39781370c362f721e6c5250147028c1e648118b46075a3fcc7f9144518364db89e9053a275a2a8c201041a38ea0aec15d29650bbe28182ee852f154430640d98952036208ec6e50239073e04a8296836b15440e740fd836a03f23f2c0210036233a2efc4bb0bbd1f860cc93228fb309b46b04461836a1182389c44f0e25039e2ec8b6f14a22ad45b28b5d1432039a3e3c001248a2daa0a1c1410286392a1c9c00129e909c60ea84d683b709c48c440db81b6076c367839285ef1b0c17b47c59d7e3abc2398eb68f1f51b4604443388662644501835913611d7e15d8a2a83bb18b45a081dc8e4b10840eb46d1a31643ea364c03511b5175e2eb86b78076010479145d79f3e00f478844359d3a44c41f1914487bf0f7c46c919686cb4b3c19442d9870a0b620ebd34f03ad0cde01b806a851f0a34a1541d7866e075c55d84b10a621a0487541d7866e10d40eb826d051e1a0419183af051a2c32147c3370a22075c2ad8531075e0d94147836d0bad0a3e19b81d704da0a3c5864699965e2fa230eca7d131e0a9c53044a38426088a147c511133e44a4147433783ae09b4777828d17661a9c0eb826d1dde0a345d981f91619075e18081d7086a084c30e86810cee0c8c258842704e62c34116939105e6128c19b461d83ae14442ad853115764b3c58681d70a22156c21a92cf0a6209244cf8213051e08b417945d78ab6131496a8f9686cb02441b283d107d2327a21ac43502890d960488ddf194d0cde29f8cfe83af4b3c0eb8b0d176504de19b8136851b29fc14641d7a59e3bbc1b483650b3e12dc96781d686cb0d942cfcfed017e030c1e444dd9fce40141f78e4a851b0a348c384dd287914e60f981e91cd107e618e81f88947047c4ee40979836025c60142c3891a11aa146ca7f230e0b0c7b4828c840f479c8239145040e3a721b4c7e506d2128c1f583f71da9128e1b491cd07da3bd2223c383070a0bca21ac6810aca0eba0eecc6503ba2f3c02b844685e71f141798d468773128c2578a7880ff1d7c03f89fe86d30fcc1f283f11db50d9625b832e869f41c485d81ed1da90a0e6018adb183e30640cd828310110c2601f8f2285ef1b2436786d107710aae30e85d880ff062c0c9807e84e345dc239918284bb4a0c2c942478b264a6c276415d82ba0d3c731415d87a20fa4732412f9726091a05ac12f0b4602d208ec63f086902d61d0837704e204bc2cf801b00420474374859905ee02d46cb82f8816b04741d0815d04360d3405a8b7306ca0da412e8a3506122b8a138c11d04360d5c0ae415f98ee05841e5801d02bd07669378f6682bb0474058412f8bd6047610a81d9023a05741d085e3003600842cc81cb025d05761ab811d83b204741d085110bc61ba400d80210b46166415587c706e627140ae411d83b21ba42f18aa50036168c551800104520472097c559036e0e1c17c83c3025e175a0ecc1c50a7215642a68271087a43d41d0801b14460762343c5bd04ed14e61d0821504e21a1c0e283a10dd21bd400d8a230a711a3603b85ec8d0f20dc26b84b88cbb0f4472345d78dc6006c01086091cb907662ac82710dc617b49288abb25121adc091886b038a2c820aed0ff1d260764034815c8b0b15b4140454187a23ba20e0c56f038114e68808e9307d2441a275c56f0fc100e601c80451cbd0d5e1d082b084e309c42f5413185c2505c098430385f206da138c30304e20d5a188c31113110d5e18181e506ae1a644d6435786ae0c0c2a9801b004213ac1c382f90c0a20bc3c744eb874206da1abc3030a9a154c0f284eb0776004c1ab92b703c10d5e27583030aa60eec00984230dd2006c0f282410742071413b92b724a24bd46aa8a2306ad13ae275848e8607079418185150a710c0e0f292b7060631941d743038742150418188368a83)) (q (ReplayFast.packedGroup 6 0x14fc1c486d30d8e0e0c2f48b0c8437001c29f84d303860e241c1809b043221ec40882768137001c29f84d303860e241c1821b016a4aac142407589a6070c1c4838310f6039c4e8400799b2001c03a809b1aca08ac6728389070a50fc6f7875d1a66374428e8dfe8137026c1158389070a50fc2238daf19a202443ae8d1f0a1e14746d8409b813609cc115c08b1141026e25d838909a6070c1c1887b0da61b1c17389d080eb001c66c8091070a0e246b88d51287e35e403a9367281e08e46c38ccb0ace141c134838507061d7468c828710aa0d9c1b04075823e01d4408836f059101d6120807509ba0b2203ac389070a50fc6bc80910592346404d850f050d001e08f8075043e336426981c3070a0e241c182c90456022c1398ab509ba09f443d8b4d169e0d646db8db92556001c4e84075823e161c10f8cd9012209d41648571156a01d426ec4dd19e901d6269838507120e0c13e8075169e2d3491e83590e8215ac68f48a5a50e349a450c11f059121fe70f94e11a191f2e29987ca90f3123465848479eae034c8a3484181a2035c7c5482d80a614ac0f98caa90571054762481f80023a523fec82d103e17523c2ce7b0d0201623accbb30aca2aea26ec1651ae106ce26e8b7f09ba0fd40d9465d8cba0fa4420465d8cba392a1ccc3a70731025604a8f9f006a39a23a9c6d50912188c34d47219c4a211c73746258cea1892366c20328050e963a387f70e9201042fb83a5092d15ee953930a835f0eac0d744d98a0e4a1a264c7590ea50b66374925085671b3c16c415f89d2057a0fcc1f9043906460c882b287472a94183c5ef05cf039c2f642cf832e06640cd8992824b04941734209a57a082211dd047038e448a106c879164d08269d980e4825f15ec13684c9025d07de29880e7105506ce72883e71c89025601b80411c9501b6036908d0a0241c2036c5030a1e4732001c00320110016133864e8007000c3908fee80073954804820d082a40247ff80050a2a01b47fc81b3085602547eb80031f8a3e9c59c84cf1e2901b61ee8e548007001472a85150006079c0fb806c812b001472a851500061a042ad853107ba3fe2036c2231f5d00161838e54800739547e282091e2a03440198001012a405c2e38fa703fe1e146a487410e921d1407587070eca07ac13d82810d9a001404984d90ace3ecc036823f04760cc41d182cf000508361f9901084133e9c72a8fc503fe000404a8785006e06f43a287f1202e171c10492871ffd08263fe84191fdd02567e2809503ce39540f9820d04123ebc80a8fd710ef14cc415c87f00b1025604a8f15084a1ff47f740958b46395404a8307860e405204ac08b003602547e29009000203544d947fda0121c861f48e54860f0fd480442fb896e40a2141ce3510ee3e2211ec42f1cf5039e2138095823e001e00385a300b2108425085590a9e14442f185e50b0e006c01080950c0e44e4073800110d608f4967828281cf178c00385e50b4610842ac82fb06ee4ef407342fba272181c96785d9101a1ff48d88b64812b0e0c1c48387070a0244164809506e62ad417d83e9192a1c8441580d513aa272418389ca85f734040b28db0845700041154261831e0bec13041af835e514244fcae90ebe26aa44cc9fb09a5225e306801b144d22562578480907314447a288390ab520fe36986c50d9e178c41f443796c6271c5ae8b6b086e2d9a449c4210bd520e633d8669107d1b0e8b891ab0ca646ba29dc13f0a750bc657f8aaa85b31b0c17882d88e171b9c18f89428c87309c41c44978bee372a1b7c08b04f1052e2278ef480b3052c1b7854f0bc6106c2108059075d052e1b7870b0bca178c288801b0042001c2cc841b0c0e190c0a5849691230f74750436f88420dbc1d741cb8bca144400d802124d24d1c0e58560911f0f641f98e988e1717940c384ca86df006c2d1836f07060e2403889c5192a0fcc6be436f8a6214442b081e50cd619dc2f285e30036008495c8a250e16182c20d814b8a6201640a5836e8f4344f428487a0911b146c2b9488984261f42278c20309e1221628994629107059455a488185c60c62218c5f701ea1c5c3fb8bcd022a187c36b813d086121260a28b29016906fe2868037040606fa339c5171df653b43398fa080074594001916907ea3aaa001ceab22ca2124a0a8eab22ca212400190ad20a607b47e39165082a458c21184211eba45ac06982670f061c1c3a493e280d709bc14640039d56000c4409168800743f40358f5d00063aaa035c06b0846457a035c06b1d5522061fa916480d70fa48b2400380060344000898f269e2942001c06b22d6034482981ff0002000c210915e90ff1a049804003a0a6143c3278003021e2202035c0d120a607fc00080371a921d243a287010e0e1d94049800b00d6220c8ad821310fe09ec0f585c71bc61f448b383ed22bd220e09e8881823e3f1a43fcc6522c20f748b2487b8eb2271243ccaab06ce2c7235fc879108a006c35f48798cc221164e794ea8fcb19d49874287807a508414347138cf2158a385c8430bb9183e344860e8a7314e495246ff82ae4c721c7c78b071d1b260e19390867f0cfc1ba45ad815616b415387128a87037407142998532531a237c0ad259611bc38544f389e62192181c30305610bd623f81c6850f00f40de425780ee2eca0bacbe72255) (q (ReplayFast.packedGroup 6 0x19640e8847524061ef437b87a90f2a4b7c2bc865685d301642f285e30cea0bfa0e8c733082a19641fd863882fb17f407b859481ff03fc31a865902fa074431b82e90e6611fc5ec805485d303fc211865883a311cc0e8417d81fe19640be81d188461cca0bec6350ad6195c28280ff0cb21a5402283b70f221e6c2028177883a18e207fc6350ad6195c0be863705d2186434a81d10e6605dc02a80ff08ca1234318830d87ae1cc20e8c41503a218e20bbc17d0c6e0ba430c8505097e1304935847f0f221e544ce86f101d61fdc63186bb091a50bc9f9863102ee2a72174c69505d21ccc23c803f0a0a0edc6b5879885d3105431c869503a3130c69687af0e9605f431b871510b201520bec17d0e66074420a863883a3130c2d4869482fb00fc4114177861a12cc0bb817d0d66074438282e907c64e9a2d4cd2d1ad61eba0e8c4c3098207422b5c56b0b520fee39a800107f516a62138658896b05043e784b487f71cc4039840724ba0fea2d3c4070f4e4d722bcc4070ad7106c31c454b8a1a0e920d6c4b70dca06b226cc405246e1362280c00103fe06f20a3c065059e1c340a344f58b020de2004c5090ba2035c06a8e331c6215b421685910fde1fd43cd874b001206f21c2c3850791083e30a820f04f613d222bc4570ab21cba074c05b060d026e04d80e889eb4af45d344f3813e085226ec3870821134e00d809f028912f628486b10379049e60189ed183629dc0938be8897712ec89a40819d3a45247de9047228214340404007800e20e225dc0070d790a2e003828a892f001c339445d800e13ca0e5c0070395027e003809e832b001c0ca40bb800e02ea22dc0070b4d0bfe00382fe80ff001c03f415f800e057a223c0070f25040600381008877001c3db4341800e0d0211ac007046910c600386448823001c44d43bf800e15e21c4c0070b5d0e1e003921482c3001c0b04385800e218a1c1c00714490de600385f080f7001c03d436f800e181a1b0c00722710d7e003901885ab001c9a341e1800e4ae20b3c00724d1048600386d481f317ac00d85590dc643d4928812106c203e43408167132626ac0348a07095e043c08f8e4e82cf112c0338a8f177a0a7c0b384af1d4104862f5853f0ab243d42a9854d0dc649442f681210a722c72090c01b02a231940f094c700260eec09082d514862cc459a806506bd0b5655d8067053e1c6c77083bf177904864dc89db140a28244c983ad077e01a43d940f9803600842f585530dc617b441785b324a2153487a855910320d840e281510f9631940f0860528e60b5400983bb024203e40b38a0686c326e42258b3085cf19d4173434b800e0a2442b42e794164c3a16dc22506550b460c789a6859f067493f42978ec60a5a042c0851969050e0a18b1485930da472683ae85330004825826522a909ce29081d50e4e0cca053c5a9014e479211cc0070cd617143a9422b802e0b441ed421b86420a620facfa31ca102be17980af101907be23c847b000506be00385110cde198c1a04193835e3f847ce8fdd03263f6c2b68e43001e3eda0c9c193082a3f620e9c0b50509073e1278cbc835f3f7421081ae8327064c7ee41af9fb2064e1f48e42830f2a041b38a3082cf112c621415985764dd205bc5b70dd249448548307244a0e8c20d8a0b087d02be116834b0316190a04dc241013602dc26f84e7000206142b985de813713d412c809b04b213d405c818505b60f742c4409b87ea05ea048c065137902363a387f7092d01d69fa84e108cd01c604686ee80bb0b3c44e881c800f001c0c9818707120e0c038805d01d20a1202ec4d30386017410c407180ba1b4c36385ee80bb017400d80070da61b1c4d680750d19017600384d30386064c0c3838707120e0c0748a69050a1cbc10a84af1a9601c2003c75d000e193404d4007812235bc02e8d8b000e19dc2ec40079b0a07d42698d850a463464281811f19ea02446b7805d1b1612f46b680410fb61d0c379854b0e821d3407980070386064c0c38383111a19e464a821901d2332c0288da111722cec4e0843b02cd017668c811f19ea010400384d3015e361429181591b0250646b685f90842108c6c381cf00b905662698d19015e36140f7811f19ea01043ed87470fee1d043dd821b00e21434092c5f701ea11dc24b8cf908b502be10d8d19023e33d428680410122134c29f875d0f6a32543a087470e9a1eec3fb80af1ada50646c085f701ea11dc208849708b6500c36b8431024a074a057cd19023e33d43ae87b50e8e1fdc3a487190e821eec075874d09a6086c64a80510a7e14340208c7901e617e4a17822b1b0211dc20881af08ba4ff4933849728061b5c0ac8431032e1ff4057876a8457134c10d8071192a014468c811f19ea1d743da8741000e14542868041070a0e2459c83bb1996073c0098549280235e46bb943f074e10ec6a8421b9a32047c67a850d0eba1ed43a483a50e323604a0c8d6d01e63fa464a41f580e20fc46be405d80ba10546bc409b812233c46b74091870e0e0c0db83011131001e04d800701220fbc64a409b8456026c1c48385043650fc003800101220e1c1c1823904120ca432683eb00e219e40fa8d37023e21fa0fac00709a607d40008523012214042e6854b0fda1fac3a587f10ad6229211cc21b09a6070c1c286d3047220441bc4239800e) (ReplayFast.packedGroup 6 0x372071ce411fa603861fa8fce81bb2214004843c8177047c0014083810602ec05c875481771d5404192cf07421bb407185c700ee0caca75833d26820ccc070933101ba02ea071c00116d6020c37580770d7e17b2066c00116d502160a283148107020c00d92bd168d020ea148083010a50a4374832f2852166403b85ef244a02144e2800114162ca42b083a303960a5c26492b50a5e0d0c0c7834905fa0c2c21080af06b90216a1489c5019a01dc73d90f500b20de41d9938922a60dcc0428421049102f6201908a81071ba4346403180620714a65890680634aec0f386e7259e0e841ca81490c5a02e42508681006202f40418411077e004c14481510b8612dc2bd94c3086e1e1c6c68800817b062c0c486cb097648e2018d2cf06ea079c96783a1072a0e1c0f183890dce13742a18681094218b401883430cc212dc7a2843702f616241f1825881731b9c0f380e30172241c05e81e903ea0c54967862d00ee0e540188397183a51ea018c1dd006229fc0a4c1df07120d140a440318b0600c41a184dc83eb07a403b86e715e61db419f91f083d302e40f4831f20f507a605c890703d207d4373808306da4b520fac0e30172241c0f3862d03d216fc37390df073d07a60f380b9120e038c32381de817b02e407186e70f3902e61d081f501c61b9c0f3831f017a191c05c40bd8f0a494205cc1e70c4602e4244947b0042038c0f485150ef210fc05e84190df107d603b80e30b8616dc36781e70dce1d4424481e9073607141b68beb0f96007c16f41e983ce0c7c340923f04b614e41f287388173038c05c927a81c70bdc07185eb29960e82071c11f0742038c0f3817103ea08e41308e3b03d238f211cd1871112035a0faca1b0742038c0f383070dce0ae4438887306da4aa411c40e3823e038c15b855103e9038e48383a1063e0c1c0f381a30142038a183c30707410cf6000948f16d50c1e18f81e7060e479c29c923f255253aa183c00106c90bde0f382f7108a0bdc39283a085ef168c03b87850741021e04383e90a810bc6095937285df04ac0ce806505dd056e00485ea8183110c060815a85df112c23742a98ada0ea427f852303561f7c3a082ee84a315b41d481bd097a43943a04191800203445cd416183fa4f8a0afc4f50aad046e8838e9d1f7a448c2789140820b0bc451f40e78b6e046a02dce391c4a099471640098ab2016c2ac810502be129c00486e90996060c2aa80e70036008416c837f060e0644944811b003a4d320afc555020a15cc5dc4105820a002407391510aaa171c0f390490ae63d4c163856d082a44f2082c009096103a6147821481af3fac1e983ed07c23f92043d1d123860f7476f4009801215542ac80e70a9e006c01086e905b2131c074830710323b8c2d9882f05ee021c06b92f5078e12340b0815f1a521844082833d04e9035e2ac80090dd203a455d40878852021c0b08aba80130fec12894150aaa039c0f385c7084610541dd801325ea101c00480d7055221a406983dd1e99035e06b80d1292616147c142a987b6034c89d82a9208d0f6e7a782a91e3100261ed840f0ada11640048e29058e396a22cce35058e39a2004c0d500123892207ce331dd6035474d44079c46039c0f385c7080e0f6c22c856d081e39941638e3088b3156402d8e9a881f1c0c71286a51cd1101e711855903ce171c02d8407208a3d3489782670a1207c2203c40707ba44ea203c56d07ba3d44163904684a350542ac80e70846103c22c845f080e12e402d848d04a1117e202805b1d49116602d8fc2881f1564073805b05ee4562203c55901ce016c00d914b08ee27b2202c841108d0fee07382d887a739141e98e4687df505455d43db80021f0202dc05b07ab1ba4183430d8cea189a17fc5f309d90bde2ac8626804f009c82342a58cea07243f2409d8ebe0272130c1ff03e63e5212acb0d045a0e4a0e8c01b004220ba015c02b27d1032e01580ca82ff00ac0bf417d80561f8a07ec0fd07b505de8e98648819b033400082a48207109408185a304ae39ea081c6e3003600842ac854d00b2178c21286810cd218241c18255046a02d413092390f9503fe289836109f100ae015817d01fe2ce439940ff83a218640be810301fe144c29886750ab610f407385c700561cd432b800109b205da0bec7310dfa05f41f7873283a31cc41f6817d0e65040e081863082fb03fc28d85730055040e015810300924d9407f4103861a1cca02ac8170ba900ae0e880ff00561aec30283fb07a900ae17b81030cae03fc015805503a219649f8863702fa1bdc3ca92df08da186433a82fe87ab219c37e42ff87f61bf217bc62701fd040e07f862709820bfc31b84bf05ee03fc6cb86bb01ee11643e1874b03a2040c30c83ed0e610bfe01580ff27e2015217bc0ff1b2e1aec0e884bf098203dc2fe846d08be18643e1874b0c4e040e07f86750cf21bf43548dbb0d2900ae0e8802b0dfa040c1f58618820700ac37e81030c6203fc17f86370c063302081c3d503a100ae07f82ff0c6e0744289802b08f6507430c402b81fe144c17f86370cb2074420286570a0e180c26184bf0b4e18e40c684630056040c62d840f05ee13e43f285310939101607f82ff0c6e180c0e886590982101437e841b289618e432686750cee101c30c86a90f5611ec25a440583a20fee1f7873085ff))))) (q (q (q (ReplayFast.packedGroup 6 0xf3451f404380863a7404091490cee146c01a914307c20242040c0350962411c28680751f7a184c01a91431d3a04fc0849107079a4f3432a8a3f0e8e02040bf8777031722049364109806a450c03a8fbd208e3a741fb91450a2a04fc286847d021214e41f087b5280644c41d280ed01e614c48a090fb03d249b49469473056619f4a5d92790c45042601a914300ea3ef482383f7228a04fc020853304260424326880500b2062c17182ed0da1062e0ef873b064d042601a914300ea3ef409f90470a1a010423e853b2282042487d80f30ff24fca064d145006a450c1fb8e9c80eb3a7401a914300ea0fdc8a2405f80be0df2048c195226101d6a0a8043896200d601a8075282a010c55d4075886a010e021803500ea2ecc038c123280100d60218fbd006a01c4883817f08d6123455d803500e2087410a85330012411c0218fbd220e05fc235848d22623a7459c8515084203747a88caf00c20322038c091006a010c0388043006a002434093110392005c23440919f7a411c01a81e722462ed43ad87490f2e062c01a8009054901c610c8455086900d674e8043006a024408a913100a60e9c17391490372505459c8fbd08423d442eb8415208e451c4348715227606a425587410e9201cc038941e8373010c0488abb022b14c42469401078e007c97b84e10c16282c3108378812300d40219145022a3ef421a848d08d643ec8238091229211fc2fc912308aa10842118415214e451c43482a9227502460218879002e4d945da4035806a3ef40488115976a012c9168042812300d47de9415037200d47de941500861a0455d8a0b08cd00d60218e9d006a04f488381150d020244298848d078e05140bc82d881233a7401a813d220e04543408abb16720d4407285390121045674e914510ea045487d8043091a451474e8035027a441c82381c30a061fdc25c864d0cf24fcc8a441158586010a01ac0431d3a00d40e18717022a03cc87d8b2124da14e417683cc83871d1c0218e9d208e070c8a48603043e146c6d986252289070e823874700861ed41038539079a1a041a88455157504463408350808745040889149208e143408f8fbd0086046e3a087470f761fdc0924043823e3ef4823811122923a740df87b5220e079c10385390d020d4402141119a0a441c8a09047079a046c7de81c3282a19d428991230ac643ec3ad874101d617fc1728111214d070e0e18d432245046e74e90471a0a441c8a0810b0236146c1869145043a08143a080eb07c618ac89890fb0bfe10541728861214d087e5da8149157507660f381c683870ed45da41b9879a08ea021d1412292448c021912308ea08ea021c0f51d3a01a402141958a6207a20c5d26b229105fe0c590a721f60c04079810b03ce3a7409e821d208e0024299817f2246143ca01852508fe22148a4417f8316429c180821d0a6600248238e9d021614540bf8caf01ba19348a480811672143422a8f51019244c20bfc301043a14540c590a70a6600248238e9d027a43ec07981e7228605fc17181b9280611f48a483e12262065465741b9a08e1424210914682ff0024823813d006a03cc0f3874f2292070c0dc8ac9048205fc8a341c38a2a00240f387470eee517c18c418b860227ea0a1cb15028609120bfc1af1f4105ee0fe82031d2905e628881e882db189c50c800281cf277c259816c801f003c75c40338312088a007d1850316442c0199185083210948c0918f0ada003c82e40e181c243aa019c0e720ba00cc287842122f100ce07381d922161e3482e8f67006614043a4870720ba1e0c20d918081cf1e3482e8f670066463c284817901ce079c5e5918509b610548c040e79d72123c5fb918507ba45fc3bc92ff01ce016424c4179a2f20fa48c2414f8312157a089c53303d1044629980dc821b21c472482bb143503c627384df03d1021e0438178818b4d6c604837b04e2308c0ea8a7d033e04ac56e827313e203c45b59391018a1484608821f045a02b45fd814f02aa05ec0bf86ad071d03c653e827118464d6c604800101e22a242ec40f195ba09cc4f8808f14fa09c461186411856170c06c8c10818b27c419a8c11015a4d6c60481a10a4208b45fd82711846087c0ea8add029e0554604837b14fa1e3c09585d902fe0be43be80c481df0de416a81e881c330fc0a240cfa2ae478a064c13d0352014c1d381e7279a0f7406387410192038403880cf022101c601d810d00e1038609e86cd019f03cc87d40c9827a19340f393cd0e8e1ddc18c82e30e921c6401d83b106f6031c06480cf042a070c16280e10d9a03c408980ef02fe05943b9878b05d61abc1c840e1904a079c2108415080a21a489d80e1021a15220cad42b06960a3a080c195020108e6570810f150107d612781c083d31584004855a83c7000474941dd975a08520cdc38b1619063e34080e283170fa48bc41898dd2016437a417b82aa05fc3be833881c70c5c02c90f481c31424133828680df3f3c0bd8fc901c6145403785731e1501be7208f9b01c23f4c7da817b1f9207fc037850d0a12000c7ea84171f9a133c215842d1f9614c48c380dd042a01643bc406f9f6a07fc00080d3006605ec7e4850107ba14743a487451f9a1c1c3dc87650fe2105c7ea85d1252a354c2c88593058201bc2b4819b06ce20a421c845082f70fa472041498a62) (ReplayFast.packedGroup 6 0x34fc9598ed500a200dc09d852b25ea46e208bc0350106096c00487c7022e13ca12dc0350106095c8e78099042d095e2c38035239a17ac066422780364af41134245813208720fbcaa10296474423e8fe683df0a8400d860c83c3026413c80408273047c12241179a7e085206ec2850069024e04c813880e73b5409e8fe6807700ec21180dd1d6900fe2e88b6a807700fc210803a807f3a4c00088071d6a38ac757803f012601bc08b85c70ba23af420d81ef1d663afc03989f324d5045e06e81e081273a4c75a8eaf01263af42e881e102060a9408b40939d263ad47158eaf007e0004403841b1d6601cc04987090f3207dc2e381ef1d7e142c1db83e5041f0f443e2800f00e23ac20f7c51103dd07de2888eb503c20ba40f7c0af07020b220f0ce931d5e000475f81e100de538472f41e182063abc1f283d1001e3ac403887c5183503767578117054a037429980b4822f0f94007403b9d263ad475e85d10002201c7158515082a1f5c759806f007607c42848e5e80d311fc32e40639836018c43893cb0dbe096a031c3a10646047c03189bd022e01a2031c323023e29dc0318b2080d30c8c0348e3e80c7045c0318e3e83af047c50d806e822f02e41074099822e168c2108099022e002412b83d4829b1234154414b83de2a8208bc9cf0e4a125c21081d7022e052c95d800701320c8c25c8eef023e02ec246814c8297047c04c811714ee075c95d8007063a0c8c05d80011076286c43883cf165e176208bc1d71e8a052c19481f703c2045c2178377101a09a41e383de84d3106c06041f783ae001c1bb887c8297075c1bb814b03ae001c43e414b82960264190934b02f20da20a5c0990642075c25c836301320c8425384b903ae052c05d82dd153d052e04c83210972075c0f04099813209a424b814b04d2026422e80830dca07dc33683410a321d620fbd2bb0e79052e04c8725029602647d0414b83ee02642108145023e09140d98a1b10e2151c033814a84d3026439242458556041400140998842168c041809901062eca0fbc01b109a0394212808300361d6204cc1f70aca05c404c41f783ee2aea0cac515032908a608f887100dd03fe22692ca80d303fc0348067132d03fe4de8065148d010e07f866f008502ee06480ba83c30164432883f0aee0784078414d800221aa057c0091f6219bc3318383029a00842ab86010cea08a428980af0fb211841d084cb06e206041a9414d8012144c7d886630cde0d042f080af8012144c7d886630cde0d049a780091f6219bc3318383090e155c30186750a260d042428461023e10842c68241001205340578b0d096105360c9810d029a0ee488c422980120a220fdd2071f1a42443c091f6831f2c8ca65811f020a224c0d9416782ae091204ec89f013a26ba0b2c48d19da500209cc2750081024613c8091104102de00492cf065d0106020805902720024041801b259e08a44068e948083002404181650272006c1148ea50d0203c40c785c7008250543f4801b00421efc05b934c80833a5472d8e3f04d2010471481c11b563a020b2c681031e002443b829902ce05941a382db0971059634081790012020c0b284251575059634081790012020c00d81fb156a08a474a8e2902ca0fbc71f418f831e16e400486eb0e7621dc325418f831e002419742b790323b8c26641398ae204e412082b71b56063c004884e856f15c4159c21f01e103362e680cc85530f1c1e484e919d905e62988178853314bc0bc4297866a4b8a147c03504ee020a0acc15929e24b62139c6ff0d6a09ca144c6771f610a1e5868034841308240f2426984d2220a131c653212105fe131817e84e71294178427189520bba06dc01301b5073e28481ce835706ac1cc416180020582115c0370a010096012822a84c74af442e426186020c0a12dc44f0069093e2009242848b4dd41b393970b9d026e04d80e484771b24108405b80b61c8413382631d9d08ce2868509240d05ce85f90f302e647d2111c80f05f1087e2bf858103c1086637282328413002410e409f9a7e027a0e8cc07181a1c7456b41cb8396011401e8f7683970c2483841c38a3618140e841b98cca19c41a041039d5e02d429981c3048206e471581031d7a072c1358ead1cbe082475780450b8e3afc350929d0df5040e00485a1020621220e5ce83038606e47158eaf0a0e090405a85330b8e32f43f987970412072c42f420981ba13bc00741cb9d5e3afc3e2847f17b201ba0e1c00901063a4a0dcc1b90b46302a0dcc0b50a66002400d8021011606e43b48ead04f2166c980880703960ecc21941b987423a4c004801b0d7218320d7d34517d6179a0d1c99d0b1902ee42580ba82ff0004a4d8a5a806300c41d04109947a2fc452240918d8a2f6a018d34f02120c7c018809127a2006c582808326822bf422480348213024437694ab023e212c682800301931b045b2409181ca024410481a3013502460d1809101361e1a048c0010482039421280910192134c5d940c98036125a048c00100364f443ac408d80020a6488d4081800200d203ac08d0f69010e28981e8806b032474e8035228201d47de80910086441c4ce817e806b024402182150a66441c03a90471f7a00240f3803522860504040914908e203d4366886d0a1209048a381af02f1024603a8fbd008600d48a191070282)) (q (ReplayFast.packedGroup 6 0x2f61808689056102761b882f3032501ce0db86cf026614dc1304019803213941dd406d86be0e1408387fa80d7349401a405fa6fa03fa027c5150225013628a81e8809708ac01a404381a200d2019c02f006614e41e682070a2a44a41e682070cfa079c42c81b11a7e145404c804b26da1d5c3e840338086079c0178207079a14e428a81110065010e0178043006a07fc00081e7040e0f3429c8e4b1a7e48fc77c82e305da1f742688ea8808700d40f38f9f008642341e685391cd2025469f8111247e424405e82e305da04fc8c59050808714fc10340379c42070c6b4402f806a02740178ed500da09ec0358531017e0004146859f045a010c0a784fb09c2144c8e89071006e07fc11587410e9a01340a2864d0c7e017c8c383cb2176013c0e682e3026245743e9812303ed017e017809d00d614c40368043029e01340a285110a2602fc32392430e161074395404d813a00bc035853100da010c0a7851105b2454a021c06d013a167c017806b029212348e480430c8e4e44171907123a200d404e8ed500d6000401b81ff0a1a06f43a080eb009a017c8bb811f1fce01cc413404da3a217dc8ae80f70599010e04e806d0b3e12348e480bf051a08b41178035005e3b5403585310002461c8a983cb217615942448171003e036c0f991cf05c245dc838915d05ca0bfa017c06d04f602740358531017e00d40f380091daa00bc8bb80991a7e084c83891d1256642ec9c8822b00a21d043a687bb039a0b8c026848307960a3400f822d00861a0424681c923920b848ae93fd08ee03b2021c06b005e45dc109806d013a14c405f9391051a0f2c85d8ed500a209ec0f38035013234fc95990710456000401b813b09aa1d143f891d1239e472c08481910085042609f80ed82463f9a026c06d00d600bc8bb8213013a4e4420640439eee09ac6ed9194805f047c180821500da02fc0848a7f045e0274026802f01da01ac838853104ae00842e18231008647440f3803500023f9c039882710da472422a81f6809b02fc08f804c821302741809187042901b6084803504ae01ac04e806d0602045c0048b0c822f31940e9410993b201b60358257006a01b4004861d00da45dc01a8257013a0ef4035853f03ce002476a8213217641c404c8d3f256608ac3a0874d0212472c340811707161d143b280bf00ca0af413e90e102fa4b3a08bca6917ba01941fc8d0f0f46206c2ea865f0c5e4ec2084c4a100d601b412b8035257600246448a69095e115a036d17700da042476a813f023e3f9a084d17700da41c401a809900d634fc959809d1daa08ac3a2876518ca0d3c8e891cf077a095c8e581710b8e14fc03283f913860b043d286a10db61d82036c09900d60274632834f0a7e0ef403691cb07f205c43cf87b105b20422036c4a1006a0274632834f04ae4aec188406b817e176c8e6809d017e00d4000811704f601ac7bb81190ba602648bb828d041609b48ca907100da0e340dd87450eca04dc15e411980d6045c8e680350232079c7bb827b20e2368c3a2876503d604de0688ed480d702fc09b826b232a41c408b822d239a00d404e806b0ba604640f391cf09fa09ec76a803704560afc3a2876510de01945458359146d04de04e828d022d046608c8034822f045c09b81f9013905f60448494826f027412b803518ca0a144838b2304d2174a08ccb23040241c204eced5013a072a08bc257050d027608c8eef0012045c12b80bf006a0274045842904ee09e40448b0c813b079c08c91cf20e2142401a80011daa00dc0de87470fee1d043a6923d0e9606a477780092372045c12b80bf1b8a3ddc0cd835504d643842b7882d2176084c8bb83e123960c348e881bf0d3a1a7c150827f026e05fc04e817d0c2e1cba0bec64d074e187c39f852702fa1ca4a458a6882ff193476a803703ce0e2c0bf83b0826f0e8409b41bfa39e02fc13590e10ade079c284803500023b5401b81bd0e8a1fc43a0923d04ae163c4fa82a70541066e0f38119239e41c4284803500023b5401b81bd0e8e1dfc7778009022e095c05f919504ea0f040df91771a7e474435082b3047e0cc40cd836a837f142401a8001006e06f43a287f10e8e1dfc08b91b907c20e348e5830d23a21a841b583312886159c6ed4119a3723b5402990710232109c7bb4119813245dc76a803502fe046208bc1d5022e41c413d91b903fa45dc838827b017e00d40008ed5043a06fc3a0923d07c2472c15291cf04de107c870876723890a968bb9071043a0c348e880351daa06fc3a287650e8248f40f3827b054246541c686a1057a019454042a1817e00d4000826b27da43820fec1e7237200d404c91cf0a123b5411587410e9a1dac1f190bb042647320eaced50397095c0674117a77202fc08b80990d0d045e838803522ee07f40e58f7704f646e412b80011dde0a8408b81bd0e821d243a2874d0e021d943b590bb03aa3b5402980d1066e221c15e42a1806a41c48bb81fd1eee095c76a829981a226da08bc5090a1a045a144c16b254e116a12bd34f017d01de01a808300ee0f5205fc0bf006a020c12b8245239d09a604c83a084b7089c1c941bf845606fc2848117a3a202bc8e740bf806a02fc041821322ee002408b817f823e01ca08bc3a102fd02fe01a808303ce01dc00090bb04b641c408b827b27220a4c05f82150132) (q (ReplayFast.packedGroup 6 0x1c4764403d80aa108c71680331d8e099c01f803d1da100fe2c3830d1a7e3a5413c8209007d00f62118e2d04ce3b1c284803d00ee064c3ee84db105501dea0a80338066108c5b9403380662dcc2108278806703840198b7308423b3c0668e9480ab1084767405380b24942025c4151d65010e3558774806700cc8db842116e500ce019858701c23b34835911b011a20f45b5828104f215b420c91a880672d6c7664009882611cc23f9000800b002400280e100b201dc0ad801b006a3b8c40c83cd0a72133429981df05da024430640198036008410f884280130064004800501c2108c0f0401980b200d47718819099a00143b4805902b6225a004c00501c201640ad80091a7e0c343b480350312225a004c02f00ee0904004864f01c2047c02c815b02960064a708413022a021a00cc05900ee056c070802f023e0904004864f0296001424580190d0217642e390070102000a00cc7690419002602c908f000a038402c815b0036002469f830d0ed200d40c4811720f90026017811f00ee09042e38009212200643508bd304b900660029066801300bc08f876f1f3d0016002801900ee001401a826b0096143c019822b0e821d1491e87f1083a143c1da805900ee056c12085c7001253dc43081728067012c022800500ee09ac12080590b8e3bdc0e08e8a8033108c01740058096010c070805900ee09042e3800b0032001401e8233005e00cc08f81bd200e1d143f89287082a3fea025c043023e3e7a021c10b00b201dc0ad82410b8e010c1358095006a108c20e802f0096423c84290350a6a09ec4198c6502b9012e0178077048201642e394e100963bdc0fa8e8a809700bc28780e100ee090402c85c704561d143f88009240e0c34296404381c201dc1208059001600640218ef7211e481c00287dd005e1d2420a870723ea10143c14043a41e038400c800b00b2056c00d85c7009600bc019841503f6010c163856d1dd60a6401a40438a0a483c00580770482171c7349085008607c2025c0e10032015402c807702b6090400d85c7076a0014214909108fe13ac81a80890c1a00d2004d287039e43b2002c0e1000a002402940058032002408f83b500aa016400580031df2481c04383ed0096282c6329201218207b4002847502ca47ea029c3b50096282c03c8613076a006c314805314323c4c15540818c36091a03cc05910d101ae02c86f480ab016415b4053805e39a477c862929c211cc72592751de1012e371800900b249442de828e803300d469f80a300120c3408f8143147d002e71a800b1f1a00640298f87061a0382005ce3500163c8c02a8ccd00163c8c287804a80ab002c23f8080803301540f380191f1a3c8c005811f05ea3c4202ac0e51e4638d402a80791ea207fc387401980d6006202ac055003300647c3406b80d6002a02ac0a900160ed403c859f091a29dc02a8aee81533df400583d71c6901e603c8f651c6a04f4040c11f1e2101e60408e35006a3e340058f230a1e08ac3a4811f0f2e01e2040c00b1a7e3e2468283eb1f0d01e69358f1080d70ed402ac30d24a5014e1f6800a8033002c1f68e348017002c7c3811f1e22006409f8e348033047c78880191f1a00cc79187b50e921c640058f8708fa36f40798f5b0a96042200ccf77023e3c440058f8700663c8c00c8d3f1eca00d40a0816101fe02043a384710eee3e1471a860307c23df40ca85310c9a19bc222831906fe188c21d82e301d100667c4800b1f0e0fdc71a400b823e006418682830032041c78880191eee4d9400b88791f0a03d40298f8b061a3e247918e35040a02a43a0800b00a21e6c20a8f311f06461c2b6840880a710847bb40199e463e340198f770a1a00647c28055282a3c4408d87b480333e3400c805280ab3e34029c06b1f1100667bb8f8d0a1a06a401994150bae10847c58019009a147c02a84151f0621a412840199eee50547c680331e221ed43a08747003238d43bb864d0d023d9409e818a803338d4988801328023df402983a701d6005400c94150bae3c4428681a91eb6108407985f928b250bc7c586ef06620b8c20a8f830ada01e40d58f3f1e62013c8a784f70cf60dbc0af4055823e3c447c68f7700d600cc3da87410a1a1d1c3fb80eb094210847c581111eb603cc6f49459285e08849f99403032e03ec34f80550e590446019811f1e221ed43a087bb0a1a1d1c3fb8125021326747c2406b823e3c447bb84211f1600cc3da84151f061d143f8806a815302a4083cd051ec902a67bb80330d6e1f6c3a287f10e8e1ddc3a085030a7e06a409e82ad018e0a0c9b2801710f23e141d586ef0152054c20a84211f063e2c2b68d250fc2099494384bd0a8a0d9c18d40819c6a00cc0408107027e3e1a040c08110d9041e7bb851b061a3e249e38f650e263d6c33c80330d6e1f6c3a087bb26ca005c0c68f851a224ff207fc0f501e63e144ce8f5a81ef00c401a40ed80b217b2070c0590bd5036e0ad80598b46016406d84211ddd036e210800901062aec02cc0590132461c06d405980b2002412240598b6e42a402c80990a22179407781790aee08d4111862d01b7108405a405980b2176c06d809903c9036e02c80db2152461a06dc09900b2085a068c9f10bf62daa03ac50d00e900c601880e4814306942204031814200c4113406980d2021a05fc09901c1) (ReplayFast.packedGroup 6 0x4741908be48147303402a8c091c92047c04e8adf16c20ddc406858b235902860438a7300aa302460686d901421e8c3ff93df1746021c03293b9077a300c25783fc81431f343ea8c0703a22b5c601845304e61634602405d9802015460485d90a8a021c53985ad165e01945d18be5066a028c0a28ea280ab021c02e8055180102161678a7281033014724812b004101ce082807300dd006e002801a807734fc01d406d80b243d2034c0590bcd017602c82d8805f016440c402580b23b8a010c19d028d00460248010801702dc070400784d20094313802f004a00840048059000e00d414b809e800f008402c800b000e008400480a50132030c2e1939115be490c9dc9239082e115413681db19de45c2017c02f004a008404c82b10c4e0aac8c4402f804a016404c81e701090096010800900b2026413480252722085400d40258042029425b8bad04d2002402c93b90017027c01a4007814a0164003851703723e82003c059014a001c7a280090132002c20d80248017016405280071e8a008400480990bb201b41ce81a70842109c20d8eef0016490c24880d1025e151487892050192093406e402181320e84010402590b60302010c0a500420c342108059023e018c0d9402180b2025c04c858700ba01a4017811f00c601bc04e8305061e00842278c2d15ba284c5918367018a309404f88088043029425b86e50132020403c867f0c82086401280a100421194918409b9836113c048402f80b201a404b80990626075c227802e812f021c2278c0880d329f4227807c80c7286c22780cc8013002402c8106805f026c07f400980c6365c0528421005e047c04b80690011025e02c82690ee202a2036c80d06ee1b0a031c11f014a131426380992542108403180af014a128402c8099097249c4121840b012e03d2034c14d00d1018e05284c7015e02640d686e5023e108402c806d00c629dc04b8091181e09c460b406d805e00240368068815f029404c830d0c4e0474210871f27f502a660d8091181e1f2460140a584d20164052825b0152026405780b9035a01649ea863d116e0774052826908420ddc4068850817302a402c80be814b02a402c80bf015e02649ea863b0c7a0292054c0af01321a2405440af8c4e016405c80af0e3e22da05cc0990d161b941b08c4681530e8402c8099043a02f400780e70c1d01a6034802e80b7016c96781ee80b7035c05c805b01522c9a06bc05b155502e602d808303de0db458d40a982aa1a4c02d804f0bb20d5451f80311641016e1aa804f010607bc1b685d901520a7c0468089008e016c03e40a9810607bc02785d906da0d545618ba1175e298402dc69302aa03a4018c6d7006101562258004809f013c075805500b6170c08480f9009e122456a80a880b7016c18f8109021602a607c80a90172047c08280d6821718b4298939109c5042602d831f0dce020c5b680f901520b5c31681b527220424333810b02420d8434d410b80b603e437380a905ae0c7c3169391021226a430182d70c5a4e4456a41098d061774217863f02ed03e602d808300aa2db405c86810cf216c41808aab163601e458c8a3f0252041486780ca8153016c02780a9063e028a054c0a90a2a03e402788be81f3013c02d80a90a2a128c02d80a90cfa013c0b88293030a132a054c0a900b6026402780b91646047c082901281530c9402dc3a100ab028c027c6e300b21bd408480b901f20a7415a8055009e016c054830f1129042602c85c7021203e40c783a0821301e437182a3000a016422586f524a22c3a06ed08d04c6416a00dc01b01b9041e00d83fe81a3006c06840ff803608a2031c01b00c5033e00d80ce81fb006c08640e78036039a07dc01b1bed03de00d825481eb006c093405d80360172010c0210d2d025e00d809681e7006c36f40eb80361a9a074c01b0925039600d888a819b006c43840a980361eb2052c0210b39028e00d85a4814300842ab409f80362c3204dc01b1061025600d80a48123006c4f6408d8036279a044c01b13e9021e00d89e88103006c4f2407d8036263a03cc01b136d01de00d89c680b7006c4d140558036278a027c01b1319011e00d89a4807f006c4f7402180360082018c61b0789006e072801b0062108c5d9401b807e006c69f809f09a605c4514404582ae4b6495781688087440482182031d2d00fe01f80430a7a0282021c043007e011410e804f00622aea022c0450086011c334821c808f01149a780e5034a109c018842304a6010c01f80f700360874568828926820cb404d830d00f6127c328846b10d6011c07e404581ca108c1d74043807e06940b592a70af60e242238537269e011438f8042808b00fc0d2816b254e111c632808306ae01f201fc03f15a2135c1e182fd0972214a01fc0e5084e00c401f934f034a006c1d08215013620dc0a2825e807f08540728031034a28a49a78423084e0e840b5934101360a2c1a68aa2807b20642fa87ca80673984019803d1d8201dc02a8ead1a7e3b44022805b29c2064c314847908e6092401f8eca808b00cc01e8ec11d8e01dc76780551d5a34fc768841d1d8a207c02294e10326011c03c85751d2901e6239922d1d9101de04c8ead00ab00f476080331d8e0154768830d07ca3b2a02ac17b007a3b0401981c708f211cc23f82491d963b240388192807f)))) (q (q (ReplayFast.packedGroup 6 0xe22780030bb201f400280890012011c048803f004217440b34003889e0224326809100b2047c0b64001800a0004066816d01110006002800707424b3c00080bb06da0d542ec8301057204e418e800314322a045708bff17e604a408780ca8007001c36e83550602000c00680110c66196c4098815101631fc11c8693005617243514011879e29ba006c545000d00160d386ed25420c8c0278004801700040024007809a05b40124005806a00145d98423001600347148421000e172c20a8e9a801700145d98423006a0fd47aa8421000e00740064005801602640038d3f006a004c08f86810076004455d816510d60012008c03b032a4c4400b804900320f742348010803341147a685cb082a44ba009c00b096200d4011803d03ce145404c80071a7e108c9fa8e23082a001424d805900b60fcc71f400b806a002c258851500963a3c0c193110026005c00c93ff0047223c4489132803306b40c688348017017455d800b061a1f9c08f8027006a1314263801907d2010c7dc912d0f6a1d043a387bb0fee0494892848d00fd00660078ea71c7e3a5c23f81c706b6079c0118e910032068c5d6405d861a145402584b72622005c02e84650021017602f8035023e018c030805c80c70c3408f800f1d4e38fc03180611d2e11fc72d800b000e0d6c31481c71d220904132825903ce008c0bd816310c1018e55d8061806a047c28a804b096e4c4400993ff00c2016471f406187ba3eec09e910280bf00d41ee8515009612dc59c931100264ffc7a680d300f901761f48fb9027a440202dd0490f423d4a002c00501350166002806280af00140834055800a306a029c005164501460028b6a809b001450d404b800a32ba020c00501ed00f60028778807700140e44039800a03ca01bc005142500ce002809e805f001456e402d800a3042014c00514f900960028c2c803f0014612401d8b96105489f4019800a051200ac00501f9003682583f51cb5002e00285111c9a077405f848d0b19001e7528007001644aca0a800c80170fa401a4007800a3a94003800b225600548aa8d3f02ea41341f6915103b205c200ac0b30017413400a915500163a9200acfc31d4a005409f9151006a001c3408195055d005600280071a7e018428a8ea50946108c855840500a207b406340079d4a001c8a883f30069001e7528007001b4554005c3f50069001e0028ea5221e413410180071f860c3428a9159195e193403a914b0776004ca00824a800f443c752912b016645541868175209a080c0e340058dd2014c06d800501c203c4374800b00b201ac076805b0b6a01349a682371575001600680e10d02001c00286810742002c02c827706ed001e00686810742154c02c811f01b61ba400585bd262200540028371067601ac01e81c5153201cc07740058742036c00280cf0012001c0198187061e0832006c00d0dd20074009801f000a0074009801907ba036c027800d25ea44ca00ec00d000a009400e840d26224a4a012c36926ca08f200fc52908622d7a00cc0db001a013c750400d8942003406d801925760014374805907e20fcc1ec801f00d20da401b8ee50072228a00cc5d9096612b4523400d8942036c95d80050dd20fc41f983d90032007c294831700d23b941af800d1145007e06d804f000a128400e840d111d007637484cb0306002c02c82fb0b1a4bd45388013003a4c449a640198dd21284265818300160164253801901e21a1402683ad046e4d3200cc0db25761ba418b8069001a054452c400b803e00a407080190d02002a00fc02901b6038400c8681065600a407080190d02036c012832f005203842cb80db00b21bac3308395035e01ec009801f00ae1c8c04a4025805e009401480db01c200643408a0b005a1bac3478053072a12e4112899d05a2040200cc0190cc2036c01480e3065d006600c80db01c24d140098c6526220eba00cd2bb0032108c25880db00b649dc04140198052036c19786e90996060401480e101b601640368041012603b41e08019170a0b4c2e0403985220a52016c0db065d00a606d80290dc600b40358423016a04d45d683ae805b00a4371802d00922ce49b2885b00d100b601484b701b6013c05a8bad157500a606d8357001e036c0674021833e1a4436d8367021e15f2007ceb5000f001c75784231cbe38ac0038eaf08423af42e5804a800f003c0038ebc801f00ec2c383b50042003c0168e5f00723afc66387990e961bec01980fb005218a2007c3b5001d008675a83b5007600841f3861308f2083c75d403b876a078c0378e5f1d5e00b4a708ebe805b00ec05840219d7e00ec75d83e71d69003e71585871cbe0a6c0078e93009e02c40818144801f3abc0f38bcb0c9e1d243cb80b100763afc3e2926b08f201bc0078071005900260438ad700ba10ac0048055012e022c0478b6100421cac04f4021981a021c02a8c0900ba16ac22680ad004248cc40187110109008602a8c09181a1b640438ad703320174056802107ee017a010c055181215142ec805d010e2b5c0cc8c0d0db2157458e844d015a10ac5398e490102008410d82ca812f3034601808700aa302402e844d14e6392408f84af01b2400c0b684b71809017602a809718020174043800700aa302453980a10a7e151c58e8c03095e39240518ba3013e02ac01080810252) (ReplayFast.packedGroup 3 0x3400582b50a8e0042006c00b056a079c00680cf001e00460128029005e007c0b38054801f002c15a81e703420e2c00186e10476006a006c00b056a015c033800d00160094096802c801b002c03382b503421dec37087370f1205bc5d28211014e42ca005c00b000a002403e800d002201e418780cf001d00460058005001201f40448047002202440b3803e8023002c0028033001a005408f80ff013a039402085ba801b0c040058005001201f40448091095e1204023400b801a4b3c2ec8011001a0224005807d00ee0db4023808d0d26055401880908023433c006c009008e176403e8089132a0242003c11f000d)) (q (ReplayFast.packedGroup 2 0x3601286db001a014c005802900ca00bc007801101be01441c5811f009a015404e84af045a12042dd80368023003c01780250016068402b92430802007c008804d01aa0112007c38b00660042006c1e7001606841c5800d061e00a4370800f00062a0453d801b1462093c0ac400f8052002c2ae8a74801b) (q (ReplayFast.packedGroup 1 0x47c00286270bb2002c0008a770072015418e86988007003400480050006001c02a400d8016003415d80030069003600685d9005e00a4012899500a9) (ReplayFast.packedGroup 0 0x1a002400180350742)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31180 : (runProg 6 (evenMask 217) (s31180,get4 s31180 0) p31180).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h36 h68 h76 h82 h88 h90 h100 h102 h104 h110 h112
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u112 (R u110 (R u102 Z2376 102) 110) 112)
  have u106 := (R u112 (R u110 (R u102 Z2385 102) 110) 112)
  have u126 := (R u112 (R u110 (R u102 Z2388 102) 110) 112)
  have u78 := (R u112 (R u110 (R u102 Z2389 102) 110) 112)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s31180 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3830,(R Z7152 u104 104),(R u1 Z3 1)⟩,⟨Z983,Z4838,(R Z7826 u104 104),Z983⟩,⟨Z1871,(R (R Z5534 u26 26) u90 90),Z1871,Z1871⟩,⟨(R u113 Z2943 113),(R Z6643 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4124 u78 78),(R Z7263 u82 82),(R u65 Z227 65)⟩,⟨Z1153,(R (R (R (R Z4978 u26 26) u76 76) u90 90) u126 126),Z1153,Z1153⟩,⟨(R Z2159 u46 46),Z5931,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3117,(R (R Z6779 u68 68) u88 88),Z3117,Z3117⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4404 u26 26) u90 90) u109 109),(R Z7502 u88 88),(R u65 Z446 65)⟩,⟨Z1394,Z5202,Z1394,Z1394⟩,⟨(R u49 Z2544 49),(R Z6142 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3357,(R Z6881 u68 68),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4708 u109 109) u126 126),Z7662,(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5366 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2744 113),(R Z6378 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3613,Z7008,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3866,(R Z7178 u82 82),(R u65 Z26 65)⟩,⟨Z1025,(R Z4889 u109 109),Z1025,Z1025⟩,⟨(R u110 (R u102 Z1967 102) 110),(R (R (R Z5572 u26 26) u90 90) u109 109),(R u110 (R u102 Z1967 102) 110),(R u110 (R u102 Z1967 102) 110)⟩,⟨(R Z2990 u26 26),Z6711,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4184 u78 78),Z7296,(R u102 Z289 102)⟩,⟨Z1189,(R (R Z5042 u76 76) u109 109),Z1189,Z1189⟩,⟨Z2242,(R Z5995 u68 68),Z2242,Z2242⟩,⟨Z3195,(R (R Z6801 u68 68) u88 88),Z3195,Z3195⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R Z4452 u109 109),(R Z7522 u88 88),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1429,(R (R (R Z5228 u26 26) u90 90) u106 106),Z1429,Z1429⟩,⟨(R u49 Z2597 49),(R Z6194 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3434,(R Z6908 u82 82),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z766 15),(R Z4752 u78 78),Z7700,(R u15 Z766 15)⟩,⟨(R Z1657 u88 88),(R (R Z5419 u26 26) u90 90),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2792,Z6446,Z2792,Z2792⟩,⟨Z3654,(R Z7048 u82 82),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3946 u106 106),(R (R Z7204 u82 82) u88 88),(R u1 Z43 1)⟩,⟨Z1076,(R Z4924 u76 76),Z1076,Z1076⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z5662 u126 126),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u127 Z3051 127),(R Z6736 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4262,(R Z7382 u104 104),(R u79 Z344 79)⟩,⟨Z1205,(R (R Z5087 u78 78) u126 126),Z1205,Z1205⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6030,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3248 127),(R Z6829 u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z581,(R Z4534 u109 109),(R (R Z7546 u88 88) u104 104),Z581⟩,⟨Z1481,(R Z5295 u106 106),Z1481,Z1481⟩,⟨(R u36 Z2655 36),Z6246,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3488,Z6941,Z3488,Z3488⟩⟩,⟨⟨(R Z889 u26 26),Z4782,Z7739,(R Z889 u26 26)⟩,⟨(R u36 Z1775 36),Z5458,(R u36 Z1775 36),(R u36 Z1775 36)⟩,⟨(R u127 Z2850 127),Z6538,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3704,(R Z7092 u88 88),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4026,(R Z7236 u82 82),(R Z139 u68 68)⟩,⟨Z1092,(R (R (R Z4952 u26 26) u76 76) u90 90),Z1092,Z1092⟩,⟨Z2125,(R (R Z5831 u109 109) u126 126),Z2125,Z2125⟩,⟨Z3097,(R (R Z6753 u68 68) u82 82),Z3097,Z3097⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z4360,(R Z7446 u104 104),(R (R Z400 u68 68) u88 88)⟩,⟨Z1287,(R (R (R (R Z5114 u26 26) u78 78) u90 90) u126 126),Z1287,Z1287⟩,⟨(R u113 Z2527 113),Z6079,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3273 63),(R (R Z6849 u68 68) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z676,(R (R Z4654 u106 106) u109 109),Z7604,Z676⟩,⟨Z1510,(R (R Z5329 u26 26) u90 90),Z1510,Z1510⟩,⟨(R Z2697 u100 100),Z6326,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3545,Z6972,Z3545,Z3545⟩⟩,⟨⟨Z966,Z4811,Z7770,Z966⟩,⟨(R u36 Z1827 36),(R Z5508 u126 126),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2885,(R Z6575 u104 104),Z2885,Z2885⟩,⟨Z3769,Z7126,Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3845,(R Z7157 u104 104),(R u1 Z7 1)⟩,⟨Z987,Z4853,Z7836,Z987⟩,⟨(R Z1894 u38 38),(R (R Z5539 u26 26) u90 90),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2953 113),Z6654,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4134 u26 26) u78 78) u90 90),(R Z7271 u82 82),(R u65 Z239 65)⟩,⟨Z1168,(R Z4991 u76 76),Z1168,Z1168⟩,⟨Z2212,(R Z5958 u68 68),Z2212,Z2212⟩,⟨Z3121,(R Z6784 u68 68),Z3121,Z3121⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4412 u26 26) u90 90),(R Z7506 u88 88),(R u65 Z452 65)⟩,⟨Z1402,(R Z5207 u126 126),Z1402,Z1402⟩,⟨(R u49 Z2548 49),Z6150,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3380,(R Z6887 u88 88),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z747 79),(R Z4734 u76 76),(R Z7672 u104 104),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5372 u126 126),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2764,(R Z6395 u88 88),Z2764,Z2764⟩,⟨Z3617,(R Z7019 u104 104),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3875,(R Z7186 u82 82),(R u65 Z30 65)⟩,⟨Z1046,Z4901,Z1046,Z1046⟩,⟨(R (R u102 Z1973 102) u104 104),(R (R (R (R Z5580 u26 26) u90 90) u109 109) u126 126),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R (R Z3015 u90 90) u106 106),(R (R Z6717 u68 68) u88 88),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z302 15),Z4196,(R Z7317 u88 88),(R u15 Z302 15)⟩,⟨Z1193,(R Z5057 u78 78),Z1193,Z1193⟩,⟨(R u36 Z2251 36),(R (R Z6003 u68 68) u104 104),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R Z3202 u46 46),(R (R Z6811 u68 68) u104 104),(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩,⟨⟨(R u15 Z518 15),Z4482,(R Z7528 u88 88),(R u15 Z518 15)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5236,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u49 Z2609 49),(R (R Z6206 u82 82) u104 104),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3451,(R Z6915 u82 82),Z3451,Z3451⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4756 u78 78),Z7709,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5426 u26 26) u90 90) u109 109),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2806,Z6486,Z2806,Z2806⟩,⟨Z3665,Z7058,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3986,(R (R Z7210 u82 82) u88 88),(R u65 Z68 65)⟩,⟨Z1080,(R Z4934 u76 76),Z1080,Z1080⟩,⟨(R u36 Z2036 36),Z5730,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u127 Z3062 127),(R Z6740 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z354,(R Z4286 u106 106),(R (R Z7404 u88 88) u104 104),Z354⟩,⟨Z1248,(R (R Z5095 u78 78) u106 106),Z1248,Z1248⟩,⟨(R u112 (R u110 Z2496 110) 112),Z6042,(R u112 (R u110 Z2496 110) 112),(R u112 (R u110 Z2496 110) 112)⟩,⟨(R u127 Z3253 127),(R Z6833 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z588,Z4548,(R (R Z7551 u88 88) u104 104),Z588⟩,⟨Z1491,(R (R Z5313 u26 26) u90 90),Z1491,Z1491⟩,⟨(R u36 Z2667 36),Z6274,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3495,(R Z6947 u88 88),Z3495,Z3495⟩⟩,⟨⟨Z934,Z4786,(R Z7748 u104 104),Z934⟩,⟨(R Z1813 u100 100),(R Z5463 u126 126),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2863,(R Z6543 u104 104),Z2863,Z2863⟩,⟨Z3718,Z7108,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4048 u126 126),(R Z7243 u82 82),(R u36 Z161 36)⟩,⟨Z1096,(R Z4963 u76 76),Z1096,Z1096⟩,⟨(R (R Z2134 u106 106) u109 109),(R (R Z5845 u106 106) u109 109),(R (R Z2134 u106 106) u109 109),(R (R Z2134 u106 106) u109 109)⟩,⟨Z3105,(R (R (R Z6757 u68 68) u82 82) u104 104),Z3105,Z3105⟩⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),(R (R Z4372 u26 26) u90 90),Z7458,(R (R (R Z404 u68 68) u88 88) u104 104)⟩,⟨Z1366,(R Z5145 u78 78),Z1366,Z1366⟩,⟨(R u113 Z2531 113),Z6094,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 (R u112 Z3298 112) 127),(R Z6855 u68 68),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨(R Z693 u46 46),(R Z4668 u106 106),Z7631,(R Z693 u46 46)⟩,⟨Z1520,(R (R (R Z5335 u26 26) u90 90) u109 109),Z1520,Z1520⟩,⟨(R u49 Z2701 49),Z6342,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3555,Z6980,Z3555,Z3555⟩⟩,⟨⟨Z971,(R (R Z4815 u26 26) u90 90),(R Z7781 u104 104),Z971⟩,⟨(R u36 Z1831 36),(R (R (R Z5514 u26 26) u90 90) u106 106),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R Z2907 u88 88),(R Z6602 u104 104),(R Z2907 u88 88),(R Z2907 u88 88)⟩,⟨Z3794,Z7131,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3854,Z7166,(R u1 Z18 1)⟩,⟨Z995,(R Z4858 u126 126),Z995,Z995⟩,⟨(R u102 Z1901 102),(R (R Z5563 u26 26) u90 90),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2961,Z6670,Z2961,Z2961⟩⟩,⟨⟨Z268,(R Z4146 u78 78),(R (R Z7277 u82 82) u104 104),Z268⟩,⟨(R Z1179 u88 88),(R (R Z5005 u76 76) u106 106),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2224,(R Z5966 u68 68),Z2224,Z2224⟩,⟨(R u63 Z3127 63),(R (R Z6793 u68 68) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z480 u26 26),Z4424,(R Z7511 u88 88),(R Z480 u26 26)⟩,⟨Z1412,(R Z5215 u106 106),Z1412,Z1412⟩,⟨(R u113 Z2568 113),Z6166,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3397,(R Z6894 u104 104),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z752 79),(R Z4738 u76 76),Z7681,(R u79 Z752 79)⟩,⟨Z1630,(R Z5401 u106 106),Z1630,Z1630⟩,⟨(R Z2776 u38 38),Z6411,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3632,Z7034,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z35,Z3879,(R Z7192 u82 82),Z35⟩,⟨Z1053,(R (R (R (R Z4907 u26 26) u76 76) u78 78) u90 90),Z1053,Z1053⟩,⟨Z1993,Z5587,Z1993,Z1993⟩,⟨(R u63 Z3024 63),(R Z6722 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4212,Z7334,(R u15 Z320 15)⟩,⟨Z1197,(R (R Z5072 u78 78) u126 126),Z1197,Z1197⟩,⟨Z2258,(R Z6010 u68 68),Z2258,Z2258⟩,⟨(R u63 Z3234 63),(R Z6820 u68 68),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4494 u109 109),(R (R Z7532 u88 88) u104 104),(R u79 Z551 79)⟩,⟨Z1447,Z5260,Z1447,Z1447⟩,⟨(R u113 Z2623 113),(R Z6214 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3456,(R Z6925 u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4767 u78 78) u126 126),Z7722,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5432,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2826 63),(R Z6506 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3680,Z7080,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3996 u26 26) u90 90),(R (R Z7220 u82 82) u104 104),(R u1 Z91 1)⟩,⟨Z1084,(R (R (R Z4938 u26 26) u76 76) u90 90),Z1084,Z1084⟩,⟨(R (R Z2054 u38 38) u48 48),(R Z5736 u106 106),(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨Z3085,(R Z6745 u68 68),Z3085,Z3085⟩⟩,⟨⟨Z365,(R (R Z4314 u26 26) u90 90),Z7423,Z365⟩,⟨Z1273,(R (R Z5101 u78 78) u126 126),Z1273,Z1273⟩,⟨(R u49 Z2511 49),Z6058,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3259 127),(R Z6838 u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z618,(R Z4624 u106 106),(R Z7559 u88 88),Z618⟩,⟨Z1497,Z5319,Z1497,Z1497⟩,⟨Z2682,(R Z6294 u88 88),Z2682,Z2682⟩,⟨Z3510,(R (R Z6952 u88 88) u104 104),Z3510,Z3510⟩⟩,⟨⟨Z940,Z4796,(R Z7753 u104 104),Z940⟩,⟨(R u36 Z1819 36),(R Z5491 u106 106),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2875,Z6558,Z2875,Z2875⟩,⟨Z3733,Z7113,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4070 u76 76),(R (R Z7250 u82 82) u104 104),(R u1 Z200 1)⟩,⟨Z1122,(R (R (R Z4967 u26 26) u76 76) u90 90),Z1122,Z1122⟩,⟨Z2140,(R Z5866 u109 109),Z2140,Z2140⟩,⟨Z3109,(R (R Z6763 u68 68) u82 82),Z3109,Z3109⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4380 u26 26) u90 90),(R Z7471 u104 104),(R u1 Z411 1)⟩,⟨Z1371,(R (R Z5178 u78 78) u109 109),Z1371,Z1371⟩,⟨(R u113 Z2535 113),Z6106,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3318,(R (R Z6863 u68 68) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R Z697 u46 46),Z4684,(R Z7636 u104 104),(R Z697 u46 46)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u126 126),Z5341,(R (R (R Z1549 u78 78) u90 90) u126 126),(R (R (R Z1549 u78 78) u90 90) u126 126)⟩,⟨(R u49 Z2717 49),(R Z6358 u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3575,(R Z6985 u104 104),Z3575,Z3575⟩⟩,⟨⟨Z975,(R (R Z4823 u26 26) u90 90),(R Z7798 u104 104),Z975⟩,⟨(R u36 Z1835 36),(R (R Z5519 u26 26) u90 90),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R (R Z2911 u88 88) u104 104),Z6619,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩,⟨Z3813,(R Z7138 u104 104),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R Z7173 u82 82),(R u65 Z22 65)⟩,⟨(R (R (R Z1019 u68 68) u82 82) u88 88),(R Z4882 u126 126),(R (R (R Z1019 u68 68) u82 82) u88 88),(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,⟨(R u102 Z1957 102),(R (R (R (R Z5567 u26 26) u90 90) u106 106) u109 109),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2976,Z6703,Z2976,Z2976⟩⟩,⟨⟨(R Z273 u38 38),(R (R Z4164 u78 78) u106 106),(R Z7290 u82 82),(R Z273 u38 38)⟩,⟨Z1185,(R (R Z5031 u76 76) u109 109),Z1185,Z1185⟩,⟨(R Z2237 u111 111),(R Z5982 u68 68),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u127 Z3165 127),(R (R Z6797 u68 68) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z485 u26 26),Z4440,(R Z7517 u88 88),(R Z485 u26 26)⟩,⟨(R Z1418 u26 26),(R (R Z5222 u26 26) u90 90),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u113 Z2573 113),(R (R Z6178 u82 82) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3418,(R (R Z6903 u82 82) u88 88),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4746 u76 76) u109 109),Z7694,(R u15 Z760 15)⟩,⟨(R Z1653 u88 88),Z5415,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u102 Z2782 102),Z6430,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3641,(R (R Z7039 u82 82) u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3883,(R Z7199 u82 82),(R u1 Z39 1)⟩,⟨Z1071,(R (R (R Z4920 u76 76) u78 78) u126 126),Z1071,Z1071⟩,⟨Z2003,Z5605,Z2003,Z2003⟩,⟨(R u63 Z3037 63),(R Z6729 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4247,Z7351,(R u79 Z335 79)⟩,⟨Z1201,(R Z5077 u78 78),Z1201,Z1201⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),(R Z6022 u68 68),(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,⟨(R u63 Z3239 63),(R Z6824 u68 68),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z562 u76 76),Z4524,(R Z7538 u88 88),(R Z562 u76 76)⟩,⟨Z1471,Z5265,Z1471,Z1471⟩,⟨(R u113 Z2634 113),(R Z6230 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3463,Z6935,Z3463,Z3463⟩⟩,⟨⟨(R Z885 u26 26),Z4773,(R Z7734 u104 104),(R Z885 u26 26)⟩,⟨(R u102 Z1757 102),(R Z5442 u126 126),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u127 Z2841 127),Z6526,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3694,(R Z7085 u88 88),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4004,(R Z7229 u82 82),(R u65 Z127 65)⟩,⟨Z1088,(R (R Z4947 u76 76) u109 109),Z1088,Z1088⟩,⟨Z2105,(R Z5751 u126 126),Z2105,Z2105⟩,⟨Z3092,(R (R Z6749 u68 68) u82 82),Z3092,Z3092⟩⟩,⟨⟨Z375,Z4328,(R Z7437 u104 104),Z375⟩,⟨(R Z1282 u90 90),(R (R (R Z5107 u26 26) u78 78) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u49 Z2518 49),Z6070,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3266 63),(R Z6843 u68 68),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4632 u109 109),(R Z7566 u88 88),(R u15 Z633 15)⟩,⟨Z1503,Z5325,Z1503,Z1503⟩,⟨Z2691,Z6311,Z2691,Z2691⟩,⟨Z3525,(R Z6958 u88 88),Z3525,Z3525⟩⟩,⟨⟨Z951,Z4800,Z7761,Z951⟩,⟨(R u36 Z1823 36),(R Z5500 u109 109),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2881,Z6566,Z2881,Z2881⟩,⟨Z3741,Z7118,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4098 u76 76),(R Z7256 u82 82),(R u1 Z213 1)⟩,⟨(R (R Z1128 u82 82) u88 88),(R (R (R Z4973 u26 26) u76 76) u90 90),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2150,(R Z5899 u88 88),Z2150,Z2150⟩,⟨Z3113,(R Z6770 u68 68),Z3113,Z3113⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4396 u26 26) u90 90) u106 106),(R Z7490 u88 88),(R u65 Z434 65)⟩,⟨Z1389,Z5195,Z1389,Z1389⟩,⟨(R u113 Z2540 113),Z6126,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3325,(R (R Z6868 u68 68) u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z731 15),(R Z4698 u109 109),Z7647,(R u15 Z731 15)⟩,⟨Z1553,Z5350,Z1553,Z1553⟩,⟨(R u113 Z2732 113),(R Z6370 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3586,Z6999,Z3586,Z3586⟩⟩,⟨⟨Z979,(R Z4831 u106 106),Z7807,Z979⟩,⟨(R u36 Z1839 36),(R (R (R Z5525 u26 26) u90 90) u106 106),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u49 Z2921 49),(R Z6631 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3826,Z7144,Z3826,Z3826⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3831,(R Z7153 u104 104),(R u1 Z4 1)⟩,⟨Z984,(R Z4848 u126 126),(R Z7830 u104 104),Z984⟩,⟨Z1885,(R (R (R Z5535 u26 26) u90 90) u106 106),Z1885,Z1885⟩,⟨(R u113 Z2946 113),(R Z6646 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4126 u78 78),(R Z7264 u82 82),(R u65 Z232 65)⟩,⟨Z1154,(R Z4980 u76 76),Z1154,Z1154⟩,⟨Z2189,Z5935,Z2189,Z2189⟩,⟨Z3118,(R Z6781 u68 68),Z3118,Z3118⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4409 u26 26) u90 90),(R Z7503 u88 88),(R u65 Z447 65)⟩,⟨Z1399,(R Z5203 u109 109),Z1399,Z1399⟩,⟨(R u49 Z2545 49),(R Z6143 u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3372,(R Z6882 u68 68),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z743 79),(R Z4726 u126 126),(R Z7667 u104 104),(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5367,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2745 113),(R Z6382 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3614,(R Z7009 u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3868,(R (R Z7181 u82 82) u104 104),(R u65 Z27 65)⟩,⟨Z1027,(R Z4895 u109 109),Z1027,Z1027⟩,⟨(R u110 (R u102 Z1968 102) 110),(R (R Z5574 u26 26) u90 90),(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,⟨(R (R Z3012 u106 106) u126 126),(R Z6713 u68 68),(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4186 u78 78) u126 126),(R Z7308 u88 88),(R u102 Z292 102)⟩,⟨Z1190,(R Z5045 u76 76),Z1190,Z1190⟩,⟨(R u36 Z2244 36),(R Z5998 u68 68),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3199,(R (R Z6803 u68 68) u88 88),Z3199,Z3199⟩⟩,⟨⟨(R (R (R Z510 u78 78) u90 90) u106 106),Z4458,(R (R Z7524 u88 88) u104 104),(R (R (R Z510 u78 78) u90 90) u106 106)⟩,⟨Z1438,(R (R Z5232 u26 26) u90 90),Z1438,Z1438⟩,⟨(R u49 Z2598 49),(R Z6195 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3436,(R (R Z6910 u82 82) u104 104),Z3436,Z3436⟩⟩,⟨⟨(R u79 Z792 79),(R Z4753 u78 78),Z7702,(R u79 Z792 79)⟩,⟨Z1659,(R (R Z5420 u26 26) u90 90),Z1659,Z1659⟩,⟨(R u102 Z2795 102),Z6462,(R u102 Z2795 102),(R u102 Z2795 102)⟩,⟨Z3656,(R Z7050 u82 82),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3951,(R (R Z7205 u82 82) u88 88),(R u1 Z44 1)⟩,⟨Z1077,(R Z4926 u76 76),Z1077,Z1077⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z5725 u106 106),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u127 Z3056 127),(R Z6737 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4264,(R Z7400 u88 88),(R u79 Z346 79)⟩,⟨Z1208,(R (R (R Z5088 u26 26) u78 78) u90 90),Z1208,Z1208⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6031,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3249 127),(R Z6830 u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z585,(R Z4536 u109 109),(R (R Z7547 u88 88) u104 104),Z585⟩,⟨Z1482,(R Z5304 u109 109),Z1482,Z1482⟩,⟨(R u36 Z2661 36),Z6254,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3489,Z6943,Z3489,Z3489⟩⟩,⟨⟨Z917,(R Z4783 u126 126),Z7740,Z917⟩,⟨Z1791,(R Z5459 u109 109),Z1791,Z1791⟩,⟨(R u127 Z2852 127),Z6539,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3706,(R Z7093 u88 88),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z158,Z4028,(R Z7238 u82 82),Z158⟩,⟨Z1093,(R Z4953 u76 76),Z1093,Z1093⟩,⟨(R (R Z2130 u106 106) u109 109),(R (R Z5838 u106 106) u109 109),(R (R Z2130 u106 106) u109 109),(R (R Z2130 u106 106) u109 109)⟩,⟨Z3099,(R (R Z6754 u68 68) u82 82),Z3099,Z3099⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4362,Z7450,(R (R Z401 u68 68) u104 104)⟩,⟨Z1341,(R Z5116 u78 78),Z1341,Z1341⟩,⟨(R u113 Z2528 113),Z6082,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3295 127),(R Z6851 u68 68),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z682,(R (R Z4656 u106 106) u109 109),Z7611,Z682⟩,⟨Z1514,(R (R Z5332 u26 26) u90 90),Z1514,Z1514⟩,⟨(R Z2698 u100 100),Z6330,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3546,Z6973,Z3546,Z3546⟩⟩,⟨⟨Z967,(R Z4812 u126 126),(R Z7777 u104 104),Z967⟩,⟨(R u36 Z1828 36),(R (R Z5509 u26 26) u90 90),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2886,Z6590,Z2886,Z2886⟩,⟨Z3771,Z7127,Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3847,Z7158,(R u1 Z8 1)⟩,⟨Z988,(R Z4854 u109 109),Z7852,Z988⟩,⟨(R Z1896 u38 38),(R (R Z5540 u26 26) u90 90),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2955 113),Z6663,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z247,(R (R (R Z4136 u26 26) u78 78) u90 90),(R (R Z7273 u82 82) u104 104),Z247⟩,⟨Z1171,(R Z4999 u76 76),Z1171,Z1171⟩,⟨Z2214,(R Z5959 u68 68),Z2214,Z2214⟩,⟨Z3122,(R (R Z6786 u68 68) u104 104),Z3122,Z3122⟩⟩,⟨⟨Z459,(R (R (R Z4418 u26 26) u90 90) u126 126),(R Z7507 u88 88),Z459⟩,⟨Z1403,(R (R Z5208 u26 26) u90 90),Z1403,Z1403⟩,⟨(R u49 Z2549 49),Z6159,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3392,Z6889,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z748 79),(R Z4735 u76 76),Z7673,(R u79 Z748 79)⟩,⟨Z1606,(R Z5390 u106 106),Z1606,Z1606⟩,⟨Z2768,(R Z6398 u88 88),Z2768,Z2768⟩,⟨Z3618,(R Z7020 u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3876,(R (R Z7188 u82 82) u88 88),(R u65 Z31 65)⟩,⟨Z1048,(R Z4902 u126 126),Z1048,Z1048⟩,⟨Z1977,(R (R Z5584 u26 26) u90 90),Z1977,Z1977⟩,⟨(R (R (R Z3016 u90 90) u106 106) u126 126),(R Z6719 u68 68),(R (R (R Z3016 u90 90) u106 106) u126 126),(R (R (R Z3016 u90 90) u106 106) u126 126)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4198 u26 26) u90 90),(R Z7318 u88 88),(R u15 Z308 15)⟩,⟨Z1194,(R (R (R Z5059 u26 26) u78 78) u90 90),Z1194,Z1194⟩,⟨Z2252,(R Z6006 u68 68),Z2252,Z2252⟩,⟨(R Z3203 u46 46),(R Z6817 u68 68),(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R u15 Z519 15),Z4484,(R Z7529 u88 88),(R u15 Z519 15)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5245,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2610 49),(R (R Z6207 u82 82) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3452,(R Z6916 u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4757 u78 78),(R Z7715 u104 104),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5428 u26 26) u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 Z2814 63),Z6490,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3666,Z7059,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3988,(R (R Z7212 u82 82) u88 88),(R u65 Z70 65)⟩,⟨Z1081,(R Z4935 u76 76),Z1081,Z1081⟩,⟨(R u36 Z2037 36),(R Z5731 u126 126),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u127 Z3063 127),(R (R Z6741 u68 68) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z356,Z4292,(R Z7406 u88 88),Z356⟩,⟨(R Z1257 u26 26),(R (R Z5097 u78 78) u109 109),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),(R Z6046 u88 88),(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨(R u127 Z3254 127),(R Z6834 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z589,(R Z4552 u126 126),(R Z7555 u88 88),Z589⟩,⟨Z1494,Z5314,Z1494,Z1494⟩,⟨Z2669,Z6282,Z2669,Z2669⟩,⟨Z3496,(R Z6948 u88 88),Z3496,Z3496⟩⟩,⟨⟨Z935,Z4788,(R Z7749 u104 104),Z935⟩,⟨(R Z1814 u100 100),Z5485,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2871,Z6546,Z2871,Z2871⟩,⟨Z3719,Z7109,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z162,(R Z4064 u76 76),(R Z7245 u82 82),Z162⟩,⟨Z1110,(R Z4964 u76 76),Z1110,Z1110⟩,⟨(R Z2135 u109 109),(R Z5854 u109 109),(R Z2135 u109 109),(R Z2135 u109 109)⟩,⟨Z3106,(R (R Z6759 u68 68) u82 82),Z3106,Z3106⟩⟩,⟨⟨(R (R (R Z405 u68 68) u88 88) u104 104),(R (R Z4374 u26 26) u90 90),Z7459,(R (R (R Z405 u68 68) u88 88) u104 104)⟩,⟨Z1367,(R Z5146 u78 78),Z1367,Z1367⟩,⟨(R u113 Z2532 113),Z6098,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3299 127),(R (R Z6856 u68 68) u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R Z694 u46 46),(R (R Z4672 u106 106) u126 126),Z7632,(R Z694 u46 46)⟩,⟨(R Z1522 u26 26),(R (R Z5337 u26 26) u90 90),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u49 Z2705 49),Z6346,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3559,Z6982,Z3559,Z3559⟩⟩,⟨⟨Z972,(R (R Z4818 u26 26) u90 90),Z7786,Z972⟩,⟨(R u36 Z1832 36),(R (R Z5515 u26 26) u90 90),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z6603 u104 104),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,⟨Z3795,Z7132,Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3858,Z7170,(R u65 Z19 65)⟩,⟨Z1005,(R Z4878 u109 109),Z1005,Z1005⟩,⟨(R Z1923 u109 109),(R (R Z5564 u26 26) u90 90),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨Z2965,Z6679,Z2965,Z2965⟩⟩,⟨⟨(R Z270 u38 38),(R Z4148 u78 78),(R Z7281 u82 82),(R Z270 u38 38)⟩,⟨(R Z1180 u88 88),(R Z5009 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2225,(R Z5970 u68 68),Z2225,Z2225⟩,⟨(R u63 Z3128 63),(R (R Z6794 u68 68) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z482 u26 26),Z4426,(R Z7512 u88 88),(R Z482 u26 26)⟩,⟨Z1413,Z5219,Z1413,Z1413⟩,⟨(R u113 Z2569 113),Z6167,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3399,Z6899,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z754 79),(R Z4740 u76 76),Z7688,(R u79 Z754 79)⟩,⟨Z1631,(R (R Z5402 u106 106) u126 126),Z1631,Z1631⟩,⟨(R Z2777 u38 38),(R Z6422 u104 104),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3635,Z7036,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3880,(R Z7193 u82 82),(R u1 Z36 1)⟩,⟨Z1063,(R (R Z4909 u76 76) u78 78),Z1063,Z1063⟩,⟨Z1998,Z5600,Z1998,Z1998⟩,⟨(R u63 Z3025 63),(R Z6723 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4224,(R Z7336 u104 104),(R u79 Z328 79)⟩,⟨Z1198,(R Z5073 u78 78),Z1198,Z1198⟩,⟨(R u36 Z2262 36),(R Z6011 u68 68),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨(R u63 Z3235 63),(R Z6821 u68 68),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4502,(R Z7534 u88 88),(R u79 Z555 79)⟩,⟨Z1452,(R Z5261 u106 106),Z1452,Z1452⟩,⟨(R u113 Z2624 113),(R Z6222 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3458,Z6930,Z3458,Z3458⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4768,Z7724,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5436 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2834 127),Z6510,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3683,Z7081,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3998,(R Z7226 u82 82),(R u1 Z92 1)⟩,⟨Z1085,(R Z4939 u76 76),Z1085,Z1085⟩,⟨Z2083,(R (R Z5737 u106 106) u126 126),Z2083,Z2083⟩,⟨Z3086,(R Z6746 u68 68),Z3086,Z3086⟩⟩,⟨⟨Z366,(R (R Z4316 u26 26) u90 90),Z7425,Z366⟩,⟨Z1274,(R (R (R Z5102 u26 26) u78 78) u90 90),Z1274,Z1274⟩,⟨(R u49 Z2512 49),Z6062,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3261 127),(R Z6839 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4626,(R Z7560 u88 88),(R u15 Z620 15)⟩,⟨Z1499,(R Z5320 u106 106),Z1499,Z1499⟩,⟨Z2684,Z6302,Z2684,Z2684⟩,⟨Z3517,(R Z6954 u88 88),Z3517,Z3517⟩⟩,⟨⟨Z941,Z4797,Z7754,Z941⟩,⟨(R u36 Z1820 36),(R Z5492 u106 106),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2878,Z6559,Z2878,Z2878⟩,⟨Z3735,Z7115,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4080 u76 76),(R Z7252 u82 82),(R u1 Z201 1)⟩,⟨(R (R Z1123 u82 82) u88 88),(R (R (R Z4968 u26 26) u76 76) u90 90),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2144,(R (R Z5867 u109 109) u126 126),Z2144,Z2144⟩,⟨Z3110,(R (R Z6765 u68 68) u88 88),Z3110,Z3110⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4390 u26 26) u90 90),(R Z7472 u104 104),(R u1 Z414 1)⟩,⟨Z1375,(R (R Z5185 u78 78) u109 109),Z1375,Z1375⟩,⟨(R u113 Z2536 113),Z6110,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3320,(R (R Z6864 u68 68) u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z726 15),(R Z4690 u126 126),Z7641,(R u15 Z726 15)⟩,⟨(R (R Z1550 u78 78) u126 126),Z5344,(R (R Z1550 u78 78) u126 126),(R (R Z1550 u78 78) u126 126)⟩,⟨(R u49 Z2719 49),(R Z6362 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3578,Z6989,Z3578,Z3578⟩⟩,⟨⟨Z976,(R (R Z4824 u26 26) u90 90),(R Z7800 u104 104),Z976⟩,⟨(R u36 Z1836 36),(R (R (R Z5520 u26 26) u90 90) u126 126),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2912,Z6626,Z2912,Z2912⟩,⟨Z3816,Z7139,Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3862,(R (R Z7174 u82 82) u88 88),(R u65 Z23 65)⟩,⟨(R (R Z1021 u68 68) u88 88),(R (R Z4884 u106 106) u109 109),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨(R u110 (R u102 Z1958 102) 110),(R (R (R Z5569 u26 26) u90 90) u106 106),(R u110 (R u102 Z1958 102) 110),(R u110 (R u102 Z1958 102) 110)⟩,⟨Z2977,Z6706,Z2977,Z2977⟩⟩,⟨⟨(R u102 Z277 102),(R Z4166 u78 78),(R Z7291 u82 82),(R u102 Z277 102)⟩,⟨Z1186,(R (R Z5036 u76 76) u106 106),Z1186,Z1186⟩,⟨(R Z2238 u111 111),(R Z5990 u68 68),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R (R Z3175 u109 109) u126 126),(R (R Z6798 u68 68) u88 88),(R (R Z3175 u109 109) u126 126),(R (R Z3175 u109 109) u126 126)⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R Z4442 u106 106),(R Z7519 u88 88),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨(R Z1420 u26 26),(R (R Z5223 u26 26) u90 90),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u113 Z2575 113),(R Z6182 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3420,(R Z6905 u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z761 15),(R Z4748 u76 76),Z7695,(R u15 Z761 15)⟩,⟨(R Z1654 u88 88),(R Z5416 u126 126),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2783,Z6438,Z2783,Z2783⟩,⟨Z3642,(R Z7041 u82 82),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3885,(R Z7200 u82 82),(R u1 Z40 1)⟩,⟨Z1072,(R Z4921 u76 76),Z1072,Z1072⟩,⟨Z2015,Z5606,Z2015,Z2015⟩,⟨(R u127 Z3045 127),(R (R Z6731 u68 68) u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4254,(R Z7355 u104 104),(R u79 Z340 79)⟩,⟨Z1202,(R (R Z5083 u78 78) u109 109),Z1202,Z1202⟩,⟨(R Z2318 u46 46),(R Z6023 u68 68),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u63 Z3241 63),(R Z6826 u68 68),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z577,(R Z4526 u106 106),(R (R Z7539 u88 88) u104 104),Z577⟩,⟨Z1478,Z5266,Z1478,Z1478⟩,⟨(R u113 Z2635 113),(R Z6231 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3464,Z6936,Z3464,Z3464⟩⟩,⟨⟨(R Z886 u26 26),Z4776,Z7735,(R Z886 u26 26)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5453 u126 126),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u127 Z2846 127),Z6530,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3697,(R Z7086 u88 88),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4008,(R (R Z7231 u82 82) u104 104),(R u65 Z128 65)⟩,⟨Z1089,(R Z4949 u76 76),Z1089,Z1089⟩,⟨Z2107,(R (R Z5818 u106 106) u109 109),Z2107,Z2107⟩,⟨Z3093,(R (R (R Z6750 u68 68) u82 82) u88 88),Z3093,Z3093⟩⟩,⟨⟨Z377,Z4340,Z7441,Z377⟩,⟨(R Z1283 u90 90),(R (R (R (R Z5108 u26 26) u78 78) u90 90) u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u49 Z2524 49),(R Z6074 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3268 63),(R Z6845 u68 68),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4648 u126 126),Z7577,(R u15 Z634 15)⟩,⟨Z1504,(R Z5326 u126 126),Z1504,Z1504⟩,⟨(R Z2694 u100 100),Z6314,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3536,(R Z6964 u104 104),Z3536,Z3536⟩⟩,⟨⟨Z960,Z4802,Z7762,Z960⟩,⟨(R u36 Z1824 36),(R Z5501 u109 109),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2882,Z6567,Z2882,Z2882⟩,⟨Z3756,Z7120,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4100 u76 76),(R (R Z7258 u82 82) u104 104),(R u65 Z221 65)⟩,⟨Z1129,(R (R (R (R Z4974 u26 26) u76 76) u90 90) u109 109),Z1129,Z1129⟩,⟨Z2151,Z5903,Z2151,Z2151⟩,⟨Z3114,(R (R Z6772 u68 68) u104 104),Z3114,Z3114⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4398 u26 26) u90 90),(R (R Z7494 u88 88) u104 104),(R u65 Z437 65)⟩,⟨Z1390,Z5197,Z1390,Z1390⟩,⟨Z2541,Z6130,Z2541,Z2541⟩,⟨Z3326,(R Z6873 u68 68),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z734 15),(R Z4699 u109 109),Z7649,(R u15 Z734 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5351 u126 126),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2733 113),(R Z6371 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3589,Z7000,Z3589,Z3589⟩⟩,⟨⟨Z980,Z4835,(R Z7822 u104 104),Z980⟩,⟨(R u36 Z1842 36),(R (R Z5529 u26 26) u90 90),(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨(R u49 Z2930 49),(R Z6634 u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3827,(R Z7145 u104 104),Z3827,Z3827⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3832,(R Z7155 u104 104),(R u1 Z5 1)⟩,⟨Z985,Z4851,(R Z7831 u104 104),Z985⟩,⟨(R Z1892 u38 38),(R (R Z5536 u26 26) u90 90),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2947 113),(R Z6647 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4130 u78 78),(R (R Z7265 u82 82) u104 104),(R u65 Z237 65)⟩,⟨Z1155,(R Z4989 u76 76),Z1155,Z1155⟩,⟨Z2209,(R Z5954 u68 68),Z2209,Z2209⟩,⟨Z3119,(R Z6782 u68 68),Z3119,Z3119⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4410 u26 26) u90 90),(R Z7504 u88 88),(R u65 Z449 65)⟩,⟨Z1400,Z5205,Z1400,Z1400⟩,⟨(R u49 Z2546 49),Z6146,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3375,(R Z6883 u68 68),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z744 79),(R Z4728 u126 126),(R Z7668 u104 104),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5370,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2750,(R Z6390 u88 88),Z2750,Z2750⟩,⟨Z3615,(R Z7016 u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3873,(R Z7183 u82 82),(R u65 Z28 65)⟩,⟨Z1044,(R Z4896 u109 109),Z1044,Z1044⟩,⟨(R u102 Z1969 102),(R (R (R Z5578 u26 26) u90 90) u109 109),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R Z3013 u90 90) u126 126),(R (R Z6714 u68 68) u82 82),(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4188 u78 78) u126 126),(R Z7310 u88 88),(R Z294 u78 78)⟩,⟨Z1191,(R (R Z5048 u76 76) u109 109),Z1191,Z1191⟩,⟨Z2246,(R Z5999 u68 68),Z2246,Z2246⟩,⟨(R Z3200 u46 46),(R (R Z6804 u68 68) u88 88),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R (R (R (R Z511 u76 76) u78 78) u90 90) u106 106),Z4460,(R Z7525 u88 88),(R (R (R (R Z511 u76 76) u78 78) u90 90) u106 106)⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R Z5233 u26 26) u90 90),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u49 Z2607 49),(R Z6198 u82 82),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3437,(R Z6912 u82 82),Z3437,Z3437⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R (R (R Z4754 u26 26) u78 78) u90 90),Z7703,(R u112 (R u79 Z793 79) 112)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5423 u26 26) u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u102 Z2798 102),(R Z6467 u104 104),(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3660,(R Z7051 u82 82),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3955 u109 109),(R (R Z7206 u82 82) u88 88),(R u1 Z45 1)⟩,⟨Z1078,(R Z4929 u76 76),Z1078,Z1078⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z5727 u109 109),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u127 Z3057 127),(R Z6738 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z349,Z4270,(R Z7401 u88 88),Z349⟩,⟨Z1235,(R Z5089 u78 78),Z1235,Z1235⟩,⟨(R u112 (R u110 Z2492 110) 112),(R Z6034 u82 82),(R u112 (R u110 Z2492 110) 112),(R u112 (R u110 Z2492 110) 112)⟩,⟨(R u127 Z3250 127),(R Z6831 u68 68),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z586,Z4544,(R (R Z7549 u88 88) u104 104),Z586⟩,⟨Z1483,Z5310,Z1483,Z1483⟩,⟨(R u36 Z2664 36),Z6255,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3491,Z6944,Z3491,Z3491⟩⟩,⟨⟨Z922,Z4784,(R Z7741 u104 104),Z922⟩,⟨Z1808,Z5461,Z1808,Z1808⟩,⟨Z2855,(R Z6541 u104 104),Z2855,Z2855⟩,⟨Z3715,(R Z7094 u88 88),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4030 u109 109),(R Z7239 u82 82),(R u36 Z159 36)⟩,⟨Z1094,(R Z4955 u76 76),Z1094,Z1094⟩,⟨(R (R Z2131 u106 106) u109 109),(R Z5841 u106 106),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨Z3100,(R (R Z6755 u68 68) u82 82),Z3100,Z3100⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),Z4364,Z7451,(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨Z1343,(R Z5127 u78 78),Z1343,Z1343⟩,⟨(R u113 Z2529 113),Z6090,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 (R u112 Z3296 112) 127),(R Z6853 u68 68),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨Z688,(R Z4662 u106 106),(R Z7617 u104 104),Z688⟩,⟨Z1515,(R (R (R Z5333 u26 26) u90 90) u106 106),Z1515,Z1515⟩,⟨(R Z2699 u100 100),Z6338,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3547,(R Z6975 u104 104),Z3547,Z3547⟩⟩,⟨⟨Z969,(R (R Z4813 u26 26) u90 90),(R Z7779 u104 104),Z969⟩,⟨(R u36 Z1829 36),(R (R Z5510 u26 26) u90 90),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2896,Z6591,Z2896,Z2896⟩,⟨Z3773,Z7128,Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3848,Z7162,(R u1 Z9 1)⟩,⟨Z989,Z4856,Z989,Z989⟩,⟨Z1897,(R (R (R Z5541 u26 26) u90 90) u126 126),Z1897,Z1897⟩,⟨(R u113 Z2956 113),Z6666,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z249,(R Z4138 u78 78),(R (R Z7275 u82 82) u104 104),Z249⟩,⟨(R Z1176 u88 88),(R (R Z5001 u76 76) u126 126),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2217,(R (R Z5962 u68 68) u82 82),Z2217,Z2217⟩,⟨Z3123,(R Z6790 u68 68),Z3123,Z3123⟩⟩,⟨⟨Z466,(R (R (R Z4420 u26 26) u90 90) u126 126),(R Z7509 u88 88),Z466⟩,⟨Z1404,Z5211,Z1404,Z1404⟩,⟨(R u49 Z2550 49),Z6162,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3394,Z6890,Z3394,Z3394⟩⟩,⟨⟨(R u79 Z749 79),(R Z4736 u76 76),Z7679,(R u79 Z749 79)⟩,⟨Z1617,(R (R Z5398 u106 106) u109 109),Z1617,Z1617⟩,⟨(R Z2774 u38 38),Z6402,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3619,(R Z7021 u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3877,(R Z7190 u82 82),(R u65 Z32 65)⟩,⟨Z1051,(R (R Z4905 u76 76) u78 78),Z1051,Z1051⟩,⟨Z1978,(R (R (R Z5585 u26 26) u90 90) u126 126),Z1978,Z1978⟩,⟨(R (R (R Z3017 u90 90) u106 106) u126 126),(R Z6720 u68 68),(R (R (R Z3017 u90 90) u106 106) u126 126),(R (R (R Z3017 u90 90) u106 106) u126 126)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4200 u26 26) u90 90),Z7331,(R u15 Z309 15)⟩,⟨Z1195,(R Z5062 u78 78),Z1195,Z1195⟩,⟨(R u36 Z2256 36),(R Z6007 u68 68),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u63 Z3232 63),(R Z6818 u68 68),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4486 u106 106),(R Z7530 u88 88),(R u15 Z531 15)⟩,⟨(R Z1445 u76 76),(R Z5246 u126 126),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u113 Z2621 113),(R Z6210 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3454,(R Z6918 u88 88),Z3454,Z3454⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4763 u78 78) u109 109),(R Z7716 u104 104),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5429 u26 26) u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 Z2815 63),Z6494,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3668,Z7065,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3992,(R (R Z7213 u82 82) u88 88),(R (R Z87 u68 68) u82 82)⟩,⟨Z1082,(R (R Z4936 u76 76) u126 126),Z1082,Z1082⟩,⟨Z2040,(R (R Z5733 u106 106) u109 109),Z2040,Z2040⟩,⟨Z3071,(R Z6742 u68 68),Z3071,Z3071⟩⟩,⟨⟨Z359,(R Z4294 u109 109),(R Z7408 u88 88),Z359⟩,⟨(R Z1259 u26 26),(R Z5099 u78 78),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u49 Z2509 49),Z6050,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3256 127),(R Z6836 u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z590,(R Z4621 u106 106),(R Z7556 u88 88),Z590⟩,⟨Z1495,Z5315,Z1495,Z1495⟩,⟨Z2678,Z6286,Z2678,Z2678⟩,⟨Z3498,(R Z6950 u88 88),Z3498,Z3498⟩⟩,⟨⟨Z938,Z4791,(R Z7751 u104 104),Z938⟩,⟨(R Z1815 u100 100),Z5486,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2872,Z6547,Z2872,Z2872⟩,⟨Z3721,Z7110,Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z194,(R (R (R Z4066 u26 26) u76 76) u90 90),(R Z7246 u82 82),Z194⟩,⟨Z1111,(R (R Z4965 u76 76) u126 126),Z1111,Z1111⟩,⟨Z2138,(R Z5855 u109 109),Z2138,Z2138⟩,⟨Z3107,(R (R Z6761 u68 68) u82 82),Z3107,Z3107⟩⟩,⟨⟨Z406,(R (R Z4376 u26 26) u90 90),(R Z7461 u104 104),Z406⟩,⟨Z1369,(R (R Z5147 u78 78) u126 126),Z1369,Z1369⟩,⟨(R u113 Z2533 113),Z6099,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 (R u112 Z3300 112) 127),(R Z6858 u68 68),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨(R Z695 u46 46),(R Z4676 u109 109),Z7633,(R Z695 u46 46)⟩,⟨Z1528,(R (R Z5338 u26 26) u90 90),Z1528,Z1528⟩,⟨(R u49 Z2706 49),(R Z6350 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3561,Z6983,Z3561,Z3561⟩⟩,⟨⟨Z973,(R (R (R Z4819 u26 26) u90 90) u106 106),Z7788,Z973⟩,⟨(R u36 Z1833 36),(R (R (R Z5516 u26 26) u90 90) u109 109),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R Z2909 u88 88) u104 104),Z6610,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,⟨Z3800,Z7134,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3859,Z7171,(R u65 Z20 65)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),Z4880,(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨(R u110 (R u102 Z1955 102) 110),(R (R (R Z5565 u26 26) u90 90) u126 126),(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,⟨Z2966,Z6682,Z2966,Z2966⟩⟩,⟨⟨(R Z271 u38 38),(R Z4160 u78 78),(R Z7284 u82 82),(R Z271 u38 38)⟩,⟨Z1183,(R Z5010 u76 76),Z1183,Z1183⟩,⟨Z2235,(R (R Z5974 u68 68) u88 88),Z2235,Z2235⟩,⟨(R u63 Z3140 63),(R (R Z6795 u68 68) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z483 u26 26),Z4428,(R Z7513 u88 88),(R Z483 u26 26)⟩,⟨Z1414,Z5220,Z1414,Z1414⟩,⟨(R u113 Z2570 113),(R Z6170 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3412,Z6900,Z3412,Z3412⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z4743 u76 76),(R Z7690 u104 104),(R (R u79 Z757 79) u111 111)⟩,⟨Z1644,(R Z5410 u109 109),Z1644,Z1644⟩,⟨(R Z2778 u38 38),(R Z6423 u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3637,(R Z7037 u82 82),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3881,(R (R Z7195 u82 82) u104 104),(R u1 Z37 1)⟩,⟨Z1064,(R (R Z4910 u76 76) u78 78),Z1064,Z1064⟩,⟨Z2001,(R Z5601 u106 106),Z2001,Z2001⟩,⟨(R u63 Z3030 63),(R (R Z6724 u68 68) u104 104),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4232,Z7340,(R u79 Z331 79)⟩,⟨Z1199,(R (R (R Z5074 u26 26) u78 78) u90 90),Z1199,Z1199⟩,⟨(R Z2265 u48 48),(R Z6018 u68 68),(R Z2265 u48 48),(R Z2265 u48 48)⟩,⟨(R u63 Z3237 63),(R (R Z6822 u68 68) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4504,(R Z7536 u88 88),(R u79 Z556 79)⟩,⟨Z1466,Z5262,Z1466,Z1466⟩,⟨(R u113 Z2632 113),(R Z6223 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3460,(R Z6932 u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4769,Z7726,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1712,Z5440,Z1712,Z1712⟩,⟨(R u127 Z2837 127),Z6514,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3684,(R Z7083 u88 88),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4000,(R Z7227 u82 82),(R u1 Z104 1)⟩,⟨Z1086,(R Z4941 u76 76),Z1086,Z1086⟩,⟨Z2084,(R Z5738 u109 109),Z2084,Z2084⟩,⟨Z3087,(R Z6747 u68 68),Z3087,Z3087⟩⟩,⟨⟨Z369,Z4320,Z7432,Z369⟩,⟨Z1277,(R (R (R Z5103 u26 26) u78 78) u90 90),Z1277,Z1277⟩,⟨(R u49 Z2514 49),Z6063,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R (R Z6841 u68 68) u104 104),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4628,(R Z7564 u88 88),(R u15 Z621 15)⟩,⟨Z1500,Z5321,Z1500,Z1500⟩,⟨Z2686,Z6306,Z2686,Z2686⟩,⟨Z3519,(R Z6956 u88 88),Z3519,Z3519⟩⟩,⟨⟨Z948,(R Z4798 u126 126),Z7758,Z948⟩,⟨(R u36 Z1821 36),(R (R Z5493 u106 106) u126 126),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2879,Z6562,Z2879,Z2879⟩,⟨Z3738,Z7116,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4092 u76 76),(R Z7254 u82 82),(R u1 Z207 1)⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R (R Z4971 u26 26) u76 76) u90 90),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2145,(R (R Z5868 u109 109) u126 126),Z2145,Z2145⟩,⟨Z3111,(R Z6767 u68 68),Z3111,Z3111⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4392 u26 26) u90 90),Z7481,(R u1 Z415 1)⟩,⟨Z1376,Z5193,Z1376,Z1376⟩,⟨(R u113 Z2537 113),(R Z6114 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3322,(R (R Z6866 u68 68) u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u15 Z727 15),(R Z4692 u126 126),Z7643,(R u15 Z727 15)⟩,⟨(R (R (R Z1551 u78 78) u90 90) u126 126),(R Z5345 u106 106),(R (R (R Z1551 u78 78) u90 90) u126 126),(R (R (R Z1551 u78 78) u90 90) u126 126)⟩,⟨(R u113 Z2727 113),(R Z6363 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3582,Z6990,Z3582,Z3582⟩⟩,⟨⟨Z977,(R (R (R Z4825 u26 26) u90 90) u126 126),(R Z7801 u104 104),Z977⟩,⟨(R u36 Z1837 36),(R (R Z5521 u26 26) u90 90),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u49 Z2914 49),Z6627,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3817,Z7140,Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3863,(R Z7176 u82 82),(R u65 Z24 65)⟩,⟨(R (R (R Z1022 u68 68) u82 82) u88 88),(R Z4886 u106 106),(R (R (R Z1022 u68 68) u82 82) u88 88),(R (R (R Z1022 u68 68) u82 82) u88 88)⟩,⟨(R u110 (R u102 Z1959 102) 110),(R (R (R Z5570 u26 26) u90 90) u106 106),(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,⟨Z2986,Z6707,Z2986,Z2986⟩⟩,⟨⟨(R u102 Z283 102),(R Z4168 u78 78),(R Z7292 u82 82),(R u102 Z283 102)⟩,⟨Z1187,(R (R (R Z5037 u76 76) u106 106) u109 109),Z1187,Z1187⟩,⟨(R Z2240 u111 111),(R Z5991 u68 68),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3182,(R (R (R Z6799 u68 68) u88 88) u104 104),Z3182,Z3182⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R Z4444 u106 106),(R Z7520 u88 88),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨Z1425,(R (R Z5224 u26 26) u90 90),Z1425,Z1425⟩,⟨(R Z2593 u82 82),(R Z6186 u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3432,(R Z6906 u82 82),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z763 15),(R Z4749 u76 76),Z7696,(R u15 Z763 15)⟩,⟨Z1655,(R Z5417 u126 126),Z1655,Z1655⟩,⟨(R u102 Z2789 102),Z6439,(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3651,(R Z7042 u82 82),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3886,(R Z7201 u82 82),(R u1 Z41 1)⟩,⟨Z1074,(R Z4922 u76 76),Z1074,Z1074⟩,⟨Z2022,(R Z5607 u126 126),Z2022,Z2022⟩,⟨(R u127 Z3049 127),(R Z6732 u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4258 u26 26) u90 90),(R Z7378 u104 104),(R u79 Z341 79)⟩,⟨Z1203,(R Z5085 u78 78),Z1203,Z1203⟩,⟨(R Z2319 u46 46),(R Z6026 u68 68),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u63 Z3242 63),(R Z6827 u68 68),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z579,(R Z4528 u106 106),(R Z7541 u88 88),Z579⟩,⟨Z1479,(R Z5267 u126 126),Z1479,Z1479⟩,⟨(R u113 Z2636 113),(R Z6238 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3465,Z6937,Z3465,Z3465⟩⟩,⟨⟨Z887,(R Z4777 u106 106),Z7736,Z887⟩,⟨Z1765,Z5456,Z1765,Z1765⟩,⟨(R u127 Z2847 127),Z6534,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3701,(R (R Z7088 u88 88) u104 104),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4022 u106 106),(R Z7233 u82 82),(R u65 Z129 65)⟩,⟨Z1090,(R Z4950 u76 76),Z1090,Z1090⟩,⟨Z2108,(R Z5823 u109 109),Z2108,Z2108⟩,⟨Z3094,(R (R Z6751 u68 68) u82 82),Z3094,Z3094⟩⟩,⟨⟨Z378,(R Z4344 u106 106),Z7442,Z378⟩,⟨(R Z1285 u90 90),(R (R (R Z5112 u26 26) u78 78) u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u113 Z2525 113),(R Z6075 u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3269 63),(R Z6846 u68 68),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4650 u106 106),(R Z7590 u104 104),(R u79 Z656 79)⟩,⟨Z1508,(R (R Z5327 u26 26) u90 90),Z1508,Z1508⟩,⟨Z2695,Z6318,Z2695,Z2695⟩,⟨Z3540,Z6970,Z3540,Z3540⟩⟩,⟨⟨Z964,(R Z4806 u106 106),Z7766,Z964⟩,⟨(R u36 Z1825 36),Z5506,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2883,Z6570,Z2883,Z2883⟩,⟨Z3763,(R Z7121 u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4116 u76 76),(R Z7260 u82 82),(R u65 Z225 65)⟩,⟨Z1130,(R (R (R Z4976 u26 26) u76 76) u90 90),Z1130,Z1130⟩,⟨Z2152,Z5907,Z2152,Z2152⟩,⟨Z3115,(R Z6774 u68 68),Z3115,Z3115⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4400 u26 26) u90 90),(R Z7500 u88 88),(R u65 Z440 65)⟩,⟨Z1392,Z5200,Z1392,Z1392⟩,⟨(R u49 Z2542 49),Z6131,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3327,(R Z6875 u68 68),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z737 15),(R Z4700 u109 109),(R Z7653 u104 104),(R u15 Z737 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5352,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2738 113),(R (R Z6374 u88 88) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3595,(R Z7002 u104 104),Z3595,Z3595⟩⟩,⟨⟨Z981,Z4836,(R Z7824 u104 104),Z981⟩,⟨(R u36 Z1843 36),(R (R Z5530 u26 26) u90 90),(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R u49 Z2932 49),(R Z6635 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3828,Z7146,Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3842,(R Z7156 u104 104),(R u1 Z6 1)⟩,⟨Z986,(R Z4852 u106 106),(R Z7832 u104 104),Z986⟩,⟨(R Z1893 u38 38),(R (R (R Z5537 u26 26) u90 90) u109 109),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2952 113),(R Z6651 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4132 u78 78),(R Z7270 u82 82),(R u65 Z238 65)⟩,⟨Z1167,(R (R Z4990 u76 76) u126 126),Z1167,Z1167⟩,⟨Z2211,(R Z5955 u68 68),Z2211,Z2211⟩,⟨Z3120,(R Z6783 u68 68),Z3120,Z3120⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4411 u26 26) u90 90),(R (R Z7505 u88 88) u104 104),(R u65 Z450 65)⟩,⟨Z1401,Z5206,Z1401,Z1401⟩,⟨(R u49 Z2547 49),Z6147,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3378,(R Z6884 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4733 u76 76) u78 78),(R Z7670 u104 104),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5371,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2753,(R Z6394 u88 88),Z2753,Z2753⟩,⟨Z3616,(R Z7017 u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3874,(R Z7185 u82 82),(R u65 Z29 65)⟩,⟨Z1045,(R (R Z4897 u109 109) u126 126),Z1045,Z1045⟩,⟨(R u110 (R u102 Z1970 102) 110),(R (R (R Z5579 u26 26) u90 90) u109 109),(R u110 (R u102 Z1970 102) 110),(R u110 (R u102 Z1970 102) 110)⟩,⟨(R (R (R Z3014 u90 90) u106 106) u126 126),(R Z6716 u68 68),(R (R (R Z3014 u90 90) u106 106) u126 126),(R (R (R Z3014 u90 90) u106 106) u126 126)⟩⟩,⟨⟨Z300,Z4190,(R (R Z7313 u88 88) u104 104),Z300⟩,⟨Z1192,(R (R Z5049 u76 76) u109 109),Z1192,Z1192⟩,⟨(R u36 Z2250 36),(R (R Z6002 u68 68) u104 104),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R Z3201 u46 46),(R (R Z6805 u68 68) u88 88),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨Z512,(R Z4466 u126 126),(R Z7526 u88 88),Z512⟩,⟨(R Z1442 u90 90),(R (R (R Z5234 u26 26) u90 90) u126 126),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u49 Z2608 49),(R Z6202 u82 82),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3439,(R Z6914 u82 82),Z3439,Z3439⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R Z4755 u78 78),(R Z7705 u104 104),(R u112 (R u79 Z794 79) 112)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5424 u26 26) u90 90) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2801 u126 126),Z6474,(R Z2801 u126 126),(R Z2801 u126 126)⟩,⟨Z3661,(R Z7052 u82 82),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3984,(R (R (R Z7208 u82 82) u88 88) u104 104),(R u65 Z66 65)⟩,⟨Z1079,(R (R Z4930 u76 76) u106 106),Z1079,Z1079⟩,⟨(R Z2029 u111 111),Z5729,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u127 Z3061 127),(R Z6739 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z353,Z4272,(R Z7402 u88 88),Z353⟩,⟨Z1247,(R Z5091 u78 78),Z1247,Z1247⟩,⟨(R u112 (R u110 Z2493 110) 112),Z6038,(R u112 (R u110 Z2493 110) 112),(R u112 (R u110 Z2493 110) 112)⟩,⟨(R u127 Z3252 127),(R (R Z6832 u68 68) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z587,Z4546,(R (R Z7550 u88 88) u104 104),Z587⟩,⟨Z1490,(R Z5311 u126 126),Z1490,Z1490⟩,⟨(R u36 Z2666 36),(R Z6266 u104 104),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3493,Z6945,Z3493,Z3493⟩⟩,⟨⟨Z924,(R (R Z4785 u26 26) u90 90),Z7747,Z924⟩,⟨(R Z1812 u100 100),Z5462,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2859,(R Z6542 u104 104),Z2859,Z2859⟩,⟨Z3716,Z7106,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4032 u109 109),(R (R Z7241 u82 82) u104 104),(R u36 Z160 36)⟩,⟨Z1095,(R (R Z4959 u76 76) u106 106),Z1095,Z1095⟩,⟨(R Z2133 u106 106),(R (R Z5844 u106 106) u109 109),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3101,(R (R Z6756 u68 68) u82 82),Z3101,Z3101⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z4370 u26 26) u90 90),(R Z7454 u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1364,(R (R Z5137 u78 78) u126 126),Z1364,Z1364⟩,⟨(R u113 Z2530 113),Z6091,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3297 127),(R Z6854 u68 68),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z692,(R Z4664 u106 106),Z7626,Z692⟩,⟨Z1516,(R (R Z5334 u26 26) u90 90),Z1516,Z1516⟩,⟨Z2700,Z6339,Z2700,Z2700⟩,⟨Z3553,Z6977,Z3553,Z3553⟩⟩,⟨⟨Z970,(R (R Z4814 u26 26) u90 90),(R Z7780 u104 104),Z970⟩,⟨(R u36 Z1830 36),(R (R Z5513 u26 26) u90 90),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R Z2906 u104 104),Z6594,(R Z2906 u104 104),(R Z2906 u104 104)⟩,⟨Z3774,(R Z7130 u104 104),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3849,Z7165,(R u1 Z12 1)⟩,⟨Z990,Z4857,Z990,Z990⟩,⟨(R u102 Z1900 102),(R (R (R Z5559 u26 26) u90 90) u106 106),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2958 113),Z6667,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z261,(R Z4142 u78 78),(R (R Z7276 u82 82) u104 104),Z261⟩,⟨(R Z1177 u88 88),(R Z5004 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2219,(R (R Z5963 u68 68) u82 82),Z2219,Z2219⟩,⟨Z3124,(R Z6791 u68 68),Z3124,Z3124⟩⟩,⟨⟨Z472,Z4422,(R Z7510 u88 88),Z472⟩,⟨Z1411,Z5214,Z1411,Z1411⟩,⟨(R u49 Z2551 49),Z6165,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3395,Z6891,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4737 u26 26) u76 76) u90 90),Z7680,(R u79 Z751 79)⟩,⟨Z1629,(R Z5400 u106 106),Z1629,Z1629⟩,⟨Z2775,Z6410,Z2775,Z2775⟩,⟨Z3620,Z7029,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3878,(R Z7191 u82 82),(R u65 Z34 65)⟩,⟨Z1052,(R (R Z4906 u76 76) u78 78),Z1052,Z1052⟩,⟨Z1989,(R (R (R Z5586 u26 26) u90 90) u126 126),Z1989,Z1989⟩,⟨(R u63 Z3023 63),(R Z6721 u68 68),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z314 15),Z4204,Z7333,(R u15 Z314 15)⟩,⟨Z1196,(R Z5070 u78 78),Z1196,Z1196⟩,⟨(R u36 Z2257 36),(R Z6009 u68 68),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨(R u63 Z3233 63),(R Z6819 u68 68),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4490,(R Z7531 u88 88),(R u79 Z550 79)⟩,⟨(R (R Z1446 u76 76) u90 90),Z5247,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u113 Z2622 113),(R Z6211 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3455,Z6921,Z3455,Z3455⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4765 u78 78),(R Z7717 u104 104),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5430 u26 26) u90 90) u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 Z2823 63),Z6502,(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3670,Z7067,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z88,(R (R Z3994 u26 26) u90 90),(R (R Z7214 u82 82) u88 88),Z88⟩,⟨Z1083,(R Z4937 u76 76),Z1083,Z1083⟩,⟨(R u36 Z2049 36),(R Z5735 u106 106),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z3084,(R Z6743 u68 68),Z3084,Z3084⟩⟩,⟨⟨Z364,Z4302,(R Z7409 u88 88),Z364⟩,⟨(R Z1260 u26 26),(R Z5100 u78 78),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u49 Z2510 49),Z6054,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3257 127),(R Z6837 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z591,(R Z4622 u106 106),(R Z7558 u88 88),Z591⟩,⟨Z1496,Z5316,Z1496,Z1496⟩,⟨Z2680,Z6290,Z2680,Z2680⟩,⟨Z3500,(R Z6951 u88 88),Z3500,Z3500⟩⟩,⟨⟨Z939,(R Z4792 u106 106),(R Z7752 u104 104),Z939⟩,⟨Z1817,(R (R Z5489 u106 106) u109 109),Z1817,Z1817⟩,⟨Z2874,Z6551,Z2874,Z2874⟩,⟨Z3729,(R Z7111 u104 104),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z4068 u26 26) u76 76) u90 90),(R Z7248 u82 82),(R u1 Z195 1)⟩,⟨Z1112,(R (R (R Z4966 u26 26) u76 76) u90 90),Z1112,Z1112⟩,⟨Z2139,(R (R Z5856 u109 109) u126 126),Z2139,Z2139⟩,⟨Z3108,(R (R Z6762 u68 68) u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4378 u26 26) u90 90),(R Z7469 u104 104),(R u1 Z408 1)⟩,⟨Z1370,(R (R Z5167 u78 78) u109 109),Z1370,Z1370⟩,⟨(R u113 Z2534 113),(R Z6102 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3317,(R Z6862 u68 68),Z3317,Z3317⟩⟩,⟨⟨(R Z696 u46 46),Z4682,Z7634,(R Z696 u46 46)⟩,⟨(R (R Z1548 u90 90) u126 126),(R (R (R Z5339 u26 26) u90 90) u126 126),(R (R Z1548 u90 90) u126 126),(R (R Z1548 u90 90) u126 126)⟩,⟨(R u49 Z2707 49),(R Z6354 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3572,Z6984,Z3572,Z3572⟩⟩,⟨⟨Z974,(R (R (R Z4821 u26 26) u90 90) u109 109),Z7794,Z974⟩,⟨(R u36 Z1834 36),(R (R Z5518 u26 26) u90 90),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R (R Z2910 u88 88) u104 104),Z6618,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,⟨Z3810,Z7136,Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,Z7172,(R u65 Z21 65)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4881,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u102 Z1956 102),(R (R (R Z5566 u26 26) u90 90) u106 106),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2971,Z6686,Z2971,Z2971⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4162 u78 78) u106 106),(R Z7285 u82 82),(R Z272 u38 38)⟩,⟨Z1184,(R (R Z5011 u76 76) u126 126),Z1184,Z1184⟩,⟨(R Z2236 u111 111),(R Z5978 u68 68),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u127 Z3163 127),(R (R Z6796 u68 68) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z484 u26 26),Z4438,(R (R Z7515 u88 88) u104 104),(R Z484 u26 26)⟩,⟨(R Z1415 u26 26),(R Z5221 u126 126),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u113 Z2572 113),(R Z6174 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3417,(R Z6902 u82 82),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4744 u76 76) u106 106),Z7692,(R u15 Z759 15)⟩,⟨Z1645,(R (R Z5411 u109 109) u126 126),Z1645,Z1645⟩,⟨(R Z2779 u38 38),Z6426,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3639,(R Z7038 u82 82),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3882,(R Z7197 u82 82),(R u1 Z38 1)⟩,⟨Z1070,(R (R Z4918 u76 76) u78 78),Z1070,Z1070⟩,⟨Z2002,Z5602,Z2002,Z2002⟩,⟨(R u63 Z3035 63),(R Z6728 u68 68),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4244,(R Z7346 u104 104),(R u79 Z334 79)⟩,⟨Z1200,(R Z5075 u78 78),Z1200,Z1200⟩,⟨(R u112 Z2274 112),(R Z6019 u68 68),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u63 Z3238 63),(R Z6823 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4510 u126 126),(R Z7537 u88 88),(R u79 Z557 79)⟩,⟨Z1468,(R Z5263 u109 109),Z1468,Z1468⟩,⟨(R u113 Z2633 113),(R Z6226 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3462,Z6934,Z3462,Z3462⟩⟩,⟨⟨Z877,(R (R Z4770 u26 26) u90 90),Z7730,Z877⟩,⟨(R Z1737 u38 38),Z5441,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u127 Z2840 127),Z6522,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3686,(R Z7084 u88 88),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4002,(R Z7228 u82 82),(R u65 Z126 65)⟩,⟨Z1087,(R (R Z4945 u76 76) u106 106),Z1087,Z1087⟩,⟨Z2104,Z5750,Z2104,Z2104⟩,⟨Z3091,(R (R Z6748 u68 68) u82 82),Z3091,Z3091⟩⟩,⟨⟨Z372,Z4324,Z7434,Z372⟩,⟨Z1280,(R (R (R Z5104 u26 26) u78 78) u90 90),Z1280,Z1280⟩,⟨(R u49 Z2515 49),Z6066,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3265 63),(R Z6842 u68 68),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4630 u109 109),(R Z7565 u88 88),(R u15 Z622 15)⟩,⟨Z1502,Z5324,Z1502,Z1502⟩,⟨Z2688,Z6310,Z2688,Z2688⟩,⟨Z3524,(R Z6957 u88 88),Z3524,Z3524⟩⟩,⟨⟨Z949,(R (R Z4799 u26 26) u90 90),Z7760,Z949⟩,⟨(R u36 Z1822 36),Z5497,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2880,Z6563,Z2880,Z2880⟩,⟨Z3739,Z7117,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z4096 u76 76) u106 106),(R Z7255 u82 82),(R u1 Z212 1)⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R (R (R Z4972 u26 26) u76 76) u90 90) u106 106),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2146,Z5879,Z2146,Z2146⟩,⟨Z3112,(R Z6769 u68 68),Z3112,Z3112⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4394 u26 26) u90 90) u106 106),Z7486,(R u1 Z426 1)⟩,⟨Z1382,(R (R Z5194 u26 26) u90 90),Z1382,Z1382⟩,⟨(R u113 Z2538 113),Z6118,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3324,(R (R Z6867 u68 68) u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z730 15),(R Z4697 u109 109),(R Z7645 u104 104),(R u15 Z730 15)⟩,⟨(R (R (R Z1552 u78 78) u90 90) u126 126),Z5346,(R (R (R Z1552 u78 78) u90 90) u126 126),(R (R (R Z1552 u78 78) u90 90) u126 126)⟩,⟨(R u113 Z2731 113),(R Z6366 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3585,(R Z6994 u104 104),Z3585,Z3585⟩⟩,⟨⟨Z978,Z4827,(R Z7802 u104 104),Z978⟩,⟨(R u36 Z1838 36),(R (R Z5524 u26 26) u90 90),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u49 Z2920 49),(R Z6630 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3823,Z7142,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3864,(R Z7177 u82 82),(R u65 Z25 65)⟩,⟨Z1023,(R Z4887 u106 106),Z1023,Z1023⟩,⟨(R u102 Z1960 102),(R (R (R (R Z5571 u26 26) u90 90) u106 106) u126 126),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2989 u26 26),Z6710,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u102 Z286 102),(R (R Z4170 u78 78) u109 109),(R Z7293 u88 88),(R u102 Z286 102)⟩,⟨Z1188,(R (R Z5040 u76 76) u106 106),Z1188,Z1188⟩,⟨(R Z2241 u111 111),(R Z5994 u68 68),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3188,(R (R Z6800 u68 68) u88 88),Z3188,Z3188⟩⟩,⟨⟨(R (R (R (R Z508 u76 76) u78 78) u90 90) u106 106),Z4448,(R Z7521 u88 88),(R (R (R (R Z508 u76 76) u78 78) u90 90) u106 106)⟩,⟨Z1427,(R (R Z5227 u26 26) u90 90),Z1427,Z1427⟩,⟨Z2594,(R Z6190 u82 82),Z2594,Z2594⟩,⟨Z3433,(R Z6907 u82 82),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4750 u76 76) u126 126),(R Z7698 u104 104),(R u15 Z764 15)⟩,⟨(R Z1656 u88 88),(R (R Z5418 u26 26) u90 90),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u102 Z2791 102),Z6442,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3652,(R (R Z7046 u82 82) u104 104),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3918 u26 26) u90 90),(R (R Z7203 u82 82) u88 88),(R u1 Z42 1)⟩,⟨Z1075,(R (R (R Z4923 u26 26) u76 76) u90 90),Z1075,Z1075⟩,⟨(R (R Z2024 u104 104) u111 111),Z5650,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u127 Z3050 127),(R (R Z6734 u68 68) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4260 u26 26) u90 90),(R Z7381 u104 104),(R u79 Z343 79)⟩,⟨Z1204,(R Z5086 u78 78),Z1204,Z1204⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6027 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3247 63),(R Z6828 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z580,Z4532,(R Z7543 u88 88),Z580⟩,⟨Z1480,Z5289,Z1480,Z1480⟩,⟨Z2647,Z6242,Z2647,Z2647⟩,⟨Z3467,(R Z6939 u104 104),Z3467,Z3467⟩⟩,⟨⟨(R Z888 u26 26),Z4781,Z7738,(R Z888 u26 26)⟩,⟨(R u36 Z1770 36),(R Z5457 u106 106),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u127 Z2849 127),Z6535,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3703,(R Z7089 u88 88),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4024 u106 106),(R Z7235 u82 82),(R u65 Z130 65)⟩,⟨Z1091,(R (R Z4951 u76 76) u126 126),Z1091,Z1091⟩,⟨Z2109,(R Z5830 u109 109),Z2109,Z2109⟩,⟨Z3096,(R (R Z6752 u68 68) u82 82),Z3096,Z3096⟩⟩,⟨⟨Z379,Z4348,Z7444,Z379⟩,⟨(R Z1286 u90 90),(R (R (R Z5113 u26 26) u78 78) u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u113 Z2526 113),Z6078,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3271 63),(R Z6847 u68 68),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R (R Z669 u78 78) u109 109),(R Z4652 u106 106),Z7596,(R (R Z669 u78 78) u109 109)⟩,⟨Z1509,(R (R Z5328 u26 26) u90 90),Z1509,Z1509⟩,⟨(R Z2696 u100 100),(R Z6322 u104 104),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3542,Z6971,Z3542,Z3542⟩⟩,⟨⟨Z965,Z4810,Z7768,Z965⟩,⟨(R u36 Z1826 36),(R Z5507 u126 126),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2884,(R Z6574 u104 104),Z2884,Z2884⟩,⟨Z3765,Z7123,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4120 u76 76) u126 126),(R Z7262 u82 82),(R u65 Z226 65)⟩,⟨Z1133,(R (R (R Z4977 u26 26) u76 76) u90 90),Z1133,Z1133⟩,⟨Z2156,Z5915,Z2156,Z2156⟩,⟨Z3116,(R Z6776 u68 68),Z3116,Z3116⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4402 u26 26) u90 90) u109 109),(R Z7501 u88 88),(R u65 Z441 65)⟩,⟨Z1393,(R Z5201 u106 106),Z1393,Z1393⟩,⟨(R u49 Z2543 49),Z6134,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3352,(R Z6876 u68 68),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4706 u109 109) u126 126),Z7655,(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5365,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2739 113),(R (R Z6375 u88 88) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3602,Z7007,Z3602,Z3602⟩⟩,⟨⟨Z982,(R Z4837 u126 126),(R Z7825 u104 104),Z982⟩,⟨(R u36 Z1844 36),(R (R (R Z5531 u26 26) u90 90) u126 126),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R u113 Z2940 113),(R Z6642 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3829,Z7151,Z3829,Z3829⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31180 ok31180)
