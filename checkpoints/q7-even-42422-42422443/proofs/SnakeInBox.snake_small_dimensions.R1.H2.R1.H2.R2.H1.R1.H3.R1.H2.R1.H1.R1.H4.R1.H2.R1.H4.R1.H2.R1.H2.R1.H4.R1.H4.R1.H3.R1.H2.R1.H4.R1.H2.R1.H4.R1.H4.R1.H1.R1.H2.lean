import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1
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
private def s26855 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116982327450206224) (lf 8560181070686570725444) (lf 57349)) (node (lf 11745419399) (lf 9150548914451132366872) (lf 11745419399) (lf 11745419399)) (node (lf 1053955576127045770) (lf 891817738975625228) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16443547829) (lf 666609713080860684) (lf 16443547829) (lf 16443547829))) (node (node (lf 9740205138888510980100) (lf 1116992774085738550) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 92487031319406406334308386) (lf 7379562419573154644020) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1108007568553853078) (lf 111063492804644) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2023663) (lf 7453376395475658784780) (lf 2023663) (lf 2023663))) (node (node (lf 82814444134824463330082835) (lf 136352529088632) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 66524279136281) (lf 900825486912454720) (lf 66524279136281) (lf 66524279136281)) (node (lf 16443613413) (lf 122608834625592) (lf 16443613413) (lf 16443613413)) (node (lf 3440943) (lf 846770192460890148) (lf 3440943) (lf 3440943))) (node (node (lf 1532059) (lf 6715398552731947221016) (lf 1532059) (lf 1532059)) (node (lf 1663171) (lf 1117010363654537302) (lf 1663171) (lf 1663171)) (node (lf 131957302051044) (lf 1062977062656868447) (lf 131957302051044) (lf 131957302051044)) (node (lf 3359067) (lf 891806189405798442) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1204359) (lf 963859940656201752) (lf 1204359) (lf 1204359)) (node (lf 129205167055019) (lf 9150395804158429397038) (lf 129205167055019) (lf 129205167055019)) (node (lf 13893197967) (lf 105013292859412) (lf 13893197967) (lf 13893197967)) (node (lf 8121147497) (lf 846753699786424332) (lf 8121147497) (lf 8121147497))) (node (node (lf 5033517067) (lf 105564055748672) (lf 5033517067) (lf 5033517067)) (node (lf 33538930286643) (lf 7896134304032744914996) (lf 33538930286643) (lf 33538930286643)) (node (lf 67626072694859) (lf 1004396186532397094) (lf 67626072694859) (lf 67626072694859)) (node (lf 17249018097) (lf 891794094777729044) (lf 17249018097) (lf 17249018097))) (node (node (lf 1243022086067363844) (lf 6862972500923845558288) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 138001394393259) (lf 1080969471202164800) (lf 138001394393259) (lf 138001394393259)) (node (lf 15503777959) (lf 1004418178241675324) (lf 15503777959) (lf 15503777959)) (node (lf 3391803) (lf 107756703383588) (lf 3391803) (lf 3391803))) (node (node (lf 846764701211852940) (lf 8855247886883911794712) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 56630687883271) (lf 666607518017028104) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040943791) (lf 8707493781512778776584) (lf 16040943791) (lf 16040943791)) (node (lf 3178857) (lf 846774590507515954) (lf 3178857) (lf 3178857)))) (node (node (node (lf 4630618117) (lf 878307492130979886) (lf 4630618117) (lf 4630618117)) (node (lf 7315169293) (lf 864786794288775214) (lf 7315169293) (lf 7315169293)) (node (lf 63228026216531) (lf 891817739512496148) (lf 63228026216531) (lf 63228026216531)) (node (lf 140754200461544) (lf 6936741460621285212172) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 1140973579) (lf 113262784528460) (lf 1140973579) (lf 1140973579)) (node (lf 33538661720085) (lf 9150422830154240180278) (lf 33538661720085) (lf 33538661720085)) (node (lf 942183) (lf 105014769418282) (lf 942183) (lf 942183)) (node (lf 3293449) (lf 7305712375291212873748) (lf 3293449) (lf 3293449))) (node (node (lf 10268893331) (lf 810727106085814288) (lf 10268893331) (lf 10268893331)) (node (lf 8389140541) (lf 109957605965896) (lf 8389140541) (lf 8389140541)) (node (lf 136905372803273) (lf 1044942878508122180) (lf 136905372803273) (lf 136905372803273)) (node (lf 3342661) (lf 1062957271447273508) (lf 3342661) (lf 3342661))) (node (node (lf 1269903) (lf 837753100017549336) (lf 1269903) (lf 1269903)) (node (lf 40136939708425) (lf 1004411577682149384) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175177961) (lf 1044909887320260616) (lf 16175177961) (lf 16175177961)) (node (lf 3277173) (lf 9002956961756329164850) (lf 3277173) (lf 3277173)))) (node (node (node (lf 4765048839) (lf 963877534721294388) (lf 4765048839) (lf 4765048839)) (node (lf 8781505959233624260750) (lf 9150666020136072118318) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 2007237) (lf 105014500835364) (lf 2007237) (lf 2007237)) (node (lf 1056891) (lf 909804095509299212) (lf 1056891) (lf 1056891))) (node (node (lf 10035172900632860393480) (lf 1117005970372755534) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 65424633258023) (lf 963870384137617462) (lf 65424633258023) (lf 65424633258023)) (node (lf 1990819) (lf 882810542271004722) (lf 1990819) (lf 1990819)) (node (lf 3522847) (lf 8560172037099036901396) (lf 3522847) (lf 3522847))) (node (node (lf 3825475609) (lf 963849490866470928) (lf 3825475609) (lf 3825475609)) (node (lf 1581121) (lf 131948912312396) (lf 1581121) (lf 1581121)) (node (lf 16846250187) (lf 1062958370959122502) (lf 16846250187) (lf 16846250187)) (node (lf 3408207) (lf 801731996895559718) (lf 3408207) (lf 3408207))) (node (node (lf 12953329817) (lf 9150485864056349065240) (lf 12953329817) (lf 12953329817)) (node (lf 128106595131529) (lf 1004384090159480844) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577880243) (lf 7305757404690416893960) (lf 16577880243) (lf 16577880243)) (node (lf 3359103) (lf 1099005860212703288) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 90119) (lf 783709902542848024) (lf 8707809066472044118084) (lf 90119)) (node (lf 127005875364007) (lf 83571205947416) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928551710733) (lf 909804096918732812) (lf 59928551710733) (lf 59928551710733)) (node (lf 8121147447) (lf 666609714423037964) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268778631) (lf 107214866579514) (lf 10268778631) (lf 10268778631)) (node (lf 100617462112403) (lf 864790090541957172) (lf 100617462112403) (lf 100617462112403)) (node (lf 6510272537) (lf 115455096930340) (lf 6510272537) (lf 6510272537)) (node (lf 9445859000902036996286) (lf 8560199054298754662412) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12013723795) (lf 6862873421732043227152) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023577) (lf 105559559340096) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892455) (lf 127556167467064) (lf 1892455) (lf 1892455)) (node (lf 3162419) (lf 1044928579017981988) (lf 3162419) (lf 3162419))) (node (node (lf 12684845197) (lf 7895990173451506008088) (lf 12684845197) (lf 12684845197)) (node (lf 11953832472922519257092) (lf 1117024657037197408) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1957999) (lf 1099008064269221996) (lf 1957999) (lf 1957999)) (node (lf 3375457) (lf 7231970447087142141994) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1335435) (lf 89620398997528) (lf 1335435) (lf 1335435)) (node (lf 1053944579064422562) (lf 9150404811357684154414) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8781650092016033906830) (lf 860280997248581652) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528306077753) (lf 945832893064970252) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13624254603) (lf 1080969474624847936) (lf 13624254603) (lf 13624254603)) (node (lf 33538661834789) (lf 963869282746941492) (lf 33538661834789) (lf 33538661834789)) (node (lf 1826911) (lf 1004406082137194534) (lf 1826911) (lf 1826911)) (node (lf 3187075) (lf 1098959680723779604) (lf 3187075) (lf 3187075))) (node (node (lf 12147925139) (lf 783705506442493968) (lf 12147925139) (lf 12147925139)) (node (lf 9224227824150620029098) (lf 1080969472007602240) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 108807751488355205487820872) (lf 1098983325056270396) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3350935) (lf 127550328602660) (lf 3350935) (lf 3350935))) (node (node (lf 778273) (lf 7084369463003828371480) (lf 778273) (lf 778273)) (node (lf 98531217821732469624815622) (lf 122604673597448) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8855513644349823500462) (lf 666607515399782408) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3342697) (lf 1044932977064607794) (lf 3342697) (lf 3342697)))) (node (node (node (lf 9463472261) (lf 1080959579020197934) (lf 9463472261) (lf 9463472261)) (node (lf 1351139265865875468) (lf 963865983540887598) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 12470404365078690807826) (lf 1004413777510744084) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8255332443) (lf 8560054939110678544396) (lf 8255332443) (lf 8255332443))) (node (node (lf 3154239495) (lf 10939531340) (lf 3154239495) (lf 3154239495)) (node (lf 103915996995733) (lf 864791190456238134) (lf 103915996995733) (lf 103915996995733)) (node (lf 1925349) (lf 882798991828877354) (lf 1925349) (lf 1925349)) (node (lf 3408145) (lf 846758097833099284) (lf 3408145) (lf 3408145))) (node (node (lf 12282159251) (lf 819734303461523472) (lf 12282159251) (lf 12282159251)) (node (lf 12685107381) (lf 1117002667073142856) (lf 12685107381) (lf 12685107381)) (node (lf 9150666052579048063176) (lf 1062957271447494724) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3260743) (lf 1062958370958917668) (lf 3260743) (lf 3260743))) (node (node (lf 1564823) (lf 864774696439644184) (lf 1564823) (lf 1564823)) (node (lf 7047028805) (lf 945860934235734024) (lf 7047028805) (lf 7047028805)) (node (lf 2105585) (lf 765686707202113544) (lf 2105585) (lf 2105585)) (node (lf 3408249) (lf 1044938474622779448) (lf 3408249) (lf 3408249)))) (node (node (node (lf 11208302727) (lf 1080971125033140276) (lf 11208302727) (lf 11208302727)) (node (lf 16174669969) (lf 7379517383576880857140) (lf 16174669969) (lf 16174669969)) (node (lf 134154513055892) (lf 105015306240036) (lf 134154513055892) (lf 134154513055892)) (node (lf 1007711) (lf 1098955282677432332) (lf 1007711) (lf 1007711))) (node (node (lf 1224996691971768328) (lf 117660831416406) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 135801968418983) (lf 100063880413238) (lf 135801968418983) (lf 135801968418983)) (node (lf 7852597349) (lf 1044940128856637490) (lf 7852597349) (lf 7852597349)) (node (lf 3309861) (lf 9002902902068126203924) (lf 3309861) (lf 3309861))) (node (node (lf 720660063086346376) (lf 927820696397660176) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11806492703664705601568) (lf 136347764326476) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1941613) (lf 1044946177043005514) (lf 1941613) (lf 1941613)) (node (lf 3195219) (lf 1062940778772758566) (lf 3195219) (lf 3195219))) (node (node (lf 417827) (lf 83568924131352) (lf 417827) (lf 417827)) (node (lf 50033081294923) (lf 860278797688422412) (lf 50033081294923) (lf 50033081294923)) (node (lf 68727597867123) (lf 8707709954294892953608) (lf 68727597867123) (lf 68727597867123)) (node (lf 107214463729699) (lf 8560172059089269456956) (lf 107214463729699) (lf 107214463729699))))) (node (node (node (node (lf 286739) (lf 878301993096364056) (lf 8707773038774536716358) (lf 286739)) (node (lf 15637733513) (lf 9150666008041444212760) (lf 15637733513) (lf 15637733513)) (node (lf 1495254455082844172) (lf 1044940126306500620) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 16712130775) (lf 7453151215494289850380) (lf 16712130775) (lf 16712130775))) (node (node (lf 110511187370117) (lf 1080966176089964602) (lf 110511187370117) (lf 110511187370117)) (node (lf 102816619585683) (lf 864790092823658548) (lf 102816619585683) (lf 102816619585683)) (node (lf 8120967241) (lf 127558314950692) (lf 8120967241) (lf 8120967241)) (node (lf 8658067553) (lf 9003056020057410568204) (lf 8658067553) (lf 8658067553))) (node (node (lf 14161436819) (lf 7600743184681767469072) (lf 14161436819) (lf 14161436819)) (node (lf 33539064487979) (lf 927847082797678656) (lf 33539064487979) (lf 33539064487979)) (node (lf 16040927463) (lf 129749620613176) (lf 16040927463) (lf 16040927463)) (node (lf 3326259) (lf 846774590507466788) (lf 3326259) (lf 3326259))) (node (node (lf 1319061) (lf 783709906368053272) (lf 1319061) (lf 1319061)) (node (lf 15369576645) (lf 122604673818632) (lf 15369576645) (lf 15369576645)) (node (lf 7584210991) (lf 630578717038575624) (lf 7584210991) (lf 7584210991)) (node (lf 3490145) (lf 7748515309948968140842) (lf 3490145) (lf 3490145)))) (node (node (node (lf 7158066364012550996100) (lf 1116982327987077144) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4093992997) (lf 8855274920576303972398) (lf 4093992997) (lf 4093992997)) (node (lf 16174882961) (lf 105013293023252) (lf 16174882961) (lf 16174882961)) (node (lf 113643749955258445950943288) (lf 6272640659568023879692) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 13624369291) (lf 105564056027200) (lf 13624369291) (lf 13624369291)) (node (lf 64324987412517) (lf 1116991671688183860) (lf 64324987412517) (lf 64324987412517)) (node (lf 778319) (lf 1004413778718703654) (lf 778319) (lf 778319)) (node (lf 3293443) (lf 9002758786880050085908) (lf 3293443) (lf 3293443))) (node (node (lf 10268876933) (lf 6862999522521609830416) (lf 10268876933) (lf 10268876933)) (node (lf 1548349) (lf 1080973869248512072) (lf 1548349) (lf 1548349)) (node (lf 13282196226605860044872) (lf 891820484734795844) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3473729) (lf 909830483788398628) (lf 3473729) (lf 3473729))) (node (node (lf 778255) (lf 7896026202248525037592) (lf 778255) (lf 778255)) (node (lf 8486466157489772093634) (lf 105012487716872) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13577380161132323242088) (lf 9002677715489687502856) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3441009) (lf 9002857882564526833714) (lf 3441009) (lf 3441009)))) (node (node (node (lf 13221601413) (lf 837768497676632116) (lf 13221601413) (lf 13221601413)) (node (lf 11142328850567594819598) (lf 9150512897748741242926) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14430134419) (lf 1044940126843371540) (lf 14430134419) (lf 14430134419)) (node (lf 16846250171) (lf 7231925394598193938444) (lf 16846250171) (lf 16846250171))) (node (node (lf 13892722831) (lf 136347495530531) (lf 13892722831) (lf 13892722831)) (node (lf 103366241173652) (lf 900819986133090358) (lf 103366241173652) (lf 103366241173652)) (node (lf 1925351) (lf 1044957720505810986) (lf 1925351) (lf 1925351)) (node (lf 3522835) (lf 1098959680723943444) (lf 3522835) (lf 3522835))) (node (node (lf 14429905047) (lf 864770298393133072) (lf 14429905047) (lf 14429905047)) (node (lf 532543) (lf 1117005965339246668) (lf 532543) (lf 532543)) (node (lf 8255266891) (lf 1004413780866187334) (lf 8255266891) (lf 8255266891)) (node (lf 3244363) (lf 1044950569250865188) (lf 3244363) (lf 3244363))) (node (node (lf 4362346521) (lf 864774697781821464) (lf 4362346521) (lf 4362346521)) (node (lf 13490512069) (lf 1044909887320743944) (lf 13490512069) (lf 13490512069)) (node (lf 7986896979) (lf 8560054936911655288840) (lf 7986896979) (lf 7986896979)) (node (lf 3219847) (lf 1062957271447273528) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208417415) (lf 107214464319540) (lf 11208417415) (lf 11208417415)) (node (lf 16174817425) (lf 8855256909476329340980) (lf 16174817425) (lf 16174817425)) (node (lf 5839151127) (lf 105015977410596) (lf 5839151127) (lf 5839151127)) (node (lf 2105595) (lf 7748479264659274694668) (lf 2105595) (lf 2105595))) (node (node (lf 1187977) (lf 131952334995552) (lf 1187977) (lf 1187977)) (node (lf 1107989974220161174) (lf 9150449853951027707962) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 7315693637) (lf 1099000916571226162) (lf 7315693637) (lf 7315693637)) (node (lf 3260711) (lf 8707908119275567382548) (lf 3260711) (lf 3260711))) (node (node (lf 87971199107208) (lf 9150548910053085855760) (lf 87971199107208) (lf 87971199107208)) (node (lf 1153027620231151776) (lf 1117005965339394126) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7315742797) (lf 1062960569982378058) (lf 7315742797) (lf 7315742797)) (node (lf 3342675) (lf 8707908129171172032550) (lf 3342675) (lf 3342675))) (node (node (lf 6778429477) (lf 83571205832728) (lf 6778429477) (lf 6778429477)) (node (lf 99740291233317385855918146) (lf 860285394758287372) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 13724918087124272316468) (lf 8560172030501967134728) (lf 13724918087124272316468) (lf 13724918087124272316468)) (node (lf 864780748316999696) (lf 7748542341442337062972) (lf 864780748316999696) (lf 864780748316999696))))) (node (node (node (node (lf 1204357) (lf 900809545872900120) (lf 8707908148962381332554) (lf 1204357)) (node (lf 3959808043) (lf 7084360467899201519662) (lf 3959808043) (lf 3959808043)) (node (lf 12322920488879339945998) (lf 1062926485121916940) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577781975) (lf 747674506507878412) (lf 16577781975) (lf 16577781975))) (node (node (lf 13490135177) (lf 105564055633984) (lf 13490135177) (lf 13490135177)) (node (lf 8929043885775664726162) (lf 98962489573428) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1549304248956272712) (lf 134153237332004) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 8658034753) (lf 801722100888141844) (lf 8658034753) (lf 8658034753))) (node (node (lf 1243006692703223812) (lf 8855121781696298680336) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 94905178124558541550600218) (lf 9150548936441364922432) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16040911047) (lf 882810542942093372) (lf 16040911047) (lf 16040911047)) (node (lf 3506487) (lf 945853783786012708) (lf 3506487) (lf 3506487))) (node (node (lf 12684796045) (lf 810731500911099928) (lf 12684796045) (lf 12684796045)) (node (lf 1630279) (lf 860264503768612872) (lf 1630279) (lf 1630279)) (node (lf 16175194343) (lf 7231754255613330292744) (lf 16175194343) (lf 16175194343)) (node (lf 3195235) (lf 8707755008982864412714) (lf 3195235) (lf 3195235)))) (node (node (node (lf 2483101701) (lf 810743601377476654) (lf 2483101701) (lf 2483101701)) (node (lf 7315365931) (lf 864786791067549742) (lf 7315365931) (lf 7315365931)) (node (lf 16107815056) (lf 1004406080929234964) (lf 16107815056) (lf 16107815056)) (node (lf 1153058410315284712) (lf 8560036924712169029644) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 5167521805) (lf 963880284506996808) (lf 5167521805) (lf 5167521805)) (node (lf 64325524332597) (lf 9150666023434607001652) (lf 64325524332597) (lf 64325524332597)) (node (lf 843877) (lf 1062940778773078054) (lf 843877) (lf 843877)) (node (lf 3490055) (lf 8707628896098669903892) (lf 3490055) (lf 3490055))) (node (node (lf 12147925125) (lf 7896017190651223769104) (lf 12147925125) (lf 12147925125)) (node (lf 68723570860085) (lf 927851480441536584) (lf 68723570860085) (lf 68723570860085)) (node (lf 15638257865) (lf 1004413780731969604) (lf 15638257865) (lf 15638257865)) (node (lf 3178821) (lf 891820483057057828) (lf 3178821) (lf 3178821))) (node (node (lf 1319055) (lf 819738703387082776) (lf 1319055) (lf 1319055)) (node (lf 8486466157489704943750) (lf 882780300131205128) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1657395039200706664) (lf 846751500763168776) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3539313) (lf 7453376416366379712562) (lf 3539313) (lf 3539313)))) (node (node (node (lf 2617319431) (lf 878307492533633076) (lf 2617319431) (lf 2617319431)) (node (lf 11745419407) (lf 963865986091106350) (lf 11745419407) (lf 11745419407)) (node (lf 1728661) (lf 1062930883168428052) (lf 1728661) (lf 1728661)) (node (lf 14020102025499227619388) (lf 9002812825677532119052) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 13892706439) (lf 963883583041880142) (lf 13892706439) (lf 13892706439)) (node (lf 134153036538004) (lf 100062001201206) (lf 134153036538004) (lf 134153036538004)) (node (lf 1990891) (lf 1099000916034355242) (lf 1990891) (lf 1990891)) (node (lf 3293461) (lf 8560136008302017871892) (lf 3293461) (lf 3293461))) (node (node (lf 31337759285257) (lf 864770301614358544) (lf 31337759285257) (lf 31337759285257)) (node (lf 1581247) (lf 1117010363385823308) (lf 1581247) (lf 1581247)) (node (lf 15906726091) (lf 1044943978019749958) (lf 15906726091) (lf 15906726091)) (node (lf 3391821) (lf 1099008059235991588) (lf 3391821) (lf 3391821))) (node (node (lf 6510092321) (lf 900803493458673688) (lf 6510092321) (lf 6510092321)) (node (lf 13490512009) (lf 1098983321566609416) (lf 13490512009) (lf 13490512009)) (node (lf 16577896691) (lf 846751500763332616) (lf 16577896691) (lf 16577896691)) (node (lf 3441021) (lf 1062960569982206008) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1122313) (lf 963877534855512118) (lf 1122313) (lf 1122313)) (node (lf 63225610018867) (lf 7379535397975390371892) (lf 63225610018867) (lf 63225610018867)) (node (lf 135804116066455) (lf 122608700391460) (lf 135804116066455) (lf 135804116066455)) (node (lf 2105535) (lf 7305793435686459179020) (lf 2105535) (lf 2105535))) (node (node (lf 5570207763) (lf 10939760736) (lf 5570207763) (lf 5570207763)) (node (lf 31339772813337) (lf 900825483691229248) (lf 31339772813337) (lf 31339772813337)) (node (lf 6778560549) (lf 107758515421240) (lf 6778560549) (lf 6778560549)) (node (lf 3391789) (lf 91263223513124) (lf 3391789) (lf 3391789))) (node (node (lf 6107127827) (lf 79173159485456) (lf 6107127827) (lf 6107127827)) (node (lf 614467) (lf 1080981565830070358) (lf 614467) (lf 614467)) (node (lf 7584194637) (lf 1044957723190165586) (lf 7584194637) (lf 7584194637)) (node (lf 3211609) (lf 8707664936990316838954) (lf 3211609) (lf 3211609))) (node (node (lf 10847144912193109418018) (lf 927825094444171288) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 99740291233317385788735498) (lf 860290892316508172) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16443662517) (lf 8560199052099731406856) (lf 16443662517) (lf 16443662517)) (node (lf 107212048007184) (lf 8707908141265799938108) (lf 107212048007184) (lf 107212048007184)))))) (node (node (node (node (node (lf 90117) (lf 89619862355984) (lf 8707755023276515573828) (lf 90117)) (node (lf 15503581351) (lf 963853891463200792) (lf 15503581351) (lf 15503581351)) (node (lf 128656485138570) (lf 891789698409218060) (lf 128656485138570) (lf 128656485138570)) (node (lf 1117027414004498612) (lf 6124985642184786214924) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 9740205143286557491204) (lf 1116999922186387510) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 92487031301390908245950482) (lf 864790089602433076) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9076798001593970114710) (lf 111057050353700) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023647) (lf 8560181039900245147660) (lf 2023647) (lf 2023647))) (node (node (lf 10134659219) (lf 6420151563962208682000) (lf 10134659219) (lf 10134659219)) (node (lf 35737953542169) (lf 927847081589702720) (lf 35737953542169) (lf 35737953542169)) (node (lf 15906676933) (lf 111063492804664) (lf 15906676933) (lf 15906676933)) (node (lf 3457327) (lf 882798990016725028) (lf 3457327) (lf 3457327))) (node (node (lf 10403094669) (lf 7084333434206809341976) (lf 10403094669) (lf 10403094669)) (node (lf 1728707) (lf 131948912312410) (lf 1728707) (lf 1728707)) (node (lf 16108069098) (lf 1062977070374420584) (lf 16108069098) (lf 16108069098)) (node (lf 3391835) (lf 1044928579018096682) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1335431) (lf 963877532842246168) (lf 1335431) (lf 1335431)) (node (lf 129204361715851) (lf 810743598760230958) (lf 129204361715851) (lf 129204361715851)) (node (lf 16040714439) (lf 81370236092436) (lf 16040714439) (lf 16040714439)) (node (lf 8121147449) (lf 882782497342259212) (lf 8121147449) (lf 8121147449))) (node (node (lf 9597722763) (lf 107215269347392) (lf 9597722763) (lf 9597722763)) (node (lf 31339638579237) (lf 927840485727911988) (lf 31339638579237) (lf 31339638579237)) (node (lf 50033349713947) (lf 1004400584578973734) (lf 50033349713947) (lf 50033349713947)) (node (lf 17249018049) (lf 945837291111481364) (lf 17249018049) (lf 17249018049))) (node (node (lf 10268876947) (lf 7084333429808762830864) (lf 10268876947) (lf 10268876947)) (node (lf 102816351084699) (lf 1116998268757999680) (lf 102816351084699) (lf 102816351084699)) (node (lf 9076870068535266164902) (lf 1044940129527726140) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440955) (lf 108856349229092) (lf 3440955) (lf 3440955))) (node (node (lf 270363) (lf 9150395792063801491480) (lf 270363) (lf 270363)) (node (lf 98531217821735768226848834) (lf 1004384089891045384) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040911055) (lf 666607514057605128) (lf 16040911055) (lf 16040911055)) (node (lf 3211625) (lf 882803388063350834) (lf 3211625) (lf 3211625)))) (node (node (node (lf 2483200005) (lf 107214061273134) (lf 2483200005) (lf 2483200005)) (node (lf 7315365901) (lf 7896107279136445759534) (lf 7315365901) (lf 7315365901)) (node (lf 50033618214931) (lf 891794096455729172) (lf 50033618214931) (lf 50033618214931)) (node (lf 2056315) (lf 7231889365801174908940) (lf 2056315) (lf 2056315))) (node (node (lf 1140973575) (lf 117653516156963) (lf 1140973575) (lf 1140973575)) (node (lf 64325524299813) (lf 7379562420672666271798) (lf 64325524299813) (lf 64325524299813)) (node (lf 942187) (lf 122606955462698) (lf 942187) (lf 942187)) (node (lf 3326217) (lf 7748434233061047418900) (lf 3326217) (lf 3326217))) (node (node (lf 10268893319) (lf 7084369458605781860368) (lf 10268893319) (lf 10268893319)) (node (lf 8389107765) (lf 1117002666804510792) (lf 8389107765) (lf 8389107765)) (node (lf 16712081641) (lf 1044942872669577284) (lf 16712081641) (lf 16712081641)) (node (lf 3162439) (lf 1098986069003108388) (lf 3162439) (lf 3162439))) (node (node (lf 1564827) (lf 9150422813661565763608) (lf 1564827) (lf 1564827)) (node (lf 7047028807) (lf 909832137216704520) (lf 7047028807) (lf 7047028807)) (node (lf 17248952557) (lf 1062924286098178056) (lf 17248952557) (lf 17248952557)) (node (lf 3309941) (lf 8707908135768241799218) (lf 3309941) (lf 3309941)))) (node (node (node (lf 79187223900077411688054791) (lf 107214464041012) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1581231) (lf 1116988373421981742) (lf 1581231) (lf 1581231)) (node (lf 1613973) (lf 122606686879780) (lf 1613973) (lf 1613973)) (node (lf 1056879) (lf 945832893065134092) (lf 1056879) (lf 1056879))) (node (node (lf 1224988445433233416) (lf 117660831137878) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 93696104730989123407855638) (lf 100062001315894) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8929278100447367282850) (lf 1004410480989077554) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178789) (lf 8707745989688981749780) (lf 3178789) (lf 3178789))) (node (node (lf 3825410057) (lf 79171280273424) (lf 3825410057) (lf 3825410057)) (node (lf 11806208975238779568160) (lf 136347495694412) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16846250155) (lf 1098987173548294214) (lf 16846250155) (lf 16846250155)) (node (lf 3490127) (lf 8707664934791293583398) (lf 3490127) (lf 3490127))) (node (node (lf 303139) (lf 900803496679899160) (lf 303139) (lf 303139)) (node (lf 15638012041) (lf 105012755988492) (lf 15638012041) (lf 15638012041)) (node (lf 16846315699) (lf 7453331357280361742344) (lf 16846315699) (lf 16846315699)) (node (lf 3383707) (lf 1099008059235991608) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 155655) (lf 878297595049787416) (lf 8707908145663846449220) (lf 155655)) (node (lf 8486322024707295297670) (lf 1080947480969609240) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928551661581) (lf 945860934504169484) (lf 59928551661581) (lf 59928551661581)) (node (lf 7986667575) (lf 6936642381429482881036) (lf 7986667575) (lf 7986667575))) (node (node (lf 110511187370119) (lf 963877535123947578) (lf 110511187370119) (lf 110511187370119)) (node (lf 133602945179827) (lf 864790090944610356) (lf 133602945179827) (lf 133602945179827)) (node (lf 8120885321) (lf 122609640030244) (lf 8120885321) (lf 8120885321)) (node (lf 2105473) (lf 8560235083095773691916) (lf 2105473) (lf 2105473))) (node (node (lf 14161207443) (lf 7084234350616960499728) (lf 14161207443) (lf 14161207443)) (node (lf 11511308765289750364184) (lf 1080969471202000960) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 7047274567) (lf 127550328922168) (lf 7047274567) (lf 7047274567)) (node (lf 3195187) (lf 1062942977795899428) (lf 3195187) (lf 3195187))) (node (node (lf 1269901) (lf 783709904489005080) (lf 1269901) (lf 1269901)) (node (lf 97926681079912863791333380) (lf 131949717749856) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7584211051) (lf 1099008059235991647) (lf 7584211051) (lf 7584211051)) (node (lf 3408225) (lf 8560136020396645777450) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1597579) (lf 83569326710808) (lf 1597579) (lf 1597579)) (node (lf 1053937981793255562) (lf 7084387489496965791790) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16174932169) (lf 1004396185324437524) (lf 16174932169) (lf 16174932169)) (node (lf 8121131065) (lf 1044912086343516172) (lf 8121131065) (lf 8121131065))) (node (node (lf 11476787339) (lf 1080971125838446656) (lf 11476787339) (lf 11476787339)) (node (lf 33538661834773) (lf 8855401024664405458996) (lf 33538661834773) (lf 33538661834773)) (node (lf 794719) (lf 882796792805621798) (lf 794719) (lf 794719)) (node (lf 3219847) (lf 6936723450620822208532) (lf 3219847) (lf 3219847))) (node (node (lf 10268876933) (lf 9150368766067990708240) (lf 10268876933) (lf 10268876933)) (node (lf 9224227824150620029082) (lf 1116998269026631744) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 13282196226605860044900) (lf 1098981670956818492) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3375425) (lf 129749620293668) (lf 3375425) (lf 3375425))) (node (node (lf 221207) (lf 7379517368183718068248) (lf 221207) (lf 221207)) (node (lf 98531217821735768159698950) (lf 1004393985495842824) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1974385) (lf 6936642379230459625480) (lf 1974385) (lf 1974385)) (node (lf 3285391) (lf 1062947375842525234) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000343173) (lf 1116988376039227438) (lf 10000343173) (lf 10000343173)) (node (lf 1433647) (lf 95663954690094) (lf 1433647) (lf 1433647)) (node (lf 12470512451469747699730) (lf 945860935041040404) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8255332411) (lf 8707628891700623392780) (lf 8255332411) (lf 8255332411))) (node (node (lf 5301723143) (lf 13087014988) (lf 5301723143) (lf 5301723143)) (node (lf 134702859460787) (lf 8855301946572114755638) (lf 134702859460787) (lf 134702859460787)) (node (lf 1990885) (lf 891817740988891178) (lf 1990885) (lf 1990885)) (node (lf 3457297) (lf 882786895388934164) (lf 3457297) (lf 3457297))) (node (node (lf 14429642899) (lf 9150404794865009737744) (lf 14429642899) (lf 14429642899)) (node (lf 12953559221) (lf 963883575726948428) (lf 12953559221) (lf 12953559221)) (node (lf 1925227) (lf 1098986074036666436) (lf 1925227) (lf 1925227)) (node (lf 3293511) (lf 945866977925742628) (lf 3293511) (lf 3293511))) (node (node (lf 1826967) (lf 7600923333064909127704) (lf 1826967) (lf 1826967)) (node (lf 4899512329) (lf 945830694914506760) (lf 4899512329) (lf 4899512329)) (node (lf 1990771) (lf 6936741458422261956616) (lf 1990771) (lf 1990771)) (node (lf 3424633) (lf 1062952873400696888) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13355786375) (lf 1116991671687872547) (lf 13355786375) (lf 13355786375)) (node (lf 1581201) (lf 819754093328646196) (lf 1581201) (lf 1581201)) (node (lf 1761367) (lf 122607492284452) (lf 1761367) (lf 1761367)) (node (lf 974959) (lf 7231970430594467725324) (lf 974959) (lf 974959))) (node (node (lf 9731940489) (lf 10939531354) (lf 9731940489) (lf 9731940489)) (node (lf 135801968320663) (lf 9150666024534118629430) (lf 135801968320663) (lf 135801968320663)) (node (lf 7047258181) (lf 1044957721042681906) (lf 7047258181) (lf 7047258181)) (node (lf 3326245) (lf 8707773011286746021908) (lf 3326245) (lf 3326245))) (node (node (lf 720660063086346376) (lf 963849491134988304) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11806492703664705568800) (lf 963883576398102606) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 68727060930667) (lf 1044946171204460618) (lf 68727060930667) (lf 68727060930667)) (node (lf 3227987) (lf 7305793449980110340134) (lf 3227987) (lf 3227987))) (node (node (lf 1368227) (lf 83569326784536) (lf 1368227) (lf 1368227)) (node (lf 58829174317131) (lf 1004393985764278284) (lf 58829174317131) (lf 58829174317131)) (node (lf 68727329415221) (lf 9002857859474782650376) (lf 68727329415221) (lf 68727329415221)) (node (lf 734170311808974864) (lf 8707746011679214305340) (lf 734170311808974864) (lf 734170311808974864))))) (node (node (node (node (lf 77978150488493595035746308) (lf 837753098071392280) (lf 8707908146763358076998) (lf 77978150488493595035746308)) (node (lf 1908873) (lf 1080947481775046680) (lf 1908873) (lf 1908873)) (node (lf 1695823) (lf 1044912086343999500) (lf 1695823) (lf 1695823)) (node (lf 16712130743) (lf 8559955859918876213260) (lf 16712130743) (lf 16712130743))) (node (node (lf 13490004101) (lf 102265521143866) (lf 13490004101) (lf 13490004101)) (node (lf 133603213631667) (lf 7896107282434980642868) (lf 133603213631667) (lf 133603213631667)) (node (lf 6510157849) (lf 129755190755364) (lf 6510157849) (lf 6510157849)) (node (lf 8658067521) (lf 9003074034455920082956) (lf 8658067521) (lf 8658067521))) (node (node (lf 7748434236364146507923) (lf 7895891089861657165840) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 32439015923739) (lf 9150512907644345892928) (lf 32439015923739) (lf 32439015923739)) (node (lf 16577798375) (lf 129757338239032) (lf 16577798375) (lf 16577798375)) (node (lf 3359031) (lf 882803388063301668) (lf 3359031) (lf 3359031))) (node (node (lf 12684894349) (lf 6715425574329711493144) (lf 12684894349) (lf 12684894349)) (node (lf 13490495621) (lf 122605479125012) (lf 13490495621) (lf 13490495621)) (node (lf 7449960527) (lf 6272523563778688778248) (lf 7449960527) (lf 7449960527)) (node (lf 3514795) (lf 8560172049193664806954) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1089541) (lf 1116999920173121560) (lf 1089541) (lf 1089541)) (node (lf 2885984269) (lf 9150422825756193669166) (lf 2885984269) (lf 2885984269)) (node (lf 16107815112) (lf 81370236256276) (lf 16107815112) (lf 16107815112)) (node (lf 136905775554793) (lf 6567788564747913576460) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 13624500363) (lf 107215269625920) (lf 13624500363) (lf 13624500363)) (node (lf 64324987412501) (lf 1080962874132398132) (lf 64324987412501) (lf 64324987412501)) (node (lf 1827031) (lf 1004418176765280294) (lf 1827031) (lf 1827031)) (node (lf 3318163) (lf 6567806583544469602324) (lf 3318163) (lf 3318163))) (node (node (lf 12147957909) (lf 7084360451406527102992) (lf 12147957909) (lf 12147957909)) (node (lf 4362575931) (lf 1117002666804346952) (lf 4362575931) (lf 4362575931)) (node (lf 13282196226605860028488) (lf 1004411581708681284) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3506497) (lf 1044938474622779428) (lf 3506497) (lf 3506497))) (node (node (lf 86441664369572614215221262) (lf 819738701508034584) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7896134315035445444742) (lf 74773166489608) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1657386792662171752) (lf 765686706262540296) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3457393) (lf 7305793456577180106802) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13221666949) (lf 878304193998700596) (lf 13221666949) (lf 13221666949)) (node (lf 11745452199) (lf 963865984212058158) (lf 11745452199) (lf 11745452199)) (node (lf 1089988771729391762) (lf 1044916484390510612) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 68727329366077) (lf 7305712370893166362636) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 11745222795) (lf 136352529055820) (lf 11745222795) (lf 11745222795)) (node (lf 134153036538034) (lf 900819987475267638) (lf 134153036538034) (lf 134153036538034)) (node (lf 1990887) (lf 1062954526829281322) (lf 1990887) (lf 1990887)) (node (lf 3178773) (lf 7231970434992514236436) (lf 3178773) (lf 3178773))) (node (node (lf 7896026202252887867526) (lf 7600923328666862616592) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 516155) (lf 113258019799116) (lf 516155) (lf 516155)) (node (lf 7181262891) (lf 945864786217418822) (lf 7181262891) (lf 7181262891)) (node (lf 3260747) (lf 1062964968028782628) (lf 3260747) (lf 3260747))) (node (node (lf 6509830169) (lf 8855301930079440338968) (lf 6509830169) (lf 6509830169)) (node (lf 128106595147973) (lf 1044957718224109576) (lf 128106595147973) (lf 128106595147973)) (node (lf 8255332435) (lf 8707628889501600137224) (lf 8255332435) (lf 8255332435)) (node (lf 3375485) (lf 1098986069003108408) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13355901063) (lf 864791194952532022) (lf 13355901063) (lf 13355901063)) (node (lf 131954281660560) (lf 9150404814656219037748) (lf 131954281660560) (lf 131954281660560)) (node (lf 103367511432038389123694614) (lf 122608163455012) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2105591) (lf 8560136003903971360780) (lf 2105591) (lf 2105591))) (node (node (lf 1319057) (lf 136347495694371) (lf 1319057) (lf 1319057)) (node (lf 1107989974220062870) (lf 864793391358541882) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 7315693605) (lf 105015977410616) (lf 7315693605) (lf 7315693605)) (node (lf 3309863) (lf 9003056024455457079316) (lf 3309863) (lf 3309863))) (node (node (lf 87971199090824) (lf 79171280388112) (lf 87971199090824) (lf 87971199090824)) (node (lf 1597507) (lf 117654187360342) (lf 1597507) (lf 1597507)) (node (lf 7584194661) (lf 1098989372571549770) (lf 7584194661) (lf 7584194661)) (node (lf 3359063) (lf 9003074048749571244070) (lf 3359063) (lf 3359063))) (node (node (lf 10773348927598900822020) (lf 7896134288639582126104) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 99739700883462732043010058) (lf 105012756152332) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13724936101522781798452) (lf 8707745983091911983112) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 878307490117713936) (lf 8560199080687033729084) (lf 878307490117713936) (lf 878307490117713936))))) (node (node (node (node (lf 1335429) (lf 89620398833688) (lf 9003074072938827055186) (lf 1335429)) (node (lf 32438747488267) (lf 810743595539005486) (lf 32438747488267) (lf 32438747488267)) (node (lf 12322920488879339913230) (lf 1098983321835044876) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577781943) (lf 765688905285795852) (lf 16577781943) (lf 16577781943))) (node (node (lf 7379382255801213173892) (lf 107215269232704) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8929061900174174208146) (lf 1080962874132234292) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1549291054145536024) (lf 134148203995172) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 8657969249) (lf 81367618846740) (lf 8657969249) (lf 8657969249))) (node (node (lf 1243022086067363858) (lf 9150269686876188377104) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 103916399648939) (lf 105559559454784) (lf 103916399648939) (lf 103916399648939)) (node (lf 16040911015) (lf 882808887433527356) (lf 16040911015) (lf 16040911015)) (node (lf 3277113) (lf 1062947375842476068) (lf 3277113) (lf 3277113))) (node (node (lf 1220749) (lf 7896017195049270280216) (lf 1220749) (lf 1220749)) (node (lf 47834058006599) (lf 630578720997998600) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175194319) (lf 7305541231908302716936) (lf 16175194319) (lf 16175194319)) (node (lf 3260771) (lf 8707809052178392956970) (lf 3260771) (lf 3260771)))) (node (node (node (lf 4630585349) (lf 819750800632234030) (lf 4630585349) (lf 4630585349)) (node (lf 7315218445) (lf 7600923345159537033262) (lf 7315218445) (lf 7315218445)) (node (lf 131955221397648) (lf 882810540257738772) (lf 131955221397648) (lf 131955221397648)) (node (lf 140754200477940) (lf 8707610877302113878028) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 9887797105876965343236) (lf 109964249792584) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 31339638464533) (lf 1080962874937835572) (lf 31339638464533) (lf 31339638464533)) (node (lf 942181) (lf 1062972118746890278) (lf 942181) (lf 942181)) (node (lf 3178761) (lf 9002776801278559600660) (lf 3178761) (lf 3178761))) (node (node (lf 1237015) (lf 810727104206766096) (lf 1237015) (lf 1237015)) (node (lf 8389107771) (lf 963880277460566088) (lf 8389107771) (lf 8389107771)) (node (lf 136905372803301) (lf 945863686705791044) (lf 136905372803301) (lf 136905372803301)) (node (lf 3195205) (lf 909834881834975268) (lf 3195205) (lf 3195205))) (node (node (lf 1564833) (lf 7084387477402337886232) (lf 1564833) (lf 1564833)) (node (lf 1646665) (lf 1004410478170505224) (lf 1646665) (lf 1646665)) (node (lf 132507192107241) (lf 882780298319003656) (lf 132507192107241) (lf 132507192107241)) (node (lf 3424627) (lf 7748524321546269409330) (lf 3424627) (lf 3424627)))) (node (node (node (lf 4764803079) (lf 900827139937992756) (lf 4764803079) (lf 4764803079)) (node (lf 16040452263) (lf 1080959575597514798) (lf 16040452263) (lf 16040452263)) (node (lf 16443400389) (lf 1062972117538930708) (lf 16443400389) (lf 16443400389)) (node (lf 14020102025499227553852) (lf 846753699786588172) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 13892968591) (lf 113260637192270) (lf 13892968591) (lf 13892968591)) (node (lf 1499191) (lf 1116992771199696950) (lf 1499191) (lf 1499191)) (node (lf 1925315) (lf 105015306289202) (lf 1925315) (lf 1925315)) (node (lf 3326229) (lf 8707709960891962720276) (lf 3326229) (lf 3326229))) (node (node (lf 1677893641) (lf 7896107262643771342864) (lf 1677893641) (lf 1677893641)) (node (lf 1564859) (lf 6443188300) (lf 1564859) (lf 1564859)) (node (lf 15906726059) (lf 1044943972181205062) (lf 15906726059) (lf 15906726059)) (node (lf 3457357) (lf 765703199876530214) (lf 3457357) (lf 3457357))) (node (node (lf 1319065) (lf 7896107267041817853976) (lf 1319065) (lf 1319065)) (node (lf 128106595147913) (lf 1099000913752653832) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846332147) (lf 1062924286098341896) (lf 16846332147) (lf 16846332147)) (node (lf 3473789) (lf 1062964968028782648) (lf 3473789) (lf 3473789)))) (node (node (node (lf 40133852274697) (lf 100066497658934) (lf 40133852274697) (lf 40133852274697)) (node (lf 63225878470707) (lf 837768493180338228) (lf 63225878470707) (lf 63225878470707)) (node (lf 1108007568553951430) (lf 108864469516324) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056439) (lf 7748515293456293724172) (lf 2056439) (lf 2056439))) (node (node (lf 5570224147) (lf 13087244384) (lf 5570224147) (lf 5570224147)) (node (lf 66524279136309) (lf 7896107289032050409536) (lf 66524279136309) (lf 66524279136309)) (node (lf 15906709733) (lf 122608700391480) (lf 15906709733) (lf 15906709733)) (node (lf 3457325) (lf 1062940778772611108) (lf 3457325) (lf 3457325))) (node (node (lf 6107389979) (lf 9150666003643397701648) (lf 6107389979) (lf 6107389979)) (node (lf 680003) (lf 1117010363385905238) (lf 680003) (lf 680003)) (node (lf 8389501005) (lf 1062964968028889170) (lf 8389501005) (lf 8389501005)) (node (lf 3277145) (lf 9002812842170206535722) (lf 3277145) (lf 3277145))) (node (node (lf 10847144907794593103878) (lf 963853889181499416) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 129206509461643) (lf 882810539720867852) (lf 129206509461643) (lf 129206509461643)) (node (lf 16712114405) (lf 8707773004689676255240) (lf 16712114405) (lf 16712114405)) (node (lf 89619862077456) (lf 9003056046445689634876) (lf 89619862077456) (lf 89619862077456)))))) (node (node (node (node (node (lf 155653) (lf 783709901133471768) (lf 7748542345840383574084) (lf 155653)) (node (lf 12282290311) (lf 83569326899224) (lf 12282290311) (lf 12282290311)) (node (lf 59928551710789) (lf 1004411577950584844) (lf 59928551710789) (lf 59928551710789)) (node (lf 2023543) (lf 6272559594774731063308) (lf 2023543) (lf 2023543))) (node (node (lf 9740205143287027277830) (lf 100066497888310) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 92487031319405306755432466) (lf 7600923348458071916596) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 6510272585) (lf 122609103093796) (lf 6510272585) (lf 6510272585)) (node (lf 2023615) (lf 8707754992490189996044) (lf 2023615) (lf 2023615))) (node (node (lf 10403094675) (lf 6641512492847125954576) (lf 10403094675) (lf 10403094675)) (node (lf 66524816023605) (lf 963875879145537600) (lf 66524816023605) (lf 66524816023605)) (node (lf 16443547845) (lf 115461539381304) (lf 16443547845) (lf 16443547845)) (node (lf 3506479) (lf 891806189405683748) (lf 3506479) (lf 3506479))) (node (node (lf 12684845205) (lf 7379481339386699038744) (lf 12684845205) (lf 12684845205)) (node (lf 1613893) (lf 136347495694426) (lf 1613893) (lf 1613893)) (node (lf 15906717924) (lf 1099005865245966440) (lf 15906717924) (lf 15906717924)) (node (lf 3490139) (lf 1062942977796014122) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1597575) (lf 107212584992792) (lf 1597575) (lf 1597575)) (node (lf 129205167022219) (lf 7084369475098456277038) (lf 129205167022219) (lf 129205167022219)) (node (lf 13893165199) (lf 122605478903828) (lf 13893165199) (lf 13893165199)) (node (lf 8658034805) (lf 891789696731217932) (lf 8658034805) (lf 8658034805))) (node (node (lf 10403029131) (lf 105564055797824) (lf 10403029131) (lf 10403029131)) (node (lf 31339638579221) (lf 9150512901047276126260) (lf 31339638579221) (lf 31339638579221)) (node (lf 12765696389844703002650) (lf 122606687027238) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 17248952513) (lf 1044916484390027284) (lf 17248952513) (lf 17248952513))) (node (node (lf 10268876947) (lf 7379481334988652527632) (lf 10268876947) (lf 10268876947)) (node (lf 138001260109995) (lf 105561438552128) (lf 138001260109995) (lf 138001260109995)) (node (lf 1908841) (lf 1044957721713770556) (lf 1908841) (lf 1908841)) (node (lf 3473723) (lf 111055640920100) (lf 3473723) (lf 3473723))) (node (node (lf 270351) (lf 810731504132325400) (lf 270351) (lf 270351)) (node (lf 98530627489893313900199942) (lf 105012487553032) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911023) (lf 6272559592575707807752) (lf 16040911023) (lf 16040911023)) (node (lf 3260777) (lf 891810587452309554) (lf 3260777) (lf 3260777)))) (node (node (node (lf 4630683653) (lf 963865988708352046) (lf 4630683653) (lf 4630683653)) (node (lf 1351139264657915916) (lf 900815589428756526) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 63228026183699) (lf 1004411578487455764) (lf 63228026183699) (lf 63228026183699)) (node (lf 8389615707) (lf 7305676342096147333132) (lf 8389615707) (lf 8389615707))) (node (node (lf 3154255887) (lf 117660831105100) (lf 3154255887) (lf 3154255887)) (node (lf 64325524299797) (lf 864791189114060854) (lf 64325524299797) (lf 64325524299797)) (node (lf 106994141370981130044981282) (lf 860290894329774122) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326221) (lf 8707664924895688933396) (lf 3326221) (lf 3326221))) (node (node (lf 12282175639) (lf 7379517363785671557136) (lf 12282175639) (lf 12282175639)) (node (lf 106115557187765) (lf 109959485063240) (lf 106115557187765) (lf 106115557187765)) (node (lf 16175145161) (lf 1044957722250641476) (lf 16175145161) (lf 16175145161)) (node (lf 3211591) (lf 909835981346619428) (lf 3211591) (lf 3211591))) (node (node (lf 1826971) (lf 837753101896597528) (lf 1826971) (lf 1826971)) (node (lf 4899528713) (lf 909801897895477256) (lf 4899528713) (lf 4899528713)) (node (lf 1974509) (lf 1098953083654012936) (lf 1974509) (lf 1974509)) (node (lf 3342709) (lf 9003074055346641010738) (lf 3342709) (lf 3342709)))) (node (node (node (lf 9597689991) (lf 107214464090164) (lf 9597689991) (lf 9597689991)) (node (lf 1433745) (lf 6863008549512073887796) (lf 1433745) (lf 1433745)) (node (lf 2007189) (lf 105014769303588) (lf 2007189) (lf 2007189)) (node (lf 1056863) (lf 1044912086343680012) (lf 1056863) (lf 1056863))) (node (node (lf 1224996691971784716) (lf 117660831187030) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 93696104730989123407757334) (lf 1080963973644025910) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1876069) (lf 891817741525762098) (lf 1876069) (lf 1876069)) (node (lf 3195173) (lf 9002893894868871446548) (lf 3195173) (lf 3195173))) (node (node (lf 84122774184073) (lf 1116971880478769168) (lf 84122774184073) (lf 84122774184073)) (node (lf 11806492703664705601592) (lf 8322285644) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15772246187) (lf 1099000917913403462) (lf 15772246187) (lf 15772246187)) (node (lf 3539279) (lf 846767993437749286) (lf 3539279) (lf 3539279))) (node (node (lf 319523) (lf 927825091357147160) (lf 319523) (lf 319523)) (node (lf 1044945627757707400) (lf 76972189581324) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16309182643) (lf 7748479262460251439112) (lf 16309182643) (lf 16309182643)) (node (lf 3506559) (lf 7305793462074738245692) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 286727) (lf 878300893584719896) (lf 9003056050843736145988) (lf 286727)) (node (lf 1368201) (lf 1116976278525444120) (lf 1368201) (lf 1368201)) (node (lf 12249124496039062568972) (lf 945832893937762316) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16712130803) (lf 7231790286609372577804) (lf 16712130803) (lf 16712130803))) (node (node (lf 13490004103) (lf 102265520914490) (lf 13490004103) (lf 13490004103)) (node (lf 102816485367955) (lf 8855301945472603127860) (lf 102816485367955) (lf 102816485367955)) (node (lf 5839069209) (lf 127556167467044) (lf 5839069209) (lf 5839069209)) (node (lf 8658067577) (lf 8707809035685718540300) (lf 8658067577) (lf 8658067577))) (node (node (lf 12013756563) (lf 7379382255796850196496) (lf 12013756563) (lf 12013756563)) (node (lf 11511308769138242404376) (lf 1116998268757835840) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 7047274535) (lf 127558314950712) (lf 7047274535) (lf 7047274535)) (node (lf 3277107) (lf 1098971775351734308) (lf 3277107) (lf 3277107))) (node (node (lf 10805747853) (lf 8855220865286147522584) (lf 10805747853) (lf 10805747853)) (node (lf 11953940559313576148996) (lf 136347764326496) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7584211047) (lf 1099008066416705644) (lf 7584211047) (lf 7584211047)) (node (lf 3440993) (lf 8707709972986590625834) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1335443) (lf 107212585041944) (lf 1335443) (lf 1335443)) (node (lf 1053944578863022218) (lf 837765193303277614) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 13893181585) (lf 860285395295158292) (lf 13893181585) (lf 13893181585)) (node (lf 8658034793) (lf 1062926485121433612) (lf 8658034793) (lf 8658034793))) (node (node (lf 13624270987) (lf 1116998271643877440) (lf 13624270987) (lf 13624270987)) (node (lf 64325524299827) (lf 9150548929844295155764) (lf 64325524299827) (lf 64325524299827)) (node (lf 778331) (lf 1004410480183771174) (lf 778331) (lf 778331)) (node (lf 3260675) (lf 7231871355800711905300) (lf 3260675) (lf 3260675))) (node (node (lf 12147957909) (lf 783705508321542160) (lf 12147957909) (lf 12147957909)) (node (lf 9224227824150619963546) (lf 963880277192048712) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 13282160193960349040712) (lf 1099000917242314812) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3408193) (lf 134148203675684) (lf 3408193) (lf 3408193))) (node (node (lf 221199) (lf 819738700165857304) (lf 221199) (lf 221199)) (node (lf 118211393167559) (lf 860280996443275272) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129856946281) (lf 7231790284410349322248) (lf 62129856946281) (lf 62129856946281)) (node (lf 3375473) (lf 1098976173398360114) (lf 3375473) (lf 3375473)))) (node (node (node (lf 13221568645) (lf 1116999921649516590) (lf 13221568645) (lf 13221568645)) (node (lf 11142112669538808283150) (lf 1116988373153185838) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12470512453668770955282) (lf 945837291984273428) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8255135803) (lf 9002776796880513089548) (lf 8255135803) (lf 8255135803))) (node (node (lf 5301985295) (lf 131952334995532) (lf 5301985295) (lf 5301985295)) (node (lf 134702322573461) (lf 9150449851752004452406) (lf 134702322573461) (lf 134702322573461)) (node (lf 1876163) (lf 1004411579963850794) (lf 1876163) (lf 1876163)) (node (lf 3490065) (lf 1044916484390191124) (lf 3490065) (lf 3490065))) (node (node (lf 12282159239) (lf 837748701971038224) (lf 12282159239) (lf 12282159239)) (node (lf 105565801365684) (lf 113255738097740) (lf 105565801365684) (lf 105565801365684)) (node (lf 7315742795) (lf 1099000917779185732) (lf 7315742795) (lf 7315742795)) (node (lf 3342663) (lf 1044946171204288548) (lf 3342663) (lf 3342663))) (node (node (lf 8191210140627507527822) (lf 7896071238244798824472) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 57729259970569) (lf 1004418174752014344) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852679251) (lf 7231889363602151653384) (lf 7852679251) (lf 7852679251)) (node (lf 3449251) (lf 1098981670956531768) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11208351879) (lf 1116991671687995444) (lf 11208351879) (lf 11208351879)) (node (lf 1974465) (lf 819754094268170292) (lf 1974465) (lf 1974465)) (node (lf 5839151175) (lf 12818251812) (lf 5839151175) (lf 5839151175)) (node (lf 909407) (lf 7305757406889440149516) (lf 909407) (lf 909407))) (node (node (lf 9731940489) (lf 13087015002) (lf 9731940489) (lf 9731940489)) (node (lf 855784546461073558) (lf 1116992771468492854) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 7047258149) (lf 1062954527366152242) (lf 7047258149) (lf 7047258149)) (node (lf 3162407) (lf 9002920916466635718676) (lf 3162407) (lf 3162407))) (node (node (lf 87971199107220) (lf 963849491537641488) (lf 87971199107220) (lf 87971199107220)) (node (lf 12953559201) (lf 9150548944137946316878) (lf 12953559201) (lf 12953559201)) (node (lf 7584194667) (lf 1044957722653294666) (lf 7584194667) (lf 7584194667)) (node (lf 3277139) (lf 9002893904764476096550) (lf 3277139) (lf 3277139))) (node (node (lf 1400995) (lf 1080947480969445400) (lf 1400995) (lf 1400995)) (node (lf 50032947060747) (lf 860280996711710732) (lf 50032947060747) (lf 50032947060747)) (node (lf 68727597867061) (lf 7305793433487435923464) (lf 68727597867061) (lf 68727597867061)) (node (lf 819744752043212816) (lf 7453376421863937851452) (lf 819744752043212816) (lf 819744752043212816))))) (node (node (node (node (lf 1106053) (lf 864780748853870616) (lf 9003074066341757288518) (lf 1106053)) (node (lf 15570616456) (lf 1116976278794076184) (lf 15570616456) (lf 15570616456)) (node (lf 61028197556295) (lf 1044957718492545036) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577880279) (lf 8707529812508821061644) (lf 16577880279) (lf 16577880279))) (node (node (lf 110511187435657) (lf 900825489529700416) (lf 110511187435657) (lf 110511187435657)) (node (lf 6863008549520194945170) (lf 900818887963639860) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8120967193) (lf 129749620613156) (lf 8120967193) (lf 8120967193)) (node (lf 8658034801) (lf 747678904554389524) (lf 8658034801) (lf 8658034801))) (node (node (lf 1220629) (lf 684626314237509648) (lf 1220629) (lf 1220629)) (node (lf 67623924949035) (lf 927847084676726848) (lf 67623924949035) (lf 67623924949035)) (node (lf 15638257863) (lf 134153237332024) (lf 15638257863) (lf 15638257863)) (node (lf 3424567) (lf 891810587452260388) (lf 3424567) (lf 3424567))) (node (node (lf 1319053) (lf 7084360455804573614104) (lf 1319053) (lf 1319053)) (node (lf 15369543813) (lf 14965792804) (lf 15369543813) (lf 15369543813)) (node (lf 7449731119) (lf 630578718380752904) (lf 7449731119) (lf 7449731119)) (node (lf 3539297) (lf 8707746001783609655338) (lf 3539297) (lf 3539297)))) (node (node (node (lf 872488965) (lf 89620399226904) (lf 872488965) (lf 872488965)) (node (lf 7315218469) (lf 837765196524503086) (lf 7315218469) (lf 7315218469)) (node (lf 13826064528) (lf 122605479067668) (lf 13826064528) (lf 13826064528)) (node (lf 141303956283625) (lf 747674507715854348) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 7453250302387237781643) (lf 109956263641123) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538930286629) (lf 1116991671688233012) (lf 33538930286629) (lf 33538930286629)) (node (lf 1827023) (lf 1044957720237375526) (lf 1827023) (lf 1827023)) (node (lf 3326211) (lf 6936741465019331723284) (lf 3326211) (lf 3326211))) (node (node (lf 1220741) (lf 7379508356586416799760) (lf 1220741) (lf 1220741)) (node (lf 68723839311931) (lf 109959484899400) (lf 68723839311931) (lf 68723839311931)) (node (lf 136905372803303) (lf 909834889686761540) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522881) (lf 1062952873400696868) (lf 3522881) (lf 3522881))) (node (node (lf 1319067) (lf 8855256894083166552088) (lf 1319067) (lf 1319067)) (node (lf 8486430125394151096454) (lf 122604673761288) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1657395039200723052) (lf 801715503818375176) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3482023) (lf 7748515314347014651954) (lf 3482023) (lf 3482023)))) (node (node (node (lf 882786900221427845) (lf 864790088797028387) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 11745452175) (lf 8855401021365870575662) (lf 11745452175) (lf 11745452175)) (node (lf 1728709) (lf 1044957719029415956) (lf 1728709) (lf 1728709)) (node (lf 14020102025499227619436) (lf 8560090967907697573900) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 13892706443) (lf 10939760716) (lf 13892706443) (lf 13892706443)) (node (lf 134152566751380) (lf 9150485880549023481910) (lf 134152566751380) (lf 134152566751380)) (node (lf 1892547) (lf 1062972119015325738) (lf 1892547) (lf 1892547)) (node (lf 3195157) (lf 7305757411287486660628) (lf 3195157) (lf 3195157))) (node (node (lf 1253401) (lf 864770299735310352) (lf 1253401) (lf 1253401)) (node (lf 516151) (lf 117653784674380) (lf 516151) (lf 516151)) (node (lf 16040960235) (lf 945864779774967878) (lf 16040960235) (lf 16040960235)) (node (lf 3293515) (lf 1062977062656868388) (lf 3293515) (lf 3293515))) (node (node (lf 4362346513) (lf 9150449835259330035736) (lf 4362346513) (lf 4362346513)) (node (lf 110514274869385) (lf 1062954524547579912) (lf 110514274869385) (lf 110514274869385)) (node (lf 7718199347) (lf 9002776794681489833992) (lf 7718199347) (lf 7718199347)) (node (lf 3391869) (lf 1062958370958917688) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13356032135) (lf 878307492667850806) (lf 13356032135) (lf 13356032135)) (node (lf 1466419) (lf 819754096549871668) (lf 1466419) (lf 1466419)) (node (lf 135804116164807) (lf 107764957872164) (lf 135804116164807) (lf 135804116164807)) (node (lf 2105583) (lf 8707709956493916209164) (lf 2105583) (lf 2105583))) (node (node (lf 1204243) (lf 136350381572192) (lf 1204243) (lf 1204243)) (node (lf 9076653868811560468630) (lf 9150485882748046737466) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7852564549) (lf 122608163455032) (lf 7852564549) (lf 7852564549)) (node (lf 3162411) (lf 9003074038853966594068) (lf 3162411) (lf 3162411))) (node (node (lf 1269787) (lf 1080943082923098128) (lf 1269787) (lf 1269787)) (node (lf 565315) (lf 1080981565830021206) (lf 565315) (lf 565315)) (node (lf 68727060930637) (lf 1044950575089516626) (lf 68727060930637) (lf 68727060930637)) (node (lf 3424599) (lf 801734195918815274) (lf 3424599) (lf 3424599))) (node (node (lf 1368103) (lf 927825092565123096) (lf 1368103) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 76972189745164) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16712114419) (lf 8560181037701221892104) (lf 16712114419) (lf 16712114419)) (node (lf 900809545336029200) (lf 8707773033276978577468) (lf 900809545336029200) (lf 900809545336029200))))) (node (node (node (node (lf 1597573) (lf 107212584878104) (lf 9003074085033454960744) (lf 1597573)) (node (lf 90068884532267569981440010) (lf 810743596478529582) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13893198023) (lf 1098955282677751820) (lf 13893198023) (lf 13893198023)) (node (lf 16577650871) (lf 801717702841630732) (lf 16577650871) (lf 16577650871))) (node (node (lf 2885787659) (lf 927847087293972544) (lf 2885787659) (lf 2885787659)) (node (lf 8929061901273685835922) (lf 1116991671688069172) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1549304248956272664) (lf 134155384815652) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 8657969217) (lf 846758097832935444) (lf 8657969217) (lf 8657969217))) (node (node (lf 10182836929063844724740) (lf 684626316519211024) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 138001394393267) (lf 1080969471202115648) (lf 138001394393267) (lf 138001394393267)) (node (lf 16577781959) (lf 891817742196850748) (lf 16577781959) (lf 16577781959)) (node (lf 3326265) (lf 1098976173398310948) (lf 3326265) (lf 3326265))) (node (node (lf 1548437) (lf 810731501850624024) (lf 1548437) (lf 1548437)) (node (lf 56630687948871) (lf 1004379691844468744) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175194287) (lf 7453115184498247565320) (lf 16175194287) (lf 16175194287)) (node (lf 3309923) (lf 8707908131370195288106) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1409392645) (lf 837765199141748782) (lf 1409392645) (lf 1409392645)) (node (lf 4093943821) (lf 864786792409727022) (lf 4093943821) (lf 4093943821)) (node (lf 16107765904) (lf 882786897200971796) (lf 16107765904) (lf 16107765904)) (node (lf 136905708437736) (lf 9002758782482003574796) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 79174300680324) (lf 1117002666804314147) (lf 79174300680324) (lf 79174300680324)) (node (lf 64325255864357) (lf 1116991671956865076) (lf 64325255864357) (lf 64325255864357)) (node (lf 827459) (lf 1099000915765919782) (lf 827459) (lf 827459)) (node (lf 3211529) (lf 801722101290909716) (lf 3211529) (lf 3211529))) (node (node (lf 3691192343) (lf 8855247882485865283600) (lf 3691192343) (lf 3691192343)) (node (lf 4362575925) (lf 963880277863219272) (lf 4362575925) (lf 4362575925)) (node (lf 16712016101) (lf 945863680263340100) (lf 16712016101) (lf 16712016101)) (node (lf 3260741) (lf 945863679390810148) (lf 3260741) (lf 3260741))) (node (node (lf 1826977) (lf 7379535382582227583000) (lf 1826977) (lf 1826977)) (node (lf 4899528773) (lf 891817738707189768) (lf 4899528773) (lf 4899528773)) (node (lf 1974511) (lf 891787497707962376) (lf 1974511) (lf 1974511)) (node (lf 3178869) (lf 9002902918560800620594) (lf 3178869) (lf 3178869)))) (node (node (node (lf 4764852231) (lf 98966985867316) (lf 4764852231) (lf 4764852231)) (node (lf 96218744414351) (lf 1116988373153349678) (lf 96218744414351) (lf 96218744414351)) (node (lf 14161584277) (lf 1098983322371915796) (lf 14161584277) (lf 14161584277)) (node (lf 14020088513050675347516) (lf 882782497342423052) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 7600842263877932630150) (lf 113262784675918) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 31339772796967) (lf 9150512902146787754038) (lf 31339772796967) (lf 31339772796967)) (node (lf 1925283) (lf 122607492333618) (lf 1925283) (lf 1925283)) (node (lf 3359007) (lf 9002857866071852417044) (lf 3359007) (lf 3359007))) (node (node (lf 3825410069) (lf 900799096754339856) (lf 3825410069) (lf 3825410069)) (node (lf 1564855) (lf 136347495645260) (lf 1564855) (lf 1564855)) (node (lf 16040943819) (lf 1044957722384859206) (lf 16040943819) (lf 16040943819)) (node (lf 3490125) (lf 6936741474914936373286) (lf 3490125) (lf 3490125))) (node (node (lf 1319057) (lf 900803494800850968) (lf 1319057) (lf 1319057)) (node (lf 15638012101) (lf 860268902083624972) (lf 15638012101) (lf 15638012101)) (node (lf 16443662547) (lf 1098953083654176776) (lf 16443662547) (lf 16443662547)) (node (lf 3506557) (lf 1098993765584617528) (lf 3506557) (lf 3506557)))) (node (node (node (lf 9739988966106397196292) (lf 107214598307894) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 63225878437907) (lf 8855274923874838855732) (lf 63225878437907) (lf 63225878437907)) (node (lf 999917328870719638) (lf 108858027065380) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056431) (lf 8560172032700990390284) (lf 2056431) (lf 2056431))) (node (node (lf 5570256915) (lf 131952335093872) (lf 5570256915) (lf 5570256915)) (node (lf 35737953558553) (lf 900825485033406528) (lf 35737953558553) (lf 35737953558553)) (node (lf 16443580645) (lf 108864469516344) (lf 16443580645) (lf 16443580645)) (node (lf 3359023) (lf 801734195516096548) (lf 3359023) (lf 3359023))) (node (node (lf 1269907) (lf 1116971880747565072) (lf 1269907) (lf 1269907)) (node (lf 1614019) (lf 117656066457686) (lf 1614019) (lf 1614019)) (node (lf 131957302051044) (lf 1098993770618060882) (lf 131957302051044) (lf 131957302051044)) (node (lf 3293529) (lf 846770192461004842) (lf 3293529) (lf 3293529))) (node (node (lf 10847144912192639614982) (lf 963853889584152600) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128656686538946) (lf 882782499154460684) (lf 128656686538946) (lf 128656686538946)) (node (lf 136905641205941) (lf 8707908112678497615880) (lf 136905641205941) (lf 136905641205941)) (node (lf 89619862126608) (lf 9003074060844199149628) (lf 89619862126608) (lf 89619862126608)))))) (node (node (node (node (node (lf 286725) (lf 783715955561054232) (lf 8560235113882099269700) (lf 286725)) (node (lf 15503646887) (lf 1116976278525394968) (lf 15503646887) (lf 15503646887)) (node (lf 42336231399437) (lf 909832137485139980) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147507) (lf 6567707499954620760076) (lf 8121147507) (lf 8121147507))) (node (node (lf 9740205143287027277828) (lf 864793393975787578) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 102816619602099) (lf 7896071253637961613364) (lf 102816619602099) (lf 102816619602099)) (node (lf 8120967255) (lf 115461539381284) (lf 8120967255) (lf 8120967255)) (node (lf 1958079) (lf 7748542315054057996300) (lf 1958079) (lf 1958079))) (node (node (lf 12013707411) (lf 6715299469142098378768) (lf 12013707411) (lf 12013707411)) (node (lf 66524279119897) (lf 105559156686912) (lf 66524279119897) (lf 66524279119897)) (node (lf 1099008067021611204) (lf 122609640030264) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3522863) (lf 945849385739436068) (lf 3522863) (lf 3522863))) (node (node (lf 1269909) (lf 783709903146827800) (lf 1269909) (lf 1269909)) (node (lf 11953940561512800755778) (lf 8322285658) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16108069092) (lf 1099005867393450088) (lf 16108069092) (lf 16108069092)) (node (lf 3318163) (lf 1098971775351849002) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204363) (lf 83569326448664) (lf 1204363) (lf 1204363)) (node (lf 837765199679471754) (lf 819750796135940142) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 131405532717255) (lf 1004393986301149204) (lf 131405532717255) (lf 131405532717255)) (node (lf 8121131113) (lf 909804095509135372) (lf 8121131113) (lf 8121131113))) (node (node (lf 11476770955) (lf 107215269396544) (lf 11476770955) (lf 11476770955)) (node (lf 64325255864371) (lf 963869282344288308) (lf 64325255864371) (lf 64325255864371)) (node (lf 12765696389844702937114) (lf 860290894061338662) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3162371) (lf 1062930883167944724) (lf 3162371) (lf 3162371))) (node (node (lf 1220755) (lf 7895990169053459496976) (lf 1220755) (lf 1220755)) (node (lf 7010609527555859234970) (lf 9150666030031676768320) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 66528037642313) (lf 1062954528037240892) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506491) (lf 115454224302116) (lf 3506491) (lf 3506491))) (node (node (lf 516129) (lf 6863008534118911098904) (lf 516129) (lf 516129)) (node (lf 98531217785703672605851654) (lf 74773166325768) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040714415) (lf 6567707497755597504520) (lf 16040714415) (lf 16040714415)) (node (lf 3309929) (lf 945853783786061874) (lf 3309929) (lf 3309929)))) (node (node (node (lf 4630814725) (lf 95668451147822) (lf 4630814725) (lf 4630814725)) (node (lf 1351139265865924620) (lf 9150485876150976970798) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 12470512453668972421186) (lf 909808494965243924) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8389615675) (lf 7748398199865981878284) (lf 8389615675) (lf 8389615675))) (node (node (lf 5301739535) (lf 13086965836) (lf 5301739535) (lf 5301739535)) (node (lf 64324987297813) (lf 7600923349557583544374) (lf 64324987297813) (lf 64324987297813)) (node (lf 1892581) (lf 882810541734133802) (lf 1892581) (lf 1892581)) (node (lf 3375377) (lf 9002812830075578630164) (lf 3375377) (lf 3375377))) (node (node (lf 14429659287) (lf 7896026197850478526480) (lf 14429659287) (lf 14429659287)) (node (lf 12953559227) (lf 1080973870054113352) (lf 12953559227) (lf 12953559227)) (node (lf 16712016073) (lf 1062957277017636932) (lf 16712016073) (lf 16712016073)) (node (lf 3227975) (lf 1044943972181000228) (lf 3227975) (lf 3227975))) (node (node (lf 1237135) (lf 7379562404179991855128) (lf 1237135) (lf 1237135)) (node (lf 57729259986953) (lf 1004413776705437704) (lf 57729259986953) (lf 57729259986953)) (node (lf 1974505) (lf 6567806576947399835656) (lf 1974505) (lf 1974505)) (node (lf 3252619) (lf 891816085010481208) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10134560903) (lf 1080962877555081268) (lf 10134560903) (lf 10134560903)) (node (lf 1974447) (lf 7084369478396991160372) (lf 1974447) (lf 1974447)) (node (lf 16443285653) (lf 122606955348004) (lf 16443285653) (lf 16443285653)) (node (lf 1007727) (lf 1062926485121597452) (lf 1007727) (lf 1007727))) (node (node (lf 1224996691971784712) (lf 1117010368419266646) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 93696104730988573316399126) (lf 1116992771199860790) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 7315726437) (lf 1004411580500721714) (lf 7315726437) (lf 7315726437)) (node (lf 3260709) (lf 8707754996888236507156) (lf 3260709) (lf 3260709))) (node (node (lf 88520954912905) (lf 927820694518611984) (lf 88520954912905) (lf 88520954912905)) (node (lf 96718788228421268288241696) (lf 1117024657037197388) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9224444023324234301610) (lf 1004418179181199434) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162451) (lf 891803990382542886) (lf 3162451) (lf 3162451))) (node (node (lf 352291) (lf 963853888912982040) (lf 352291) (lf 352291)) (node (lf 1663051) (lf 122604942032908) (lf 1663051) (lf 1663051)) (node (lf 2007157) (lf 8560136001704948105224) (lf 2007157) (lf 2007157)) (node (lf 3539327) (lf 7748515319844572790844) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 155659) (lf 819738699561877528) (lf 9003074065242245660740) (lf 155659)) (node (lf 1908903) (lf 83571205996568) (lf 1908903) (lf 1908903)) (node (lf 1495254455082893324) (lf 1004418175020449804) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 16712130791) (lf 7305577262904345001996) (lf 16712130791) (lf 16712130791))) (node (node (lf 10268778629) (lf 107214866743354) (lf 10268778629) (lf 10268778629)) (node (lf 133603213615283) (lf 9150449850652492824628) (lf 133603213615283) (lf 133603213615283)) (node (lf 8120885273) (lf 127550328922148) (lf 8120885273) (lf 8120885273)) (node (lf 8658067569) (lf 8707908114877520871436) (lf 8658067569) (lf 8658067569))) (node (node (lf 14161240211) (lf 684626313297985552) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 105561438388288) (lf 1531963) (lf 1531963)) (node (lf 6912794663) (lf 129755190755384) (lf 6912794663) (lf 6912794663)) (node (lf 3309875) (lf 97860293378084) (lf 3309875) (lf 3309875))) (node (node (lf 12684894357) (lf 9150368770466037219352) (lf 12684894357) (lf 12684894357)) (node (lf 11953940561512599404548) (lf 1117024657305698416) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7584211023) (lf 5460866824533992112136) (lf 7584211023) (lf 7584211023)) (node (lf 3473761) (lf 7305793452179133595690) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1597587) (lf 1080953530968047640) (lf 1597587) (lf 1597587)) (node (lf 8633913991695749628042) (lf 837765194645454894) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16174932113) (lf 1004400583371014164) (lf 16174932113) (lf 16174932113)) (node (lf 8121032761) (lf 1098955282677268492) (lf 8121032761) (lf 8121032761))) (node (node (lf 11476885643) (lf 1116999922857476160) (lf 11476885643) (lf 11476885643)) (node (lf 29140480991253) (lf 1080962874132348980) (lf 29140480991253) (lf 29140480991253)) (node (lf 778327) (lf 1004411579695415334) (lf 778327) (lf 778327)) (node (lf 3285391) (lf 8707610881700160389140) (lf 3285391) (lf 3285391))) (node (node (lf 1253525) (lf 6715425569931664982032) (lf 1253525) (lf 1253525)) (node (lf 9224227823600260169882) (lf 109957605851208) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 13282196222757368004680) (lf 891820491177246788) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3440961) (lf 882808885621522468) (lf 3440961) (lf 3440961))) (node (node (lf 188431) (lf 7600878297068635340824) (lf 188431) (lf 188431)) (node (lf 127008023060679) (lf 860285394489851912) (lf 127008023060679) (lf 127008023060679)) (node (lf 70926084186217) (lf 8707529810309797806088) (lf 70926084186217) (lf 70926084186217)) (node (lf 3408241) (lf 7453331380370105925682) (lf 3408241) (lf 3408241)))) (node (node (node (lf 10000375941) (lf 95668451377198) (lf 10000375941) (lf 10000375941)) (node (lf 11142328850567594852366) (lf 927837187193028654) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16309215443) (lf 1004418175557320724) (lf 16309215443) (lf 16309215443)) (node (lf 16846315707) (lf 801717703244398604) (lf 16846315707) (lf 16846315707))) (node (node (lf 9731956871) (lf 131954482479180) (lf 9731956871) (lf 9731956871)) (node (lf 134702859460757) (lf 864791192335286326) (lf 134702859460757) (lf 134702859460757)) (node (lf 1876131) (lf 1044940128319766570) (lf 1876131) (lf 1876131)) (node (lf 3522833) (lf 1062930883168108564) (lf 3522833) (lf 3522833))) (node (node (lf 14429642887) (lf 7379562399781945344016) (lf 14429642887) (lf 14429642887)) (node (lf 1564735) (lf 113256140750924) (lf 1564735) (lf 1564735)) (node (lf 7315742763) (lf 909835989198389318) (lf 7315742763) (lf 7315742763)) (node (lf 3162443) (lf 1062960569982205988) (lf 3162443) (lf 3162443))) (node (node (lf 2214797329) (lf 864774697379168280) (lf 2214797329) (lf 2214797329)) (node (lf 7047028745) (lf 1044940126038065160) (lf 7047028745) (lf 7047028745)) (node (lf 7852679219) (lf 7305676339897124077576) (lf 7852679219) (lf 7852679219)) (node (lf 3187075) (lf 909834881834975288) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355835527) (lf 98966986260532) (lf 13355835527) (lf 13355835527)) (node (lf 1974417) (lf 819754094670823476) (lf 1974417) (lf 1974417)) (node (lf 7986667603) (lf 14965735460) (lf 7986667603) (lf 7986667603)) (node (lf 115457138689183988937637950) (lf 7453331359479384997900) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1187981) (lf 136352529055834) (lf 1187981) (lf 1187981)) (node (lf 1107989974220161190) (lf 864793389479493690) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 7852630117) (lf 1098983324385181746) (lf 7852630117) (lf 7852630117)) (node (lf 3211559) (lf 9002956945263654748180) (lf 3211559) (lf 3211559))) (node (node (lf 84122707067016) (lf 8855401004873196158992) (lf 84122707067016) (lf 84122707067016)) (node (lf 17248559293) (lf 113256140849230) (lf 17248559293) (lf 17248559293)) (node (lf 68726792478797) (lf 1062960575552520266) (lf 68726792478797) (lf 68726792478797)) (node (lf 3293523) (lf 8707809049979369701414) (lf 3293523) (lf 3293523))) (node (node (lf 1466531) (lf 1116976278525280280) (lf 1466531) (lf 1466531)) (node (lf 58829979639883) (lf 765688908842614796) (lf 58829979639883) (lf 58829979639883)) (node (lf 13724936103172250681444) (lf 7453367386077380771848) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 837759150552727568) (lf 8560181066288524214332) (lf 837759150552727568) (lf 837759150552727568))))) (node (node (node (node (lf 1138821) (lf 878307490654584856) (lf 8707809069770579001418) (lf 1138821)) (node (lf 1400875) (lf 6715425586424339398702) (lf 1400875) (lf 1400875)) (node (lf 43435743043599) (lf 1062954524816015372) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577880247) (lf 9002677717688710758412) (lf 16577880247) (lf 16577880247))) (node (node (lf 13490069641) (lf 900827140743299136) (lf 13490069641) (lf 13490069641)) (node (lf 8929061901273753084066) (lf 963869282075770932) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8120770585) (lf 129757338239012) (lf 8120770585) (lf 8120770585)) (node (lf 8658034785) (lf 765693303332306964) (lf 8658034785) (lf 8658034785))) (node (node (lf 10182836929063844724740) (lf 684626314640162832) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 94905178124558541550665754) (lf 963875879816708160) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15638257831) (lf 134155384815672) (lf 15638257831) (lf 15638257831)) (node (lf 3473719) (lf 909824986230177828) (lf 3473719) (lf 3473719))) (node (node (lf 1548449) (lf 7379508360984463310872) (lf 1548449) (lf 1548449)) (node (lf 1026930679425286276) (lf 122606687084582) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16175194347) (lf 6936606350433440595976) (lf 16175194347) (lf 16175194347)) (node (lf 3162467) (lf 8560181056392919564330) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1409359877) (lf 107212585271320) (lf 1409359877) (lf 1409359877)) (node (lf 4093992973) (lf 7379562416274619760686) (lf 4093992973) (lf 4093992973)) (node (lf 131955221397648) (lf 860290892853379092) (lf 131955221397648) (lf 131955221397648)) (node (lf 1153058410315284712) (lf 7748380185467472363532) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1155085) (lf 109964249628744) (lf 1155085) (lf 1155085)) (node (lf 33538930286613) (lf 98964368785460) (lf 33538930286613) (lf 33538930286613)) (node (lf 1585337444088922144) (lf 1062954526560845862) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3350935) (lf 7231889370199221420052) (lf 3350935) (lf 3350935))) (node (node (lf 1482901) (lf 810727102864588816) (lf 1482901) (lf 1482901)) (node (lf 4094124085) (lf 7896134315027861192776) (lf 4094124085) (lf 4094124085)) (node (lf 16712016103) (lf 909834883244310596) (lf 16712016103) (lf 16712016103)) (node (lf 3547567) (lf 1098981670956531748) (lf 3547567) (lf 3547567))) (node (node (lf 1319063) (lf 9150404799263056248856) (lf 1319063) (lf 1319063)) (node (lf 8486466154191170060422) (lf 882810539452432392) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1657395039200723048) (lf 74770549080072) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3506545) (lf 9002893911361545863218) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1105927) (lf 864790095440904244) (lf 1105927) (lf 1105927)) (node (lf 16040452267) (lf 9150548926545760272430) (lf 16040452267) (lf 16040452267)) (node (lf 2007251) (lf 1062954525352886292) (lf 2007251) (lf 2007251)) (node (lf 114852675792889672658419772) (lf 8707664920497642422284) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 11745222791) (lf 13087244364) (lf 11745222791) (lf 11745222791)) (node (lf 1098981675319574676) (lf 900819989354315830) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1892515) (lf 1098983323848310826) (lf 1892515) (lf 1892515)) (node (lf 3277077) (lf 7453331363877431509012) (lf 3277077) (lf 3277077))) (node (node (lf 31337759301641) (lf 9150449830861283524624) (lf 31337759301641) (lf 31337759301641)) (node (lf 516143) (lf 117654187327564) (lf 516143) (lf 516143)) (node (lf 16846266603) (lf 1004418178912763974) (lf 16846266603) (lf 16846266603)) (node (lf 3342667) (lf 1099005860212703268) (lf 3342667) (lf 3342667))) (node (node (lf 6509830161) (lf 864774699660869656) (lf 6509830161) (lf 6509830161)) (node (lf 15638012103) (lf 1062924286098661384) (lf 15638012103) (lf 15638012103)) (node (lf 111830139851395719213236274) (lf 8707664918298619166728) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 3416479) (lf 1098987168514752568) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7305658333200028598407) (lf 107214598144054) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 32439284441139) (lf 7084387492795500675124) (lf 32439284441139) (lf 32439284441139)) (node (lf 118211661586583) (lf 107758515421220) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105567) (lf 9002857861673805905932) (lf 2105567) (lf 2105567))) (node (node (lf 3422724115) (lf 136352529055840) (lf 3422724115) (lf 3422724115)) (node (lf 35737953558581) (lf 102262903668794) (lf 35737953558581) (lf 35737953558581)) (node (lf 7852564517) (lf 107764957872184) (lf 7852564517) (lf 7852564517)) (node (lf 3326251) (lf 765703198936973348) (lf 3326251) (lf 3326251))) (node (node (lf 3959644179) (lf 1116971880478933008) (lf 3959644179) (lf 3959644179)) (node (lf 581699) (lf 1117010363385856086) (lf 581699) (lf 581699)) (node (lf 8389533805) (lf 1044950569250971730) (lf 8389533805) (lf 8389533805)) (node (lf 3178841) (lf 6936777505910978658346) (lf 3178841) (lf 3178841))) (node (node (lf 56628540203047) (lf 9150512885654113337368) (lf 56628540203047) (lf 56628540203047)) (node (lf 99740291233316286277107722) (lf 122604942196748) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 136905641320629) (lf 8707754990291166740488) (lf 136905641320629) (lf 136905641320629)) (node (lf 89619861962768) (lf 8560235109484052758588) (lf 89619861962768) (lf 89619861962768))))) (node (node (node (node (lf 1138823) (lf 927848735823216664) (lf 1138823) (lf 1138823)) (node (lf 102816082649227) (lf 810743596881182766) (lf 102816082649227) (lf 102816082649227)) (node (lf 16040714443) (lf 1099000914021089292) (lf 16040714443) (lf 16040714443)) (node (lf 2039929) (lf 76969572335628) (lf 2039929) (lf 2039929))) (node (node (lf 5033271307) (lf 963877535526600768) (lf 5033271307) (lf 5033271307)) (node (lf 1482805) (lf 98964368621620) (lf 1482805) (lf 1482805)) (node (lf 1549304248285069336) (lf 860280998456541222) (lf 1549304248285069336) (lf 1549304248285069336)) (node (lf 8657838145) (lf 882786895388770324) (lf 8657838145) (lf 8657838145))) (node (node (lf 1243022085866012676) (lf 6641611572038928285712) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 103916399583387) (lf 105561438502976) (lf 103916399583387) (lf 103916399583387)) (node (lf 16577781927) (lf 1004411581171810364) (lf 16577781927) (lf 16577781927)) (node (lf 3359035) (lf 103358120001572) (lf 3359035) (lf 3359035))) (node (node (lf 1548429) (lf 810731502253277208) (lf 1548429) (lf 1548429)) (node (lf 56630151012359) (lf 860268901815189512) (lf 56630151012359) (lf 56630151012359)) (node (lf 16040943823) (lf 8559919828922833928200) (lf 16040943823) (lf 16040943823)) (node (lf 3342691) (lf 9003074050948594499626) (lf 3342691) (lf 3342691)))) (node (node (node (lf 2483134469) (lf 864786796906020910) (lf 2483134469) (lf 2483134469)) (node (lf 7315365925) (lf 9150449847353957941294) (lf 7315365925) (lf 7315365925)) (node (lf 1728595) (lf 1004410478975811604) (lf 1728595) (lf 1728595)) (node (lf 140754200477928) (lf 765688906225369100) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1171471) (lf 1117002671837872200) (lf 1171471) (lf 1171471)) (node (lf 64325255864341) (lf 7084387493895012302902) (lf 64325255864341) (lf 64325255864341)) (node (lf 876647) (lf 860285396771553322) (lf 876647) (lf 876647)) (node (lf 3260681) (lf 7231925398996240449556) (lf 3260681) (lf 3260681))) (node (node (lf 5838921751) (lf 9150395787665754980368) (lf 5838921751) (lf 5838921751)) (node (lf 68723839311925) (lf 9150548940839411433544) (lf 68723839311925) (lf 68723839311925)) (node (lf 15638241481) (lf 1004418178778546244) (lf 15638241481) (lf 15638241481)) (node (lf 3293509) (lf 1044942872669356068) (lf 3293509) (lf 3293509))) (node (node (lf 1269911) (lf 837753098675372056) (lf 1269911) (lf 1269911)) (node (lf 57729259987013) (lf 891787499385962504) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175177961) (lf 909801896485879816) (lf 16175177961) (lf 16175177961)) (node (lf 3195253) (lf 9002920932959310135346) (lf 3195253) (lf 3195253)))) (node (node (node (lf 4764917767) (lf 107214463926324) (lf 4764917767) (lf 4764917767)) (node (lf 131403384971431) (lf 95665833902126) (lf 131403384971431) (lf 131403384971431)) (node (lf 16443400341) (lf 1099000914557960212) (lf 16443400341) (lf 16443400341)) (node (lf 14020102025498824900668) (lf 891789696731381772) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 1187857) (lf 1080977171206242382) (lf 1187857) (lf 1187857)) (node (lf 30239992635415) (lf 8855401025763917086774) (lf 30239992635415) (lf 30239992635415)) (node (lf 1990851) (lf 860290894866645042) (lf 1990851) (lf 1990851)) (node (lf 3490079) (lf 7453367392674450538516) (lf 3490079) (lf 3490079))) (node (node (lf 31338296188937) (lf 9150485859658302554128) (lf 31338296188937) (lf 31338296188937)) (node (lf 1564847) (lf 8322236492) (lf 1564847) (lf 1564847)) (node (lf 16040943787) (lf 1062958376529264710) (lf 16040943787) (lf 16040943787)) (node (lf 3359055) (lf 8707628905994274553894) (lf 3359055) (lf 3359055))) (node (node (lf 1581217) (lf 8855337958876459368472) (lf 1581217) (lf 1581217)) (node (lf 13490495625) (lf 666609717040283660) (lf 13490495625) (lf 13490495625)) (node (lf 16443662515) (lf 7231970428395444469768) (lf 16443662515) (lf 16443662515)) (node (lf 3539325) (lf 1062977062656868408) (lf 3539325) (lf 3539325)))) (node (node (node (lf 79791760533807327459983364) (lf 1080963977066709046) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 92484965266054652776169490) (lf 837768495059386420) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1108007568553951382) (lf 122608834625572) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056383) (lf 8707745985290935238668) (lf 2056383) (lf 2056383))) (node (node (lf 5570453523) (lf 136350381604984) (lf 5570453523) (lf 5570453523)) (node (lf 66524816023607) (lf 9150485886046581620800) (lf 66524816023607) (lf 66524816023607)) (node (lf 15638241477) (lf 108858027065400) (lf 15638241477) (lf 15638241477)) (node (lf 3408175) (lf 93462246801444) (lf 3408175) (lf 3408175))) (node (node (lf 1269899) (lf 6641611576436974796824) (lf 1269899) (lf 1269899)) (node (lf 1630403) (lf 9150666042126304673878) (lf 1630403) (lf 1630403)) (node (lf 131957302051044) (lf 1062977068226936936) (lf 131957302051044) (lf 131957302051044)) (node (lf 3342681) (lf 882798990016839722) (lf 3342681) (lf 3342681))) (node (node (lf 12282355879) (lf 8855401009271242670104) (lf 12282355879) (lf 12282355879)) (node (lf 113263322349706) (lf 1004410478438940684) (lf 113263322349706) (lf 113263322349706)) (node (lf 16712114357) (lf 9003074032256896827400) (lf 16712114357) (lf 16712114357)) (node (lf 1080953530431176720) (lf 7453376426261984362564) (lf 1080953530431176720) (lf 1080953530431176720)))))))
set_option maxRecDepth 524288 in
private def p26855 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f8c389479b8f561f023bdc7ab0ef51c6e3d5871a8ea31f1c3a847798fa21de236fc7cf0dbd1a9e3e786a68ecf1f3c3b3466f8fce19ba3ccc7e50cdd1e5e3f0866e8baf1eec2eb44c58f361312370c79909891b7e3cb84c48dbb1e7c26246d18f3a13120d9c6df03651ae637081b28d6b1b740d941018da20402031c6b900c5004e35a80128d631ac400946ad8d5a004a353c6a700250c5e1a9831686330d4c18c44a5895a1292239c4af08e5106e258841a87e70de41f943f786f20fda1f8c37907e1430e25990c28def07b437b50f983ae42b2845c69f2115426e1c0909aa1431794850508f8702423a831c37520c541d60359074a10f0d4c84350918702424283dc37720f542161be9084a0af0df482b426186be0982214c4b50851089e0f68226845707b4115422983da08a21cbc37d072d0ffe1c083fe87fb0e041fe42ef86ba0bba179c35d05e50bd61ae82f4865f0d6c197432986b60ca2193c35b064d082e0f5820a845b07b4116425d8156097214ac1ef05290a660f7829888a70e0c22943b786fe0eda241c4b309051206259848088ff12cc23f42ed86ba0bb2178c35d05e10a760f7829c852f07bc14b429b83de0a6a117c1ed045d0ee61bf83b8876b0dfc1da43b186fe0ec21d9c37f076510061c0840088070e04201447b896611ea23ec4b308f90dc61ac8370a1c70dfc87150d383da434a82fc4b320bd420e0f79082a0d30d74834474580a21d1287bc4fd0c0543d614190a9023d43ce097816aa1e301141c650efa16e0e32876c0f921bd1c563e68714a1d717c41c6873f0f8543a607b90dea1cf1b643e150e580d201d41f250e380ea14841dc40d781ae034c018438d86ea0e322ccc35d0c26051417845978b32165c27150e186ba051417647cb8f9a1f2a86fc375008a047485b838ca1bb0e0c1be84688def0e042b284e286570d6c195451f8e521bda28dc51f0a361a22141c1e90505436e0ed8168a1b3142c02d852f0106435e3d386c18f0e1b02824c5b70dfb412437e50d5818a0942196c35b0659434e2b280b30459434634685ed0cb1433e275852ea19b16942d084e2893f11b424f50cb892e2cf2864c48f091212345a14a7382c6056c70449a3879a13ac1c649939352264c4d18a67061229ca4d1c2fd06022a3a4c9c9a91346264c17f8994a18f19ec338863ea18b1a3c32c50c3828e11fa860c041071d42fe0da81bf02d542f61ad85db0bbe0ca21c7c4f1071d1cfe3c3873ea17706d40df81708db31e1c36c50b98a02180a85bc7410db71ca436d50b58b220d5c062824ea1671a3c32285750cb616d43ea87d70f5d0da6348835103b20d041b450b18b2215dc2da50af8d260d9a856c4ab0d3612da855c76d0dc542a638486d2a14f0dfc25a84b307713b2e0b1815b1d9542960ad811c8e131f3c38450a38aee15e45b2417382e613dc279900e82e73d042778f4282df05bc0db8172a143044422942e386aa0b8a84fc6bd0e75422e1a8908aa13b00ec1c5509b81520ffa84cc7e30df9425e0a38170a12b41243af50938aba16a2848c0a90801423e0548402a11b12ac0ec908b096e1ccc3c8c7930f21422e0ec836aa11305140f08170a10f19340bd8316a10b014c1cb50838bca044414c5081856641fe07b811ea0fb13b40f9507b8a1e01841d450798102414e37286bd8fa21af23d1c0ef01791aae39c838c8c831cec35587a320a518f632086730c7941de3548738870f0dd41c35075899a131c1ec83b4a0db0124836507386ea0e3a838c155023941be0ed816ca0db03b405e506b8586419e32985f28deb419c37a50698c3a0544178474f8e9e419e3e78738a0cb059c0b281cca0c713d4022838ea0c303e408f505f8c3a054423f444d86f6173407c844c8d931f543eb86c8a0bb047c82dc6e70daf1eac36b50598c6618d4344505780a20e5a82ac3810aca02cc2005053898214ba828c0a704a608aa082c1050206073281ed051207a00e401b904703363a9a823c5c50b05410e28690470a5e1bb682186eca0a3037c81e819b007200dc01980bd014e3a5c0cf82391d39413e25a85a70851409e0f782cd204d41360a28168a0971bcc3a5c7870e9541263f187ac8e871f3c3a746a98d521d0a823c007000214340fd50458e86410e3e787a08eb71ed43ad476d8f9e1bd238ec14703991ade35b871c8d5f1abc3b650418a160e9a81fc52f0eab1aac3d1474589fe1d52386c6af0e191c2e35587448ddf1bbc3e8870aa07b00ec01c8035006e38042318e22a0771f44377475586fa0f741cb46b38d661d5281cc7cf0dd940de07490358f1e1b2e3da86ca8b0f052c0a780308b07161c2648582a06705340a48030a063050c0a08030a05f0314073502d8af602e42074acd8e3e1f8c3e949b786a20da24d4c9b7159a0c1c17d89a8959b26dc56682f913a926de18282f7060626da12ec1eb04ba089a813c1070bbe0a627ecc9ef16c612245ac4fcfa04e3f642058fcea04f10242038fd0a04b07ac01284d504150ab61569025204e3cdc1518fb0a05718bc0b189ee855b0ab415c82a1056a3c72814c6790ce206041955027854e0af47885025a04a0ab681382ad05863c3a813cf2d05523eb2812cf1f1f420ac47e6502380da01c40e65021828a05ba1c4c3750711407e80f9021006a00e47005021a03e368c01f8d8ea03f00dc01e80431b21) (q (ReplayFast.packedGroup 6 0x142c8e5c05b0751472602191c7823a416c0f951c5877e142c86751c3808e466a8e0c515076d46fe2ea80ff089546f60ae811ca37719e4342863e94d329a44cb82fd150146e62f891b78f361b9a8daccb704822fa28d9c13302d946c62c885b4a35f0cfc3da512383aa448a75bc04700863ada8d6c1d903ae254a2f0c5e30bc146ae323865aa353141482b5159819a4562860d0c10ca9469e3c88729096e068c25351a58792433a8d1c03909ee0af4829c08320a607ca8d0c0590076020c84f8388a33f44441b5519d83ae28828cdc4f907192e0624a8489170146662c785b4a32f18241808630a327124424a848708f6276a865c60905c9428e8518b8b0af62d82864d0c91fbe18ac80e50c98c4e18bc7f149fd96f628344ee848b13f92dee86490cb16f5463e8c98493231d120e0a88482a32b191486a5193a3222cfc24a89daa323121c24489e0a31f12442428a00a31b05f40d0410f892a3f62085c10f021607328c5c5791425462609b81a0a30f06041a481a086cf074419f869306060d9a89dc6930c8a44ea8c2c35b030207328c1c1810659452609f9148a303063c082517f853e45ac156517d863226dc390872c957b2af41c5517b8ab608aa886c1d9221945e617b894a90db1e5c4365177a28645d681a80e4885f1a6c0eb842ea2e7191432d51718096026a8b7c14905d943fe06290ff0f9d45b613b9086a2d7041c14a51678e3e421a8aec1510901294606380c514a1435634890d4a183430425b51498c160b8a899c789096d1d9635c8764a20b15dc88251038eaa1b8287ec177062d2af62978ab98eaa1cea55ac51d076d2ac621f8468955b05140b64aa5a1fa106254ec21706592a3e0ed915c9443031c0724775a25a0e32217c58f018e4102138c575228d09a63ba8aad156a09a41388a8f03b2288455a869f096e1e243af8775155a10bc5528a9d019a456c5584aad956a1dd455681d904d62a3a556ca9d15722ad434d8775096e1e3c3cf8579226616d249fc17d02fe00c23c1d1030b691d863c1876090db1eb42da4775927e2ad43ba8a9d017245240eb80c501ca1b2c3c784b70d222af2435c12f02d91dd649f8ab51572459c54e8439087a169c06d83bb082615e405c869b03ae21b443590f9206e1e343c5878f0eea1d64365879f081e104407285b50b660f9c01d84eb035e0304335858b0b1a10a41cc83ad155a11cc1c687390e861b7c22083f8a2d31d3c1c65167957224fc51091658d36075c8b1d0f922ab164406287890f1e4264365879f216a455407251618d260d0489b515f8c2a1a228aec12f0341456e1f491598b2a10622f0c5e10d11455e2ca824ea2ab08ec2da51538a5e45463aa86e4a29f1acc368514d80d6026a8a5c651065945261338a20a28f03142c89040a1fb43f40725145818a03928a1c691096d450606280e50d961e3c87c513f8ab608a238ec4b30e3944f6349913b936e196c89cc79d0e5944de0ea80b9224544d60958123006144ce2c88265144144c603d80e6a25f04bc0b7512d8dd61d02895d0990d8d44a632683e9094d449e066841aa217163c8855125818a448e4db911101c944860bd84a6a23f06e40e3816aa23b0514179511b842e093a88cc6910af6435686a84b6a22f14841db51138c8a129a882c68f222643e22dcc6470f9e164410c87ad21321c7c882824e8b6716e433185b2a2271e2c3c7879d0f3e444a88ac69d136d444e32d86670b6944463668732a14b0764852510f936e092437d8730a21b1a7c4db50a58d3e4292885c0c7083144263cf85b6a20f1cd43dc5105835a0c62881c4b722031e443db50ff8d9e039a87ec75f0d8d43ee2ca8250a1e71abc39e50eb8c8a129286cc1c702e1435632d90c18f3a1e2a858d0f9215f40d407350a5a11a26da84ec367211b1ccc3c884b6a1031cfc368503783ae02e481b84b6a0fb019403381cca0d71bec124505183661e62820c0e50b6a1b3e36787b8934713d487547e788b2417a3f2c1db21e51f8e06380e68fc304442f2829a8faf1e7432f46ab89ea1aaa3eac3c721b11f4601b90a48f9f1a3c85847cd89ee41aa1a8c35121191f1e20590c08f8300ec4d147bb86ae43523dac351215d0e3e1ba838e8f670dd484e47ab86ee41023c9c1e320f91e1e02290808f0b07b4828427f83d209fa1b5c35106d5093e1ab824e843b079c10e43f986f20fe225bc4ab096d0e8e1bb83a287530ddc1d442e586aa0b920fec1e503f907e60f281f883f707940fd425186ae0942126c35704990fd61bc83f485cf0d5417341f383c607ca142c1e905090a060f4828086cf0d441b3436586a20d921b1c35106c50e2e1ba838a8e6f01141c4444b86f6112a1d2c37707490e9e1bb83a687570ddc1d5444786f6111a224c37b0891129e25684a6883312c420c46b98e6e1ae2080c73702011cd639b87348e0f1cdc38346cf8e6e1b3a0d9c7930365018e3c980628ebb1e4c3ae47638f261d8a394c7930f091b363c986cc80271ca400946eb8e521baa362c7290d891b0e39486c28e231ca438846b18f0e1ac23bec7870ef91dbe3c3876e8f3f1ed43d947038f6a1c0a37dc7b50df5175e3e685d68eeb1f343ba479d8fae1f523c1c7d70f051d663eb87588e431f5c39046f98fae1be23cbc7e30f2d1ad63f186b48f031f8c3c047738fc61dca3afc7e30ebd1c7e3f1871e8e27) (ReplayFast.packedGroup 6 0x1ce43a0873b0d521b0c358522f8a160ddc0f4910318ca153c8ee86d10baa115c643522d89a2082a8eec03b078e1cfc1c645ad80760f1c374873f0f66102c20285ac95eb142c1e3805b00722a946a38af50f260abc1548c3b1a3209040cc8bfa954b47741e38aa50f65477601c850b078e016c1af83590e821cec3618755010214b406f85ab04e52a9601c850b078e016c1bb87c10e721d0439d86a90d861d543d58083010214b429781cf018e02e434a85790b1e41022d6c50b078e016c37186e90dca1aa436087550f56020c040852d039e031c2d68aa4a2070d6c1af8d738aca02cc1174cef86b60d7c6a58d631932362402383cd00b6142c11a8cd719de1ecc2058405183635cc05491dc99df1d0439d86c30dd61d5404187930a5e0c1c68a4af58dc61ba437286a90d821ac63aa83a90106123c297421b8d620e4410d48bd80720ac43c9480f8a160ddc407421b97d21ac427284ff0a0a140c1af835d098e082c034835b0992007c2658021053a015c10d480f8d521b7c3d585530a9e104c2008d6e84370d6c1af822f2416086c5ec8bd5177a2f3c5d28bad175e153c1bb850b0786189c0f185cf04f7440c297421ba4161a140e48481245a481c1e286790d0a18dc1ad835f045e07240dd835d167e22f45238af515aa11b413d8c8d1aea333c674803908ba086c0b58c5102b6203a13dc3c506ee0d6c1af822f0a1614bc3d0922f19de362466b827b0a9e1b7a917d22f08aa321a917c3c50a1614bc3d486eb00721f543c981630562336a916cd5918f633946b180390b9e0ac431391b78be246dc3c9522ba42e2d5c08789e6a45300541cb515389da0aec8a9521f93de204e4098adaa42f11ac7ec8487091e27aa909c4d10801204e17e830116191f4624a8b568d632fa43588397041a204c1ee921b0776118c90f87d1173e2f3c909846117b1484e28584e90c4e14bc3d087a50ece1e6c82d8baf23d62f2423680f90b9a112a82dc4e90566484a3e8c6b1072e08341ee846324360eec02d91bb08c21f446288c5d0a1613a4313852f0f421aa41d4846d08aa312a3e8c05b077600dc0ad80830d7e1b5c3bd905b02b60d741ac92071a12127c4d48d750fa247ac07b8ce8a0b700dc0ad905b242e47ac6778c291931489e1d484c10895489622592238d5e1d22910c4ed22a7454c3c9521f97d2482c6008bbd08c22fa49058d590d0a19e431b8c4102b60d646b1862713aa0d6c4e18a15066a067c68e521d80721e4a90dc1c9037605c290bc05b01061aec354850b20b60ea42368d7c9027118c409496d891e12544b6497192e2246c244897690272fa43588397041e0eec5f4920b1026314462083df173e00d490b81631861485e02d850b01061aec35483a908da312c22d8c5d20b713a431387d490272fa4106868517d2482c0e4848110262ef482d815d1761416e5e781bb039205ac33c868508c211545ec86371792189c2368a00902706ec0e4816b007a1a145f483bb06b619e41ae835920b6056c409805b01061afc36b9217243603d4090829f052a18fc4d48cdaa43700f408c5217807a020c35f86d701ee0462409d20b18f5203e07b81e906b60d7404186bb0d7e1a9c36b880f102609dc08e520f920e0bfc485505b8776482c1ae835f20b6082c02b801f0042483c0ad803d06b60d741af808318521af43728793053e08cc14a9211844e32fa907c03d07760d6c1ae8d5902b6483c04184b90d7a1b940f9829f055e0a54674505b8776142482d8d59241f056c02d803d01061aec35483a908da35d48f5845b241e33a282dc4d309a200f41dd835b06be416c90892170dd21e4c1578233243308a465f521780b600f4360921582b6020a908c03d06b60d7414b829d053e03d482e8792a0b70d6c1ae815b1852339414b829d053e03d482d4c2981ee0abc82d46b1a4160d6c1ae835f002a005c00c803300a601340288393041613442698517053a1ac41ad835f045e48446108233185148461ad835f045e48445d282331759484e2e791f0a4230d6c1ae829d039219e40dd868508c205ac31b9213241e32349088c98a42719e4342863719d233bc908c3cf02b6189c4f0520f855e03dc82e879303e613dc6c2520d8db2047a358c35b06be08bc6088bdd18022fc45cc8be30d620f1c157805b08021e4c20986e30d521eaa358cc1117ba30045f88c0717322f8c5f6837703d20abc07b805b01421e4c35886e8a4170d741af92098a4201d41055207a40e18bc3158d84a40f34243138d14a40b010c15d815920b5480e2a08636a403134400f820aa3ff156484751fd89fe0f7484251fb86be0d642e280ef04e547e637581f2a3ef0ef41c651b582c6020a65bc5c70865329e20e9054993f142c1d14c6180d60eda5f4cc61196e46d46538c9f0466067c5f451f58b82160a8f9c0ed013547c631385f0a3df0d741af835923db28941808982a36b31848f1913f236947ae1ad835d0bcb04442f2829ca3d301341cb51e78c5617c265bcc61047e08c465b51e5964e0c04565470786be0d642e382728cdf1c1c33751e386b60d7c8e84cb7996e327c89fc35b06be44fa873d0e70239478608e90e70be1477e2ef8296a3bb159411751db87960e328ecc04723af1e4c374873f07920e328eac35b06b20d328e9c62704d147460538226a39f0f3c299505b823a416c3c951cd878e))) (q (q (ReplayFast.packedGroup 6 0x16ac1af8359240303ac13951f7a3f6351a8eec35b06be156c91851d380f2474a8eac0ef1b11474e29291b1843645460fa8214a04b0f1c57a4d8986be0d641394d758102435c2964d6997f608cc6634d5f8c5e14ba6accd59007600d45fd4d59976e01045cc4d4f97da440c6034d2f8a1614b268ec0f9023934260b191a297d307cc896838a84372fa4107821a99fb2b0c1808afe99e713641174ce981f20d6c1ae91eb053a177c6be4ce581ee03e4667cc6923d6321a65fc2bd03e516fe2df854897ab1aa45dec73907191ac626885848adf08a490082268437086c2b785ad8b5a13b42758c748b5b350427c8c8c8adf086c5f4856f0d6216b45de8d41008e482c6ac81f30dd21cfc1068bcf07820e325decbe9043616b42b786b1199e2f541ba804703e61ba439f87c10ade1ac42d6804703e61b943aa920b06ba0d7c91b8bbd00d2082c26384d1197e14ac2968629077e33f25dec04703e61ba439f920b177a0efc1c64bd597d2086c6728bd503e533965f4920b043634bc28586e50eaa3394407852a99cb1b943aa8be92416086c697850b06ba0d7c2d5880f0a5e0f1c5db80690416131c2688580999f2fa410d920b1ad22fa410d85ad0ade1ac4677821b1a9614045f4920b043634bc2858ccf0dca1d5429685ab0b05333e1ae835f03e600e45db858500d248b2665ccc7046234625eac03917a92eb61ad835d020e0a72552d1b10dfa1eea2d6c5ad0ade31d4646920b18f60efc285837506ba0d7c5528ba500d2082c26384d119961e843d386a90e7e0e34000804117c62eb46408ccf008a3082667c35d06be01a410584d3204a07ac1ad804b025200c414e8c6903d2029c63285530dbe173c2328c9899970efc285852d197f16ac2be4aa58a16016c1df83750f821ce435483a90e761d543a086c30076471424780828b5b15bc2d691bb0d6209a4646862f18d916b62b786b1241619e434285ad154a35646b1863923a52a96552804703e61ba439f91f6978703dc08e4af580b6020a552c6790d0a35046a58cf70c721dd631482688b5b15bc358920b178616b4021856f0d62482c1ba87751ab22a940f986e90e7e1f02552d20b24691dd63ba83bf0782333a3bac0430ee929e6021815920a516b62b786b1241632fc57a80790b5a0f045528c5103921a1424083e5152611b422f8d748b5b01e42d686b1241635641e6913f1996482c53c91d51a3929e61ad831107ca29e257ad20b199e2bd491a4ccf841a2f3a57acaf5197f482c5e1cd2f1a822f54285835d06b200e41e3805b03e61ba437286c10eaa020c29781550c3e264c67b4baf89b2180a358c29f247e1ac46348c6d053e0d6c1ac82a1069a31c2358c29f0b5a0aa415191d519e516b691f835b06b244fc65f8231069a337a2b7c5ad0ade0a7c91f8baf0d6232341588ce88d630a7c91f920b178631ec6498c690b9e1ac25e1c29f247e0ac415e8cda975f31d41588ce08adf16b4905856f1a5e350463a850b041a2edc1e3803903e61b943aa852f101f18a467b47cda2a214aa2b7c5ad241615bc2e78ccf0f9a31ec6af880f079a48bc45e8d4f0dd2101439f87b2901f482c6af923924662f0c2a7910319951f3666787cd1926011c68781f30c521b943aa91c48f9b333c2e78af50d6308345d2850b03d20dd43588c81220631942a791dd0da115be1ba85ad0ade32346bf8ce9008e47ac6ba85cd03e61ba4373873f0f361f1c3e68c11033e348a2b7c3752416203c63d8ce51abe078c02391eb1aa617340f986e30dd21b9c39f879b0f820e3c2f992370ade1b7a407c3bf175e203c6498cef808e1dd2407d1eb077e142c1ba835b06ba0d7c57a8c870b9a203c10584d109a60a740138107045e3084632804503ce153c840838c901f0efc1ba835b06ba0d7c02b801f004201a414e8ba509b21f04117873918ca079c4074af5808e0efc3bac77503e516b6905835b06ba2bd4684923b24220a7c5d78cef004201a414e85df1a96358c5ec8c991b1200ec2d681f299df484414f8baf247a0d6c1ae835f0416134c14e810701ea0a7c90c8c2121be31b40ac8ceea433011c3ba8792975f482c6708ce518d233b40238baf0f2548461ad835f247e31a4676921109a208d490c4baf8b5a08345d7521186b60d741af820b003e08d4908523f86b60d741af8297052a134c010820aa3bf0d6c1ae8d4b23be338291ec35b06ba352c63a8d4719c208fc2ef82970596346291dd20b1ad335a469783c717a935a690583bf079a48d2684c35b06ba32346c28d7f19d2177c14b82cb047e348a57acaf51a82333e6468d7f041a2f3c9058d590782011c6678d69080a1ecc3a086eb03e60a8c6845231814e08ba667d103046a333a5d6c4d10a12424420983a695eb2bd45d6923097ab08345db4bad975a08345ea4bada4722eb45e1c20d17852eb6881820d046a2eb2919c04706ea48dc0f4835b0dba1bac3c982a3046a48cc8698cc0a4730f9c9195237a4160d741af85090a16082c0348bbca46719fc1ad868706ba0d7c91984d10ace082c00f8226a46b08345de523386b60d7c11a8229041a2eb2918caf519df08345d24af5a41633bc57a8d2f18f6357c02383cd245e353c202838b0e821bac3c982af055209046208d1d03323002917d20b220608d46654af595ea31d464986b1245e3202358c03b0a160f1c02d84050716) (ReplayFast.packedGroup 6 0xa6a53ac09f0a9a29d261bc23b1b6530c628583c700b60e9a616c2c51a322f663e186d920c12eb628583c70a5d29d620483f494cf1dc4377c6db0239120e205838a8803187424142a98992131c20e83b5003e100213fc03f007236620fcc22f023e07e413f86ef14ce0aa41578c3694cf1bbc27c804714ce2f6461b4a678dde13e402381f30dd21b641688a6720fe2eb410d46ef89f2011c6168cdf058207cc37486d90dde336a533c35b06ba0d64532ca6514ce0cd453a4bd981ee34525dbc69f096d2eb616e8c3084ff07e4117811f09f2011c0cf827e8ddf057409045ad89f2011c0f9427f97e22f745f980f7055e2edc0f941f9845e047c10d8ce117f630ec0fc82dd19ed07e602182af01ee086c0fc91e3198e16b40f986e30e12086413f45ad89e616b48fa8d46897b13dc2e781f305061c2437141f9897a1b8c0f984bb09720a0c37781f8897b40e438484bc8e23101460b467f89f24762117c11f18ea08bc6364653850a1c4436e44c5883a426a117cc6904360b745f1822f097613c427a8c9319321314329867f175a11946104bad81ee011408e8687a1520a0a33fd1dd18ca086c16e835b06ba0d640aa830923de086455f44c5854a13146104653a3ba31941ad83590ca60c44638834d059e308407b804521e9194e1ad835d14ca17fc560422f98d208bc5f18c21098a119464c865308b2321a329c5cf04360b7407f82830e121ef48f344c585420664638422f98d2086c16e80f7008a0a941178c8702ba047436987090506173c22b8c98897b07e42608282845f0a9402280f704360b742ea90f4823f08bc25e8be318a2047c64c82cb23f631c48f18c650472324a08fc22f17c6047c8f18c64823f08bc8f584bd17c6314414f8c750ca62eb4610835b06ba0a7407a802f03de047c26291ff1925131611791eb190e12f45f18c51053e31d43298bad18420d6c1ae829d01ea2f6468c8d34823f321c2e68bd90be2187c10b804506ea086c0f2867f0d0e32042a9811f0e7a131462b838d0a1214342b383bb0b7e323208fc0450dae047a62bc3750436079439e84c520c61424286840509c6323427d8c9297b301145ec46538ca6315a665c5c10b01194e26c8d3b18ca194c61082c9047231c2329c4d923d6321c2e6829f19961f0c2f986531a6b067c6384c51a3d60d6c1ae829522d60a5c07a85df033e3142674c3d70a91332e39f9063080a423c6404c519932321c63a8c2118e2314462bcd851925314602282c51a322f6690687c2897b08bc25e84f518e912f611791eb06b60d7463a8c990bbe0a7414b82cd01ea321c610804509d613c425d84bd043607941ad835d0bbe0a7414b8021053e32345f18c9318da477463291bd0da61d9c225846b23fe320405086a700b201845d28c7b0a2a0f6c1db422f84ea08bc27c84f709e62fec8ef8d4b1a8e0b2c8ee8cca976f1ba436c91bc845f47ac1ad835d045e2f645db80471a8231446058bdd01f233a460d85df053a2fcc62b8019004207cc37486d90e7e04741c6815502b20eec04d8b9899d32edc5ec822f1a8231445ee91eb1a6a302a628cce918a134d60238d349a0b006401380bc99d3011c8f58ce9058e07cc37486d90e7e0e341dd9061024234140aa815917924176024809b1a47007c05e4ce9808e33a462b8d15a0ba07ca62bc35b06ba0a7c15d82970bbe3452628cc51033e30dc691823f18ad35065ec8d4101de2f726a0cd41176e08bc833821b008e037c15d81f30dd21b046b186d920e133a607a8ce8a0e30aec02391eb01d641845e450678436011c06f82bb03e61ba43608d631822084c5cc4d4181de2fca69ac2c71a6916fe27d85be976f2f641178d4117f630ec5db87069a6b07cc2e680f90dc61ba437387670db21e6c225811d091e17c25dbc0df04ea34d4021821b19ee07cc37486c11ac603ac5db4d6380b2056403e4d35853e0b1c8ef4d2386be0d642e082729a3317348334bd9845e0d6c1ae8bad22d613641648bd917f6346469d8231198d2f661ae835b22d60a7c0238bd9198347e43e24bd986ba0d6c8b5829f175a172c8138bd91836479c5f94bd986ba0d6c8b582c9175a13648138d3517b234ec6b18d230c563302691c2310426348a4c0c2ff061226026c2c4cb09b216126b1c2131b0934ee1ad835f24612f661ae9027008e0d6c8b5829f175a172c0f986e90e7e0e342f883bb00f2013c09983bd17b245346b14d3586ba0d6c8b5829f175a132c2699027008e07cc374873f0cf21a141c6863b0776086c0fa82151a53171c2a4480f80b2020a117c35b06ba08bc023880f22d60a7c8eb4b9f8c5217c2407c22f101e2f740238375043614346948b9f00b20f343e087390e821cec81c86eb0eaa07f43c990cf05f630c2694c047043614341e4838d0e761d54905852c901f08bc023880f23ad2f660768bd8901f0d6c1ae8359053e0b1c16082970bbe0d34694422f84ea0d6c1ae822f053e45ac8ef82c7187508be8f58d3b06f62fec10d850d03ca0d6c1ae835f101e0a548b58297004e30ec2e584d9008608bc3c98cc70dc61b7c2a785531a8e47fc69a480f97f6203c3c980431876478c1648cca901f2fec1af83590dd21b9436c875523a62edc40785ab2401203e8f58d3b043614341ad835d0a5a14ac1dd880f1a960b342ef8c3b053a010c01080f9009203ac838809aa417)) (q (ReplayFast.packedGroup 6 0x1b6c25983832142115c6758dc91b0d015e43584b3096a11b46ae83d90e1d001e6688d6d0d6215346488d45080a27e439c874307ee13c41bc886b08b235e4221844108da015c6ae800700761b7c5e9850900d6429a4fcc6b1192235142788cd11ada10144fc83869923118c22a8d790e6e21ac0e581bd02d611b46ae8b5d896612d46fc46b196ba360c39b886b039606f4648816b08ae14046bc846d1aba01ac35890a6992311945aecb5d182a066c6c390631a8a13d42598c55192241fc1c190a119d603dc86f89f993f20ef46ae507fa0c611a2648c2c71921418e6c1846308aa41fc6bc4dc981ee0acc08e4b5d9b922d726fcc06b07aa0eca6e4c4650e6e33de0e581bd02d92d765ae8d82996b101c8394b5d99ee361c6688d6d013e21ac33b868308c611646a28d790c6e101c02084f520e61ce402b844316ba121c5ad4057896a12cc435846d1aba438c65a81e519a235b41bc87370d4e015c02c83b301322f4a67bcd870966315401e8df921ea0e0c850845519ee33ac6a280f71b92418a87acd7908d241fe39b886b039606f4281816b08da47a41ea8d5c9bf333446b68737039606f42038d450a0605ac6ebc3df23d1375625984b507fe0ff401384d908a5372637787409b4f12d482a4d258bbe0a6a67bc4b32142116467582b318a927e625984b507760f2c1d9806b17a51cde43589f913d63724242846108ca115c6a28c551af2011439b80f91a9527e643589f9116a35b467b846108ca115c6a28c551af2101c02280f9182a04640cf86d71a4a1cf46d285ff192213e4160838d090a267a6d2cda507d2369a6d2c4b51ba933de43586770d0612d46d249f993f215ec6c149f990d612d44fc8d8313e2375c6a284551af211b46ae83d1086633dc21a4dd799b610146b64a098cc612da4fcc4b5116a35b450489f907d227c26d2c6371b4a0fa46eac9f5090e27da6d2ca0510d619dc34186371b49372633b86830c6e485a6e3c5ff134936fe18d834c9b6b12cc5ec4da7940a36962438a0690d736946a284b5096621ac4f989fb13ce0fa466d8d6c9b4b21ac686867709661a0c2308d870c7218ac500486b839606f44354cd1896a426c82a88b5182a334411d8d829abf03348ab4d4ba16e046269ac49b0ef21cea67bccf71ada17146c1840901de305267bc4b507fa0ffc66d84c9002e3514218839699b712d484d88b5182a102c6c14bf797ee0daa660c69b21f244042db4c2d8d3a0d925fbd1090e612dee0ec869f0c8a0cfc8d788c3a27219623b5c61f096612545bd46ad97ee119460a8c1f0c4e1dac27586ad0f4e1cfc461838c97ef30545f080450ed613ac1c6873b0eaa1ab43178bf6980b123c5544bd9870642825cec2c703e525b660290e317d5230e0238be6916b12d42ac83fc8ed712cc25a83bb079a0efc5ce8c050e1f01ac1d946ad89d612cc25a91c5180a438c5f5850d0a5e0eec1e683b300d62e721d0c075222d0e7e350863e850b2ae42964053879213ac6af4033850a01340298da319b60e8401982bf1b6d00ce02680531b4603e42e68393002e00544618dc300661dbc359844b08d6100c6df8a7508da104c6ea4033809a230c6e184ef00a6368c07c85cd072600cc00b801506f61f0c2f883951b82100c6df839f089636d423685151b790e7e204854d013e1dc43b586af0db61d4408e8a75092e104c45a86ad0da214241cf8d4a8ab725b44b8439589d247c2142c241050a08f41d08395009a005c2c290f51a6a37a2142c0330ab6336c27b8c2d058e0e842e68395009a005c1208233050a2f642f84285858e1734640870f1982161414290f5061e08b2660cdd719ee371a640c6d90ede0474247844a986f01840fd4c2d87420e540268053048232046d7455b87420134029801701fe03e42ad8da691870e542c2455b847a08cc6d58d351b490e860268053074203e42ad43a1809a014c1d0855b9b4609046d782330ab636921d0ccdb09a21734026803307420acc4618db50ee21b6c8bd48c3848200cc66d84f707420acc2e68395009a08cc66082b30be218ac6e443a1a29a41fc27b82c7009a230c6168c370a9617341c9803306f61dc43e286dd089617c430f91d30a160e840f984d10dc61a9c04f8dfb0b7e37e28e9c393002a134423583b7009a37dc2ad82331b9d4536019907f09ee0b1c8fc4dc99b9233dc6ed507f809a13442e680331b6a1dc436d8db7057e46f26dac393009a005483f844a985b078c0f38dc30ab636ca461cc3709b213441c9804d0066006400a843f09de30b411d914d03c636fc6d98db51b72102418d829d20be41fc461514d89de152c2e6837b23a6453436f51d3847600cc2778c2d09b2013400c86d3048236cc6da8db906360a6c14f917b823a05746db514d806630dc26885cd0726013400a837b0ece112c23583b722f64534353517b813e09046df514d874209046de4c37986e01342ac856521eb0904854c2331ba530de02685650ab230da83fc46b08da41fa61bcc371b8541fe1db8dbc99b701346e2839520fe336c6ff507f809a09046e250718a2a0ed2833c29b09b208b26eac3b31b79352e1da8dbc9a83112c69dc00b075134d618d822c99ef156c2c24ce18ab6160266fc25322f5336e11985850ab63752640c5c50b0131a62f785750a513196313852898af15942014c518a1a01640fd4c3b8636) (ReplayFast.packedGroup 6 0x32c466d86df0a96154c65080a7045a22f4374873f0f82118c5e948bd98b62eac01c84ed03e622f41618a010636305266dcc5b175600e42768c498dc631240f94ccd86f6335429281fb199a119c5e94ccd99aa149405d896d03f6316c5d5803909da1f043a086eb03e6333466d4ce78a4a33540fd80bb12da32ec11f8cdb833230525e9c4b3096a2f4a60ac4b3096a305266acc5b17560f3c6028a7989da0aec902800b14f1316e5e38c5a999b0ad46024bc787b22f1a3c2c5530f0a33325cec04317391d9607c91bc89431494286850b094207ec6028cd519b51286286850b0eca128415d8c0499b711945b64a01896612d45004cd58eca0af42504cd18d7a1b52654c0430239305668f90e319511d962928765094207ec25c91d908c630523b2c50d0a16301431786830a4a19dc31f81cb096606f425a811502ba05b4419876501f203dc64890a11403339c8718ca28ecb072c0de811502da142c2868c0502ba1a0c29286770c7e18bc50684b31402121425c84c1096a437c60a92171b4a1d9484d846112da2db401e90e723e1324625984b51966438c6ab4c5b841a32ba5d5c4b3096a2f048718baa98930af4602c4b3096a34048718ca492db12cc25a896c894312cc25a84a097ff029c1154be18d621aa469d4bc7896612d43874b9383961a0c179902696bf1b0c3a64b5380b2414a503c4b30d5b1ab4602899e8d5b121c24a899a8b9707ec05d85cb0d5907ee05d8be103f6316c2e5c4b50b8a2d7a0fdc0bb17c22e4c00181fb184a078c5ff85cb18be2d4c0018cdb09da0de4370875501762f840778003184a13b466d84b50872189c2d585288b97309405d8be1000607ec2e58bc703f613b425a8047140e1ba439f838b080a426c62445cb97fe172a615c4b521212ffe2a6854f1892369c61541fb83f6334461f45cb8b96115c62745cb984a02ec5f080030b962f1e2308c3e8b97172c5c9c7371891172e023837b09da078c66d840507161ce436f85cb0baa30bc5c98b9f046a30aa5cfc0a70f452e4e00c829b046a08fc615831b18712d7e077843896a712cc2e685cf189e2f6461746c58d5241ea356c6ad08ce2ffa07fc0ff0baa194a05dc0bb116a2d4c36280bb1b4e08ec633456b8ad614a25aac3c915792d4e3628c96969717342f846c58176369c3628b4a83f707ec1df8c44969709041198cd48d8b22d405d462195720e32303c3cd0f65043e0ce8c72817702ec231810f007e181a1d9c4c10be1043e0ce86c507661164645800308c618846398465021e327439e85cd0f36189c2f883430bdd0ece232823d0d8a000c231862108b2043c39d8755076632448e291a50a1a2db21d9c73d0f36000c231862108b2067469083b319e9281e14f87928d8b000c231862108b234fc63c84651a9a173431391b7057a33ea310c4ed09d631e2303c04118f1043e00184b5196a0e3408783bb0aa303c421a44a18a1a142c222cc6321c631fa1d9c5cd057a2e7a0e2c40707920e2a087cd671a722f1c1bd87c08177312405d81c5187e010400184eb080e0efc1c587390d520e6466d8b93096612a425a83b30c3e189c310862d18be115c627846d16aa0ea45a58b57021e2cb425184a100ba017c20a89e707ca1e6404a81b303ae25821d9cc3f0082000c275838b0e761d5466d84b50a5216ac219843901e20f920e2c0030cee1a0c2308c5f0c6e189c22a89f908da313a05dcc45017630fc0e28c5b0a060f4425984b524520eca0e2c2411849032e35384450dbd02ee05d81bd038a02dc0d040bb9892101c020800309d641cc39d87550e721d0c39f8c4503f6281c25a84b321c6309c0f2809f06f2336c5c984a901761b441fa86490a5e14b434a858f019507ee25984b507760f341d9806b1745032e39d87550e7240e429786070f321d8c20d80cb019a07ea05dc4070082000c27590730e821b14503809f0a9a15441f78331096a02ec5a78b5d16a5281e622809f016e000c0de81c503420cc45038c3f09d60104203907316b62d7c39c87410e861b141fb80bb0a9a15445aec1d721a9281e5ae8003039619dc25981bd0d0605ac2308c5f0c6e189c5c28b770912281a66dc4b3096a14342858c2721c63112668c3cf07862e8c5ae8c449923189c3178d168ecb12cc25a850d0a1632c48718d5089871d9420c44bf898612fc6a04c55897e14ba60ac4b3096a14342858bd3995a438c6994b6d896612d465e90e31ac927e625984b516ee2db41f48b5890d7094c10540078bbe041c166829a8007001c001846518aa05746864787809247ca39bc4b521351ac635487670896112426083e907451106030850f074d001e001800717a61ac439b8d450882336c6b6840703363052003c7371a8a110466d8d6d080e30540cd87371a8a110466d8d6d096a101c60a80ed086a0eec6c384f50966315423490dd008a42841c68ceb000e1d0239bc441096a1e1c60a873717a603b41ef84348f0f21ac6b684091b06140c3c3486b896a0ff426487879bae1e1a3e8c49516d9043e0aa84b3021d1e1e5e987378006118c358c15b18a911063588440821f043c5ab46b1800612cc24787d08883000c0aa867709661a0c31b8fd8800f1b6c3c340038e6e000c0978c548007001c00780031a9627e202bc6db0231001e39b81cb037a001c62a84411af2015c0b544419922351402289f90e82)))) (q (q (q (ReplayFast.packedGroup 6 0x9dc8a450e7815e0732853c09920fd42860df82f0a13b007c1da509b8abe08a2846c5770af22a7a43ac817060221d283fc13302dd41ce181826884bf0ca412f832a81ff07a407f5071875a11ea831c1eb03de0bba82dc7d30cb1414e28885488c5b168c3164ff58a8e18da147c28f065532be7fa8caf1fd51f263e49196851707fc145503583fe359a80cc13304d10a2e14582ee9fb30e0c1bf847a9f9f151c31f4f4f9e8e0f0479f4b978b0e1202227c44f08f51f5e597849716c51d865cb876117551ed6346834103a21f5c1a083090f693cee34f81d1211a0d9a737c31b04513986143906885eb054417a4e2796be0202575c30905fa2baa6fcc13d13f1372634f909c8f931e743e442e58e2a0b926e2c3cd078e3ce20a7c14f0415369e02390729b4b124c24a8afe87230e4430085068faf1f5c3964d87a0aa360e7e78e671cba10147304d798a1e0eaa6b6c405071d359e0a882f29acb37f480583c12025038681a80e0986f143c61b4d5da0323a3c203900a9aaf355c6fb83bd1be5355e1e583c52005354618d82d49a8b433c55ccab9070d2dfe5c48a1109122dfa6a0c9d915f20c245994d3b92860bec4994d219a4234ec48282fb120d34ee1808307125d34864a5826905f2246a68fcd1f060e0bec4da4d1f95d60be45084b2793a60c1c5934c3b859630ea68ccf411c5a101c7a74d158aee2c3a59ac5770af22cd2686c495123133ae2868c510dda14b2651c0171945339e01b8dba99b7041c14c4cd5878e0f348014ccd82660b623d9c03b0f6532ee1ed806b20e11ece040909f0f6532d63c7879f0b6132ce73784051cd532c66588f3b0812388a658c40b080a389a657c4071ce932b605380bc9947007c04d4ca180d60ed2648c2850715097e057822a82fb097c114411382fa044a355c3750d5503fe1bd80fe96ab13ac5aa4c5b808a32d2624c2c51a3112f615884bc9853010c6144aa58b222a922dcc33b0b7130ae0ea912492db13c44b64c1583ae450202fc04300bd2fae280857e97c3010465a44a389d6128a029c50d00a52eae066915a972f05ec8944b9383aa4512410c4f9172505360a6882084ff011c13f47c786ea1f1a5c9c04707152e461a68181065d181e2758606967f13d48ed4b3d8c3a4572500c5110a261a224fcc60905c525b6202838692c30aec15f8dc4917b14641da482380de0732410c20505e51f062f0829a8ed7208441184e28d6b187c90b8b57092a279a324c1d903a22832316c59f09c50d4634f83508837031c2c7841a845b029c11645dd83be0dc22eac5ff0c79174e0eb91428ba30bfc17e8a0c8b97173c14144a3877e43c2004c461001110563b3844a87ef18bc20a40098a4a00241fb44158c424692004c009041a115c2518115037a072c0b58785073214941f28415078613ac022838d0e761d5439c87670d5212cc0ad8bcd08da03e459e81d30732128425486832326056c2448529179a2e441d1844b0b1e1a6c2e885d30f2e44ca251c115037a072c0b58785073214941f283c30cee12cc34189db13ba18fc8c844158f0a0f0c1cc81cb096606f42928415022a128c5dd83e502d6056c4ed846d08ae34fa251c4150966172c69f85dd08a631e407a84ed00861f0425191c68b97105463c87c1094613b425fc0f92391128e0ae8cfa882b14941fbc46503f506ce2ef86028233010c68a405f857607ca02ec0a704a6089a004c00900ba2804656405d8f0a0f0c250852509d6017402f81fb18c6078c08c8459196504661bb846d071a1ce43548767097e1b7c2e685d5197a2e4c651405f80ba13ac3c283c3071a1d0439d86db0eaa06cc02f8118838b1ad489941b3896603e407b8cb317b2328a02fc0090f0a0f0c25084b50ed614a42d5843280131e141e184b30a4a25b465684eb00120e0c8508ca300ba0e3439e879b08b207ec82d8457197901760238c62801325b465684eb0f0a0f0c2508cb308da00243b486af0e161cf41d4800d80020e32004c785196611b42928b3f196200245f580bb01f2112c22485d10c92128c3c28b3f196212841e1896d195a13ac29280bb007a071439c86a9074610541d4805d00be1cec3aa840707320f945cb84b5001a03c421c400d89662d5c25084a90b5610c429489610c5a075c82840098f0a11b44b68cad09d60e6429283e5167e32c41e184a1096a03b40048405087232ec2d58be10e721e841c68529008a172c45e40098f0a0e64292896d07ca03b42368cad09d62cfc65883c3172e0ddc25084b3095212d41c387390e761aa43a1875507520e8c25f800d0012017c02e84150dbe0fdc2e88649094610e44b08b570b56075c29481b30c5a1e624b6cb3f19621e1433b86830a4a118431b88bd08aa25b44fc4b3f9b4e328445a8cbb0e6e08ec5f54a018f0a0f0c33b84b30d0614942308637117a2cfc22a896d88da32ca45ec62719791f0615d8cfb0f0a0f0c15782bb022a072c33b84b3037a1a0c2928cdd02da18fc6da8d0708da0f7c4ed876b167d1e163c28445896612d4222478589da12cc2928cd503f61e1464883832142117c22e8a0116da2f4c15891d88f0b149466a80bb12da316c5d5803909da078c250837b199a2db42e687c1195e1e1436f8c488f0b152c61587851aa11f066668b6d0b9a0dec66a852503f602ec4b684ed03c6316c5d584a1096612d48718ce723fe) (ReplayFast.packedGroup 6 0x18fa40ec89b113200c240dc81d103600c2939c20d0ca549c6938907313dd49c61828309133149be4e48ac505f22a0a936c5370a7a138a935c4dd099e1612934ce2d0462392a933c4d7099e15228fbc2431c3d47ce2bc857b171d478e26383b69f2b134426485489c4307b48f94d698a860e7a144c28905d9351e49f81a0998f02640b74c759c423e547a082331cfd2fee63a8d4717f6478c663823523ed351e63a80b7048235a489f8d46a4cb107465d52638a1a14b2384c1d103aa245a141c50d05ba14bc3d090390e1207f40058282813b079c04e86a687a712cc25a83d324b9416e25a80ed0871332e23691cc89f713ec6654713808e011474c41ab8bda191c346827705f6416c389871f03554986308847aa4bf17ec2fa84e2a4bb14541d847df8fbe195a92dc6a9074549660f083708fbf1f7c39a89b6a4af1454630524b89ea492a3bfc6eb0efd495602083f30e9e0e2a050c4b1095a02842a983f8a4a712c425684af09562dcc1d68b6ea4a335ec22c8c58a49f02a405e43f3896212b41f9524d88b23032879d0f30719492e1c690f32493173425684af088d0e3e25684af0b9a0e3c8798446a48f12bc255815b093649043b38776a48b1dec3a443f1896212b42a683f0993f12c42578c9ea4871dec24d43f3813e0fca920c4ad095e03e4224523f80b60e928e7c62f239d48f601a80809b9307646e4523b86ba184c3444c578166315a91cc075247514d629d853509c5408e00d802901793d3e811820a9b9b3e3c7c983c71b99371691c8dc51e9d48ee29083b4a47337046dd83bf1b79176e56683188bb3176c2ec8688a46f423c3288565065948d60ea9233868226da918c1d5066626da87dc0cd21f51836307860d09c548be3519206a33f07548cf522d8c2218da914c541073d467e8cf80e6a40f0d2c2ee4087a40e09a2042c0870002021290cc3492305485e28e8688825704ac091835f01ae07340bf9134a3e707ac13051dd83aa47ea37ec1d5136d09462c885b50dfa0942337c4b106ae16543378250a3b7467c072517d8c8e12fa461c5df05390d9e19f869311860d9a390c56107f91bfe1068168897f0ccc10c869d0b2212fc12781a5035a45f225fc6ff21321c84395831903464452004c0090005048627c84be82370484002811a894f0fa42c7868f0aea19142d887b70e521d8c2538419835a1062893c0f901ee3ed2892c03723b5358e01b8d62989313bc62450a989f247ca81ac56923b9293e34b8a4e8b7716ec892428b8c2e0a2a6fcc613206918561808df8889f18542274d678b2a449a0bec55f02f92cfe01d8b3e8ca718746b340cb86f6032a261c4b1098507a60f48652990303e464048bd884622f2721ce4316cd3c061208efe9c872d8424a89ec9583386c5604e219c42090411d8f029c43390c11a8e229c37386c7104e419eaa42a47474e1b848608e411f8e1a9c433c0471082351c813c061208f00a42301ac45e520f8a2216a2906c3ad16791b16362873897d313e40238be8a40348048ff520b83a61e0a8ecc9c909122c128dbd1d916451e0e34d878286d746dc1b54cb58d3632d425b52058c4e48827c1c2351f05480677f823b1c3d47fe7958e6704663e12780c23b04863c026c9cd93047609046d951fba22a46de88391b69e633cbc2038f30a3f313b480e51f389e213ac7aa51f189da13cc27c900aa3df00ec4d14f5b9ed208d47ad45f38b9a17ca8d7d1af1665364e6c982351b2126be17f89aea15308cc7ce50939b4242a46e1507980b213cc01c907903e5109e2139092a3cf3d047ca82311fd5479602289a29b5b010c6d651df89e607ca8eec4f102e53dfe7bf82351e412b1e1808ac69f1b3f7c1208f2896f339cc1208f32958339d47c682331e6917462e88ac1061226ca43ac87516f10dae34e836aa3b32c5c24789d0a3a712044fe519185fe0c244d64875a3220c2443a5101a20216ca6d2d1d313aa369459151d7826e0b628e9d1d723a627428ebc495092e2bf28e9c491138d471e2869220a37b441c88a51b78d3a16d28d7c49513b12b062e88ae69387270c17e8ac096f32de44195179942a0bf457643178a0206ca0d5c9f903560c5a5bfc06103f9293e34c8b7e8e2f031c0628a4e8e071c0c38b4fa19d923e841578f1e81c3038425b4957a2f246bc4ab8307121546be1818305123545e613489330612241250bc30505fe285a69dc2f7145124be4978d3b12ad24be8bc830505fe24ba8bcd17904d1436e09690daa1430a1c850832a9af301846bc51a58092026a4a1d1a5241e0c241808942a34b255c48d82fd1295295e2448a56a32f12542478a528ab705542ad5193877e34ba4d3c9bb05fe269a8c8c87505fe20425bfc68d16492de645782fd110527fe5bf8b7913fe282a5bcc495091e2de24ffc48713fd463e2038ee2a2f715d486a515d9d4e0acc78d515b8bbe0a62067c2b11d8901de0678076a29b26d417f89d295d72bac8f25141a2820f241e78ddea2833fa41e58de6a2732cf44fe513389fe414a593cb2715192e5e4ee830916851f5e3eb89ea93fb463c4fe48bf9fb22e5a42cc859115e17b445948bb917e22ec8998487117122fe45f88f6a267124445d4a438922121c52148bf91ce121445f48bb91ca122c45d51298922121c57d512589f6414a88bc4f10f65029605280a3039944262af822aa1eb)) (q (ReplayFast.packedGroup 6 0xe0c80b846d20211c662ff88ae8803100438c84070ed905e60bc82c102410dce17b83728fd340142368ffe8edb0df41bf83831fce11b47f2471986fe0e0c736846d1ce111c62ff8ccc88030dfc1c083831fda11b47f842e380c60dfc1c184011fb211f494c929d0ce606dc43a847125320dfc1c1847d1fb24a7441986050276032417187190f2223dc389c1d322862402238c06306fe0e0c200929d1fb211f40db81c707021a0421481bf09be00bc012802b003a1c4c24a8825103e06848c4881b08ca0a64238880c8e27018c7ec837f0706100423e81b7038e0e043408429037e23b446e84df005e0e040d091891196119414c886508e30fa47df8faf05863c5a064c37f07064a7494c84011022220c24a887c80c7018c14f80c92532067426f84cd08e1154e309863a88e3180c86e44439e5a3e1c1198e6886e72dec1b987d90e2a452447243738c8a1a4c32c436789be133426d84d50ed6238c474864506cd06961bf83831f8211b47de40c98192018c14f833109be133426d84d5033a065c86e85e706e60694474876b11ca238c3488aad0c8a21e432c87d30e3e45b444583470fe60bdc5bd43738662137c01780250056007414c829b155a0d1c4128837103620b43f9864503b244620d2c37f070605e409082bb1f4a11b47d3412186fe0e0c78c846d1e290326031829f09be00bc26684db033a43742f38121091223b447d88cb0c8a0d9c3f983470b0a0a6c2bd80c882f30dfc1c18ec308da3b02090c063053e137c0178121053623a4471864506ce0d1c3f9412180c60df40908f131f463edc15d92808243018c198819d11ca231447181d311d204847278e0705763872090c40b232903267d58fc51e360aec2328ec480c7067486e84df005e13342f3846517c2180c389829905360c6c438838110c61914187929910c21fa4198837306fe05e42368471088606940908f231c4a3a847a28f050082057404f823b0aa61d94406865d0da605bc93e87dd0eda1a9c03c81f500c6032410e4121a5322184236837f10b6397c707815d0241216e309929910c20dfc377880d091a216c91482330482160c7cc46ef83b62ab20d2c37d06fe39e479c82331f1d05e61c1886306620df40bc8f911cf608cc79e417990e2191430983810706337c42d922910d2431462d87dd1e4e38a47a58ea30e52057402081a5094a1d040bc86ee98b7216c91484cd09b60e0c62d8e470afe08d47464cdfa5322184242886498b7133426d838310b648a411982410afe3e6a5f0c2cb0e270df41c18be118b611b43898f131ca23afc7d1803f224e1d9436986d70ece1b9c22584bb00bd1c4e5f08c5b0e260ef466f8cef1d31337e1de846d00560e0407c8cdf1e1e387478b8765216e069266fc3bd09f20e3486f873902ba1aa4727907b048208cc7b08fab19be3dd262dc37d06fe0e047dc8fb31e2a3b047298fa50e2613e462d90b70ec92f861be837f07063ed478c8fbb1d863e9c1de927496ff184c17748b38e861ce45f048af826611a2455c181064d229e009875707f121d61b8887491471b345c9489f8c2635a244dc2bd19dd210e2c8858f10864a5446048978cf619c431d48598a1e2dfa420c02b003a1e8a3f9c7f31165205e0eb80e48fe71fcc2bd889a8fe7229c42088ab0d22228c3f9878b24161e7409781370caa205c44f88588fe7229c34884b7115e075c44b84310fe5482e453869111460df41c1878b0f3a19542f38468a2eb075c8ba84b69083229c94f88410b224aa49058816913f122494c889ea553229c94f88410b221a4445185b50f5e1e7432a812f0bce4372953c5910f054a7e132929ea15f42bc25b52a583ae1e0a46cc37f070612bc258881f25362362951c57723554a860da8370915f0e0c2488493090a22bc40b9285113d4a7e133929508714a761bf83832537051c23e52998c223f6294ac5a72529228e32288a2a52f031c858c1d721614a561bf838101b610a2827c0db209d08ae133822a9aa315d43c14d199aa20b62658ccb11a313f4e0a3816c9e873d0c7e982bb1dc94a4e94984970922267a949ca95092a265a28ec51d0c3a3182948c335235535be20584071add484628e861118c10fd620983f48aaf166c90845558aaa155c3444baf89922eba538c11120bd26d64da8a7105fa0be45465275857633ba8f8c6810cea18fa854d1f121523d042738f3e95971a8c93a4a7193420bdc4e949b594e226d41818aca850b0e1c2868284a51f147430883b8a51b2c242438b049a1b34344ba528b89d6143464852899e52189c7964cef89f233ba943c7e120d14a160a3861108fd0a0e2e782a7050543be877811a85eb187417a528382c62bd28dac05923694a062328ebea4871484834820a886b10d4137843298d3158420145ef883a48e22b2c0b30aca08aa2b5d2430e9102b6056842107fd0046236850b06ee189c2e68c690022002c1d487490d521c2c3cd87a10dc215ac2f7527f855210741cb8015002e484c1da4c698b9a142c277846d0c4e112c3b487670eaa1ef4634527d8c264472824c591209242d21b5c2fd06d549663519258a2bf12cc8af51e18bc20a721c4c5cd01f247820d2c407071103a65758a1081c7038c0d280e88d730d5409e86b8851f193c147527b8686441293cd10121f106ae19c81aaa4ef1a8c2ee50e7844e02ac87352758c26) (ReplayFast.packedGroup 6 0xd04455832a8b970ab40f781ed1162172c19986f28b9704b40f781ed0b960864379c8ab1125172e15688b103de07ac0f68f5d1eee3df416e888505ae438447f830910690ca632288a085af07bc0f58b7e855b07bc2e5826d05ae0ab41948866855b13840f784cf055a49dc3014329825a07bc0f685dd0ce20ca4171c5b910a10b5e93b84e103de133c16b82e30c060ab443746f185de0bb43398661836e0dc216bd2770cc223e2096c12d04ca0b5a370c0b911310b8e0f782e28cc320d424a88fe862b3a9c1528f1a85af04b416b8267087109de0f5827685c30cc485242df862a0b7c17090508cbf1a4c91a4593818e467a1c0c1ed0c090cae458833b110d0bd632383e922410b5e06d85a71c4104b616b812d065620fa16bc12d107e0d0442742778a8e0852096c12d04ee0d2c41c4277825a0bd416b883a825b0bd441d812d100e09dc42583010b26133c26e81ed04da3c7c7be82350afe3f2a13bc6a30bba0bd441d812d100e09dc17c922f107109de13682f510760e0441e81ef245e20e413b865f1e1d0bd6096880703de07ac17a884516fe123c425412d83de07ac09690e1107504b6330812d10711986330925905af0e0441e827705ae07bc26e826d1092197c78e8beb0de23c6a32fc84905ae133c26e865f05761bc42bf86e08de315dc42746e183de07b47628f790466066472b465f83de13740f68fad1eea2fac32f466185ae0e0441e84e103de07b4425812d107209dc17d8fad1eea3c3c85c865f846a3eaa096c1ef025a19761a582d08b270cc40f785931072172e09b82d08b270e0419b883c85af0b5c41c884f0bda212c1c0883d03de133c26e81eb16fe20ec13b826d109215fc2bb8fab057a3c6a16bc5e703de0d2c09b82d6898707bc75e82b11d350fae34792a2870307bc0f683808657429442343198d32467a140c65f0cc219720bdc67b0ce60d14950832a82ef05ec3268319048e1bec392415f88ce117480d41578b9e0f0428784f500760dd402c81e5054e0b7442c86f30de240ec3a586c10e7e1c34370844115ea02041c585cb0502164c1f580c702be055c0bb84c2864f0cac19387b58ac62ffa1bfc18106fe0cb238cc1d90b1e1c6228ec51d22391e6628684ed0a5d1d8e02287628edb183c291476b808a03e43b1cd4b071914d600e864f0ca214d238cc69d17ed1c4e27a838c8ddf075c8a346598d961962352c6a12405196639883628c731a842a186388c0b364c84945db879a3e5a2c0c6a30d4209ca26fc5470ba9136e30982f289ab0d1c2ee44cd81724672219c1a30bb510c68228bac8833071c21443838f7a17ca1c0c34711550dfe33885dc86fb1a9490343678ec61ca41f48419222504860fa90fa803b210400e40c988ca18f2031c433087a00be06884288057151c31e401d803a032409084cd09b61604064801d0b8a0482012c69d0b6d007606484af00c609d4017802500560074465848709121214469881b116e166443b860b11960df41bf88d70d220d9c467854107ca10ac218807911821fe406381d7215d0d9e46588d70d2209d42cc887706aa210c4638645025e1e5c86e87d30bce15dc32a412186fa0dfc1c1836702420e0420484d51cf50d9e1bf838306ce1db42038e8d08da3a1226ac46d1cf10e061be837f07020e0c3f4412188161014090436786fa0dfc1c1900908da400a090c37f07020e0c740846d1d0d03260909299253a03240178025005600741b3881a86e7163c65a43679196125446940c98242018c1bf8fd90d020e041c1847d038e10a406483550c0a4a7494c8367105a20cc412881f11b21a5c1f488370c8a469c3cc8595253e202a1b3c37f070611f40df8fd90cf6032494c827509be13341be8367092a23ec1b9860310ca11a413b819d0656223a1b9c1b7037e462409b834b21ba1fcc2f3857b0f690d9e1bf8fd90d020e041c1847d038e10a494c88f711de238438983e90f121d7c8ac929f1099048626f84cd09b61354090836711ce239445d84950ed6067486e90a70c050d9e47280630242137c26684db06fa13541c1837306ce17fc23481330ed618f4249854711710d9e3f9827506fa0e0c43083670bce0674234436791c623a41b38b7b0b320bdc43c437391d20cc426f84cd09b613541b9876b03a6231447184018af646521b9c37d07060dcc38c886086e709d42cc887904ee0d1c44542e382660b420d2c2411e61048647488e5024221d443081a502f30cfc852412191ca137c26684db09aa0dca031c4df099a136c26a806305c60484472817906e7239c24a88630ed505e647288e909be133426d837d09aa0e0c43a886102f211a40c8812f0ed63cec3f986a306e105e643a886111d2179c0bc8367034b49dc3f9417988ca179c43a886111c6076c92c8aad0fe621e419f8372824305e446b806302f210040d28155025e21a486e88d30bfe048442f4401805e0094015801d1196122440d41a583b604bc46588c721ba068434886450bce060432c888922ce1f4a0bcc063080221a443e848902f2218c419417980c6100443a8121101a21c409781db24b206843f98181066a214a090c87509be00bc090829924ee1fcc19f8837025e1bba090c12102f20b0c23281a490fb23dc47d88750686219243ac1370bfe4372434c48f090e20b4431c12f10b7076c0d08811837e05b23b6c37f0702))) (q (q (ReplayFast.packedGroup 6 0x347461243b9896612d41dc480182ba437a3ffc2a7054632721dcc51507711ff62368785244646fa3fdc5ff0c751c9627c82bb0e491fde17c8ac88feb13e415187248fe3128463247ef896612d492e47ed878612cc25a8d33079e1c3c5dd47d189d635123e3c04521dd1ede29c84e28f0b11b483d46c598c6325c63f8c7917ce322c3e3846d0d890ec625984b50a2a0ec2386c5cd0b9e1c3464543b187ae0ec2392cda7225a16b2386cdb518d51c162d684f9225a369a370c15b02ba2ed2330c043244117f69388b0d13920c1c54145f78476325a2e5c0ef1a091616360884a8aff016402d87848afb005469142e380b60b8a270c5cd0b9e34fc6da8ce289bb031c8ab417b82f6428417886710cc1033e8ae82c7019d133e74982331f3d110e2fe85f709c510c619489f7090e27ca194c4890fa10b8e236815b01f2126c3bb86a90ece489a16bc0d501b220f213bc4312399008e0118803004609dc16b886e85c3086406287050e660b8216bc023055a0b5c0ea834b11610b5e01182ad05ae0d2444942d7804604b406282ad04320d2c45882d70d8e1b2c84c873105c3093c331923085af04b48a280b911a9039e321832e804700b4011802900360b5c170826d0b8e0b8c40e80e711910b8e156833105c6229419483638af62d72171c2ad066204b43498c2b214a110a170c2e104ee219c26784dd0afa04b412582ad204609cc1a2885e85c309dc156812d05c2172c1a582e285c30ab41a4834710ad0b5e1568331025a1fdc16b87ff0b2242cc3fd42d7855a0cc43fe90a504da1fc213bc2e104ee07bc0f582d704da0d8c26184e10e1a0c1441890e11101138616d82fb0f6d130e2a1863c86c70c1c17c83030e490b5e1b184cf09ba408c2c2827705ae39a21b1c2e104da0d8c22182ad066237243704443817223221b1c2e104da1fc41b181d90ff90d8e3f882ad06620d8c39987911006450c3fe443b9c3e39a41588e4e85c3138413b81ef09863eb47968443055e0b8421d44c389c207bc2bf82e109860acc1638f0e8aff133c26e857f0fd9110e0f684428fdb138416bc2d710351fae1638ebc8f6f220417b88ac89c3133c26e857f204607bc0f684e1057a0a9c70e85b59dfa08ec78d44e184ee13842da82330ba708ec7ac45b584ee07bc72c8277054a0a8c75482e11c5d13860f781ed1ef60a8c78642e183320ab216bc27705ae0ab40f7823305620b1c727819909850b5e0f781ed1eea3bfc1588f8684ef09dc17082d709c21ff4400849108561fd2270c2ad04ee0b5c136833109c2429413682e1115a10ac248889489c3229409680c5055a0cc447a88c90d3244da16bc27704da0ab4198812d05ae150c27085b5114a21ec46481d505ee02e41b19111228916d600d812d005a008c01481d701ce207405c91450d961e3c8a188b081cf075c09680c5055a0cc40f5910d0e661b343db80e689c30ab4198886484ef0a7c27084cf0c0610f413b854705ae13741568beb066204b423085d30b6a1ff447888f9119216442ba91dd10a622922dac2ad033e0cc485287eb0ffe16d440147eb805213743f588cd0806360a3f5c12d018a07ac85887b780f208522e9c12d03d6085403c85d305f221fc3f6885d10f5174e09687eb105e2174414443b83de3aa476382a31da10b8621d85d305c2075c096869b22c510ee40185d305c20ab4198843b214a16d63f787f088770b840eb85d30d3604b42bb9147018a16442da87b70d9a039c03c80b7154a35442d584cf09ba07ac0f6857f087608548ff83bb07ba058c8d08c7490bb03148584857825a1644156833110de215c42e857523b90b8617085d310a70ab409688f9068e214a3f7c2ad025a0d1c3f745d385c209b42e942e1855a0cc417088658ffa42943f842e190ca22c417088f890cb0ab4198812d10ca229446d869318561bf4395872d21321e746af88eb047645ca432c2ad066242944324869891241ea432c1d7055a0cc4096889d1142450c8ca87890f1e42643658d5f047646722e9c7ff025a237c47882ad11fa21944548347112208646af87050f22174a432c8f105c30b841564861877a3a0a42fc12d03da233444888fd0af602e410c8e4a8fdf16e43f748538b722232411c073104521460ed90bf0341213e0658bbc909b0004005811c8a671a3c2ba91728a6314cc25c8530909700dc90a48498a32485a423d04b186d21161078260803b00749364843803a497a420c01d1a8d20fe00e893e8c1b0074306412b803a04aa316c01d0c5920f600e9134907700748664597803a165a41cc01d206520de00e90308b0f00742c34031803a00c2271c01d09c50d9e2c785750d1e19141b387dd0ca91ab63568268906b007482c856324bd1c360f781eb0e1a21ca419c6111fa60b3c31d482d846a090471848259c3208ec77b41e981ee173c0f4481f9ebe08cc71d481b83da48022a0c541101b18441cf42718d1e09c21f5c33b07d500962c88024901701d49214807880e49523fcc4ed197d1fce276805e8e130764384428982920a223f4c3d124fd035e00e824b025a035a070c1d701c11aae02386aa8e9702e42bc90408ddf1a6c3774277813209da392c8ad05ae21ca386d0e110291bce3c490f88b9704b41258272855b0ab40f6926b158203bc811443384de2332195c6470d264a44219913c855b172c15681ef03da) (ReplayFast.packedGroup 6 0x43c00481cb096606f4203840507d22cec553809516ee03848d989fa81c312cc5b98009154e19dc34181d30bfe18dc352852506e62dd204ac4b316e6008403c8697092a03844fd809512d5043e0b5810e82e312cc25a817116d505ae01084b507be1542087c10f0042002433b84b30d0612d40b583bb0e1e34cc0e28317092218ec13441c582d60eec08781cb0cee12cc0de86830c7646cc4fe416b8cee043c34184b302d6071437a439d8012206a194ca95090e2a4a0e2c10f1a9a07143158cfa838b043c00481cb0cee06f4341863b203205b20b5c021013205ac087867709661a0c25a81c516d627d42478ff516e107160b5810f1a9a138401080090cee1a0c25a83e307b2000c31b8d3309d2189c47981c5170a152c1f783fd1a7107161bb85f10f7a1f0c36f877d073a12620b5c10f004219dc341816b07c618da0b5c02107c605aa0b8c4b3096a10c20b5c10f1a9a138400484b3096a000c27486270be21efc3aa87f102d605c419489f682e3043c6a680030c4e0084259817101e225c20b8c02100f24a5a0b5c10f1a9a13a431384e1001217c43df87550fe216ac01084b5012a10e2087c10f039606f4232816c821f118467d80090966043c4fe8465077630fc0b58003094218bc3308c7882d70f8c010410f8bfe118422b8d3f0042002433b84b30d0612d450382690c7e32ec699846d13362aa424983e30ffd00860b58683088a19dc087863b039606f40b88021001212cc0b186e113fa33bc0e28d4d08c6317c53c87ec838b1114010800919de13dc8d18625001615fc02d91c900062f4c1e984631889043e22b8445004200e400486e108ca118467780091a7e043c61f86bf0dae1d92087d1b525062f4a010c021184a11940108c2517521b842228009193a1c34315846323de31e2010cba90dc20454010810f08ae36d44298c9c821f2ea42228163004207140018c79006e045437080091916200c07c90ed07621b4c25d810f082900865d480370dc211140b1800908aa322c3b286d30daa1aa43b386bd0ef246d401084611939127e38691e4838b002463c84eb079a43b464584571b6a327424f8c6a82d72ea4004885f0bce05ac0e28cef177507165d4800908c611545d18bcd0086173407c81c5089611b45e083d310ad071600487710db641820b5c1cb0cee12cc0de8683077607145dd846302d61bd64fe86f50c6d07161c281c490bf2f6c2308bbb10be07161de81c490bf1ff45d4485780061284902485398d6309463c815b093d20c601c922090371ffc4cb480f95f612244e347ff801212cc549848915291fbe54a848704d11bd625a8cb68dc312d41dd83cf196e000a222c1cb0cee12cc0de8683176a111408a81690dc20eec4fe83c50c7e1fbc68046e1888a2ed463786e10de91ff60048cee8deb00e400486f519f61ff435f86d708aa347468347fd807201fc57a8c048fdb0f7400146f5801213e48768d0708ae36d468b849f19b911162228c348c4b00e45a94445839606f40b88c6f00121194231844519f612a61dd8cee893f13d441844458cee12cc341863b13f90ec600491b50d761afc35486d70f0a1d941d88c4487371b0c4254317801212cc25a8aa307362aa20e2c3bb038a000c3f78bc1079634ca07ec03901fa466a0e2c3bb07921fb207ed09f00fd03ee02480eb195901fe01c880e80432e542e684a9088a043c02d849f08960e9424d807f0c4a03ec07e80c703ae0712004c0210012345c18b8cf5058631ba2fbc6f507190c5e010831718dd14061318226862f00840048d17058e067461a400980420c5c66e829f03961a0c2ef85f7001207d41799027052e206c637831b19861ff428082351a251ff633b86830c7e06ca2fbc02109660c5c66e8bd91a0e119461a84b508c233ec0228c6f0bee32ec68083bd23361ce43548785042232922fbc4f9176a1b841e5876a862f0c5c157802118dd13ee1e187fc8773245c489848712350c5e0108c35004231bc15884650042345a087cc8b08da1112010c3170bee008464e82b9021d008618b85f700420af465e8b6d08c6353427c8047077a0e343a086c3250608345ed43178042002427e8457053e072c25981bd096a11940b6831721c6084427d8c4f184a31145d182a308da058c1e283b9185d13ee010800908ca0c5c10881bd039605b427e8457053e12cc15d82a5191611145d48c6b0dc211b41e283b98366151c4ed4317984e0aec6314021853e072c34181f505e613ec2fb8457062e0aec15181fb189e30bc2ef829908c2008461f83b909f2011c62283bd17aa1e1218bc683039607d417984fb0bee115c14f8c8b184a05741528c6b0bbe0a64010846118f20c5c27e83b9036631fc30f885e862f13ec61285f7053e1a0c0e581f505e60a94635846118f201140de816d0cee000c31f84a10c5e26a418b8b5504da47cc64b45f78bee327415f8c248bef0aec15e8c5e89f71a0c0e581f505e611943ff885310ae11943ff8c6b193a0ae4639829f22d60c6c6338107053213640cc8be709f617da42fc3bd0f0a491424f4857853e0af415a8cf11a5a45ac18d8cd9046a47d46c6485388ca045405d8853057a0ad460f81991a59214e08a80bb03362f9a418c2b321d120be1e68cee903b03e416391c89037206c40e8c35056a30e240ec2bb058233d240dcc6f184a0adc63948039916)) (q (ReplayFast.packedGroup 6 0x22ee4e388bb13a123fe3e687928c1b2cb43068b328a5313ac29448cf808a38020a5c14b119d18362438b2e8a6b183429a48fd86b605aa476c8ed1b8523ee7ce82311ff123b64768dd291f33df478f82351f95207e40f8efa82170414085846891ef011c94548f5846a090472448f38682443a478c8f11b6608e46dc48f1846a08fc6e548ef859606ca11bcac124d208dc11e8f0a8a532ae429448ed846237a2475cf8504623f2a474c4891659239e41b8031020a05b2472c5630451238e6ca8db70482376a470c23d1ccd237e11f82411cb523761208fd0834b0694659487b9c5608ec7844431844e21ec21848db9fd637a41e68ff891b347fc46c823b1e01236670f82351c7d235e59790a515f10c7e19088d706b6128446b831f01c1235e114822709a24272376cd2f0dda2162447c88f13c226ac17f89c691ab0a441a6488f99fa0bf41848ad4902706ac4d94661a43e19848c889c88cc319844094889911e2222469c027044d233e228847c919b262c8cb8a5c919746bc59748c989ea13e481a8f588c9f0cbc3278892918f13f41f78602918b02a421446518d0219d431d401d8c9e194400e48c194e241a2094c129006121e643c8430917712144e643218ac60c8245cc10906e522de0538347044d0ed6286850b1ecd0bc617883b490f7007c43d48b5802a02f2190c321045122c654585ed164522be943905e8007000c1db48ad83960f4a178c67b063a0bc2454cf2d1e1e0acc74d487f9e5621fc76747f795161fdc4e848a5a2be186427147378e6e2c8a450c94905fe2552430c8611cf20f0c73e48618792218244ec89d1e720f0c79f489d87920ef47a3485790ae2caa43bcac910ee2c8a44cc1d312152256274862904ed224e32884e29123058c0ae8dae911f29cc0ae8d8e911329cc6ca46618cc22222446d18f1dd5222e7068e15080a3842444c3011589186e2bd918a8c2f186c30b84e2910f092c096835f043e0c7c41b816a8773156c1dc48859bfa374411a8dc09107136414e45618ac206f2440c4610c7921fe1578faa90fb0f3c1e18d9a90f7009c0a94835862e063c0c2883490f30c7c0b5480f901e2bf243bc30113a111e6039847890bf217c317862b1ff521d60ed81a090e728a417e898e90e301043fe486f90de3fa41e18fe490df0ef41e48fee90cf359466a8df3077e37da2edcdcd10ce176c6e74867877e0f046e8486582b6376a42fcfcd0c4e3f22141c62909d20a0a193c0a7064e089a42bcacf0602275a3b1c195031605aa1cdc15b224a1d8c3a0800b0735214e15d91c890930144656483582a605aa411c1db0e39206e7e682c71d9117c659f86270be21cea401c50323d11ffe21484388ffb13ac64847fb80b214346ba47f1857e3cda3f7ca37130a0c2452340a5814a02f22a1c5430d42431c44f81cb04151fb641f816a8fc3041c01847c38f8638b42738e2a8f8713b42798e8e817702ec42147c1906e41ba3dfc94512be0bfc4a7473785f62b22386d29304d103a6575914d01d11bd658982fd15b9144e26d82f30a261522370c4f717391b6e57e82ff15a51b4e2c3847c8d8b17348dc46a5a48a1262344c77b0931043e421810e86e70dcc14c46838d061a2474282331f311a2611a82411c8914d61ad853503790ca6194849109162aa2341ce251e9208ec7824677890a2a1a2f8c7550a6111e623c8ab482cf05940b385f103060732330c2fd06122b6a31bc35d028a05aa095c35f028e076c095871d02d2023c41f417b850e0d140bd462586361f822f8c023014a20f206bc0d704c1178612985648bb31074871457f80b60f1c0ac80370105155627a90f08aa302bc0b5454b8bfe130a28dc1df03020d1c0d044e1966a2cc42bd8b46896b184431f44b38966058c0ad8e9a896736dc0ae8da28007000c41144a18006212224fc0031069111600185548863000c87344178006478220ac0030f8104ae001812a814b000c05243ef800617621e9c0031e9d0ed6001923a8763000c832439d800628021b9c0030bc10c5e001918083f7000c8c2410b8006042a0e6c00320f9072e001851a838b000c82c4105800604120dec0030d1105ae00181cc821f183431d40e18006208c1da40bb8006157c41a409589d60e32010c5df187500261c28ab08007043c33b868301c20ef404a846d0006002422b863b08b200841f181cb096606f40b8400980420f8c05d8c4f0cee1a0c232863b001212cc4fe81330fdd02ee01083e3039612cc0de8115017605ac0b8c16d13f905ae2ff8cf7073902ee0878385022a11a2001c0e1012a043c1de8003017605ac22c81fb09461cec3aa817082d702ec08780e1012a11b41de8385033605ac23440bb81c2025423681c503f602ec22c8c0e838b043c07083bd012a11b40b580030012071464e8627093d071608780e1077a1ff20b5c45702d6322a0b8c10f008a13ac25080210012416c2d58529091e43ba070c10f01c2000c1e4817102d631fa0b8cbc7004105ae3fe810e81c312d401083e30aa1025608783bd01c202540b5810f077a00246778c8482d7043c1c28399077a008400488b50e6e3754677820d0d890386004867709661a0c25a8aa1166e1fec010809902e1025608783bd0966105c04a80e1245605ac0e581bd236505ae00484b3152d038608783bd082e025400484b3152e19dc34187fa812b) (ReplayFast.packedGroup 6 0x12841db496b92d62612464cb4916020bfc56b40cf819e3f147ac82af1de905ce464817294cf299c22641eb83d601d40184b71848636e25aac1f50436413485f83d295e703c48974acf85824722555caab04d11dd63028c7507821a0a38cc2bf0ee906960d28cae8e1f1c645a846198e1e328430c90c2958f05ac30283c70d05220e18d88831cdd29ce2738f5509de3d5a273c4ed09d2139c7ac46778cee2a0243dc2431c5505ae720816b10f523d61e783c31b7905ae47a8e40815f05ac08480ae928b25141e783c51fdd22663848898943b1c2450e81cf12a929b611a8e4c943b1c2444c89d0939708d47c449859be637bc2048d9888a3009c2288984935f0654052489983ae22624c4c34122790dce4c4837292ff013c5b84939935e272a40dd0bb165e02d2105c81b04d1072e0e5820a90e70be456748458c5e2d52346c68d0ca91d6e5368a8a8cb7104432d875b0fb5206e49d848712711f865418dc915310ec61d8883c8a771b040058082856714ec15946f590361bd2191d17f058502be05783228a6b0f6453943af8c320eba111c6932465034e06982228867036c42241ef83de1f821a9c43300450b7e1a982de85671a8429a41e9856607a240dc309158d0cde4398a3e826b0cf419b834315e5049e09a8127006107fe0ff82728fe307fc32942c592fe09a2161c2c30573287415c87f11d390ae615c82b71d510b0e40d82c31e5a0b1474d40918122022c0184aaf813244ba536c1d71265295e1eb8428943b0aec15a82bd1db925fe5ba830912fd26760848294875f0ebc23d436b955e2a24536899d06d628720c7c18f08791ffe1e88b3c831f0f443ff4185831e06140e6498986b60a5245ec06b07b222f23ebc7d70922124c4f7428d851a025a03ec03900f923364668a571312263a52bc8cd232e295a555c4871555106e20d8082972f199c3c14989890e12544c44b95807601146d148418742417c90441918212105a0c3c191030e05aa02ac0551081178e2f1918296fb2a2c5378a1f133e0dac5594b7b828e11fc5bcc6730cf61a041ff4b77a09621625baca19147e0c1c4c14b71831a029236dc6db16852146097885096af092c6754ae78e6e09a454582ff14dd2b6e5b1848b16ad2b4649d8ac392aa0c144bb40e1884a038255fc0c522c11cde39b82f7060a2b9a534cad115f20bfc5994551815615424d5c301157d23c64788d9f07923662478c3cb079e39f2476ca691356271c17c8ac28fbf1a4c3ef48c591e223b2051c0a31189211e423844093c32e5c57e49b192be0c24486499b936227844cd89d093c30c1c1818b22936309a45458309133d266e1828a0c91f3275c1838b2a91c33dfc7e848bb91c22b6c47c480f935627844cd8493090a0bdc4d8448d901e22ec249848c96db280c507848714292dae2e38214938b27144eb833b13752d765868b09092a27225a9c343067a2c3a5a3cddd058e36a214bc475052d2cee7c68e64966f169c21c4b35879e37b223cc4790851127e0f6849e96630dbc19081bc965f06e486c4b2d8bb608d44334b139e0e38a411d8f528447088c1304aeb8b4e2baa45ac3b7003e22d2575c0db04c122d613788b5076d27161a0833313892b7630b82ee8ba738bc2e98f0c95b708e411f8efe932f03bc42448eb93da15dc4f845638abe158c0e248e191d63caa46fc8df132e23847954ad59a2a2c2a12ec36f06da0c842b7909b04ba06f417588788d131cf4313868891bf265c46f91f695a72e342478b7c8837334408d4139a332425420d4129827204a2560c0a704ae442255cc579220242b255ac7310f3e2ac24cdc4850926266a558c5770b65206e40d8f1e954f042414d49979cb63c7c1208fca914b22941dd8996954b08f47474aa396f23fe2550ce7d1e7e09048054a978092083406b42379c3608da4eac9cd090e27520d0c1bf034126a631e845b24c123f60c9818902d5042608489a8911b32c415d87e291173b3479482af1f511f8e445888d0812102c76f444592762414244893887fb11145f542978ac20ff2086d15b0bbe043408488fd052d1b3e3f186cf233115862ae856095270c248394a499492122452548a5914a2cba538c04714e12a1e333913c94e710749098ca086470c8c679829c932f22944cb89ea919f01044674a71807e010c70641a1836e06821cdc3cb073517c61e485f094530f14941436b83a20daa008c3c30021210615688409173072445c48458b4e2112503c14521b50f6e1ed925694030f7c40140978126023404b80230061072e0fa81ca914f0de4453436b8b220daa008c4e900210dfe1a3837e86570cd419549fb8a5a34bc2868f6685870b041618ed0876302ac05783b093e7293c3488b2a93b7276c57c49e791622c923b0c9cf1376260c3b089ca9027267c50689c11026283a43bc30905fe26e22e8c5d110ed1fde3fb89e193c2267c17b89b293c30bf41818a6e935729a417b83031355276e2488b0c935304340b541ab94be289c52e8a1f035628ba318c68d0bda18c2246c9d1091a2c5a4cbc48d16ad26162c3847e92e3074c4e4496b92d636742028da092d7102c2038dfa91d31a4486048a5914a121424989e6914b23a44ec43ff914a06f2058c0b107fd25166f383c31bc1072e10d81ca800712840014901a27e240249fc46503f124066388bf904663312337c0cd0cdd))))) (q (q (q (ReplayFast.packedGroup 6 0xe6403c851908a611b435886bb15e91f563ea8e8904823d32401c5bd08791f560cf8ff3047e3d323dbc3ff22e1070e373879b0dd2010c16385cd19022d2a014c029187d07060e081c287ff021c1ff47878076309239fc08712fd114600c845082cf021c0b342e3878a0b8a34bc04d184d044e0a081128ca3084c5ec44798d0211e22d0c385119d0c4e44c8a1c81a7168406942df86260b7a2f2c359166111065bb84408b8704bc7e9453f8a7e1eda2b3cc6504e5155e15a8be88a07140c34b869915f9140e5a1869f15fd0aa686391f10acd02f616a8d190bc900060008ef51d52155c2e180011dea02f4772873f1de60aa46d880eb009208347688eb10a1a203c42242a98e7e19440008ef5055215e4281473f9d52194405e8ee50426083c6d88eb11da2058c07e4651817a3b941e583c91171140e75485c3017a3b940008ef509e20e2c5f487410e761b0c3aa86511de6140c42d8db08a07000477a8ea9047e3b7411a8ebb00f2140a328c5c30426083c6d88eb1236a3b42281cc650a05170e05e8ee5008e3aa2281d1d10ca23b42000c0010b0502f675485c31dea140c05e8e17000208cc6708eba8b8702f42e18e168ab318bc0b187d4817b3aa40778849208e02f475d42a980f23bcc0008ed102de18f43178163142100062e28ef51d52155c2ac800117b23bcc6d88ea91da23b941e682670b8a3bd41548ebb0aca4744776840517d20b0c328c2a30636307a2acc5591c2e171477a85c384823aa22acc2a91d7609bc42442a99d52171405ec2351de90006000806b1dd215645008ea91dea155c000826f0af9000632880011dd215645008ef5009a09bc75485bd0aae028e05e80a30869000613785c31c2e01243288001234a0aa47728bbb03b63f4a2e1c6511d5200041548ee51402090477a42a984263bcc1e48ea904263bcc2d588f7110d000600082a91dc9000675488031dea00042abc2411c2d0006137857d23d2131c02682131de63aa427685ab0f0e155c6308ee90a16115477783c308da34bc3d087a90d521bac1d480010e7d155e62e8509828e09bc4d742a984263bcc75484ed070a156477483c90aae3aa4035826f0046142470b82411dea170c15445099d52011c1098ef300d609bc2d58c5d0092469439f86e50eaa14b428483b7028e26ba39fc793033e0b0a2accea91dca084c77984ed0b560efc39f9192858b02a40118049064620dc3b142a998ba101c77682a90ab2107439082c4917336c41098ef2910f083475846518ca20f7c77246519d520eec328873f8f4e1cfc8e1465184263bcc768862f238a194242dc20d1da2014c758480f8816101470b924f1dd919461ec8ee88c9f0124927464b8546307a2c0d0a515210c8e8d2806500ce1d8a043d1d50b8e0d6c1ae8087020e04dc14a408784de119462f835b06ba16040cc8323010d1606232819905a50cce407848c8567192c13e90fc844b2acc137893a8123076c579802310ea463404890be821b04d40868a91066629fa086c33b068229da05dc1db025e05b4097816f021a318c09781c70176076c556818115e6084444b8651044a0cbc130858111710896047812f0176225c32783470ca2318c0e381db15e6008c41b8887044a0acc139464f95e6216c6079182821b02ec097834905b102ee631812f03b62bcc011816f0176461c0248cad003a486205dc12f03b605b455681c7021a318c0c08af3004614dc27e835b0176193a631c12f02de023c0ed812f02da2ab431e90c7038e318c633839f0c1e2bcc0118837044a210a633c12f02de023c09781db02da05bc556863d218e071c6318c6710b6146c579888704e5319e5798c0e98c7060490c8c6298cb094c10a4c63821a0cba62fc6850c72362262dc5c70ac6127c2118257241d070e0df81c310f1313e8818d02988b0b0c1344799a1921e6261fc4e31076034a2a9c6a30aa52de60e3897f014a012488f447b96f211ea61dc1b9038e05b261cc95f12b6121c4ae40d7804e005c10f80d684ef11b413b4c35879633ba617c4f7007232fa613c06b07aa026a612c3cb2369307e6128e59183e067c7d84c1f9e3a08fc60f4c259e3a090460fd0471f89303e0248cac980f18bc1344b7582b60f2c3e343ff830606340e640e18326038447e42c587fe1282091c2c516ea0c14181898e8227048c089420384060982602c20104e5096612c821488f3071c23c4bf7809605b25f3d2890c5e18ac7ab4be183ae40ba5edcd5712d60f141e58fff081239e230cc619253515162a283e487d30fa48854bd9841e2daa5e9c68f0aea466246ecf2111ba3972177d06305de177c2714a999c0a385411a8e00919f29c44674025a37a00924b8c025220e44320e8c971161207444f5497183b225c2535cb0913d60c0c54c47119ade1c4460342fd85fa0c0c5354bcd8b8a36225dac06501b92b561e58ad4883700dc20d4ad5877a37d247acad50af62ed2229c8f508a63702040c08121ae2eb25d4cba9133e07445454bc78ece11225e0c4ff072d2ef62c891fa9777478c1cb45199b82056c75244278a32109a5dac57916512ea60e981d913292e8e1378582973b05ac1e7860496d3115423d499d892a428a475d1f316d215dc5b3461b95e609bc30d8af304de23aa2c3c3c52025114e1e28f46821711a408587630b0e114a41ec83d02d9261618d899c8943) (q (ReplayFast.packedGroup 6 0x3c47e4417801e158220ac00f10f1000e007800287fb003c46343f5801e20d21f7c00f11590f4e00788228753003c2a1439d801e105a1afc00f08290d7600783ee86b7003c1e9434f801e1c7218bc00f062d073600781cc838b003c0e24105801e04120dec00f03790cd615e80008527073c8984007a4fa16641498335000e0d74108816e85270a4c19ac34f24b20cd2149c59905260d3c93e8af3004617ec1ae851706b6138c2af914b042242ea1aec34f24b249f43098af3073e07fa1adc00f0a2e224c0e2434f869e1a8c93e8613041e18fa1a7c0bb069e0d321acc0bb06990d3e0a2834f03c246ca1a7c4710b320b2c19ac61324fa2bcc31c81fe864b098c4c3431f84c6286a186c99905ee26b217ec2fd24dd0ade31f853d021d0a86007855111cd09e600781db0fd908be3eb88ca8377003c0dd421ba412417c87141f983f20f141de8dde83f33f941e58de083933a740428ed30436411c76d81f91c1601440e44085810a36ac10d90471db63a741208e0b0092072665682351d6901862878061008e07942788375104223dc1fa8be90e7215b411a86a920721b7c3d583a9186e21646af82fb04f204fc38189f8810b3a7401d90471db613c41178ed9079a090411a8eb50542181c39c87410e761aa481c86b70d861d540e48ed5010a3aac47b857118a201fc06290b5039e44ac0724085a08e3b6c129920905b63b240b1862f239e0c3404180850b5e030c89142a1a08e3b6c11a8eb5045e3b641e684f1080a15e476b85e10aca2d5c755422f87963b240b1820f01fa3aaa10dc0ef1c1607e68238edb04823a720e4d1cd204a123c5d641bb8c6618d41fe4171864a23920abc15702e23cdc1208ffc82e308f41218f5882af38bc749823f1ced047e15a82a1056e3a6204ec08902d101f60c78f548067167459b400f801e118c01991bb02ae003c0e481bb0d0a115423f817080b318a40004033845e084c00784ff02ae086c0e48685023e118422a839708fe00548e0803317322f7460d8c0b18020c7c03e403382ae003c27f8213072e005434281c908aa11fc8e08461023e086c019833500b2308464c8c7b19ca01f62e6850f078a07e202cc2130e0e003c08f815708c2115427f8397002a1a140e4847f238200cc19a821b00b2037c03e8c41078a1e145af923c80fb086c109800f02ae08bc383846108aa13fc1cb8033023e005434281c908fe470419a837b00b2407c06f81e502b603e403e86bb0d7e1af4353809d0dae1b9404f8ca90dc20aec6278cd6866b312c6438d531afa056c1e284f7058e0c8a019c00f00662f2218fc0f701f22fc48f58c0a845f1d1400741fd8dea24e44fb41f988da0e720abc00f07ba0f7c8d8411f88c6003a043c089011e00c2007c00f023e055c0fc80871821055e08f800f06ba2f3c18f811f001e0d64646411f823e0cd408f8c6d02ae09046874157823e0d741a7411f82ae0c7c08f81fd17f5047e0fc8087023d07f61ad835f03fa08bc2058d6f1ae608cc669422f8082086c286884483fb010410d850d1926102c422411f927e08bc08f82bd1835047e10d850d17f6047c49f822f03f2011c3c980870dc6306c5f8903905ba07f21fac4eb15790d76007807923610d661208d7e869f0c7c5d8433583f2021c5f9431f81e22f32169c053079218820abd1b1001f055c5fd821b06ba0d646368213174a003c90d878707961aec44786a920720f5c63d88590f0a0b74667400f85a6151c0ab8213174a31b40078c7117f60d6c1ac8163079626f44e3833513c50b4e109921a82af003c29d821b06b60d741ac8157127e306c5fc811f17e20ac45f982d305ba29920abc00f0a76090411e89011a4d003e29d8bfb04261c1c32880df001e2f8c5d2858304360164649840b0796445a007c70701be084c29d8bfb06b60d741af91f5001e09041198d0f19a635cc1138711004e220c3fa8cec801f35645fd821b0cf20d3c0dd835f127e306c5f9811f182e2e645f882bd185e41e411a82dd02ae1b8c1dd8bed1a9e12f46008743080a153400783f5063d14ee05b808703f10e7691291ca84730e7431f42318c522eb20cac195047e08c475c41959d4e08e474b410b8a76479a056c1950152423c05684d902150f1e07c8a66850b13ac1424081878e016c040457180b200ec1e687fb0af21eca29dc53b047e272a29dcf0304723cba172c2e50e0114666c88b711b850b8605c88a305c1142684282d883fb12f400581fc86ef142c1e1852e81ff03fc715407389e601ca07fc0ff08c6384a0f4c5e102d503fe02b87e91d060ddc27980570ad215c411f816b1ce6434c2b2830f0636094c72a8e39055e143c0f480ff1d22116c74540578faa1014204805709e6063c73e846308aa11847098e8b1d22114e0e186e087070b2c692418f8faa10140c78057033e08fc7f4432380861b848e4853b0dd1063e02b8235047e03bc0cf88491f1501ce3b3857b0705015e3ea84051e7e1f542048e2b00ae115423184611d4a37047ab8c8d1ea2375c1ef80f90b9a131c0378c611e8e11b422587670f7a31240cf8f3280df03b41ef832308aa014494d8619117a1094284818e80af118c3ea8ea500f21024715851908a63d1c2308f5708aa3d442e680f9191a00dc037846b0896015c3b8406f87a201445dd807300de1d8a229c45308aa3d42229c03701f2) (ReplayFast.packedGroup 6 0x35222d7c65f035115ae9238d54898b0fcc2d78cab04222ee2251cc9f0b5e2f421f8c3f1093612e492d8776889b117c03941a983522f7c1e3c46500e506a61e38c09058a2ff4022807308ae303492086af0e7a025460991f5183213c4892838d03522e6a04ac3c901290f1e1628bfd008a01cc1c78c1923ea115c6098c0d079213ac8799240858b118403941b1877e027e30384a280e7027c16280730362115460641b1813e0b142628bdf036212b422687710dd61b845f242c580e611541624323895e12ac0ad83c50ad616ba162c4c500e61d140d884ad058a0c8c6298d77006e056c1e382c7191d0c8e26281b10c421ddc3b3924906463132162c0730e8a06c431c8d77179619041ef8dd71aaa0b14263800f801e318231cc4c500e61d140d892490ed21d9c3bc87bd0c720f7c0768dd720ba13940aa863f18a62074647463f895e12ac313849c8c7306c42e684c500e61d145e88ba1072a0b1c5d34621895e12ac32845af896212bc91f44c588c601ca056c0a9014e18e2039c073208e02b46a4819f1a3608fc63b4421807601145d040ad815a01cc2d78421178a066c5d084c507760ef45df841d086913160d884af0956155439e877b093218ac5d9442183622cfc31f87390d520f04210819b098a311a2d7c1b1208e16bc01d83cb0c7e0e3c92592508b5f411c5eb838f008e2e9a210c19b18850fc625884af09560ef424d87770ef61aa439e8620815b01cc07680ad0776417416283c907e2084c6b543f181da059c82383f118b20e3c0238c2287e3411c022838f04263602162c0ed058a108421a40ad80e6066c2d7904718b202b462383f10e9e25b2056c07301da008c02480ac8b5f06c403980ed0046012482384af0956045402285550b5e1cf43bd849b02aa41741f18d81071e02b46b54073813e411c60c8bfd00e62f7c022838f1812315c5f7823517c918fe25784ab167e056c1e58d34871f0fc43a78d6c80e7027c5f2809f00e649320d4c3bd24ca300a039c047013e411c60c81b1071e492403982bd17e9027e04f81a9081618fa0d4c1a908aa19e2328c627079e12620d4c651013e06a41208c82835319e40d484ad095e12ac5b987e9095a12ac5a09261170a4a6c24b8a048cf331dc120809e8ca3027c204863f895a12ac5ad43f3896212bc6bc409fa08e0fcc6a481b1013e358431f8bd70c82360427f86508c8312bc25583c30c8118fe82383f31a92027c6b081b1096212bc25583c500b60e943a4877b0932126c313815b1b0247f462c409fa08e0fcc6a487e91ae206c404f8bd70ca213fc6c08c950cf21b8c3b3863e8cf300fc82381b10ff23442328d04707e6375c6a4409fa08e0fcc6a481a9013d18fe9248650813f411c04f83cf1b0213fc01a81b1095a421464a8c5908aa056c16383c71af5027e04f9047036212c425684af095618fc27284ff1b02189c24c87770ef61d0c3d28c5507f118fe823863f0ca311546bd463fa08e491c8428c5887e706a482381b109ea01042d783f31b0235c4328863f1ac1194682381b1095e12ac1de87130e7a1dec24c862b1a2118fe25884ad24ca10745eb83cb167106a60d483bb208e06c431f8d4907a20f746b08d81193e13a431386a90f420dda31fc1a9077606c425884af0c7e194433c83dd07be356c5e8805b074a1d2435783dd249211546bb46798ca20eec25884af1a62350c1f18bb9006a016c1d2874d0d862ee45148cf88cbf090463b465187a20f5c6a1463f8c7e0f440d881a90c4e0eec25884af095612643bb874314ea34dc653823b199118fe0d881a90c4e0eec25784ab0c7e34c424c87770ece492422a8d548c7f189c1dd84af095618fa0d4c1b1008216bc32880410776411c0d887130e721aa40d4840b1b0235841f183c117ad06a632f842d085606a232fc4b1095a2d32328c3bb036213d44039047096212b41eb865f1b0219446b5465f836201042d74651881610745a646418c4e18fe3528c9e8c733324050c0a11a6d188600683a48b5f12bc25585ae864713a464482c7079e056c19143f3880e22cc1f9461989ea1c4c32089a28c0f41dc64f45af87921a2438942e5877e327a0d8c2e5208e362a0d4c66d095a06a40d8866509562d6c4b9874b1705120e020848285cb0b9464d448389e2120a172c5af05c90f0625884af00b60f041d243f1880a0fc22d7c23f033e34aa172c2411839081617287ba815f423454d857b157501c60388205015d1696790840b1e5516765aa8b6a82ff18a43e687f881ab07548ed409190ea05fc048406583b62bcc01181c700ca035441e427995e6008c212806b04f116662cc83c915a916662cc83c5078637c22cccb35200115c655a865e828f051c0ed827917ee425a2b1c5770f051586618805b1c4d13ee7278e651cc6397c27d8e348abf2a6411d82411d2d080e1018272856322a41588001055e307a158c2b10fd501be279806e84071694101406f89de3cb2007c00f00dd08e60078238815b003c0564551801e316a162c00f05890616007818481c3003c0704543801e2de223dc00f08f50976007825c8943003c250453d801e261229dc00f135d02be00780ae8863003c21843b1801e0ec20c3c00f030d145e0078b7a8323003c0c8450f801e1d8a052c00f01490a5e007829689c7003c553449f801e127a25ec00f0ac50426007810888e3))) (q (q (ReplayFast.packedGroup 6 0x13fc00d810e870303c42cf85110cea1a045798381056e44e41178bdb111e360a1c0c1ed070223643ba816310310aa6133859c80d3099c2e3826f0afa0ea410a826f0b8a171c44f839f0c1e01a431e80230c9e0aa442140d58d32035206ec42b07b209bc5b590e301ba005c133821b08ee14ea06ec42b07a20f645b590e307ae439413782670436037423b850e875716f40de43a387460f2c1e48dfc8747402c1e78df2803f171c00f863d08c20e8a1d2c87d1d060f146cf43a38b8e007c1dd88f110c248441cf401f877609bc4fe85c704ce09b46d2801f074a23c41068653075617441d1849309220d0450a43ab9cba0f2473243a5803e067c2e3826f077615f48d2859904da36941339141067a1c3409b8b6b1082115c16c42df9b42364411f8d96803f007c133826f07761a5c2e384551082085200fc3bb13fa2da42e3826f077609b416f91390ce619ec1d2801f04ad0e9633d867304de0eec13682df2272171c1d2801504ad0e961dd89fd04de008c22a86d285bf27f40a591390046328c02688bf0da619cc340845d08b60b7c172c2e505b1053e4fe9139029e474a1d1cda50ba2250c249869f092230ac4c7439d8c1a2b6c242849116b10b7e386899305bd0e3e0ae8864866b059c3db4323807236b2172c2d506920e72171d183021907368d281898312064c0e642df86e60ac2038c2bb066901b60368070858b0f7410a4109815a0d7c01381b102110a4e062829284f33f6c7ea8ddb05c63b3a12bc21504ce072a0d8c255044d04b613780230b2d0386125812d107502b612b909a810b042c1cd81950109027e8db89d50912125458c4005800a0b7a04dc00510d9025600286b880e700143cb406780ce45c2034c26f014e15f4836886b16d500360c480e0800b01a4002804500e60f2c25784ab02b6126c3bd873d071a13c40069047192901ce006809f174d003604a809f001a00140348073095e12ac27c809b17a22ecc0ae85c70352187c02f877f0939026e00280690796056c04d4095800a02540ad809f02ba2eca04fc0ad0426027c00680ed036205546478095800a01a402284af09560f2469a8094814303b401181b107b2012405040ad801a027c0568211815214d2056c213013e00340028069008a03b40d8815501360f246b5838f208e3602006c00d042202b45df80690792084c6ad4211801a00140348c7d0136057467f40ad801a001403483cb02b6026c63e4069800a003404f807300d234c428290571bae0eec5df845b0ad5028641b8279086901a6034809f01422ee40768023036201240028115042631dc67c8d430fe61b8c3a180ad0f8102860348005013e01cc01b82111a86145463b82e519f20aec07790470aa2008c6a48cc923be1b8c1628743082e0282172c0730b8e06a2108c069079e0842162c00502b612bc25586e90efa126a108c073000a491c22b8d3c80d3027c0348072800b003404f8073000a0f1c61e8c4300d314141e89056800b001422b8072800b003404f84ad095e12ac1e38c4d1886084416281b102aa0b9462983c900d2126c0028bc70eed0b960068c4307b2145493283db1846311c9428047071e16fc62c42c5878e31342108ba1079601a40b18c3283630f6403591a4835313f428a8ce8813712bc2558d35238501a625784ab093612b425787770ef61d9c39e844709760e32006c09b001a01cc0d880691aee117c62940698362003404f806903363132034c069077a0b943a4877b036201cc25784ab08be06a424c41b180d2026c25884af09560ef40d88d0b02ba0fc2034c06900e6003469e83a300d2026c6a183c3193e027c3a38751015a41b204dc073074a026c2e081ba842303bc04f409b858a01a46a483bd013612bc255832317ae084465c83f30e921dec2268c59093605746884323858a0c8c04d43a581360b141f191f517ae0c8e226832318b1026e162800d01350b161098069001a01cc1628d3d07472ee422f832318790b1627882c5001a01cc1e38421071a1ce435483c108ae2f2a162c069077a0f145dc409ba08e35ea034c06900e6141482b809e80d30f7c039800d08ce116c626832317950036006809f095e12ac16287690e161de41f983a5075630f4655832307462ee424d8c9f009203b403481551a860f8c04d43ab858a1da4385809f00e614143a290571bae0eec25143a58ed21c2c006807308ce0fcc65583a3193e13146a143a3878a0f0c5dc82111a850b1600684b1095a12bc9208449088e002c26083ab0e921dec16283c3078e027c61e874518a50b1604f84af095612641e38c3d0e8a314c0d4c62f1865003625884ad095e0ef40068449088e00140d4400d896212bc3b486af0e161cf41d183a5097200320d4c00b09762f541d2409f8b5e027c2a48073013e15a416285e70cda19a4256866509562d6c5a08b870caa1f6c3cf81a917060f242d841a9895612b40d4826f017225ca04fc5af013e101a303c5c90379101e16281a9095a12ac5ad8b41080e102c6b8841d077a358204fc3c7058a06a425684ab16b6494c2058c591ac2494c25584ad095e2dcc1dd80730bce19a43328b8708ae417c930929b0caa027c5718b850f9228122d7c4b1095a12ac5b745498856160a162c2c50b5d06ee5f581bb1f29105e2e3807309fa0eec2a486350c66105c08745af8b5e35242c185af0b8a) (ReplayFast.packedGroup 6 0xcc41408b24854f2bcc4aa8a8b03b6062c0cf83930c6e2b9c5928343054d0a0605c857b025e22c414087dd0d9a038c03c816e854f04bc4588ac91516072430480b90af60a043ec87dd0fb61f2c366875d0df618c40718411049213b41cd428f81ba151213fc28f04fe174c15385b4872f1a7c4f941358662460c09a414381ba22d2032c065165d02760a1809c846313a411842398c1e08e21c9caf307250976129825c807b168401e420989ae0822191c3d507e106c605581b08383011c19141b5836a0702016c02d08a10e4e0dc854286bf07b41d84287850e0bb2116c22d05850d4e1b982e906bd0c9615382bf1d310a960008c1f054a0ac213fc43b051e09fc717422f950e47ea102c9f1040a27241a08205139242944f54205864a27ac4f8820513da09ac48785770b224a92102c26d1392171c4f5869f040a08bc4f785fd0cc248ac31183cb1cc21fc432989e513d226fc4c381f50c9a19ba117c5d5113e0bf2102c9eb1392422c3998791139227ac34f826f121e075425b412182422daa09ec15b0421013623b904704de01342e3826704da0d4c9158b5d045e2cf421583930cc20e5c5b189eb12c62d3c5258ad90d32164c2ca8609027a01e48a88204872f422c3959099072e236410b83c3092a25945a884dd14990f0e487898709ba27921cbd08b0e661b3434f80b7195a0e5c45d84950662243c6158986872f25945c98a4c86a711dc55781db025e3f4c1ce42d782d60f0c341404d84ce013416b847707a208ba16bc20d02de0f4422e8840809b171c2d5835304de0854026869700d60f541cb8bbb098e328416b814688ff181446c815907e511de00a888085bf0b7c28c8241047a37a2182ca93142a0c144d2447584220b047e5445b857e0af475343ff809206641ff810485a713ac169430d964e2a4c4d0830514210bee17d8a171a7609a217dca2514320bec51f42fda4de0bf41864209898e13441048adc84ff0a9c70e403b807609fc6dd80351c45059622d82130191019e0b2806688b7407c10985a1110200f65388e23007a3a7a229cddb047e067c6ec41bd837a431c24f863a889b411c46f4327a08e23620c6c4610895060e1ef91e90a0a118c109844a820b0ab40538183031a07bc018832704aa0412225c2d910be18f46224449a3e21db2223c6c50dc10b8e1718b3e884307247d082bb054a3c4220fcaa3083e2a947aa441f847e21ea16bc2d71875100e0ae885282cf2bcc0b3436b89ee0af431591b9185d0b8e3a086c30f0d0a6e01380d7053506de4d483e4831f063c77840d1808e2e52067c0450086339a031ce0d1d3e0904771401989a21324694401783b6425a00ac5c707ba10f413283dd086a10f400d80630a6e13fc1cb801500320edc017801718d211842b2826b15e647d43a291e9210a033c198850905c5033e201848d0c0a236434190a511220f144ee401980c60f7421e826b086a034457991f509fe47a484287450c220064230845508fe417c0db81a106620dac20380cf0a7a100c46c83f300e20afc7ac4403a146429447a40cf8562033c0b1861a86d72ea4057836b16fa46542c0401987ba13fc8fa874508aa17fc284908505aa0a7c06f8397003247a4930884120be220c30288d907e6056c30d811b103e1b5435e8d6287e7157c54c8ea704663ae214cc26b0879018e1ee84ff1a5214548298f95072e005c2018062852b0a542f1829886bf06f418e835e87e347a42638c6086f70b2466d428f857a192a10dd0e308ea086a0e1c3f307e103b6147914b0a7d0046416881e801f00440e18e1f08aa28040e18f2b01e201346568eff0a9e084c79483df041a3be428681e5235203b453982111e4e003c1bd80f90b9a3c8c368876f08da112a0e1c01101e22804026821108c211546eb80ed0dc213940e18e63081332b408cc19f1175004622a80b704262804108841f1bae141407681191e4e3cac79484090fd2004479141199402375c27282c704823f6c07c8118883f118420f80ed041a084c21082411e4d108631e8dd707be13bc1bd85cd04823ca45f38ef91666234428683c31e461fa483a8f25082615348a78a74883f084c50082111fb63f7c23080ed09d2114c79544099e563c942048e1e882f4724374800b0b0903b610880ed07760f741ef83d11fc237747eb805b10961aec3548ccb088d03b61088f2d083e3f8427690471fc610846ee84551fba03e420b8e6901da41740aa8acf033e3f32210c41f1fc201e410883cf02b605bc210844788aa3f72210c9d9208e3f8c796841f1fc213b410880f923920b0c210857913bd10864ec826f033e243405c8e68883f107c8238fe2883f1d14734841784823cb2108c417083e382474d819f0421107e74d8241082f411c7674211847e3b22028c0a900a21e8a007cdd7098e0f7c108800e845b0c6c1584193863608b405384d90362064c27140419b0a42e201dc0410076011c6c84407880e01c45a344079b6e25846d143f3934e0c244d543f193862bc21edc3df05890cde19b898123d90f2e35a920d045d0f1e00e90c6878315dc1dec3bd0682199c8fd43bd8aee26221d4c21316750e560da88108703189c02182c70dc248840ddc6e709821e6c1ca410f8732413a00dc26b021e03bc21a841f0846006a087c6750d0209bc0dd863b0b75006e2cf85110cea09bc1c091331782)) (q (ReplayFast.packedGroup 6 0x9bc135826503421ffc0fe80e90ba20cdc066869b04a207d416241a195e609bc4ff809f119a19245de8341029d05b6137861b133a23aa079c0f1005e05b43ff83d101e6099422a847d075e06fc1ad82c482db11dc579826f0371053e5b68b8115a500be00a80f101de099410a843508262bcc13780df0b06118423184550c7a407c420816d0bc200bc34085a3029d05b656386830c0a15840b5416180ae3572008c81f00222092076c45d042102c646f862f083d01de5458225177a287a02ac3151e55007615d82a31d89006e27683b31061006600c80ed0036171c0d4843904e610cc62b904e803300641ee801d0426006c2e381a9041e03cc077805500ee11940d0405588ca0152012c5a51c3d006600d84fd0032007415683e10b8e06a4012401d8036171c0d484fd07c200749338019004b05b44fe401d8036171c107801d0ca60cc407683e10bce1494012826501e603bc0b080b1132603a419b82cf12e2461c42b8299038502c60b08025085a03b42e3801b07c21494058820516ba390c24a870e81630f84109838b02c2009421680ef04ca0f748fa801b09fa23bc19880ed1b061194058872120aa0844852832f02b61d820b0c01b0b8e083c00e865323ea03b41f08213035217442328457214609e2012c5c7087213f400d801d01da06a42278273209e10cc29c86f6803b0cc4076801b0b8e0f8429281c7013e27fc00e8313222a1cc43cf81b30b6500761f0801b0b8e27fc076809f038e06f4198852504ca10b4466802512e2058400e41c780360f8491541bd866203b400d85c707c2149404f89ff185a1cc43cf85b3037348ac0d9c57913fd05b622b847a81db171c135843908ca03b40d9801b0b8e06a40b6814b089e0a7432e90f682db03b40d991f504d6008c27e81bd02da0b442fc829d0c5a34140dc823682db006c076826323ea09ac1f082130b8e2ebc1148237118a22ec05b816302d906f607681b304c647d413583e10426171c00d852504c20dbc218834b07fa27fc2c4819f08fe0ee4660881281db0d1c131826b004613f400d85c7087a10e40de81b9217a43dc0c080ec837b19f42cf862d0bbe097a0dcc2630aca085c13585c7087a10e41f0801b0352149452b81b9038e0dc43458673090223341dc904913fd06ce0d983dd037906ce13585c7087a13f400d85c7041e09ac01181ed0ca6098c8fa83e104260eec15b86f103660a7c0bd92070ce60bcc0d080b723a205b42598cef021505b60b688cd13fe30541ac8b6c856f13f400d820f04d6008c4778add06962eba0f6c2cd15ba1bc41678bae837b006c2e381a907c244e20a4c57524f1007650789f5140a129c505401b8b8e0f1c00e821323ea052400d81bd03320716302816311b1052629b86330c6a07b425e82b68037007429b82130a8e47d4077801b093e11fa00ec3e10a8e05241e3826b0a4a099420b82ef13ae20544c185b91376007400d81c485df07641fb82ef067a371a20bc9d314260fde1a090a4878f151c21e42999562191c3d7879d218905262a382990a8e0f840a48a0b10520cc429289d107ee099400d898b038a190c1e384bf13810fde50589d10d3a245c37e87310f3e2ac450742ef942600944c841bd81de08da0a4c53723ea18cc31a81491176237c56081bc829314dc10785470c6613f41fb851316fe0bbc0df8149097a452c2ff8d2487ef0f84505852524ee283c4e887f707ee15c448b43f78a6e0ab422184bd07c249dc4e88a0f04ca262c8be89c1003a460a1f8c0ef1b050f8610983cb88ca05ba166c2cd03650ec61d8891c878736ec11f8df2876325e424a897c832b06540e440cf819e3a7a1cdc5910d2a16da1c5d1f5016736dc22988e2812304bc04840ab815602cc2144377887a200c30343598b722702192c4f302b6105c8ef42f5892a2d12173c46111390616029815f8ba6090453640f9830a45c2029cf5900a6084c1588fe308aa118c80d800101f2100a029cf5902be403c02980eb05ce0cd400092751fc50b9e1e482e680a7084c749900f02be40741e4805301e2432431e80b912bd014e80783c91eb2011c0b9838b0e761d541068f7300a63f8a0afcf590132057c173c2132039057e0af900f008e05cc7f183bb07ee14341068f7282bf3f8c07883bb0d2e0f848649015203a0ac41bb87a10f521aa437587f3000208347b9878502bd0ac627991f881ff03fc74742a783b6170a152c6110d463f3a140c61120e109861b6827284330ac415282bd064905b648c891d121216e4481404182da026457e8041164604bc0ed8fd309162c5a0b6c16d20fe2a2a0b6c04116460a7c1408b08808301045578af3087901060348040827f45b456685328083218c5798955025e076c09f8b2516362c240b6816f1876051410c835915162c245928737008202e42bd8e6684330cc41a485f90c022bbc05c857b02ee085c10c8a3d01c20834130413f827e2c9458d8b090c8a2c94545886306622bcc4aa812f069a02e42bd80bb1646279c86880011cd21f6c15d906a827f218c1988af312aa0d245778b25027e281c00380791646293c58480b90af646ac36480e2827f218c592834915de04bc0ed8fd3162e0cc45798955159204fc30582d504ea2c6c5849087017215ec391872702ee1c54394821704320b9c17a8a3d03ea2bac588428195e6255430f82a710c6) (ReplayFast.packedGroup 6 0x71c28291e8807f028c133832104da0b3c08580a300be0b3c01f405f80be042403585c5022a02f41f941158266019a06fce1304823bc202fc10900d6171c2e2811500be05ac01f80bd84ce020202fc20d0b8a017c120823300860454084829f00ca16ac276814300a618a40bf80df0a1a3dbc05e8f5e8287045401f405f822a0424035820d0b8e01942e2805f1c72004401f8115053e38f405e862901be38da02fc5c50b8e01ac3e1806500be1b943aa85ab02861434317852a828717142e3806b0f86019402f86e90db2010c084829f0146019c0aa816b02862f0c72a4143822a0a7c16580bd0eca3a2a01fc0a305960a7c035820d0b8e01940338155023a17142d5803f0f86380c7038e130a1a0b74317830b0a561c6c3d2403f8b8a16ac120803f1d5e050c778411d8b8a010c0a38241032230a407b8f710806047416e84bb0d0d06462e285ab1ec6050c7e14147808617142d587c3239203dc7198e5502871434317811e821701942e385d5013a17240338c3b04de008c04482e7028e1282084c20d00ce051488e851d0d02042c14381090362434c21484348213083403390e10146042c165851d05b601ac2e385c50b5605ac00886830212139c376410b8b8a0834033911d0ce6438428e82db014601ac07880110d0604242208413086904262e385c5041a019c28e806b05ad03c60ed80a586360422051c06710c601ae137804900d616f482b80a30afa06a4263814280d7067c032826d0b8e01a4052826f066a1714035810b00ce076c0248fd30b8a09bc927839d0792015c47d807c80d7012405380f080cb01940cf806a82cb1c5c18c406b80ca09bc02485c5195a22ea032c067025e076c032806b1fa60c8a035c067011e171446c806500d6044c21a806703b609bc011883f04ce15946c18425069e0e72078c067025e09bc01187c080cb019c21a859b00ca03c421440f38b8a2362033c26f022603cc033917100d627f422c847c81e7044c1378267041a09b403c8165032203cc1988337128617445f086cb0e6244346d24191832209bc0b281cd0226099c65185c50e1a23641a48226832309bc0b281cd0226099c106826d1946171414f819111b208ac1138baf0459064614f80f313250596089826f04ce0834136807902ca02744fe8da50ca60cdc4a185d117c2124c24886cb142a1cc41b4416584de328c2e2906d11bd044e2e380c98192375c282863c81930594350826f100610d4011839f0c7a431c11c86132422032461d84290176076c0c884570226210c1fd808682cb01a4106816503a20c9c2e281c283a31714034826704da227c40688a50aca360c2ea83328103020416c41c798ea0f240b541c398ea05ac16980108257094c2b740a5805e10f404ec12b013a02941338a43148d029604e8267148902760e38503013a070c0a2812b04de07440ea81dd00f2023c81786cb0e6226dc19881db014a218a0eec1c3013a05143f241d195fe2bec2438afc838f04ac1378c38838727f4095c12b1a8204ac4f08503013a1fc43f7826f038626c40629175025609bc0e180b91361070e6d2812b825602743f39020825749cc04e40bf8ca6054409781db0dfd0276464809d07ee1b6a04ec1c7146e2bfc4478af30046010409781db0386027405f812b2251070e4478af303861efa0e3c88f15e61efc06280410387075c4648a69037f02e48bb41bd8a1614347b541b989a6081c66d41b39876051a0d4c023234a0e4c0a341a1851223548b7416d928619842e88397206d047e27688fe81df202c87140ed8842047c10882c105563c3a06fc4f7088d02be27b82b080ef2e5c47440378aca0c9a017c02f04d600dc5798077015e29ac135826f01be00dc57981d115062d4c47a9195160d037e1358b0e815f01dc0178037015e0c0c54f8077005e09ac01b8af307ee29aa057c02f15e6081203bc02f04d62bcc137807703a202bc1a888f5161e2c2c5cb90d4815f2c245b2835116c2428c117407780ee00bc1358b5280ef00bc13580370fc22a0c1a08a9e805f00dc137802f015e09ac5798ba900ee2adc55d8265254e288a03bc02f006e09bc0578265006e09ac5798ba904de037c03b8a8b151a28642c8856280ef0d048528076805f2e8c01780ed01de0fc4078cc57064d03b657980f101da0c0c19e90a5141d03b6579826b04de23d45928b2913ae074c3c1826f1652164407640f184d609bc0b6830303422c84078816d060609bc13581a116420d0c8598b1a834305b418183430af609ac13781d3223246543338563163905b61358af304de05b44e981a10b2209944c141a1868642cc4e7416d86862bcc13790a5141605b48598a0482db2bcc2c88265131503ce32989fc81e316441328a3c81db0994520403784de160c01b861b006e09bc851816d0926137c2704037806e03b40788137112100de13580ef03ba00dc0d080f2806f03bc0ee803703430d240c09188806f09ac579826f138a4294132803713a503ce579826f1416283c4e889c104ca45f44c540ed81da03bc19340ed84ca411c017856507e203bc0788af3040a04dc1088889096609041c7408185aa34644698882806f260c4eb85b9137500be07880df002a00bc5d183d108c203cc86481a11fbe376c7ea8fe309d209dc0408fdb006e03b20d0c02f1746005423080f301e2432431e842d15e6)))) (q (q (q (ReplayFast.packedGroup 6 0x4bc1fa42d789ea17ca169c691206d0b368238f1a8403014c6ff406d840201b212bc5c9075507ae1a591d68263112412b4125998e02640988125103608540f583e480cf019c79742a1859a09b415042cd800e048c17b812b84da0322017c3a11b8a04ac01785c516590b1623b83e480b3016410842c184ce48220e0cea505a63a52068c1e10132425a067c0d10382033a101c0570b0e37f2017c02f04050ade01783b0856300bc1bb40f9805e03e2156c02f15a109860178260855700bc45042a1805e2b0a019c02f006507fe01781fe853b00bc6024299805e0c4a143c02f1131082e017873e824f00bc10540238046049a142c02f0eb509e601185168253008c0944273805e15f2137c02f088909ae01783b884cb008c30b425f805e343212bc0231085093e0178708847300bc2ad4233805e250a117c02f1a4108ae01791ac8453008c41c4227805e09ca112c02f1231081e017892083fb00bc49841f9805e25020f6c02f12650776017893483a300bc49d41cd805e2412018c0230061072e017894c838f00bc48441b3805e247a0d4c02f125906460178922831b00bc4944187805e25a20c2c02f12cd05fe017891082db00bc4a94169805e24720b3c02f12ed0596017890c82bf00bc492414f805e25720a5c02f128d051e017895a828b00bc4b74143805e25d209dc02f12c504b6017893c824700bc4a4411d805e249a08ac02f1205044e017892a821700bc49b4109805e245a082c02f1225040e017890681e700bc48d40f1805e252a075c02f12f50366017890a819300bc4aa40bd805e254205ac02f12f1028e0178958811f00bc48a4023805e008a02ac3472052135200ec87f003a0152023c047208e0b7a023c0a31b72066c0e482c71bd6011c8d4808f228200dc05a40a3808e411c04f88c5011e251401790471bd236e44248ca71bbe378c2028704808f411c047805f1b7213b401783bb017a16ac2e485bd085603746f0850b008e14b43d486eb0b5a377c42488c4808f36e40238deb058e066c0e44047853e411c6f48db90146023c02f835d175e180c84885051bc6377c20280470ff902f61dd80b5a08e37a4047805f1b7213b4051819b039202d46f584611bbe23ac22b90a31bca12543b540b59b72023c1c0805e814701a42c188c524ee023c0178566811f02d41ee83d71b723764051808e816b02d400a8dde816b00646f58db90b8e411c6f48dd9070a00bc15e80a30e0a101421b841d1bc5028e6ef81f9113502860178438813f00dc043409d86ea4204241408f803237aa045c5d302be133a044c145007e1f9201bc0370112022a01bc03701160d8404e85c716922d14047908b025e076c3978011209a05a438a821515ae04ec0fa90ca811f2d2417a89e2811709b4137894f011e2c0457e8267011628da047c1d715f9022e57c80c5037d00de26184650bea17ec09686a10b8e17fc034826d04ce10d40648215113e431c12b816f241223b406c803708510226043834104de099c04490a512ba2afc522408986820d8446b4087805e10f2040c019042901ae11f823d1cfd019e2308463002a112a02fcfc900d6019c0e480811fd2017c2058e7300ae02a479982bb09e2112c0ae8c3508ae379c7fb80a110de43b2035c0811fd2019c03581c88103019c0c6406b8e4a3cca033c4651ff63ccc22c8ff70b9a019c6f3836b1f91019e7e48f3303063fa4033846502ce03ac7fd905d0776226a033d047083d0196027810480bf411c7fc403f807e0264008403f84da017c03383bb0b8a16ac2e3808d007e187c350842b073e431c0348267113e4a3c1ef81cb00ca237459d83b50a5100fe137831300be019c01f80790856020403583b90d5a027c05c833d0cb2038a040c26f00f208145ae82670102125434f896514a2467a040cb6302ca258a035c06707b20f7c21585c50296025c03280a7023101962e28d8701e5017e01f826f04da0c4c133820d00be17f44ab89931336048c05c8653018a45dc0a7405f807e171c136820d04ce019c1ef842b0b8a18f4034889f05fa017c013915b08ca00f40e190550fc632c4446815d0239017e13785c5012e2ed407a805f0206061a02fd0a9007a070c82a87e3196222340ae91c8807f171c01f801104de008c02f820d0ca6152c1be807902da004404985c504de102409b82670b8a23642b28b3b041a00441dd829f0b5601941ea88dd1b062fa41428ef880cb099c2e288d911be0d24114820d007e194c0408227004e136414e8565167600441dd85ab076a115c23084fb11ba360c438405f825e022c0d9403f802202642a5922b04de152c1dc80b906fa027c133814f119a1a4c1a08c2a8023019c044801100d6171c2e2816b06be019c0ed80671876028c008806b0b8e17140b582670aca0c84047808904de008c150826f086a11e41bb40118022044c01f80a300ca019c044826702120d7c04085c901e2086460340118226019403385c7041a01ac02f862904da0274274803f0b8a16ac00882d70a1a071c29587a90f4a1fa4375879b08c618a4274826f0046171461d839507e602d438c82bf0dc22d2c04382d502222c4a02fc03f00d617140c2403f8b8e0324133805f042e09b4084806504de01e401f8ae7125e0bec0eb80c517c21b1c36590990f1e2824127405f84da019402f81130139017e03585c50b8e) (ReplayFast.packedGroup 6 0x1040eb9177163d011e80f845d1c5101061368b1a803f007c095826d000e02e451080410531007e1368007000610d4266800f155e0a62007c26d003e026401b8789001d00de133826d03224264090401f84da036424a826704da06441dd800d0b5614c43d086a9003e1e2484c875f21f621a46b3401f84da003e8a180a28007000c007826d014610ac01b826d0b8a171c133800f008e000c008801f0172290459280c503ae205c36386cb21321e3c25b866322362e7200fc069164a12445954003808e003c215803704ce016c03e8a5f017203140018069171a125c06a8a0f05fe022457440038b8e003c02d804700fa099c52f82e115ee060405c842b002200dc2e4800d0b8a0f3c5ce801f074a005c16f832103b6000a03ec05b001e02d202dc42b006e016c249800f085605a4008912e80b7011c2158037001a171400880b9079e016a03ac06b1c45016e34f81d901c61b2c39889b707920cc41e182df132e2312023c267085600dc0078075008e016a03ac20509262d92007c42b006e099c136800f000e01d414c820504461ccc366849302760a4c5254075801e011c215803704ce016e5b581b701120b02023c42b0021003e2158037001a0f3c2bd842b002200dc2e385c5074615ec21580110b8a003c05c8da1132e067c462400f84da016c06483410af610ac00882670b7a17242e28075008e067c30282170aca06d4190832b12d6095c0cb819d0396003c23c8b6b07de461c17882ac80eb003421583cf006d016e2bd842b002210ac01b800d0b8e17142d58491079e0e8c6e1846108c608046d782c700861b840dd811e80af067c302403591b2022c38c83f2801b00d401f8b6b001a171c03a805700fa016c00685c70b8a014407f407580b600d404f803f16d6171c2e28fdf1bfa3a3c1d183c52352415c809901d0c7a43247aa84c700ea0edc91c842505820af41348151026e11c416c405b806a027c01f8b6b0b8e171402d8dfd07460f14809826708aa210203ec5ef031d016e00685c700ae00fc05b8b6b0b8a07a201ac0bf001a171c03e842b0776043401a805720aa037a01ac00d0b8e171407f803f1fbe37f4809803500b6058c51486bf1eaa1b5c684901d08ce3bc415d8117178605ac20f80f500423f0a086c3d1017d01f600680dd00f902fe05f803f051d02fe00685c50b8e058401f80be81bf171c2e2816a817f2dac2e383e5021a0b02006c03f01be0eec21a85c704ce037c02680bf0b3208141dd8b6b0b8a0b0403a8521076e18740a882570386082c00687b5032a22ec0ac88848387107c190816a817f099c06f80bf036f166c2e3804d0b8a219c6e2812f223e10a411a85650bb502fe06f83bb16d60b0403a8521017e0eda06fc1b716d601342e385c504ce17242de8b3b0406070c7158e7d0aae2fa402f829f05460aec0b580df064207b472a42038b7a17242e385c520163d542ab8be900be0a7c15182bb02d6037c1908fc303db041c12b82e906e5070e13381b716d601342e285c7006e10ac120823b1e12107c19082570436063a0dbc037009a0a3a0c7c3e50b32027a03ec03f0b8e171403e809f040601442cc407d8b8e00fc2e283bb07ca014402b807d20263f7c6fe805b02c6342480e8467031e0aec20d417791b200f40e14139814e0a348e8410d883a176482f82970b92028207dc079042600ba05ec00f005e411c46e80fb11c102ee1638210801f00bc231800e805f00bc8238dda805f15a40594007800e02ec58480bd161a00bc2a091d8817b001c30f8b5d0132005c94640bb805e2c24585869b017a075c5ae80bb096e42c43ca81ad021902ee102807902b62c248ec80070a8e2c2c47a80bb073206da05dc61116121a6c0039047017a04e458183ad20e20f9422e8ee6805f2abc003c08702ee02f457c80690d42171c01f81ed00f6081405d81db025e001c428834d08ee08541548833223e00ba0f6c177007e099c5848af900d2411c16f860506420ac42428611160905de4ed8b08821b08140868a39017a2c240eb8b5d23b2124c57c8177018e2c0c1d6904f18ae2bac2a3820d036d05de04a8df91589043612582268013043400481ed150a10ac0bb41ed952207b40638a83151607b40048995039e06fa0bbc2dd150104365418a8d050a091c8238a89152219142ba868f03da02e41388a190b4e0a5453b810d07d605dc73a865b0fba1f6c10b85cb03360e1436686fb0f3e10cc7e58a970392038c12485b311b629e214ac28515062a245468a9104e228640f680b9048e411c322857510aa0a5410b8a8b03ae42b48bb878305a649e403b80870f121e2c0d680c30182162c2c6903d09d20eec3c086f90eb2129406582450d56104214ac295115509c60f680b922ca09c402081cf13290a5657581ff052a172c11b424795122a442ba868f03da0cc48b990b30fba1f6c2c585910d9a1d7437d879f0b660d3405c902d0492091c18780e307da00e43c990ab04390a1654181ed151a2a2454283e90ebe1eb45e98a9080130bbc05b82e7150204bc545828503da2a448a1878f0d964674542842b151a23d403b85e715160a148a1878b0eb21e243c081ed15122a0c0df857b035a104400490ea85df2a2c1738a81050a02441988a911512100454142e795160eec09781db1fa619da16eca8b0926265209fc339027d01861df806085b7)) (q (ReplayFast.packedGroup 6 0x98c0d9402f866200148528008800b2adc002802f03a200240ea80a30d3a15c41a08577044614948fd872d0cce1e7432b85e70c5218f4134402f805e00f455b80a303a21f3c2dc87ad14f642642ee8181216a19c454e403d807a0d1c53d403d81462adc2dc802f84c6287a002c05f009204bc4cf804304c6017c017803d001200142a380450c7a2b2c9048080800b028c134869503a2287c062859106ae04bc4cf81cf00c207d403d848f07362aa43d887ad0f72194c38a909914de42d43048615012a085c002807304ea05d40738a7a80c3028c134869503a2287c062825100c2028a03dc52500be454201ec12f007a267a017c1d100be00bc54a807b025e267a02fc021015e017c09780f9133e49dc02140af804209a419482a70e19017e0519047009201e401080bd152a0f2402f8fdf00c315dc55b405f81f60126108802f02de056c4cf404580420b12021c009007b028c0e881cf07822ada01ac021005d00c62dc81fc804f096c086402590ae21dc8bc400b87be00945f3904714e600841dd80311e7e3a947ab80270aaa20048f283d90e72002c2608f470d520e9c209801e80630f7c31e803100420a7c10c9047057211a4312819f006900c61ec83df004a2f9c31e826905b200840cf8031007a3a7c10681c0806300840ae83df004a2f9c8238a7307761f1c08d8f390daa142c81f40279d4a0afc7ab4025804200941dd83df00e218ac3178cef201900961ef8025004201c431e826905aa411c05783bb004e33bc770402784d2411c1dd867f1dc6083475691c714e2410c11a824b02723ada012c021208e0eec1ef815d008601c431e826905aa0b640188027238e0092018c07119dd009e02180af15424034805804903120e2411a90071f2604440538030804b0e041068f6c80430114012904700be0084013819f08e9009e0228079095202f2010c05f07760114012904707c6399c03c8211047a3f2c01382c700420802013c07919de02f2010c29f003a01e405e8385041a05dc010831b1b7e009c280405fa08e01841d4806100f202f402283bb004a08fc0c3821319de017c14f81931115061e030804504263e0a030c3d9077601e405e80452386018439d875509f208344fd40618af200941088045077601e405e8cef055e0a7c11a8241047e411c1ec820d030e063c0308f811f4a064c7e3418f830e3d6c7b281931ec1011603c80bd004a0844022904707763cac278838d0e721cec3548755041a084c77c8f290a1a433c5f383d91e461e1422b8f26831b086414f822d20cd061e71a80611cbd009603c80bd030e13c482383bb011a00948e182410e7608d40c68755041a084c0cc8e351676498c2bc806107b2063a012c079017a061c278904707760f641f18f231e52142c01283870fa21ce45f386a908be3c9c3c2820d1df100961c2819b0049063e7c083ff1cbd061e03c80bd208e0eec79591c30e721aa40c3820d08be3da47ed878507b23f520c6c8bb11be029c01141878776411c7958079017a470c39d8755041a084c7b487991fbd061650f898b05f2289a07bc0f71001054646c82bb07e504b60a88309025905c60b4857701e905b612580fe8007000c130416180060c320a8c00311d5051600181fe8287000c14e414180062aaa09dc003084d04b600188f481d3000c074412b800626d2090c00304bd047e00189fe8233000c68f41178006428a086c0030b5103fe001822681eb000c11240eb800629f2072c0031319037e0018ae481bb000c50540d580062952066c00315bd03260018144818f000c0a140bf800604b205bc0031341028e0018ab28143000c5304089800603aa043c003146101f60018aba80d3000c52d405b80062e2202bc00313a501360018086808f000c5b3404180062a6a01fc003142500e60018b8a806f000c5c7401f80060282008c22905d9003e021862f22a50036038845b1eb1001e12a8b908007007c00185c502322362001c0110b8e00dc03c818f003e003c003800304ce00342e2862f02c6013405c803f0d061f0c2ac82770072011a01fc06914a245848978a14806f007c2e2803f00ae231200fc03f003e00dc4cb828e806f099c02d8007001e00dc19880110b8e063c0018b6b009a07d402090a50e2d016e2e385c5006e1f0c2d58011031e007c1dd800f000e099c00682df089a473c0b18b6b009a1e9c0fa86c10082030c81e80828083085c0ea80e522c21b1c36590990f1e09345db8a5e806f00442e3818f001e02e4026401f800610d2008c0110006007c008800304ce00dc5b5821b01de05c412b403781ba00441e8800304ce00342e285ab046e181463a85f101162dac10d920921c603bc12b88c1063a0e0a008c3d90021007e91c8b6a801f010401f801f006e1cac84c800f04ce04840c64041801e000c0c24037801e02d401f800f000e16f42e4826d0d26088c1b2824f025e1f9404482a102820aac0e882e50bfe059a00fc00f000e0d0405a400f800e000c133800f0f121e5484c873506d200fc5b581f5030e43ec0d4400f800e1a7c0ec84b6800f000c136800f162a09b40018267001e28ec0b680c5000e02e4588822b22ed003e1368267001e28f4136800f000e099c13681910172075c06391771481003e00f86c70ebe09b40038003019a2eac21a80410192003c1438099006d010613680070172) (ReplayFast.packedGroup 6 0x23c55782a71485023e24a803081171754002408582c604f203ec13300090146028803e80f7004c24480c880a3230c0284075825a00c2039d0471b7609046f9406d84120044145802880cf411c058402581d215dc0124065a08e3b1474c82411c0d018e823806280c302d42bb80c680bf067c0bb4023a08e01ac01182431e810176001808080af04dc00240558306012682380671cd609047f5403b8086146a017c0030429009e15d81c8801b003479580bb1fc5008e03a8e6a8007008c017802704a603fc12e831b01de482400184250846105417585e4804f008c02683d1004e0f5c1ec9047007607140928030805f00ec82382370046411c01d825301fe482410688df05be42240244023a08e00ec00f8413041e0834017805d004e413c07f803b03be146c02a84d500da19d40558022805f1814341832702d608dc0178c3100ae022a02ec02702fa06c4214404f846a0a8c15d8eb28077067c027804300ba00ea028c2d101da001201dc20d208e066c0ca88bb118a056401d404f841a411c89780ff04a6083446288bb0093058c0184045833600fa01dc16f006100be00c9047173a18140b5850b18621d3435486c30f4215fc1f98467059e42a401d80050a5e0c1c57a4027805e083401390470bc2067c0ce847f079600c2017c20d004e006482385e1118a08dc05487a300a2013c8548084804f011482385e1046e022c46c802f041e05ac01380ff0286051410682590c0a0124341889508d60b6a024c5e1208e0124107820d11b2411c5ce816b208e0a7c045862901161fa401d861918e901262f09047004e0834302820f11b20514045816b005e08dc002827f057a0dec84184d909962c4c02486830c7a264c13c85d8809311b444a4027a08e1784107816b005e2364045823706de083413186050092001413f810706a606e42ae80270276104c3418c3100af411411840498bc2411c1a58236805f083c10690470bc205ac46c860508fe18f40b7802f2055011605487a3009e067c01f4043868e098c0c084d50ce20cb45ff867300aa49dc02180a702f605341488005175e019415c818c8087060426a8671065a098c5ff84d103be0d6c0cd818109aa19c419680a7007e41b4040404187b2148a01fc2c305b20012018c205005f00bc01f8013005e03740eb80b907ee45dc02b80c504c60392017c02f006215e414c89d1077a283a018c041005e2814018802f04c6191434a857913160d5c2c885b92166026c4e083430c1200140bd89b2806300bc507802f0062010c19885790532274489d8a048087098c1a38a0f06b2262a018c02f006249dc50640318af2004c05c802f0062001402083430d1e004c413882b0532274402691fb0ae223cc1dd86670b1a162c0f8827b0bd61f7a020c02f141d00c60178a0d09be0132017c0130172004c2bc86ef005e03fc4c880130af21bbc404880503ae450c93d81bf0ac60b4c03b878b1572441400280c10b1a162c27486f9067648bc01e898f0bd21b72017c01f0af200bc02683ad209e0f9c00990f900261e2c3c787590d961e7c20680e30b660e1403c852507c900be0178a0307ee098c4e6402f8026013401787730de500be00983bb0af210bc0eb869b21f22ae481b9175254a1e2c0d780c1018640f4335858d0b161be43ac80410822103c275804307ce043c239401382d205c40478645008a004c2f38031005e00142a981030d4603d4102813f09aa071a022c109005e001406c8299067e4352009c1090c8a23a40d180f50d3619543ee872921d610fc14c81a70fa600c4026820506ce05fc140810508de004c0394031809a03d4084869b005e001407981690bda08142ba808f0c8a0d9c474868d02fe068c3ee8729234e43ac1f3826b087e0eb4838847d0d021062017c109005e0d2c0b483f701b100be0b4813701ea0814084869b0af20fdc06c81df245e03cc2488165005e0cec0e3817b0302146c08185cb04e60d54304808f246e191404d858f0b2205fc08a904f01b60eb40a981fa805f042407a83f701b2023c85980138b22098c08a4009a18e006444b4005800a004c017800907ee01f2017c013000a00bc1348491092a050404f80d1016d00be0179276802742340098031153d004e002803103f21a6c0eb90f9254a49e405c90370f1a1e243c5879522aa19ac333858f0b1a162c8ba871f0f021be43ac81ad035e0304061903d081e10441bc83cd09d6010402184a507f2229c3ab86b3007a1b4413e82b30026175a021c84f22d20fe2020c1e303ce0912009c4eb079a0de402086eb007a487412281e70622004c02183f90ea61d0c3cd873905ae15540804043894a032c3de82d680831d5c3e283f905ae129201ec51f0dd6087490e82448063001434d85770062075c01e90f9220a4a9493c80770f16455419d858b09d21be43ac831f01720b4c0df8411018240f41e68041105e0912020c5f7043900f6002803100120d0488240318aee0014018800903b20ef2018c005005e00c40e6925904d2049c248803d031602440ee403d951e0e4c1e94031800a042c2bb815503a612541378ab900ee09a429285e70d4648b2017c031017e0014017807d06620d1c075864706c60102018c03103f200c4002869b007a00bc1319163144500c61988005220a00bc1a38030807b00bc00281d7017e0d1c0fc80318062))) (q (q (ReplayFast.packedGroup 6 0x11a007c03100060014109802105f2002c08f86530231002e00082a51596033424480de8013411c00283070095001e0008077009a15dc03481cf208e012c0b190fe800b001400c809b000100160008077000a001c0048495090e12440098069028e078403e8fd28013001c026806902aa074c0058591001e15dc6a8804d0776000c823821500420574022805900be0024286819b0fa20f6c00e400f81160ada005c08b0111002602f800f00ca00ca003c003208e01840458167000e053c03482390ca6048c180804a800f031c823852700b100160008077011601340008069000a01cc339808f02aa000c10a807910ba047c02b8653005a00ec028400580d2073c001821500f2001c00480050336019a004c05b21fe2e32003c08f00010016011801e800300040028213225d00160268001013200ba000c16d000a001c00a80190426083c823804d0a8e002400080b28013411c04680110aee005a003c005208e0024026800700060854010808d0016005e04888f880130014823816d0c7a47c4004804d000e005c00d8083013e002e2bb83430015006e010804f003604d200bc16d028a2dfc26d80810bbe005c04982288003018c01f8043167e1ce481c8c37000100160268005006a411c012804b00060854040801500de018c5ba8057042100061eb8000800b411c0028025000600a400c801500ea0046022802700a60b8c00840298006009410a4005800a0132012c0a1009a411c01083bb041a01e40b682990052174411980e9004a1a6c02286cf108e0f6401e4029809a411c109820d02da01c403f8097010a01b4043802904ca0102050c2130115027e04f830310e5027e4eb82f71371008e0ae862f0045001626f8004813707ac0024095853e0292048c29f0609023614f8160802f0a7c14d8016810f038400b40298052005a042c0d3002d020e14f812a80ff0a240024073a40e0012038c01705160012036c391000901ae14f822e80cb0b24002400180023c8a031c0011e41017e0008ea680b300047aa40558002387a029c0011e81013e0008f1e80970004795404980023c3a022c0011df5010e0008ef8807f0004796403d80023d22013c0011b85008e0008ea4802300047ac400f859e0012005c0011e69001e01780ff041a002c008800923e2001c0cf8023001e36fc0bb400f869a18f4007822107b204c2008c19d004600bc04c80210016264c10680ff069a068404b821f00bd002e26f802f0126083404c80ff00420eec011800b05920b3c283803300da0092005d0a9053e024c01083bb00160b2c0138011004900ce0008f5500a60b341418efa80230a2c10480110c0200a2013c001059a3d0407b8ea680470f7c017401f807a084200dcc65002d003e8638b908003000400a801e8003003c0029047003e006400080450035003e09b800e803b008c024401b82ae0af446f400f800200fc007805c80030674000400d8a8e0132000c00f00ba067c8238001009a0eec0078cef080e01c400680030482021407e8e348003411c013804d0776003c067817303e61ba436c86c100363b2c03f8083003a083c000401d909a3ab2000c00f1d9605cc067802703e61ba436083bb01061b9c3cd86d9003a2134000402780e202ec7a1401f801e00ba00ec00f019e402c1928ee08037003c0398d988003000402c801a801f003c002804d00f200d400e801f0336013403c8035001e001400e801f056a0af4232904700f239dc1208200803b06740268079006a003c0028071208e009c1318033008622dc00e85cb070500ce0268079006a003c002802706de0db415d82a3208e05440528064804f013403c8035001e001415d82a3208e067c00281511b7e0192003c08d009603fc1a680d7012e07bc0038316803b013c00e401f856a009a007c00f07be0132007c00f009a00cc0cd808d0776411c14f812919de0f6400f8c7500d602ac02a8345015900ce07f804d011a0834007812907b2007c01980ab15d5003e02683df009a026402680930062084c8238079006a0eec14f820d07b233bc04381bd001e18bc7719221046a018c5cf8eb6810f0574770407784c6005a034caaf006100f60ad8034802f03fc00b834700d200f403b927701fd00f607f8069010e49644c8804d054a00f2043c08700d3025451e8017068e025451e80170086411c01d813708c600141bf8a4b18ae297c1a181a4802f005c0188aaf0099005e00b8a5f010e01a402640878122026a034c2a5002e00f62448a58802f005c323803d067601a403b81d322f601341528a4880d3005c19d803d0c8e0554034804d0a8e0a940158acb14a6179c51390c50fb21c549178005030a43d2034ca5d002e0cec01e85770006411c0aa806906963f2c46683010ca6289a034ca5d232e22bc0d5403d80d201dc02682a50912035200bc03d1466005c517403d946a28b40438a2f040e187c01e8a2f013e05e4515409f840e021c5179105066249da04dc07714c502561b080fe802f01dc24a89910922121c04f8a590132005a048c077012212544c8409180ee1244243809f01a22962047c34b000901de03b811301fe1244243849502be0474068801280ef023c0508091149a00f602683bb0aee075c0a48d51215a02e40df82d3220a01dc2c5858d0f16030419d84e90a5e1be401e87a88123023c93d80a0811f) (ReplayFast.packedGroup 3 0x3c0058039092a01a2005c00b001e001c026800500d20be4010805d005600da008c00d1595003e000800f0d2a001c026807700d203142c881cf092a1d2c5b2400f80020134002807700d2002c17c801f0336002600080210776411c00180050096010c00482150ada15cc0f281f7002a237c46c805511ba0db41b78095013a173c024400b809a01a4003800b00062e3457686531701002e000804d00d2001c00682a515962b842448ae880130084040803e800f01340038aaf0062125408b8008800f0134557800100ee03140038031039e01348238005001e06fc2bd805b0096003417c800a801f000c0078215001a)) (q (ReplayFast.packedGroup 2 0x66c24a8077000e000c0048122800b01340058004801f00040268007001e008403b8069003e000c0cd805d00560024078400f809a2abc003800500260be40078001000a001c00982f9009a1224001806b054a052a001c001000e000c32980110471003e000800702ce0044091400b860e01a2003c007009a) (ReplayFast.packedGroup 1 0x7009a000c000808900d2055409040018002000c02680070d46003425a8aaf00f6031a001c001009a003c0028069003e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26855 : (runProg 6 (evenMask 217) (s26855,get4 s26855 0) p26855).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4071 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4713 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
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
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h78 h82 h84 h86 h88 h92 h102 h104 h106 h110
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u108 := (R u44 Z2242 44)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u110 (R u106 (R u78 Z2381 78) 106) 110)
  have u112 := (R u110 (R u106 (R u78 Z2387 78) 106) 110)
  have u126 := (R u110 (R u106 (R u78 Z2393 78) 106) 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26855 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4042,Z7738,(R u1 Z3 1)⟩,⟨(R u84 Z949 84),Z5045,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R Z1920 u102 102),Z6066,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u106 Z3011 106),(R Z6884 u82 82),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R Z164 u20 20),Z4462,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1257,Z5532,Z1257,Z1257⟩,⟨(R Z2240 u108 108),(R Z6202 u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3257 127),Z7001,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z429,(R Z4732 u126 126),Z429,Z429⟩,⟨Z1404,(R Z5716 u126 126),Z1404,Z1404⟩,⟨(R u113 Z2572 113),(R Z6460 u92 92),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3539,(R Z7191 u82 82),Z3539,Z3539⟩⟩,⟨⟨(R u79 (R u78 Z647 78) 79),Z4953,(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5862 u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6703,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3733,(R Z7425 u92 92),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4098,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1064,Z5429,Z1064,Z1064⟩,⟨(R u104 Z2007 104),(R Z6102 u82 82),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u44 Z3079 44),(R Z6906 u82 82),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4534 u109 109),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1289,Z5560,Z1289,Z1289⟩,⟨Z2312,Z6236,Z2312,Z2312⟩,⟨(R u127 Z3295 127),(R Z7044 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R (R Z485 u14 14) u42 42),Z4801,(R (R Z485 u14 14) u42 42),(R (R Z485 u14 14) u42 42)⟩,⟨Z1482,(R Z5747 u112 112),Z1482,Z1482⟩,⟨(R u113 Z2636 113),Z6512,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3591,(R (R Z7228 u82 82) u92 92),Z3591,Z3591⟩⟩,⟨⟨(R u78 Z718 78),Z4976,(R u78 Z718 78),(R u78 Z718 78)⟩,⟨Z1785,Z5959,Z1785,Z1785⟩,⟨(R u127 Z2847 127),Z6729,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3793,(R Z7567 u92 92),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4328,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u22 Z1095 22),(R Z5463 u126 126),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2095,Z6134,Z2095,Z2095⟩,⟨(R (R Z3123 u92 92) u108 108),Z6935,(R (R Z3123 u92 92) u108 108),(R (R Z3123 u92 92) u108 108)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4592 u102 102),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1305,Z5596,Z1305,Z1305⟩,⟨(R u49 Z2515 49),(R Z6302 u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3357,Z7098,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z539 79),(R Z4825 u126 126),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u22 Z1515 22),(R (R Z5779 u109 109) u112 112),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2690,Z6558,Z2690,Z2690⟩,⟨Z3641,(R Z7255 u82 82),Z3641,Z3641⟩⟩,⟨⟨(R u79 Z748 79),(R Z4998 u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1822,Z5996,Z1822,Z1822⟩,⟨(R u88 Z2898 88),(R Z6761 u82 82),(R u88 Z2898 88),(R u88 Z2898 88)⟩,⟨Z3847,Z7622,Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4400,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1181,Z5506,Z1181,Z1181⟩,⟨(R u110 (R u106 Z2179 106) 110),(R Z6170 u82 82),(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,⟨(R u63 Z3232 63),(R Z6974 u92 92),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z375 u40 40),Z4644,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1356,(R Z5642 u126 126),Z1356,Z1356⟩,⟨(R u113 Z2538 113),Z6410,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3467,Z7134,Z3467,Z3467⟩⟩,⟨⟨(R u44 Z584 44),(R Z4870 u102 102),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨Z1606,(R (R Z5811 u102 102) u112 112),Z1606,Z1606⟩,⟨(R u113 Z2743 113),Z6595,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3682,(R Z7320 u92 92),Z3682,Z3682⟩⟩,⟨⟨(R u79 Z790 79),Z5019,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1860,Z6032,Z1860,Z1860⟩,⟨(R u113 Z2953 113),Z6830,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3880,(R Z7686 u92 92),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4063,Z7757,(R u1 Z8 1)⟩,⟨Z961,(R (R Z5050 u109 109) u126 126),Z961,Z961⟩,⟨Z1934,Z6071,Z1934,Z1934⟩,⟨(R u63 Z3025 63),(R Z6889 u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u84 Z175 84),(R Z4480 u102 102),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1264,(R Z5537 u109 109),Z1264,Z1264⟩,⟨(R u44 Z2249 44),(R Z6211 u82 82),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3263 127),Z7013,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4739,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1413,(R (R Z5721 u102 102) u112 112),Z1413,Z1413⟩,⟨Z2594,(R Z6482 u92 92),Z2594,Z2594⟩,⟨Z3553,(R Z7199 u82 82),Z3553,Z3553⟩⟩,⟨⟨(R u78 Z705 78),Z4960,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨(R Z1734 u42 42),(R Z5869 u112 112),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2806,Z6710,Z2806,Z2806⟩,⟨Z3758,Z7434,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4106 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1071 u86 86),Z5441,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2029,Z6110,Z2029,Z2029⟩,⟨Z3086,(R Z6911 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z227 65),Z4542,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1293,(R Z5573 u112 112),Z1293,Z1293⟩,⟨Z2401,Z6252,Z2401,Z2401⟩,⟨Z3318,(R Z7052 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u106 Z495 106),(R Z4809 u112 112),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1495,(R Z5751 u126 126),Z1495,Z1495⟩,⟨Z2668,Z6530,Z2668,Z2668⟩,⟨Z3613,(R (R Z7235 u82 82) u92 92),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z730 15),Z4980,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1789,(R Z5964 u82 82),Z1789,Z1789⟩,⟨Z2855,(R Z6736 u92 92),Z2855,Z2855⟩,⟨Z3800,(R Z7575 u92 92),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4358,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u22 Z1102 22) u24 24),(R Z5475 u102 102),(R (R u22 Z1102 22) u24 24),(R (R u22 Z1102 22) u24 24)⟩,⟨(R Z2105 u42 42),Z6140,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3136 63),Z6943,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4606 u102 102) u112 112),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1320,(R Z5604 u112 112),Z1320,Z1320⟩,⟨(R u113 Z2526 113),Z6311,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3393,(R Z7107 u92 92),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z550 79),(R Z4834 u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u78 Z1532 78),(R Z5788 u126 126),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2694,Z6563,Z2694,Z2694⟩,⟨Z3647,(R Z7263 u82 82),Z3647,Z3647⟩⟩,⟨⟨(R u79 Z752 79),(R Z5003 u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u44 Z1832 44),Z6006,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6781 u92 92),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3859,(R Z7640 u92 92),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4412,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1218 88),Z5511,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z6182 u82 82),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u63 Z3239 63),(R Z6981 u92 92),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4692 u126 126),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1382,(R (R Z5649 u112 112) u126 126),Z1382,Z1382⟩,⟨(R u49 Z2543 49),Z6438,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3495,Z7144,Z3495,Z3495⟩⟩,⟨⟨(R Z612 u92 92),(R Z4882 u126 126),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R Z1630 u24 24),(R (R Z5816 u102 102) u126 126),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2753,Z6618,Z2753,Z2753⟩,⟨Z3699,(R Z7341 u92 92),Z3699,Z3699⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5024 u102 102) u109 109),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1873,Z6038,Z1873,Z1873⟩,⟨Z2966,Z6837,Z2966,Z2966⟩,⟨Z3918,Z7694,Z3918,Z3918⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4072,Z7774,(R u1 Z15 1)⟩,⟨(R u84 Z1006 84),Z5054,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R (R Z1950 u40 40) u46 46),Z6090,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u127 Z3050 127),Z6893,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z182,Z4502,Z182,Z182⟩,⟨Z1273,(R Z5541 u126 126),Z1273,Z1273⟩,⟨(R u44 Z2259 44),(R Z6224 u82 82),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u63 Z3267 63),Z7035,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4743,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1452,(R Z5728 u112 112),Z1452,Z1452⟩,⟨(R u113 Z2621 113),(R Z6487 u92 92),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3561,(R Z7216 u82 82),Z3561,Z3561⟩⟩,⟨⟨(R u110 (R u78 Z710 78) 110),(R Z4965 u126 126),(R u110 (R u78 Z710 78) 110),(R u110 (R u78 Z710 78) 110)⟩,⟨(R u106 Z1752 106),Z5874,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u63 Z2815 63),(R Z6714 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3762,Z7447,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4114,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u22 Z1081 22),Z5451,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R u104 Z2075 104),(R Z6122 u92 92),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z3093,Z6917,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z238 65),(R Z4550 u126 126),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1297,(R Z5579 u109 109),Z1297,Z1297⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6264,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3325,Z7067,Z3325,Z3325⟩⟩,⟨⟨(R u106 Z500 106),Z4814,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1500,(R Z5758 u102 102),Z1500,Z1500⟩,⟨(R Z2672 u20 20),Z6535,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3617,(R Z7240 u82 82),Z3617,Z3617⟩⟩,⟨⟨(R u15 Z739 15),Z4985,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1812,(R Z5982 u92 92),Z1812,Z1812⟩,⟨(R Z2880 u40 40),Z6747,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3828,Z7587,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4374,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1154 u24 24),Z5486,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2113 106),Z6158,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3165 127),Z6961,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4613 u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1335 u82 82) u92 92),(R Z5608 u102 102),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨(R u113 Z2530 113),Z6340,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3410,(R Z7117 u92 92),Z3410,Z3410⟩⟩,⟨⟨(R u79 Z557 79),(R Z4850 u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5794 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2717 49),Z6572,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3665,(R Z7280 u82 82),Z3665,Z3665⟩⟩,⟨⟨(R u15 Z764 15),(R Z5008 u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 Z1845 104),Z6019,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u49 Z2926 49),Z6790,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3868,(R Z7650 u92 92),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4420 u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1228 88),Z5518,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u44 Z2193 44),(R Z6190 u82 82),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u127 Z3248 127),Z6986,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4710 u112 112),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R Z1390 u92 92),Z5661,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u49 Z2547 49),Z6448,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3503,Z7170,Z3503,Z3503⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4892,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨(R Z1655 u92 92),(R Z5833 u112 112),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u22 Z2763 22),Z6623,(R u22 Z2763 22),(R u22 Z2763 22)⟩,⟨Z3706,Z7395,Z3706,Z3706⟩⟩,⟨⟨(R u22 Z882 22),(R (R Z5028 u102 102) u126 126),(R u22 Z882 22),(R u22 Z882 22)⟩,⟨Z1892,Z6050,Z1892,Z1892⟩,⟨(R Z2989 u42 42),Z6845,(R Z2989 u42 42),(R Z2989 u42 42)⟩,⟨Z4006,Z7706,Z4006,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4082,Z7815,(R u65 Z21 65)⟩,⟨(R u22 Z1025 22),Z5420,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z2001 u40 40),Z6095,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3061 127),(R Z6901 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u84 Z187 84),(R Z4518 u102 102),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1285,(R (R Z5555 u102 102) u112 112),Z1285,Z1285⟩,⟨(R u44 (R Z2263 u42 42) 44),(R Z6230 u82 82),(R u44 (R Z2263 u42 42) 44),(R u44 (R Z2263 u42 42) 44)⟩,⟨(R u63 Z3271 63),(R Z7040 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R (R Z481 u14 14) u42 42),Z4748,(R (R Z481 u14 14) u42 42),(R (R Z481 u14 14) u42 42)⟩,⟨Z1471,Z5741,Z1471,Z1471⟩,⟨(R u113 Z2632 113),Z6494,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3578,(R Z7221 u82 82),Z3578,Z3578⟩⟩,⟨⟨(R u78 Z714 78),(R Z4970 u102 102),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1765,Z5954,Z1765,Z1765⟩,⟨(R u127 Z2837 127),Z6721,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3767,Z7459,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4314,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u22 Z1085 22),(R Z5455 u102 102),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),Z6128,(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨(R Z3119 u92 92),Z6929,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u22 Z263 22),Z4568,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1301,Z5584,Z1301,Z1301⟩,⟨(R u49 Z2509 49),Z6287,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3347,Z7080,Z3347,Z3347⟩⟩,⟨⟨(R u106 Z505 106),Z4820,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1507,(R Z5763 u109 109),Z1507,Z1507⟩,⟨(R u84 Z2683 84),Z6540,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3632,(R Z7248 u82 82),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z744 79),(R Z4990 u126 126),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1817,Z5991,Z1817,Z1817⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6753 u82 82),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3832,Z7597,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4380,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1161 88),(R Z5498 u126 126),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u110 (R u106 Z2169 106) 110),Z6163,(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨(R Z3200 u46 46),Z6970,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u79 Z344 79),Z4628,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1340 u82 82) u92 92),(R (R Z5621 u102 102) u112 112),(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨(R u113 Z2534 113),Z6348,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3418,Z7125,Z3418,Z3418⟩⟩,⟨⟨Z579,(R Z4858 u126 126),Z579,Z579⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5805 u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2732 113),Z6590,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3672,(R Z7292 u82 82),Z3672,Z3672⟩⟩,⟨⟨(R u15 Z768 15),(R Z5012 u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 Z1851 104),Z6026,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2940 113),(R Z6818 u92 92),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3876,(R Z7665 u92 92),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z141,Z4448,Z141,Z141⟩,⟨Z1239,Z5522,Z1239,Z1239⟩,⟨Z2235,(R Z6196 u82 82),Z2235,Z2235⟩,⟨(R u127 Z3252 127),Z6992,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4718 u112 112) u126 126),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1397,(R Z5708 u102 102),Z1397,Z1397⟩,⟨(R u49 Z2551 49),(R Z6455 u92 92),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3528,(R (R Z7176 u82 82) u92 92),Z3528,Z3528⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4900 u112 112) u126 126),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5857 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u22 Z2769 22),Z6664,(R u22 Z2769 22),(R u22 Z2769 22)⟩,⟨Z3726,Z7421,Z3726,Z3726⟩⟩,⟨⟨(R Z939 u20 20),(R Z5035 u126 126),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1897,Z6058,Z1897,Z1897⟩,⟨(R u106 Z3001 106),Z6860,(R u106 Z3001 106),(R u106 Z3001 106)⟩,⟨(R Z4016 u102 102),Z7730,(R Z4016 u102 102),(R Z4016 u102 102)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4046 u126 126),Z7739,(R u1 Z4 1)⟩,⟨(R u84 Z950 84),(R Z5046 u126 126),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1922 u102 102) u109 109),Z6067,(R (R Z1922 u102 102) u109 109),(R (R Z1922 u102 102) u109 109)⟩,⟨(R Z3013 u126 126),Z6885,(R Z3013 u126 126),(R Z3013 u126 126)⟩⟩,⟨⟨(R Z165 u20 20),Z4464,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1259,(R Z5533 u102 102),Z1259,Z1259⟩,⟨Z2241,(R Z6203 u82 82),Z2241,Z2241⟩,⟨(R u127 Z3258 127),Z7006,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4736,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1406,(R Z5717 u102 102),Z1406,Z1406⟩,⟨(R u113 Z2573 113),(R Z6462 u92 92),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3540,(R Z7192 u82 82),Z3540,Z3540⟩⟩,⟨⟨(R u78 Z702 78),Z4955,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5863 u109 109) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R (R Z2803 u86 86) u102 102) u126 126),Z6704,(R (R (R Z2803 u86 86) u102 102) u126 126),(R (R (R Z2803 u86 86) u102 102) u126 126)⟩,⟨Z3735,(R Z7431 u92 92),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4100,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1065,(R Z5430 u126 126),Z1065,Z1065⟩,⟨(R u104 Z2009 104),(R Z6103 u82 82),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u44 Z3081 44),(R Z6907 u82 82),(R u44 Z3081 44),(R u44 Z3081 44)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4536 u109 109),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1290,(R Z5562 u112 112),Z1290,Z1290⟩,⟨Z2313,Z6244,Z2313,Z2313⟩,⟨(R u127 Z3297 127),(R Z7047 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u78 Z486 78),Z4802,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1490,(R Z5748 u112 112),Z1490,Z1490⟩,⟨Z2645,Z6522,Z2645,Z2645⟩,⟨Z3593,(R (R Z7229 u82 82) u92 92),Z3593,Z3593⟩⟩,⟨⟨(R u15 Z726 15),Z4977,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1786,Z5960,Z1786,Z1786⟩,⟨(R u127 Z2849 127),(R Z6731 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3794,(R Z7568 u92 92),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4336 u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u22 Z1096 22),Z5467,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2096,Z6135,Z2096,Z2096⟩,⟨Z3124,Z6936,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z305 15),(R Z4597 u102 102),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1306,Z5598,Z1306,Z1306⟩,⟨(R u49 Z2518 49),(R Z6304 u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3359,Z7101,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z543 79),Z4827,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u22 Z1518 22),(R Z5784 u112 112),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u84 Z2691 84),Z6559,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3642,(R Z7256 u82 82),Z3642,Z3642⟩⟩,⟨⟨(R u79 Z749 79),Z5000,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u44 Z1826 44),Z5998,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u104 Z2899 104),(R Z6762 u82 82),(R u104 Z2899 104),(R u104 Z2899 104)⟩,⟨Z3848,Z7630,Z3848,Z3848⟩⟩⟩,⟨⟨⟨Z113,(R Z4404 u109 109),Z113,Z113⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5508 u126 126),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u110 (R u106 Z2180 106) 110),(R Z6172 u82 82),(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨(R u63 Z3234 63),(R Z6976 u92 92),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4676 u109 109),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1364,(R (R Z5643 u109 109) u112 112),Z1364,Z1364⟩,⟨(R u113 Z2540 113),Z6412,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3488,Z7135,Z3488,Z3488⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4872 u102 102) u112 112),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R Z1627 u24 24),(R (R Z5812 u102 102) u112 112),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2744 113),Z6598,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3686,Z7330,Z3686,Z3686⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5020 u126 126),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z1863 104),(R Z6034 u82 82),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u113 Z2956 113),Z6831,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3881,(R Z7687 u92 92),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4064,Z7766,(R u1 Z9 1)⟩,⟨Z969,(R Z5051 u112 112),Z969,Z969⟩,⟨Z1943,Z6078,Z1943,Z1943⟩,⟨(R u63 Z3037 63),Z6890,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z176,Z4492,Z176,Z176⟩,⟨Z1265,(R Z5538 u112 112),Z1265,Z1265⟩,⟨(R u44 Z2250 44),(R Z6212 u82 82),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3264,Z7024,Z3264,Z3264⟩⟩,⟨⟨(R u65 Z447 65),Z4740,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1418 u20 20),(R Z5722 u102 102),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u49 Z2597 49),(R Z6483 u92 92),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3555,(R Z7200 u82 82),Z3555,Z3555⟩⟩,⟨⟨(R u110 (R u78 Z706 78) 110),(R Z4962 u112 112),(R u110 (R u78 Z706 78) 110),(R u110 (R u78 Z706 78) 110)⟩,⟨Z1735,(R (R Z5870 u112 112) u126 126),Z1735,Z1735⟩,⟨(R u63 Z2808 63),Z6711,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3759,Z7441,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4107 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1072 u86 86),Z5443,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u104 Z2062 104),Z6112,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u44 Z3087 44),(R Z6914 u82 82),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u65 Z232 65),Z4544,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1294,Z5574,Z1294,Z1294⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6255,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3320,Z7057,Z3320,Z3320⟩⟩,⟨⟨(R u78 Z496 78),Z4811,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1496,(R Z5752 u126 126),Z1496,Z1496⟩,⟨(R Z2669 u20 20),Z6531,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3614,(R (R Z7236 u82 82) u92 92),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z731 15),Z4981,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1791,Z5968,Z1791,Z1791⟩,⟨Z2859,Z6737,Z2859,Z2859⟩,⟨Z3823,(R Z7576 u92 92),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4362,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1129,(R (R Z5477 u102 102) u112 112),Z1129,Z1129⟩,⟨(R Z2107 u42 42),Z6146,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3137 63),Z6944,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4608 u102 102) u112 112),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1321,Z5605,Z1321,Z1321⟩,⟨(R u113 Z2527 113),Z6314,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3395,(R Z7108 u92 92),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z551 79),Z4836,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u78 Z1538 78),(R Z5790 u102 102),(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨Z2700,Z6566,Z2700,Z2700⟩,⟨Z3649,(R Z7266 u82 82),Z3649,Z3649⟩⟩,⟨⟨(R u79 Z753 79),Z5004,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u44 Z1833 44),Z6007,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2912,Z6782,Z2912,Z2912⟩,⟨Z3860,(R Z7641 u92 92),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4413,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5512 u102 102),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2189,(R Z6184 u82 82),Z2189,Z2189⟩,⟨(R u63 Z3241 63),Z6982,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4694 u109 109) u112 112),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1387,Z5650,Z1387,Z1387⟩,⟨(R u49 Z2544 49),Z6440,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3496,Z7150,Z3496,Z3496⟩⟩,⟨⟨(R Z613 u108 108),(R Z4889 u109 109),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R Z1631 u24 24),(R Z5824 u112 112),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2755,Z6619,Z2755,Z2755⟩,⟨Z3701,Z7353,Z3701,Z3701⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5025 u102 102) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1874,Z6040,Z1874,Z1874⟩,⟨Z2972,Z6838,Z2972,Z2972⟩,⟨Z3974,Z7695,Z3974,Z3974⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4075,Z7794,(R u1 Z18 1)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z5055 u126 126),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z1977,Z6091,Z1977,Z1977⟩,⟨(R u127 Z3051 127),Z6898,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u84 Z183 84),(R Z4510 u126 126),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1274,Z5545,Z1274,Z1274⟩,⟨(R u44 Z2260 44),(R Z6226 u82 82),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u63 Z3268 63),Z7036,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z455,Z4745,Z455,Z455⟩,⟨Z1464,Z5730,Z1464,Z1464⟩,⟨(R u113 Z2622 113),(R Z6488 u92 92),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3572,(R Z7217 u82 82),Z3572,Z3572⟩⟩,⟨⟨(R u78 Z711 78),Z4966,(R u78 Z711 78),(R u78 Z711 78)⟩,⟨(R u106 Z1753 106),Z5882,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u63 Z2820 63),Z6716,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3763,Z7450,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z35,Z4116,Z35,Z35⟩,⟨(R u22 Z1082 22),Z5452,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u112 112),(R Z6123 u92 92),(R (R u104 (R Z2077 u102 102) 104) u112 112),(R (R u104 (R Z2077 u102 102) 104) u112 112)⟩,⟨Z3099,Z6919,Z3099,Z3099⟩⟩,⟨⟨(R u65 Z239 65),(R Z4552 u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1298,(R Z5581 u112 112),Z1298,Z1298⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6272,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3326,Z7069,Z3326,Z3326⟩⟩,⟨⟨(R u106 Z501 106),Z4815,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u22 Z1502 22),(R Z5759 u102 102),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R Z2673 u20 20),Z6536,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3618,(R Z7245 u82 82),Z3618,Z3618⟩⟩,⟨⟨(R u15 Z741 15),(R Z4987 u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1813,(R Z5983 u92 92),Z1813,Z1813⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6749 u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3829,Z7588,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4376,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1156 88),(R Z5495 u112 112),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2135 u109 109),Z6159,(R Z2135 u109 109),(R Z2135 u109 109)⟩,⟨Z3195,Z6962,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z340 79),(R Z4616 u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1336 u82 82) u92 92),(R Z5613 u112 112),(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨(R u113 Z2531 113),Z6342,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3412,Z7118,Z3412,Z3412⟩⟩,⟨⟨Z562,Z4851,Z562,Z562⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5795 u102 102) u126 126),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2719 49),Z6578,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3666,(R Z7281 u82 82),Z3666,Z3666⟩⟩,⟨⟨(R u15 Z765 15),Z5009,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1847,Z6020,Z1847,Z1847⟩,⟨(R u49 Z2929 49),Z6791,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3873,(R Z7651 u92 92),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4426,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5519,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2215,(R Z6192 u82 82),Z2215,Z2215⟩,⟨(R u127 Z3249 127),Z6989,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4713 u112 112),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R Z1392 u92 92),(R Z5662 u126 126),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u49 Z2548 49),(R Z6450 u92 92),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3505,Z7171,Z3505,Z3505⟩⟩,⟨⟨(R (R Z617 u92 92) u108 108),(R (R Z4894 u109 109) u112 112),(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨Z1659,(R (R Z5853 u109 109) u112 112),Z1659,Z1659⟩,⟨(R u22 Z2766 22),Z6626,(R u22 Z2766 22),(R u22 Z2766 22)⟩,⟨Z3716,Z7397,Z3716,Z3716⟩⟩,⟨⟨(R Z888 u20 20),Z5030,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1893,(R Z6054 u92 92),Z1893,Z1893⟩,⟨(R Z2990 u42 42),Z6846,(R Z2990 u42 42),(R Z2990 u42 42)⟩,⟨Z4008,Z7709,Z4008,Z4008⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4086 u102 102),Z7842,(R u65 Z22 65)⟩,⟨Z1037,(R Z5422 u102 102),Z1037,Z1037⟩,⟨(R Z2002 u40 40),Z6098,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z3062 127),(R Z6902 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z189,(R Z4520 u102 102),Z189,Z189⟩,⟨Z1286,(R Z5556 u102 102),Z1286,Z1286⟩,⟨(R u44 (R Z2264 u42 42) 44),(R Z6231 u82 82),(R u44 (R Z2264 u42 42) 44),(R u44 (R Z2264 u42 42) 44)⟩,⟨(R u63 Z3272 63),(R (R Z7041 u82 82) u92 92),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R (R Z482 u14 14) u42 42),Z4749,(R (R Z482 u14 14) u42 42),(R (R Z482 u14 14) u42 42)⟩,⟨Z1478,(R (R Z5743 u109 109) u112 112),Z1478,Z1478⟩,⟨(R u113 Z2633 113),Z6495,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3585,(R Z7225 u82 82),Z3585,Z3585⟩⟩,⟨⟨(R u110 (R u78 Z715 78) 110),Z4973,(R u110 (R u78 Z715 78) 110),(R u110 (R u78 Z715 78) 110)⟩,⟨Z1770,Z5955,Z1770,Z1770⟩,⟨(R u127 Z2840 127),Z6722,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3771,Z7477,Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4318,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u22 Z1086 22),Z5456,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R (R u104 Z2081 104) u112 112),Z6130,(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨(R (R Z3120 u92 92) u108 108),Z6930,(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4576 u112 112),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1302,(R Z5585 u126 126),Z1302,Z1302⟩,⟨(R u49 Z2511 49),Z6288,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3351,Z7081,Z3351,Z3351⟩⟩,⟨⟨Z512,(R Z4822 u112 112),Z512,Z512⟩,⟨(R u22 Z1509 22),(R Z5774 u109 109),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2684,Z6546,Z2684,Z2684⟩,⟨Z3633,(R Z7249 u82 82),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z745 79),Z4991,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1818,Z5992,Z1818,Z1818⟩,⟨Z2886,(R Z6754 u82 82),Z2886,Z2886⟩,⟨Z3837,Z7599,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4384,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1162 88),(R Z5503 u112 112),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2170 106),Z6164,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R Z3201 u46 46),(R Z6971 u92 92),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4634 u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1341,(R Z5623 u102 102),Z1341,Z1341⟩,⟨(R u113 Z2535 113),(R Z6402 u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3420,Z7126,Z3420,Z3420⟩⟩,⟨⟨(R u44 Z580 44),Z4862,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5807 u102 102) u109 109) u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2733 113),Z6591,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3675,(R Z7295 u92 92),Z3675,Z3675⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z5015,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨Z1854,Z6028,Z1854,Z1854⟩,⟨(R u113 Z2943 113),(R Z6827 u92 92),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3877,(R Z7676 u92 92),Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z159,(R Z4454 u112 112),Z159,Z159⟩,⟨Z1248,(R Z5528 u112 112),Z1248,Z1248⟩,⟨(R Z2236 u108 108),(R Z6198 u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3253 127),Z6995,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4720 u112 112) u126 126),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1398,Z5711,Z1398,Z1398⟩,⟨(R u113 Z2568 113),(R Z6456 u92 92),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3531,(R Z7186 u82 82),Z3531,Z3531⟩⟩,⟨⟨(R u15 Z634 15),Z4901,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5858 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u22 Z2773 22),Z6667,(R u22 Z2773 22),(R u22 Z2773 22)⟩,⟨Z3729,Z7422,Z3729,Z3729⟩⟩,⟨⟨(R Z940 u20 20),(R Z5042 u109 109),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1913,Z6062,Z1913,Z1913⟩,⟨(R u106 Z3005 106),Z6861,(R u106 Z3005 106),(R u106 Z3005 106)⟩,⟨(R Z4030 u109 109),Z7731,(R Z4030 u109 109),(R Z4030 u109 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4061,Z7742,(R u1 Z5 1)⟩,⟨(R u84 Z951 84),(R (R Z5047 u109 109) u112 112),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1930,Z6068,Z1930,Z1930⟩,⟨Z3018,Z6886,Z3018,Z3018⟩⟩,⟨⟨(R Z166 u20 20),(R Z4466 u126 126),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1260,Z5534,Z1260,Z1260⟩,⟨(R u44 Z2247 44),(R Z6204 u82 82),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u127 Z3259 127),Z7007,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4737,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1407,(R Z5719 u102 102),Z1407,Z1407⟩,⟨(R u113 Z2575 113),(R Z6470 u92 92),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3542,(R Z7193 u82 82),Z3542,Z3542⟩⟩,⟨⟨(R u78 Z703 78),Z4956,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1712,(R (R Z5864 u109 109) u112 112),Z1712,Z1712⟩,⟨(R (R (R Z2804 u86 86) u102 102) u126 126),Z6706,(R (R (R Z2804 u86 86) u102 102) u126 126),(R (R (R Z2804 u86 86) u102 102) u126 126)⟩,⟨Z3739,(R Z7432 u92 92),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4104 u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1069,Z5432,Z1069,Z1069⟩,⟨(R u104 Z2010 104),(R Z6104 u82 82),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u44 Z3083 44),(R Z6908 u82 82),(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4538 u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1291,Z5564,Z1291,Z1291⟩,⟨(R Z2318 u46 46),(R Z6248 u92 92),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u127 Z3299 127),(R Z7050 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u106 Z489 106),Z4803,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1491,(R (R Z5749 u112 112) u126 126),Z1491,Z1491⟩,⟨Z2647,Z6524,Z2647,Z2647⟩,⟨Z3594,(R (R Z7230 u82 82) u92 92),Z3594,Z3594⟩⟩,⟨⟨(R u15 Z728 15),(R Z4978 u126 126),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1787,(R Z5962 u82 82),Z1787,Z1787⟩,⟨(R u127 Z2850 127),Z6733,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3797,(R Z7569 u92 92),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4346,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u22 Z1099 22) u24 24),(R Z5469 u112 112),(R (R u22 Z1099 22) u24 24),(R (R u22 Z1099 22) u24 24)⟩,⟨Z2102,Z6136,Z2102,Z2102⟩,⟨(R u63 Z3127 63),Z6937,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4600 u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1307,(R Z5599 u102 102),Z1307,Z1307⟩,⟨(R u49 Z2524 49),Z6306,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3380,Z7105,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z544 79),Z4828,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1527,(R (R Z5785 u112 112) u126 126),Z1527,Z1527⟩,⟨(R u84 Z2692 84),Z6560,(R u84 Z2692 84),(R u84 Z2692 84)⟩,⟨Z3644,(R Z7257 u82 82),Z3644,Z3644⟩⟩,⟨⟨(R u79 Z750 79),(R Z5001 u126 126),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u44 Z1827 44),Z5999,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6763 u82 82),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,⟨Z3849,Z7632,Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4408 u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z5509,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u110 (R u106 Z2181 106) 110),(R Z6174 u82 82),(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,⟨(R u63 Z3235 63),(R Z6979 u92 92),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4680 u112 112),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1366,(R Z5647 u112 112),Z1366,Z1366⟩,⟨Z2541,Z6414,Z2541,Z2541⟩,⟨Z3489,Z7136,Z3489,Z3489⟩⟩,⟨⟨Z593,(R Z4874 u102 102),Z593,Z593⟩,⟨(R Z1628 u24 24),(R (R (R Z5813 u102 102) u112 112) u126 126),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2745 113),Z6600,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3688,(R Z7332 u92 92),Z3688,Z3688⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5021 u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1868 u108 108),(R Z6035 u82 82),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2958 113),Z6833,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3885,Z7688,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4068,Z7767,(R u1 Z10 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z5052 u112 112),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R Z1947 u40 40),Z6079,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u127 Z3045 127),Z6891,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u84 Z177 84),(R Z4498 u112 112),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1267,Z5539,Z1267,Z1267⟩,⟨(R u44 Z2251 44),(R Z6222 u82 82),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u63 Z3265 63),Z7025,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4741,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1419 u20 20),(R Z5723 u102 102),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R u49 Z2598 49),(R Z6484 u92 92),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3559,(R Z7201 u82 82),Z3559,Z3559⟩⟩,⟨⟨(R u78 Z708 78),Z4963,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R Z1736 u42 42),(R (R Z5871 u112 112) u126 126),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u63 Z2811 63),Z6712,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3760,Z7442,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4108 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1074 u86 86),(R Z5445 u102 102),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u104 Z2063 104),Z6118,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u44 Z3088 44),(R Z6915 u82 82),(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u65 Z233 65),Z4546,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1295,Z5575,Z1295,Z1295⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6256,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3323,Z7058,Z3323,Z3323⟩⟩,⟨⟨(R u78 Z497 78),(R Z4812 u126 126),(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1497,(R Z5755 u102 102),Z1497,Z1497⟩,⟨(R Z2670 u20 20),Z6532,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3615,(R (R Z7237 u82 82) u92 92),Z3615,Z3615⟩⟩,⟨⟨(R u15 Z732 15),(R Z4982 u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1796,Z5970,Z1796,Z1796⟩,⟨Z2860,Z6738,Z2860,Z2860⟩,⟨Z3826,(R Z7577 u92 92),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4364,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1150 u24 24),(R Z5479 u102 102),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2108 u42 42),Z6147,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3140 63),Z6945,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4610 u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1324,Z5606,Z1324,Z1324⟩,⟨(R u113 Z2528 113),Z6316,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3397,(R Z7115 u92 92),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z555 79),(R Z4845 u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1548 u86 86) u126 126),(R (R Z5791 u102 102) u109 109),(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,⟨(R u49 Z2706 49),Z6568,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3651,(R Z7269 u82 82),Z3651,Z3651⟩⟩,⟨⟨(R u79 Z757 79),Z5006,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1834,Z6008,Z1834,Z1834⟩,⟨(R u49 Z2920 49),Z6783,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3861,(R Z7642 u92 92),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4415,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5516 u109 109),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u44 Z2191 44),(R (R Z6186 u82 82) u92 92),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3244 63),Z6983,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z4696 u109 109) u112 112),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R Z1388 u92 92),(R Z5652 u126 126),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u49 Z2545 49),Z6442,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3498,Z7151,Z3498,Z3498⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R Z4890 u112 112),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R u88 Z1646 88),Z5826,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u22 Z2757 22),Z6620,(R u22 Z2757 22),(R u22 Z2757 22)⟩,⟨Z3703,Z7361,Z3703,Z3703⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5026 u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1880,Z6042,Z1880,Z1880⟩,⟨Z2978,Z6839,Z2978,Z2978⟩,⟨Z3998,Z7697,Z3998,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4078,Z7796,(R u65 Z19 65)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),(R Z5056 u126 126),(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨Z1989,Z6092,Z1989,Z1989⟩,⟨(R u127 Z3056 127),Z6899,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z185,Z4514,Z185,Z185⟩,⟨Z1282,(R Z5547 u112 112),Z1282,Z1282⟩,⟨(R u44 Z2261 44),(R Z6227 u82 82),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u63 Z3269 63),(R Z7037 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z459,(R Z4746 u109 109),Z459,Z459⟩,⟨Z1465,(R Z5731 u126 126),Z1465,Z1465⟩,⟨(R u113 Z2623 113),(R Z6490 u92 92),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3575,(R Z7218 u82 82),Z3575,Z3575⟩⟩,⟨⟨(R u110 (R u78 Z712 78) 110),Z4968,(R u110 (R u78 Z712 78) 110),(R u110 (R u78 Z712 78) 110)⟩,⟨(R u106 Z1758 106),(R Z5886 u82 82),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u63 Z2826 63),(R Z6719 u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3764,Z7451,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4118 u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u22 Z1083 22),(R Z5453 u126 126),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R (R u104 (R Z2078 u102 102) 104) u112 112),(R Z6124 u92 92),(R (R u104 (R Z2078 u102 102) 104) u112 112),(R (R u104 (R Z2078 u102 102) 104) u112 112)⟩,⟨Z3108,(R Z6920 u92 92),Z3108,Z3108⟩⟩,⟨⟨Z244,(R Z4553 u102 102),Z244,Z244⟩,⟨Z1299,(R Z5582 u112 112),Z1299,Z1299⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6284,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3327,Z7071,Z3327,Z3327⟩⟩,⟨⟨(R u106 (R u78 Z503 78) 106),Z4816,(R u106 (R u78 Z503 78) 106),(R u106 (R u78 Z503 78) 106)⟩,⟨Z1504,(R (R Z5760 u102 102) u126 126),Z1504,Z1504⟩,⟨Z2678,Z6538,Z2678,Z2678⟩,⟨Z3619,(R Z7246 u82 82),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z742 79),Z4988,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1814,(R Z5984 u92 92),Z1814,Z1814⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6751 u82 82),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3830,Z7591,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4377,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u88 Z1158 88),Z5496,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u110 (R u106 Z2167 106) 110),Z6160,(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨(R Z3198 u46 46),Z6968,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4618 u102 102) u126 126),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1338 u82 82) u92 92),Z5615,(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨(R u113 Z2532 113),Z6344,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3413,Z7119,Z3413,Z3413⟩⟩,⟨⟨Z565,(R Z4855 u112 112),Z565,Z565⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5802 u102 102) u109 109),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2727 113),Z6579,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3668,(R Z7290 u82 82),Z3668,Z3668⟩⟩,⟨⟨(R u15 Z766 15),Z5010,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1848,Z6022,Z1848,Z1848⟩,⟨(R u49 Z2932 49),Z6792,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3874,(R Z7658 u92 92),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4428,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1235,(R Z5520 u126 126),Z1235,Z1235⟩,⟨Z2229,(R Z6194 u82 82),Z2229,Z2229⟩,⟨(R u127 Z3250 127),Z6990,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z406,(R Z4714 u112 112),Z406,Z406⟩,⟨Z1393,Z5670,Z1393,Z1393⟩,⟨(R u49 Z2549 49),(R Z6452 u92 92),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3517,Z7172,Z3517,Z3517⟩⟩,⟨⟨Z618,(R Z4898 u112 112),Z618,Z618⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5854 u109 109),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2767,Z6662,Z2767,Z2767⟩,⟨Z3719,(R Z7411 u92 92),Z3719,Z3719⟩⟩,⟨⟨Z917,(R Z5032 u112 112),Z917,Z917⟩,⟨Z1894,(R Z6055 u92 92),Z1894,Z1894⟩,⟨(R u106 Z2994 106),Z6853,(R u106 Z2994 106),(R u106 Z2994 106)⟩,⟨Z4010,Z7710,Z4010,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4088 u102 102),Z7852,(R u65 Z23 65)⟩,⟨Z1049,(R Z5426 u109 109),Z1049,Z1049⟩,⟨(R u104 Z2004 104),Z6099,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z3063 127),(R Z6904 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z200 1),Z4522,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1287,(R Z5557 u102 102),Z1287,Z1287⟩,⟨(R u44 (R Z2265 u42 42) 44),(R Z6232 u82 82),(R u44 (R Z2265 u42 42) 44),(R u44 (R Z2265 u42 42) 44)⟩,⟨(R u63 Z3273 63),(R Z7042 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4750 u126 126),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1480,(R Z5744 u109 109),Z1480,Z1480⟩,⟨(R u113 Z2634 113),Z6498,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3587,(R Z7226 u82 82),Z3587,Z3587⟩⟩,⟨⟨(R u110 (R u78 Z716 78) 110),(R Z4974 u109 109),(R u110 (R u78 Z716 78) 110),(R u110 (R u78 Z716 78) 110)⟩,⟨Z1782,Z5956,Z1782,Z1782⟩,⟨(R u127 Z2841 127),Z6723,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3773,Z7486,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4322,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u22 Z1093 22),(R Z5460 u112 112),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u112 112),Z6131,(R (R u104 (R Z2082 u102 102) 104) u112 112),(R (R u104 (R Z2082 u102 102) 104) u112 112)⟩,⟨(R (R Z3121 u92 92) u108 108),Z6931,(R (R Z3121 u92 92) u108 108),(R (R Z3121 u92 92) u108 108)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4581,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1303,(R Z5586 u126 126),Z1303,Z1303⟩,⟨(R u49 Z2512 49),Z6292,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3352,(R Z7095 u92 92),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z518 15),Z4823,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u22 Z1511 22),(R Z5775 u112 112),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u84 Z2688 84),Z6547,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3637,(R Z7251 u82 82),Z3637,Z3637⟩⟩,⟨⟨(R u79 Z746 79),Z4992,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u44 Z1820 44),Z5994,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6755 u82 82),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3842,Z7604,Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4386 u102 102),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1167,(R Z5504 u112 112),Z1167,Z1167⟩,⟨(R u106 Z2171 106),Z6166,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3202 u46 46),(R Z6972 u92 92),(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩,⟨⟨Z349,(R Z4636 u112 112),Z349,Z349⟩,⟨Z1343,Z5630,Z1343,Z1343⟩,⟨(R u113 Z2536 113),(R Z6404 u92 92),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3460,Z7127,Z3460,Z3460⟩⟩,⟨⟨(R u44 Z581 44),(R Z4864 u112 112),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5809 u102 102) u109 109),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2738 113),Z6592,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3677,Z7296,Z3677,Z3677⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R Z5017 u112 112),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R u104 Z1856 104),Z6030,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2946 113),(R Z6828 u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3878,(R Z7677 u92 92),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4456 u112 112),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1254,Z5529,Z1254,Z1254⟩,⟨(R Z2237 u108 108),(R Z6199 u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3254 127),Z6998,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4726 u126 126),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1400,(R Z5713 u112 112),Z1400,Z1400⟩,⟨(R u113 Z2569 113),(R Z6458 u92 92),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3536,(R Z7189 u82 82),Z3536,Z3536⟩⟩,⟨⟨(R u79 (R u78 Z645 78) 79),(R Z4903 u126 126),(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5859 u112 112) u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2800 u102 102) u126 126),Z6670,(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩,⟨Z3730,(R Z7423 u92 92),Z3730,Z3730⟩⟩,⟨⟨(R Z941 u20 20),(R Z5043 u112 112),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z1918 u102 102) u109 109),Z6063,(R (R Z1918 u102 102) u109 109),(R (R Z1918 u102 102) u109 109)⟩,⟨Z3006,Z6881,Z3006,Z3006⟩,⟨(R Z4034 u112 112),Z7732,(R Z4034 u112 112),(R Z4034 u112 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4062,Z7756,(R u1 Z6 1)⟩,⟨(R u84 Z952 84),(R Z5049 u109 109),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1931,Z6070,Z1931,Z1931⟩,⟨(R u63 Z3019 63),Z6888,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z167 u20 20),Z4470,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1262,Z5536,Z1262,Z1262⟩,⟨(R u44 Z2248 44),(R Z6210 u82 82),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3261 127),Z7010,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4738,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1410,(R (R Z5720 u102 102) u109 109),Z1410,Z1410⟩,⟨(R Z2593 u82 82),(R Z6472 u92 92),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3543,(R Z7196 u82 82),Z3543,Z3543⟩⟩,⟨⟨(R u110 (R u78 Z704 78) 110),(R Z4957 u102 102),(R u110 (R u78 Z704 78) 110),(R u110 (R u78 Z704 78) 110)⟩,⟨(R Z1733 u42 42),(R (R (R Z5865 u109 109) u112 112) u126 126),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R (R (R Z2805 u86 86) u102 102) u126 126),Z6708,(R (R (R Z2805 u86 86) u102 102) u126 126),(R (R (R Z2805 u86 86) u102 102) u126 126)⟩,⟨Z3756,(R Z7433 u92 92),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4105 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1070 u86 86),(R Z5439 u112 112),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2015,Z6108,Z2015,Z2015⟩,⟨(R u44 Z3085 44),(R Z6909 u82 82),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4540 u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1292,(R Z5572 u109 109),Z1292,Z1292⟩,⟨(R Z2319 u46 46),Z6250,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3317,(R Z7051 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u106 (R u78 Z492 78) 106),Z4807,(R u106 (R u78 Z492 78) 106),(R u106 (R u78 Z492 78) 106)⟩,⟨Z1494,Z5750,Z1494,Z1494⟩,⟨Z2664,Z6526,Z2664,Z2664⟩,⟨Z3595,(R (R Z7232 u82 82) u92 92),Z3595,Z3595⟩⟩,⟨⟨(R u15 Z729 15),Z4979,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1788,(R Z5963 u82 82),Z1788,Z1788⟩,⟨(R u127 Z2852 127),Z6735,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3799,(R Z7572 u92 92),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4354 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u22 Z1100 22) u24 24),Z5471,(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨(R Z2104 u42 42),Z6139,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3128 63),Z6940,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4604 u102 102) u109 109),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1308,Z5600,Z1308,Z1308⟩,⟨(R u113 Z2525 113),Z6310,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3392,Z7106,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z545 79),Z4832,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u78 Z1529 78),(R Z5787 u126 126),(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨(R u84 Z2693 84),Z6562,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3645,(R Z7262 u82 82),Z3645,Z3645⟩⟩,⟨⟨(R u79 Z751 79),Z5002,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1828,Z6000,Z1828,Z1828⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6780,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,⟨Z3854,(R Z7634 u92 92),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4410,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5510,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u106 Z2182 106),(R Z6176 u82 82),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3238 63),(R Z6980 u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4688,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1367,(R Z5648 u112 112),Z1367,Z1367⟩,⟨(R u49 Z2542 49),Z6416,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3493,Z7143,Z3493,Z3493⟩⟩,⟨⟨Z602,(R Z4879 u112 112),Z602,Z602⟩,⟨Z1629,(R Z5814 u102 102),Z1629,Z1629⟩,⟨Z2750,Z6608,Z2750,Z2750⟩,⟨Z3697,(R Z7334 u92 92),Z3697,Z3697⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5023 u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1871,(R Z6036 u82 82),Z1871,Z1871⟩,⟨Z2965,Z6836,Z2965,Z2965⟩,⟨Z3886,Z7691,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4071,Z7768,(R u1 Z12 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z5053 u112 112) u126 126),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R (R Z1948 u40 40) u46 46),Z6080,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u127 Z3049 127),Z6892,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u84 Z181 84),(R Z4500 u112 112),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1268,Z5540,Z1268,Z1268⟩,⟨(R u44 Z2252 44),(R Z6223 u82 82),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3266 63),Z7034,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4742 u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1447,(R (R Z5724 u102 102) u126 126),Z1447,Z1447⟩,⟨(R u49 Z2610 49),(R Z6486 u92 92),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3560,(R (R Z7215 u82 82) u92 92),Z3560,Z3560⟩⟩,⟨⟨(R u78 Z709 78),Z4964,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R Z1737 u42 42),(R Z5872 u126 126),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u63 Z2814 63),Z6713,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3761,Z7444,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4110,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1075,(R Z5450 u112 112),Z1075,Z1075⟩,⟨(R u104 Z2066 104),Z6120,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u44 Z3091 44),(R Z6916 u82 82),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u65 Z237 65),Z4548,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1296,(R Z5578 u109 109),Z1296,Z1296⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6260,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3324,Z7066,Z3324,Z3324⟩⟩,⟨⟨(R u106 (R u78 Z498 78) 106),Z4813,(R u106 (R u78 Z498 78) 106),(R u106 (R u78 Z498 78) 106)⟩,⟨Z1499,(R (R Z5757 u102 102) u112 112),Z1499,Z1499⟩,⟨(R Z2671 u20 20),Z6534,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3616,(R Z7238 u82 82),Z3616,Z3616⟩⟩,⟨⟨(R u15 Z735 15),Z4983,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1799,Z5978,Z1799,Z1799⟩,⟨Z2870,Z6746,Z2870,Z2870⟩,⟨Z3827,Z7580,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4366 u126 126),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1153 u24 24),(R Z5484 u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2112 106),Z6148,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3163 127),(R Z6959 u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4612 u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1333,(R Z5607 u126 126),Z1333,Z1333⟩,⟨(R u113 Z2529 113),Z6338,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3399,(R Z7116 u92 92),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z556 79),Z4849,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1553,(R (R Z5792 u102 102) u112 112),Z1553,Z1553⟩,⟨(R u49 Z2707 49),Z6570,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3661,(R Z7270 u82 82),Z3661,Z3661⟩⟩,⟨⟨(R u15 Z763 15),(R Z5007 u109 109),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u44 Z1838 44),Z6018,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u49 Z2921 49),Z6784,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3866,(R Z7644 u92 92),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4418 u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5517 u112 112),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u44 Z2192 44),(R (R Z6188 u82 82) u92 92),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u63 Z3247 63),Z6984,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4704 u109 109),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R Z1389 u92 92),(R Z5659 u112 112),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u49 Z2546 49),Z6446,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3500,Z7162,Z3500,Z3500⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4891,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u88 Z1647 88),(R (R Z5828 u109 109) u112 112),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2761,Z6622,Z2761,Z2761⟩,⟨Z3704,Z7386,Z3704,Z3704⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5027 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1885,Z6043,Z1885,Z1885⟩,⟨(R Z2986 u42 42),Z6840,(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z4002,Z7702,Z4002,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4080,Z7806,(R u65 Z20 65)⟩,⟨Z1023,Z5418,Z1023,Z1023⟩,⟨Z1990,Z6094,Z1990,Z1990⟩,⟨(R u127 Z3057 127),Z6900,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u84 Z186 84),Z4516,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1283,(R Z5553 u102 102),Z1283,Z1283⟩,⟨(R u44 Z2262 44),(R Z6228 u82 82),(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨(R u63 Z3270 63),(R Z7038 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z480 u14 14),(R Z4747 u112 112),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1470,(R Z5739 u112 112),Z1470,Z1470⟩,⟨(R u113 Z2624 113),(R Z6492 u92 92),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3577,(R Z7219 u82 82),Z3577,Z3577⟩⟩,⟨⟨(R u110 (R u78 Z713 78) 110),Z4969,(R u110 (R u78 Z713 78) 110),(R u110 (R u78 Z713 78) 110)⟩,⟨(R Z1761 u102 102),Z5890,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u127 Z2834 127),Z6720,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3765,Z7458,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4120 u126 126),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u22 Z1084 22),Z5454,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R u104 (R Z2079 u102 102) 104),Z6126,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R Z3118 u108 108),Z6926,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z247,(R Z4556 u102 102),Z247,Z247⟩,⟨Z1300,(R (R Z5583 u112 112) u126 126),Z1300,Z1300⟩,⟨(R (R Z2478 u40 40) u46 46),Z6286,(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨Z3328,Z7072,Z3328,Z3328⟩⟩,⟨⟨(R u106 (R u78 Z504 78) 106),(R Z4817 u102 102),(R u106 (R u78 Z504 78) 106),(R u106 (R u78 Z504 78) 106)⟩,⟨(R u22 Z1505 22),Z5762,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u84 Z2682 84),Z6539,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3620,(R Z7247 u82 82),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z743 79),Z4989,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1815,Z5990,Z1815,Z1815⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6752 u82 82) u92 92),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3831,Z7596,Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z88,Z4378,Z88,Z88⟩,⟨(R u88 Z1159 88),Z5497,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u110 (R u106 Z2168 106) 110),Z6162,(R u110 (R u106 Z2168 106) 110),(R u110 (R u106 Z2168 106) 110)⟩,⟨Z3199,Z6969,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4620 u102 102) u126 126),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1339 u82 82),(R Z5616 u126 126),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u113 Z2533 113),Z6346,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3417,Z7120,Z3417,Z3417⟩⟩,⟨⟨Z573,Z4857,Z573,Z573⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5803 u102 102) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2731 113),Z6580,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3670,(R Z7291 u82 82),Z3670,Z3670⟩⟩,⟨⟨(R u15 Z767 15),(R Z5011 u126 126),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z1850 104),Z6023,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2935,Z6816,Z2935,Z2935⟩,⟨Z3875,(R Z7659 u92 92),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z139,(R Z4436 u102 102),Z139,Z139⟩,⟨Z1236,Z5521,Z1236,Z1236⟩,⟨Z2230,(R Z6195 u82 82),Z2230,Z2230⟩,⟨(R u127 Z3251 127),Z6991,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4716 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1395,(R (R Z5704 u112 112) u126 126),Z1395,Z1395⟩,⟨(R u49 Z2550 49),(R Z6454 u92 92),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3525,(R Z7173 u82 82),Z3525,Z3525⟩⟩,⟨⟨(R u15 Z630 15),(R Z4899 u112 112),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5855 u109 109),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u22 Z2768 22),Z6663,(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3725,Z7412,Z3725,Z3725⟩⟩,⟨⟨Z935,Z5034,Z935,Z935⟩,⟨Z1896,(R Z6056 u92 92),Z1896,Z1896⟩,⟨Z2995,Z6854,Z2995,Z2995⟩,⟨(R Z4014 u102 102),Z7720,(R Z4014 u102 102),(R Z4014 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4092,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1063,(R Z5427 u112 112),Z1063,Z1063⟩,⟨(R u104 Z2006 104),Z6100,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z3071,(R (R Z6905 u82 82) u92 92),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z201 1),Z4532,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1288,(R (R Z5558 u102 102) u126 126),Z1288,Z1288⟩,⟨(R u44 (R Z2266 u42 42) 44),Z6234,(R u44 (R Z2266 u42 42) 44),(R u44 (R Z2266 u42 42) 44)⟩,⟨(R u63 Z3274 63),(R Z7043 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R (R Z484 u14 14) u42 42),Z4799,(R (R Z484 u14 14) u42 42),(R (R Z484 u14 14) u42 42)⟩,⟨Z1481,(R (R Z5746 u109 109) u126 126),Z1481,Z1481⟩,⟨(R u113 Z2635 113),Z6500,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3589,(R (R Z7227 u82 82) u92 92),Z3589,Z3589⟩⟩,⟨⟨(R u110 (R u78 Z717 78) 110),(R Z4975 u112 112),(R u110 (R u78 Z717 78) 110),(R u110 (R u78 Z717 78) 110)⟩,⟨Z1784,Z5958,Z1784,Z1784⟩,⟨(R u127 Z2846 127),Z6728,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3774,Z7488,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4326,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u22 Z1094 22),Z5462,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2083,Z6132,Z2083,Z2083⟩,⟨(R (R Z3122 u92 92) u108 108),(R Z6934 u92 92),(R (R Z3122 u92 92) u108 108),(R (R Z3122 u92 92) u108 108)⟩⟩,⟨⟨Z300,Z4584,Z300,Z300⟩,⟨Z1304,Z5587,Z1304,Z1304⟩,⟨(R u49 Z2514 49),Z6298,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3355,Z7097,Z3355,Z3355⟩⟩,⟨⟨(R u15 Z531 15),Z4824,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1513,Z5777,Z1513,Z1513⟩,⟨(R u84 Z2689 84),Z6548,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3639,(R Z7254 u82 82),Z3639,Z3639⟩⟩,⟨⟨(R u79 Z747 79),(R Z4993 u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1821,Z5995,Z1821,Z1821⟩,⟨(R u104 Z2897 104),(R Z6756 u82 82),(R u104 Z2897 104),(R u104 Z2897 104)⟩,⟨Z3843,Z7611,Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4388 u102 102),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1168,(R (R Z5505 u112 112) u126 126),Z1168,Z1168⟩,⟨(R u106 Z2172 106),Z6168,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R Z3203 u46 46),(R Z6973 u92 92),(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨Z353,Z4638,Z353,Z353⟩,⟨Z1355,Z5640,Z1355,Z1355⟩,⟨(R u113 Z2537 113),Z6406,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3465,Z7129,Z3465,Z3465⟩⟩,⟨⟨Z582,Z4866,Z582,Z582⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5810 u102 102) u109 109) u126 126),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2739 113),Z6594,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3680,Z7305,Z3680,Z3680⟩⟩,⟨⟨(R u79 (R u78 Z787 78) 79),Z5018,(R u79 (R u78 Z787 78) 79),(R u79 (R u78 Z787 78) 79)⟩,⟨(R u104 Z1857 104),Z6031,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2947 113),Z6829,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3879,(R Z7685 u92 92),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z163,Z4458,Z163,Z163⟩,⟨Z1256,(R Z5531 u126 126),Z1256,Z1256⟩,⟨(R Z2238 u108 108),(R Z6200 u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3256 127),Z6999,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4730 u126 126),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1401,Z5715,Z1401,Z1401⟩,⟨(R u113 Z2570 113),(R Z6459 u92 92),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3538,(R (R Z7190 u82 82) u92 92),Z3538,Z3538⟩⟩,⟨⟨(R u79 (R u78 Z646 78) 79),Z4952,(R u79 (R u78 Z646 78) 79),(R u79 (R u78 Z646 78) 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5860,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2801 u86 86) u126 126),Z6702,(R (R Z2801 u86 86) u126 126),(R (R Z2801 u86 86) u126 126)⟩,⟨Z3732,(R Z7424 u92 92),Z3732,Z3732⟩⟩,⟨⟨(R u84 Z948 84),Z5044,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1919 u102 102) u109 109),Z6064,(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u106 Z3007 106),Z6883,(R u106 Z3007 106),(R u106 Z3007 106)⟩,⟨Z4038,Z7733,Z4038,Z4038⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26855 ok26855)
