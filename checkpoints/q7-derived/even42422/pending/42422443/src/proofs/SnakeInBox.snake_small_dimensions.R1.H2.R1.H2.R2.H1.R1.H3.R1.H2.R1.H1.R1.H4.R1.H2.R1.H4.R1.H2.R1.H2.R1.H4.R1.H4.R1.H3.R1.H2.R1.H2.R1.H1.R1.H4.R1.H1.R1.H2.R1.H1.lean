import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s20830 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8855274920576303972398) (lf 57349) (lf 57349)) (node (lf 1053944579064422538) (lf 1004423675128807474) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 48934106587207) (lf 909835983359918150) (lf 48934106587207) (lf 48934106587207)) (lf 3178789)) (node (node (lf 13624500363) (lf 123158187999296) (lf 13624500363) (lf 13624500363)) (node (lf 9076653869361651826838) (lf 122609103339594) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 843877) (lf 3309929)) (node (node (lf 14429905047) (lf 9150666047623862812768) (lf 14429905047) (lf 14429905047)) (node (lf 1153027620231151800) (lf 936823496532164616) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16040911023) (lf 8855364976076177129488)) (node (node (lf 15100813457) (lf 1004411579561197604) (lf 15100813457) (lf 15100813457)) (node (lf 1080987069898670224) (lf 6936804525309719674918) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 16846119099) (lf 8855274917277769089064))) (node (node (node (lf 2483101701) (lf 9298239972726016966702) (lf 2483101701) (lf 2483101701)) (node (lf 3154468903) (lf 122607895412792) (lf 3154468903) (lf 3154468903)) (lf 14564384981) (lf 3424567)) (node (node (lf 11745239183) (lf 136353267253326) (lf 11745239183) (lf 11745239183)) (node (lf 1531963) (lf 1004423677276291154) (lf 1531963) (lf 1531963)) (lf 7047258149) (lf 3449251)) (node (node (lf 10537361547) (lf 1004403881100640264) (lf 10537361547) (lf 10537361547)) (node (lf 1468229559387742214) (lf 747687705076613156) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 1990771) (lf 8855211860285916020764)) (node (node (lf 96218610196615) (lf 860285396503117862) (lf 96218610196615) (lf 96218610196615)) (node (lf 1089988771796639890) (lf 6936804527508742930474) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 2105591) (lf 9298239969427482083368))) (node (node (node (lf 2617319431) (lf 1753174) (lf 2617319431) (lf 2617319431)) (node (lf 7583686697) (lf 909834889686761540) (lf 7583686697) (lf 7583686697)) (lf 51133398294557) (lf 3162439)) (node (node (lf 5570453523) (lf 131956428636256) (lf 5570453523) (lf 5570453523)) (node (lf 35738221912093) (lf 134153237332072) (lf 35738221912093) (lf 35738221912093)) (lf 6912794663) (lf 8855193839290336739344)) (node (node (lf 12684861589) (lf 105012488142856) (lf 12684861589) (lf 12684861589)) (node (lf 1663173) (lf 7674692301558441803812) (lf 1663173) (lf 1663173)) (lf 139104933028069) (lf 131951865233436)) (node (node (lf 57727112241161) (lf 1004421475300212774) (lf 57727112241161) (lf 57727112241161)) (node (lf 64327403610181) (lf 7231970454783723536440) (lf 64327403610181) (lf 64327403610181)) (lf 8658067553) (lf 7600923344060025405484))) (node (node (node (lf 1188972292932182022) (lf 131955757547606) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 1378164162030886930) (lf 936857586962661446) (lf 1378164162030886930) (lf 1378164162030886930)) (lf 778319) (lf 3318163)) (node (node (lf 1243039678521843716) (lf 9298122900026426048596) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 1135011022429847708) (lf 765686710423339016) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 7315742763) (lf 1179664)) (node (node (lf 1826967) (lf 1004423673115541524) (lf 1826967) (lf 1826967)) (node (lf 8781650092566125297806) (lf 8117477209723059650596) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 70926621122665) (lf 8043555127638289121320)) (node (node (lf 101166412513444) (lf 1004423674591936554) (lf 101166412513444) (lf 101166412513444)) (node (lf 134704470319253) (lf 909830486070214716) (lf 134704470319253) (lf 134704470319253)) (lf 3285391) (lf 9298140892434703007788)))) (node (node (node (node (lf 155655) (lf 9150449847353957941294) (lf 155655) (lf 155655)) (node (lf 7315234859) (lf 122607492759602) (lf 7315234859) (lf 7315234859)) (node (lf 103367511432038939215151126) (lf 114356457898064) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3309861)) (node (node (lf 10537279621) (lf 8855365002464456196160) (lf 10537279621) (lf 10537279621)) (node (lf 1405158271937331240) (lf 945870283775557712) (lf 1405158271937331240) (lf 1405158271937331240)) (lf 1594336947366314084) (lf 3244397)) (node (node (lf 14564139157) (lf 122608834625599) (lf 14564139157) (lf 14564139157)) (node (lf 1613893) (lf 9003001974662858768392) (lf 1613893) (lf 1613893)) (lf 70926084186217) (lf 8043744265628499492880)) (node (node (lf 10773348923201055662084) (lf 1004417077119418404) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 63228026200147) (lf 8117414160427787976742) (lf 63228026200147) (lf 63228026200147)) (lf 68727329366109) (lf 8855301938875533361192))) (node (node (node (lf 4630814725) (lf 1523770) (lf 4630814725) (lf 4630814725)) (node (lf 131403384971407) (lf 1004411581171810364) (lf 131403384971407) (lf 131403384971407)) (lf 1117015867454570708) (lf 3391803)) (node (node (lf 13892968591) (lf 131955623329876) (lf 13892968591) (lf 13892968591)) (node (lf 103916399583387) (lf 1099000918718709842) (lf 103916399583387) (lf 103916399583387)) (lf 7852564549) (lf 3416479)) (node (node (lf 14698111123) (lf 1004410478170505224) (lf 14698111123) (lf 14698111123)) (node (lf 126458200121478) (lf 7305676355290286866468) (lf 126458200121478) (lf 126458200121478)) (lf 7718199347) (lf 105563585773596)) (node (node (lf 1035927981531660455) (lf 860290894061338662) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 48933972369477) (lf 8117414162626811232298) (lf 48933972369477) (lf 48933972369477)) (lf 2056431) (lf 8855220876281263800364))) (node (node (node (lf 9597689991) (lf 2031736) (lf 9597689991) (lf 9597689991)) (node (lf 4362444841) (lf 1004418178778546244) (lf 4362444841) (lf 4362444841)) (lf 68725987057693) (lf 3162443)) (node (node (lf 14161191059) (lf 138554572243056) (lf 14161191059) (lf 14161191059)) (node (lf 106115557187757) (lf 6272631650169745866760) (lf 106115557187757) (lf 106115557187757)) (lf 16577781927) (lf 6862963493724590800912)) (node (node (lf 8117414157133615939732) (lf 860277698713649172) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1810641) (lf 846766896878944292) (lf 1810641) (lf 1810641)) (lf 1135043461982863572) (lf 9298113862040845713436)) (node (node (lf 31338833158153) (lf 122606687420454) (lf 31338833158153) (lf 31338833158153)) (node (lf 51132995510293) (lf 936849884542795832) (lf 51132995510293) (lf 51132995510293)) (lf 8657838145) (lf 9150449846254446313516))) (node (node (node (lf 11342520455) (lf 131956428636256) (lf 11342520455) (lf 11342520455)) (node (lf 133053390700723) (lf 1004423676470984774) (lf 133053390700723) (lf 133053390700723)) (lf 1827023) (lf 3473761)) (node (node (lf 14295474325) (lf 9298167936022699835476) (lf 14295474325) (lf 14295474325)) (node (lf 516151) (lf 7231970428395444469768) (lf 516151) (lf 516151)) (lf 15772246187) (lf 123154966773776)) (node (node (lf 2214830097) (lf 1099000914557960212) (lf 2214830097) (lf 2214830097)) (node (lf 62128917192783) (lf 936838889694953508) (lf 62128917192783) (lf 62128917192783)) (lf 70926621024345) (lf 95668786282536)) (node (node (lf 101166412497032) (lf 122606955888682) (lf 101166412497032) (lf 101166412497032)) (node (lf 134704738771141) (lf 990895279094595644) (lf 134704738771141) (lf 134704738771141)) (lf 3211529) (lf 9298276000423524368428)))) (node (node (node (node (lf 1138821) (lf 123156980039726) (lf 1138821) (lf 1138821)) (node (lf 7315234853) (lf 1004411580903374904) (lf 7315234853) (lf 7315234853)) (node (lf 9076798002144061472918) (lf 1098999263142936668) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3309863)) (node (node (lf 1417361) (lf 9150666030031676768320) (lf 1417361) (lf 1417361)) (node (lf 136902151184567) (lf 1004423677142073424) (lf 136902151184567) (lf 136902151184567)) (lf 1925351) (lf 3457393)) (node (node (lf 972865490509791368) (lf 1004392885984198664) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1459221260487139332) (lf 7231862348601457147924) (lf 1459221260487139332) (lf 1459221260487139332)) (lf 7584161873) (lf 9298239956233342550032)) (node (node (lf 94569275629700) (lf 990896932388569124) (lf 94569275629700) (lf 94569275629700)) (node (lf 12470512451469814947858) (lf 882796793678037030) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 114852675792889672658288700) (lf 131952670539816))) (node (node (node (lf 13221568645) (lf 116561118134336) (lf 13221568645) (lf 13221568645)) (node (lf 1071961176664260750) (lf 1004418178241675324) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 9224371956933029675210) (lf 3506497)) (node (node (lf 14026940559) (lf 123159664394326) (lf 14026940559) (lf 14026940559)) (node (lf 9224227824150620029082) (lf 1099000919121363032) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 16443547813) (lf 3473791)) (node (node (lf 1286173) (lf 1004413776705437704) (lf 1286173) (lf 1286173)) (node (lf 50033081278475) (lf 765702103854563364) (lf 50033081278475) (lf 50033081278475)) (lf 16309182643) (lf 119857237147676)) (node (node (lf 1384489) (lf 891817740720455718) (lf 1384489) (lf 1384489)) (node (lf 64327672045651) (lf 882798992701292586) (lf 64327672045651) (lf 64327672045651)) (lf 2023647) (lf 1409068))) (node (node (node (lf 11208351879) (lf 119860592590926) (lf 11208351879) (lf 11208351879)) (node (lf 7583834157) (lf 107764958167108) (lf 7583834157) (lf 7583834157)) (lf 15101305045) (lf 3342667)) (node (node (lf 14161240211) (lf 8043744299713359953998) (lf 14161240211) (lf 14161240211)) (node (lf 139100906021037) (lf 8117306057544056471560) (lf 139100906021037) (lf 139100906021037)) (lf 66528037642281) (lf 8855211853688846254096)) (node (node (lf 1319055) (lf 1004396185324437524) (lf 1319055) (lf 1319055)) (node (lf 44535523139655) (lf 7748515306650433257508) (lf 44535523139655) (lf 44535523139655)) (lf 8121147479) (lf 8855446047466539712540)) (node (node (lf 7046897705) (lf 1099000915765919782) (lf 7046897705) (lf 7046897705)) (node (lf 119311307530437) (lf 1098979471933669432) (lf 119311307530437) (lf 119311307530437)) (lf 17249018049) (lf 131952938975276))) (node (node (node (lf 11342585993) (lf 9150666024534118629430) (lf 11342585993) (lf 11342585993)) (node (lf 1499191) (lf 122608834936902) (lf 1499191) (lf 1499191)) (lf 53332555800609) (lf 3162467)) (node (node (lf 1237139) (lf 9298140915524447191126) (lf 1237139) (lf 1237139)) (node (lf 1564855) (lf 846751503716155400) (lf 1564855) (lf 1564855)) (lf 13429788191944845590572) (lf 8855301925681393827856)) (node (node (lf 6510092321) (lf 860285396368900132) (lf 6510092321) (lf 6510092321)) (node (lf 1513271052884099088) (lf 972867686713983012) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 1153058410315284696) (lf 8855220874082240544808)) (node (node (lf 102816082665643) (lf 1004410480989077554) (lf 102816082665643) (lf 102816082665643)) (node (lf 121510330671253) (lf 1098981670956924988) (lf 121510330671253) (lf 121510330671253)) (lf 3178773) (lf 1425454)))) (node (node (node (node (lf 1204363) (lf 8855392014166615818286) (lf 1204363) (lf 1204363)) (node (lf 12684992683) (lf 972882535221231672) (lf 12684992683) (lf 12684992683)) (lf 66526426882133) (lf 3326251)) (node (node (lf 5301739535) (lf 117661569302606) (lf 5301739535) (lf 5301739535)) (node (lf 136902151184553) (lf 122609506025552) (lf 136902151184553) (lf 136902151184553)) (lf 1876069) (lf 3309941)) (node (node (lf 972878685320413320) (lf 1004396184519131144) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1630279) (lf 846758101054357524) (lf 1630279) (lf 1630279)) (lf 16175186128) (lf 8855193845887406506012)) (node (node (lf 1368103) (lf 105014367191076) (lf 1368103) (lf 1368103)) (node (lf 118211795902611) (lf 990883184735125542) (lf 118211795902611) (lf 118211795902611)) (lf 1153060609606779068) (lf 9150539916047970631720))) (node (node (node (lf 11074183301) (lf 131954281152576) (lf 11074183301) (lf 11074183301)) (node (lf 3154485265) (lf 122608163848252) (lf 3154485265) (lf 3154485265)) (lf 53332555817045) (lf 3227973)) (node (node (lf 936836693155233928) (lf 123159932829786) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 35738222026781) (lf 7248609343) (lf 35738222026781) (lf 35738222026781)) (lf 7449944167) (lf 6346436645261274316816)) (node (node (lf 10537361557) (lf 1004421473286946824) (lf 10537361557) (lf 10537361557)) (node (lf 15772377291) (lf 828752498637864996) (lf 15772377291) (lf 15772377291)) (lf 112434676557187077582389332) (lf 9298023790048298139676)) (node (node (lf 3825541159) (lf 1004417077253636134) (lf 3825541159) (lf 3825541159)) (node (lf 64327135158293) (lf 936842188229836842) (lf 64327135158293) (lf 64327135158293)) (lf 1827007) (lf 7084387488397454164012))) (node (node (node (lf 1122313) (lf 123159530176596) (lf 1122313) (lf 1122313)) (node (lf 7583637521) (lf 1098986074036666436) (lf 7583637521) (lf 7583637521)) (lf 9298167940976811344028) (lf 3277139)) (node (node (lf 10182981046450943836164) (lf 9150666037728258162766) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 139100905906333) (lf 8117315064743311228936) (lf 139100905906333) (lf 139100905906333)) (lf 13282196222757368004648) (lf 95667175669776)) (node (node (lf 1269903) (lf 1004411578487455764) (lf 1269903) (lf 1269903)) (node (lf 43435743043599) (lf 8117459195324550135844) (lf 43435743043599) (lf 43435743043599)) (lf 16577650871) (lf 94569274638376)) (node (node (lf 92919941079177) (lf 1004410480452206634) (lf 92919941079177) (lf 92919941079177)) (node (lf 134705007206611) (lf 882808888037507132) (lf 134705007206611) (lf 134705007206611)) (lf 3162371) (lf 8265105209906579554348))) (node (node (node (lf 1269899) (lf 8855364999165921312826) (lf 1269899) (lf 1269899)) (node (lf 93696104730989123407757334) (lf 1004418179181199434) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 123709890961617) (lf 3342691)) (node (node (lf 12282159251) (lf 8855446081551400173658) (lf 12282159251) (lf 12282159251)) (node (lf 96718788228421268288241696) (lf 891787500258377736) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 16175194343) (lf 117657408552976)) (node (node (lf 15100813469) (lf 860290893927120932) (lf 15100813469) (lf 15100813469)) (node (lf 132505178595473) (lf 1098968476817358884) (lf 132505178595473) (lf 132505178595473)) (lf 8389615675) (lf 117659019165736)) (node (node (lf 837765199746654346) (lf 936853737799548978) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 9002984002601856041108) (lf 990899677409542212) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3326229) (lf 131953073193006))))) (node (node (node (node (node (lf 90117) (lf 105564793733166) (lf 90117) (lf 90117)) (node (lf 1417261) (lf 105015306682418) (lf 1417261) (lf 1417261)) (node (lf 65426915254343) (lf 909835983628353606) (lf 65426915254343) (lf 65426915254343)) (lf 3195173)) (node (node (lf 10537279627) (lf 131954281152576) (lf 10537279627) (lf 10537279627)) (node (lf 1515577) (lf 111063493083210) (lf 1515577) (lf 1515577)) (lf 876647) (lf 3342697)) (node (node (lf 12416376969) (lf 9298240000213807661152) (lf 12416376969) (lf 12416376969)) (node (lf 9445602264933595545760) (lf 9002947931467330224136) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 16040714415) (lf 9150512881256066826256)) (node (node (lf 15101075617) (lf 909832139095752740) (lf 15101075617) (lf 15101075617)) (node (lf 1728595) (lf 7231970444888118886438) (lf 1728595) (lf 1728595)) (lf 2072701) (lf 105564391079976))) (node (node (node (lf 4630585349) (lf 105565330604086) (lf 4630585349) (lf 4630585349)) (node (lf 91277957943849737030778894) (lf 1099000916973879352) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 16711885015) (lf 3506487)) (node (node (lf 13892722831) (lf 117661971955796) (lf 13892722831) (lf 13892722831)) (node (lf 33539064487979) (lf 115461539561554) (lf 33539064487979) (lf 33539064487979)) (lf 7852630117) (lf 3187075)) (node (node (lf 12550643867) (lf 860290892048072712) (lf 12550643867) (lf 12550643867)) (node (lf 126458200178887) (lf 747687705345048612) (lf 126458200178887) (lf 126458200178887)) (lf 7852679251) (lf 9297933718055750565916)) (node (node (lf 127005338443943) (lf 1004400584578973734) (lf 127005338443943) (lf 127005338443943)) (node (lf 1089990970954113170) (lf 828755797172748330) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 2105583) (lf 95669054717996))) (node (node (node (lf 4764803079) (lf 1785946) (lf 4764803079) (lf 4764803079)) (node (lf 4362461201) (lf 1004413780731969604) (lf 4362461201) (lf 4362461201)) (lf 68725718605853) (lf 3211591)) (node (node (lf 10134659219) (lf 136354475212896) (lf 10134659219) (lf 10134659219)) (node (lf 68723839311917) (lf 134155384815720) (lf 68723839311917) (lf 68723839311917)) (lf 16040911047) (lf 9297915697060171284496)) (node (node (lf 14832345237) (lf 122604674187272) (lf 14832345237) (lf 14832345237)) (node (lf 1810635) (lf 7748479277853414228004) (lf 1810635) (lf 1810635)) (lf 139104933028053) (lf 136349911810076)) (node (node (lf 3825541157) (lf 990896932522786854) (lf 3825541157) (lf 3825541157)) (node (lf 48933972254741) (lf 846777892263657528) (lf 48933972254741) (lf 48933972254741)) (lf 8658067521) (lf 7822284272944942678060))) (node (node (node (lf 1188972292932182020) (lf 123159932829786) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 102816619585683) (lf 1004417079401119814) (lf 102816619585683) (lf 102816619585683)) (lf 1843423) (lf 3375457)) (node (node (lf 10537312403) (lf 8265123246295321624660) (lf 10537312403) (lf 10537312403)) (node (lf 1135012671898615964) (lf 765686710691774472) (lf 1135012671898615964) (lf 1135012671898615964)) (lf 7181262891) (lf 116557896908816)) (node (node (lf 1564815) (lf 122605479460884) (lf 1564815) (lf 1564815)) (node (lf 8781650092566125265038) (lf 909817291930681380) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 66528306077785) (lf 8264916056523206393896)) (node (node (lf 92919873962120) (lf 105014769811498) (lf 92919873962120) (lf 92919873962120)) (node (lf 121510599237829) (lf 936852083566051388) (lf 121510599237829) (lf 121510599237829)) (lf 3318163) (lf 8855446056262632734764)))) (node (node (node (node (lf 155659) (lf 9298023799943902789678) (lf 155659) (lf 155659)) (node (lf 59926403964965) (lf 1099000916571226162) (lf 59926403964965) (lf 59926403964965)) (node (lf 103367511432038939215052822) (lf 1098992666073170000) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3326245)) (node (node (lf 1187973) (lf 8265105220901695832128) (lf 1187973) (lf 1187973)) (node (lf 1405189058262908968) (lf 1004418179583852624) (lf 1405189058262908968) (lf 1405189058262908968)) (lf 1892581) (lf 3309933)) (node (node (lf 12416458889) (lf 122610042732607) (lf 12416458889) (lf 12416458889)) (node (lf 178127595274309) (lf 74774039298056) (lf 178127595274309) (lf 178127595274309)) (lf 62129722695761) (lf 9298140877041540218896)) (node (node (lf 1315106069458231300) (lf 945860936114782244) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 63228026216531) (lf 846767996390572070) (lf 63228026216531) (lf 63228026216531)) (lf 68727329366077) (lf 9298023796645367906344))) (node (node (node (lf 1122437) (lf 131953878499386) (lf 1122437) (lf 1122437)) (node (lf 131403384938639) (lf 1004413780195098684) (lf 131403384938639) (lf 131403384938639)) (lf 51133398278219) (lf 3522875)) (node (node (lf 1187857) (lf 136353669906516) (lf 1187857) (lf 1187857)) (node (lf 138001394393259) (lf 1004423677678944344) (lf 138001394393259) (lf 138001394393259)) (lf 7852564517) (lf 3359103)) (node (node (lf 12550627467) (lf 891817738707189768) (lf 12550627467) (lf 12550627467)) (node (lf 1035945575865442438) (lf 7674611236765148987428) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 16846332147) (lf 1277980)) (node (node (lf 1035923583082487942) (lf 1004406082137194534) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 64327403610195) (lf 846770195413827626) (lf 64327403610195) (lf 64327403610195)) (lf 2056415) (lf 100067101294636))) (node (node (node (lf 10134560903) (lf 2064508) (lf 10134560903) (lf 10134560903)) (node (lf 3020234769) (lf 1004421477313478724) (lf 3020234769) (lf 3020234769)) (lf 68725718556701) (lf 3195211)) (node (node (lf 12013723795) (lf 138555109113976) (lf 12013723795) (lf 12013723795)) (node (lf 106115557187741) (lf 6789140484234552836104) (lf 106115557187741) (lf 106115557187741)) (lf 15503777959) (lf 7084324422609508073488)) (node (node (lf 86441664369572614215221262) (lf 1004392886789505044) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1810629) (lf 846766897147379748) (lf 1810629) (lf 1810629)) (lf 1117027414004498644) (lf 8043744272225569259548)) (node (node (lf 57728185999397) (lf 105014501408806) (lf 57728185999397) (lf 57728185999397)) (node (lf 64327672045589) (lf 936849884811231288) (lf 64327672045589) (lf 64327672045589)) (lf 17249050865) (lf 9298023798844391161900))) (node (node (node (lf 9731907717) (lf 138553498501216) (lf 9731907717) (lf 9731907717)) (node (lf 133053122240658) (lf 108864469794886) (lf 133053122240658) (lf 133053122240658)) (lf 1843297) (lf 3490145)) (node (node (lf 14295408773) (lf 9298239993616737894484) (lf 14295408773) (lf 14295408773)) (node (lf 516143) (lf 7453331357280361742344) (lf 516143) (lf 516143)) (lf 68727060930605) (lf 131951059927056)) (node (node (lf 4362346525) (lf 860278799299035172) (lf 4362346525) (lf 4362346525)) (node (lf 53331750412305) (lf 9002947946860493013028) (lf 53331750412305) (lf 53331750412305)) (lf 66527500640313) (lf 7084333443002902364200)) (node (node (lf 1400875) (lf 1004403883919212594) (lf 1400875) (lf 1400875)) (node (lf 119311307415701) (lf 990895279363031100) (lf 119311307415701) (lf 119311307415701)) (lf 3293449) (lf 100067235512366)))) (node (node (node (node (lf 1204357) (lf 131953073193006) (lf 1204357) (lf 1204357)) (node (lf 7315365933) (lf 1004413779926663224) (lf 7315365933) (lf 7315365933)) (node (lf 9076798001593970114710) (lf 134148204101736) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326247)) (node (node (lf 1417373) (lf 9298239982621621616704) (lf 1417373) (lf 1417373)) (node (lf 12416639145) (lf 114362027933776) (lf 12416639145) (lf 12416639145)) (lf 1990887) (lf 3482023)) (node (node (lf 972878685320429716) (lf 860278797419986952) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1459221260487139332) (lf 7748371182666264117268) (lf 1459221260487139332) (lf 1459221260487139332)) (lf 111225898279995991999184976) (lf 6346436651858344083484)) (node (node (lf 1026915284316102788) (lf 1004423674189283364) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 12470512453668838203410) (lf 891803992932794406) (lf 12470512453668838203410) (lf 12470512453668838203410)) (lf 139104664395965) (lf 136350717116456))) (node (node (node (lf 1220741) (lf 117660629778496) (lf 1220741) (lf 1220741)) (node (lf 1071961176664227982) (lf 1004421476776607804) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 8191345281055680184474) (lf 3547567)) (node (node (lf 10805715081) (lf 131955757547606) (lf 10805715081) (lf 10805715081)) (node (lf 9224227824150619963546) (lf 122610311299164) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 15369543845) (lf 3506559)) (node (node (lf 51131384569877) (lf 936853734980976648) (lf 51131384569877) (lf 51131384569877)) (node (lf 58829174300683) (lf 801730900873592868) (lf 58829174300683) (lf 58829174300683)) (lf 9224480056519836713138) (lf 131951865233436)) (node (node (lf 2751782949) (lf 1004411579695415334) (lf 2751782949) (lf 2751782949)) (node (lf 51132995624981) (lf 891806191687614506) (lf 51132995624981) (lf 51132995624981)) (lf 2023615) (lf 116559775957036))) (node (node (node (lf 13355835527) (lf 131955220676686) (lf 13355835527) (lf 13355835527)) (node (lf 7583670289) (lf 122608700686404) (lf 7583670289) (lf 7583670289)) (lf 16980386013) (lf 3342673)) (node (node (lf 14161436819) (lf 8855401038958056620110) (lf 14161436819) (lf 14161436819)) (node (lf 139100906021021) (lf 738665112659066888) (lf 139100906021021) (lf 139100906021021)) (lf 13282196226605860044900) (lf 9150359758868735950864)) (node (node (lf 1564833) (lf 1004400583371014164) (lf 1564833) (lf 1564833)) (node (lf 61028331806791) (lf 8117450188125295378468) (lf 61028331806791) (lf 61028331806791)) (lf 8121147447) (lf 9298167905236374257692)) (node (node (lf 7046766601) (lf 860285396771553322) (lf 7046766601) (lf 7046766601)) (node (lf 134704738771155) (lf 7453367414664683094076) (lf 134704738771155) (lf 134704738771155)) (lf 17248952545) (lf 138550008840236))) (node (node (node (lf 756683911430455428) (lf 105565599039546) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 31339772796967) (lf 1099000917913403462) (lf 31339772796967) (lf 31339772796967)) (lf 106390194929471084095537184) (lf 3195235)) (node (node (lf 1237127) (lf 8855446079352376918102) (lf 1237127) (lf 1237127)) (node (lf 1564847) (lf 846751503984590856) (lf 1564847) (lf 1564847)) (lf 1957999) (lf 9150449830861283524624)) (node (node (lf 1319069) (lf 1004400584444756004) (lf 1319069) (lf 1319069)) (node (lf 16174948559) (lf 990882084955062308) (lf 16174948559) (lf 16174948559)) (lf 1153058410315284664) (lf 100066832859176)) (node (node (lf 96218878664843) (lf 891817741525762098) (lf 96218878664843) (lf 96218878664843)) (node (lf 134705007206549) (lf 936856481612562500) (lf 134705007206549) (lf 134705007206549)) (lf 3195157) (lf 113261375242286)))) (node (node (node (node (lf 80273610948740) (lf 8855419035764380090414) (lf 80273610948740) (lf 80273610948740)) (node (lf 12684992677) (lf 1004421476508172344) (lf 12684992677) (lf 12684992677)) (lf 66526963769431) (lf 3359023)) (node (node (lf 5301723147) (lf 119860592590926) (lf 5301723147) (lf 5301723147)) (node (lf 16711688377) (lf 1098992671106433104) (lf 16711688377) (lf 16711688377)) (lf 7315726437) (lf 3342709)) (node (node (lf 3959660571) (lf 860285394489851912) (lf 3959660571) (lf 3959660571)) (node (lf 56630687948871) (lf 6936723459416915230756) (lf 56630687948871) (lf 56630687948871)) (lf 140753663541456) (lf 94568469331996)) (node (node (lf 10847144907794660253702) (lf 122606553235492) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 120410819158163) (lf 9003001991155533185062) (lf 120410819158163) (lf 120410819158163)) (lf 1007735) (lf 8265105207707556298792))) (node (node (node (lf 13221666949) (lf 138551351017536) (lf 13221666949) (lf 13221666949)) (node (lf 7583686701) (lf 1099000917242314812) (lf 7583686701) (lf 7583686701)) (lf 68725987057755) (lf 3260741)) (node (node (lf 1204243) (lf 131956025983066) (lf 1204243) (lf 1204243)) (node (lf 68723839311931) (lf 12818677864) (lf 68723839311931) (lf 68723839311931)) (lf 7986815079) (lf 6420223621556246741008)) (node (node (lf 12684861595) (lf 1004423672310235144) (lf 12684861595) (lf 12684861595)) (node (lf 1053962173398212746) (lf 7231970443788607258660) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 13724918087124272316500) (lf 117658213859356)) (node (node (lf 2751782921) (lf 945860936248999974) (lf 2751782921) (lf 2751782921)) (node (lf 51133264076869) (lf 93465736970282) (lf 51133264076869) (lf 51133264076869)) (lf 9445859000902036996286) (lf 8855274919476792344620))) (node (node (node (lf 1188959098322862084) (lf 138552693194836) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 7583834129) (lf 1099000917779185732) (lf 7583834129) (lf 7583834129)) (lf 1826911) (lf 3424599)) (node (node (lf 1243039678521843730) (lf 9298239990318203011150) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 864795044787617948) (lf 747672312182259720) (lf 864795044787617948) (lf 864795044787617948)) (lf 13282196226605860028456) (lf 8855220860888101011472)) (node (node (lf 1826971) (lf 1004413777510744084) (lf 1826971) (lf 1826971)) (node (lf 131405666967751) (lf 891802893152731172) (lf 131405666967751) (lf 131405666967751)) (lf 9150697582724241866934) (lf 6862963506918730334248)) (node (node (lf 101716168335497) (lf 1004411579963850794) (lf 101716168335497) (lf 101716168335497)) (node (lf 121510330785941) (lf 882808888305942588) (lf 121510330785941) (lf 121510330785941)) (lf 3187075) (lf 8855401020266358947884))) (node (node (node (lf 1400971) (lf 9298239979323086733370) (lf 1400971) (lf 1400971)) (node (lf 101717107957927) (lf 1004421477716131914) (lf 101717107957927) (lf 101717107957927)) (lf 9445746397716005191840) (lf 3178857)) (node (node (lf 14429642899) (lf 9298167939321234718810) (lf 14429642899) (lf 14429642899)) (node (lf 106115557171361) (lf 909801898499457032) (lf 106115557171361) (lf 106115557171361)) (lf 16175194319) (lf 123154966773776)) (node (node (lf 1319057) (lf 882810541331480612) (lf 1319057) (lf 1319057)) (node (lf 16175079633) (lf 1098968476817391652) (lf 16175079633) (lf 16175079633)) (lf 8255332443) (lf 119858042454056)) (node (node (lf 1053944579064430763) (lf 1004417078058942514) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 9003002017000365523092) (lf 9003002007648207601732) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3391773) (lf 138550143057966))))) (node (node (node (node (node (lf 155653) (lf 7896071250339426730030) (lf 155653) (lf 155653)) (node (lf 3020251173) (lf 122607492726834) (lf 3020251173) (lf 3020251173)) (node (lf 48934106488855) (lf 936857581392625734) (lf 48934106488855) (lf 48934106488855)) (lf 3227941)) (node (node (lf 1187979) (lf 136352327729216) (lf 1187979) (lf 1187979)) (node (lf 66524816023607) (lf 122609103372362) (lf 66524816023607) (lf 66524816023607)) (lf 942183) (lf 3178861)) (node (node (lf 12416360585) (lf 9298276037806919712880) (lf 12416360585) (lf 12416360585)) (node (lf 1153027620231151776) (lf 990866691792273416) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 8855513644349823500462) (lf 8043735258429244735504)) (node (node (lf 1351717) (lf 1004413778584485924) (lf 1351717) (lf 1351717)) (node (lf 50033618231379) (lf 7453331373773036159014) (lf 50033618231379) (lf 50033618231379)) (lf 68727732084797) (lf 7600923341861002149928))) (node (node (node (lf 2483200005) (lf 1490998) (lf 2483200005) (lf 2483200005)) (node (lf 96218744414351) (lf 882810542942093372) (lf 96218744414351) (lf 96218744414351)) (lf 15101272277) (lf 3277113)) (node (node (lf 11745222795) (lf 119860995244116) (lf 11745222795) (lf 11745222795)) (node (lf 94905178124558541550600218) (lf 122609640210514) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 7315693637) (lf 3219847)) (node (node (lf 14698127515) (lf 1004406080123928584) (lf 14698127515) (lf 14698127515)) (node (lf 117661570228358) (lf 6936741473815424745508) (lf 117661570228358) (lf 117661570228358)) (lf 7852679219) (lf 95667980976156)) (node (node (lf 100617059360903) (lf 860288695038050342) (lf 100617059360903) (lf 100617059360903)) (node (lf 1744981) (lf 7231970447087142141994) (lf 1744981) (lf 1744981)) (lf 2105567) (lf 7084333445201925619756))) (node (node (node (lf 4764917767) (lf 1835104) (lf 4764917767) (lf 4764917767)) (node (lf 7583834159) (lf 936856487451033668) (lf 7583834159) (lf 7583834159)) (lf 68725987057749) (lf 3227975)) (node (node (lf 10403094675) (lf 138553498501216) (lf 10403094675) (lf 10403094675)) (node (lf 68723839311901) (lf 134155384815724) (lf 68723839311901) (lf 68723839311901)) (lf 16040911015) (lf 6420241635954756255760)) (node (node (lf 121508719730837) (lf 1098983321566609416) (lf 121508719730837) (lf 121508719730837)) (node (lf 14832771269) (lf 7969840206738331500580) (lf 14832771269) (lf 14832771269)) (lf 139104664461525) (lf 138548935098396)) (node (node (lf 2751766537) (lf 1004423674323501094) (lf 2751766537) (lf 2751766537)) (node (lf 64327403610133) (lf 7748515317645549535288) (lf 64327403610133) (lf 64327403610133)) (lf 8658034785) (lf 8265006130714777223212))) (node (node (node (lf 9731907719) (lf 131956025983066) (lf 9731907719) (lf 9731907719)) (node (lf 133603213631667) (lf 1004418178912763974) (lf 133603213631667) (lf 133603213631667)) (lf 1827035) (lf 3408225)) (node (node (lf 14295408787) (lf 8855419056655101018196) (lf 14295408787) (lf 14295408787)) (node (lf 532543) (lf 7674647250169005228040) (lf 532543) (lf 532543)) (lf 16040943787) (lf 117657408552976)) (node (node (lf 1826959) (lf 105013293449236) (lf 1826959) (lf 1826959)) (node (lf 8781650092016033906830) (lf 8117504231320823922724) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 66528306077753) (lf 8855211866882985787432)) (node (node (lf 828755251310133384) (lf 122606955855914) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 134705007239381) (lf 936852083834486844) (lf 134705007239381) (lf 134705007239381)) (lf 3350935) (lf 9298167914032467279916)))) (node (node (node (node (lf 1161938600137375748) (lf 116559910174766) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 59927477723179) (lf 1004406083345154104) (lf 59927477723179) (lf 59927477723179)) (node (lf 119311441748167) (lf 1098992666073202768) (lf 119311441748167) (lf 119311441748167)) (lf 3162407)) (node (node (lf 11611119761) (lf 9298140903429819285568) (lf 11611119761) (lf 11611119761)) (node (lf 106115288719529) (lf 1004421478118785104) (lf 106115288719529) (lf 106115288719529)) (lf 1925349) (lf 3342701)) (node (node (lf 14564139145) (lf 860268901815189512) (lf 14564139145) (lf 14564139145)) (node (lf 178126521409540) (lf 1098953083654602760) (lf 178126521409540) (lf 178126521409540)) (lf 7584194665) (lf 9150593946049359642640)) (node (node (lf 125905692598437) (lf 1004418176631062564) (lf 125905692598437) (lf 125905692598437)) (node (lf 50033618214931) (lf 846767996659007526) (lf 50033618214931) (lf 50033618214931)) (lf 68727329235005) (lf 117659019165736))) (node (node (node (lf 10000343173) (lf 138550948364346) (lf 10000343173) (lf 10000343173)) (node (lf 855780147877691534) (lf 936853738470637628) (lf 855780147877691534) (lf 855780147877691534)) (lf 67626206978123) (lf 3350935)) (node (node (lf 5435957257) (lf 138552693194836) (lf 5435957257) (lf 5435957257)) (node (lf 7010609527555859234970) (lf 122610042863704) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 6778560549) (lf 3383707)) (node (node (lf 14698373275) (lf 1004411577682149384) (lf 14698373275) (lf 14698373275)) (node (lf 1663051) (lf 8117333094534983532580) (lf 1663051) (lf 1663051)) (lf 16443662547) (lf 116558702215196)) (node (node (lf 1035927981128999046) (lf 882810541465698342) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 48933972369429) (lf 846770195682263082) (lf 48933972369429) (lf 48933972369429)) (lf 2056383) (lf 102266124582956))) (node (node (node (lf 11208302727) (lf 116562057658446) (lf 11208302727) (lf 11208302727)) (node (lf 7583670313) (lf 990899682979577924) (lf 7583670313) (lf 7583670313)) (lf 14832853205) (lf 3244363)) (node (node (lf 14161207443) (lf 8043735292514105196622) (lf 14161207443) (lf 14161207443)) (node (lf 139101174472891) (lf 6936714436824497684488) (lf 139101174472891) (lf 139101174472891)) (lf 1108016365720617126) (lf 94567664025616)) (node (node (lf 1319067) (lf 860278798225293332) (lf 1319067) (lf 1319067)) (node (lf 120960239354052) (lf 9002857874867945439268) (lf 120960239354052) (lf 120960239354052)) (lf 1135041812513980628) (lf 8265123215508996046876)) (node (node (lf 57727112224777) (lf 122606687453222) (lf 57727112224777) (lf 57727112224777)) (node (lf 64327135043605) (lf 9002956965054864048184) (lf 64327135043605) (lf 64327135043605)) (lf 17249050817) (lf 117659287601196))) (node (node (node (lf 92918464454789) (lf 138554572243056) (lf 92918464454789) (lf 92918464454789)) (node (lf 133053390676114) (lf 122608834904134) (lf 133053390676114) (lf 133053390676114)) (lf 53332555800657) (lf 3514795)) (node (node (lf 954848892909928580) (lf 8265123247394833252438) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1581247) (lf 7674692286165279014920) (lf 1581247) (lf 1581247)) (lf 13429788193594314408036) (lf 138548129792016)) (node (node (lf 6509830173) (lf 1004393987374891044) (lf 6509830173) (lf 6509830173)) (node (lf 62127843434513) (lf 8117513238520078680100) (lf 62127843434513) (lf 62127843434513)) (lf 113643749955258445950812216) (lf 95668786282536)) (node (node (lf 10994736874783114616842) (lf 1004406082942500914) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 134704738771093) (lf 103361341620284) (lf 134704738771093) (lf 134704738771093)) (lf 3326217) (lf 102266258800686)))) (node (node (node (node (lf 1138823) (lf 136351119769646) (lf 1138823) (lf 1138823)) (node (lf 59927477723173) (lf 1004417078461595704) (lf 59927477723173) (lf 59927477723173)) (lf 1777753) (lf 3162411)) (node (node (lf 774704907479498884) (lf 9298276011418640646208) (lf 774704907479498884) (lf 774704907479498884)) (node (lf 16711622839) (lf 122609505992784) (lf 16711622839) (lf 16711622839)) (lf 1990891) (lf 3178869)) (node (node (lf 972878684649324680) (lf 1004393985495842824) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 15369674949) (lf 8117306064141126238228) (lf 15369674949) (lf 15369674949)) (lf 140753663541456) (lf 7084306414808068325404)) (node (node (lf 125355601207428) (lf 105014367158308) (lf 125355601207428) (lf 125355601207428)) (node (lf 120410953392339) (lf 936839989206581286) (lf 120410953392339) (lf 120410953392339)) (lf 1153060609606975708) (lf 138549740404776))) (node (node (node (lf 1351813) (lf 119859653066816) (lf 1351813) (lf 1351813)) (node (lf 3154485289) (lf 1004423675799896124) (lf 3154485289) (lf 3154485289)) (lf 9224371956933029609626) (lf 3178821)) (node (node (lf 14026940553) (lf 136353804124246) (lf 14026940553) (lf 14026940553)) (node (lf 9224227823600260169882) (lf 122610311331932) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 134155788124324) (lf 6198808649475800924176)) (node (node (lf 10478164982626875818004) (lf 1004417075240370184) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1486246156383641610) (lf 6936804524210208047140) (lf 1486246156383641610) (lf 1486246156383641610)) (lf 2007157) (lf 138548935098396)) (node (node (lf 22542605918217) (lf 1004413778718703654) (lf 22542605918217) (lf 22542605918217)) (node (lf 64327135158341) (lf 891806191956049962) (lf 64327135158341) (lf 64327135158341)) (lf 1958111) (lf 131952938975276))) (node (node (node (lf 11208417415) (lf 117661971955796) (lf 11208417415) (lf 11208417415)) (node (lf 4362412049) (lf 107764958199876) (lf 4362412049) (lf 4362412049)) (lf 15101304989) (lf 3162451)) (node (node (lf 7748434236364146507923) (lf 9298140911126400680014) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115557073053) (lf 738665112927502344) (lf 106115557073053) (lf 106115557073053)) (lf 108807751488355205487820840) (lf 9297933711458680799248)) (node (node (lf 1826977) (lf 1004406080929234964) (lf 1826977) (lf 1826977)) (node (lf 44535523106831) (lf 882795693897973796) (lf 44535523106831) (lf 44535523106831)) (lf 7986667575) (lf 9298239962830412316700)) (node (node (lf 57728185999369) (lf 1004406082405629994) (lf 57728185999369) (lf 57728185999369)) (node (lf 119311307530389) (lf 7674728343549600366652) (lf 119311307530389) (lf 119311307530389)) (lf 17248952513) (lf 8265096202707324796972))) (node (node (node (lf 5033517067) (lf 9150449853951027707962) (lf 5033517067) (lf 5033517067)) (node (lf 93696104730989123407855654) (lf 936859785985917002) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 106390194929471084095471648) (lf 3228003)) (node (node (lf 1499287) (lf 9298167937122211463254) (lf 1499287) (lf 1499287)) (node (lf 1581121) (lf 9002857859474782650376) (lf 1581121) (lf 1581121)) (lf 7584211023) (lf 9298023783451228373008)) (node (node (lf 10805813393) (lf 860288694903832612) (lf 10805813393) (lf 10805813393)) (node (lf 14027448465) (lf 990882085223497764) (lf 14027448465) (lf 14027448465)) (lf 1153058410315055288) (lf 105564391079976)) (node (node (lf 129205167038635) (lf 1004411580500721714) (lf 129205167038635) (lf 129205167038635)) (node (lf 134704470204565) (lf 936856481880997956) (lf 134704470204565) (lf 134704470204565)) (lf 3277077) (lf 116559910174766)))) (node (node (node (node (lf 1089541) (lf 9298140893534214635566) (lf 1089541) (lf 1089541)) (node (lf 103365704237220) (lf 1004423675531460664) (lf 103365704237220) (lf 103365704237220)) (lf 66526963769429) (lf 3162419)) (node (node (lf 5301723143) (lf 123159127523406) (lf 5301723143) (lf 5301723143)) (node (lf 16711622825) (lf 1099000918584492112) (lf 16711622825) (lf 16711622825)) (lf 7852597349) (lf 3252619)) (node (node (lf 6107144219) (lf 1004400582565707784) (lf 6107144219) (lf 6107144219)) (node (lf 1468229559387799623) (lf 7674593222366639472676) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 140753663541456) (lf 8043555121041219354652)) (node (node (lf 10847144912192706764806) (lf 1098983323445657636) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1089990970954121427) (lf 91266713714726) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 115457138689183988937637950) (lf 8855419032465845207080))) (node (node (node (lf 13221798021) (lf 1687630) (lf 13221798021) (lf 13221798021)) (node (lf 4362461225) (lf 891820491177246788) (lf 4362461225) (lf 4362461225)) (lf 53332555816989) (lf 3293509)) (node (node (lf 3422724115) (lf 136354072559706) (lf 3422724115) (lf 3422724115)) (node (lf 68723570860077) (lf 7248609375) (lf 68723570860077) (lf 68723570860077)) (lf 7047274567) (lf 7084306408210998558736)) (node (node (lf 10805813397) (lf 105012488110088) (lf 10805813397) (lf 10805813397)) (node (lf 14027415749) (lf 7305757420083579682852) (lf 14027415749) (lf 14027415749)) (lf 13724936101522781798484) (lf 119857237147676)) (node (node (lf 7046766631) (lf 1004418176765280294) (lf 7046766631) (lf 7046766631)) (node (lf 64327672078421) (lf 1098971775352274986) (lf 64327672078421) (lf 64327672078421)) (lf 2105473) (lf 9150422824656682041388))) (node (node (node (lf 9740061023700435124228) (lf 119861129461846) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1466419) (lf 909835989198389318) (lf 1466419) (lf 1466419)) (lf 794719) (lf 3490135)) (node (node (lf 1243039678052057092) (lf 8043744303011894837332) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1135012671898730668) (lf 6936741458422261956616) (lf 1135012671898730668) (lf 1135012671898730668)) (lf 1925227) (lf 9150368766067990708240)) (node (node (lf 1237135) (lf 1004417076045676564) (lf 1237135) (lf 1237135)) (node (lf 8781650092566125297862) (lf 891802893421166628) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2039929) (lf 7084324435803647606824)) (node (node (lf 101716168319113) (lf 936853737262678058) (lf 101716168319113) (lf 101716168319113)) (node (lf 134704470319301) (lf 9002893916859104002108) (lf 134704470319301) (lf 134704470319301)) (lf 3219847) (lf 8265123224305089069100))) (node (node (node (lf 1663115) (lf 116561118134336) (lf 1663115) (lf 1663115)) (node (lf 101717107859607) (lf 1004423676739420234) (lf 101717107859607) (lf 101717107859607)) (lf 9445746397716005126304) (lf 3211625)) (node (node (lf 12282159239) (lf 9298239996915272777818) (lf 12282159239) (lf 12282159239)) (node (lf 141300197728441) (lf 909801898767892488) (lf 141300197728441) (lf 141300197728441)) (lf 16175194287) (lf 131951059927056)) (node (node (lf 1581217) (lf 1004410480049553444) (lf 1581217) (lf 1581217)) (node (lf 15101206673) (lf 6936741474914936373286) (lf 15101206673) (lf 15101206673)) (lf 16980599003) (lf 131952670539816)) (node (node (lf 1053937981860438154) (lf 1004418177570586674) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 9003002018649834291348) (lf 107759388131396) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3359007) (lf 8043618181331607306286))))) (node (node (node (node (node (lf 90119) (lf 8855301942174068244526) (lf 90119) (lf 90119)) (node (lf 4094009387) (lf 105015306715186) (lf 4094009387) (lf 4094009387)) (node (lf 47834326425623) (lf 936859780147445834) (lf 47834326425623) (lf 47834326425623)) (lf 3260709)) (node (node (lf 1286283) (lf 138551351017536) (lf 1286283) (lf 1286283)) (node (lf 66524279136297) (lf 1099000918181838922) (lf 66524279136297) (lf 66524279136297)) (lf 942187) (lf 3195245)) (node (node (lf 14563844233) (lf 122606687084582) (lf 14563844233) (lf 14563844233)) (node (lf 1153027620231119008) (lf 990866692060708872) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 1974385) (lf 9298113855443775946768)) (node (node (lf 1315106069726691365) (lf 936853736860024868) (lf 1315106069726691365) (lf 1315106069726691365)) (node (lf 63227757764691) (lf 7674692302657953431590) (lf 63227757764691) (lf 63227757764691)) (lf 70926889558077) (lf 7896071247040891846696))) (node (node (node (lf 4630683653) (lf 105565599039546) (lf 4630683653) (lf 4630683653)) (node (lf 131403384971431) (lf 1004410481660166204) (lf 131403384971431) (lf 131403384971431)) (lf 16711885013) (lf 3309881)) (node (node (lf 11745222791) (lf 123159530176596) (lf 11745222791) (lf 11745222791)) (node (lf 103916399648939) (lf 122609640243282) (lf 103916399648939) (lf 103916399648939)) (lf 7315693605) (lf 3391869)) (node (node (lf 12550627475) (lf 882810539452432392) (lf 12550627475) (lf 12550627475)) (node (lf 126457663250566) (lf 7231889378995314442276) (lf 126457663250566) (lf 126457663250566)) (lf 7986896979) (lf 102265050841116)) (node (node (lf 819750800968704134) (lf 1004403883113906214) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 51133264076883) (lf 7674692304856976687146) (lf 51133264076883) (lf 51133264076883)) (lf 2105535) (lf 95669054717996))) (node (node (node (lf 4765048839) (lf 1966192) (lf 4765048839) (lf 4765048839)) (node (lf 7583686673) (lf 1004417079266902084) (lf 7583686673) (lf 7583686673)) (lf 53332555767837) (lf 3342663)) (node (node (lf 12013707411) (lf 136355548954736) (lf 12013707411) (lf 12013707411)) (node (lf 68723570745373) (lf 666607518621007880) (lf 68723570745373) (lf 68723570745373)) (lf 16577781959) (lf 94567664025616)) (node (node (lf 14832607389) (lf 1099000913752653832) (lf 14832607389) (lf 14832607389)) (node (lf 1712325) (lf 8117414159328276348964) (lf 1712325) (lf 1712325)) (lf 1135043461982863588) (lf 8855364982673246896156)) (node (node (lf 7046766629) (lf 105014501376038) (lf 7046766629) (lf 7046766629)) (node (lf 64327672045637) (lf 9002893914660080746552) (lf 64327672045637) (lf 64327672045637)) (lf 8657969249) (lf 8855301941074556616748))) (node (node (node (lf 92918464454791) (lf 138553095848026) (lf 92918464454791) (lf 92918464454791)) (node (lf 102266796662930) (lf 1004421477447696454) (lf 102266796662930) (lf 102266796662930)) (lf 1827031) (lf 3440993)) (node (node (lf 10537312389) (lf 9298140914424935563348) (lf 10537312389) (lf 10537312389)) (node (lf 516155) (lf 828737105206640648) (lf 516155) (lf 516155)) (lf 16846250155) (lf 119856431841296)) (node (node (lf 8191210140627507527822) (lf 122605479493652) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1712209) (lf 936838889426518052) (lf 1712209) (lf 1712209)) (lf 66528305946681) (lf 9297933724652820332584)) (node (node (lf 101166412513416) (lf 105014769844266) (lf 101166412513416) (lf 101166412513416)) (node (lf 121510599237781) (lf 945859283089244220) (lf 121510599237781) (lf 121510599237781)) (lf 3178761) (lf 9298239971626505338924)))) (node (node (node (node (lf 1106053) (lf 117659421818926) (lf 1106053) (lf 1106053)) (node (lf 4094009381) (lf 1004410481391730744) (lf 4094009381) (lf 4094009381)) (node (lf 9076798002144061571222) (lf 118754504409176) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3227943)) (node (node (lf 1286289) (lf 9298167925027583557696) (lf 1286289) (lf 1286289)) (node (lf 12953526455) (lf 990906280049344592) (lf 12953526455) (lf 12953526455)) (lf 1990885) (lf 3285391)) (node (node (lf 828750302433935496) (lf 860277697908342792) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 178127595151364) (lf 6936714443421567451156) (lf 178127595151364) (lf 178127595151364)) (lf 7584194641) (lf 9150666003643397701648)) (node (node (lf 125905424130181) (lf 1004421475165995044) (lf 125905424130181) (lf 125905424130181)) (node (lf 12470404365078758055954) (lf 9002857875967457067046) (lf 12470404365078758055954) (lf 12470404365078758055954)) (lf 68726792364093) (lf 123156577386536))) (node (node (node (lf 11074084997) (lf 1572928) (lf 11074084997) (lf 11074084997)) (node (lf 1071961176664260774) (lf 1004417078730031164) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 51133398212635) (lf 3408193)) (node (node (lf 10035389081661512728584) (lf 119861129461846) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 9224227824150620029098) (lf 122610042896472) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 16443547845) (lf 3441023)) (node (node (lf 8043618171440365453450) (lf 909832137216704520) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 58829979639883) (lf 765702103586127908) (lf 58829979639883) (lf 58829979639883)) (lf 16443662515) (lf 117658213859356)) (node (node (lf 1035927981531652230) (lf 1004410480183771174) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 51132995625029) (lf 9002857878166480322602) (lf 51132995625029) (lf 51132995625029)) (lf 2023663) (lf 105564659515436))) (node (node (node (lf 13355786375) (lf 117661569302606) (lf 13355786375) (lf 13355786375)) (node (lf 4362444817) (lf 1004423676336767044) (lf 4362444817) (lf 4362444817)) (lf 16980353243) (lf 3293515)) (node (node (lf 12013756563) (lf 9298113889528636407886) (lf 12013756563) (lf 12013756563)) (node (lf 103916399599773) (lf 7674584199774221926408) (lf 103916399599773) (lf 103916399599773)) (lf 66527500754985) (lf 8264916043329066860560)) (node (node (lf 1319063) (lf 1004393986301149204) (lf 1319063) (lf 1319063)) (node (lf 1695823) (lf 7674728330355460833316) (lf 1695823) (lf 1695823)) (lf 1135043461982748884) (lf 9298140883638609985564)) (node (node (lf 3825541129) (lf 1098983323579875366) (lf 3825541129) (lf 3825541129)) (node (lf 121510599237843) (lf 101162318364728) (lf 121510599237843) (lf 121510599237843)) (lf 17249018097) (lf 119858310889516))) (node (node (node (lf 11342520453) (lf 105565330604086) (lf 11342520453) (lf 11342520453)) (node (lf 1089973376620322962) (lf 108864469827654) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 70925010313305) (lf 3539297)) (node (node (lf 5838921751) (lf 8855419057754612645974) (lf 5838921751) (lf 5838921751)) (node (lf 1564859) (lf 8117414143935113560072) (lf 1564859) (lf 1564859)) (lf 13429734148749317144620) (lf 105562780467216)) (node (node (lf 6509830161) (lf 860280998322323492) (lf 6509830161) (lf 6509830161)) (node (lf 62128917192721) (lf 945846088949710884) (lf 62128917192721) (lf 62128917192721)) (lf 136905641107641) (lf 7600842277067709333544)) (node (node (lf 10994736881380184383498) (lf 882810542271004722) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 134705007206597) (lf 1098981670956892220) (lf 134705007206597) (lf 134705007206597)) (lf 3457297) (lf 105564793733166)))) (node (node (node (node (lf 1204359) (lf 8855364992568851546158) (lf 1204359) (lf 1204359)) (node (lf 11611234469) (lf 1004418177973239864) (lf 11611234469) (lf 11611234469)) (lf 53332287348821) (lf 3309867)) (node (node (lf 3154255887) (lf 116562057658446) (lf 3154255887) (lf 3154255887)) (node (lf 12953526441) (lf 114362027966544) (lf 12953526441) (lf 12953526441)) (lf 133056612319460) (lf 3277173)) (node (node (lf 972878685320429704) (lf 860280996443275272) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 125358554259588) (lf 738671709997269012) (lf 125358554259588) (lf 125358554259588)) (lf 17181843694) (lf 8264898035527627112476)) (node (node (lf 125355869642884) (lf 122606553202724) (lf 125355869642884) (lf 125355869642884)) (node (lf 133605092925651) (lf 9002947947960004640806) (lf 133605092925651) (lf 133605092925651)) (lf 1153060609606975676) (lf 8855392010868080934952))) (node (node (node (lf 1613957) (lf 123158187999296) (lf 1613957) (lf 1613957)) (node (lf 4362461229) (lf 122608163815484) (lf 4362461229) (lf 4362461229)) (lf 1810525) (lf 3195205)) (node (node (lf 14027071633) (lf 138552827412566) (lf 14027071633) (lf 14027071633)) (node (lf 1548349) (lf 1099000919389798492) (lf 1548349) (lf 1548349)) (lf 1892455) (lf 6346382602065745772560)) (node (node (lf 10478164998020239958042) (lf 1004418174752014344) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1486246157188947978) (lf 828752498369429540) (lf 1486246157188947978) (lf 1486246157188947978)) (lf 68727597867093) (lf 105563585773596)) (node (node (lf 57727112241189) (lf 936853736994242598) (lf 57727112241189) (lf 57727112241189)) (node (lf 46734814781461) (lf 936842187961401386) (lf 46734814781461) (lf 46734814781461)) (lf 1958079) (lf 138550008840236))) (node (node (node (lf 13356032135) (lf 119860995244116) (lf 13356032135) (lf 13356032135)) (node (lf 7583834153) (lf 122608700719172) (lf 7583834153) (lf 7583834153)) (lf 16980353237) (lf 3227987)) (node (node (lf 1220629) (lf 9150593980134220103758) (lf 1220629) (lf 1220629)) (node (lf 139101174472861) (lf 6936723444023752441864) (lf 139101174472861) (lf 139101174472861)) (lf 13282160193960349040680) (lf 7084333429808762830864)) (node (node (lf 1269911) (lf 1004410478975811604) (lf 1269911) (lf 1269911)) (node (lf 61028197556295) (lf 882795694166409252) (lf 61028197556295) (lf 61028197556295)) (lf 16712130743) (lf 6420241649148895789096)) (node (node (lf 101716168335525) (lf 882810541734133802) (lf 101716168335525) (lf 101716168335525)) (node (lf 121510330785989) (lf 8117450201319434911804) (lf 121510330785989) (lf 121510330785989)) (lf 17248821441) (lf 9298113870836938735660))) (node (node (node (lf 1171595) (lf 123157785346106) (lf 1171595) (lf 1171595)) (node (lf 93696104730989123407855638) (lf 1004417079669555274) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 106390194929471083827036192) (lf 3309923)) (node (node (lf 1761431) (lf 9298239994716249522262) (lf 1761431) (lf 1761431)) (node (lf 4362575929) (lf 882780300735184904) (lf 4362575929) (lf 4362575929)) (lf 16175194347) (lf 113259361976336)) (node (node (lf 12953329821) (lf 1004403882979688484) (lf 12953329821) (lf 12953329821)) (node (lf 123709085573265) (lf 90167202086948) (lf 123709085573265) (lf 123709085573265)) (lf 8389615707) (lf 1376296)) (node (node (lf 102816082649227) (lf 909832140035276850) (lf 102816082649227) (lf 102816082649227)) (node (lf 8117540287063797563540) (lf 9002947964452679057476) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3293461) (lf 119858445107246)))) (node (node (node (node (lf 1409359877) (lf 8855446057362144362542) (lf 1409359877) (lf 1409359877)) (node (lf 1433647) (lf 122607895380024) (lf 1433647) (lf 1433647)) (lf 1549304248486510676) (lf 3309875)) (node (node (lf 9731956871) (lf 131955220676686) (lf 9731956871) (lf 9731956871)) (node (lf 1116998273120780456) (lf 1004421478253002834) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 7047258181) (lf 3424633)) (node (node (lf 10537361555) (lf 860288693024784392) (lf 10537361555) (lf 10537361555)) (node (lf 1468229558850871302) (lf 8117315080136474017828) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 17181843664) (lf 8264916049926136627228)) (node (node (lf 100617059377319) (lf 1099000915631702052) (lf 100617059377319) (lf 100617059377319)) (node (lf 981902380739747986) (lf 1098969576329019430) (lf 981902380739747986) (lf 981902380739747986)) (lf 2105595) (lf 9150666016837537234984))) (node (node (node (lf 1105927) (lf 1736788) (lf 1105927) (lf 1105927)) (node (lf 3154452497) (lf 1004411581708681284) (lf 3154452497) (lf 3154452497)) (lf 68725718605909) (lf 3342661)) (node (node (lf 5570207763) (lf 138553095848026) (lf 5570207763) (lf 5570207763)) (node (lf 68723570860061) (lf 14966161512) (lf 68723570860061) (lf 68723570860061)) (lf 7047274535) (lf 92368640737296)) (node (node (lf 12684894365) (lf 122604674154504) (lf 12684894365) (lf 12684894365)) (node (lf 1712331) (lf 7453331372673524531236) (lf 1712331) (lf 1712331)) (lf 139104933028083) (lf 123155772080156)) (node (node (lf 57728185999399) (lf 972882534013272102) (lf 57728185999399) (lf 57728185999399)) (node (lf 51133264076821) (lf 97863783481394) (lf 51133264076821) (lf 51133264076821)) (lf 8658067577) (lf 105564659515436))) (node (node (node (lf 1188972292462395396) (lf 123159664394326) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1378164161762451474) (lf 1004413780866187334) (lf 1378164161762451474) (lf 1378164161762451474)) (lf 778327) (lf 3277145)) (node (node (lf 10182981046450943836164) (lf 8855401042256591503444) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1135012671898730652) (lf 7674611221371986198536) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 7315742795) (lf 105562780467216)) (node (node (lf 1564823) (lf 1004418175557320724) (lf 1564823) (lf 1564823)) (node (lf 8191291231262545068174) (lf 7674755351953225105444) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 66528440393785) (lf 94569274638376)) (node (node (lf 828755251310133384) (lf 1004417077522071594) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 117112149942421) (lf 891816087560699964) (lf 117112149942421) (lf 117112149942421)) (lf 3252619) (lf 8855419034664868462636))) (node (node (node (lf 11476885643) (lf 117660629778496) (lf 11476885643) (lf 11476885643)) (node (lf 9076653869361651925142) (lf 111063493050442) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 9445746397715736690848) (lf 3228009)) (node (node (lf 14429642887) (lf 9298276025712291807322) (lf 14429642887) (lf 14429642887)) (node (lf 869299194305118368) (lf 936823496263729160) (lf 869299194305118368) (lf 869299194305118368)) (lf 16040943791) (lf 136349106503696)) (node (node (lf 12953329809) (lf 891817740586237988) (lf 12953329809) (lf 12953329809)) (node (lf 16174948497) (lf 765703203366191142) (lf 16174948497) (lf 16174948497)) (lf 16980598971) (lf 8855256902879259574312)) (node (node (lf 1053944578930204810) (lf 1004421476105519154) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1761367) (lf 1098986069003436100) (lf 1761367) (lf 1761367)) (lf 3490079) (lf 8264979110216524578862))))))
set_option maxRecDepth 524288 in
private def p20830 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12403946b389fa08c2358c50304611abe10d8c9c8d1f196431d46658d1e1992183c2ed060d115622a847c8d5b0c3c355c63d0bb1186630c85fc8097039408940498092012c0b346a982fa31ea353c14b0ced19be01781908c5718ac33746a385e6337209cc03302711a8665481aa8d3b1174624451f8066147a29cc49d0a711a5e1788cb88d270bcc657413582da04d2336c5c5192518ce2518c608bdf092466a4475804632aa17cc0750bdd0b9617282f883db138c0f642eb82a6310a174c45d08e909e6174827884eb0ba413a422385d6088a316c2e5182918ae319862a829719b40a5460b8c5a182a2f6c62d0bd91a4634986908cb71a8432d468f8d521a9a314c6a90c5119ce356867288bf1ab422f46798d1e1a5a32fc68f0cbd189634786248c9b1a7432645ff8d4617fa006c6a30019195635186548b3b1ac42ce46778d66167233ac6af0b3919ce355859c891319d424446718ce612222ffc671091117f633c84888bb319dc244414b8bfe052a22fc5fd029500362ec800c854b0b9c152440988be1022205c45f081511ce22e847299af05c466b4cd183b23342183c183060d329e2338ca683df138c0f740d38a62034a632c04f18c931061798c40986b00e461a422f85e608ba1b2c46906c910c6232843086bf11a41af435d88d20d721b1c46906c50a061788280856b0bbc15a42af85de0aba156c2ef0559104e23384128823119c208440f88ce103a13fc2f104fd153e052854e86030bb4180430385da0c0a17fc2ed05fd11ee231847a88671194219443588ca10d223ec46308f90a5614a8cd899db12c423f4c4b88ce312a32ec0bf1989188e311866d0cb91886350862099d713f428b4ce982f602e2673c1a70352003c245819499cb14ec1888ce38c7a1a62670c0bd1989337e0bb830499bb16ec11581668657015c265832a99b7029c052801a99b30bc42ab80f504fd335e22e85c908e53356125824d0de1334e17980a1188133460178cbf199f122c0c94b5196a21ae412886c096a3093c12d8764962705ec0874b1196262d4458883b316a511de22e8476999b00c418b4ccb88ce118c2144cc989f213dc24b4cc78cce1a7e350869e992b12cc64a4cc5804e325e06e8c970621330e4b48aa9076e296a158c2ef05611866316861896db05540b0810e82af2db40b98157029133062648cbf809a06b21cec46508ce0e72264c4c9098a16ea5b6c173021d2c5606483a096272db458983af16292db61e483b716d932f6270820d18c532ee25e804309b2017c330c6810bd719842f54cb981ea0a02159c2ef056515fe177857f056508ce1798232996f0bb40bb82fe996b12c40cb4cb3893e1362658c6bb0d7a09143604caf845e32b628084ff092d107e200841e860f175c1834cab893e0c42654c1d704fe06ba653c0f7081d14ae177852b0a5e0ad22f7c4e30bde07be03a81ee994b086c64d4313894a0c4a31ec6610c79328e259803d032932862588546993f311c06e45f78cc217da64ec0350321326e01a81969933164c1f28548992f18fc2fcc62d0bf1325601e8192984f132c6134c93883a11ca2e1c5d703060c1217cc5c305f132460bf8304991f12941874c8d88d2119c1954c7f830231fa08cc5d7023107b603a81ec8c3b1a8c30e447f8072065208cc463030611fa08ac115029e0462069c0d3074509de174827680b7008c187805b191717a431b4c8980460c3a643c217190b00d40c94c838036047c0b3461b8d5a186a09ac45d08ea04d42fdc6650d5217ea640c17f18ff028405c4c7d85da1744148830698f70bb4183436188d202a41b04c798c6219ae336866a98ef00cc061801a98eb14c4069826a98c7122463184f098e712840c54c718982011c1904c6f80ba1a9630185e98d4a17a2636c04300bd177631b80430bba17a402f4c6b848e135a634c03f00bd319e0e6818898cb122c1934c638d0a1a8c3384c618b120f2c29e45f58a16137c27745e18c7617842fa80d88273025409c813d02cd317e0d8819098bb03fc3424c5b861e13c431c86898d3a1a2262cc58b0a79315e28684d698ab18242f1c5e30c7a0c3a629c1c70311314625e8043063d313e2f086970a79192632486a30c69177e31c85df0d12313628684ee98971564080840e989305b40a584730bfa1ab43314c478c0e311634785f4988705440a782330b5e0a02620c4fd046530fe03d80948a3f04e409e86128a3314642d1851e987b137c27840c59786075c5c640c3818a030c0b34c31841230c261ac1d70321183661a860c86c3140c1b0423185e608c230bc0030c2d30ee23483608c2703cc0b345e58bca184a320c6a30c91176e2ed86409873000461bc4bf033530d6351867a8c2b1a8c30a4c338c86192a618c00309c207b2617c0f702cd19662f08658985b0004615c4bd063d19f62ee867c8a73136424285388c8717743214c298966065a30bc4df066917be19a85ef0c2d193e2598bfc845b0bcc11645ef8bc6193a07fc6a30c1903f634985ee81f703ec07f801a81f303f407c801a81e703cc078801a860b0bb41824c2780ae06b2612c0c704d501b6033806d0035153e2d385a303e608c22a4c54f091e1522611c0c7184314bc1354c1f893a159429c4c1d8b4e167c09182b09837143c2888bec9833169c2d2805180a201540b34c17806603b260ac17105f1) (ReplayFast.packedGroup 6 0xbc41798ccf035126a610b81fb85de0bc417981fb135207e269fcd3f14a2129455d4d418bd631b269fc49b093e295269ec1d915cd34ee69d84a1093e25ea69dca51095a26523abc75704861d7269cc2ef05e2031c13749cb879a33824a2c0291396062a48fc9450aca247a69bc5731a6b15944244d3387da15d2698c52d074303241f083a09a5f076c5734c47842206224e5c6030cfa327a4bac5350b6e169c2d98ae703b6145c4ba85730a1a159446349c385de0bc417981a70352005c4e5497193760bc417989ef13e625c450380291386069c0d88c73036212f462349c39386124401482ef05e6005402682011236274c0e68d2b041606224e1c02905de0bc417981a9035e06c400a804d123634ac0c482030416270a133c2ef05e20bcc13482670926005c0d74d2d93760bc417984b7097a06bc026892a9a57182431e8c889a530bbc17984e901020802623c603162b19f462b49cf8c7e17b402f447f83ae11fa4e5c49304dd26fe24e89be938f12ac0c546a58d4a017a4e1c1f913a5244e05e8912937f149439a49bb85e20bcc4d6c4cb00ae06ba4d4c491002a06ba4b5c04f06511cd62b183c50a75057e01e84b3062d051e17785b70b4e0bb44e581471352084c4e3851702be14343da88391056023415c873282bf272c2db85a705e60bb44e385170e69051e0af896b135a16b417785a705da086c65282db0962051c2ca49b780e21baa4d6c15f12d60bbc176821b05b920b624d8c4c88170ae4416415f82be06c44e384a1081626b44d8c029129b315463947358a1a20e43fc82430dd51c9e394872705761cd223cc5631091102e0af818503c611e41d2840b138d1356301867d0c0a1a2425082110a1a1352205cb1502be06c4082894d08160094489c0dd188e31ca26ac4ef0906135223cc9c7162a057c0d8829d109234a4489802118e6180430485db0bee11e44e784af006e0c5a23cc9c702be0a744248d291226158c4df8109129a102c06e83cb0772270c4dd89b1085211e44db49b187fe10344d884bd00860c824dbc9cb138e16dc2d389b70a2a142c4234d29821a33344df84af0ac6273a687c0250ed1327e25e8cb2962b057c0c281e0934b103458a49a18a5203041c847eb895e0fa46664775895e343a3b4cc9f0315108e247829f80260652143c3f5007700ec18b415f82be0bc417982ed10461dcc11e87ea84f31054088415f82be25ac14f8279137e0a1c082894d0ed2108c25089c68ed30e941e183c5135a273c311c4af1999108e14f8287020a2534205815f12d6009406e8c450c0e062c0af896b038e271a205c2ef05e202ec05e826713410a1e48989c702be25ac01082ed05e6073463987750ed218242f5824300c509e614f828302be25ac143855d082a04240868423129a271c48980250942073465d87790aaa03bc13c862308150a7e4d2815f12d6070c3bb415f850e057c0a9829f19da12c40ca802f021e057c0a98d28853f328c4d682870b4e16cc4e78d2b129a0f342b88427107d0a1e17882ed10920a7c4d28285050e1dd2695c9cf05e20bb44e38d2b10920a7c2b289a49a57169c2d98573021215c2694c56f022131de0178bd189620652573c2f105e601340d34acb905e0aec41446f795961bdc44e836d0df51bde1b783690ded2b2e37e889f06d62302480c029061633cc0c448d98b9e145a0f9c01b19b607ca46bc0f7022117062d085af0a2d16460be82fe861b0104011805f19160c322bfc5c10b210b46168857e84f3155407782788e070a643814751858e0afc3dd471f9696071457945fd8c1617f238ec4ad06211c0e2e88c7a8ce707440e18b768bf717ec0e981c5166d17ee57381c7159515e603d8c768acf1c0c463447382da047421e85fb08e515462a88bcf0ace304a2a8c5630ad62f4227ac43b08921c72173c2e70af213d433940d18aa215b2066c0d1019a059a38bc7170e3e09343a8470f85de048c0b3470d82460aca381c369114118be31789010e1e0dac46c462f8c5e0dbc1b688d68c5f1c341b48702822b03bc08a46298c5218ba68bcd17061d349e297854a834b029c0d2823281d70394075801a9a4b00ac04a4d23872a103a13bc50304ed199627381fe882303dc208459188e619942c84d2199b608ca13bc0a9046504562aa82768097012c08b811501d603ca025c06900de03cc025801a9a3f10842084d1b851a31ec2d085a31a353476019809483e707cc1184d1b833e08cc0ae82809a33132c02b83288d6302a43584d1789b2345633e86369a270d9c28c4d1182b202e2687c3f5062d0a962ea8c908237046c1524d0d823e048400d42a5857e0a9207cc14902ce03e46114d0b8b96145a684c5d50609341e01c8cb499bb00e40cb466b8cfa180a318c6310cd611da0b4c1691a0a0afc66e4d058892170417442a58af20a92617c467185d05e62e981789a07039c071801a9a0319f43434cff86fe146267ec22d046613fc0ff4cfb895a33e60148cf7861633d60c58cf38c1618fa678c15d021d33be2ea8c9382fa324a655ccab0825337608d844902da17ea66cc0f504fd33562eb8183192532e6009826a995f07c41184cab98ea0ad2654c12d0869324e14b8c7a88ab01340d5417982f21152630c0a10461312601781948a8b15142ca45fb8bf604da359c0a10d65310e63c82e8982b17ec17440498056)) (q (ReplayFast.packedGroup 6 0x182c0c481b1039a2b9c49545a782c6071c0a943a1897a142c26b432d897a16ca176c1a702a6058c2508147065a0e842d3892715ce06c40c486050d120bb22d9c51109ad169e0b18147137628f40a984a1039a06241ffcd410c110e8619681a702a6058c2508c5302a6058c2508c54865b069c0a981630942051c19683a115ce06c44a643a1834e0cb40a3820303f6054c0b184a1061e0e8448b820b12810e8631f860b034e054c0b18363839a31ca196c1471a9e054a0d3c1a705f3054c1088d58834f051c0b1815309420be457381b1034e061a17cc153004200a40b181471376249c4958941068e0d0449982ef125d069e0a980290c0a1a240d382ed82a6058c2508a55189a138426f8d4c834f180c33e86010bb6058c0a981c7028e008469684a1068e0d0462b814702c6054c0108d2d000226ec5378a9715060d4418f416385da2aec0b18153094e051c0d38ae70362061c302868909e2160c17882f3009a06bc25b86010bfe124c2458d2f0b4e16cc1338a030a4a14a45608aa30a8e15341e9857485db051c0a98203040a0be20d3cabb02a6051c0d3820304160be20d3c93d06c60cb452882ed0c7e182c0a98021034d0cb60b18363028e26ec535893d0086054c0108309068e0d045498a7f06a20cb44f1807504160e8419a432d828e07ec048832c8743054c0a382f105e61944325860b0c86062418f81b1096e06a21b1c153094e2aea17cc1fb13c50bb60a98021061d069e0e2818882c7138426f89e31a5229fa0a9c645034e051c1d082ed02a6008c01384a5127a34b448681630406085c48b8d5f0a1a13842d64163828e30d448f4153874219140a389bb0b6e058c2d3815307fe0be41a18341067e11f452283630a2a02e437b43ff82c6054c528834701720cb217cc2ed074219140a389bb0b6e058c2d381530e020ffc51e82f912551c062db81630b4e054c520892f05f30d1c28a82f901721c043c043ff8c8a137c25e82ed0742069c00e82ef05f20d1c1a48927149a126c0e9850d09ae19fc34484ed09de16241018cb514b10be60b18153148a12cc05c870105f2321c4ee42ef86a2185c6198c2c85db0e8432281a70002051c4dd82ef0b6e058c2d382ed132a25fc6a9897b10f60d1c1a0896f06c6261c28a898303f608642858351012625e443c888905721d1a1d0c645034e000c0a389bb05e20bcc573804d1a7a06c40d7899512fe12dc1d0897b068e0d044c3898309be0d444f783350c9a19fa1d0c1471a7a2b9c32289950a1a126c17882f3009a06bc25b8493137625fc0d881a70002009c4a4897509ae267433d86810cfa176c31e832106160ffc1d0898b070e0ebc338899109be0d0c4c14645834e266400181471376205c1a38341152e2a0c55d8a6f06a230b4322864d066a138c4d489e6902f051c69e8a55004625020d3c1471376243c0d381b1102e266469e89d7124e28f45288d451a821a024ebc1471a7a16dc0b185a702a60d1c28a8a9701722aec4a08511015a1baa40bc1a7121e051c2db81630b4e054c28b88171a7a1c0404880b903f60d1c52889d70a1a08243e848178b6e169c28b81a70362243c0a389bb02c60bcc176899512fe25ec286834706820d8c4c3898306a2137c40b8889046e246a380c5b70b4e145c0a38d3d065a143438086eb09c2137c6a68347068229d4056892e865b2944196834114fd1c060a38d3d0b6e169c28b81b11376126c28686eb0e0213bc343867d1a8a0d1c5128a61015a24aa380c2f305da0d9611c824f100d0cb62db81471376058c19683650b4e145c5288a6b127a0d1c549850f06a202b43804a25897a27be24d8c56938712f426b49238d0e19f426b491b893612f428585ad89ae3404277420186a21c020d3c2ef05e6051c17881a90922069c00a8201121e16b44b7803f132a26ec4bf897b10f70d1c1a089871306266426f835100ea30ac61983348f0302b463445ad828e0bcc1788ce685f3051c667820313862b9c4dd85b70b4e024410d85170b5a24ac493891b12460d1c1a082a3126624bc1a882f88b5b16b44f7834718d202b44fc45ad85de16b452a8a2503a6143415187808b5b16b417785a7068e0d2c2cc8c69015a2a5c5168a8f0a1a0a8c2c7887a98d30bcc17681d31961243e184814705e20bcc4878ae7009a34f40d881af1a76265425b8d5b061d243e1848147121e34fc634893d1a5a0c3c31b867d1abe135c286894098d3243c0a382f105e635744878d61061234fc64486370cfa18fc2f68d65028e0bc41798d6709ae12dc63481ae9acf051c4dd850d14dd35964878d61061234fc64486370cfa18fc2f682f305da010c25e805d09ae358e123825b100535860a383091a7e322431c86890c7e17b431a8615137629ac4d489e30086358402e80ad15260cfc55d8a7f09c208240f6824709dd35860a38d5f85e20bcc6aec1b119cd243e1848147137634ec4ca897f121e12f40e98c891ab718dc33e84d70a1a26626acc147040607ec10289e69aaf02fc06e4d5598aa062a6a9c0290046243a6a8c3ed022d353e101820503f6275a6a6c9d71a5229026a5c0230622322c02e4d4998aa062230cc4e30c3207ba4e7c1d50046273a6a3c5ed18d935164dd8a3d097a06c469f84d70a1a2952667c2f105e6069c0078cce923f247c6a1c4b11935247e69e85a70b6615cc48f8848999f) (q (ReplayFast.packedGroup 6 0x18d4320833506a229b419589c9008200320e4c00701922a042348331112d001e55f831b14a612940648a8109be1b943cd87870c66287c4b18ac3122e2a941c283a9155a041c49f80231912072431a863f0c8217b419b800700bd18ce1e683b50fb6258a18dc34b06350fc62348465119a118c47185b50b4a2a5428a88e486370fc418d8aa511ee2b0c55f80c9150216ac2d28465156616541d8842b0b12239a1f8c93306362a9447b8ac3157e032454086e50b56169423185b108ca2ab42b8863307e22acc2ca842b0b1223fc20d88fa92670c6c55288f7158603245408abf0b56169423283e3156616542158589117d18ce18d8aa50dca05840aa8aad0222185e20088f114d90c6e55f88f71586128c0648a8109be1b940b0846702aa1194069820b140a258c29280bd12660e941eb83d11566044431988f10d2a1a6453686410bfe17dc18d861701b924ce2338465125f0e7c1ce8013091e0c5a47bc8f7154a24ae1ee891a91ef12bc47b8aad07d223ce66688f3124f2db4487c56f199523ce25783e9007507260d881c911e523de25786e502c2055420a840114da23c4143811091e733b44cb48f188ce11a448748ef989e18ea476c0bd01b923961b488e491bb1194452474b8ae6332a1efc46908ce1b94200874b14d9099e1e78d571549082e1ef89168193119c232846904162a94133896301920e8c24a807d80fa0cea133c46708ca082c55280d3140a02f455f834306822acc52983c9094a3312105cabf06860d045598a53094a0ebc105865d12c50836133863e84171b942348465067e0d0403e833b09221be41a18ab314a60ebc55f84a5092a123444589e509c216d42d28515152a16ac083893f0046323c31c868911ba08342c1859909e2082c652899691bb118c23480eb007e1bdc055805a841b2afc10687490b121534561474988c611943a488e7087a23a2106cabf0282024c2a68a37041a2372470c2451039237e2528c5a91bb28dc55f85ab0b4a2b0c2cb88d18b161eda445c46508d20204274833a90bf164c22c48058ace230a3edc91715491d2e006809d807e0c9204dc09b013a0032397c46708ca034a384c46708ca11a419183250922005419d46f988ce11a45568401064629b20dac1b506191b9646f846308ce217c372870912c62acc39781310dca0e942318469011e1be454a8381068e0cfc2838abf14a62a0401384a50622137c31a863f0c7219042fc868901b213b4005843b066d1cbe3978ab28e132acc233846501d21c24497472f88ce1194384c85d087a1cba372c6e50b6a1694231846708ca222c46f8ab30e1223b43a58917154a10ac1d78a8114a60cf446e474b92c62db41e583c91586188c5294709956616ac2d2846708ca11a44028439088e1f6c468874b011e1c241b58a95068e294c2cc87870282258a46fc3490b6a169446eca950a2a249c497488b88ce228a3cdc79b0f0e258a3cdc109122e1e6c556480588ce119421d844511b91f6e233846511c210e447846e58f9a1b9237cc46308d2119c37c88b106d622623e6c5b50b4a145a3cdc3a915491e1e1e683b71586246c5524779823a04d2372c4670f0e22cc3cd82970ef2096404886e48ef3119c3bc479b88ce0244372825b10651b9623386e48f0f118c23387870fb223cc12682510f360a5c44547878b56169423384650f0e1f6c47787cd152a0d2455f8ab3042210e421d899711be23dc2a28c9a8f9b0d9c495478788ce1f34126825104761e1c14b878c8f0f16d40b284670f0e201411981d7157e08444cb47cd88ce1f32497c46308ce22c2495ca95124f119c234892708ce22ca493c3691131247e06483a2922f119c2328916923714b41ce491781920e7a17cc4d705f20172487c04f064916062c0812d056505e61bd81788cdb05f414d8c7a88bb117422285370cda331c2b6490d87ba3332444c293050121ee24f83810a0e0c2c43ccd1509ad205e24f856b037e13623c0c1d318ad1d1e15081fe8e03011c0cd468f8bf20362346c39100120c82328c49b074219ac0c4464b84f606b2322c27b04d5190e34783108c070afc29e45e5874a0372255c4ab0a4a062c12f861d0c01169e2b78c9889df0304294839286db08840f642f9848e066a176c4e109e1099e2fc80dc83f710ac1c941a78bca18fa0b1c68f0721054e1dc852318b1051e2b2853a806f051c13381a7006e054c0b184a1030a25c40a341a78b4e0d1c0a381a7040607ec01b8645034e08140a941a7806e051c0d3815302c6128427782ed0042062430086090c06176c2f5867d05f10bb6176815306da009401b814705e20bcc503894112ca013469c8493035d0db60b184ef02a612840c486030cfa0cb217cc4bd0086135c02e836d063d0bb601b8153028e169c17c8d2904220bb432184e10c89190e0b18037028e26ec48d86428c8b099c4e942f9806e051c4dd82f90c87099c4f942f9806e058c0a382ed05f2246c26f826713ed0be6108815285db051c01b81a784ce27e201bc15302c612840d382ed05f200dc1a38341069613bc25e85a70312180430286030d1219f432183a114ea2a3c26f8c3d0bfe16242948a9b151212bc1ee83168c870be40a981a702c612842d381890c0619f427782ed068e0cb454b44ef85da0d041a382f9034e054c0b184a1028e26ec5378a6114ba142c26f84ef0d1a) (ReplayFast.packedGroup 6 0x1abc64982e28a9b0884286881b0876207a0c9c5b10b4a1a842a685730aea12c408381928d4300e42d28155196a1a842d28155112915360b085b10a9a0a0400185b50b5616940aa815b0436085c28b8c7b05661fa42dc8c230a920fb440e8a2114122abc51c89e905ee0a8c2b58874903b05542d28c7b103a163c50e8aab05ee14342b58890903b05842d88281141a27b44d58a3304e614342b588708d430c0c3f485b9958a16e455b41938a9a00e42d2815518f6079c3f48ced03262b1455b821b0b73163c51d454d903a33b40ec88a10b6a169468384b10b7205940b085b10aea0fb42a684930a5e085c11886a1002e024c60b48a182c205546a88548903b20742d28155158a2adc2c78a3b043622560a08c7b05c520762d2815518f61fa640e85890b1a1fa451c481d956a162c51a87e98436050417143f1923e000c2da85a50a2e1fa440e83f1156a1434436481d8b6a05942d2815508ca23f410d8217060a08c4470888c87e3080c2338465103a143428888e51532086c10b833f147227a4542892701a6082c1f88a0914ae1484151849f0c3120762318903114210e407488ea8fd316d42d285170072000c2d88cb5103a15cc0aa85a518f624142868ac5144215943f482511129241649e81550b4a31ec2da816508c611943f388fd120a224c4508471046e001c4108933111608c249ecab5156e287428685651209207601c8cb50b6a059461a8cdd032208cc24c848d091e12cc0d881dd07e2207455a8ab7138a293c49d8aa10a1a01041da87e7104208e46a5481d82ca16d4119846308ca24f440e88a10a1a1444493833f153122864508754927b05942da823308ca11a440e807d126716940aa89270282023c28683050fce1c441278892924f2a142158aa6903b1f8447e823b1039247e4b08967124e25a42c485ab0b4a165448f8933127a10f449f808f12ce000c2da81650b4a055428b850d0fce1c4412782390496224c41087a118f6075c119493f92ce000c2da85a50a2e14343aa493d92ce000c2da85a508ca145c28688fc9267259c00185b50b4a118c28b850d120524be4718754924f350c48fc96112ce000c2da85ab02ca16940aa821b042e02444aa85990462145c182858f0a1a224c41082430e210f661ec891a91ff0f6c2d5815b1492148c2948a5b13e2051415980e491ef06c465148e78a4614ea472c46708d212fc25e84ee8fbf1f7c39048e391fa228621e89028fbf118c23287e3087a1f7a005c3510015217e47889808fb712fc02081c103351e6e291858b19791e1e2508c668df3127c1874145828a118c23283f310bd1b96084897687b70f6c48b46a7897e12f4346c96d0656260232cc46708d212fc25e894f0656256232bc743087a230a326c46508d20d4444d464988ce1194320c3d1125d121e009831688e311c42b28563143511c6558856b144511be2318465117a230c455843d01d21d0a217c46708d212fc25e89b50656297a216c1c10619101624384830d19100e2338469097e12f41acc9af065628fa1abc46308ce116c23284691142230c45e88b506b20d5c238846f085e10b420284030d4d18ce02184bd093e118c234887b0156352a30bc46708d227041958a6689e3073463644ef939a0cac53843f988ce11a44e8832b14e50fc62338465123d0f7e2338469097e12f41c6c9c5065629a219bc03f08ce11a4192431b820e24da136c4af199a249a133c42b09dd083633e84d281cb14bc063826c8193118c23388b106d222ca005c04709820c7a003c3d5122d000e0648a81157e137c18d8a53000e2acc0728aa508560ebc001820d1586148c1c9800b000a0cdc3248312841b0394552800715660324540842b0636294c1d78abf000613bc502820d12c6308c1c68267132d000e26f86570cb2193431d833700060c4a1c6c20d12c633b418d8a53000e2acc0728aa5075e0324540842b02c205542d882931112076408b83ed11b9099e10689630636294c0038ab301ca2a941d780c9150210ac55f84a509be00a418986350c72190432a8689066e13bc03a8a0513ca14bc063826d054e28dc2c7821509e1083618d8a53000e2acc0728aa5075e2afc01380bf041903960038ab3157e0c6c529846708ca034c50280e512c6009c1e480bd041b083418941c98436350a072c46708ca001c5598abf0636294c252891701ca0f841d283a3158614842c488ef0615001e00381c9154a0f6c1f889628393032454081c90c6a001c55f831b14a6129426f86e504ce258c1f383f31586148c2ff84b70df1099e133800b0006072431f85f90bca001a133c00702c205541c6896307e22a9413383e5155a0f7c0884267839218fc2fc831b14a60e344b18027000e0e941f8826707f10fc618d8a53004e072431f85f9000e0e94233846501a623b450243df8c2e1b921c6c0c915022afc26f831b14a6072431a8641066e001c25286e507b60f9c5528aad071a0e2c20083df14da008c2ff893f096e0cc60278c8c8393001c1d28abf0636294c252830a800f2afc18d8a53094a119c2328349152a001c1f881c906622a9448b839f12c60cd605d8cc486632afc18d8a53094a1b941c6838b066224fc19a863506150cd655f831b14a612940648a8109be190419a835114da013c64684b70bfd0cc655f831b14a612940648a8109be119c23480231912)))) (q (q (ReplayFast.packedGroup 6 0x12f43ff84af0066120401081cd031618242fb85eb00be00241ef828703251d2e00e84bd097e121425b88f113661de40ed804d0c9609c465189f50d42030412f861f0bee0f7c34dc10503250f7e01280dc872700cc240840307260f7c1f9865d0cb110be514832b13550f7e1c98403070600cc20a801d097a12fc24083f701ae00e43508cf9039a04143ff4393806620fa145c6390d1213b2019c4bd097e0e9414583f9123600cc31283a908050a2e25e84bf07560ef41e2862507be0f6c0c94033874a12f425f891b0c4a0e9c438401d897a12fc00e86171036189401983a707520f7c1a58402806712fc25e881b0c4a1fa414580390d42072c0c980330902121467c8403068210bc3ba83f90e961a5434d86550c16062c0028393085621c61a583de90370a2c01c86a1032612fc25e87e9003a185c2b58481090a1534105891707f2100c1d2802919c920064fa832b13450a2e0b08155003a035c089401d803a1a64145462588ce11a44de832b14c90a2e40d84bf097a1fa400e87ff03aa200424085ab0b4a00e40c986a1018e308c1f68033004209c4076818b0282050c3038625051615742cc8548903712fc25e87e90b4a16c4402cd3707f11a6606b8b6c803b200439784bd11e229940838659100a007405f84bf0fd2120406e8c450bee18ec34c874b07f2206c40ec3e90c451d2e2408485028d188e2d285b10c461d2a402c4bd097e0e941db83b90806188c1fc401d803a0094350401d803a12fc25e88f11366013401c81d9004e100c64a809100e5200625f84bd096e05842d8827f1002196440e89b3100a009400f86a1125a207e0ec8cbe903b12dc3fe48059002201240dc3110805201632c81610b6209fc25e84bf096e16945b688f1136627d465f81b103b21a8448983a5199615cc48d862314ca0edc201480182c216c413f84bf097a1fa424084b701ae04d435081cb020e1ffc010818b0c1217ac3fe89b300be00fc0f481ac8fff119c234892d0656245223cc535097a12fc2d285b10ae211e430b47fd88ce11a419147e988ce11a4508832b134d1d8623184650ec21d8c21e87128f370c8c4d9477983b632fa3a0c0ff0bcd1a9e0db81cd12291a8623384690d4d0db6103836c8d3b01ec0fe464d951a1934533467182c216c46118105050118be1d783a71495177e466844511a91766215864c8b7300a46aa454d87c2245a284c1c70005064e0c9896687cf12840e385b2841b142c27641938072252c284820d12d2064c00186590942176431e83e712ba0d1c4ab848980520c3a1f3c5090cb225a40c984890d1219c433e850b09a613b41f3858912ae0d2c4b0420d8a12083203ec46508d201f2284c4df09c2256c4458950841b000c01c894b041a257c48d83dd074a255c10884a10bbe0c2a106c0391296000c2da85a508ca08344ab834b12c20d044ad842b068e14544ae850b117508362508029061e18fc30581c7188d00e60018039006a04d432c820d09620d2c4ab849f12ce0d0c1a4895b12ba142c0cb8195040606c449185f4841b04d44b481350326000c24e865900720d0c1a5834912b6255c4b3895d09be142c338820d07cf12242ec86890c7a13b429b830a8327119c23285230a4a257c0698952826b000c01c85b9026a0f6c01a85b50b4a118c2d884690692145434e85090ae60f9c0c98a21154e2a645628565076a18bc18580910c6e19f462f8cb28a13000c1a485b50b4a14541a185b902860f6c01a846308ce11942348d0707e603b4101809108b2005c0638583064a15321f3c00300720d242dc81350b6a169428a81430b6215cc1f385a50b6215cc01c8437000611c42318465118e1d0c46188bd0a12142c3bc41938b6a169428a800308ce11a425b84bd07ce0c8c0c943e787ce332a34ec34906960d0c00185b907b6295c2018a0f1492290c523850b09be1a7452d85650a4617fc33d84d28d3b0d2c0a1846308ca341c1f98145042e116451389d911fe160c65e45b98936127c1a58a56826b00e40a183db006a000c2da85a508c6119c2328469026a1164076858306860d2400c8017018e041428a832508fe3474101854d88c611a420386f7153229dc4fd8a6309be14a425e8c6288ff05940aa80b8880f11a45538a8b14f229941f8c50b06ab0d4444f413580720f6c00185b50b4a118c2d8846907ce0fcc2b883490a2a04d45548a9f1516158c4024135807204d42d883f30b4a0f9c2b880030b6a0594231846702aa11a41a4851503260c8c192848b096e013c6528cdd042e02e437b8a99153a28bc3cd89de8327298c5388a7314ce142c2b188c6826b16c401c83f30b4a0f9c2b88143086e000c2da80e5080e10045588aaf0692145454681350a1615844634135955e242c00185b50b4a118c23284690a2a2a342858741113e230445d811d06aa1a72072c5b50b4a118c233846508d222d439d8899115e22c42e2811d026a0d9c28a80c8807316ac2d280390b2a07242cc4039923e000c2da85ab02ca1694231815502b611941f881930d4200e410b8517060a08c415987e90b7212c4072847f0a9a2ad44e68a3913d2282411082a30ffa10ec3ff454d82b616ac15981650b6a08c42a68a01146a27844e2850d05460884400454d82ca16d4118846308ca163c4d5854d13a900e601c85a502aa32d42dc83050fd11a862d2821b0282) (ReplayFast.packedGroup 6 0xe7c1ce89f1017600642498521092a0cec52182611252097c3bc8271038e12aa12fca5b0b4a16c42b98d35141d07ee0af8025094200cc1d280d7005a118c2338465079a0f0c66189d11562034c1cf839d141602ec00b84930a4207ec12f8271035a06c44a282798aba10a2130c4a100860f7430085db001a17fc1998c5083f7178c30f415f8066057c0fd826112fa0f344cf4261874a035c233846504c20cac1e68cc304f22742195c3a508ce11944d78a4904f3075c1cf8423073909861d280d702c2119c2d8846504f226bc1308a4884f30e9406b816108ce16c423283cd19862744130c0d3073a2db413f8493103d07ee0af83a5123626340a289bc82bf00cc1db83b912fa26bc52d81458962121434c81d7006a0652019c033074a123c1ce84af0696057a019c34b028a0e9401980d704da057e0af8ab707722a820afc3cb07662aa20a2c3a508ce1194243839e80670e94019891b028a2adc1e28aaa828b0f2c1df8ab0806700cc04ec3bf07662a7a019caa1075a2aaa016c02d09360d62016c15f08f209e430b83d10c4a0f8c04e83f904c20e9401687ff085e12dc01c801f01ae328c01981d716d900ce01e84b3006626cc4e281450e1217c44da865503f509e621784b7007200b406b816102aa09e204ec42f096e11e401e84b302be0e9401687ff0072007c00e846708d20fa41f78617013a0cac53481450be619f465181b103ae13642b587e8813b00b43ff842f096e00e40af847907de00f425983a5003e27140a285f30bd2328c4d9802d0ffe10bc25b8039003e119c23481b1013a017a0a2c03301b204cc0cb821b028911e614a815f074a12e20afc42f096e00e425d815f08f20a5225dc42f096e057c14a84b9805a1ffc23a86370cfa00743c08358896f119c234868c885f00b43ff801d06b20f9e01084a10f020844341860b0f0d0d66233846909dd0cd60b0815502210cc626e84df00fa26d214ac46708d20d62143c3d3123500ce05f80bd052a18942988032828b119c234842e805b23c40168a63016a23c40168a6308c611a43e68380805b23c40a28a290a2216941b385b50a3a26cc01682870922007424289810942071c107807d14be0cd41988192866b119c23284690a9a1894429886110ca061c197838b0bf9051647885110b4a0d9c2da851d005a0a1c2488465066a064c2a6814500fa18945348a5f0856219219ac8f1005a26cc24289810663009400e83e6852b119c23280bb017e0e8c312402d87f20984478802c84c3119c23285230a4a18940698032805b0a544c089b3009a0fe424e82870922007419883350326071c016807d14be17fc27189db00f6006c05d80c704c200ca19ac3f90b4a16c419a8d370fd10cd614a898107f2009424e81c70316181c33c8735021a185a198c49d0c021a5419880250e6a062c30b81cb021a1fa2198c6950c021274143848b0326071c016818b005228fc08287e90aca14ec1d28316852b26cc143848b03b23122143c5a50b620cc44d9829500660a1c3f48335130212144024335852a00cc14387e9066216942d884b7147e0d0452f8335032620142d285b1103a12bc1fa85751a4d12de14a8033050e1fa40e584a113610cd614a80330e5e189414387e9004a072c250818b0c1217dc25b861706620cd440e852307f112de05f83ad01b90cd60e584a1004a062c300801d09710a5619889b3009a00742da816502c216c412e829504fe06b40d781b103b2260411884a1066a0fe426780bd004a062c30086090bee12dc312852904c301ec25d82190c3a17fc13084dd0e8d133e4d981d9130212840d8801d0326153403d86250a5212ec0a0821900e2349225dc88b14be28a410781870c0212e62ff84df14e10cd63f485a50b6214d469b4295866226cc3bc8335130226cc12e810d052a185c24288490ac60fe219ac69b017a09c44d984a1004a071c0c584ab0c0218241fc861d0bee0cd42948625096f179448d43e78942071c1f3866b031512160ec8c7688070844480427582c2055413a80388727005c135427581ae0442019c46708d2200200ec4bd097e00740198617021a1ffc1c984bd097e12e41fc80330c2e09d4201848108ce119400f84850d420f7430485f7096e190431244b7817e0ee406e4485897e12f400e8275080612dc3fe8485136512e613a8403097a12fc0198617003a0fa4487448583ae328a1eec1cd031509d625e84bf07ba09d41d28479879a0edc1fc891b0c4909d61ee84bd097e1204233846904ea0cac67089a30e5e1974312427587ba009c240801d097a12fc019861704ea0fe42b783110c7e182c31a861d090a12dc4d9833519c227d4297826b1092005c26781ad0316075c350433584e209ec4fa80bd04bd09d61ee8027066a1a8425e84bf003a12ec25c8481090a12dc233846919ca1584267879b004e0c4431d86790a7a0a0c23c846708b611a419581d70aee19d43108ce113ea09d413d87728aef075c23285770ef511e6233846912120cac48343358902121419a43dd897a12fc0198617003a0e4e0848192866b339418884cf19e900ce25e84bf00660fe420a8478850f23c44d981db009a192a019c033097a12fc240846708ca0a1c312854d12360f74296865908060cd41d14287872612bc019801d097a12fc25b874b050e1a8401e819503ae1ff44d94287897e)) (q (ReplayFast.packedGroup 6 0x82c060898f155e2a7c4ff80290a521ab426e84df00fa29ea060c20b032a064c2a68045028a00e40c9802d02be04140728973131a0ccc200852901820ea40b140e58072127c014830f0c6a18fc31b86550bda19f417480e509e224dc48e8401134103962ae819307760a1c20c814301c90cce488898d075211d2174c49f003a327c269850d05d10a1e1d483bb1541082e0ca81930a9a01140168039028a00c4611827b02bf16c42d28575093e082c4c78aaf153e286c01481cb050e2a340af8c8e850f0074231846906922aac317863310f602d449c420b88ce119410582870ad6285c200833f069222bc509842b14390a1e2318467116a230c200841708de0d24550420b8b6a1694231846708d21454105856b116a230c2b384011515082e2da85a50a2a119c50b8a21142a100428588b2832b0a1c0198145093e00c466280bb017e0cac1058cf903290cc605f80bd13f90cae2338465064314b41d1420b890a082a143c0d7008a0cd20a2c04502c205540a280d702220514018846708ca0c84524852d07460a1c242897c850f02ec01984a1004a0a1a190c02d008a292c200831788ce2102143c1c70ed105160228a4b005a00e40c9897d0a9a2924200814507e6293c231846708ca22c4457846d0856291c19f8a42828b1284525802d08c6119c0a28929039a008445888a3083a32ea0a2ca4b0b4a119c2d881050aea283c2b588b4808b011413c814514ad07ee2978546828b01140a2827912fa12841438a4903f60c5c019831b817e343a18bc01d0326041c1f3892884f30fa425788f284db00ec0c941458072051401841fb808a00c40fd88f7090a074c49441fb808a09e40fd80d704da071c4be42e9933607344a141fb832604240fd426d87d209b213cc1cb03aa25f43f589108417071c4c64195890a2632022c287008a065401980270416127c18886370cfa00740e884d70a1a2a9a105c045032a009c0198287142e082c08689368417127c18886370cfa00743c08aa6832b127c01c8193000e04244c68a170052072c0c58d2b063501160168045032a09e40c98109133628840e5820a84f306540228279038e266a13cc49f004e00cc188863f0c16062c4cd420b893e064c4cd8029031618242f5810704150656022802d093e00c401c8033004e0c4431f85ed006a12c424281950362082e6368942808b01140848193017e082a130c5ff09ba01f212fc5c508e5082e0848193004e127c0198c96808b01140e881fb8062074c0e38921090a25da022c49f003a011401c803303f5026e0ec8072808b00b424f801d008a026c0c981fb804e0c4458a863682bf18dc33e83a08137127c04d830b0c7e17b40838911004631b204dc49f080501160198193008a008c01481071221011624f801d008a026c2ff846708ca0e1c1c4885c813718d41874045893e137426f807d130a062c6958107126100c600e81610b6200c44e080450072064c4b68007094226f404d815f0212269c14081cb1846268c29481fb135e09e40c589cd0c020cc42ff41fb808a00e44b680311382064c00389bd0136057c08489a7039616d42d2846506820d1c1a587eb136a26e428a89c5139a0794215850b0f39057e4e883b50762057c4d7409b813600c44e08045032600e44b684a10212269c0e581fb135e09e467b41fb808a00e44b680311382064c08489a703960fb42da85a5068e1fac4dc8515139a07942858796813700c44e08045032600e44b684a1005a16942d889d1021215cc4d381cb0aca25144d783eb0c4607943cc40458066026c4d7849f0089052e26f85fe81370d1c04d89bd006227040a583e3138a00b44dc85d904c1052e019802d08d20d1c4dc8341136a0d4444b409b806600c44e08649135e127c32489af008b0cac6624031805a05840aa8415008a26bc04d80d70062044204dc46708d2064c1058341137a26d4200889906a20d1c4dc4045805a105400e85a50b62127c13c80450326026c4de891707b60f841d289c50ae207ec237409b88020ea418886350bb6195420283210bfe010c2918529122a274433889a2808b09e424f802d120e0074231846708b611a401983110c6a18fc31d85db0caa17e433c865f062e2714195825f137a10041c8838f113222c419085270af6026c02280d9083e15a408e816d0296117c33b866306a60ba212fc46708ca034c1ec825e8657119c23280bf017a26f406989a2862f09e4016849f00660c4431f85f90c6a176c00e846308ce119418b88af11620c8421e800901b10c5e016849f0066119c2328401137a034c67089a284f3009c014803912d9097e4d189bf13a1057e1a589c4806300c4019825f02be09861a089b484bf00b420a85a508ce16c412f857103f622ac45a83d7080226f212fc4af07de0c5a0afc02d120e271412f815f13a1097e20a85a50b6214d42b1857106ad057e1a089b508ce11941a584af138a24340af89bc83f727442b189c082bf100421588ae806707ec0af8025094200cc016825f04f209844944279874a246c01284a1076e24dc130c1cd07fe0f7212fc3a503f6246c0af80250942097c1e183b7153e043450b81cb1aa9097e1d281fb1236057c01284a10066118c2338a49075a292c0868a0f0396062c13c84d514ad07ee0af802500660e94016801d08ce119423481fb135e296c1dc8a4901a6) (q (ReplayFast.packedGroup 6 0x94c11d83e107ce2fe45ff858d0dda20ec05b830487cf123424c8417161a2b8c58383c700f607f428183e70c2218f418543e7986e00fc023819515f10f862468499173e2b6c5c88b7f17320f1c174802300f617746a581fd172600fc1e2c503032903160d88bdb018a08ac57941ef83de042a1a7c879061d0a861ba8504845712fc1e241ef87ce06c424685a90b460d241a3833f0b320d3c28680d50fce0a842c5858f04562d4c5b084df105a1a14345861501fe18f40f782e9165a2b4403d81db03fa2c7c10f8503186e31940238b58845712c40eb81dd17f62e6c1158b08869f16a42d183490b320cfc1a383e7036212641f084b516ae2d8c1a7836d9646078c1b686350cf610142018b5c880b327c185855d074a15221b6c48d0c2a03fc1b68b3100f607f410f8503186e31940238b5c869f123424581db15aa0ba431a86150bb61014282834f06b631445ae4405843e089c0f68b3087c312c40eb81dd0f6a0d1c1a481b1080e101420b83e10f6d10165fc840517fd105e020802305d218d431f80ff0bda1f6c123805c880f2e7c5cc84058b1a1f4a1ffc50d0fa1069e25f848d0932122c2828c65043e2cf4023819b034e0c3a1f3c1b1093216a42d18349068e0cfc2cc83ff0a1a1f9c1f38b3b167e137c416868b0d0e18f433e82e9159a076c58d84bf09ad0f9e0d8848d0962075c0ee826f072612fc020840507ce01ec0fe821f03361844307863d0d120ba441684df17a5101625f822109c2066c62e882c87ff06c4141849917b62d2c5f584b103ba03145f88af3097e0f1c17480410c6a18dc6a580ff0cfa31ac202410b87fe042a202c7db186e2bcc0238bdf08070d6c6324015891a122c00a43ff891a16a42d18349067e166464e83f30426081c598807b03fa089c59181bd07460fe43d082c70e310fe6128825307de0c140bf86c3058e1ad21f9c5a90b4616645a38b4b0a1a0824592807b023a07f41138b1b037a0e8c3d08719088632a43ce43ef8f160b1c38a43e7975216245d743e38cde2b6a1f0cb0d0b1a2c1a1eec48d09162b5402684550c96089c0d48b3316620a8c3dd84d10f790f5e246848b0b462b5402684550c96089c0d48b331662035408f82a304ae1ee21dcc1d30cde2bca085c5a90b460d242cc810b077232741eb850d0eca1f9c0de858f163d0f5e5918b75037a0e8c3b3871307ae11242e1876287af1d9c38982c50eb90ee664e8b4b163614340de876487272e242c48b8e821716a42d183490b32123c246848b02160ee40d4827b0726192a1dcc0d50772047c1eac2570f7d0ee61d187670eb60afc389410b8b52168c2da810b0a1a1d940e98c9d159a0e7405a86d1051e0eb612a87c684df2bd42c48aee821732745a54087891a021c137810b04260ee41e882270d39042e13781b10932042c1d683d10a1a1f9c2c5858f07aa2c745b284bf06862d7c26f85ac87ab12cc25881dd17ee2e5c581822b85d212fc11540d58fce1eec06a82bb19be1f1a1e8c1b109322e545b484bf096607745fa8b01078b008c1dfc2e905f3010431a863f0c6e03fc2f6867d05f10eb60ed81d716d22b3c28687e70b16163c5b58b65095e0d0c5a78b5f05d2137c31c8689105909be24c8b4117ca12cc0eb81dd17aa2e1c57684bf191208ae68a83a0802b089c0d5801503f906a62d482af0562089c03f81fc823f0c1466f80d504b205fc35b86c9057e1b52043c10b010e047c0d48213193a2d0208fc10b023e1d9428681a9993a2da208fc1bd172a2c745c3850d09621f9c2c58b96821716a42d1859709622da45a0850d04261ed2043c48d091616a42d18087035206ac13d801503fa0ee415783ad0f4e09043e84087891616a42da85a3044e08ac04382af05661c3413d864b029a01e41ce800f01720252043c2270772168c1d681d3010e00d40158ace810f168c11383b9075a074c04383bf01aa14340c88b6881ab1c843a887e6810f03c411383b9045616dc2da8087077e147c06a40f1891e122c13d864b002e09ba06ac0d5078a2b7a06ac5b70b6a013400d810b01e2033408f80d4878b2c04572850d05461eea1dfc19116810eb61d183ac87730ee4109820717710ee65f28209174d0eb638987650ece1d6c28682bf17c90e8e0478b5119be1e2435e82530eb9051e24e8146841716fc10543a189361e021cfc02512250e765738cc0819310f4064418b804a062a1c8c4bf102d0e3e24d85f48713115c2a24387895a12221acc0210f0d0d5e07a888886a70f544d2433b82da341219ac5c90c5904d606b8134866700c44e4431985c6048c15a42e9893e3222143c5fb0386074456940ed87860c42061c0c301d9082e20e845c80ef01ec03b8230832b130c1934183839e17ea0b1c25b0f7d014626480510359057e23480a302cd051628e81e309f206ba0a1c089010603ca09bc1830bae11ea08ec07b03fd03962e8866c819304740b681368183118c23288b90e7a112445f4045818224ac016834b008a0d042da85a508ce11a41a3851501922a445508a7d156a142c1a8840111a5032607285b50b4a145418c846708d2101c200842b1132032453b40e588ce11940728401115d03962da85a50a2a118c2328aa71516142c23688f8808b0114060834b15560d0453d892b153e10ac0168319068229ec1a3864c8183011400e8145093e065401c81930a9a) (ReplayFast.packedGroup 6 0x3c408582131692082410985a3060212342d484b10b2e2eac03d81fd044e063c41c824f06da32720c7c2130602143c128825309d6063c5f186f5016a079a085c08701aa042c5a485a301e20c041378b36823f067c1ab410b8b4616a425885970f6a1edc258810b0a1e047a085c7b70962042a078c0f109622d2410987b501e212c42878b67069203c411484b11692084c2d485a30b321eda114c4b11692163c5b984b10a1e0d245b340f181e208a45bc858b042616a42d185970fa508a60788b488353008c0d441b9849e092c3c4418f84a2094c275824d0d8632443c5417582ea1b2c12b86b882eb096412d875c81e316a42d18597091e123424c84b3193a06c40eb81dd02ea084c1048bef17b22e2c5788bab0046010403d811d01e2063c0dc8893049e06a20dcc023042612642c48be906922f8c05681a980ba322c644418f842612341048bab023a16a4287825104a613ac5f186f50692023c1be833f17d21ce4447843d195222320bac5a90b46165c0ba87b511a21edc2878c0b02ea163c1a48c108217143c08541758f6a143c08587d2823f163c2c58c110692302a085cbef17c616241a48be881ab021c5f6810b01aa168c18085a90b2e16dc2da8bcf05ee047c3d783e71076081c129823b057a0b1c5dd86df0fde209c394807b044e05d4114812303ce059c15880cb00d9047e5e782f70b460c042d48597023e081c5dd8015173a06e41d183ee823f2f3c17b85af0b4615cc6098ab9157a13cc3e387cb0f921d742c385850aa2157c29b8241181e16743e187a50d22109428185130f8a0da43e0410b89622dda078c5a90b460c1466f828d029a05fc04a8cb9056103560438bed01e203545bb40f9814208b206ac5a90b46165c0c780d5040e0f9c5dd825104a603e41828cdf02fe30fa07cc83b058e1ca404786de81ab063c3da80d50f5e096c3db82c50d8e023c38d40d58b460c1466f817f187e05342d485a305660352078c5a90b46165c0438bed01e20f9c2d1824d07460fe2078c08717da2ddc2d485a30b2e1ed43ac825701e22e740dd866f161503c63ac85a3002a042c5dd80f1023e1ee41518bbe810f12342d18087060208ac28683ff042608240d484af09622cec59a8b2500f607440fe821f044e2c6c0f0878916a2093c07c80c5168202d456641a98456021c1ff82090426143424685a30b5e15cc0d48b4d166a2c9403d856503a207f43cf822703c106a62d1820904261434180849909660c540d48839049e08dc3fc835306db26dc0f34353836207641138add175e2e942b284db0d0218f417441a989660c540d8820904261434246849917822e8403d81fd043e089c0d48b80862b16bc2d185730412084c2868301062a07443c4879f050a15943bf8baf01ea005414043158412084c286848d09322f045d0807b002a07f45c0821f037a06a215fc2430f5108ae2d18087060212343d8822b095e12c45ab8b4b1672081c0e882f7166201ec0fe821f044e2c8c0f087890a22094c5b480c50d7a02d456a422b8f62021c2d185a90b2e0c0411583e704a220ba15dcd35177908ae2d785a30ae608aa137c2f70f7d08ae5f88d351785069e065826a81ab1edc3d682bb057e1ebc66f871a818b008c02087db0e820172043c48f091a12642d485a3010e144406a81b1018a08ac0d3821304122c9403d81fd043e140c1138b1b03522cec257831506960d042cb8b4d168e2cfc2c488eb11b60ef41e583b106a22d145878b4306a62cf2115c1b1091a12cc0eb81dd034e084c104826f097e08ac5748ba5074201ec33d83e103f908ae288848d093208ac0d48add043e1a72137cb8315ae02b417480230c7e17b403140c5836214442468499091616a42d180c51696069c1038b3100f607f410f8503044e2c8c0f181a916ae12bc1a583410b2e2dec5ba8b630b1a236c1a88b5d03df013c19341a9897e06a2062c283093216a42d184b3096207742cb80c507ce1ed206ac08701aa327407c8213034f14443da40f98a22123424c80f904122c9400a807b163607f425f81bd043e069c59d81a989ae19ec34080ff0c7a30e418741a786960d041f940f98a22122c3b281bd03a62c6c566801508aa2c9410f84e1105a1a1434586150c7a30c40f68b3f0682323c59d40d58a2203545a580f9040e2cc400a8b23037a1df207ccb4b0b52168c3b281bd03a62c8c1eb83dd0a82165a06ac5110b52168c258859701f20f9c2d485a30962165c3b280d5037a074c1f1810b891e12342d4801503520acc13d80cf04d503e628883b90f21021e24685b70b5216d4043810b036207bc1b68213041209bc5928349068e01ec08e84b5167607f428182270452078c58d802b016a34940d38123004e0ac4587813d01f109be0d884b30962075c0ee83490a1a123424c833f072609bc5748bdd17ae2f4c5d2858909be01ec27681fd0d0a0f8610f80ff0fb509be286848d093208ac57a8aeb15de09bc56e83c709be01ec27681fd0d0a1a2c10f80ff0c7a30e4189439397062b5c1c98b8505d2137c145436d810e07bc08581b1091a12642d485a307c22d2c1a48347067e081c2cc84b516ae2d8c598807b03fa089c1b643e1850612642d485a3096612c40ee8597018a0f9c1a483e087cf21b416182c70e66337c41c43e189320a0c25981dd018a081c2d485a30962165c0eb81b104a2))))) (q (q (q (ReplayFast.packedGroup 6 0x1b6093806c80cb01942d186a9083d02c612b8612810f01942d186a900ca016c04380b1083d04fe1b2825104a608ec36b40b183d212c40f3848f091a122c058813f0a0a0bec1ba836485f71234245850504a2094c1ba86ee81631234245836d026d0196058806500e2019402d85a3192604de20383e080f301e41d84065810e02c402d8065083e03541e840658162019420c805b020606e428180e5021a04da0dcc39d04a608ec12686ba826f0e0409b845308a20d141ea4103837217bc12882530d790196246808701620ffc20f80d505f6122c28280a3005616dc2da85af021a108c081806502be01e41a0801b06be033465383288847021c02d80b107fe107c246848b01aa141417d80a3005610641de85b70b5216d42d184b502060414032815f027601e400d80cd024e0b841c485931622206411a8796883f03e402d43ff810e02c420c83bd00b612340dc839d0a060ffc37b810d02310ffe1f383ff00f60b2c692441983ba19ba201c40304a208ec40143f3889e16521eec3dd04a208ec126876a87a3050c3c882351025050e11d824d0ed903e6212842e816310640a1805b01620f442d180f9102608dc21140f98916078c20f835b036202ac24c822707e60d1c07c8209164e08ac594441f87a2123424583150a0a028c05c817f0807204c11b888287a30ef4246848b0542122c1de81e306b606c40558499083d03e61a383d0816303e40a1805b091a02c434e84030f2102c6043805b0286106407c842f05f608a405885b70b6a115c201801500f6095c0b3808b01e5100e1f981d308062dda22bc0f90f210f761ee8789046e1dc20d5c057035510be3c884058492220a07cc4190286016c043824d04761db41de8425068e03e20ddc055037503e6126823b0156123420280f9023a0b343ca84eb16ee2b5459180c516ad10161de824d0932122c00a835b080a0fca212c24d04a21e0a20cc14300b6109420c86fc884b016c0a1842507de050c02d824f0832220a212c24b0f22106620c83bc8847324c44144198476094c24c848b0832078c1ad86d9049a094c20fc22707e60d1c202c40507a30f445ab4419849a105e12986be880f094c12886ee880b1434201c209165d0ffe08e83e6839f02940e743f9897e1f6c30684d687e72b541048ac887df168c64943e796d2082459543e38aa6082a12bc15904ae08b2092c12d024a0b821cec39d0d8208d436d439d8472092c3b841918dfa08e440941438b4632746498191010e016c1ce8c9d07c6123424582a1193a050c1f14191810e016c1ce8c9d07c6064417d82288323021c02d84b1073a32741f1848d091606421b2c3650de208dc36d43e38b46324c1f0c6fd049e220a1eec249046a201a1ebc6fd04961e420dcc1b90bde1b021e5c50d17e90e7664e85a31926021c02d823b04a609443778803028712c40a140d585f602841ce83ca80b71f4406a805b0b460f5c64983d703d201c40b143d78b461aa41c943d58a9212d21d8c13b012909f63ac82410f4508a6246848b0761016e114829701aa09f402d43cb8b6e16d407c810302ce01fc1e5439d8b5216d42d1828f07390f2e1ea80f884fb0ef405a83b880b7035402d41bb84fa06b202dc3bd07720f2c2868ad309161d7c0dd8b2106b62d6c02183470156126402d8b54877b0f5c28783bc87af2ddc2888b688453021c06a8163045201c41c9422982c608a42868ad307260f5c0f141a782e2069a1ebc50d0a1e2d9c055848f0f7e09143d383d7095e04fa1ebc50d09320f5c5aa435b86b6015c19343d7836214343df82450f4e140c0d0819504562d6a1eac2a919f908a60b18b770a222da41e581e307aa2d5c1eb850304510f5e25781e3091e1234245813f0a090f5656a81d3015612643df82450f4e140c0d0819507a308ac5ae43cb96ee2b540e9875e877b14345b343b98ebe0e8e12c86cc87270f543af42a386fa31fa0c0c181091a122c63f83a284af0aa403f8cfc81ab03543e8419182f602e40a1839281ab168c15186a90546035428781910962021c0b18c9d0b5e168c2b982570f5e2f2412287a3091e02d409f81e68547327414b8087193a077425881630f7e09140a187a6839f01ec116419187fe035606a87b505462f3c25885af0b4615cc0c881cf04de095e42487af048a0a143d1811f0f55073e2d1825703232f3c0c8802f1616073c3ac42a38f6a0ee40558c9d03ba2c2c0eb8b9d008206c432784990351050e2d485b50b46028418a82a302850ee664e829702c5035606a87d0876332041d1c0b90727028c282436d862a0d5e2828353814633a218ac0a119d10af666b8c790669069e2e48631066903c6330805c81ab021c07880d5034e00bc0388190834f16bc25885a30ae603541378511091e1abc0f38849034e08a409fc5a90b46067c09f82a386921652137c17f18f5035625885a301aa095e64981628457010c0d440d58b5e168c2b980d4834f2f2c2b28c0c827f089c2d485b50b4616bc16e82e3024604fc0d386a281e303c414b8c9c81e3021c64e81d70a2212c40b180f104531e9c12287be82870b740a182e281e312342d485b50b4603e4050811d028603c41714143827e050c387416382c61b1a0d3c1a70569063e0c78247048a1b2a0c7c7a504b61b12085c08f05c503c62ca834907a103563af825909a21b4a043c08701aa) (ReplayFast.packedGroup 6 0x4ac08c83830a31060615c86e0825706042d18c930255060615c85a319260602065c0cb00350e0e2d485a304360d242cc433585721bfc2d18c9306690df644982471015032625680c886ef20ec41b83e310610db6440824310210d6e20e835b04860a8412e887c86b71074151825d10190cd64428243102909160c0812b9ac604aa0c0c6fd0dde091436c412b9026090c44140cb8b6e16d4065818080db04ac03642e597ca14345f14287850e20e215fc84b108a10ec42142bd829e0b9215cc09102310a8e20d880e8543106c43f425f906e20d412f872881a320cc39b80d110450a1e39982b91055067e2db85a90b6a168c0cf41458a5e328208cc119028a0a1c3d884fd027f04fc1eb405380a60c9a143c119028a09463d88175866a08e40ba4145828a04643d8824d0eed051667f884681a317140b680d0823305143d885a3192604dc08c807105460054038817b02320a1c1be85b70b5216d42d18c9b0172078c04f819f899206ba08cc2bf002a1ec40a282bd04a221a403880a119d214040cf835b011e0d9c2d7836d05420a0c08c436d882a10444638365883622ca08cc119034d0afe3d881450b46324c20142bd8b46324c4174145828a168c64987b1057a168c64982bf0f61051600a814505410d7e1088bac828b168c00a84fd02f60a4c038837f193605121abc14d1a210d4e2268430868b0d1436e824f10110d1611c82370de50cd636c824b0ed90ca601a8c3e85f70bec109820717450bee5d0820917850bae1048b2484bb16bc12e8cc8850f03d41498286854301c415042e582ba02e2150cc9b03d10a1e0878cdd03d109f6272869c81a311dc068866684bb108413e40ef81e6320a068c69f01de14d4068419f9936078a08ac28d1a36067c17540ef8aaa03bc2d485af0cb61884204811507060974299427d872e329a0c1c183050d08ae0b58237054107b60f683e682d71fbc11c86de802b09f400a816b04560afe11c82370ddd08ae00a816b0f7e090c3664015802a33fc115816b002a0af627e82a18db2093c401422b802a13f43d3416b82d608ac11a824b002a13f436c827d99fe005211ec0f71a3d08ae00a8cef02d608ac11c8cff0d7d08ae27e876c845303dc2108d2282d7005427e8cef19fe05aa0f6c211177208145b441458172027c0a241cf839e092411a8802839f1db411b8782838b0d6c0f781e2831f063c0e281cf049208d436b41cf8d9608f436241c5831e1ae435d82370d79063e0c7824b04aa08fc3d2418f8eae093c11c876a82eb1b6411a86be82d71b1c3ac823f0f45058e0e78cfc827f0ee41268174825b08ec12986d8824b112416282bc82330b0439940d58b92310c19a405b827e063c36882bf0f8d005600a812d00e2016c00a811902d6061409681e3042208140b18503015606c424c81990342089c0928195177600845da80630bda1a0c06a89c2837700a418841b38086061e07889c281ab140c1028211036206140cc81db0342089c09280d5032a2eec5da8021068e17741748bb0823304b400a8071023106060678166823304643e84163830a07a208cc16306ce04620b5c48d02c6122c150812c82c7058c096411980b6005408c812c82c71234245836c823312342458119043e14141ba8352823306140f180ab03621234245811905420cfc245835b0332126411381630a1a05ac5708afb03da1854300818900520d1c57b416b8042062430086090c2a17ac02e8043176607b46004163867e12640b1812515fa07b430a8601030d058e01081890c02182430a85eb00ba010c5da81ed18050466055848d09160d5c0c281e30362126428181a1032a058c286811882c730245808c0500420d640218c6e825b00541f780b0824b2b8c1138ada8233087c0d8818503c62bfc1138021176e0624300861503da301c1a080c917e503560f18227177214445dd40c980523522058c1370161030e26087008163058c3e8408582d60b14172401584ae016c0618211040a032400a81b3038a0464194848d09161a7422a8b7e802b1e44061823b04ae032402d820504221db42d1817f060a09bc06a80a1011602142d1817f060a02ac2db85b504520d1c05884990916066400a835b02322ec41158bb48193030c212840501910466571801515b5032606184250f21030e12b805b030a123424582fb0186046406485048233168c0bf830504de0ddc23e81190b4e0d2c25a40c986fa0ca40c040c38f6a09f406485a90b460e2412b808b05f605fc18282d704de016c3ac81c5038e16dc2da80a1018603542d485a307121ecc0bf8229068e0d245828af707922b1a064c75904821e9c02d825705f61d6404785a302fe0c1415b81c50366071c2d481bb065208a41b38349067e04b409287e50fc2171c0b6843d182a0322194c5a302fe0c1406a826e825b168c0bf830505c216a41148349067e04b409287dd08862c12092c125086906ee02d825705f61d6404785a302fe0c14170826f038a06cc0e387170e460354096c5a302fe09bc24585a904520d2419f812d037610d427a8ad8825b04b427a8b0485f70e4c3e841bb8b5216d42d185af03761a8a12bc2fb04ae0bec12683a285f705d43be42578f6a092c3754175882e1d7a053c10302ea1d941d686d0810f0c9c053822c80cb06ac02b83c480b7168c0328c9300ca021c038813700b5)) (q (ReplayFast.packedGroup 6 0xe14474436b88d20e3421c843b119e0dac383438d88ca11a41c6836b0bbd0e3638284450e150e2621b85ab0b4a16621c1c985085626321bec98f0dca252a1bdca7b08562a7a1bbc041008600b21b6c49d0942267a189c4a9078e1624477831286c7158c185863b0c6e19e433e853886c315f41f94081810213a40fe40fd82de03f2196c36100ad037602180ad01e20cb2000c0010012037201bc5a50b46066401b8167183203d40798077035d0d7e2d785a30ae50bd600f805e81df0bcc03b80ef1a4904061d78100810b0bd4042429182fa0a420c4c0290311086e147821a857b128415e421980f6086209fc203027d028e0518c3a86b708141af42eb85d62d2a1acc40d1a310ab615882ad09ce1a7204dc1d90136024464a428b89ae0c2c241828a86a7231439f844311710ce61698148860312fc25081b709b10ace01382b285ff06dc1cf42b38bc20c42155c4410896111c47d421984320aaa04bc0970a2d099e15983c107522f32080c029095a190c133408582020212153c5d106010626256818881a313040684291851e087415382fe846b0b2c11a417782ee1c0a10ec17d051e03d410e827e8483170c1c04235983a337a0a7c2910aae09fc0a78c7c83571afc1278782832b05cc3874101858a1c9a042c40b0e4d01ce39b8887025621ca032c6290109013e2e78cea809308d417988f1009e012402780731a32309c120823500ae1ac403281ab11e2013c08082f3032a05ec0358c4b185e043403f833919b10cee1ba8056832b0bcc0bd806b02ce033403f82b8809309dc0ca823302b205440508048846b08d40278073805601ca126c3790a310906263855912d508d611a833b0122090412687a6848333fc4098235867608d41208cff01221f4219dccff0f22050c048875e8673033c00d421d8b4231ea0e2c1c5043a2d5c24d8b54866f14fc2a0849685ab0b5465b430f861e14441e5430f97e6143c5fe42e598360b92159cbc507562f1a04bc4fd012d0a1e050823284af172c675421b82fa095a0a3c2970b2104a6099872680eb04a41cd8432801b1754180400780ea003449d8003000e0d9c1a989930b6a05942d281550a3a14440a3800706ce01d41a98993192a3214246807d0699051e0ec81dd046631ec20187d080eb001c00185110b6a16941b3851d06a6264c09a85ab02aa056c10b821b146a0acc1828149050d00361a989930072007c1ad8003003a001c0e980ad00ba17b434183a11569001e548800d06a6264c01c8347149e0e9400383b706b22ada006ca91068e293c001849f06a6264c01c8027061e18ec33c863506da24ec19f8a7d028e278403a800c828f0d4c4c98003042e350c20c8146801b0d1c5278353132600e401383390006007424f84e3001a17fc19b833b14d20d8c55b436d95220d1c5278003093e0d4c4c98039004e0c3c0018353132600e41ad863f0bda0d1c527802703a6017a0a3cab7143a0cec0a3435992362a821a9c36d149e0ddc001835306da293c1bd8a6911e224ec1ac86050d120d0453e838f15690dee284800306da293c1a08a7d06a62ad41bb82ef0ca10dde1a38a9086db12b401483530a1235221b1c04701c1001e1e083cd076a2aac4b0800715410d6e23384690082010c1c6435384222ad219cc0bf017a0ce219dc5250a460ce6500872f15410cd62ea8516835706ac0548056864f05fc17f432186720d4a16fc5cb0a350b3e02e85ed0ca50af60e5818a82e301044e7403d807a30a206ac17101a9026e017804d0135015e02b84cb064d0aae155866483ff13f4620822f014a07fa090c46708ca11a44278851070a2132031ca1b1432059a030c06300020182073c0e701c60bcc66d81670242340a15cc01b19b6013411942b787fa0c841fb425781ea043a0bcc25719aa024c047817901610a8e41782c31095014e249805284af05e4047809304ad0a862d4859f0a2d0386022800281b712b41db831a800b038400280da830f010c286849b03a6061a076c01f01d9054e2518152843b12b410e41ab899606aa032c4c500c90a0e05a851884bf013c0ca425d895a16e2121c0f3162508de254865c844702fc1db8cc4843b129424f8b76838b128425384ad17f903160e080c4833b148c29e418d846e1dba0afc2bd06ae02e40af805281ef10a407b841283031e4c3c7841b0f1905a65798bed16962f6c01182e919e60d8a091c1f102460b3c159412b867618ac08d4125905e090c3f840998132096c1be40fd8a6e1074222857e81a3011c0ce4097825614641bd809701a2168c649836c81a30ae404b86fa815f14442878c1281330df41218820812f168c6498119012604640958181066a063408c812b0302344c068816f066a171423b866901fa025c057805903d20e0c10d8217105e1714121812505ee1c943fd847302d216043fb409789f6026404b87f281a3060409583350232024c068818d882a13ec27c85af0a320d6c0c681c508220a8c12182a082d31c940b487ec81a30a4c141816f0b8a16a42d184770cce1a7c0688519069216642ca82b70a6a069c2b6855310dd03460b785c508ee19a407e86630c360a4c14184f909ee11ac09287ef012e02bc02c821d031a125c068825d06ee208a10ec7ef08d616a42798519067e0d240f18199044607ac10e82b705be32a412f412584861c9409287fa8707) (q (ReplayFast.packedGroup 6 0x25f4001809d91e2260401d83a5093e0c2c31a85db0516263419580bb0a9a252c31b867d056604c40608583133606f40f2405f804a01f402288f11302011c495898d0802118c2338465115e22c41c1846d067a2622022c07d004a011c01d816102aa027402f804512f9017e03e8025122225b4001803b074a017a04ec02500fa24444b6804700760e941f4897d0006017e04e830c804b0094001404587ea0442012c0470212017c01d83e901ae05840aa804501920092022c46510850096023805f007624ac1f48045004a29941a08279068e2a2a022c34106f5009621580470212017c012852f01ae01140db814108020d0452f4141886e118c233815502b622c43c6843b087a0a7414981450e760ce41344025925600ec1f4802501ae01141d2846308ce119419882ff13fe05041c289f5115e22c4638843d0d1e191a0a0c16102aa0326478811080bf042406b8047008a01f401d83a5086e017c1fb872f053e06dc01d83a519f5017e0238045036e00ec1d2810d00be032418682111285017e023810d021200942508045036e0074494804100be17b434182ab09ad0426023803b03260fd41f68045036e01f40a0855d08c6119c0848181020a078a0a0c03b03260fd4022846308ca08540a080c10a86195c45e42158006128418086810cfe18f43448387144e295c10a858f187a0bb413642ab8a1a295a14fc97d05fe27c2145c40118e10306231846506a6030421e843b0e8909e6231846704f20d4453d8a7908da1004458427988c61194234889d113611b41bd426d9486222c4ec41459196119c0a28189883622da0a2c46311890266291852501322632057c99f000610dc2da85ab0b4a118c2328469068e26242ca851513361bdc2c4850b011e24ba04cc72f12e5011e3e68333000606f403e809903120db401d83a5086e16ac2d28595008e25f44cd850d0b121e841b181e3021a263a023c33302ca16d411980990312000c057826d037a00ec1d2846308ce11a41c080ab0122023c05a869d03c612443b08323042229c44a18047028909b61998003037a118c23483810122023c05a81e30ec2084413c40af837a10dc2318469069a222c13686f70a22024404787df015e266c13cc20513d109b6523898903da03220c4c003086e16ac2d2846308ca1f341a385950252262454c82110a1a16243f3890311fa024c21e875482530d1c1a0816508c6055423486f70a2202e4048808f11e21f7c0578a8506aa29c2057c5a50b5610dc2ca846308ca08442c488e3086e16ac2d28595133614342c487548133000c1b6899f0132296c3e6846308d20d1c54e8ac50dee02bc1088091011e1f7a04cc1c700760e940dd863f0c1606241088ac480fb09b40ee8333025205942da8233013209e4020803b086e000c0d883a50b5616942ca851700fa02ac0a2849b1a961434464858914b505165628a57093a352a03ec5a504da16d40ee812900720594119809904f2007c03e851705bd01f62da85a50a3a05940aa80b9086e118c234834d111601f426e86f7153a291c54c89df0b12051213cc135007610dc1fd872f0072251c494891d004e149418989428133000c3e684370b5605942d2846302aa11a41a380b90b2a1bdc54e8a990b1214343888297013104a60e48128828b082446f412982c209b40ee8155026a044413685a502aa0c1421b815b026a052401c833303ba06c401d85ab07d215bc0a282b1071204a401d83a5124a0c345134145886e16ac2d28599028909b61998135007610dc2338465194609b41fe82b709620a7a136cca3193a0434001803b074a118c23487cd01220e0437b8a47085a24d201dc03b05b10796286828a82e305840aa81168213292c4c780c904222aba04ec1990d4e0704488403b85560274257803b076609b204ec03b075e0e9c1d982ab02c216c44ab8a4b0212283c08389290006038401c81c103320a040f28c2313e209cc3b9403b8556246c01d8a4907920eec4af8a9f0212285c0838937000603840b882e880770aac48d84af013a00ec4af409d8556246c13c809c85570aac21b85ab0b4a1652155c2d705560dac3a442ab88c61194155833f087210fc3a9433f88ca118c155874f088a1d3216cc2d708c6119442c8857087a1cb216bc46308ca0e3416b8445087e218a16bc08f05b20cfc2318393072e21ac23182d7106d0e5e231824f0dd10e4e1c6808f08ca10e437382d9049e10e419f846510ce0b5c41a438d86d6023c16c833f071a20c416b885a871b093c371436b88c62164232843b10ad0b7e231846907010b661cb838d072610fc16c833f086e16d42d585a508c6023c04986cf0fca0dac16b87c504b61f8c2ca891b12be0f24524834705bd0e5e0a0833e87270b64231846501261f7216cc38d08720cfc1c982d908ca1f3a1c9c38d0872111423280930fc10e3623288a5071a0e4c04987d687270cfc16c87b2871b10ec23188a6870b27f420089f4867f0e2419f8385088a10e42328866870b0e2419f88dd0876216a1b5c46308ce11943ec87dd070a1f5219fc389067e0e342318397087e216219fc36b071210dc0aa815b0292245c049846314622a2c1cb8347067e2924493858f0fca23a410a83c7131a341c554436b8712023c231836b072e0e4c42c439788c61194431439388c610fc462438d88c6119c23288f511f6) (ReplayFast.packedGroup 6 0x6f4016803306a2000418f4047808a009c02386f90005011e31b867d00760114001801d093e16ca01dc059008a0c240188005000e118c23380af008e2a342148107074a0f941e7803a815f016401880af021a011c54640af8b6216942b9855d008a00c400280070b4a16c41ec80030aea038400e849f020e064c0138223142e06fc68b4059800a001c1a48005000e02bc1ed8193008a000c24f8058815f02bc18b8401000a001c1a48a8a815f001400380af0692298a057c8f10061027602281b719f5026616280d4808b0014003834b0136290c01885b50b4a11a400188f114ae28fc0238a470a2a0fc2018c005000e02640188349126900c604c8005000e0d2c018800306ee011c5238989005207340224059800a001c1118a8b07b21cbc54e805913f5026e0028343000d02661b385b50b4a118c23480990a3a1bda04cc36708fd01f60028007131a0f6c4a540598952272a01dc95d153a2a2c11b8a46806300c409a8b6c80630014003816102aa04d402c803b000a001c02c83d900fa06c401c81d7066600c4001849f004e00740b285b50466119c2328099126e0edc090885710aa1fd41c582211232222c498832f0d560c4204cc49f004e00741df405980fa06c401c81d7066600c4001849f004e00741df8947079a02644a3849f1396016204cc0bf013100c6018807d02ca16d40eb82330666000c2d2851705561fe411089d9042e1a742468c9a80fb026c0018005000e16d42d585a508d200d41a586af17a2295c51389290b2e296c2c58349068614545238a430a161e8403e88da8137000c01c86af006a2f442d285ab0b2e026c1d28005000e09d41e7809d093e009c00e83110c6e19f405780bf126e0e8455340af8006127c01c80270b4a16ac01a8bd10d5e165c04d83a5062218ec33c863f0bf20074002800701be0d241a180af14722a145538523033a180c163861913d2085c64e40af8c721a240578a7914622a2c26f858b041902be31d86790c6a00742918153029628aa04ec49f004e00140038947158a2aa451d8475017e18fc31c85f90d12037c1a48343153a2a1c285838f09be0b1c276409b800a001c231846508b2024c64e4099893e331203ec1c106a20a5202fc777105e0954370405988ce119448e80d3126d011e0028349000d00ee1f28110806300141a58006804b263420084b6800b0094023803b074a00c4001800501c206dc02c839f13d61284232846701a60c6c50b4059808e00942d88161000a03840cc8281000600c4250801d00760e94233819307ea34c46118a0f142e27ac0dd81010a5218d41308a12808f00140708003006206dc01d8047032605141fa83ed00fa15ac4244047804a16c40b0800501c206641408003006206dc250803b074a062c6878609017617dc19583310a5e0422002c0030062011c0e580050b6200942d28573094200ec1d28cf90135011e002800300621284012803b074a283c5118029037618fc30581c7138d00160188185000a009451180030b6a16941a38a150a2a04a2002c059032600ec0018031074a0af430485f7000a04c40234059807616c401285a50ae6000c1f58471109100c6012816102aa016409a810f0132016409a802502c2055402f80250132016401c8135006210dc2d2815502b6283c0e483030292289c09982f70e51026602c8031000600942d285b10ae60264507809b9a6a296a04cc025086e16d42d581650b4a055404d83470a2a165463d8233018101660188059122225f4057803b004a05840aa83f500bf1fac089403180b2000c01d83a5093e00c401380391222017c1858ce30131017e0c98039000600ec07083ed013a263a018c003093e009401d83a5062218ec31b86790cfa00c44bb809901c2017c1c883ed131d02660128977000600ec1d285a508c616c42328573133e159404c88bd118610ec60f40318006127c01d83a5062218fc2fc830900b2009421b81610b4a118c2d88465026a00e405e803101c215cc1fd80d10e5e282c4f5891d04fe159466888bd0126195a05ec039026a000c24f803b074a0c4431f85f90612009421b8199017a0fec3978b6d11e2034406489ea81a300ec1d288ec817b00942d88161050200e4001849f00760e94188863f0bf20c2405e813301ae034406c40d7826a00ec21b846708ca034c06b83f681b307244f640d7896200942d88161050200ec2da846702b611a4297826b04d2004c00b8cb5064a133424b81f505a2109c0fd40bd81b202ec05e80bf065630844fe40d18072000c24f803b074a3382064c6370cfa18d407f801d037e13642b28a0b14e609cc068405f804a25dc001849f00760e9418886370cfa18fc2fc801d037e0e4426c898f0aca267c1e980c880b3035c0c980390006009401d83a500b210541f5805f141e0df423a8023039a06d431f8d470fd1017e01d80d70326051402c83eb007205c400181d500760e94424856514b633ec4cf405980b2017a0b8c059004a00ec0b081551aa10516012803b0b4a16c4699857281af05540b08059004a035c0874141889210ec398410987be02ec1358330819326346ab894a81830304047824480fb00ec1d28cfb1495017e0b88025804a066421b85ab0b4a118c23280e10b2a0afa023c4370b5616942ca80c0808b1a946394025808a043403e802512da0114023898f00be)))) (q (q (ReplayFast.packedGroup 6 0x2840598cd302c608cc2d18029060a03e2024c075005601b403d800304060894113804d0106146403a8021077a02cc04083270b860c140ed88c10b42174402488c7021a10441b2808c810301c407c4075813e01d40408519000609dc37b85c303c6040a04fc0211682084c5b44081862a000a03ac519010201b403a8002813b02740608736813b0b0c1608744811b00845b88213168901b601080cd05d500260e28b5715aa2ddc5b881d3078603b4159863f001217b417a406780422c5c1098b0e804b01ec0128d1c805316a401580b300ce01b406582b0804308441078003043e080c5f681c7004209dc5c68029014208cc08c855d011a03fc33d8300811b1f6c0618af304be2f7a01fc349007d00b604d8253018900a6108820f0406000c0108277171a00b41a38bdb00522fb425f81c70176141c02ac241016100b6107821104062f9428c805c80430154108820f040a2eb40018bed0942071c0168af3004202345ed834715e62fb45f280dd17be0d04196408d805a2bcc5f684a1038e023405583750352015c0218bde811b00b403ac22519d100b6113822517da071c03d82f3005602d402682b9050602cc5f28031005a144458c8be701b62f6c1a5834117d62f841d9842b115201d445d40558422083c1018205175a020428c834717b6000c113822500f60154015804d01073494000c173000101561848168804b01ec012813d00aa00c2040c20300c302c40a3813e80bb02c42e186f6808b32dc05840418492092c377403f8056054466d80e30291008e0638148801b0104011805d0bce17b407f863f03361204644400381060034101808d008a081c1098b3115aa2ddc13e869d03a612440018347038a2d5c03080ab017a0cd405c81e3051a06bc01f81a880c3080c13e822b066a0182001c08304060114103821316621a7424a808116c62ddc0468ad503a601ec0fc800d0a320ef40568b6906ae0ab43c8800303c501160468083001a080c5a48acd1696126c28681d304122c9413e809d066a018405580a3068e2cec01182e9030e01143c88b3d013e2c6a051c09d001a020c0468b4b04122c94101827d066a01840bf869d092225e40af80ae813b020c5a58b4909360234566822b015602741a38b3b00460ba40c3804508062cf458d824d00ad023604182030192081c1098b31010209f434e8b630922034419a808d016a028c1de8b6903de0d545ae40c98106080c5a48b4b0a1a0824592808104fa1a7424880d1066a023405a80a3168207bc064889e81a308ac141840280c3080c34e8495092201ec0fc81b903c60a340d7800f002e30fc3228234800702ac13d8061184a2d7458b801f000502b604183bd0a320034101805b0372078c14c828d023226b4057820704262cc456a8b6916ba02040568b6306ba0802057c08304062d245668b4b16822cf40568209030e2c9417780ae819b081c1098b3081932cfc1a88b3c81830b1c44340bb893e0d3a057c081167d027e14689ac8137010425f81d30046127c04d40838422083c041809f016a1c7c05782a5028e02e60a18790815f083c1088bed0106027c05a8af30042128438f80ab0806073c283837903c6015c0d98bde813f0844102820f04062eb413e822b066a02360a381b88107083c1088205013a170c04682a5175a2f940bf83050b46080c04080a30105023604e81470119027628c840281370fe426b823901e1023628c81b880c309ec4d6400d815e080c046808100c2027c59f800d064e026c13e869d016a028c2488b4103de027459e409f813e02be006832703d233fc1ee409f842200341938203011a0204030809b04fa1a7405a8be1014612445f281ef17be02761a88071013d003600681e90406023400681e10056013404e409f831a1e1204ec69d00f6124405d81f8811b0184175835b00c3083c103821316620274101807b03f21a74248808d041e084c33982f7015e02ac193807103be2b5404f800f035e09c414486270bd6018204fc2030176027c0bd80b9017b0dfc20140bb803606bc0938263055902be2c8808d05ee05aa04ec09d001b080c0c7800d03710236046820f04262ce204ec327039d026e04681c303a22d22046cb3504222f0a041c847107a0da4422407d82a233c2031c2f101ea001a02cc319055d01460bd80a1000d011e1ca8320808b074c25f82f8807702dc0184001800203ba01cc00101cd00ce0008050806300042bc402d80020332012c0010271007600084c8801700042dd40078002059a002c0010112020c079808d02e60bcc0508167032a34340d0816280070d4402182cf06e100060058005000e00040c983db008a000c01c8309006205940b0815502b60414083801d04ba06dc0e580e104ce018a00ec001008a01f41d4898e801701140188005000e002c2568029003a0f6c001809d19f61c7407081cb0c7619e40828107142e288c23888e6803b00040c9400b808a002c24f80028017026c000803b008a00c400280070006064c01c801d07b6261418586350bb6002c0168351063a0094083898e8017011401d800100720c2c31a85db01362614018800b10bd000604d803b008a009c00186f90c6e19f424f801d00620004542850b09a600cc0708a870ac6159453d810d142500ce00181bd008d000601d8045004e000c37c863f0bf218d42ed801d008e) (ReplayFast.packedGroup 6 0x1600280148017004c0054033805e0494370403199de17546758cff0eee1fc411f86e0803b007442240178ba6025a00ac017002a0354039402f8122001a005c0190732002a011c023108d00b60d081f280571b8442382470fe100a623082e6804f1ac401380570916021a013c6b100ae1a4c029822c804b1b84417825b108d008e370836f108900864248825050a20ba00fcacb10950076425882902561caa00bc0851596221a00ac8c50e7e2204032873f023621da007c73b08361d0a005c0fb081d0026395882f058a212a003c0010f6100161a981410e8a10f445f40038842235a000c0010006080c00482508003000467780070009000600080710016000c096400b80060642003c0710003000c1018007001200042e580210a2e005408c800f003d0006003800900060004101801f002e173c28b80150016003e00e8c848017332427b85a906be14bc642819703ce003c008819f03fa053c005401f8012000c00b81750012000c0f4801d853208aa00bc0030012080c0038119066a08aa004ccff000f000c3f8823b108d000e0038003002e13f435983350011005e001813f002e001c1018c61005a0a6c08c4017800603e2005c2dd04ca0162003c203003e002c072817d0232001c147821d18f6168434b822500c601fc067802b0571001e101801f01ca046419a8003027e080c00f80e5023205f40058003000202840358007046632fc248811c8017007c000820301ca05f408c800b05220a3c10d80f5034a31ec01c80368017007c10180e502320cd4001813f0002086403d8203003e039408c817d00060bcc0508027046600942e682cd0066002c011801d023a005c2468495025e156c023854b06c100960018203003e039408c80a104663274000807b004e08640be82f305c20aa401982fd03061dda00fc003003e0092013c13b01120102012c2030006029c0478001004a080c16d402582f602840458006804700740d640038006095c0018cef00520012006c16f01fa166c10540058dc2093c41740038406001400680250046000c013817703ce04640d0823100fa080c08c802f0461000e1018005001a000c09b402f814a340a001c00318c1009601781d9045e00540cb4023801a001400082030046045401381e7034606840188703029a0544118801506be32b4012852b05c100c618382030d62000408c823102b205440ae80a518f616842cf85cd05c20ad463a805700fa045c07580f6805b31842d1826e8047080c006800105c6008c0f381a3004a318409b4025823213fc19b835e8047080c002800d03ae008c117400d805a080c0008005001a0b2c012400d800a080c018803503ce00340508328806b080c002802d006207640d08329044e08941798c81007600d403b8242806f17341704031852e00b609b80050002080c0508029005a0b6c0bd8035000d00b61698025804a3292006c02f03b200340cb40298002080c085402783ae0a6408c822e800b00041018005004e00b40f081e9060e068c0148030800f0bcc0fb82a901e6001a018c02b00f2324c0be8036805b0a5c0134029815208941c086f703d9009e10180b1000b01c4002829703d10096246811c800b00140f4820300470a7408c40058002318403b8203000a0b6c154808b0081003600a82328003003400082031939007e67f8008801b00041018c9b1a86123400a800d0d3a007c17d8023004a009c01f8147068a15945f88209175d009e103821305762eea012c8d9054e016a011c01f001a0c9c67f8402803f080c0008c9b091a003434e803d03ae0774018803f00520094013802c801b080c0008c9b002a123401a80770086025400685190a2e0d2401181d703b2068400f4023846634840ff815902a2008c60e400d801a080c0008c9b002a01dc01a8043012a1264022821f0362075c0ee827700ba01545f18b8715da0b941fc400d8406000464d8015001a0cd428b85cb054500361098203000200d464d801500ee010c04a80450406000464d8043043e126401e81b103ae077413b805d00aa30245808b95001a0fe2021c2030002326c00a8077091a00d41438c610342047400d812700830bcc0798050801b094c006830e807f2eac1048bec8063081c1098b7f17762b8c0138bb0805b2bcc1048adc80532e941048bda804f00b411d809a804b2df41048b8c8043172c28b80150232332429f835e803f340c0ab4003802a326a000c003000209dc101802900da007c03d805518820544684800903c6056401f8d24800300c4101800305e6007c0368225004a019c0108029068e000459d8027044e0cd45a480410a0e0dcc05d8057097a2cf2000c20300060bcc00f806d044a0094033822700520d1c01080010061002602081aa8003084c1018ceb066a172c020809d001200ac0268000801304c45bb8b5715aa002402183c906922dd2021c02708ea18fc2ee85f916ba037c1ac80bf16dd00c61018061003f00a400180a1003e08cc05b85a3060a334c05a81e301f1007e014837f005202dc05a8003014202ac036802105e6010c5668b4b1692074c2868791034200c4033801f030e0cec59e4043805202d4055802104262b545bb81d306ea015c5ae8347008607140d48b56805301b403d80030406027c03a804904ee00a469281790a321bda014c003009201d4036807b0406)) (q (ReplayFast.packedGroup 3 0xcc00f86e1000a000c005882f002a024c395400b910e232c0c481a6800b007c010800d110e232c456841d034d000e01083a50452002c00e801303d6000c002400d80420034455801911090036006883e80171084005401d804e08f441f401b995e07c40ac815d004e32aa000ccef00021ec400d8c930b9a051c66a829705aa0b2401586b103d6008c00e401b992633540a380e5000e00ac37b829705aa173416488490b7a05f408a854f0e56211400d884b02da209423b86630aa620f442380291051006e20a841d009620fa00cc44501a9000e0b980e9000500460088019005a348200ac4490131004e034806f0035) (q (ReplayFast.packedGroup 1 0xcc2e0811f000200cc0278017108a000401984fd1a16013c00b85c1054214641b380210022000c091801b0012002c4178015001e069a001c0010042) (ReplayFast.packedGroup 0 0xbc00080310002000c02f4001804a00043bb884704b21b82001c0070002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20830 : (runProg 6 (evenMask 217) (s20830,get4 s20830 0) p20830).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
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
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6701 := (m.poolC false [51, 53] [30] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h36 h70 h76 h88 h90 h100 h102 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4381 u26 26) u36 36) u90 90) u100 100)
  have u81 := (R (R (R (R Z4382 u26 26) u36 36) u90 90) u100 100)
  have u33 := (R (R (R (R Z4383 u26 26) u36 36) u90 90) u100 100)
  have u97 := (R (R (R (R Z4384 u26 26) u36 36) u90 90) u100 100)
  have good : Claims4 f s20830 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5451,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1075 u81 81),Z6436,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2191,(R Z7773 u116 116),Z2191,Z2191⟩,Z3488⟩,⟨⟨(R u65 Z239 65),(R (R Z5713 u36 36) u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1392,(R Z6620 u116 116),Z1392,Z1392⟩,(R u49 Z2509 49),Z3799⟩,⟨⟨(R u79 Z557 79),Z5869,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1654 u88 88),(R Z6867 u118 118),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u127 Z2850 127),Z4880⟩,⟨⟨(R u79 Z793 79),Z6200,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z2081 u100 100),Z7332,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u127 Z3166 127),Z5255⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5507,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1130 24),(R Z6488 u118 118),(R u24 Z1130 24),(R u24 Z1130 24)⟩,(R u76 Z2272 76),Z3575⟩,⟨⟨(R u79 Z334 79),(R (R Z5766 u36 36) u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1447,Z6660,Z1447,Z1447⟩,(R u49 Z2545 49),Z3861⟩,⟨⟨(R u79 Z646 79),Z5984,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1789 u33 33) u36 36),(R Z7185 u116 116),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,Z2912,Z5085⟩,⟨⟨Z949,Z6242,Z949,Z949⟩,⟨(R Z2133 u97 97),Z7423,(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u127 Z3249 127),Z5311⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R (R Z5545 u26 26) u36 36) u90 90) u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1189 24),Z6538,(R u24 Z1189 24),(R u24 Z1189 24)⟩,Z2355,Z3642⟩,⟨⟨(R u1 Z426 1),(R (R Z5783 u36 36) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1514,(R Z6706 u116 116),Z1514,Z1514⟩,(R u49 Z2610 49),Z4781⟩,⟨⟨(R u70 Z714 70),(R Z6022 u118 118),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R u102 (R u70 Z1957 70) 102),Z7241,(R u102 (R u70 Z1957 70) 102),(R u102 (R u70 Z1957 70) 102)⟩,Z3002,(R (R Z5154 u36 36) u100 100)⟩,⟨⟨Z980,Z6276,Z980,Z980⟩,⟨Z2150,Z7633,Z2150,Z2150⟩,(R u63 Z3267 63),Z5365⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R (R Z5574 u26 26) u90 90),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R (R Z1260 u17 17) u26 26),Z6574,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,(R u63 (R u15 Z2421 15) 63),Z3756⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z5842,(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨(R Z1551 u90 90),(R Z6790 u116 116),(R Z1551 u90 90),(R Z1551 u90 90)⟩,(R u49 Z2707 49),(R (R (R (R Z4816 u26 26) u36 36) u90 90) u100 100)⟩,⟨⟨(R u79 Z753 79),Z6156,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2027,Z7268,Z2027,Z2027⟩,Z3082,Z5203⟩,⟨⟨(R (R Z1018 u88 88) u116 116),Z6336,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2172,(R Z7710 u118 118),Z2172,Z2172⟩,Z3324,Z5411⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5462,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u24 Z1080 24),(R Z6444 u118 118),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2212,(R (R Z7830 u116 116) u118 118),Z2212,Z2212⟩,Z3495⟩,⟨⟨(R u70 Z284 70),Z5729,(R u70 Z284 70),(R u70 Z284 70)⟩,⟨(R (R Z1415 u12 12) u26 26),Z6630,(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,(R u49 (R (R Z2524 u17 17) u33 33) 49),Z3813⟩,⟨⟨(R u76 Z607 76),Z5918,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1712,Z6880,Z1712,Z1712⟩,Z2870,Z4889⟩,⟨⟨(R Z887 u17 17),Z6208,(R Z887 u17 17),(R Z887 u17 17)⟩,⟨Z2089,Z7349,Z2089,Z2089⟩,Z3194,Z5265⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R (R Z5522 u26 26) u36 36) u90 90) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1171,Z6500,Z1171,Z1171⟩,(R Z2289 u100 100),Z3591⟩,⟨⟨(R u79 Z346 79),(R (R Z5771 u36 36) u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1481,Z6672,Z1481,Z1481⟩,(R u49 Z2549 49),Z3875⟩,⟨⟨(R u79 Z657 79),Z5992,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1815 u97 97) u100 100),Z7193,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,(R u49 Z2932 49),(R (R Z5104 u26 26) u90 90)⟩,⟨⟨(R Z965 u81 81),Z6250,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2138,Z7440,Z2138,Z2138⟩,(R u127 Z3254 127),Z5324⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R (R Z5549 u26 26) u36 36) u90 90) u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1193 24),Z6548,(R u24 Z1193 24),(R u24 Z1193 24)⟩,Z2364,Z3661⟩,⟨⟨(R u65 Z441 65),(R (R Z5787 u36 36) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1528,Z6749,Z1528,Z1528⟩,(R u113 Z2635 113),Z4787⟩,⟨⟨Z720,Z6102,Z720,Z720⟩,⟨(R u102 (R u70 Z1965 70) 102),(R Z7245 u116 116),(R u102 (R u70 Z1965 70) 102),(R u102 (R u70 Z1965 70) 102)⟩,(R Z3014 u90 90),Z5177⟩,⟨⟨Z984,(R Z6284 u116 116),Z984,Z984⟩,⟨Z2154,(R Z7670 u116 116),Z2154,Z2154⟩,(R u63 Z3274 63),Z5371⟩⟩,⟨⟨⟨(R u76 Z175 76),(R (R Z5581 u26 26) u90 90),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R (R Z1283 u81 81) u90 90),Z6588,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,(R u127 (R u79 Z2447 79) 127),Z3761⟩,⟨⟨(R u76 Z498 76),Z5849,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6829,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u113 Z2745 113),(R (R Z4822 u26 26) u90 90)⟩,⟨⟨(R u15 Z760 15),Z6168,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2038,(R Z7276 u118 118),Z2038,Z2038⟩,Z3088,(R (R Z5208 u26 26) u90 90)⟩,⟨⟨(R (R Z1022 u88 88) u116 116),(R Z6344 u118 118),(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨Z2176,(R Z7727 u116 116),Z2176,Z2176⟩,Z3352,Z5417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5469 u36 36) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1089 24),Z6460,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2240,(R Z7850 u116 116),Z2240,Z2240⟩,Z3505⟩,⟨⟨(R u102 (R u70 Z289 70) 102),Z5750,(R u102 (R u70 Z289 70) 102),(R u102 (R u70 Z289 70) 102)⟩,⟨Z1427,Z6640,Z1427,Z1427⟩,(R u113 Z2530 113),Z3829⟩,⟨⟨(R u76 Z613 76),Z5964,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R (R Z1736 u33 33) u36 36),Z7043,(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,(R u24 Z2878 24),Z4902⟩,⟨⟨(R (R Z911 u81 81) u90 90),Z6218,(R (R Z911 u81 81) u90 90),(R (R Z911 u81 81) u90 90)⟩,⟨(R Z2107 u33 33),(R Z7360 u118 118),(R Z2107 u33 33),(R Z2107 u33 33)⟩,Z3200,(R (R Z5274 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5535 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1179 u88 88),Z6512,(R Z1179 u88 88),(R Z1179 u88 88)⟩,Z2342,Z3618⟩,⟨⟨(R u70 Z383 70),(R (R Z5775 u36 36) u100 100),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1496,Z6688,Z1496,Z1496⟩,(R u113 Z2576 113),Z3884⟩,⟨⟨Z671,Z6000,Z671,Z671⟩,⟨Z1886,(R Z7200 u118 118),Z1886,Z1886⟩,(R u113 Z2958 113),(R (R Z5110 u26 26) u90 90)⟩,⟨⟨Z970,Z6258,Z970,Z970⟩,⟨Z2142,(R Z7451 u118 118),Z2142,Z2142⟩,(R u127 Z3258 127),(R (R (R (R Z5330 u26 26) u36 36) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5561 u26 26) u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1197 24),(R Z6558 u116 116),(R u24 Z1197 24),(R u24 Z1197 24)⟩,(R u102 Z2385 102),Z3670⟩,⟨⟨(R u65 Z450 65),Z5823,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1535,Z6760,Z1535,Z1535⟩,Z2665,Z4796⟩,⟨⟨(R u79 Z744 79),Z6112,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1978,Z7251,Z1978,Z1978⟩,(R u63 Z3024 63),Z5187⟩,⟨⟨(R u24 Z988 24),Z6292,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2164,(R Z7687 u118 118),Z2164,Z2164⟩,(R u127 Z3297 127),(R (R Z5379 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u76 Z184 76),Z5650,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1341,(R Z6596 u118 118),Z1341,Z1341⟩,Z2467,Z3765⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z5856,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6836 u116 116),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R Z2778 u38 38),Z4856⟩,⟨⟨(R u15 Z768 15),Z6182,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z7285 u118 118),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,(R Z3118 u116 116),Z5219⟩,⟨⟨Z1051,Z6412,Z1051,Z1051⟩,⟨Z2180,(R Z7732 u118 118),Z2180,Z2180⟩,Z3412,(R (R (R (R Z5421 u26 26) u36 36) u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5491,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u70 Z1110 70),Z6474,(R u70 Z1110 70),(R u70 Z1110 70)⟩,Z2245,Z3525⟩,⟨⟨(R u15 Z309 15),(R (R Z5762 u36 36) u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1438,(R Z6648 u118 118),Z1438,Z1438⟩,Z2541,Z3848⟩,⟨⟨(R u76 Z617 76),Z5972,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1765,(R Z7126 u118 118),Z1765,Z1765⟩,(R (R (R Z2908 u88 88) u116 116) u118 118),Z5070⟩,⟨⟨Z917,(R Z6226 u118 118),Z917,Z917⟩,⟨Z2113,(R Z7393 u118 118),Z2113,Z2113⟩,(R Z3227 u118 118),Z5296⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5539 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1185 24),(R Z6528 u118 118),(R u24 Z1185 24),(R u24 Z1185 24)⟩,Z2349,Z3635⟩,⟨⟨(R Z404 u88 88),(R (R Z5779 u36 36) u100 100),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1503,(R (R Z6701 u116 116) u118 118),Z1503,Z1503⟩,(R u49 Z2595 49),Z4768⟩,⟨⟨(R u70 Z702 70),Z6012,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u102 Z1905 102),(R Z7236 u118 118),(R u102 Z1905 102),(R u102 Z1905 102)⟩,Z2986,Z5147⟩,⟨⟨(R u24 Z975 24),Z6268,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2146,(R Z7472 u118 118),Z2146,Z2146⟩,(R u127 Z3262 127),Z5352⟩⟩,⟨⟨⟨Z141,(R (R Z5568 u26 26) u90 90),Z141,Z141⟩,⟨(R u24 Z1201 24),Z6566,(R u24 Z1201 24),(R u24 Z1201 24)⟩,Z2397,Z3703⟩,⟨⟨(R Z481 u12 12),Z5835,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1546,Z6775,Z1546,Z1546⟩,(R Z2671 u36 36),(R (R Z4803 u36 36) u100 100)⟩,⟨⟨(R u79 Z748 79),Z6136,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1990,Z7261,Z1990,Z1990⟩,(R u127 Z3063 127),(R (R Z5194 u26 26) u90 90)⟩,⟨⟨Z999,Z6312,Z999,Z999⟩,⟨Z2168,(R Z7694 u116 116),Z2168,Z2168⟩,Z3317,Z5404⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z5684,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1366,Z6608,Z1366,Z1366⟩,Z2491,Z3774⟩,⟨⟨(R u79 Z550 79),Z5863,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1629,(R Z6854 u118 118),Z1629,Z1629⟩,(R u127 Z2837 127),(R (R Z4862 u36 36) u100 100)⟩,⟨⟨(R u79 Z788 79),Z6190,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2066,(R Z7291 u116 116),Z2066,Z2066⟩,(R u63 Z3128 63),(R (R Z5229 u26 26) u90 90)⟩,⟨⟨(R Z1070 u81 81),Z6422,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2186,(R Z7764 u118 118),Z2186,Z2186⟩,Z3420,(R (R Z5428 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5454 u36 36) u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1076,(R Z6438 u116 116),Z1076,Z1076⟩,⟨Z2197,(R Z7774 u118 118),Z2197,Z2197⟩,Z3489⟩,⟨⟨(R u70 Z275 70),(R (R Z5714 u36 36) u100 100),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1394,(R Z6622 u118 118),Z1394,Z1394⟩,(R u49 Z2514 49),Z3800⟩,⟨⟨(R u76 Z599 76),Z5870,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1655,Z6868,Z1655,Z1655⟩,(R u127 Z2852 127),Z4881⟩,⟨⟨(R u79 Z794 79),Z6202,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2083,Z7343,Z2083,Z2083⟩,Z3177,(R (R Z5258 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5510 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1155,Z6492,Z1155,Z1155⟩,(R u76 Z2278 76),Z3578⟩,⟨⟨(R u79 Z335 79),(R (R Z5768 u36 36) u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1452,(R Z6662 u116 116),Z1452,Z1452⟩,(R u49 Z2546 49),Z3866⟩,⟨⟨(R u79 Z647 79),Z5986,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1812 u97 97) u100 100),(R Z7186 u118 118),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,(R u49 Z2920 49),Z5087⟩,⟨⟨Z950,Z6244,Z950,Z950⟩,⟨(R Z2135 u97 97),(R Z7432 u118 118),(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R u127 Z3250 127),(R (R Z5313 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R (R Z5546 u26 26) u36 36) u90 90) u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1190 24),Z6540,(R u24 Z1190 24),(R u24 Z1190 24)⟩,Z2358,Z3644⟩,⟨⟨(R u65 Z434 65),(R (R Z5784 u36 36) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1515,(R Z6708 u116 116),Z1515,Z1515⟩,(R u113 Z2632 113),Z4783⟩,⟨⟨(R u70 Z715 70),(R Z6024 u118 118),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u102 (R u70 Z1959 70) 102),Z7242,(R u102 (R u70 Z1959 70) 102),(R u102 (R u70 Z1959 70) 102)⟩,Z3003,(R (R Z5155 u36 36) u100 100)⟩,⟨⟨(R u24 Z981 24),Z6278,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2151,(R Z7641 u118 118),Z2151,Z2151⟩,(R u63 Z3268 63),Z5366⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),(R (R Z5577 u26 26) u90 90),(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨Z1273,Z6576,Z1273,Z1273⟩,(R u127 (R u79 Z2437 79) 127),Z3758⟩,⟨⟨(R u76 Z486 76),Z5843,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R Z1552 u90 90),(R Z6791 u118 118),(R Z1552 u90 90),(R Z1552 u90 90)⟩,(R u49 Z2719 49),(R (R Z4819 u26 26) u90 90)⟩,⟨⟨(R u79 Z754 79),(R Z6160 u116 116),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2028,(R Z7270 u118 118),Z2028,Z2028⟩,Z3085,Z5204⟩,⟨⟨(R (R Z1019 u88 88) u116 116),(R Z6338 u116 116),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z2173,(R Z7715 u116 116),Z2173,Z2173⟩,Z3326,Z5412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5463,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1083,Z6448,Z1083,Z1083⟩,⟨Z2214,(R Z7831 u116 116),Z2214,Z2214⟩,Z3496⟩,⟨⟨(R u102 (R u70 Z286 70) 102),Z5739,(R u102 (R u70 Z286 70) 102),(R u102 (R u70 Z286 70) 102)⟩,⟨(R (R Z1418 u12 12) u26 26),Z6632,(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,(R u113 Z2525 113),Z3816⟩,⟨⟨(R u76 Z608 76),Z5934,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R Z6881 u116 116) u118 118),(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,Z2871,Z4897⟩,⟨⟨(R (R Z888 u17 17) u26 26),Z6210,(R (R Z888 u17 17) u26 26),(R (R Z888 u17 17) u26 26)⟩,⟨Z2095,(R Z7350 u116 116),Z2095,Z2095⟩,Z3195,Z5267⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z5529 u26 26) u90 90),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1174,Z6504,Z1174,Z1174⟩,Z2300,Z3596⟩,⟨⟨Z353,(R (R Z5772 u36 36) u100 100),Z353,Z353⟩,⟨Z1482,Z6676,Z1482,Z1482⟩,(R u49 Z2550 49),Z3880⟩,⟨⟨(R u79 Z658 79),Z5994,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1817 u97 97),Z7195,(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u113 Z2943 113),(R (R (R (R Z5105 u26 26) u36 36) u90 90) u100 100)⟩,⟨⟨(R Z966 u81 81),Z6252,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2139,(R Z7441 u116 116),Z2139,Z2139⟩,(R u127 Z3255 127),(R (R Z5327 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R (R Z5550 u26 26) u36 36) u90 90) u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1194 24),Z6552,(R u24 Z1194 24),(R u24 Z1194 24)⟩,Z2367,Z3663⟩,⟨⟨(R u65 Z446 65),(R (R Z5788 u36 36) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1529,Z6752,Z1529,Z1529⟩,(R u113 Z2636 113),Z4788⟩,⟨⟨(R u15 Z741 15),Z6104,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 (R u70 Z1968 70) 102),(R Z7246 u118 118),(R u102 (R u70 Z1968 70) 102),(R u102 (R u70 Z1968 70) 102)⟩,(R Z3015 u90 90),Z5178⟩,⟨⟨Z985,(R Z6286 u118 118),Z985,Z985⟩,⟨Z2155,(R Z7671 u118 118),Z2155,Z2155⟩,(R u127 Z3292 127),Z5372⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z5583 u26 26) u90 90),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z6590 u116 116),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,Z2454,Z3762⟩,⟨⟨(R u76 Z500 76),Z5851,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6831,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z2768,(R (R Z4823 u26 26) u90 90)⟩,⟨⟨(R u15 Z761 15),Z6170,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2039,Z7277,Z2039,Z2039⟩,Z3091,Z5211⟩,⟨⟨Z1023,Z6404,Z1023,Z1023⟩,⟨Z2177,(R Z7728 u118 118),Z2177,Z2177⟩,Z3357,(R (R Z5418 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5470 u36 36) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1091 24),Z6464,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2241,(R (R Z7852 u116 116) u118 118),Z2241,Z2241⟩,Z3506⟩,⟨⟨(R u102 (R u70 Z293 70) 102),Z5751,(R u102 (R u70 Z293 70) 102),(R u102 (R u70 Z293 70) 102)⟩,⟨(R u76 Z1428 76),(R Z6642 u116 116),(R u76 Z1428 76),(R u76 Z1428 76)⟩,(R u113 Z2531 113),Z3830⟩,⟨⟨(R u76 Z614 76),Z5966,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨(R (R Z1737 u33 33) u38 38),Z7047,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,Z2880,Z5057⟩,⟨⟨(R Z913 u81 81),Z6220,(R Z913 u81 81),(R Z913 u81 81)⟩,⟨(R Z2108 u33 33),(R Z7368 u118 118),(R Z2108 u33 33),(R Z2108 u33 33)⟩,Z3222,(R (R Z5275 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z5536 u26 26) u90 90),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1180 u88 88),Z6516,(R Z1180 u88 88),(R Z1180 u88 88)⟩,Z2343,Z3620⟩,⟨⟨(R u70 Z390 70),(R (R Z5776 u36 36) u100 100),(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1497,(R Z6692 u116 116),Z1497,Z1497⟩,(R u113 Z2577 113),Z3885⟩,⟨⟨Z690,Z6002,Z690,Z690⟩,⟨Z1887,(R Z7225 u118 118),Z1887,Z1887⟩,Z2961,(R (R Z5112 u26 26) u90 90)⟩,⟨⟨(R u24 Z971 24),Z6260,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2143,(R Z7458 u116 116),Z2143,Z2143⟩,(R u127 Z3259 127),(R (R Z5333 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5563 u26 26) u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1198 24),(R Z6560 u116 116),(R u24 Z1198 24),(R u24 Z1198 24)⟩,(R u102 Z2388 102),Z3696⟩,⟨⟨(R u65 Z452 65),Z5825,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1536,(R Z6761 u116 116),Z1536,Z1536⟩,(R Z2668 u36 36),Z4797⟩,⟨⟨(R u79 Z745 79),Z6120,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1983,Z7253,Z1983,Z1983⟩,(R u63 Z3025 63),Z5189⟩,⟨⟨(R u24 Z989 24),Z6298,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2165,Z7689,Z2165,Z2165⟩,(R u127 Z3298 127),(R (R Z5381 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z5653 u36 36) u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1343,Z6600,Z1343,Z1343⟩,Z2477,Z3767⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z5857,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6837 u118 118),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,Z2806,Z4857⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z6184,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u102 Z2059 102),(R Z7287 u116 116),(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R Z3119 u116 116),(R (R Z5222 u26 26) u90 90)⟩,⟨⟨Z1052,Z6414,Z1052,Z1052⟩,⟨Z2181,(R Z7751 u116 116),Z2181,Z2181⟩,Z3413,(R (R Z5423 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z5500,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u70 Z1119 70),Z6476,(R u70 Z1119 70),(R u70 Z1119 70)⟩,Z2248,Z3536⟩,⟨⟨(R u15 Z315 15),(R (R Z5763 u36 36) u100 100),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u76 Z1439 76),Z6650,(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R u49 Z2542 49),Z3849⟩,⟨⟨(R u15 Z621 15),Z5978,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1782,Z7177,Z1782,Z1782⟩,(R (R Z2909 u88 88) u118 118),(R (R Z5074 u26 26) u90 90)⟩,⟨⟨(R Z940 u17 17),(R Z6228 u118 118),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z2116,Z7394,Z2116,Z2116⟩,(R u63 Z3237 63),Z5299⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5541 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1186 24),Z6532,(R u24 Z1186 24),(R u24 Z1186 24)⟩,Z2351,Z3637⟩,⟨⟨Z406,(R (R Z5780 u36 36) u100 100),Z406,Z406⟩,⟨Z1504,(R (R Z6702 u116 116) u118 118),Z1504,Z1504⟩,(R u49 Z2596 49),Z4769⟩,⟨⟨(R u70 Z705 70),Z6016,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R Z1923 u97 97),Z7238,(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R Z2989 u26 26),(R (R Z5151 u36 36) u100 100)⟩,⟨⟨(R u24 Z976 24),Z6270,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2147,(R (R Z7486 u116 116) u118 118),Z2147,Z2147⟩,(R u127 Z3263 127),Z5360⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z5571 u26 26) u90 90),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u24 Z1202 24),Z6568,(R u24 Z1202 24),(R u24 Z1202 24)⟩,Z2401,Z3719⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z5836,(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨(R Z1547 u90 90),(R Z6777 u118 118),(R Z1547 u90 90),(R Z1547 u90 90)⟩,(R Z2673 u36 36),Z4810⟩,⟨⟨(R u79 Z750 79),Z6140,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2009,(R Z7262 u116 116),Z2009,Z2009⟩,Z3068,Z5196⟩,⟨⟨Z1004,Z6316,Z1004,Z1004⟩,⟨Z2169,(R Z7695 u118 118),Z2169,Z2169⟩,Z3318,Z5405⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z5706,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1369,Z6612,Z1369,Z1369⟩,Z2503,Z3793⟩,⟨⟨(R u79 Z551 79),Z5865,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1644,(R Z6860 u116 116),Z1644,Z1644⟩,(R u127 Z2840 127),(R (R Z4864 u36 36) u100 100)⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z6194,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u102 Z2070 102),(R Z7292 u118 118),(R u102 Z2070 102),(R u102 Z2070 102)⟩,(R u63 Z3136 63),(R (R Z5230 u26 26) u90 90)⟩,⟨⟨(R Z1071 u81 81),Z6424,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2187,Z7765,Z2187,Z2187⟩,Z3452,(R (R Z5430 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5458,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u24 Z1077 24),(R Z6440 u116 116),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2198,(R Z7780 u118 118),Z2198,Z2198⟩,Z3491⟩,⟨⟨(R u102 (R u70 Z277 70) 102),(R (R Z5715 u36 36) u100 100),(R u102 (R u70 Z277 70) 102),(R u102 (R u70 Z277 70) 102)⟩,⟨Z1401,(R Z6624 u118 118),Z1401,Z1401⟩,(R u49 Z2515 49),Z3810⟩,⟨⟨(R u76 Z605 76),Z5872,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R Z1656 u88 88),(R Z6878 u116 116),(R Z1656 u88 88),(R Z1656 u88 88)⟩,Z2855,Z4884⟩,⟨⟨Z864,Z6204,Z864,Z864⟩,⟨Z2084,Z7345,Z2084,Z2084⟩,Z3184,Z5260⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R (R Z5511 u26 26) u36 36) u90 90) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1167,Z6494,Z1167,Z1167⟩,(R u76 Z2281 76),Z3585⟩,⟨⟨(R u79 Z340 79),(R (R Z5769 u36 36) u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1471,(R Z6664 u116 116),Z1471,Z1471⟩,(R u49 Z2547 49),Z3868⟩,⟨⟨(R u79 Z648 79),Z5988,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1813 u97 97) u100 100),Z7191,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,(R u49 Z2921 49),(R (R Z5088 u26 26) u90 90)⟩,⟨⟨Z960,Z6246,Z960,Z960⟩,⟨Z2136,Z7434,Z2136,Z2136⟩,(R u127 Z3251 127),Z5316⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R (R Z5547 u26 26) u36 36) u90 90) u100 100),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1191 24),Z6542,(R u24 Z1191 24),(R u24 Z1191 24)⟩,Z2360,Z3645⟩,⟨⟨(R u65 Z437 65),(R (R Z5785 u36 36) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1516,(R Z6712 u118 118),Z1516,Z1516⟩,(R u113 Z2633 113),Z4784⟩,⟨⟨Z716,Z6026,Z716,Z716⟩,⟨(R u102 Z1961 102),Z7243,(R u102 Z1961 102),(R u102 Z1961 102)⟩,Z3008,(R (R Z5156 u36 36) u100 100)⟩,⟨⟨(R u24 Z982 24),Z6280,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2152,Z7646,Z2152,Z2152⟩,(R u63 Z3270 63),Z5369⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z5578 u26 26) u90 90),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1274,Z6580,Z1274,Z1274⟩,(R u127 (R u79 Z2443 79) 127),Z3759⟩,⟨⟨(R u76 Z489 76),Z5844,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6811,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u113 Z2739 113),(R (R Z4820 u26 26) u90 90)⟩,⟨⟨(R u79 Z755 79),(R Z6162 u118 118),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2029,Z7274,Z2029,Z2029⟩,Z3086,Z5205⟩,⟨⟨(R Z1020 u116 116),(R Z6340 u116 116),(R Z1020 u116 116),(R Z1020 u116 116)⟩,⟨Z2174,(R Z7716 u118 118),Z2174,Z2174⟩,Z3328,Z5414⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5466 u36 36) u100 100),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1085,Z6452,Z1085,Z1085⟩,⟨Z2217,(R Z7832 u118 118),Z2217,Z2217⟩,Z3498⟩,⟨⟨(R u70 Z287 70),Z5746,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨Z1425,Z6636,Z1425,Z1425⟩,(R u113 Z2526 113),Z3817⟩,⟨⟨(R u76 Z611 76),Z5958,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R (R (R Z1734 u33 33) u36 36) u38 38),(R Z6883 u118 118),(R (R (R Z1734 u33 33) u36 36) u38 38),(R (R (R Z1734 u33 33) u36 36) u38 38)⟩,(R u24 Z2872 24),Z4899⟩,⟨⟨Z903,Z6212,Z903,Z903⟩,⟨Z2096,(R Z7351 u118 118),Z2096,Z2096⟩,Z3196,(R (R Z5271 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5531 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1176 u88 88),Z6506,(R Z1176 u88 88),(R Z1176 u88 88)⟩,Z2303,Z3613⟩,⟨⟨(R u24 Z372 24),(R (R Z5773 u36 36) u100 100),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1494,(R Z6680 u116 116),Z1494,Z1494⟩,(R u49 Z2551 49),Z3881⟩,⟨⟨(R u79 Z660 79),Z5996,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1871,Z7198,Z1871,Z1871⟩,(R u113 Z2946 113),(R (R Z5108 u26 26) u90 90)⟩,⟨⟨(R Z967 u81 81),Z6254,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2140,(R Z7442 u118 118),Z2140,Z2140⟩,(R u127 Z3256 127),(R (R Z5328 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5559 u26 26) u90 90),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1195 24),Z6554,(R u24 Z1195 24),(R u24 Z1195 24)⟩,(R u102 Z2379 102),Z3665⟩,⟨⟨(R u65 Z447 65),Z5818,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1530,Z6753,Z1530,Z1530⟩,(R Z2645 u116 116),(R (R Z4789 u36 36) u100 100)⟩,⟨⟨(R u79 Z742 79),Z6106,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R u102 Z1971 102) u118 118),Z7247,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,(R Z3016 u90 90),Z5183⟩,⟨⟨Z986,(R Z6288 u118 118),Z986,Z986⟩,⟨Z2156,Z7677,Z2156,Z2156⟩,(R u127 Z3294 127),(R (R Z5376 u36 36) u100 100)⟩⟩,⟨⟨⟨Z179,(R (R Z5585 u26 26) u90 90),Z179,Z179⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z6592 u116 116),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,Z2465,Z3763⟩,⟨⟨(R Z510 u90 90),Z5853,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6832,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R Z2774 u38 38),(R (R Z4825 u26 26) u90 90)⟩,⟨⟨(R u15 Z762 15),Z6172,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2040,Z7279,Z2040,Z2040⟩,Z3094,(R (R Z5212 u36 36) u100 100)⟩,⟨⟨(R Z1046 u17 17),Z6408,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z2178,(R (R Z7730 u116 116) u118 118),Z2178,Z2178⟩,Z3359,(R (R Z5419 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5471 u36 36) u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1094,Z6468,Z1094,Z1094⟩,Z2242,Z3517⟩,⟨⟨(R u70 Z294 70),Z5752,(R u70 Z294 70),(R u70 Z294 70)⟩,⟨(R u76 Z1430 76),(R Z6644 u116 116),(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R u113 Z2534 113),Z3842⟩,⟨⟨(R u76 Z615 76),Z5968,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u102 Z1755 102),Z7049,(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R (R Z2906 u116 116) u118 118),Z5062⟩,⟨⟨(R (R Z914 u81 81) u90 90),(R Z6222 u116 116),(R (R Z914 u81 81) u90 90),(R (R Z914 u81 81) u90 90)⟩,⟨Z2110,(R Z7381 u118 118),Z2110,Z2110⟩,(R Z3224 u118 118),(R (R Z5276 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z5537 u26 26) u90 90),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u24 Z1183 24),Z6520,(R u24 Z1183 24),(R u24 Z1183 24)⟩,Z2345,Z3632⟩,⟨⟨(R u70 Z392 70),(R (R Z5777 u36 36) u100 100),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1499,(R Z6696 u118 118),Z1499,Z1499⟩,(R (R Z2593 u116 116) u118 118),Z4751⟩,⟨⟨(R Z693 u6 6),Z6004,(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R (R Z1894 u33 33) u38 38),Z7227,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,Z2965,(R (R Z5114 u26 26) u90 90)⟩,⟨⟨Z973,Z6264,Z973,Z973⟩,⟨Z2144,(R Z7459 u118 118),Z2144,Z2144⟩,(R u127 Z3260 127),(R (R Z5337 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5566 u26 26) u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1199 24),(R Z6562 u118 118),(R u24 Z1199 24),(R u24 Z1199 24)⟩,(R u102 Z2389 102),Z3697⟩,⟨⟨Z455,Z5831,Z455,Z455⟩,⟨Z1540,(R Z6762 u118 118),Z1540,Z1540⟩,Z2669,Z4798⟩,⟨⟨(R u79 Z746 79),Z6128,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1984,(R Z7254 u116 116),Z1984,Z1984⟩,(R u63 Z3037 63),Z5191⟩,⟨⟨Z990,Z6308,Z990,Z990⟩,⟨Z2166,Z7690,Z2166,Z2166⟩,(R u127 Z3299 127),Z5399⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5661,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1363,Z6602,Z1363,Z1363⟩,Z2478,Z3769⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z5859,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1606,Z6838,Z1606,Z1606⟩,(R u63 Z2814 63),Z4858⟩,⟨⟨(R u79 Z786 79),Z6186,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z2060 102),(R Z7288 u118 118),(R u102 Z2060 102),(R u102 Z2060 102)⟩,(R Z3122 u116 116),(R (R Z5224 u26 26) u90 90)⟩,⟨⟨Z1058,Z6416,Z1058,Z1058⟩,⟨Z2182,(R Z7752 u118 118),Z2182,Z2182⟩,Z3417,(R (R Z5424 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5502,Z35,Z35⟩,⟨(R (R Z1124 u88 88) u118 118),Z6480,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,Z2254,Z3553⟩,⟨⟨(R u15 Z318 15),(R (R Z5764 u36 36) u100 100),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u76 Z1440 76),Z6652,(R u76 Z1440 76),(R u76 Z1440 76)⟩,(R u49 Z2543 49),Z3854⟩,⟨⟨(R u15 Z622 15),Z5980,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1786 u33 33) u36 36),Z7181,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,(R (R Z2910 u88 88) u116 116),Z5083⟩,⟨⟨(R Z941 u17 17),Z6230,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R Z2130 u97 97),(R (R Z7395 u116 116) u118 118),(R Z2130 u97 97),(R Z2130 u97 97)⟩,(R u63 Z3247 63),Z5304⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R (R Z5543 u26 26) u36 36) u90 90) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1187 24),Z6534,(R u24 Z1187 24),(R u24 Z1187 24)⟩,Z2352,Z3639⟩,⟨⟨(R u1 Z414 1),(R (R Z5781 u36 36) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1509,(R (R Z6703 u116 116) u118 118),Z1509,Z1509⟩,(R u49 Z2597 49),Z4773⟩,⟨⟨(R u70 Z708 70),(R Z6018 u116 116),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R u102 Z1951 102),Z7239,(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R Z2990 u26 26),(R (R Z5152 u36 36) u100 100)⟩,⟨⟨(R u24 Z977 24),Z6272,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2148,(R Z7488 u118 118),Z2148,Z2148⟩,Z3264,Z5361⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z5572 u26 26) u90 90),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1235,Z6570,Z1235,Z1235⟩,(R u63 (R u15 Z2411 15) 63),Z3722⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z5838,(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R Z1548 u90 90),Z6782,(R Z1548 u90 90),(R Z1548 u90 90)⟩,Z2700,Z4811⟩,⟨⟨(R u79 Z751 79),Z6144,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2024,(R Z7263 u118 118),Z2024,Z2024⟩,Z3071,Z5197⟩,⟨⟨Z1010,Z6322,Z1010,Z1010⟩,⟨Z2170,Z7696,Z2170,Z2170⟩,Z3320,Z5408⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z5710 u36 36) u100 100),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1375,Z6616,Z1375,Z1375⟩,Z2504,Z3794⟩,⟨⟨(R u79 Z555 79),Z5867,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1645,(R Z6861 u118 118),Z1645,Z1645⟩,(R u127 Z2841 127),(R (R Z4865 u36 36) u100 100)⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z6196,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u102 Z2071 102),Z7296,(R u102 Z2071 102),(R u102 Z2071 102)⟩,(R u127 Z3153 127),(R (R Z5232 u26 26) u90 90)⟩,⟨⟨(R Z1072 u81 81),Z6428,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2188,(R (R Z7766 u116 116) u118 118),Z2188,Z2188⟩,Z3460,Z5449⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5461,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z1078 24),(R Z6442 u118 118),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2204,(R Z7800 u116 116),Z2204,Z2204⟩,Z3493⟩,⟨⟨(R u102 (R u70 Z282 70) 102),(R (R Z5716 u36 36) u100 100),(R u102 (R u70 Z282 70) 102),(R u102 (R u70 Z282 70) 102)⟩,⟨Z1403,Z6628,Z1403,Z1403⟩,(R u49 Z2518 49),Z3811⟩,⟨⟨(R u76 Z606 76),Z5890,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R Z1657 u88 88),(R Z6879 u118 118),(R Z1657 u88 88),(R Z1657 u88 88)⟩,Z2859,Z4888⟩,⟨⟨(R (R Z886 u17 17) u26 26),Z6206,(R (R Z886 u17 17) u26 26),(R (R Z886 u17 17) u26 26)⟩,⟨Z2086,Z7346,Z2086,Z2086⟩,Z3190,Z5262⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5521 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1168,Z6496,Z1168,Z1168⟩,(R u76 Z2284 76),Z3586⟩,⟨⟨(R u79 Z343 79),(R (R Z5770 u36 36) u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1478,(R Z6668 u118 118),Z1478,Z1478⟩,(R u49 Z2548 49),Z3874⟩,⟨⟨(R u79 Z656 79),Z5990,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1814 u97 97) u100 100),Z7192,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,(R u49 Z2926 49),(R (R Z5103 u26 26) u90 90)⟩,⟨⟨(R Z964 u81 81),Z6248,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2137,Z7437,Z2137,Z2137⟩,(R u127 Z3252 127),(R (R Z5317 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R (R Z5548 u26 26) u36 36) u90 90) u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1192 24),Z6544,(R u24 Z1192 24),(R u24 Z1192 24)⟩,Z2361,Z3651⟩,⟨⟨(R u65 Z440 65),(R (R Z5786 u36 36) u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1520,(R Z6745 u116 116),Z1520,Z1520⟩,(R u113 Z2634 113),(R (R Z4785 u26 26) u90 90)⟩,⟨⟨(R u70 Z717 70),Z6028,(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R u102 (R u70 Z1963 70) 102),Z7244,(R u102 (R u70 Z1963 70) 102),(R u102 (R u70 Z1963 70) 102)⟩,(R Z3013 u90 90),Z5169⟩,⟨⟨(R u24 Z983 24),(R Z6282 u116 116),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2153,Z7651,Z2153,Z2153⟩,(R u63 Z3272 63),Z5370⟩⟩,⟨⟨⟨Z173,(R (R Z5580 u26 26) u90 90),Z173,Z173⟩,⟨(R (R Z1282 u81 81) u90 90),Z6584,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,(R u127 (R u79 Z2446 79) 127),Z3760⟩,⟨⟨(R u76 Z496 76),Z5846,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6826 u116 116),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u113 Z2744 113),(R (R Z4821 u26 26) u90 90)⟩,⟨⟨(R u79 Z757 79),(R Z6164 u118 118),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2030,(R Z7275 u116 116),Z2030,Z2030⟩,Z3087,Z5207⟩,⟨⟨(R (R Z1021 u88 88) u116 116),(R Z6342 u118 118),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2175,(R Z7721 u118 118),Z2175,Z2175⟩,Z3351,Z5416⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5467 u36 36) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1087 24),Z6456,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2238,(R (R Z7846 u116 116) u118 118),Z2238,Z2238⟩,Z3501⟩,⟨⟨(R u102 (R u70 Z288 70) 102),Z5749,(R u102 (R u70 Z288 70) 102),(R u102 (R u70 Z288 70) 102)⟩,⟨(R u76 Z1426 76),Z6638,(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R u113 Z2527 113),Z3823⟩,⟨⟨(R u76 Z612 76),Z5962,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),Z7042,(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,(R u24 Z2875 24),Z4901⟩,⟨⟨Z906,Z6216,Z906,Z906⟩,⟨(R Z2105 u33 33),Z7352,(R Z2105 u33 33),(R Z2105 u33 33)⟩,Z3197,(R (R Z5273 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R (R Z5532 u26 26) u36 36) u90 90) u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1177 u88 88),Z6508,(R Z1177 u88 88),(R Z1177 u88 88)⟩,Z2304,Z3615⟩,⟨⟨(R Z375 u6 6),(R (R Z5774 u36 36) u100 100),(R Z375 u6 6),(R Z375 u6 6)⟩,⟨Z1495,(R Z6684 u118 118),Z1495,Z1495⟩,(R u113 Z2575 113),Z3883⟩,⟨⟨Z669,Z5998,Z669,Z669⟩,⟨Z1885,(R Z7199 u116 116),Z1885,Z1885⟩,(R u113 Z2947 113),(R (R Z5109 u26 26) u90 90)⟩,⟨⟨(R Z969 u81 81),Z6256,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2141,Z7443,Z2141,Z2141⟩,(R u127 Z3257 127),(R (R Z5329 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5560 u26 26) u90 90),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1196 24),Z6556,(R u24 Z1196 24),(R u24 Z1196 24)⟩,(R u102 Z2382 102),Z3668⟩,⟨⟨(R u65 Z449 65),Z5822,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1534,Z6757,Z1534,Z1534⟩,Z2656,Z4795⟩,⟨⟨(R u79 Z743 79),Z6108,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1977,Z7250,Z1977,Z1977⟩,(R Z3017 u90 90),Z5186⟩,⟨⟨(R u24 Z987 24),Z6290,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2163,(R (R Z7685 u116 116) u118 118),Z2163,Z2163⟩,(R u127 Z3295 127),(R (R Z5377 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R Z5598 u36 36) u100 100),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z1287 u81 81),(R Z6594 u118 118),(R Z1287 u81 81),(R Z1287 u81 81)⟩,Z2466,Z3764⟩,⟨⟨(R u15 Z531 15),Z5854,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6835,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R Z2776 u38 38),(R (R Z4849 u36 36) u100 100)⟩,⟨⟨(R u15 Z767 15),Z6174,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2050,(R Z7281 u118 118),Z2050,Z2050⟩,Z3113,Z5214⟩,⟨⟨(R Z1048 u17 17),Z6410,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z2179,(R Z7731 u116 116),Z2179,Z2179⟩,Z3395,(R (R Z5420 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5485,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u70 Z1108 70),Z6472,(R u70 Z1108 70),(R u70 Z1108 70)⟩,Z2243,Z3524⟩,⟨⟨(R u15 Z308 15),(R (R Z5761 u36 36) u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u76 Z1437 76),(R Z6646 u118 118),(R u76 Z1437 76),(R u76 Z1437 76)⟩,(R u113 (R (R Z2540 u81 81) u97 97) 113),Z3847⟩,⟨⟨(R u76 Z616 76),Z5970,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R (R Z1762 u97 97) u100 100),(R Z7051 u118 118),(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,(R (R (R Z2907 u88 88) u116 116) u118 118),Z5069⟩,⟨⟨(R (R Z915 u81 81) u90 90),(R Z6224 u116 116),(R (R Z915 u81 81) u90 90),(R (R Z915 u81 81) u90 90)⟩,⟨Z2112,Z7382,Z2112,Z2112⟩,(R Z3225 u118 118),Z5295⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z5538 u26 26) u90 90),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u24 Z1184 24),(R Z6524 u116 116),(R u24 Z1184 24),(R u24 Z1184 24)⟩,Z2348,Z3633⟩,⟨⟨(R u70 Z394 70),(R (R Z5778 u36 36) u100 100),(R u70 Z394 70),(R u70 Z394 70)⟩,⟨Z1500,Z6700,Z1500,Z1500⟩,Z2594,Z4752⟩,⟨⟨(R Z695 u6 6),Z6008,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R (R Z1896 u33 33) u38 38),(R Z7235 u116 116),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,Z2977,(R (R Z5138 u36 36) u100 100)⟩,⟨⟨Z974,Z6266,Z974,Z974⟩,⟨Z2145,(R Z7471 u116 116),Z2145,Z2145⟩,(R u127 Z3261 127),(R (R Z5339 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5567 u26 26) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1200 24),(R Z6564 u118 118),(R u24 Z1200 24),(R u24 Z1200 24)⟩,(R u102 Z2391 102),Z3701⟩,⟨⟨Z459,Z5833,Z459,Z459⟩,⟨Z1542,Z6768,Z1542,Z1542⟩,(R Z2670 u36 36),Z4802⟩,⟨⟨(R u79 Z747 79),Z6132,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1989,(R Z7255 u118 118),Z1989,Z1989⟩,(R u127 Z3051 127),Z5193⟩,⟨⟨Z998,Z6310,Z998,Z998⟩,⟨Z2167,Z7693,Z2167,Z2167⟩,(R u127 Z3300 127),Z5402⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R (R Z5668 u36 36) u100 100),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1364,Z6604,Z1364,Z1364⟩,Z2479,Z3773⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z5861,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u24 Z1617 24),(R Z6845 u116 116),(R u24 Z1617 24),(R u24 Z1617 24)⟩,(R u127 Z2834 127),(R (R Z4860 u36 36) u100 100)⟩,⟨⟨(R u79 Z787 79),Z6188,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2065,(R (R Z7290 u116 116) u118 118),Z2065,Z2065⟩,(R u63 Z3127 63),(R (R (R (R Z5225 u26 26) u36 36) u90 90) u100 100)⟩,⟨⟨Z1063,Z6418,Z1063,Z1063⟩,⟨Z2184,Z7753,Z2184,Z2184⟩,Z3418,(R (R Z5426 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5503,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1129,(R Z6484 u116 116),Z1129,Z1129⟩,(R (R Z2266 u12 12) u36 36),Z3560⟩,⟨⟨(R u79 Z331 79),(R (R Z5765 u36 36) u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1442 u90 90),Z6656,(R Z1442 u90 90),(R Z1442 u90 90)⟩,(R u49 Z2544 49),Z3860⟩,⟨⟨(R u79 Z645 79),Z5982,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1788 u33 33) u36 36),Z7184,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,(R (R (R Z2911 u88 88) u116 116) u118 118),Z5084⟩,⟨⟨Z948,Z6232,Z948,Z948⟩,⟨(R Z2131 u97 97),(R Z7397 u118 118),(R Z2131 u97 97),(R Z2131 u97 97)⟩,(R u127 Z3248 127),Z5310⟩⟩,⟨⟨⟨Z88,(R (R (R (R Z5544 u26 26) u36 36) u90 90) u100 100),Z88,Z88⟩,⟨(R u24 Z1188 24),Z6536,(R u24 Z1188 24),(R u24 Z1188 24)⟩,Z2354,Z3641⟩,⟨⟨(R u1 Z415 1),(R (R Z5782 u36 36) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1510,(R (R Z6704 u116 116) u118 118),Z1510,Z1510⟩,(R u49 Z2598 49),(R (R Z4774 u36 36) u100 100)⟩,⟨⟨(R u70 Z711 70),(R Z6020 u116 116),(R u70 Z711 70),(R u70 Z711 70)⟩,⟨(R u102 (R u70 Z1954 70) 102),Z7240,(R u102 (R u70 Z1954 70) 102),(R u102 (R u70 Z1954 70) 102)⟩,Z2992,(R (R Z5153 u36 36) u100 100)⟩,⟨⟨Z979,Z6274,Z979,Z979⟩,⟨Z2149,(R (R Z7630 u116 116) u118 118),Z2149,Z2149⟩,(R u63 Z3265 63),(R (R Z5363 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R (R Z5573 u26 26) u90 90),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R (R Z1259 u17 17) u26 26),Z6572,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,(R u63 (R u15 Z2420 15) 63),Z3729⟩,⟨⟨(R Z484 u26 26),Z5840,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1549 u90 90),Z6786,(R Z1549 u90 90),(R Z1549 u90 90)⟩,(R u49 Z2706 49),(R (R Z4815 u26 26) u90 90)⟩,⟨⟨(R u79 Z752 79),Z6148,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2025,Z7265,Z2025,Z2025⟩,Z3075,(R (R Z5198 u36 36) u100 100)⟩,⟨⟨(R Z1017 u88 88),Z6324,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2171,(R Z7703 u118 118),Z2171,Z2171⟩,Z3322,Z5409⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5711 u36 36) u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1390,(R Z6618 u116 116),Z1390,Z1390⟩,Z2505,Z3795⟩,⟨⟨(R u79 Z556 79),Z5868,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1653 u88 88),(R Z6866 u116 116),(R Z1653 u88 88),(R Z1653 u88 88)⟩,(R u127 Z2847 127),(R (R Z4866 u36 36) u100 100)⟩,⟨⟨(R u79 Z792 79),Z6198,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z2072 102),(R Z7305 u118 118),(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R u127 Z3154 127),Z5244⟩,⟨⟨(R Z1074 u81 81),Z6432,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2189,(R Z7768 u118 118),Z2189,Z2189⟩,Z3465,Z5450⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20830 ok20830)
