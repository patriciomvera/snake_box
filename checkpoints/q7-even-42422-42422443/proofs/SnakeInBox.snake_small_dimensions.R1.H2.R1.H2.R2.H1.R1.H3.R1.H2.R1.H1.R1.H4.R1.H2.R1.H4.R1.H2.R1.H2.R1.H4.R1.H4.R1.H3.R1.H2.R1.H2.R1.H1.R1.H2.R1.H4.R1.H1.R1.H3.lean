import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s37604 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227907) (lf 9002812830075578630164) (lf 90117)) (node (lf 1319055) (lf 1135020368882270286) (lf 1044942872669454404) (lf 1319055)) (node (lf 68723570810925) (lf 927836086473228332) (lf 68723570810925) (lf 68723570810925)) (node (lf 1908965) (lf 860290895269298232) (lf 1908965) (lf 1908965))) (node (node (lf 1812045835) (lf 3359031) (lf 7231952430489609371686) (lf 1812045835)) (node (lf 12416524455) (lf 7895990169053459496976) (lf 12416524455) (lf 12416524455)) (node (lf 12101532535098593280008) (lf 102260219002932) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 139104127639725) (lf 1062968272133914712) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 82208726765350394861289480) (lf 3514795) (lf 1062952873400696880) (lf 82208726765350394861289480)) (node (lf 1071961176664227982) (lf 95663149137944) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1089988771729391762) (lf 1117012562409291866) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8121147507) (lf 1044909887320358920) (lf 8121147507) (lf 8121147507))) (node (node (lf 48932092846101) (lf 107213926793240) (lf 8707709980683172020280) (lf 48932092846101)) (node (lf 9076653869361651925158) (lf 1116978477548339228) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733439179) (lf 860288693830090772) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727732084845) (lf 7969660049559096819724) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 873778601320824964) (lf 3178773) (lf 9002857866071852417044) (lf 873778601320824964)) (node (lf 10805813393) (lf 136352529055856) (lf 7748542346939895201862) (lf 10805813393)) (node (lf 1441184869865881632) (lf 8043708252224643252268) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 15638257831) (lf 1044940129527726140) (lf 15638257831) (lf 15638257831))) (node (node (lf 1155085) (lf 3547567) (lf 828755793683021866) (lf 1155085)) (node (lf 90068884532266470469812234) (lf 837748703044780048) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 13624713357) (lf 1135026961187029044) (lf 13624713357) (lf 13624713357)) (node (lf 1076488969238724782) (lf 8117197971152999383048) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 5570207763) (lf 3408241) (lf 120952453726256) (lf 5570207763)) (node (lf 7583703081) (lf 1135007169977434136) (lf 7583703081) (lf 7583703081)) (node (lf 64327403610181) (lf 666607518017028104) (lf 64327403610181) (lf 64327403610181)) (node (lf 2039929) (lf 7748461248061741924360) (lf 2039929) (lf 2039929))) (node (node (lf 14698127515) (lf 878301993364799516) (lf 945857082321141816) (lf 14698127515)) (node (lf 66524279119897) (lf 963856089681149980) (lf 66524279119897) (lf 66524279119897)) (node (lf 1567320846287667228) (lf 882796792805621798) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 141304224719069) (lf 6789203536828359393292) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 13221666949) (lf 3522845) (lf 9002920916466635718676) (lf 13221666949)) (node (lf 56628540203047) (lf 1134986279256260624) (lf 990907372917112912) (lf 56628540203047)) (node (lf 1630279) (lf 95663149187118) (lf 1630279) (lf 1630279)) (node (lf 136904835899561) (lf 1098986074036666436) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9731940485) (lf 3440975) (lf 846770193803214890) (lf 9731940485)) (node (lf 59926672416811) (lf 9298140877041540218896) (lf 59926672416811) (lf 59926672416811)) (node (lf 61028197556295) (lf 1135009369001164858) (lf 61028197556295) (lf 61028197556295)) (node (lf 7852679219) (lf 8707529810309797806088) (lf 7852679219) (lf 7852679219))) (node (node (lf 29139004497941) (lf 3539321) (lf 6936804531906789441586) (lf 29139004497941)) (node (lf 133603213598867) (lf 1117012562409111576) (lf 133603213598867) (lf 133603213598867)) (node (lf 119311441748167) (lf 972882532000006152) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775325369) (lf 7305793433487435923464) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 85837127663781805736280076) (lf 878301994572759086) (lf 8560172059089269456956) (lf 85837127663781805736280076)) (node (lf 11584825526706189451290) (lf 783718699776720936) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 17248788641) (lf 93464864358442) (lf 17248788641) (lf 17248788641)) (node (lf 1056879) (lf 882782498147827724) (lf 1056879) (lf 1056879)))) (node (node (node (lf 7305658333200028598407) (lf 3309867) (lf 8707908119275567382548) (lf 7305658333200028598407)) (node (lf 1035923583082487942) (lf 756683909751963664) (lf 9003056061838852423768) (lf 1035923583082487942)) (node (lf 7047094343) (lf 1116988373153251374) (lf 7047094343) (lf 7047094343)) (node (lf 15906726059) (lf 115455096930384) (lf 15906726059) (lf 15906726059))) (node (node (lf 11745239183) (lf 3490135) (lf 1098976173398310960) (lf 11745239183)) (node (lf 15906218125) (lf 819747494782369816) (lf 15906218125) (lf 15906218125)) (node (lf 7583965201) (lf 981902372551442516) (lf 7583965201) (lf 7583965201)) (node (lf 68727597867061) (lf 6789167505832317108232) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1237015) (lf 79167186206736) (lf 8560181060790966075442) (lf 1237015)) (node (lf 11363464596172608782356) (lf 774704903452196892) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 5973401625) (lf 860290892316508172) (lf 5973401625) (lf 5973401625)) (node (lf 9445854496202495295672) (lf 1044909887320621064) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 8117414157133615939732) (lf 878304194132918326) (lf 8707908141265799938108) (lf 8117414157133615939732)) (node (lf 9224227823600260169882) (lf 1134999473396285480) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990887) (lf 118760074313776) (lf 1990887) (lf 1990887)) (node (lf 2023615) (lf 828743699055116308) (lf 2023615) (lf 2023615))))) (node (node (node (node (lf 155659) (lf 3326211) (lf 828743700665794580) (lf 155659)) (node (lf 1564827) (lf 7516880963) (lf 8117513256112264724548) (lf 1564827)) (node (lf 103916399599773) (lf 1116987273641361452) (lf 103916399599773) (lf 103916399599773)) (node (lf 16443547845) (lf 891813887665029176) (lf 16443547845) (lf 16443547845))) (node (node (lf 5033385995) (lf 3359035) (lf 846767994779959334) (lf 5033385995)) (node (lf 128105521160359) (lf 819734300642934800) (lf 128105521160359) (lf 128105521160359)) (node (lf 12175256455500754599946) (lf 113255335444532) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15906676909) (lf 1062977068226936936) (lf 15906676909) (lf 15906676909))) (node (node (lf 82209907429036952849072136) (lf 3342691) (lf 945863679390810160) (lf 82209907429036952849072136)) (node (lf 62125695688749) (lf 100059182432280) (lf 62125695688749) (lf 62125695688749)) (node (lf 48933972369477) (lf 105013293342740) (lf 48933972369477) (lf 48933972369477)) (node (lf 7986896983) (lf 6936777487219280986120) (lf 7986896983) (lf 7986896983))) (node (node (lf 84628054252200188107210772) (lf 113262784528408) (lf 7748515317645549535288) (lf 84628054252200188107210772)) (node (lf 1515577) (lf 9297978754052024352796) (lf 1515577) (lf 1515577)) (node (lf 990912328639266970) (lf 81370236452884) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 68727329235005) (lf 8560036924712169029644) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 4630585349) (lf 3326229) (lf 7969876226739257507860) (lf 4630585349)) (node (lf 352291) (lf 756683904919994384) (lf 1044943972181082182) (lf 352291)) (node (lf 1441222253261226016) (lf 1116987273641623596) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 16577781927) (lf 891820484734795844) (lf 16577781927) (lf 16577781927))) (node (node (lf 80999653353768227677749252) (lf 3260741) (lf 1044928579018031146) (lf 80999653353768227677749252)) (node (lf 102815948431499) (lf 8043708236831480463376) (lf 102815948431499) (lf 102815948431499)) (node (lf 15906611397) (lf 7896134305132256542774) (lf 15906611397) (lf 15906611397)) (node (lf 70926084186193) (lf 6124985639985762959368) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 10403094675) (lf 3506545) (lf 972892974139195440) (lf 10403094675)) (node (lf 1466419) (lf 963883575726948376) (lf 1466419) (lf 1466419)) (node (lf 51132995510293) (lf 860285394489851912) (lf 51132995510293) (lf 51132995510293)) (node (lf 66527500640313) (lf 8707691939896383438856) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14698111115) (lf 981891931620196380) (lf 1098979471933440056) (lf 14698111115)) (node (lf 66524279021593) (lf 1134992876326748188) (lf 66524279021593) (lf 66524279021593)) (node (lf 16980353243) (lf 1044940128051331110) (lf 16980353243) (lf 16980353243)) (node (lf 139104664527069) (lf 7231952416195958210572) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 4764803079) (lf 3473695) (lf 1062930883168305172) (lf 4764803079)) (node (lf 88859811120685952419553314) (lf 702640710196887568) (lf 1098999263142838352) (lf 88859811120685952419553314)) (node (lf 127008023109831) (lf 1135002771930906670) (lf 127008023109831) (lf 127008023109831)) (node (lf 1117020816129425576) (lf 945864779774967878) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 11611119757) (lf 3293521) (lf 882798990822244394) (lf 11611119757)) (node (lf 33538393350157) (lf 774704900767711256) (lf 33538393350157) (lf 33538393350157)) (node (lf 131405532717255) (lf 1117005965339295822) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577896691) (lf 6567788562548890320904) (lf 16577896691) (lf 16577896691))) (node (node (lf 46732801155093) (lf 3391869) (lf 8707691962986127622194) (lf 46732801155093)) (node (lf 133053390676114) (lf 6346436651858344083484) (lf 133053390676114) (lf 133053390676114)) (node (lf 118211661586583) (lf 1044909887320743944) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641238745) (lf 8117450172732132589576) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 121506572230805) (lf 1116999921649516590) (lf 7969885255928744820796) (lf 121506572230805)) (node (lf 11585104749883086422042) (lf 837761893560385576) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 17181671584) (lf 1044928579018416170) (lf 17181671584) (lf 17181671584)) (node (lf 1007711) (lf 945832893065330700) (lf 1007711) (lf 1007711)))) (node (node (node (lf 2751602697) (lf 3506479) (lf 801731996492890150) (lf 2751602697)) (node (lf 31339370061863) (lf 774698304234946576) (lf 31339370061863) (lf 31339370061863)) (node (lf 7047012361) (lf 9150566940944269787182) (lf 7047012361) (lf 7047012361)) (node (lf 16846250155) (lf 127550328922192) (lf 16846250155) (lf 16846250155))) (node (node (lf 11745222791) (lf 3359067) (lf 101160438923312) (lf 11745222791)) (node (lf 26941189349415) (lf 783720896249823256) (lf 26941189349415) (lf 26941189349415)) (node (lf 50033618214931) (lf 119854284357716) (lf 50033618214931) (lf 50033618214931)) (node (lf 112434676557187077582389300) (lf 765686708812726280) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 5838921751) (lf 79168327147536) (lf 1062947375842721842) (lf 5838921751)) (node (lf 1499191) (lf 9150359765465805717532) (lf 1499191) (lf 1499191)) (node (lf 66526426865689) (lf 891789698409218060) (lf 66526426865689) (lf 66526426865689)) (node (lf 8255135803) (lf 8560235080896750436360) (lf 8255135803) (lf 8255135803))) (node (node (lf 270363) (lf 981891933365026870) (lf 7748524331441874059332) (lf 270363)) (node (lf 4094124061) (lf 1134999473396514856) (lf 4094124061) (lf 4094124061)) (node (lf 1990851) (lf 129755190755376) (lf 1990851) (lf 1990851)) (node (lf 8658067577) (lf 81369229557780) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 1204357) (lf 3244301) (lf 8560117993903508357140) (lf 1204357)) (node (lf 855771900466610318) (lf 981902379597906006) (lf 8117540277710028996676) (lf 855771900466610318)) (node (lf 103916332482716) (lf 7896026213243641315372) (lf 103916332482716) (lf 103916332482716)) (node (lf 7047274567) (lf 1044940129259290680) (lf 7047274567) (lf 7047274567))) (node (node (lf 11476770955) (lf 3277117) (lf 8560199068592405823526) (lf 11476770955)) (node (lf 15637749897) (lf 981863889644191760) (lf 15637749897) (lf 15637749897)) (node (lf 14698537163) (lf 119852807913524) (lf 14698537163) (lf 14698537163)) (node (lf 7584211023) (lf 1099008064269221996) (lf 7584211023) (lf 7584211023))) (node (node (lf 720655664502898824) (lf 3178861) (lf 1062957271447273520) (lf 720655664502898824)) (node (lf 3288719377) (lf 119852807651352) (lf 3288719377) (lf 3288719377)) (node (lf 64327672045651) (lf 107764958093380) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130791) (lf 8560090965708674318344) (lf 16712130791) (lf 16712130791))) (node (node (lf 1269787) (lf 136352529055768) (lf 8707746009480191049784) (lf 1269787)) (node (lf 3825655849) (lf 9297996768450533867548) (lf 3825655849) (lf 3825655849)) (node (lf 1810525) (lf 1044916484390510612) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658288700) (lf 7231889365801174908940) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 9463472261) (lf 3473689) (lf 9002893894868871446548) (lf 9463472261)) (node (lf 15369314437) (lf 819734300642705424) (lf 9002983994349209714758) (lf 15369314437)) (node (lf 680003) (lf 981879284283686956) (lf 680003) (lf 680003)) (node (lf 8121032807) (lf 945863686705791044) (lf 8121032807) (lf 8121032807))) (node (node (lf 9887652997285959254020) (lf 3424585) (lf 9002812842170206535722) (lf 9887652997285959254020)) (node (lf 837765199746654346) (lf 981863889644453904) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 129757137682628) (lf 1116992771199991862) (lf 129757137682628) (lf 129757137682628)) (node (lf 111225898279995991999184976) (lf 6936642379230459625480) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 14161207443) (lf 3309941) (lf 990910671452045360) (lf 14161207443)) (node (lf 63225878454323) (lf 119852807913496) (lf 63225878454323) (lf 63225878454323)) (node (lf 102762974726248130400632852) (lf 882780300131205128) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 113643491687329514818043960) (lf 7453331357280361742344) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 18143888187405) (lf 107213658423336) (lf 8707854095871248138296) (lf 18143888187405)) (node (lf 136351858475176) (lf 6862963506918730334248) (lf 136351858475176) (lf 136351858475176)) (node (lf 1810589) (lf 860285396771553322) (lf 1810589) (lf 1810589)) (node (lf 9445872513900345131228) (lf 8560117989505461846028) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 10134560903) (lf 3211559) (lf 8560235087493820203028) (lf 10134560903)) (node (lf 100617059377319) (lf 9297861653864642740240) (lf 8117540285406610391122) (lf 100617059377319)) (node (lf 1035941177349128326) (lf 837765195719196718) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449976939) (lf 1044943978019749958) (lf 7449976939) (lf 7449976939))) (node (node (lf 1140973575) (lf 3277139) (lf 1044928579018293290) (lf 1140973575)) (node (lf 12684992683) (lf 837755296490422296) (lf 12684992683) (lf 12684992683)) (node (lf 130855776895174) (lf 9150548944137946316878) (lf 130855776895174) (lf 130855776895174)) (node (lf 16577880275) (lf 7453232278088559411208) (lf 16577880275) (lf 16577880275))) (node (node (lf 83418980840614172431630340) (lf 3539325) (lf 7969840214434912895026) (lf 83418980840614172431630340)) (node (lf 64325255864371) (lf 756690504942682140) (lf 64325255864371) (lf 64325255864371)) (node (lf 1108004270019068054) (lf 1098953083654496264) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 141303956185273) (lf 891787498379329544) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 121506840682645) (lf 113262784528436) (lf 990895278289190972) (lf 121506840682645)) (node (lf 103916399583387) (lf 1134999473396023336) (lf 103916399583387) (lf 103916399583387)) (node (lf 942183) (lf 107764957872176) (lf 942183) (lf 942183)) (node (lf 2105595) (lf 1062926485121794060) (lf 2105595) (lf 2105595)))) (node (node (node (lf 92918464454789) (lf 3162419) (lf 91264834207782) (lf 92918464454789)) (node (lf 57728185999399) (lf 7895981161854204739600) (lf 57728185999399) (lf 57728185999399)) (node (lf 7047159877) (lf 9298276001523035996206) (lf 7047159877) (lf 7047159877)) (node (lf 68727060930661) (lf 972892981051457618) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1187857) (lf 3490139) (lf 882808885621522480) (lf 1187857)) (node (lf 11142328842871013425166) (lf 94563637493784) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 102158438020455122562727954) (lf 138546787516500) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104933028069) (lf 846751500763267080) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14429642887) (lf 107212048072720) (lf 9003056040948131495986) (lf 14429642887)) (node (lf 11437512781245968597014) (lf 783712102706954268) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 16644776150) (lf 972882532268441612) (lf 16644776150) (lf 16644776150)) (node (lf 16980598971) (lf 9002983960264349253640) (lf 16980598971) (lf 16980598971))) (node (node (lf 221207) (lf 107214866645050) (lf 8707755023276515573828) (lf 221207)) (node (lf 68723570860061) (lf 6862972516317008347180) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852597349) (lf 860290894866645042) (lf 7852597349) (lf 7852597349)) (node (lf 1056889) (lf 1044916484390125588) (lf 1056889) (lf 1056889))))) (node (node (node (node (lf 1597575) (lf 3408145) (lf 846758099175309332) (lf 1597575)) (node (lf 270365) (lf 119854284357699) (lf 8560280149878373056580) (lf 270365)) (node (lf 1564859) (lf 837764096207568940) (lf 1564859) (lf 1564859)) (node (lf 6912794663) (lf 882808887433527356) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476885643) (lf 3440961) (lf 8560235097389424853030) (lf 11476885643)) (node (lf 32438747504683) (lf 819734302656217104) (lf 32438747504683) (lf 32438747504683)) (node (lf 14698504331) (lf 981902372551442484) (lf 14698504331) (lf 14698504331)) (node (lf 16040943791) (lf 630578717843881992) (lf 16040943791) (lf 16040943791))) (node (node (lf 87970662170760) (lf 3309933) (lf 1044943972181000240) (lf 87970662170760)) (node (lf 3288702993) (lf 100061195714584) (lf 3288702993) (lf 3288702993)) (node (lf 64327135158293) (lf 127556167467103) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880247) (lf 7231952413996934955016) (lf 16577880247) (lf 16577880247))) (node (node (lf 6107389979) (lf 774704900767768604) (lf 7969885253729721565240) (lf 6107389979)) (node (lf 3825639465) (lf 981870486714220572) (lf 3825639465) (lf 3825639465)) (node (lf 68725718556701) (lf 860285396503117862) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067245757) (lf 76971183046668) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 10000375941) (lf 3391773) (lf 8117459186528457113620) (lf 10000375941)) (node (lf 15302197380) (lf 963849490866044944) (lf 1098989367538090058) (lf 15302197380)) (node (lf 1728707) (lf 9298276000423524368428) (lf 1728707) (lf 1728707)) (node (lf 7584161833) (lf 1044942878508122180) (lf 7584161833) (lf 7584161833))) (node (node (lf 95118293049483) (lf 3260747) (lf 828755795293700138) (lf 95118293049483)) (node (lf 1053944579064422538) (lf 963849492611383312) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1062970471896088716) (lf 102262098264122) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 111225898279995991730552880) (lf 7748299118475156291592) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 7748434236364146507923) (lf 3424633) (lf 1098999263142838320) (lf 7748434236364146507923)) (node (lf 92487031319405306755432466) (lf 981902372551442456) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 103366625961301253300994070) (lf 909801897895477256) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 136905775554777) (lf 8117414143935113560072) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 51131384569869) (lf 94565516730412) (lf 9003074058645175894072) (lf 51131384569869)) (node (lf 33539064487979) (lf 9297933724652820332584) (lf 33539064487979) (lf 33539064487979)) (node (lf 778327) (lf 882798991828877354) (lf 778327) (lf 778327)) (node (lf 9335178535360133824700) (lf 7305757406889440149516) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13355835527) (lf 3424553) (lf 8707836061681529323540) (lf 13355835527)) (node (lf 127005875314855) (lf 6715371526736136437776) (lf 9003002015344788996178) (lf 127005875314855)) (node (lf 5973270597) (lf 9150512897748741242926) (lf 5973270597) (lf 5973270597)) (node (lf 7181262891) (lf 111057050402890) (lf 7181262891) (lf 7181262891))) (node (node (lf 3154239495) (lf 3490133) (lf 846774590507466800) (lf 3154239495)) (node (lf 130304812884139) (lf 1134992876326060056) (lf 130304812884139) (lf 130304812884139)) (node (lf 1071970524325265550) (lf 9298140911126400680014) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16309182643) (lf 8560036922513145774088) (lf 16309182643) (lf 16309182643))) (node (node (lf 10470203538) (lf 3441023) (lf 7305793456577180106802) (lf 10470203538)) (node (lf 33538930286613) (lf 774704901304713244) (lf 33538930286613) (lf 33538930286613)) (node (lf 5973401685) (lf 860280996711710732) (lf 5973401685) (lf 5973401685)) (node (lf 9445854497302812360888) (lf 8707754990291166740488) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 121508719730837) (lf 13087146036) (lf 8560235109484052758588) (lf 121508719730837)) (node (lf 7010609527555859234970) (lf 9150512894450206359592) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925349) (lf 111063492804656) (lf 1925349) (lf 1925349)) (node (lf 2056439) (lf 747678905225494548) (lf 2056439) (lf 2056439)))) (node (node (node (lf 92368641532038) (lf 3326259) (lf 1098969576328527910) (lf 92368641532038)) (node (lf 57727649128457) (lf 783705503489703952) (lf 57727649128457) (lf 57727649128457)) (node (lf 5973352457) (lf 981884780365135924) (lf 5973352457) (lf 5973352457)) (node (lf 13429788193594314407980) (lf 990910678095855704) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 26939175837705) (lf 3244381) (lf 945859281344233520) (lf 26939175837705)) (node (lf 131403384971407) (lf 1116987273641295896) (lf 131403384971407) (lf 131403384971407)) (node (lf 133605092909203) (lf 9298140915524447191126) (lf 133605092909203) (lf 133605092909203)) (node (lf 136355885498596) (lf 74772159791112) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 48929945346069) (lf 1116999919636250640) (lf 846777890384609336) (lf 48929945346069)) (node (lf 101717107859607) (lf 819740897712701468) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357961290) (lf 1098983321835044876) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16846250171) (lf 9003074032256896827400) (lf 16846250171) (lf 16846250171))) (node (node (lf 778263) (lf 113262784577614) (lf 9002920942854914785348) (lf 778263)) (node (lf 4094009373) (lf 9150368781461153497132) (lf 4094009373) (lf 4094009373)) (node (lf 7852564549) (lf 972882534818578482) (lf 7852564549) (lf 7852564549)) (node (lf 2105593) (lf 6936777493816350752788) (lf 2105593) (lf 2105593)))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 6936804515414115024916) (lf 155653)) (node (lf 1564833) (lf 117660831105108) (lf 1062957271447371844) (lf 1564833)) (node (lf 68723570810909) (lf 94563637559340) (lf 68723570810909) (lf 68723570810909)) (node (lf 16443613413) (lf 882810542673657912) (lf 16443613413) (lf 16443613413))) (node (node (lf 2885787659) (lf 3424567) (lf 7305739406784581795878) (lf 2885787659)) (node (lf 11342766217) (lf 783705507516235792) (lf 11342766217) (lf 11342766217)) (node (lf 1663051) (lf 102262098051124) (lf 1663051) (lf 1663051)) (node (lf 15906726061) (lf 1098997069152944216) (lf 15906726061) (lf 15906726061))) (node (node (lf 82209907356971112272592904) (lf 3162467) (lf 1098981670956531760) (lf 82209907356971112272592904)) (node (lf 8781505959233624260750) (lf 95665028186136) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1089990970752647314) (lf 1135026961187209306) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8121147495) (lf 1062924286098276360) (lf 8121147495) (lf 8121147495))) (node (node (lf 48932092846089) (lf 107214061027352) (lf 9002857885863061717048) (lf 48932092846089)) (node (lf 9076653869361651925142) (lf 1134992876326256668) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003542139091) (lf 860290892853379092) (lf 138003542139091) (lf 138003542139091)) (node (lf 70926889558125) (lf 9002677717688710758412) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1089541) (lf 3227925) (lf 7305793440084505690132) (lf 1089541)) (node (lf 1319069) (lf 138551552344176) (lf 945864778902536262) (lf 1319069)) (node (lf 1441222253529727024) (lf 927836088755142700) (lf 1441222253529727024) (lf 1441222253529727024)) (node (lf 16040911047) (lf 1062954528037240892) (lf 16040911047) (lf 16040911047))) (node (node (lf 15944059559941) (lf 3178821) (lf 846770192460939306) (lf 15944059559941)) (node (lf 102816082665643) (lf 9297996761853464100880) (lf 102816082665643) (lf 102816082665643)) (node (lf 15906611403) (lf 136347495825460) (lf 15906611403) (lf 15906611403)) (node (lf 62129856946225) (lf 8559919828922833928200) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 3422773267) (lf 3441009) (lf 127550328799280) (lf 3422773267)) (node (lf 62125695639569) (lf 102260219002904) (lf 62125695639569) (lf 62125695639569)) (node (lf 48933972254741) (lf 860278797419986952) (lf 48933972254741) (lf 48933972254741)) (node (lf 66528306077785) (lf 7969822176946659196936) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12550627475) (lf 878304192388087836) (lf 972878680488017976) (lf 12550627475)) (node (lf 3825541145) (lf 981870488190664732) (lf 3825541145) (lf 3825541145)) (node (lf 1810651) (lf 909832139229970470) (lf 1810651) (lf 1810651)) (node (lf 141304224719037) (lf 801717704855011340) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1613957) (lf 3359007) (lf 945837291111841812) (lf 1613957)) (node (lf 56628003266567) (lf 6198808649475800924176) (lf 1098993765584617552) (lf 56628003266567)) (node (lf 5839118407) (lf 981880382318608430) (lf 5839118407) (lf 5839118407)) (node (lf 136355080093924) (lf 1098986069003329604) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 95118293082253) (lf 3490127) (lf 8560136020396645777450) (lf 95118293082253)) (node (lf 33538124898317) (lf 1116971880479064080) (lf 33538124898317) (lf 33538124898317)) (node (lf 100949364644900102929465414) (lf 963883575726997582) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7986896947) (lf 9002677715489687502856) (lf 7986896947) (lf 7986896947))) (node (node (lf 46731190542357) (lf 3187075) (lf 7231952437086679138354) (lf 46731190542357)) (node (lf 102266796662930) (lf 136347495825432) (lf 102266796662930) (lf 102266796662930)) (node (lf 119311441748119) (lf 972852292678778888) (lf 119311441748119) (lf 119311441748119)) (node (lf 141303956283625) (lf 882780299124572168) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 85837127663780156267462668) (lf 107214061338670) (lf 8707746011679214305340) (lf 85837127663780156267462668)) (node (lf 11585104750433446281258) (lf 783718701655769128) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 17181671640) (lf 945860936517435434) (lf 17181671640) (lf 17181671640)) (node (lf 1056863) (lf 8707745985290935238668) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1122313) (lf 3326251) (lf 9003056024455457079316) (lf 1122313)) (node (lf 1035927981128999046) (lf 9150341744470226436112) (lf 9003056064037875679324) (lf 1035927981128999046)) (node (lf 5436399625) (lf 1135002771931168814) (lf 5436399625) (lf 5436399625)) (node (lf 16040943819) (lf 118753631862864) (lf 16040943819) (lf 16040943819))) (node (node (lf 13892722831) (lf 3539287) (lf 846777889042399280) (lf 13892722831)) (node (lf 130304812884109) (lf 92364614205464) (lf 130304812884109) (lf 130304812884109)) (node (lf 1513271052884099088) (lf 117655261069396) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 66528305913909) (lf 6936741458422261956616) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1677910023) (lf 79169333690384) (lf 9002902918560800620594) (lf 1677910023)) (node (lf 11363716799950966136882) (lf 7895981168451274506268) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 66526426882073) (lf 882810539720867852) (lf 66526426882073) (lf 66526426882073)) (node (lf 2056315) (lf 1062924286098538504) (lf 2056315) (lf 2056315))) (node (node (lf 8117414157133615939724) (lf 927848737836482614) (lf 9003056046445689634876) (lf 8117414157133615939724)) (node (lf 1548349) (lf 981877085260431400) (lf 1548349) (lf 1548349)) (node (lf 1892547) (lf 120959097602096) (lf 1892547) (lf 1892547)) (node (lf 1958079) (lf 846758097833033748) (lf 1958079) (lf 1958079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227913) (lf 7748461254658811691028) (lf 77978150488493595035746308)) (node (lf 1237135) (lf 13087146068) (lf 8560235113882099269700) (lf 1237135)) (node (lf 139100906021037) (lf 1135001672419278892) (lf 139100906021037) (lf 139100906021037)) (node (lf 2007269) (lf 105015709139000) (lf 2007269) (lf 2007269))) (node (node (lf 5033517067) (lf 3391803) (lf 8560136018197622521894) (lf 5033517067)) (node (lf 128104447402121) (lf 837748699420852240) (lf 128104447402121) (lf 128104447402121)) (node (lf 12175328513094792527882) (lf 963883575726948404) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16980484269) (lf 1062977062656868447) (lf 16980484269) (lf 16980484269))) (node (node (lf 82209907429036952849055752) (lf 3178857) (lf 972885277557686320) (lf 82209907429036952849055752)) (node (lf 3288719401) (lf 102258474123288) (lf 3288719401) (lf 3288719401)) (node (lf 64327403610195) (lf 105014501302310) (lf 64327403610195) (lf 64327403610195)) (node (lf 7986798679) (lf 7231925392399170682888) (lf 7986798679) (lf 7986798679))) (node (node (lf 84628054252196339615170568) (lf 13086916632) (lf 7969876246530466807864) (lf 84628054252196339615170568)) (node (lf 3825655861) (lf 837755298235498524) (lf 3825655861) (lf 3825655861)) (node (lf 1126020867820241050) (lf 945837291984273428) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 68726792364093) (lf 765688905688498188) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1409392645) (lf 3375385) (lf 8117450179329202356244) (lf 1409392645)) (node (lf 417827) (lf 774698303697911824) (lf 1098987168514834502) (lf 417827)) (node (lf 565315) (lf 1135001672419541036) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 909834889686761540) (lf 15503777959) (lf 15503777959))) (node (node (lf 9887580933094851559428) (lf 3293509) (lf 1062942977795948586) (lf 9887580933094851559428)) (node (lf 129205167038635) (lf 927820695592353808) (lf 129205167038635) (lf 129205167038635)) (node (lf 14832672909) (lf 100063075008566) (lf 14832672909) (lf 14832672909)) (node (lf 70926084186161) (lf 666607514862911496) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 12013707411) (lf 3539313) (lf 990907372917112880) (lf 12013707411)) (node (lf 32439284441139) (lf 981897974504865816) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327672045589) (lf 860288693024784392) (lf 64327672045589) (lf 64327672045589)) (node (lf 113643749955258445950943320) (lf 9002839845076273135624) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14698373275) (lf 107212853608476) (lf 8117513249515194957880) (lf 14698373275)) (node (lf 94300641405253634983526424) (lf 6420241649148895789096) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 14832853149) (lf 1062954526560845862) (lf 14832853149) (lf 14832853149)) (node (lf 139104664527037) (lf 7305739392490930634764) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 2617368583) (lf 3490079) (lf 1098959680724140052) (lf 2617368583)) (node (lf 88859811084653856798556166) (lf 702640712344371216) (lf 1062977062656868432) (lf 88859811084653856798556166)) (node (lf 118211393151111) (lf 6863008546213539004462) (lf 118211393151111) (lf 118211393151111)) (node (lf 136355080093864) (lf 972886383981690950) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 6346382602072256233604) (lf 3162451) (lf 8560172049193664806954) (lf 6346382602072256233604)) (node (lf 59927477755949) (lf 783712100156669976) (lf 59927477755949) (lf 59927477755949)) (node (lf 113813078204559) (lf 1135020364117213262) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846332147) (lf 6789149491433807593480) (lf 16846332147) (lf 16846332147))) (node (node (lf 46732801187861) (lf 3416479) (lf 9002839868166017318962) (lf 46732801187861)) (node (lf 1089973376620322962) (lf 6420223628153316507676) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 135804116164759) (lf 1062954524547579912) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905641238713) (lf 8560172030501967134728) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 103914386186381) (lf 1135014320159031342) (lf 8560181066288524214332) (lf 103914386186381)) (node (lf 103916399648939) (lf 92364614303784) (lf 103916399648939) (lf 103916399648939)) (node (lf 17181638816) (lf 105015306240048) (lf 17181638816) (lf 17181638816)) (node (lf 974959) (lf 972854491232206860) (lf 974959) (lf 974959)))) (node (node (node (lf 2751668233) (lf 3178801) (lf 828753594659766310) (lf 2751668233)) (node (lf 26940786663433) (lf 6715389541134645952528) (lf 26940786663433) (lf 26940786663433)) (node (lf 5973352517) (lf 9298140893534214635566) (lf 5973352517) (lf 5973352517)) (node (lf 15772246187) (lf 129755190755408) (lf 15772246187) (lf 15772246187))) (node (node (lf 13892706439) (lf 3391835) (lf 990893079265738800) (lf 13892706439)) (node (lf 26941189349391) (lf 94561490010136) (lf 26941189349391) (lf 26941189349391)) (node (lf 102158438020456222141603906) (lf 1117012562409111636) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 112434528969722038816768052) (lf 8560054936911655288840) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12282159251) (lf 107212047810576) (lf 1098976173398556722) (lf 12282159251)) (node (lf 31339772796967) (lf 9297933718055750565916) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120901657) (lf 909832137485139980) (lf 8120901657) (lf 8120901657)) (node (lf 16980599027) (lf 9002956938666584981512) (lf 16980599027) (lf 16980599027))) (node (node (lf 270359) (lf 107214598438966) (lf 7969885260326791331908) (lf 270359)) (node (lf 8389107771) (lf 9298275998224501112872) (lf 8389107771) (lf 8389107771)) (node (lf 1089999768121016514) (lf 129749620613168) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 8658067569) (lf 945837291111579668) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 1597573) (lf 3293453) (lf 8707691946493453205524) (lf 1597573)) (node (lf 1318945) (lf 117660831318102) (lf 8560262135479863541828) (lf 1318945)) (node (lf 138551150198956) (lf 819749697698054188) (lf 138551150198956) (lf 138551150198956)) (node (lf 7047274535) (lf 1062954527768805432) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624254603) (lf 3350935) (lf 1044926379995037734) (lf 13624254603)) (node (lf 128105521160329) (lf 79172353818640) (lf 128105521160329) (lf 128105521160329)) (node (lf 15772278987) (lf 7516880948) (lf 15772278987) (lf 15772278987)) (node (lf 7584210991) (lf 5460866824533992112136) (lf 7584210991) (lf 7584210991))) (node (node (lf 720655664502898824) (lf 3195245) (lf 1098986069003108400) (lf 720655664502898824)) (node (lf 7583703087) (lf 7516618776) (lf 7583703087) (lf 7583703087)) (node (lf 51132995624981) (lf 115461539487826) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130775) (lf 8707664918298619166728) (lf 16712130775) (lf 16712130775))) (node (node (lf 3959660571) (lf 138551552344088) (lf 9002893914660080746552) (lf 3959660571)) (node (lf 3825655833) (lf 927827290783072284) (lf 3825655833) (lf 3825655833)) (node (lf 68725718605909) (lf 1062930883168428052) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672121417788) (lf 765688907835981836) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 10000343173) (lf 3490073) (lf 891794095449096212) (lf 10000343173)) (node (lf 11544100996) (lf 837748699420622864) (lf 9003002008747719229510) (lf 11544100996)) (node (lf 1614019) (lf 9150566939844758159404) (lf 1614019) (lf 1614019)) (node (lf 8121032805) (lf 945863680263340100) (lf 8121032805) (lf 8121032805))) (node (node (lf 9887652997286160605188) (lf 3162443) (lf 6936804527508742930474) (lf 9887652997286160605188)) (node (lf 1053944579064430763) (lf 79172354080784) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 120959836651660) (lf 1135007169977909302) (lf 120959836651660) (lf 120959836651660)) (node (lf 111225898279995991999184944) (lf 7231790284410349322248) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 12013756563) (lf 3342709) (lf 1044953867785797680) (lf 12013756563)) (node (lf 63225878470707) (lf 7516880920) (lf 63225878470707) (lf 63225878470707)) (node (lf 102762974726248130400518164) (lf 891817738707189768) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 113643749955258445145505848) (lf 846751502105542664) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 33537050976269) (lf 107213926858796) (lf 9003002001051137835064) (lf 33537050976269)) (node (lf 16644513974) (lf 774711500521963560) (lf 16644513974) (lf 16644513974)) (node (lf 16980353181) (lf 860288695306485802) (lf 16980353181) (lf 16980353181)) (node (lf 9445872513900345131196) (lf 8707691942095406694412) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 11208302727) (lf 3227943) (lf 8707809040083765051412) (lf 11208302727)) (node (lf 96218610196615) (lf 6346436645261274316816) (lf 8707836095766389784658) (lf 96218610196615)) (node (lf 1035945575395639430) (lf 9150422825756193669166) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8255283307) (lf 1044943972181205062) (lf 8255283307) (lf 8255283307))) (node (node (lf 3154255887) (lf 3342675) (lf 1062942977796210730) (lf 3154255887)) (node (lf 11611234445) (lf 85767544340504) (lf 11611234445) (lf 11611234445)) (node (lf 113813011087502) (lf 9298122896727891165262) (lf 113813011087502) (lf 113813011087502)) (node (lf 16577880243) (lf 747672310303211528) (lf 16577880243) (lf 16577880243))) (node (node (lf 83418980840616371454885892) (lf 3359103) (lf 8560136024794692288562) (lf 83418980840616371454885892)) (node (lf 33538661834773) (lf 756690506821730332) (lf 33538661834773) (lf 33538661834773)) (node (lf 1108004270018969750) (lf 860268902083624972) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 141303956054201) (lf 7748524298456525225992) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 103914654638221) (lf 13086916660) (lf 1044938474622943292) (lf 103914654638221)) (node (lf 138001394393259) (lf 819747496795750440) (lf 138001394393259) (lf 138001394393259)) (node (lf 942187) (lf 107758515421232) (lf 942187) (lf 942187)) (node (lf 2105591) (lf 1098955282677628940) (lf 2105591) (lf 2105591)))) (node (node (node (lf 756683911430455428) (lf 3227955) (lf 945847186716229670) (lf 756683911430455428)) (node (lf 57727112241161) (lf 774698308261478416) (lf 57727112241161) (lf 57727112241161)) (node (lf 5973254153) (lf 837769590141796404) (lf 5973254153) (lf 5973254153)) (node (lf 68727060930605) (lf 972892974609006674) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 26939175854093) (lf 3539291) (lf 891816085010481200) (lf 26939175854093)) (node (lf 11142328842320922066958) (lf 963864884028997656) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 102158438020456222074355730) (lf 1135043453861691476) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1135043461982863588) (lf 882780298319101960) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14429905047) (lf 963877532305375248) (lf 9003074055346641010738) (lf 14429905047)) (node (lf 101717107957927) (lf 783712104586002460) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794139) (lf 1044940126306500620) (lf 1794139) (lf 1794139)) (node (lf 16846315739) (lf 9003001974662858768392) (lf 16846315739) (lf 16846315739))) (node (node (lf 221199) (lf 963877535123947578) (lf 9002902928456405270596) (lf 221199)) (node (lf 4094074925) (lf 7600842279266732589100) (lf 4094074925) (lf 4094074925)) (node (lf 7047258181) (lf 882810542271004722) (lf 7047258181) (lf 7047258181)) (node (lf 1056881) (lf 1062930883168043028) (lf 1056881) (lf 1056881))))) (node (node (node (node (lf 1204363) (lf 3457297) (lf 7969840197942238478356) (lf 1204363)) (node (lf 2214797329) (lf 119859854573658) (lf 9003002007648207601732) (lf 2214797329)) (node (lf 1564855) (lf 9297996777246626889772) (lf 1564855) (lf 1564855)) (node (lf 16040927463) (lf 103360469008444) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624369291) (lf 3473729) (lf 8560262118987189125158) (lf 13624369291)) (node (lf 90067113590792198824411146) (lf 819734304535265296) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8634058124478159274122) (lf 117655261069364) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911055) (lf 6789032397843495747592) (lf 16040911055) (lf 16040911055))) (node (node (lf 87970662154376) (lf 3342701) (lf 111056043720752) (lf 87970662154376)) (node (lf 7583703085) (lf 981884780365135896) (lf 7583703085) (lf 7583703085)) (node (lf 51133264076869) (lf 860264503768612872) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577781975) (lf 7305739390291907379208) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537361555) (lf 774704902311346204) (lf 8560181064089500958776) (lf 10537361555)) (node (lf 3825639449) (lf 85769423847452) (lf 3825639449) (lf 3825639449)) (node (lf 1567320846287716436) (lf 860288695038050342) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 139105067180221) (lf 1044912086343614476) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1155205) (lf 3440925) (lf 8560181044298291658772) (lf 1155205)) (node (lf 15302230148) (lf 981863889643962384) (lf 8117513259410799607882) (lf 15302230148)) (node (lf 1613893) (lf 819750793317351470) (lf 1613893) (lf 1613893)) (node (lf 8121032745) (lf 1044942872669577284) (lf 8121032745) (lf 8121032745))) (node (node (lf 10537246859) (lf 3293515) (lf 8560118005998136262698) (lf 10537246859)) (node (lf 1417261) (lf 9298122862643030704144) (lf 1417261) (lf 1417261)) (node (lf 129757137633420) (lf 1135009369000935482) (lf 129757137633420) (lf 129757137633420)) (node (lf 111225898279994892218925104) (lf 7969660047360073564168) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1220629) (lf 3449251) (lf 1062977062656868400) (lf 1220629)) (node (lf 102816619585683) (lf 1117010363385823256) (lf 102816619585683) (lf 102816619585683)) (node (lf 103367511432038939215151126) (lf 105012487913480) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775554745) (lf 8560136001704948105224) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 85835946946058649289785356) (lf 107213927350316) (lf 7305793462074738245692) (lf 85835946946058649289785356)) (node (lf 67624059232283) (lf 783718697629237288) (lf 67624059232283) (lf 67624059232283)) (node (lf 778319) (lf 891817740988891178) (lf 778319) (lf 778319)) (node (lf 9445872510601273245884) (lf 846753701128798220) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 11208417415) (lf 3162411) (lf 9002983966861419020308) (lf 11208417415)) (node (lf 100617059360903) (lf 6862945479326081286160) (lf 9003056058540317540434) (lf 100617059360903)) (node (lf 7047012421) (lf 963865983540953134) (lf 7047012421) (lf 7047012421)) (node (lf 16040960235) (lf 972888583004946506) (lf 16040960235) (lf 16040960235))) (node (node (lf 5301985295) (lf 3359063) (lf 97861903990832) (lf 5301985295)) (node (lf 130303739125901) (lf 774711497837576216) (lf 130303739125901) (lf 130303739125901)) (node (lf 7583965263) (lf 1117005965339525198) (lf 7583965263) (lf 7583965263)) (node (lf 9224480056519836713138) (lf 8707610875103090622472) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10000416900) (lf 3506559) (lf 882803388868755506) (lf 10000416900)) (node (lf 64325524332597) (lf 6715389547731715719196) (lf 64325524332597) (lf 64325524332597)) (node (lf 66526426882133) (lf 105012756086796) (lf 66526426882133) (lf 66526426882133)) (node (lf 9445854497302812229816) (lf 9002902895471056437256) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 121508719730829) (lf 136352529055796) (lf 8560262131081817030716) (lf 121508719730829)) (node (lf 9224227824150620029098) (lf 981877083783987240) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990885) (lf 12818448432) (lf 1990885) (lf 1990885)) (node (lf 2056431) (lf 8560036929110215540756) (lf 2056431) (lf 2056431)))) (node (node (node (lf 92368641532036) (lf 3375413) (lf 8560090982201348735014) (lf 92368641532036)) (node (lf 57728185999369) (lf 6715398548333900709904) (lf 57728185999369) (lf 57728185999369)) (node (lf 7047094281) (lf 100063074762804) (lf 7047094281) (lf 7047094281)) (node (lf 13429788191944845590572) (lf 990910671653404760) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 44531361882121) (lf 3277149) (lf 972880879511109680) (lf 44531361882121)) (node (lf 855780147877691534) (lf 95661001654296) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 133605361344659) (lf 1117010363386036310) (lf 133605361344659) (lf 133605361344659)) (node (lf 138554908754148) (lf 945830694041813000) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 31338296188949) (lf 1135014318145765392) (lf 7969840217733447778360) (lf 31338296188949)) (node (lf 100617327796375) (lf 837755296490618908) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608357357961242) (lf 860278798225293332) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846119099) (lf 666609713886167052) (lf 16846119099) (lf 16846119099))) (node (node (lf 10551960966120767406094) (lf 963883583041880142) (lf 945863679390908484) (lf 10551960966120767406094)) (node (lf 8389107757) (lf 9297942734051098345516) (lf 8389107757) (lf 8389107757)) (node (lf 15906709733) (lf 1044940128856637490) (lf 15906709733) (lf 15906709733)) (node (lf 3162371) (lf 7231925398996240449556) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 286725) (lf 3293443) (lf 7231952420594004721684) (lf 286725)) (node (lf 1269911) (lf 119859854393428) (lf 1098986069003206724) (lf 1269911)) (node (lf 68723570745373) (lf 963864884029063212) (lf 68723570745373) (lf 68723570745373)) (node (lf 15906676933) (lf 882806688410271800) (lf 15906676933) (lf 15906676933))) (node (node (lf 5033271307) (lf 3506487) (lf 828753596270444582) (lf 5033271307)) (node (lf 15637749927) (lf 9150368766067990708240) (lf 15637749927) (lf 15637749927)) (node (lf 58829979639883) (lf 1116994970222805044) (lf 58829979639883) (lf 58829979639883)) (node (lf 16980484325) (lf 1044956066809110620) (lf 16980484325) (lf 16980484325))) (node (node (lf 82209907429028706310520840) (lf 3260771) (lf 891820483057057840) (lf 82209907429028706310520840)) (node (lf 3288719405) (lf 1116988373152940056) (lf 3288719405) (lf 3288719405)) (node (lf 8929206034056095482002) (lf 9298276025712291807322) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147479) (lf 1098953083654111240) (lf 8121147479) (lf 8121147479))) (node (node (lf 84626873552489231146975240) (lf 13086654488) (lf 7305793459875714990136) (lf 84626873552489231146975240)) (node (lf 9076653869361651826838) (lf 819740899725983772) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733439131) (lf 882810540257738772) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727329366109) (lf 747674507178983436) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 872488965) (lf 3277077) (lf 882786896194338836) (lf 872488965)) (node (lf 1319057) (lf 1135043458626453624) (lf 972886377069412422) (lf 1319057)) (node (lf 1441222253529727008) (lf 963864884029325356) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 16040911015) (lf 1098983325056270396) (lf 16040911015) (lf 16040911015))) (node (node (lf 24740957921293) (lf 3195205) (lf 93463857463338) (lf 24740957921293)) (node (lf 96218878664843) (lf 927820693713305616) (lf 96218878664843) (lf 96218878664843)) (node (lf 14832722061) (lf 138546787516468) (lf 14832722061) (lf 14832722061)) (node (lf 62129722695761) (lf 8707493781512778776584) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5570453523) (lf 3457393) (lf 129749620490288) (lf 5570453523)) (node (lf 7583703057) (lf 1135009369000722456) (lf 7583703057) (lf 7583703057)) (node (lf 64327403610133) (lf 860280996443275272) (lf 64327403610133) (lf 64327403610133)) (node (lf 66528306077753) (lf 8117396129536604045320) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14698111123) (lf 927848736091652124) (lf 1044936275599687736) (lf 14698111123)) (node (lf 8120639529) (lf 9150566931048665137180) (lf 8120639529) (lf 8120639529)) (node (lf 16980353243) (lf 91265841102886) (lf 16980353243) (lf 16980353243)) (node (lf 141304224653501) (lf 9002812825677532119052) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1105927) (lf 3408159) (lf 990873288056635412) (lf 1105927)) (node (lf 56628540137479) (lf 6346382602065745772560) (lf 1044953867785797712) (lf 56628540137479)) (node (lf 47834057990151) (lf 95665028235310) (lf 47834057990151) (lf 47834057990151)) (node (lf 1117020816129425576) (lf 108864469598278) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 10537279629) (lf 3539279) (lf 8707709972986590625834) (lf 10537279629)) (node (lf 59927477723179) (lf 1134986279256981520) (lf 59927477723179) (lf 59927477723179)) (node (lf 100949364644900102929465358) (lf 981897974504915022) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8255332403) (lf 6272640657369000624136) (lf 8255332403) (lf 8255332403))) (node (node (lf 29138736029701) (lf 3219847) (lf 828760193340211250) (lf 29138736029701)) (node (lf 133053390700723) (lf 138546787516440) (lf 133053390700723) (lf 133053390700723)) (node (lf 135804250415303) (lf 990866691188293640) (lf 135804250415303) (lf 135804250415303)) (node (lf 141303956283609) (lf 7748515291257270468616) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 85837127663781805736230924) (lf 1116988373152940067) (lf 9002893916859104002108) (lf 85837127663781805736230924)) (node (lf 11585104750433446281242) (lf 9150368779262130241576) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 14765719712) (lf 972882534281707562) (lf 14765719712) (lf 14765719712)) (node (lf 1007735) (lf 891789697402585100) (lf 1007735) (lf 1007735)))) (node (node (node (lf 22541666230281) (lf 3359023) (lf 9003074038853966594068) (lf 22541666230281)) (node (lf 1035927981531652230) (lf 9297915697060171284496) (lf 9003074078436385194076) (lf 1035927981531652230)) (node (lf 7047159879) (lf 963865985285799982) (lf 7047159879) (lf 7047159879)) (node (lf 16040943787) (lf 120952655151184) (lf 16040943787) (lf 16040943787))) (node (node (lf 11745222795) (lf 3211609) (lf 882806686598234160) (lf 11745222795)) (node (lf 1062952877763674252) (lf 92366493253656) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1728595) (lf 1117010363385823316) (lf 1728595) (lf 1728595)) (node (lf 68727329169461) (lf 7231889363602151653384) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3691192343) (lf 107212047581200) (lf 9002920932959310135346) (lf 3691192343)) (node (lf 93091568025198314593337364) (lf 8043555121041219354652) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8120901717) (lf 882782499154460684) (lf 8120901717) (lf 8120901717)) (node (lf 8389615707) (lf 1098953083654373384) (lf 8389615707) (lf 8389615707))) (node (node (lf 8117414155484147122316) (lf 107214598209590) (lf 9003074060844199149628) (lf 8117414155484147122316)) (node (lf 4094124085) (lf 9150566937645734903848) (lf 4094124085) (lf 4094124085)) (node (lf 1990891) (lf 127556167467056) (lf 1990891) (lf 1990891)) (node (lf 1153058960071049406) (lf 882786895388868628) (lf 1153058960071049406) (lf 1153058960071049406))))) (node (node (node (node (lf 1106053) (lf 3293449) (lf 7969822183543728963604) (lf 1106053)) (node (lf 1564823) (lf 136352529055828) (lf 8707809066472044118084) (lf 1564823)) (node (lf 139100906021021) (lf 6863008545114027376684) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876165) (lf 101161445752888) (lf 1876165) (lf 1876165))) (node (node (lf 9597722763) (lf 3440955) (lf 882796791798988838) (lf 9597722763)) (node (lf 12416524425) (lf 927820693310439440) (lf 12416524425) (lf 12416524425)) (node (lf 12175328519691862294538) (lf 113257214492724) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1135037413930598572) (lf 1099005865245966440) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 79724190736521) (lf 3211625) (lf 990899676335603760) (lf 79724190736521)) (node (lf 26941189333009) (lf 113254932578328) (lf 26941189333009) (lf 26941189333009)) (node (lf 48933972369429) (lf 105015306608690) (lf 48933972369429) (lf 48933972369429)) (node (lf 7986667575) (lf 7305712368694143107080) (lf 7986667575) (lf 7986667575))) (node (node (lf 84628054252200188107210760) (lf 117660831105048) (lf 8117450199120411656248) (lf 84628054252200188107210760)) (node (lf 31339772813337) (lf 837755300114546716) (lf 31339772813337) (lf 31339772813337)) (node (lf 1126020867820175514) (lf 972882532805312532) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 114852675792889672658419804) (lf 6789167508031340363788) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 4630618117) (lf 3408153) (lf 8560172037099036901396) (lf 4630618117)) (node (lf 11611218053) (lf 783705503086870544) (lf 9002956972751445442630) (lf 11611218053)) (node (lf 581699) (lf 963864885774172204) (lf 581699) (lf 581699)) (node (lf 9076870068535266164902) (lf 909834883244310596) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9887652990688889487364) (lf 3342661) (lf 1098971775351783466) (lf 9887652990688889487364)) (node (lf 102816082649227) (lf 9150512881256066826256) (lf 102816082649227) (lf 102816082649227)) (node (lf 15906414733) (lf 1116992771199762486) (lf 15906414733) (lf 15906414733)) (node (lf 62129722499121) (lf 6567707497755597504520) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14161191059) (lf 3178869) (lf 1044950569250865200) (lf 14161191059)) (node (lf 30240126951443) (lf 1135020364117164056) (lf 30240126951443) (lf 30240126951443)) (node (lf 64327135043605) (lf 860290892048072712) (lf 64327135043605) (lf 64327135043605)) (node (lf 113643749955258445950943288) (lf 7231970428395444469768) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1286173) (lf 1116999920441557020) (lf 9002956965054864048184) (lf 1286173)) (node (lf 136901614297257) (lf 774711498374479912) (lf 136901614297257) (lf 136901614297257)) (node (lf 139103053766813) (lf 1098983323579875366) (lf 139103053766813) (lf 139103053766813)) (node (lf 139104664395965) (lf 828739302619283468) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 4765048839) (lf 3522847) (lf 7969939277134040809492) (lf 4765048839)) (node (lf 88859811120682653817520134) (lf 8043483056850111528976) (lf 1099005860212703312) (lf 88859811120682653817520134)) (node (lf 1035945575865442498) (lf 819750797209681966) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 136355080077480) (lf 972886377539240006) (lf 136355080077480) (lf 136355080077480))) (node (node (lf 1171471) (lf 3195219) (lf 8707746001783609655338) (lf 1171471)) (node (lf 59926672416781) (lf 85765396856856) (lf 59926672416781) (lf 59926672416781)) (node (lf 131405532717199) (lf 8043744299713359953998) (lf 131405532717199) (lf 131405532717199)) (node (lf 16443662547) (lf 6936723444023752441864) (lf 16443662547) (lf 16443662547))) (node (node (lf 83417800140907063963435012) (lf 3441021) (lf 7231970451485188653106) (lf 83417800140907063963435012)) (node (lf 33538930286643) (lf 756690502795198492) (lf 33538930286643) (lf 33538930286643)) (node (lf 1108004270019068102) (lf 1062924286098661384) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 136905641107641) (lf 8707745983091911983112) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 88521223348365) (lf 107214597963828) (lf 8707755018878469062716) (lf 88521223348365)) (node (lf 103916399648923) (lf 92366493351976) (lf 103916399648923) (lf 103916399648923)) (node (lf 876645) (lf 105015708942384) (lf 876645) (lf 876645)) (node (lf 974943) (lf 990868890010124300) (lf 974943) (lf 974943)))) (node (node (node (lf 79790579942186610048679940) (lf 3211569) (lf 846767993437683750) (lf 79790579942186610048679940)) (node (lf 57727649128487) (lf 7600833256674315042832) (lf 57727649128487) (lf 57727649128487)) (node (lf 7047094341) (lf 1116988373153480750) (lf 7047094341) (lf 7047094341)) (node (lf 1941613) (lf 129749620613200) (lf 1941613) (lf 1941613))) (node (node (lf 13892968591) (lf 3440987) (lf 1044936275599491120) (lf 13892968591)) (node (lf 61026049810471) (lf 819749693805658136) (lf 61026049810471) (lf 61026049810471)) (node (lf 102157552558725185994768402) (lf 1135026961187029076) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 112434676543674628493180980) (lf 801715503818473480) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 14429642899) (lf 878301992559493136) (lf 9002983983354093436978) (lf 14429642899)) (node (lf 11437233557518980268054) (lf 783712100559470620) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 12691900403601495457816) (lf 105012756348940) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 16980599019) (lf 8560262102494514708488) (lf 16980599019) (lf 16980599019))) (node (node (lf 270351) (lf 1135014320695902262) (lf 8117459212916736180292) (lf 270351)) (node (lf 33539064504349) (lf 783720896652492844) (lf 33539064504349) (lf 33539064504349)) (node (lf 1876069) (lf 134153237332016) (lf 1876069) (lf 1876069)) (node (lf 1056893) (lf 972858889278455828) (lf 1056893) (lf 1056893))))) (node (node (node (node (lf 1138823) (lf 3326221) (lf 9002839851673342902292) (lf 1138823)) (node (lf 2214830105) (lf 1135024766928781398) (lf 8707836088069808390212) (lf 2214830105)) (node (lf 138551150198940) (lf 9150404810258172526636) (lf 138551150198940) (lf 138551150198940)) (node (lf 7449927719) (lf 1098983324787834936) (lf 7449927719) (lf 7449927719))) (node (node (lf 11476787339) (lf 3375425) (lf 1062940778772955174) (lf 11476787339)) (node (lf 1044936279962468488) (lf 1116971880478572560) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 13893197963) (lf 136347495596084) (lf 13893197963) (lf 13893197963)) (node (lf 7449731119) (lf 6124949611188743929864) (lf 7449731119) (lf 7449731119))) (node (node (lf 79724123619464) (lf 3244397) (lf 108857020432432) (lf 79724123619464)) (node (lf 62125695688721) (lf 136347495333912) (lf 62125695688721) (lf 62125695688721)) (node (lf 64327135158341) (lf 118760074371160) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130743) (lf 9002812823478508863496) (lf 16712130743) (lf 16712130743))) (node (node (lf 6107144219) (lf 756690501989851164) (lf 891813886658396216) (lf 6107144219)) (node (lf 8120639543) (lf 7896134290838605381660) (lf 8120639543) (lf 8120639543)) (node (lf 51133398294557) (lf 860280998456541222) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067245805) (lf 8707628891700623392780) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1122437) (lf 3522841) (lf 7748524305053594992660) (lf 1122437)) (node (lf 15302230184) (lf 927820693310210064) (lf 8707908146763358076998) (lf 15302230184)) (node (lf 1630403) (lf 1116987273641852972) (lf 1630403) (lf 1630403)) (node (lf 8121098345) (lf 972885278027612228) (lf 8121098345) (lf 8121098345))) (node (node (lf 86321394720907) (lf 3195211) (lf 7231952432688632627242) (lf 86321394720907)) (node (lf 1053937981860438154) (lf 1134986279256752144) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 129755929673868) (lf 927843783457488954) (lf 129755929673868) (lf 129755929673868)) (node (lf 111225344864161882050265136) (lf 7305577260705321746440) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 14161240211) (lf 3252619) (lf 1098997064119550000) (lf 14161240211)) (node (lf 92484965266054652776169490) (lf 136347495596056) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1761367) (lf 891787499385962504) (lf 1761367) (lf 1761367)) (node (lf 113643749955257345633878072) (lf 7748479262460251439112) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 51129237020685) (lf 107213927120940) (lf 8707908139066776682552) (lf 51129237020685)) (node (lf 16644513960) (lf 774711502401011752) (lf 16644513960) (lf 16644513960)) (node (lf 16980353181) (lf 860290894329774122) (lf 16980353181) (lf 16980353181)) (node (lf 9445872513900345000124) (lf 9002839847275296391180) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 13355786375) (lf 3260711) (lf 9002956945263654748180) (lf 13355786375)) (node (lf 127005338443943) (lf 6420223621556246741008) (lf 9002984000946279481426) (lf 127005338443943)) (node (lf 8486466157489704943750) (lf 9297996778346138517550) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742795) (lf 1062958376529264710) (lf 7315742795) (lf 7315742795))) (node (node (lf 5301739535) (lf 3391829) (lf 8707908131370195288106) (lf 5301739535)) (node (lf 15906218155) (lf 981870486713761816) (lf 15906218155) (lf 15906218155)) (node (lf 130855776895118) (lf 981897975981359182) (lf 130855776895118) (lf 130855776895118)) (node (lf 16846315731) (lf 7748380183268449107976) (lf 16846315731) (lf 16846315731))) (node (node (lf 85771907383428) (lf 3383707) (lf 8707709977384637136946) (lf 85771907383428)) (node (lf 64325524299827) (lf 9297915703657241051164) (lf 64325524299827) (lf 64325524299827)) (node (lf 1108003719927611542) (lf 666609717040283660) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 136904835801273) (lf 7969885227341442498568) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 103914386137229) (lf 117660831105076) (lf 1062952873400860732) (lf 103914386137229)) (node (lf 138001260109995) (lf 837761897184313384) (lf 138001260109995) (lf 138001260109995)) (node (lf 106994141370981130044981282) (lf 108864469516336) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105583) (lf 8707908114877520871436) (lf 2105583) (lf 2105583)))) (node (node (node (lf 79174032212100) (lf 3277107) (lf 972868784883105830) (lf 79174032212100)) (node (lf 31339370061833) (lf 9150359758868735950864) (lf 31339370061833) (lf 31339370061833)) (node (lf 7046995977) (lf 100061195714612) (lf 7046995977) (lf 7046995977)) (node (lf 13429788193594314408036) (lf 990907373118521426) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 26939175854089) (lf 3178845) (lf 909830483788398640) (lf 26939175854089)) (node (lf 96218744414351) (lf 981879282806915096) (lf 96218744414351) (lf 96218744414351)) (node (lf 133605361377491) (lf 981902374027870294) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135043461982863588) (lf 891787497708060680) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 963870385950048390) (lf 981891930814890000) (lf 7231970454783723536440) (lf 963870385950048390)) (node (lf 101717107957911) (lf 9150368772665060474908) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398278219) (lf 1044912086343999500) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315707) (lf 8707908112678497615880) (lf 16846315707) (lf 16846315707))) (node (node (lf 778267) (lf 981891933633462330) (lf 909834882237677636) (lf 778267)) (node (lf 4094074909) (lf 783720898799976492) (lf 4094074909) (lf 4094074909)) (node (lf 7852630117) (lf 882803389875388466) (lf 7852630117) (lf 7852630117)) (node (lf 17249050873) (lf 1098959680723877908) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 1597579) (lf 3490065) (lf 8560136008302017871892) (lf 1597579)) (node (lf 270361) (lf 1117012567442522202) (lf 8707908145663846449220) (lf 270361)) (node (lf 1564847) (lf 927836086876094508) (lf 1564847) (lf 1564847)) (node (lf 16577798375) (lf 945860937725395004) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624500363) (lf 3506497) (lf 8707908129171172032550) (lf 13624500363)) (node (lf 90068884532267570048622626) (lf 9150404794865009737744) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 14832722117) (lf 119854284357684) (lf 14832722117) (lf 14832722117)) (node (lf 16040911023) (lf 6936606350433440595976) (lf 16040911023) (lf 16040911023))) (node (node (lf 1204243) (lf 3285391) (lf 115454224498736) (lf 1204243)) (node (lf 62125695672337) (lf 100063074762776) (lf 62125695672337) (lf 62125695672337)) (node (lf 64327672078421) (lf 630578720997998600) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577781943) (lf 7453313342881852227592) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537361547) (lf 878296495806578716) (lf 8707755016679445807160) (lf 10537361547)) (node (lf 8120639541) (lf 1134992876326518812) (lf 8120639541) (lf 8120639541)) (node (lf 1567303803656110108) (lf 860290894061338662) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 139105067049149) (lf 1062926485121531916) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 13221601413) (lf 3473693) (lf 9002902902068126203924) (lf 13221601413)) (node (lf 1368103) (lf 79172353589264) (lf 9002956974950468698186) (lf 1368103)) (node (lf 11953940565910645915652) (lf 837765192095268910) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 108807751488355205487820840) (lf 1062957277017636932) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 86321394720901) (lf 3342667) (lf 8707691958588081111082) (lf 86321394720901)) (node (lf 33538393350187) (lf 981863891120898064) (lf 33538393350187) (lf 33538393350187)) (node (lf 1695823) (lf 981886980865081402) (lf 1695823) (lf 1695823)) (node (lf 1990771) (lf 8117233999950018412552) (lf 1990771) (lf 1990771))) (node (node (lf 15944596496403) (lf 3473785) (lf 1099005860212703280) (lf 15944596496403)) (node (lf 133603213631667) (lf 1135024762163740696) (lf 133603213631667) (lf 133603213631667)) (node (lf 103367511432038939215052822) (lf 74773166686216) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905775456473) (lf 8707709954294892953608) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 85837127537679366701088780) (lf 1116999921515298860) (lf 882808886426894396) (lf 85837127537679366701088780)) (node (lf 32439015923739) (lf 6715398561528040243240) (lf 32439015923739) (lf 32439015923739)) (node (lf 17248788697) (lf 909832139498405930) (lf 17248788697) (lf 17248788697)) (node (lf 1056891) (lf 8560136003903971360780) (lf 1056891) (lf 1056891)))) (node (node (node (lf 13355901063) (lf 3195179) (lf 8560280123490093989908) (lf 13355901063)) (node (lf 819750800968704134) (lf 756683907872915472) (lf 9003002018643323879512) (lf 819750800968704134)) (node (lf 4765294601) (lf 981880382318870574) (lf 4765294601) (lf 4765294601)) (node (lf 16846266603) (lf 1044946177043005514) (lf 16846266603) (lf 16846266603))) (node (node (lf 9731956875) (lf 3408215) (lf 990889780730806320) (lf 9731956875)) (node (lf 12684992653) (lf 783718697226534936) (lf 12684992653) (lf 12684992653)) (node (lf 5436465169) (lf 1135020364117442638) (lf 5436465169) (lf 5436465169)) (node (lf 2007157) (lf 9002758780282980319240) (lf 2007157) (lf 2007157))) (node (node (lf 85771907383428) (lf 3539327) (lf 8560172053591711318066) (lf 85771907383428)) (node (lf 64325255864341) (lf 6862963500321660567580) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106603545) (lf 860285394758287372) (lf 48934106603545) (lf 48934106603545)) (node (lf 9187586568371679461560) (lf 945830694042075144) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 6936696433977169445004) (lf 138546787147828) (lf 9002983988851651575868) (lf 6936696433977169445004)) (node (lf 9224227824150620029082) (lf 92366493614120) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876163) (lf 6375997488) (lf 1876163) (lf 1876163)) (node (lf 2056383) (lf 6789167512429386874900) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1138699) (lf 3391797) (lf 9002812839971183280166) (lf 1138699)) (node (lf 89464347826477860678582280) (lf 6862972500923845558288) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 7047159817) (lf 1116992771199516724) (lf 7047159817) (lf 7047159817)) (node (lf 13429788193594314358828) (lf 1044953873624399960) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 44533509398541) (lf 3342685) (lf 990895278289027120) (lf 44533509398541)) (node (lf 1071961176664260774) (lf 819750793317302296) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1089990970954113218) (lf 1135024762163953750) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 138555110105316) (lf 972852292208689160) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 31337759285257) (lf 107212852920344) (lf 8117414170323392626744) (lf 31337759285257)) (node (lf 135801968418983) (lf 85767544537116) (lf 135801968418983) (lf 135801968418983)) (node (lf 104576584825608357357895706) (lf 860280997248581652) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9298289549712696230074) (lf 6789068428839538032652) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1319067) (lf 981897981551394894) (lf 972885277557784644) (lf 1319067)) (node (lf 8389107741) (lf 819749693805723692) (lf 8389107741) (lf 8389107741)) (node (lf 16443580645) (lf 1044932977064927282) (lf 16443580645) (lf 16443580645)) (node (lf 3187075) (lf 7969795161945964691476) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 90119) (lf 3318163) (lf 7305739396888977145876) (lf 90119)) (node (lf 1269903) (lf 7516880931) (lf 7969939303522319876164) (lf 1269903)) (node (lf 95509714816837451367415836) (lf 94565516607532) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1941733) (lf 891817741928415288) (lf 1941733) (lf 1941733))) (node (node (lf 2885804043) (lf 3178809) (lf 8560118003799113007142) (lf 2885804043)) (node (lf 101716168335497) (lf 9297942718657935556624) (lf 101716168335497) (lf 101716168335497)) (node (lf 12175328519692063694914) (lf 1135009369000722484) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 139104127590573) (lf 1062970465587028060) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 82209907429036952849072140) (lf 3309923) (lf 107757508788272) (lf 82209907429036952849072140)) (node (lf 26941189365777) (lf 1135002771930857496) (lf 26941189365777) (lf 26941189365777)) (node (lf 51133264076883) (lf 1135043453861691504) (lf 51133264076883) (lf 51133264076883)) (node (lf 8121147447) (lf 6789203534629336137736) (lf 8121147447) (lf 8121147447))) (node (node (lf 84628054144109948558278664) (lf 107214597963800) (lf 882806687403638840) (lf 84628054144109948558278664)) (node (lf 9076653868811560468630) (lf 819740901605031964) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1126020867820241098) (lf 882786897200971796) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 68727329366077) (lf 747674509326467084) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1409359877) (lf 3293461) (lf 7748515297854340235284) (lf 1409359877)) (node (lf 319523) (lf 702640708586242064) (lf 990900775847329862) (lf 319523)) (node (lf 1441222253529661472) (lf 94565516869676) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 16577781959) (lf 891820491177246788) (lf 16577781959) (lf 16577781959))) (node (node (lf 24740957888517) (lf 3227973) (lf 990885382684278826) (lf 24740957888517)) (node (lf 129204361732267) (lf 7896134284241535614992) (lf 129204361732267) (lf 129204361732267)) (node (lf 15906463885) (lf 1135043453861691444) (lf 15906463885) (lf 15906463885)) (node (lf 62129722695729) (lf 9002641686692668473352) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10134659219) (lf 3482023) (lf 134148203872304) (lf 10134659219)) (node (lf 91882494582086001678942224) (lf 113255335444504) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 64327672045637) (lf 105012487651336) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528305946681) (lf 8560117987306438590472) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12550627467) (lf 107212853379100) (lf 1062950674377605176) (lf 12550627467)) (node (lf 8120639513) (lf 1116978477548830748) (lf 8120639513) (lf 8120639513)) (node (lf 14832853149) (lf 990896932522786854) (lf 14832853149) (lf 14832853149)) (node (lf 141304224522429) (lf 6936804511016068513804) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 2617319431) (lf 3440927) (lf 1044916484390387732) (lf 2617319431)) (node (lf 88858040197222780681601030) (lf 6420169578360718196752) (lf 1098997064119550032) (lf 88858040197222780681601030)) (node (lf 98531217821735768159698950) (lf 1116988373152989230) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108541542568) (lf 108858027147334) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 11611021453) (lf 3211601) (lf 7305793452179133595690) (lf 11611021453)) (node (lf 59926403964941) (lf 9298275985030361579536) (lf 59926403964941) (lf 59926403964941)) (node (lf 100949364644900102929432590) (lf 113257214541902) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7718199347) (lf 747672308155727880) (lf 7718199347) (lf 7718199347))) (node (node (lf 46730922074117) (lf 3375485) (lf 8560118010396182773810) (lf 46730922074117)) (node (lf 133053122240658) (lf 1135043453861691416) (lf 133053122240658) (lf 133053122240658)) (node (lf 119311441649815) (lf 1044940126038065160) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303956283577) (lf 7969876220142187741192) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 86322065875085) (lf 1116988373153112110) (lf 891816085681651772) (lf 86322065875085)) (node (lf 11585104750433446215706) (lf 819747494782468136) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 140752254075040) (lf 1044940128319766570) (lf 140752254075040) (lf 140752254075040)) (node (lf 1007727) (lf 8707754992490189996044) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1677860873) (lf 3457327) (lf 8560054953404329705510) (lf 1677860873)) (node (lf 1384489) (lf 6420241635954756255760) (lf 9003074085033454960744) (lf 1384489)) (node (lf 5973270537) (lf 981880383795314734) (lf 5973270537) (lf 5973270537)) (node (lf 16846250187) (lf 127556167467088) (lf 16846250187) (lf 16846250187))) (node (node (lf 13892706443) (lf 3277145) (lf 891813885987192880) (lf 13892706443)) (node (lf 1433647) (lf 1116985074618007576) (lf 1433647) (lf 1433647)) (node (lf 50033618231379) (lf 1135024762163740756) (lf 50033618231379) (lf 50033618231379)) (node (lf 112434676557187077582389332) (lf 7305676339897124077576) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5838675991) (lf 878296495001272336) (lf 1044932977064804402) (lf 5838675991)) (node (lf 11363716799950966136852) (lf 774704905331245084) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 5973385241) (lf 891817738975625228) (lf 5973385241) (lf 5973385241)) (node (lf 8389615675) (lf 8117513223126915891208) (lf 8389615675) (lf 8389615675))) (node (node (lf 8117414157133615890572) (lf 963877534855512118) (lf 891820483728162884) (lf 8117414157133615890572)) (node (lf 4094124077) (lf 1116985074618597416) (lf 4094124077) (lf 4094124077)) (node (lf 1925315) (lf 127550328922160) (lf 1925315) (lf 1925315)) (node (lf 2105473) (lf 891794094777827348) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1138821) (lf 3178765) (lf 8117396136133673811988) (lf 1138821)) (node (lf 1564815) (lf 138551552344148) (lf 9002956971651933814852) (lf 1564815)) (node (lf 139100905906333) (lf 819749695819005996) (lf 139100905906333) (lf 139100905906333)) (node (lf 1892455) (lf 972882535221231672) (lf 1892455) (lf 1892455))) (node (node (lf 10403029131) (lf 3506491) (lf 8560172046994641551398) (lf 10403029131)) (node (lf 15637881001) (lf 79170474770448) (lf 15637881001) (lf 15637881001)) (node (lf 99740291233317385788735498) (lf 1117005965339246644) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1957999) (lf 1099005860212703327) (lf 1957999) (lf 1957999))) (node (node (lf 88520417976457) (lf 3309929) (lf 1044942872669356080) (lf 88520417976457)) (node (lf 62125695688745) (lf 5637570584) (lf 62125695688745) (lf 62125695688745)) (node (lf 51132995625029) (lf 105015709261880) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130803) (lf 801715505831755784) (lf 16712130803) (lf 16712130803))) (node (node (lf 84628054252200188107194376) (lf 13087146008) (lf 8560172056890246201400) (lf 84628054252200188107194376)) (node (lf 66524279136309) (lf 9150422815860589019164) (lf 66524279136309) (lf 66524279136309)) (node (lf 1126020317460381850) (lf 1044940126843371540) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 114852675792889672658419772) (lf 6936741460621285212172) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 4630683653) (lf 3424537) (lf 8707745989688981749780) (lf 4630683653)) (node (lf 15369347241) (lf 79168327057424) (lf 8560262136579375169606) (lf 15369347241)) (node (lf 614467) (lf 9298122878036193493036) (lf 614467) (lf 614467)) (node (lf 1908841) (lf 107758515519556) (lf 1908841) (lf 1908841))) (node (node (lf 9887652997286160605194) (lf 3162439) (lf 6789203553321033809962) (lf 9887652997286160605194)) (node (lf 129205167055019) (lf 9298086833846011674640) (lf 129205167055019) (lf 129205167055019)) (node (lf 15906611341) (lf 981884781841825846) (lf 15906611341) (lf 15906611341)) (node (lf 62129454063665) (lf 6789068426640514777096) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013723795) (lf 3277173) (lf 1098993765584617520) (lf 12013723795)) (node (lf 32439150206995) (lf 117653516222488) (lf 32439150206995) (lf 32439150206995)) (node (lf 102762974726248130400632900) (lf 882810539452432392) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 113643749955258445950812216) (lf 7305757404690416893960) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 15944730714125) (lf 1135014318951071772) (lf 8560262128882793775160) (lf 15944730714125)) (node (lf 12416630952) (lf 6715389554328785485864) (lf 12416630952) (lf 12416630952)) (node (lf 2072797) (lf 105014769352746) (lf 2072797) (lf 2072797)) (node (lf 139104127525053) (lf 8117396131735627300876) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 9597689991) (lf 3162407) (lf 8117513229723985657876) (lf 9597689991)) (node (lf 88859811120685952352403462) (lf 702640714223419408) (lf 1099008059235991632) (lf 88859811120685952352403462)) (node (lf 963883583311200390) (lf 837765193840148526) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1925227) (lf 990900776048754758) (lf 1925227) (lf 1925227))) (node (node (lf 1140973579) (lf 3227987) (lf 8560181056392919564330) (lf 1140973579)) (node (lf 59927477723149) (lf 819740897712504856) (lf 59927477723149) (lf 59927477723149)) (node (lf 131405532684431) (lf 963883577471844430) (lf 131405532684431) (lf 131405532684431)) (node (lf 16443662515) (lf 7231871349203642138632) (lf 16443662515) (lf 16443662515))) (node (node (lf 83418980732527781374738436) (lf 3506557) (lf 846774591849726002) (lf 83418980732527781374738436)) (node (lf 31339638579221) (lf 6862945485923151052828) (lf 31339638579221) (lf 31339638579221)) (node (lf 972895731106496662) (lf 1098983321566609416) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 141303956185305) (lf 9002893888271801679880) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 103914654638229) (lf 107214866432052) (lf 8560199080687033729084) (lf 103914654638229)) (node (lf 138001394393267) (lf 1116985074618105896) (lf 138001394393267) (lf 138001394393267)) (node (lf 876647) (lf 105015977410608) (lf 876647) (lf 876647)) (node (lf 14093889000144529899614) (lf 1044912086343876620) (lf 14093889000144529899614) (lf 14093889000144529899614)))) (node (node (node (lf 92918464454791) (lf 3244337) (lf 882796790993518630) (lf 92918464454791)) (node (lf 31338833174537) (lf 774698306382430224) (lf 31338833174537) (lf 31338833174537)) (node (lf 5436383241) (lf 1135002771931398190) (lf 5436383241) (lf 5436383241)) (node (lf 68727060930667) (lf 134148203995216) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 7600842263877932630150) (lf 3473755) (lf 1098979471933243440) (lf 7600842263877932630150)) (node (lf 11142328842871013457934) (lf 927836086473162776) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 102158438002440724053245970) (lf 136347495825492) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104933028083) (lf 828737101985349640) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12282159239) (lf 927848735286345744) (lf 8707908135768241799218) (lf 12282159239)) (node (lf 11437512781245968695318) (lf 6862972507520915324956) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 16711885015) (lf 76972189941772) (lf 16711885015) (lf 16711885015)) (node (lf 16980599003) (lf 8707836055084459556872) (lf 16980599003) (lf 16980599003))) (node (node (lf 778273) (lf 927848738104918074) (lf 8560181070686570725444) (lf 778273)) (node (lf 68723570860085) (lf 6715398563727063498796) (lf 68723570860085) (lf 68723570860085)) (node (lf 7315726437) (lf 860288695843356722) (lf 7315726437) (lf 7315726437)) (node (lf 8658034801) (lf 990873288056373268) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 1204359) (lf 3375377) (lf 7231970434992514236436) (lf 1204359)) (node (lf 2214830097) (lf 119854284357667) (lf 9002983993249698086980) (lf 2214830097)) (node (lf 138551150084252) (lf 837764094328520748) (lf 138551150084252) (lf 138551150084252)) (node (lf 7986798631) (lf 882810542942093372) (lf 7986798631) (lf 7986798631))) (node (node (lf 13624270987) (lf 3408193) (lf 1098969576328790054) (lf 13624270987)) (node (lf 1400875) (lf 1134986279256490000) (lf 1400875) (lf 1400875)) (node (lf 15772377291) (lf 138546787287092) (lf 15772377291) (lf 15772377291)) (node (lf 16040943823) (lf 6272523563778688778248) (lf 16040943823) (lf 16040943823))) (node (node (lf 87970662170764) (lf 3260781) (lf 972886377069330480) (lf 87970662170764)) (node (lf 3288703017) (lf 138546787024920) (lf 3288703017) (lf 3288703017)) (node (lf 46734814781461) (lf 120959097626716) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880279) (lf 6936804508817045258248) (lf 16577880279) (lf 16577880279))) (node (node (lf 6107127827) (lf 756690503801831452) (lf 7748524324844804292664) (lf 6107127827)) (node (lf 66524279136281) (lf 8043708243428550230044) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718605853) (lf 105014500917286) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067245789) (lf 846753699786522636) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 13221568645) (lf 3375389) (lf 7969885233938512265236) (lf 13221568645)) (node (lf 125355869667460) (lf 79170474541072) (lf 9003056051943247773766) (lf 125355869667460)) (node (lf 1663171) (lf 1135001672419770412) (lf 1663171) (lf 1663171)) (node (lf 66528037642281) (lf 990899676537126980) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9731940491) (lf 3244363) (lf 7305739408983605051434) (lf 9731940491)) (node (lf 1053944578930204810) (lf 8043744265628499492880) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 129757137682572) (lf 7896134307331279798330) (lf 129757137682572) (lf 129757137682572)) (node (lf 111225898279995991998988336) (lf 666607517010395144) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 14161436819) (lf 3375481) (lf 1062970465587003440) (lf 14161436819)) (node (lf 92487031301390908245950482) (lf 138546787287064) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 65426781003799) (lf 909832137216704520) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905775554793) (lf 7969840191345168711688) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 51131384569877) (lf 94565516541987) (lf 9003056044246666379320) (lf 51131384569877)) (node (lf 1531963) (lf 9150359772062875484200) (lf 1531963) (lf 1531963)) (node (lf 778331) (lf 882810541734133802) (lf 778331) (lf 778331)) (node (lf 9445872513899808129212) (lf 7231970430594467725324) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 11208351879) (lf 3309863) (lf 8117540251321749930004) (lf 11208351879)) (node (lf 100616656707719) (lf 756683905725431824) (lf 8560280157574954451026) (lf 100616656707719)) (node (lf 5436399685) (lf 927837186387722286) (lf 5436399685) (lf 5436399685)) (node (lf 7315742763) (lf 1098987168514957382) (lf 7315742763) (lf 7315742763))) (node (node (lf 3154239499) (lf 3424597) (lf 828760191729549360) (lf 3154239499)) (node (lf 103915460059277) (lf 85769423388696) (lf 103915460059277) (lf 103915460059277)) (node (lf 130855776862350) (lf 9150566958536455831630) (lf 130855776862350) (lf 130855776862350)) (node (lf 16846315699) (lf 7969741112153366380552) (lf 16846315699) (lf 16846315699))) (node (node (lf 85771907383428) (lf 3408255) (lf 9002857882564526833714) (lf 85771907383428)) (node (lf 64324987412501) (lf 6420241642551826022428) (lf 64324987412501) (lf 64324987412501)) (node (lf 1777753) (lf 860278797688422412) (lf 1777753) (lf 1777753)) (node (lf 9445854497302812360920) (lf 8560181037701221892104) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 121506572181645) (lf 119859854393396) (lf 1098981670956695612) (lf 121506572181645)) (node (lf 138001260109979) (lf 927833887852838952) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892581) (lf 108858027065392) (lf 1892581) (lf 1892581)) (node (lf 2105535) (lf 9003056020057410568204) (lf 2105535) (lf 2105535)))) (node (node (node (lf 92368171745412) (lf 3309875) (lf 1044926379994775590) (lf 92368171745412)) (node (lf 57728186064937) (lf 9297933711458680799248) (lf 57728186064937) (lf 57728186064937)) (node (lf 7047159889) (lf 963870381587218484) (lf 7047159889) (lf 7047159889)) (node (lf 13429734148749317144620) (lf 1044950569250971730) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 18143082815497) (lf 3195229) (lf 103359462211632) (lf 18143082815497)) (node (lf 131403384971431) (lf 94565516541976) (lf 131403384971431) (lf 131403384971431)) (node (lf 120410953375891) (lf 9150566962934502342742) (lf 120410953375891) (lf 120410953375891)) (node (lf 138555110105330) (lf 909801896485978120) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 31337759301653) (lf 107212048302096) (lf 7305757431078695960632) (lf 31337759301653)) (node (lf 135802102669491) (lf 9297942725255005323292) (lf 135802102669491) (lf 135802102669491)) (node (lf 67626072694859) (lf 1062954524816015372) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846250203) (lf 9003056017858387312648) (lf 16846250203) (lf 16846250203))) (node (node (lf 188431) (lf 1135014320964337722) (lf 8117477227315245695044) (lf 188431)) (node (lf 8389107765) (lf 783720900679024684) (lf 8389107765) (lf 8389107765)) (node (lf 7315693637) (lf 97862910869554) (lf 7315693637) (lf 7315693637)) (node (lf 2105597) (lf 6789203541226405904404) (lf 2105597) (lf 2105597))))) (node (node (node (node (lf 1597587) (lf 3522833) (lf 8707709960891962720276) (lf 1597587)) (node (lf 270353) (lf 1135026965952036954) (lf 9003056050843736145988) (lf 270353)) (node (lf 4094107697) (lf 7896134299634698403884) (lf 4094107697) (lf 4094107697)) (node (lf 15638257863) (lf 972882535489667132) (lf 15638257863) (lf 15638257863))) (node (node (lf 7453250302387237781643) (lf 3522881) (lf 9003056034351061729318) (lf 7453250302387237781643)) (node (lf 90068884478223274941366282) (lf 9297978747454954586128) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15906463941) (lf 1117012562409111604) (lf 15906463941) (lf 15906463941)) (node (lf 16040714415) (lf 630578719991365640) (lf 16040714415) (lf 16040714415))) (node (node (lf 3422724115) (lf 3375473) (lf 118753162035248) (lf 3422724115)) (node (lf 3288670225) (lf 1116992771199516696) (lf 3288670225) (lf 3288670225)) (node (lf 51133264076821) (lf 860268901815189512) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577650871) (lf 828737103596027912) (lf 16577650871) (lf 16577650871))) (node (node (lf 12550643867) (lf 107212853116956) (lf 9002902921859335503928) (lf 12550643867)) (node (lf 31339638497305) (lf 8043744272225569259548) (lf 31339638497305) (lf 31339638497305)) (node (lf 12839492372788973043740) (lf 882810541465698342) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224719085) (lf 1098955282677366796) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1220741) (lf 3490077) (lf 7748542319452104507412) (lf 1220741)) (node (lf 56628003282983) (lf 1116971880478343184) (lf 9003002010946742485066) (lf 56628003282983)) (node (lf 125357547602052) (lf 927837185984856110) (lf 125357547602052) (lf 125357547602052)) (node (lf 136904835915945) (lf 1062957271447494724) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 95117487743109) (lf 3359055) (lf 7231970447087142141994) (lf 95117487743109)) (node (lf 26941055131661) (lf 9150566924451595370512) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535523139655) (lf 1116994970223247418) (lf 44535523139655) (lf 44535523139655)) (node (lf 7852679251) (lf 8559955857719852957704) (lf 7852679251) (lf 7852679251))) (node (node (lf 46730922074131) (lf 3506553) (lf 1099008059235991600) (lf 46730922074131)) (node (lf 133602945163411) (lf 119854284357656) (lf 133602945163411) (lf 133602945163411)) (node (lf 103367511432038389123694614) (lf 945830694914506760) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 136905775456441) (lf 9002857859474782650376) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 85837127663781805736280084) (lf 107214061076526) (lf 7969876248729490063420) (lf 85837127663781805736280084)) (node (lf 67623924949035) (lf 6862972514117985091624) (lf 67623924949035) (lf 67623924949035)) (node (lf 14832836769) (lf 105014769614890) (lf 14832836769) (lf 14832836769)) (node (lf 1056887) (lf 8707709956493916209164) (lf 1056887) (lf 1056887)))) (node (node (node (lf 13356032135) (lf 3244331) (lf 9003001981259928535060) (lf 13356032135)) (node (lf 1035927981531660455) (lf 7895963147455695224848) (lf 8707908156658962727000) (lf 1035927981531660455)) (node (lf 5973352519) (lf 95665028497454) (lf 5973352519) (lf 5973352519)) (node (lf 15906726091) (lf 1044946171204460618) (lf 15906726091) (lf 15906726091))) (node (node (lf 9731956871) (lf 3424599) (lf 1044932977064558640) (lf 9731956871)) (node (lf 15906349229) (lf 92362466721816) (lf 15906349229) (lf 15906349229)) (node (lf 62127843434513) (lf 9298276019115222040654) (lf 62127843434513) (lf 62127843434513)) (node (lf 68727597867093) (lf 765686706665242632) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10470203524) (lf 13086654499) (lf 9002893911361545863218) (lf 10470203524)) (node (lf 64325524299797) (lf 7600833263271384809500) (lf 64325524299797) (lf 64325524299797)) (node (lf 8120901719) (lf 860288693293219852) (lf 8120901719) (lf 8120901719)) (node (lf 9445854497302006923448) (lf 972852292208951304) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 8117288054694580748428) (lf 138551552344116) (lf 8560280145480326545468) (lf 8117288054694580748428)) (node (lf 9224227824150619963546) (lf 1116985074618368040) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925351) (lf 115461539381296) (lf 1925351) (lf 1925351)) (node (lf 2023663) (lf 801722100888240148) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1006739467) (lf 3424565) (lf 6936804525309719674918) (lf 1006739467)) (node (lf 10920940896786848227336) (lf 783705505637187600) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 12101460473105837752328) (lf 1135007169977434164) (lf 12101460473105837752328) (lf 12101460473105837752328)) (node (lf 16980484331) (lf 1044953867785855064) (lf 16980484331) (lf 16980484331))) (node (node (lf 44533509398537) (lf 3318163) (lf 1044938474622779440) (lf 44533509398537)) (node (lf 1071961176664260750) (lf 837765192095219736) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 981902380672499858) (lf 9298276023513268551766) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023543) (lf 990866690986606600) (lf 2023543) (lf 2023543))) (node (node (lf 48929945329673) (lf 107213658325016) (lf 8560136028093227171896) (lf 48929945329673)) (node (lf 7010591510958326464662) (lf 85769423585308) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825607806998102042) (lf 105013292957716) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2072701) (lf 666609716033650700) (lf 2072701) (lf 2072701))) (node (node (lf 1319063) (lf 113262784806990) (lf 990899676335702084) (lf 1319063)) (node (lf 33538661785629) (lf 837764092583641132) (lf 33538661785629) (lf 33538661785629)) (node (lf 15638241477) (lf 1062954527366152242) (lf 15638241477) (lf 15638241477)) (node (lf 3219847) (lf 8560090972305744085012) (lf 3219847) (lf 3219847)))))))
set_option maxRecDepth 524288 in
private def p37604 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4cca9dbc14319294ed608c805704c120be49d882e80e703840394845908a07ea9d9c5e10de9216649d885891c3240447048839276220a9d8c19f03b9097e12e825f001a4ebe2eb8238a75b22ac49853ab904e24c29d4c05f0c5611529d3c0e901ca00829d2d3a50a1614942909026a74b4e9428c851520514e96826852d240d140621c8500a747146490453a18a5a14649054841914221029cfc1bf059e06f29cec1990ed2139c2bd53998ee20f6a21fc037087d24e649d89389d433cec75181b31d7d3a4e9cc8ea1036e06e47494ea19d7a06cc750539b8c4219129ccceb11d3a06d479c533d8c1a4cf29cbd031242e14349075395a0be486c28b9258a7271f4c3ec87b08a031b6428040b9833a02e40ee5391a2263fd428b912e8a0304dc280538f886e19ac2f5538d80760b8411b43dd88320f729c5c6570106175414f890910c7224c4315389825a140a9c3c05304c54e1631486250fc94e0e15183da866f08ac19b5381887204b4280537f8ee20f729bec4390a01203647f880ca6f700cc03b5379886a187c2285377a3e647e425f9204915f188412f48658d7222bc432537581a60bc29b9c221081a4dc62da936c87bf10641ef536f88321dc41ef536d833e078a9b5c66b013a0ada9b4c7e90dc21e429aec2210186045a180c41d06013efe305823a9f3b020c32b80a91f1f4d749b14f8b9f163e547c782c11f7d3e5693482bd1f293e2e7c58f97058a3e72862c2c921890a6e114808305354d9e17e93658d3a1a642f553638452020c1505361a6c2484c23491ea90b70b1c42d536188ea1174917535f85020e0c132535da55e203a63ecb1f26ba0e4c1d38c7ca6bb2c7c58a839516114d6e01f8154a6b31f643e8875e9f1309e41358f88a6af3b6c781826d1ee94d563f58790a0df41bc139910ea54710bc32c92a3269d4d4e016934aa6a3106436586cf07b54d3e114808b05414d3616e9342a69717dc21e485b8bee195c2158229010600b4150885b087922ae47f88aaa69318340218238a68f182c37a482791fe209a9a2c03b04650ea61d486eaa68700ec11d53418f5a1bda99fc8ad1053224c414533d808608da99dc2230fa23dce2d885c89ecf3d9c7b985151e914a263159288a673052c0df533781c6135299ac693062a034c17749219292252c490533381c2045a998c6930ce61ada997c7ed08494be604192f8a55717d4955532d82362082995d3150fea1f92989c22526251cfe39f87510fc921c6045829e8237250c43841158236080408a5329807e08e2993c0e302254c9601480251f814c8e3008236a64310d402c80ed08a94c7e010928f067e0e0a98ec03b046d13de27b8cc4a6374a44010819b04214c664aa8864a62f080c10781129073252c41c53158eda1dac2f5531381c20462988c6630d414c3e0f98106a61b06542be530b8d260c3c35c52b181da4ac2984c039256a0082983c76903320f120f3c6d9026e0d1a0f2c1e503fa079a97ac5d525ea19ea982c3570a5a047c0a9476183aa05523aec7610fa61d72981c1ad02a94c060c492ff91b6255441552fd88ea462a97dc7850cf54be601280fb01594b6e30692daa5ef175497ac9111286240a979c6a70ced4bc60788074a5df195433b52ed8cae0b1c33b52eb8f0e1732974c03500e94b9e06581c7039a0842972c3d104214b8e4538915926a2452970c1d3021e032a96bc7870dd9216e96b885aa5b74b6c8c552df8e3e05cc1c152dd8bb60f2c1a452db8c02468c96cc46d235d22ce45992d79286228a96ac015001e01d2969c5f9005e14b421e52d18dae1dec1a452cf8a3204840a952cd8e3e05cc2a84819821225244a58818904b247441252cb9166250c40752c98e6e1d0c3f252c7831a4b1639992c39066240449f52c1840207fc18087df07094afe0b2870706e21ccc4408955126d4af63b7858a82bf180411a415982be00440ac407b8122032a03cc07b001a01e233ec73d0e9e1f921bcc62105120de433cc05b04c5173633e85cd0cf14aee95a8154a573195433d52b78bd61a8436587e4a56b04a40938210a55b0b0495652b390e2250c49652b18d3e135217fc41d05fd1eee34f84d88f731ee43e887baa5374a6c42d52a98f9e1ae44a988af92aa247a3fec943116500163fe88ae80070014001835525514abe4a1885aa55b00140008657053d4aae3c3867a921b032c468c01b02a9200e40188d08fff1ffc48652a987721b0419c4875900621d2953c60d04754a9645b8935119d4a8e24592a1900e218294fc67b253b22cc94dc94312214a663f586b890a3251442848bb8c021834303921c85f7107417d4807900e22ea94bc851128a2172427c943109d4a56219843e90bf24d442f5293825a057240dc92710354a460b6817100414a3e0b7816b00414a360d0858aa517034c1888108a513017c131528789221352942c12b068d1bf6037807100411bde37e85db0ded2c7e1ce838b07362c7a862c2cd057e4312941c6af0d5a46d2940c12b229f1b3c1a35145a29e4a048a2835523514a061ad834d22d5453e8a7917906a2475a93fc201040e078a93ec45b08ea11c47aa527b8bc20cf41325279862649de1928a7ca4eb49d435686a521fd49d688086af23c149ce1cd839d132149c602b805b042149be1898325150949b601c815ca4d7142428d904ea4d30b3c16582c51f15) (ReplayFast.packedGroup 6 0x1fac11280c7022e033407080e3188e323c349831328464fc4336889d112e224c461883f125e13149e8942b890612daa14c011068d509e2ed8346a84b0c44069842727de041a1a0c77503460d041f054238d260c4ca0c542185460bfaa0cd3f127ba1ada9ffcca328324ffaa0fc8e9106d507624881ab0b195066a0c8ca2a837126c25a5419844a505c0638416908321044a85417822e038c26d8c8ea82b08940718118a82706643b483c6a82306642be540f81c24d72a06c05304c14c3e98781c0a817188413053fba7de109a9edc5af0b913dce1118f72a7a316442d18c9f192a06543b2857b037e14643c8530ba7b6061a77fc60704691f9e034810889033bfc3f38ca3179e0f8c3fb8ca706424f4411185b127f618e42e2855726162a5410f8069084e226444e889b11622074492848102161ad421d80a1281319b425d530b864218e4985892b9256501e44f93cd043a2c52985c6b50d724c2c3398691188e302464780ed26b94fee9e882231946136c27093fa8227081c08953d199462f3c77f83210fee329c3ea87e707c62e0420b841504324fc444e881d280e502454a806927a150265c08bcf06424fc444d8925044a031c31c86b926161a446238c8f01da045aa03d3ff17022f3c19093f1113a224c26d8c8f266e120c2488c9f280b06542cb94038eca15f2a00c893129d4ffe2708a94a7cb329c3f58c09082619cc3bd86b70b1a1a449f253fd89224ac29fdca95191e4fe607193f7818a045a9fac21b16294fce0d5877b0b191f060a181be8d770f1c14b82fe8d6b1aec3e086b4a7e308649e6c7f3084d3bfe9e68eff27ab16d49ea53ef903a22729f6c0e105fd4fae01a8238a7d3035426253e7924a1ae29f2c491191d4f8e34580c709754f863488443098d4f7644f892a9dff2e0477f859127ba2a5403c8bcf063e2c540329349278e3a640528c0905be12ea9eec591278308942e44eff97022c549ee8079152a2f3c03593cd0b5e4f0477f53dd844a2f3c03593cd07c60e8c9ee85c8a7bf00d49c153dd842a169464a8c9f0286159c0ca818f037e4f6e41c882ca7b307dc0c353d7906622729eac2230b914f369e682231ee64f329e9c4e70af54f464508109188e033406a82a305fe1a7c647481f903e04229e6c3b527994f3e45f8816a79b2f3c58a806b1702085465383e307464cbc44c8859279a09fc7779349006a439403b845b00aa439a9e6c32119454f2e34f82fea7931a5417853c785ba4d129e2c109103e1ae241ec81b10794f0e01a8076a7832f3c1918ca2a77f200c454539d8eca15ea9cbc0c503bd218e431884ca71700fc9c1c60104714d9e0b38188a6bf013c02882108c8b17ec322534b83f62422998c1070d6e207e40f892aa63f1d94480530d81aa0422982c03504654bee28a8fe4a5f33e6c89d82c721514b9e09b86d906914b8600692c1802e057295fc7910bea1e4a951c03925cd4a2e114938a9f3b4d7c1304f9588364c7a4aec41d26cd256e1638f9c92b34e949cb495785923e524aac7eb2661252e1cb92be929317d497d49458b6e4e724a1c08b254524ee20e9382926b10ac9a548718cb221c2493c2c725f124062db930c91ff080c96048f180624b8219ac02f260908ae1158334853b08a414e42a184520a8214fc229053d123e217848e9143087c945424d844e0932124c2270491092e113824a848f089c123424f844e093a245c42f09150ce61158338887b10ac21e44ef886213ba223c42d088d13ae21884ea89e710c427944ed886213b22bec5b70af913162dd84c48af316dc2bc48479142211a44fc8a1113d20d64508834903f228440f41fb920207ea46cc90111b120fe480883e918724044614893920223c240ec901103920ce48088328017224c00548159126205243cc89310f1201647f8804919323fc464481391fe204a492c9271249219e493886691af24ec46b487f927621fa46fc93b11bd22c649d88b0925f252c4a448eb929623aa46ac94b11a9222e4a5888a90fb252c43e490592aa2412404c955101123a64aa88e891b7255446d48bf92aa22fa444c955111122064aa8880923b247449748fb923a23ea473c91d11cd224648e889091f324d447c48b7926a22da437c93510dd204649a881091cb251447248c7928a231a436c94510d9240e4a189028ff7250c3fd48cb9286232a3e7c95d0f9d254e4ab87ce9213256c3e7490792b21f3a482c9530f9d175648285d49207240c2ea484d92121752425c9070ba907ee42581fa909321240fd4847909a07ea421c84703f5202642181fa801720240054805900a002a400c80100151fee3fd800a8aff16dc2bf457b8b6e15ea29dc5b90a7514fe2dc853e8a7316e429c453d8b7214f2261c5bb0985131e2dd84c6891310bc244448d885e1232243c42f090d13c621884f0a4d7148c935539988324e6221fc433087d4dfe20c937ea6e703149b9538988724e229a7c659269d4b4e21592d2a77b17fc94a42fd883a0bf2181c41d0605126e21b849a8703106c1c0438588360e121c3c41b070d13f621c84fc87c310641f043db88320f6a1ecc41907b1141621c850489ff10e427f4453886a114a1bfc41b06fd0e0e20d838288ab10d422a4451886a1142226c4350899113e21a844e8a0710e428153a9886a4ea29c6c60727194eee3059328a5bf106c96f53b9818a)) (q (ReplayFast.packedGroup 6 0x1b3c37c464d832a165499c464b8c96175c326530f842e207441f930ea9830a8c1ef54bf81d2096c18040f58326085c07a81bb01e603e4a5ec843105e061207ac83b106e20bc40480f5030952b6a5681a5068552ee023824ca92f1a7ca4b54b980ce0632a56c1e7295a0d12a5bc669056d52d60a08215037d52ce3b28792a96306344198884a95f222c41654ad8dae162aa55c03300e952a60b5837ea94f4d7c03a54a5819210249b654a386564c1aa50c32b0789527e0958342a93b05cc2a95465917e236ca3284c6a9374e9c1805499887210dc2c4549781da0c02a4ac70d06dd524e958936b179d126624c81a90b194b0601992c100e95236248948ca9231b940a5905ea91f1b942b3905aa79f4f3c084548d8fa21f542c6820709a920f6084883d037d522e3e987d519454fa643f8366a7a321043c853cb8072032a9bdc2a505fd329e103858c991f094417e82fb0fbe323a308c4c7098a1844a26848c994709441808c8f84160e12642c62b00be114a604c2a3179f03b49e54b81815a2a5640a88ac84ff18e413f4481900a2182083cca3190a2a5424081070636302411293e893b71f743db448199462f3c2408a94925703149934481a7a2323c0718b810442329c2e487d509ae1f5c24089db018a4c9c0f2805512564dea9e8c4db020d329e2d88b80993f00cc9af8020988f477480d852d237d2e065c08c4727a208942e487f7194e0ff465187d5090243f40838597193e136c6478491266d311e9e8943f188d52261038118a90320bc44c8428a8d719ac26a4c47970208646238ca6a7a32a54642cbcf1945311ea128897125e227441f88930fda0ff49e84bcf89c2041e0838bcf190a311c0619480988f32145e7810704424ccc623831319454ede0d085a703c532160838bcf044212044ed8ddb21ee4edc60483fb07ce329c642819f0ee20f749b7946b016a02f49ba82b501c20464108935f025e0082a35c771033e0f74110811503ba50e6019942d8256056a9dbc107179e1204061935d24ff16c493f4bcfa76e520408380c7020e4edc08a942d17021a2c651832128722f3ca35828d234d521e2ec85e50df152163058234a907176415a547982b23fa2a16d42d194d51b6154946ca85b2e04a3c942d2903302418d8ca2a8ff18049a1547d806a51ee303823aa85b0ff4083942d194550e64ed8321062650e45e7547997020ff424090f6a8ef12bc2e4547589ce15e29fac4270382121641f889c820f041c2428a94a6eb17649a144859812120418c90f707f22e041fd86bb194d041e54a8107090a032435d8223090243dc65383eb190a4cc62d8936c820f2a540838485864a328a083cb8105762a549fa848121ee0ff41f48ca7190a51d40509375188e0a8c852936f040e06ac0d382ff193e1a3c34c869f1946126c64787f322360354242934f020e4cc4957881d122224a433d85ef0d714dd654a8b81090243dc1fe8ca707d23214a3a80a126ea328aa3ac48121ee2e047cc81b31fd200fc0ae81a302564dfaa39c6070d1951c6300828f265151be3ed9420a8db0cec010546b8626311c18d8c09090219b435382e505460a341488c8507d245fa0cdc19b033a1bf2a03c193280d51a60cd819d0041501e1f89406a8cf05940c654658f9614f2a31c63900d24f12a30c7d30fb21edaa2fc815123551763fb87710f6d516e14293baa8b31c5c3f254578d2a1312a2ac6d30fc9514e34a82eea8a300fc7df544f807e08eaa26c8071095512e01680b0a893015403a54478d921be2a12c3fd0fda109a9bac481064a1fcc10b80d30d265094a23933107f20fa41fe8817103620743368c09190a329c98c889b12521dc43fb933526ea10a435c87b3052e09c49a88bcf045e1be2a23c0d30622041aa22c7db07bd505e0c994078ece0f1a9f2c66105654f663049294a7ab1fb464ac4270f2625564978896918b224c2bd4481a7b2088c6518481118a2a54062941692574cdc0719327092a4ad437e48c5890213846514481a7b2120435dc7f727a912069ec85b10446328c65386bb152a03149e087d12666311c18993d904464ccc6238ca307c61204604892b12a9120665183e30902501c4624481a7b2088c651848113b60454a1e8117224201bc066820701c20374071802103be311c647812d0d26162c88e84c50aea327a35dcca3064a4fd46518ca70fd64f642d883e30d760aec3398413279a067c44b889b125e249435b93e50f8e327c3c9859319292c5603381088d77328c9ec83e31812102464293cd113a225440e8889162a4f642d882230b921f54653876707c6019c4508109188e03340f986baa87350e462349138ffe244aa0cc7f32831510e17d83010d320adaa20d3352632205a9dbcb81162a05649db8fe8a7d3031ca0b53d9a7b24fa4a1fc7f7044a4f6aa1ec071017e0452a1cc0e1045a50e2a1dc42527ae0632a1cc38918fa094417d8301054a1f7ca1bd28f070950d606d84c6a7b3328c9f483e3152a1fdc2d784e117020c949f8889d103a22644178219170244842e18557162a019c0858109036a4f62a19c77b0b1d50c60a18188a83b110c38693ff82d214f29f4cca3082e329c3f593ff17020f8c20a8219285a2a5419293f1113a225c44988c3107e24bc9e891210b2e327c3bd81ab283a163464784830d224fa2a17c0d5098e11a435c542d8432) (q (ReplayFast.packedGroup 6 0x104430581db0f6105de6cb8da71b5635eca8a820f0406355c166882302ee366c146828f1a4604446d480f90d4e29cc20783bc9047355c6cb8da71b56545420e882301f2348c1488da90d4e256e1888c449047369c4108d9b1b2e36aca8a841b10460a446d486a718f625461c98b129047369c4108d9b1af6083c1018d23022205f451748219aae365c6d59515041e080c146828f1a4604446d480f90d4e2a4a1decd571b2e369c6d58d7b2a2a083c10181771b360a341478d23022236a407c86a7149e050451e414d87c601f46d38dab1af6545420c8415082606b415d822d045e0b4416e8d951b2e355c32b814d1b46205448d81771b360a3c6d482eb8bde4bca0bbc41908360d3c1ae9550829b355c03e82030412077c0d6807d1b4e36ac32b8d971af6549420c841d104205340a982eb02ee30f4188895a85d7365c20e8b8882ef08742c88d971af6342c20d841d0ece1fb44118dad0f221bec4a789510d9e227c6cc932f077a0e4c0bb8c3b05d607ea411cd7b0a5a5512410c0831042208c9578811053e0c440544da78832369caaa82df082555566d395411aae35ec20c8203041236740ee81b32a62554e20c841b2aa5369e6bd8419083654cc6ce8da72aa70d7c1a995519b5a3664aa6c6cf0689369e6d39533aa821064101820905be1ebca994da7aa8235ec1018209083a36746d381dd16da365c1898b7eaa83181c17093429b4f10640d983e907f2355c1708bfe80fb106420d841d293e00fc6cc807d1b5a369c6d586070476550416f8d951b3a365c1aa83b9187a0c4c6414da79b4e01f46d6841b0832527c6cc87dd0fae19b4aa68d9d0f660d543c38b832a9f0fa4643554d80fa19b46d384190fba1f5c20a954b8b5e1ec26d3c07d08361064a4f8d99007e1f743eb841d1b4e08ec2ec8607056636ac6ca954303b21ec42094da780fa36b420d8419293e3664a8a820f04061074aa08d951b4e36ac16f82e11b3a365c1aa83b9187a107c1888d9b15160a340884da788361064a4f8d9900fa55046ca9515045e0aec0d68dad0cae550c9a681d91aae369c041894928be02c2aa1c66d1b5a1f7420c87d71b3a1ecc1aa87870772321aaa0cdad0fba1f5c20e82d505a2365c6d587b31b3a0d543c38b8998920c4c652407d883200fc20e860b04760aec5c48159035a550c6ca82d31aae02c403e80852a81550e0d682bb1b4603246ab4da3810602c25c4c03f0c1608ec15d841b0832527c6cc82030412203c95795431b3a2e246d582d505c236546cb8d5707724d3c14d8da30946369c0f181b916f60c4c1fb868b17512e26aa188151236203c9578d9d007e182c11d82bb08361064a4f8d991712355c1698d971b2a0ee432b829d2a96369c3c583130b99552e0eb81589713367401f860b04760aec20d8419293e36645c48da72a8e36540ac85b5007e182c20c841d0df6179415c95498036056aaa3c3b90cae4d8a5c4c0a10cda1f7420c87d70406082420d859103721e2c0f187b717122e441958b82aa8700fc305823b05a2365440792af05764d346ab808305be36ac32b829f102a246caa186770bee551694a8d9eaa870c4c6cb55419b4619ac15c53d980824f62a9fc41b2a7b1d341d9553b8bfa1be2a9cc1d724d954de3d486f6aa6b1a9c6228311152554ce0ef8410aa632dec1f58b82aa5f024415843338666240aa95c5412701547e2a0951d8c3e114aa8dc12d02b5545e3bf81ad08295456a8d841b083a5454a8b55199b3a0ee46ca5517aa1e36649a48d9f2a32546c20d8dad2a3a35eca92802f0a5a547c360833710ee046c413892d02a21bac1d39516aa3f543c1ab8d98aa3b36b420c841b293e00fca8f8d9904720d443008d9b076354741d85519aa3236b42fc952aaa5b010494a5519aa36106c20e9515aa322f1ca8a8c3aaa574d246cf551b88360ebca8d55298c1210faa93c6c10dd5549620c841b023a047c1a18d98aa37546ca918d9aa7131b349c4552387220e4c56f552188360ebaa8fcdad083600fc11c86011b52547408383b10e4a366aa8ec7d708361f841d78758aa37106ca878d992a3236b41a89516aa33543c6cc841b277635ec1a79517875e366aa8ac30b1b2d544e01a95118c1608e2a87c41908360d141a185db2a1b004411c425d88361074029825caa170fdc99755098ece2412a83c881112954162f0845109f313e42aa54558dae51529bdc021274e4deaa81c2ff06020a9c12a85eaaa031a4c27083150d71515e06d9456a9ff025c04684b4a9fb031411081e2a9f706ac3bd858aa9f31fe43ad54f781ba037c01054f58ff253aa9edc7f727b54fbe9f78428a9e7064ca78c767078953be2d787f70d16102c3db54ed8e3a0e1aa75c2230b8d53a6386816906e1505e2028299282d539e88c845d221d33ee2a98cfaa613024498454e5872e059438383708e4f53948da872724cd539639187292371538e0b98554a9c31c143974135826a04c410854df806e01daa6ec03302ad536e007801500ed32f63b387651979536610e83f70fda0e6c21254d78832067c10854d58b4e1722a69c19f07bd2ab655684dd09c2336a556cac309b62ab2a68c06728cd533e1288302a8d70ad434b946aa99b1a7c07684d6a92b05a4a4a54cb87ce0a64a0941cf839e4ad2a64c88b112d531e04894c58cc20ad2a08c7692821530e2da87b6a673) (ReplayFast.packedGroup 6 0x35f49a6828f0f66360c6bf8d8f0f0e0ba43538c6e9ccf106420d8343068a176c2f2841d00360ae408e950f1ac219b46b38e451b2a01f43ee87d71cce358c6db934d0f66385c7488dd09cd71e1c1748c489ccf19b403e87dd0fae1074733934d0f6639ac6ef8e1d1b863a46174835f0f0e3122733ce671abd39ae33687dd0fae1ecc6bb8e01051a0a3c728cd2d08ea38826bbc52d005e10641af87871a66321c49883e92a6935867288d611aee39ac7488e12a5af0b4c6914e918832106c1a285db269a388c20f8de89cd7543c146828f1a9611d47444d61929255046b08d5f2a1e399e146828f1a3611d46b94d618832358416f9533082535866b0841f1ab5395645492d29c8b39142fc85f51ca3358caa08e3c9c8b106420d8aab0bee55346bc95411d21375632b86769b7f10f497186769b7b1af41a24dbb8832104c06184149adb22ac9694d678832106caa64d3b808e05f40364d338a321afc96b4aab8652555a4a4c4190836527a457c5150dd5097e39286ea84bb195c4a4407d915e01f46b68aab04be35cc12e80251a8d097e03e825d1ada2aac03e8dad04be00946b3425f9556346c699820f0406044469386a71a76097a555cd6d115e01f46d68dbb155600a4aae4aab9b7634cc6de88af041e080c08c8aab1bc936ee12e807c9a6735b403e825d1b7636fc6998d6b9ad600a40128d629ad734bc0168d1a9a6701f412e88af1b5a127c98b8d6b1a8e34cc68d4d6b915e01f46d680251ad536fe6bb80251a9536ee457807d1b5a36ec2568e6b1d12118472a4dbb80fa09744578dbb005200bc6a58d1f05c2181ca9295749b7701f412e88af1b5a39126b6c8af00fa561412f8d6d1b7637546df956f1c7136fe03e825d115e083c10184ad1cd604647448d4b0d5e03fc6df4dd59ba212b46f44dbb915e01f46d68dd504ba36ec6f24dd59ada561403e820f0406097408c8dd49c8b55c471c4dd580fa09746de8aab915e38e455584a11cb936f601d807d182a55ba555c7e300fa36b4107848309b222bc7288d471cce1ab425f80ff155535b612f9585115e01f410782031ada09740888dbd1a8e37947448d7301f236fc3568e669a7701f412e8dbf01f203f469d4dbf8502106c54d95592aee2a4c1c58dee9b7b01f4685956e9b7737542348d269adb56146b688af00fa36b43f1820f04060974ab98daf022236dc6e38d251b76356407c849f09ae36fc9d58dbc9adb5614457807d1b5a09746b68e391ca2351c6f28d73093e546415f80831cce3974aaa84bf0cb2203c3fe848a9adb01f412e820f040604446d68d6d093e359c699846908f639126b3cd1b08d2359a6b6d56f00f935ae6ad8d6d01fe35aa699c20f0fc6135c6998d271a7634dc35780fd097e2aaaac3c8611026368a12fc07d083a106c12f558580fa0974457807d1b5a5574457807d1b5a11d422e8e50915f01f420d841d050a22baac1c6cd26f956061c98a6aaaff106c20e8ae92afb0e4c5f7557b8e92190aabcc083010a36dcaa98e2a90c71964431934eaaef106420d8a9315420cac54d556f9b5a389c12e956eaaeb097469595750c1608ec12e8d271b5234941078203083a00fc01d8d1f1a360444aac82bf1a520d3c534831117d955d612e8d2b0fae106c3f0875918f936a620c841b083a0acc6d482b0aae70b5441055719c4e55be2348d2e84bb0a0c12e556d86222eaaab5c1d902ad55a69618188aacf0e4465655658c061ea43795563923a1baaa91c58109f92f1ea918bc6aac31c94083555f8bca1bd2aaecd4708b634caaadc00d002e056a1d8c41b0761556620c841b083a0d141a185e1002e0992aabc41908363904aa68df2aaab020c056555388321074aa8c66b013a0ae2aa2c8e11211550e32b8902aa6b209c0a9552f8cb2122aa92c2812651546607c80fb1bb554562dd80db03f54ef61ca8a309ad71f8c10784d71ae6359c6b58d5b275712fc3578aaa9b5b106c20e8dab8c56017c1324da98bbe00541324da78a82367e02a84529b3b022c32c848c9b3702140584d99915610f26cbc6cd0de5365620c841b1af704dc36c834a9aaf01049de4d2388321074a974d0b80863056306929492a3010c94a482387263052410c419083a4f921dec395072605321d4c3a902a105360a893ab0dd501f6a8a807d00460ef4117814d1aae00b4aa2414d877a0aec6cb814d00fa0004a8a84190836550416982dd1b5636546ce86572aa635eca4f8d99069a0ee46cd82a1051e4abc6d4891105d50ef603e80230832106c20e823b0bb2176c30586070c1a0acc1a28dab1b3e36546cc802d005e550c6ab8d7b02ef0754208414d80fa008ca8a814d0522348c01493bd1b3d053620e8da9029a05dca9a8daa82ef01f401195150c0e550411d8d5705be00946ce8d23083e0a346cd414d80fa008ca8a820f0406053430395410476044416f828d077a36720a6c41b083205dca4f8d991b5210746d586a7190631141828c07029a208416982dd2a31053620d814d18f505de6d4807d2a2a106c6bd8da7004e36ac69186a718f60a340a6c9511b3501f620c807d1af6369c6d5814d1b3a554c6cb88230596342c6d481770d4e301c64180c307d22dfa685cd97029a3674a8a828f077b107c6cd41779b2e01f46bd814d1b3a554c6d38dab083a54d46d4414d80fa369c0a681770fba10643eb82dd269a)))) (q (q (ReplayFast.packedGroup 6 0x2ed45dc8bb10d4e0fac8ea5097986e1e1c84b566d8fb61f54b35c60b0f6559a62ed85d706e6556400b834aac93592416582bd21a559268ea82c1218150be270942e909b10c44264863885e218aa81d3652a054a2e163928a9f2b17a47ca425f8be2097a2cfc50f0b3d4b8e04192e29a7709bc69d55918abe5642413c5f5104d534610d94d0a8471fcca1154918b325242b1ac61b2c9158c6b1a9630acc700b421e52b98bee4ae2aa3c2c52a8d4f8626d93e0acbf0b1cb31563d8516597a0b7c16f2c79586e1fc961a89f31c5c27c54f387e253caa77c77129dd535611194d4a84b0864a1253b784464eda9a9c42b26a521c61148870acab00d4b2a54c785b6531ab33c1fd040e045ab32c60d2699598e0418657053d55ae01f956aacc300cc0ad549d8e3e5272b2fc5fd0e924e6ab2ec61b0c3a1f92b2dc70706dd59663008294acaf024404682feacab0a44991565384461712b26c7732c99594602e844e9eab3d54237846323d53d567aa84571e8d593e10281ff03bd59360d084f50b56162aa82c01702da5412b25c6630935592632d85fb0bd5591e1498078ac8b188c22856438fc61f7c0b885532c830164108563d84ae0e12b1dc15b03bd4176293852d20b958ceb1d963d2c6a11a4b19563dac7658c47a184611e9558eeb1d963cac7f0a3403c563bac6a58ecb19563dac623d02b1dd63508f6479ab19d633240158d62379634ac7358e422d8457249958e691b846d245558de309824aac6b11d422e9228ac6711ec23191eeac6358c47b0845b1ea158c623684571ead4f7e14893de87634eec9948601076158bea2a8348ac5b038c108562b843a0622b14c4350c564c524c6c98d0bd5399e10c821f043a289a2cfc5751cce167cb13c8f9119d58961958364a85f1a4406a889d113620744618925285e0422b11c6970bd558862d184912c3f52342e481fd04021634b0ec7db09a9586e18d93f0ac33035426f8691098d585e04882b6ac2b1f543ed87b0ac271fd43ab5611844a045a495c2211255583e3608336ac1b0c8c084560b8d9e1bd2b04c60b050208e2b03c28d00ed35863058d60aac30d74ab056058a321baab01c759020d58061419512abff005c1a355a3806a568a9c3c287270d57f604882b4abf707640ac5543845217bcaa155f98d4e0ee41748c50abef03240ac54278256509ca2755f5873657ce0c495f1a7ae1092426c1250d8e2132971c2c3037202c212ec42b0a4e09749719352abdf1b8c67855ed85d221baaf5c6bf0dd557a645688152aa94bce32b92f2907b085c41e55e78c26011c139824aabcb1b1c1b583369b87198415b44e98d9e370a222c4e9088a1feaaf1c0412bc3181494a55df8cc21a32733c5751ccd57760958348abb70b54a2855d9851a4faaaebc60b2bab00d411d55d3858e368c54a8934aba31cac49c8906ab9f16d40f04801900222dc69955cd85ba56f2ae5c2df04750976163825caa6b54d44564f9d802a3e72ae4ccf10626318aae3c2e528a1571604e866b09354cfe01581210862145c99f9352ab87005406555ad864a56b2ae0c9550f1d56feacc954103bd56f63059342ab77003c11d55b9802a126aadbc3cb082156d61c383b2ab6701040ad545381b6514aad8c38506894cfe99f814eab5f204440555ad8fe61a4410f84df2b574f9c21455a990222002ad3c7f308454f9e9f3889aab4b25543c855a380a601daad0c6072651567e095935aab3b181c9f5559b85be3bfaaccc2df2b2f181ca27559580aa113aac9c7f70b6653aaac8c70502ce1fc41d38429113220bc46f8939031a14f42348732ab1f1dec0d583de992b1fb43b28c94ab1b19546dfc5f71b7d562e1f28357260d1b1636287670671044e0fe8112ab131fe49e05585876e0adaabbc04d049555d63aa8648aae31784131556f810a02b2aaec1a10b1d34ce04286550915209e1af8d33036624c441392cea6c7195c1639362aab30dcc131555786e60d1aa9ac82902a1538e38f94e2a53f021432a929f091521be125832710de214aa99c36b1abd54661748de0aa1f1fc421293f598fe1cba9d5d42510122252996c74d26814bd610c93f49d230b5c6914e6b86d6384a733c1250d8e13c2722d5151211370e3d48d998c061bea6bccd231b6d35de00483389adb195c33d4d618e9a1be26acc74d0ded31fe44f8940848301f411387dd0fae106c20e86dd0f0e1ecc62492f5048231fa426c33910f221326a9c7f108512de60a98825115210f2043cd991261012e11380870096002a555c419083631cc1f48b7893bb047c0178151265a0cda2e8c5d1066d1ba66b689190cf50ef620c841b1ace0d14a8785db077a2aac6bc934d1c4a37b420f8e15051a0a3c6a784751d190ef620c841b06860d142ed85e5083a006c15c86bd023a35846b389491c8a01f47338d530dd24d346b18d591ab60ba41de46e99292359c6b0841b08320d142ed85e5083a0d0c00d82b91cce354c35e811d0cda39146ca87dd0fae1ecc3748db71b8635dc6da46e986ba01f432b86e90f0e385c1de82e91b9d0ef6296802f06ba106c20e83bd18751ba603e8227083610746248c7f13ba09041ca8903125a1ba26a9c66d00fa1f743eb841d1aa635f49a687b31b0635fc1ad8e6a9ccf106420d8343068a176c2f2841d00360ae4a878d610cda359c4a4807d0fba1f5c7338d531b02) (q (ReplayFast.packedGroup 6 0xe8457b41558c0222ec8da860b0fbe1f543ac92670bba2eb41188bb924960d441ae916f20c204aca7b876102aa088408b524b820e0e9c5754bb98c02182c8da87df0faa1d64b5c839d14e92eb68da8233007e00d48308f7506ba09d45d648bb8c022ee41468f75249622eaadac5d90fbe56d2925c46f24955ae61928a68ad6f0c945374bb98c02182c93385d72ce608cc9a29061001a00d47ea8f7501f25ad45dc566f8bae1f6cb37955907c12ee65298a6904d60d5c84e955922dd2ec65dc8bb10c1618043ef87d50eb230d4603839d1d8246e2b5ac2252d4f5a9cb59c20b022147c607186a0a11311a423a91f097632ee45d89088ab6b03848aa81192c2e0f2c0ff95b4ad2b16946184bb18bae182c5d8828d1ef350542ec85d726261a82760c6e3184d2ec66039673176a08cc1368279001a00d47bc8edb17623b02844c60d14e60c7c5da828d211203fc2368f4c9773180430587d50fbe1abc5dc87592d2a18d457c839b234d5ac61948360ad5f464423a8f2894eb0c9453a4c2b980630ac3708c28921b075448656ad8036032ab45d15501c204441d981ff044256dc1c356858826105c05a81d329ae4a3c1d9567f9d8211d481753578bb617643f187db0826105c0cf81d32c5a02d415a968507c1427e189832514cd2ee684f8bb8a2d3031420b509f8d5e422253bc32514ed2ee69a28233006a2ee2789c27926ad2ee6b3e831306422eac070966c97630d5caac8f1286eb2ec41ba916917720b2c3ea87df0c1618043ac917f213e5a8a5dccbb106ea45a45dc514784a20e125dcc7d50fb61f7c30586010f661d645dc8c37186a5ab4305967e9773182c30085dd0fb65a2cb578bb9083e0c4c1928c0b2d0646dc5fd8a7707ea0d7c1aa8b6b2022451ca69812b05ee0ab437e9658ad5f182c300968b2d5b1e1c20f91b6a2d3182c8b456ab82922d82b53c5d90bae1f8c08981112c5a038435040b38e0e1cca057c0b3000202bab52c05526f12ee61908bb8acfb0c941908a52a2d31f6c3ea87b30c1a18048b4828d2cfa0b2c8e08f3b2d2711bc8e9509f8596427ab3ec7db0faa1ecc8b4828d2d2659f4b53878718160c4c19283f52d4a29dc5b580e12d5308840628110ad4f1804356924cad2718048f1968b186e59d4613568b8c02427ab36c225022145a63009169059a0b2c9a28fbca2d359cc300860d2d1645a4190966cad17478c8e0901d0a5a309c84fc6ad23a5407e84f826b1eed0dd65d8901f0c160dd4300841f23690dd65d8901f06ea5a4a491c9391245455607082fa86eb1f6c3ea87b30c02499c8aa8601051a0a042ed87e30fb659f4b418313064a5a94b5382f92d16302c53b83f506be0d545b5906122de067c110928506ea0842b45c3f707fa29a4b4580c516b15a9e1ef820705f55a965f683f717f55a4e5d8901f2d260b2430093451fa95a4e5d89693203d5a7649286b0ad271f6c3ea87b30c0259cc933906106be301c1909168a03f18048f04bb18c16407c5d896930c5e1f7c3ea87590d4e5a74b51d6a3073a0e6c5a156a3820e5a861d38b12ad3b1834b4e569f97ce0e9c572569d859645d42369178ad27182cb49569b86222fdab49c6a70faa18bc3ed87df0f661d6461b8c352cfa1a9cb3fcc0723cb1b841ce9182a03f182cb498bb10faa1f6c3d9901f22ab0c6cb3f501f8c5e1f7c3ea87590bba176c3ed91e523021c9413b96990462041c1a8835d22aa407c09595dd068e05bc01081a707be0ab418d830518d95a6618d8be6ad272ec431787df0faa182c3ac87db0f665a4cb3e969507ee18d461c569785ee1a82b4ac635020d5a0eb418c1b87ee0f9460d5693a3ca46043929691820e0e6c57c568f86262d5ab46c6e50dc630e2b45c0e102220ff41108b58ad0b04bc1a3568398160fac5ff567984420772b34c45b1f7145a65dc83f717592ec65d891692cd218341469683059659e2b41c28d0c1a1abcb3e967988da11ec79656698d5e59a2b3bc05508a159d63728c06acd31f6c3ea860d0c160a343d996792cfe59f28b4cbb12cea1abc3ed87d50c161eccb4182cb176a45a461b826d04f259a4b3b5683ad0a0b343069345260a5a0ab42c6af176a09e49a29305022a3a7407e8a72aceb1abc3ed87d50c161eccb42967f0fb61f5430587b3176a45a413682792cd259d2b44c6c12d0f047c19c56698bb617643ed966f2cd20f7c1b98133068d5a16306846d23855a0e7db84751d395a0623a8ea4acff0fec1f98ca4acfb1f6c3ea860b0f6659b2b3dc4751f6d59e68e184751e7959be2ec85d72cdd59de3c393051db959d69828edaace700fc119567188ea3f0aaffc2210221425e08f960e9fa30dccaff955897632ec47e8909705964222b36cc37249f0fdc60350979fa259b484486a7186e1e1c306860b051a425690284751ec94226306828d240611d47b14fd18c1a0a348de84751e652ec69a28bb121120b2c1648fd0a1133eec16691d497632ec43ed87d5249e09b484a90890d4e182c3d99096a49f2ed435391d50c16493c1198bad007e0d7c8244bb18bb2175c5d896492cdf0bdc130966b802a0ad25d8c5d90bae1f6c3ea966f2cd259ac5d8566faab2003411956698fb60f6c1ee82f721a7026415a4bb18bb259a45d8966f21a60bdc15950d3a1a61a9c8b4cc3707d63062869d16921a60ee41908c18acdf09e49828f329763) (ReplayFast.packedGroup 6 0x2776296836b0d822772941ca7102aa5b243009282980b0c6c60256c586365b2cb2152838fbe1f5430587590c1a59642ec831b25060944afe96432d8a5b2e182839d18d94a0e3ef87d50eb2176463e92832bfa5b12941c7df0faa1d6463e82f72d89469e94191a70d4e4692765d6cb1e4e09b476556cb84f209ac84356c9a78e0dd2b63c55f0aca2cbab4cc3172d315b16b5782c121763b8423a90b4ad5f5abc8da4a71ad7e29c28f8d1f1022d50ee10e943a9823023c60856c386322b0ab60d2d50062304496a87e3006223c4a5355c38636570ab5fc28d26095af62d487b0ad2b0c6cb4a56bb83560f82b4ac317060a2f0a130c05f04c14b1638392c529a12ff60728bfcad170874b42c42518fe1ccaaf7c6e12bdd3e0e1668f8294d7088c2df8a6aa4fb3db493e8f468427081c10982faa92b3d6c7bb845b1e9d0c1e549830718893de602e854708a529c6a4a837502aa3de4300860d2b8630141408a712c654b7618c8a9294e31a7c300860b0bae1f6c3ea87df14e211440ff82010446005c17d841725ba1ec41c385bf0eae0ecab37c3e10f62076c2085643860a3112602c319060a2a0a538ca71175a3012ae1c319062e2982adac82f110624e4ada4c058d3e1f8c22a9321002a3012adad65b03120d5c39753018d4e480a824d301209153863ed87d52a9529c634f8a70975b1a7c3f185472c8a00540748baca92b0c6c0aa505da05a417483153018d5e1ab48305049a0921a9c82352e582921b8c1b352678fd21b84397524b8fd245be383816526953f5e3ea86aa9e930034ae14ec187c21042753d6b907362ec2612c80d10c130460e580ca980b01745d6d44325ca0bea538d645089a0054074964328860f4417d424ba52e092a535d615082d24363a683b491770c4c574487d872a2bb23b0c31317f11aae11285ca84270f4404c944282ab05543b086010c161f543ef8c0704261d6461a839d1d8246da109c15506ea1d84300860b0c1a0f8c10983b505020a341188af7186a0e247a48c0714e61aac07f8ec11eed1aae539831117ee1a7c1f187f1043a109444e881d113224e460386ab1d823f5c07c8f768d5729cc61180d5180e0284760890d02061aac39a42138712301c300860b0c1a22ec1d68c1315ee1f7c3ea875702ca08742ab856f184e30b40a4870d2c5620ac416882f11b621f444c853b06ce542c28884e70a2a30dc61885a52431055610981550d5a1d84300860b14d629c4575839d234929c63568a7107424692538c7df0faa1d64356924b234929ae300860b0fbe1f543ac86ad15f21f7c3ea8759020e0e6c8d243cd8fc60d1c1a283cd025e0842355c17f08e640b2109c37502aa1d845d6828d0d5a18047b0837502aa1d845d6828d05021f7c109872114e21aac1898c1115d11aae53883750c1605543b08bad05020a3411882130e4229ac1c486ab07c60c4c10e8425113a20fc08a83e30bba17642eb87db0faa0284ada86a101c65a143d8859103b63a9c5ab4a7186ea05543b08bad05020a34109872114d61aac5388bb097fb024417d4a718e420e241f187df07660c9410e8425113220bc43f8bfd06c20ca41c3816102e606242b18a7097fb0524b5b4a6b8fbe5ae41898c1117d9084e5d6828d05020e2435586ad0c02182c1f185d90faa1f7c5358bfd184a1d5c1d68c0515da0c4c574869f01c2455457782130822585c11096a684270f8c1e8916f042604628b7c5570fc6109444c88df044a15bc1088af302c245ba612c7df06262fe4608d5b52d1530161c486010c160f8c3ea87df0eae0eb42ab821d084a22644178883181e30140c44c0f82ce05942b78c10980b182c30087df0faa1d5c0a48c0506ae15bc607949518493016300860b24992ff61c487d50fbe041c3ab83ad0626155c5fe8aeb17da059410e869f084a300444c88df0ade30148b7c70d1773110c29e4a6b87121f543ef8a752d721d5c1d68a6b17630c945154a6b8aae019c535821d084a059444c882f14de05240c44bad846600d4008800d268a1f7cb3e83af02265a9c0ff8221082259bc1c392dd22aa2eae189832117551d860aa837507c61a9c5d68bb115ee183430586a70c021f7c3ea8759186a301c3b08bb90d4e1d843ef87f1043a109444c887f12723b048c98f2b06c60a0c194838108e2304c383872e9773018cb2c823d0d4e2bdc3f8821d084a226443f8883127253946098ec106ce0d8c0bf832929c24b7c6164bb18c02182c3ef87d50eb230d431d8bb4975b05543538af702aa1a9c1ba83e30c1a182c3008c07175a0a345d8823105022ee47a4c11507120f8c61a87f1043a109444e883f180e17742ec85d70fb61f5405095b50d42038cb4287b10b22076c5b38ea7828207125dcc38907c61a9c306860b0c02301c5d6828d176230d43f8821d084a2274461881d113221fc3478a7306222fdc34f8c2300ce2ee476080d51d4e3d3c1b3802d01fa0524ac684c4977329cc5fb869f18460354305860d01423b04081846d1e9d2ec61c487d50fbe1d5c1d68c1315ee08740b285570ade2ec46138c2d031a0524386882b105a20bc46d887d113214ec1b3950b0a2a14442738c372d2a3d225d8c1650aae15bc6138c2d08d2052438693010a792eb635388bb976a08cc9a28035063e5ad453941558c02182c1ba87d50fbe2ec445d8759236a055461a8c070ec3))) (q (ReplayFast.packedGroup 6 0xe1c1c48c0729b20fdc1948149113221fc1b2418f8faa063c2ab86ab1762063c2b396b692cf414c284902e831f063cb9287d512ce08944ce85cb0d3a1a7c2b78aef15e2113457984db0d3e2bbc2218981044a03843f187d5278258442d180b726262bd437e84e7026a488a4cec967044a1f544ce85ca985f40a481b845d1d7526764b3943f031e259c3ea899d181f16c49e0499d8d3a1a7c2b7844d133930063f192ba933b105c0ac831d133a059c6078b5f18021fcc60fc39b2be5303e26d8443206526765b18c2f183e0ff426d901892cf2ec43ea8f730faa26742d785c3133a063c0aa869d0d325c944b386ef0d3e29b4607875502b20c747539008981f1f543ef87592d720e241d68c0f064a29143f995f2933b055434e8699031e259c4ce97450e961d2436796b9082e056418e8ffd201a0d3480d574594ee5adcb5c841702b20c7437283f72041267634c81550d1a056418e9048831f0554b92818f133a089407087d52c22172c98980b713025d0eba18570933b1a740aa9725031e190c11280e10faa4f04b1d96110b62172c98980b7018215c4ba1801f133a26d40ab814320915d0e34f87df26ca541437e493d927a2be42b38c28927b15ac49e418f9762063c53a5507aa0e596a49ec56515e1063e2b5818f17611ac60b48bb8831f29d434f8a6d2d6e5ae4b8387ef0c6a1f6c3ea868f0dc6063c3988067128224f444f8925043a5364358842514ee19b41f183f50f6e16cc52255f3843a57caba0c1490dc65c02b9fc25102e64b3436c8386ae63038412883ad11fe5cc2b9ec013047502ce31a80b2ae770e6c083411184a204440b99677070e5cbca71573984a20eb4b6755f382820fd4af9411181c209449a1823b0222003c0ff9443067a0e1ab9bc251075a0a524b3c32512cd5cd62a8854d02e21142b99c439086a1532411c3a710455cc69a18110ae5f10e436c85eaae5b26042f5572b91864f82059c39501655ca62d185c8ae4f168c2c3418f8292063ab92c1550469063e371818eae470c745758af102962b2239ac6cd0df11cc639a87bf0e61259e4b385eaae430cf436d48638dbe1e42179c86305e55c7e37186e117c15c763718c2aadd3154cb74854cae3749148fe845b24495c660a4814316d95c5e0a18765032a5c563c88841908206fab89c16728755c36b868c612e231b94083570f8dc21b7c5e5570d8dc21b7c62056f7927224bc37096f6ae17220c1b75709a34a465422d9186ae0f0e9c1ce8aeaac7358e490f846123e55c1637086df18054ed6a0693b4ae070c1451656e380ce5b8aad4d5a901615c06ab4872eadff0f2c15943c3828205245b8436d910222241b682e9078555b6ab696ff062e0c2c53356ffaada294c1828a54aadb0c7c18c956ca1a3434423a90c8adfb05cc1c356fb82d214eab7ccbfd28855aaeb7c96ab16fd5be60a0814319255aae0a48b9a863b0c74b558b58863b05040a18c0286130c2418e8a78adef1e3c3e2872eadeb3a7c7e784751f81248e35889230e694fde11093f6ade7168c2e156f1863228f2b77c4e70a755bb62b5856719dd5b8e0b396e32dd74bfc0c6509f980a427ab74c16d0a0558eeb0884af278151de11287d501c651dc08b419d80360674b1d56e7ac724812b71c56b02ce5b8ab72d3d72c555b8e22196e18e0a14f2b6fc5a50b194d860fb84c6a4fb4d8493e5695980a427c999d69b14e52eae999969517560c2c5fb41558c0e0552574cae906262bdab6ec31b060a2c0aaf8c21d02820fd4af8818aadb704cc10856d981c6023c049962d1ef2134ab6bc78b0f0e46ca223c619088d5b561748870ada706ac0d18502ada30634961d2c30e5d5b3e0b98384ad8b15bc3af56c1a55e597a7e3c45d1f8d59c675296711fa95ad6b30801700e929c67ea8a711f855a9e54984dd191948d67ba921d08ba48d2abbc6192aed59fe0ff85ca94db138426d8a6cacfb461c78f845d232959be2b5894aa94f08641fe932ea77b23ac44b5333ad2a2eac5da51f182820612830c4a509a53e36a1f8c3683d750fc20b41e98eaa192a0e1c1c303d207120c7c735127e20cc0c5c18f03d6062a538c45b1f8d29ae0f881be8e4f59fc8304723ab8659f45da831f14e50f369d4932105f50dd622880e905f5072e2368fa882ab1c9c7c68a7102aa0dd40e583cd044a17642eb933323e10f3630087df0faa182c3ac8283006a301410983cd0fc6469ca5387df0faa1d64b61872314d64b6a1e6c31b2d45072e3938f8d14e20dd401885dd0bb2175c305860105065b04037810d021e4ef435083cd0396023c208935783461bf21e6c5dd0bae1f8c10883cd02e64a3c229809309a50f362ec95fd0bb61f6c3ea9357079a59ba9dec10d021e00c43ef87d50eb217743f1821322aa08440489291250715c42e54727a60a3e32391cfb50e4e1c8c1668fb09f3b1fc4a1d4f8d94e205541ba92831f192a7654e93bd072e0e845444a9d953a041c1c68a3e9f1b5ad430096590bb2175c3f187d50fbe182c3ac96cf2d4e07fc11084112da25b147c683cb1f3a0ad2b68c25105ee31f47c656cf980a094417b831b25ba3e3418c8fb387162a6a7c6cf8d1f660afc85e4fb59f6a0b348dc56b5ad6a570ab66d6af059a5b2e74d8fb108ea3ea27c6c2cd05823e32b64d6c9020e31ec1cb8b12ad935b241d0838f16395b26658838d1685) (q (ReplayFast.packedGroup 6 0x56d61fa83f716ed564e1fa83f7175150d63f187db0faa50d2ab4c3e1082952263679346811f023c0468210a6c30164228453d8e0a110c9b0853c89f713ec2c55435a70a0992a18c329260d4fe60fe9488862f055411a831702aa08ec9a1807102294cce1cb8f94a0cb168c9e04c43842a3124b868c4118861fa4b8b49b783fe26da535c3a714d53e0e18c970294d715a4830431781120c5c60249ab860a0c64542487bab760ad2358c87b06c5193621c94fb143d0c5e04481550c9a419418c8317147a2b944c793f88c9b1ac4a1f906501121ac40aa864d26ca1f6c3ea85af06322accb61856b14d62af44d585710b8529ae3f88319266629ac35d8a4e94d70fe40a1859514d526ae47181fd27b51ac604481551f0626ac35893f92d3126ae0aa87d5011241947c18317074e15aca1887d5181e4fe44d58a0b20c2288aa18c3a717d22f748308c0f16a54fe611280e10faa584405b93132e86172a999c3a125b93e0e3ea8f731f0543160b387050ad20e84ba04f83a0ca0224b618f8325b9420eab48732a0cb0c6c04450538faa303a803c7d51ee53e563f48f949f07055457a80892d560564af786f720ca4d0c7c14b85828205245c24f95842a15a40a186df20a53e3610a943097e700ec03d49bba18a3e2a471c4f50b52162a460c87f07424b92458c1650e0e56d2418c15504751ac618d8a208c9b0c6c18c897688ff0fd4326411180ce11fa044c11115ee02247c687d526662eac41886b1044a172c2b78bf28d63304c1c98165184e159c61186ab0ade30b438686b111c620d4607962b02862d9a418c11115ee4ccc0448bab13763e340aa87e30faa1f7c1d6816f044a20c434d869701c617ac08b85cb023200c4b6c8f9488ff110c0b38567286a230441788b111be061c23f85170a7120c60888f8d01122eac1d682252b2630b4611844317ee1f7c0b796451062186c350866527f242dc1748285210520c60888f8d0faa1f7c3ac945127f2309c80381431061564e3ea856f0b954fe61cd8c06a66704440449332a7eb08641fa8424a63758e4b734f8d9f1a044457b4f8d9f1a044461a4f8d9f1a044404487d52d36303c53952c38bc21794350528382820fd4535c21514d61092869d43f14893e3608880892d362d9c1d38c2714e615a47c69061828608741fe8599265e29ae44c889d105e20fc535505382ca1c1cb804bff83fe15425aecb5d16b20fa45ff4b5d87ea0f945ae502f87b6434c1ee500d834e0ad27ebc20b023126de1058116917f0e9ca6c86e127e922ee2cc97148223022445d8111287e1f540888c0f117e3f5c2b7808902222eac5f98af309b626da5f9c2250faa1a6c07185c90232045c037845320c126de04486c5136e5a3c0a18bf3080d3f5e3ea86ab02213a9e60080392c2130e62b7949c97e7100c0ac841720312eb62f386a0917f044404481550fc61f5445f85e10bca17a435080e3175608942e58119022e01bc03886432db251dc37e92b520922eb498d8570975b5a3c0a186c4933b08849fc48bf822250fc3ea8111175a055437a8c3915ea041c61486e50292267445f4bad8faa04446078111287e055437a815515ea0c740ac88bf2e0a5c7460548bfa0ca1a9c45f4af58cb61a32579c31317e529ae535818895df23ac4a949b786262fea4cecc0f02b122fe83188918c36190a435c6e310ab18d439846c586262fd2203c31317d9063e34d96228223427c044d725031e02240aa89bb26ca1a7c611869d0fbe04442038c2d089a2bdc6138559088608940708167043a1b1460983930e1a1ac44718835031a018c08c46c5984e09441d697310702301c19f81490736598480344078ade3f5a088c08902221f5411292828223063c57b818f186a5c94044815513764d9434c869d0d3e1f543ef811118261b1420382151063303c5b346c58fe230d2203c18f2e4a02241d38c2704ce0b9c078832710d6046c34f8c230b761a3c7c6856902ca1c1cba083bb127e24dc4198881120a0624b2d813f0d89028e2b1821b2dc502260c78a73184e2bdc0c7821f0112301c34f8c2302920e6c0518c2d02ce15740c4882b105e236c44c950b186e564c5b395f30f7e2ee2051c18f2e4a028c3ef808902aa26ec9b28c070736052410f869f1846035434e97391826059420385670311101e3ef8c07184616ec415882f10122264a858c372b262d9c0ca8c3109ea5cd2051c18f15ee063c61a856904360e9c2038c2d02ce1c140514407831e0e9c044869f02aa26ec9b297250d3a1f7c20344c796ce0ff461b4407ae7e304c0b2821b0ad2308c06a85bb133a5344b9a8c37105613d4ac98809186206545b343bb8fd21b7c39740898d3e063c61180d50d1e155c57b821b011215bc61684dd00ce110c0b384c7118220bc6038149030d02260c78c350aae086c0448c2d02ce1c141d380a2824716bc3da40a3980e1fc4ba040898436155c34f818f184603542dd8155137226dcb92826705ce1a3c3ef84dd00ce267461b8aef18260e5c383816529a220ac4188881117e202440d837106de131c2628089020655dc026812310ae2154402889101461fc47ce9741120a0eec2034aef8aae26ec9b286990d3a1f6c3ea87df04a205ccb6783870712301c3f895f12e5e1b3c5b38555044616cc5d687b4933b1fa436f899d18260e5c38392c329a1267612881732d9e) (ReplayFast.packedGroup 6 0x4d82bb1d4e71e023bd422d8ef2a9cf539c234847522095d3e8c38f1f08ea4692868d02d08de3afa774d0d11dca3bac2368ee8a1a3434423d974eaec35a4c79d8f2d08da3ccab49d69308f611d48de5693ad264702bafcefd08de442a988c4c9262157ce36c95f2909b08a41dc884caeab117488a53e7a1ca439c22e8eeea4d33c04239910ea23349a4baa910f08ae4462934d107222a116c89150aba1460b1c88042c3858649a4855487d8fe64f9c9f84823904621f457c575dae1211b42309184a6631fc49988428aeb704d427f5759a09e145481557578fe610a2143c3a7050d1ade3f986b6a5f74bec7f5575588c211b488243c991120f22ba7c46f2195430685f8ee308de4302ba6c7f30d655d260bf9002a7334f749e6500da73240349bf5743818e12d2420c2a3033e10241ef457b8eca06542cb857a8f2721043c95717818e5842b8ac12d0db55a763c2969cae0b1b84371831118c5582e301960a81331f8c33282b901320254108565bacb65c0e0f883c4ad870c94b6156e386520f02b6dc6e126625362b64c56b24f94fa62d784ba82eb150c0ba533198fe1cc2933cc7f24cd4b962b594d0974f15acb64424d809a0932435d3e9113105ae803816a8deb088c998416b90d605ac307886f0dea256c1d087f106222dcc62f85692be203e45d3486b864a1bd23e0c5990f811bd60b5860f10de1fc4a3b8cfb10d61bd4527889907ea21fc9728ab2ac77158cb81486b82d6183c67d947710de1fc4b1d8313113224e453f856910d541fe019812902ad29ee83f8a7a838b05040e256c980ce062a5d3c3a10fe22e9ab5bc3252d6d5b0e1888c6ead6f0c4462f569b95660c4c53f46878d0e17aa5d3c32506222e9c5b9507f864a41fa66dccdb00415a660a486e50a6158ee9fa96398626291aaf9c1370a0552f6795845d232551dea3b839b073a28faa3bc107074e28ba915d205245611747b24447809a111a54dc03100e929ee53d8a9aa44b1b843718ab4989356d46245145a28a0fdc1fe8a48a28b29441fa8a96a16707f42e4507f8622313253dc31314f533ee67d8a78a0a7112c030495b864a256a67dc313152532c654383131589310e11185ca975b21bc2b5860e974f0504af981f12d352ae65d38ab915012e9e188832518c92ae61898ab890df21bc937831118d921be9378ac28c1f183c192831314591bd654993f5149d183e51e831116050f0e0ff838486c70ba45234287872a261a0b5d0532e860d8c18b8287051a05aa143c317018e5d4c30783172e860d8c63e806f286a0a1cb7187db2e2e0eccb828635210e0b7c16a917f19f642ec1749622850f1f54607974306c60f0c18b828702d7196c3ed87df28ee05aa143c3c306c65d0c038806f0faa1f7c14394772c8a2eb4b1d820b29ee1aac2b88387026e538a0b5d2c30d42189416f82d52e9a0e04102816b07be0d221e1c363062e0b84ba983c30c1f5d0cb6483630cb61a84307806f2c8a50d40788267062e0aec3ed83b305be0b5467d95bb20fe42cc8bb82e9009a21ba1e1c6f5062e0d8cb7187d5076631f434593c102b216442d18ba7062658e41e18c4316d92e9e80886af20111bd618b974306c60b84ba980630fb631f437a8cb105be0b540b28cfb174d1bd618b974306c65b8c17097532d6e4b0c11287db076631f416f82d519f6489434581072c721bd48bf86af228948961a283432586038c66d4cfb87be0f6c9ab81332d31336e3f18cbf825e5b6a5d3c107174e31b465f94bd19b50d8e3ea8c0f2e1a5d3cba497532d6e2eb4961974300de591418b87db19f64894b6197052e2a5d2c44c887f287e0a3437a8b450dc20d8c8f28329082a0b449ab83e0ad875d24ba992c32d6e5d3cb61922587c65d5c91256c3ae865c54ba4806f2ea65914ba789b719f6018c3ef96c32e96059444c887f2e9a31ec9728caaa97b064c10a81410b7652f2b61c56b1f3933ee03187df2e2e5b0c08389b719f657c43f6943f1a0d33ee2ab856119f552f606d94bcae9f5d24ba187df2eaa5d3a9abc1a726ad5d3eba79742aeaf1f6c3ea86f90f655d5663e89b72e995d4e11280e3022d5d463f98424ae9b0a34ba64f5f87060a1c1c3409981323d7aba7d3df051a469aba6c28307095d2e3f88424924718d43f78922ae93031c18b57478df21ec2ba2c62308a947568ea86a723a53d8eba286af0d4e3d8aba2cf610d5a3dd2912d59324495c9607184d2ac730c4cb1c56858fe25a12b86d70d2e495a2e3f8968aae875b9c18b56c7ad8e11c423e8f2cad8f47042398f3aa44b2dfc1fe8ca499cb476c8df84751e6d2cee59d85610ad6159c6724b3bad8e2cd42ac8b3a9ebf199415c4f559eaa3d7c8fe845d244949167af91fd08ea4912ba0c5fd11215cfe00d8348ae63188c226572f844a171ab59c1ff2d655c96083839b2e2f5c5c5a156b78bae5adab8ec353229545068c1900306ae4502b8bc31316095c5610c821d15ae0c4c565570d874e0e74b82cb1306262bea939d273020e0e9c4c24b9187ca0fd41fb8b909faf07fc7eb570382ce57cab73c0c7022907161fa93f5090a0712b71c5fb11215b0e5ba8313174d5ade2ec86a0a3cb0fdc8f2569b84320fd49fa848503755a662f48346ac73564c624cb6d07fa3122b11c3f507ca2dbaaddd5bb16fe0fa464155bb87ea0f945c64bad8bc62eb2ac9d5930626))))) (q (q (q (ReplayFast.packedGroup 6 0x97a047c60d011d19d632a8487253a19d2c14c487305217b273ace750a8239eac17c7130ead53762528e2c811f023c6a84e438b7616dc72148cd86d6583a2f6c5b7306d13ae2db85b90d7e13aa047c5dd0bda175c2db85b90c022334237846d08d6115c6a48d191cfe394cb3b8f7900aa367c2a08e770a2a1afc275880311525374071843d25a6008c0168d911aea023cc1754dd80ea008c21e48cd8c0238ec230847b1c5234c402a92e90c0238ec2308e2908f634c423b8e350bae367c2a08e330d7e59dc02a8f790b7603c4071983d1ba61abca6e88cd118e138aa6ec5b70b7213cc08e812129ba361ac1ecd110bba0884108803528d160ee07e8dd2ac4f16dc2dc86bf0a2260ecb1384eab07716dc3c285110b35023e047810f153560e611280749d1f16dc2dc85150d7e3a3c49a58378f0a166ac17c021021e4ad2747d3bf09d5395e046809309a9121e2dd85b70caa121a721c08509113546c178e4308de11b422b8d511d1e395cc1ac05530670a449e1582fb05e354423d8e8f306317fc4a8582f806e3052c16c1b50b3960ae2db85b9024213b2c14c7fd11e90cde3638336af6f16d4bdb54c585aa5312c13c2c907720ba414d58258caa1232953c043254d608e9f585d72819608637786f1031d607e20d87150fc9607611e8300a58b15ac96257ed863e1fccbf6581980be6062865c7130eb1431e93882649dcb431c86584691dc9606e52b806715bd60663158450b02f01ac0348a2eb02b1c6c2a954b787a652dac09d4550689604622c8ef4b01f603c5078a250dc6277ac07d711141a1b844e957118dbe5c42c06c6d50da21f92c05c28f02bd602636586c90fc9101610b8405014a0702c03c60b0df560163b883e0b0070fec21347e7863e087c26e87e6a793036c9e44e0f9c1e084297fc5fb0c8514ee0a1855d03124bfc29d58018e221c3c2f554d1885207dc44c882f29711a1e10f839329025342340c6810d0d4fbe10f93eea78b087c06a87f30d22137c9e257ff8416135a9f7d3ef02115ff61929756adc3059c2b196e0a973086ca5c57fba7ae5d5abfcc7f50f615fde3e586b8afeb1ebc0ef57f38dde584abf8c54900ba114abf7c7130aa55fb634980d328c549a693497e59dfa44cc23a910a97875f945e1831114c15a6eb5b969aa4d349a423e84711de55fae32f849aafd31134b9897e78c4e1f92ba3d65d0c855c7e2ec85e52e8d2faeb8f8beaa97b12dcaf084b299f752f48cf495b92b633eabf2c32506262952bf1cc8506021a7cb98525b8a1e149c92d57478eda5d1abf0c32513b15f7e01093a700a60c0282ed391274241725f5c10717be1b945f557dd94c60c945f356a78c6a2f32546d6a709c2136c54657db843e109abecc21f0fe650bc213579faf3e411ab5cd6b9180d5f5e2f086f8afab17f432185e12a7514f647088c30a795f4e301955f0d195f4621b84330bce177434684b0af9f1b3427e57cda20e44842948fe8af971aec37b57c9aeaa5f1e30f864294df29bcbe2c3250632309abe1cac3063230d260bd7c318060f9460b57c387e60f9c6404a6f95660c6c5375391a722487a9fdd3fb02154b7618d92dcaf8317849b05785af0a443489c852d1fdd5efe2949108af7b175c2ef868caf772f7c31a8bdc97cb18d431c8be4af73443489585171fdd5ede20797b58d161ee2bd9c3f70fda5694a6c57b18cba1a32bd7c3210d22136c35c57039132225444188892e060dbabd6c28107695eae93a90f6af530ed41c157a7918621a2bd2c7f90b955e8e30f864696972d2c1898b52a46349842349230af43186cabd579fa04a116c819579b886a5e6a5d4c3eb17515d768c3847123495c26b84975d231e115c8cd4d3b804e34ea413c02b104d18963328624aeeb075cbba56df8ede5b7ab9cc7152e71541638b9504ad9f1c7cb6742618c56098227cc16d09f109062fa8240888b10b4222546389c2518a873d0ed21ca116c873579d87460e9459a579b8c4617aa13ec27d10b2226250dca131436139c5055229a452479c2329200a45311c422c9228af330154b22579788b211c42359228af2b186c350579392b24e94291850920a95e460198c00af1f115c23691caaf1b0634bc5d3d708415e2631184c92ced5e1e2cd977391f2229a9c8d25b0a2e418a055c1b502a6002405552fbaee64bec9c85785af0a3fd42938fe4af0b14ac2949112ad2f0c2c1908c5e97a70e545e95327844a4c9a56ecae506262b72312c6252d2d41ae77790ed04e641aabc1c61b0c02191a5dbcadb074e2eda672d6c719c91ade35b93ccaf0343b487284751ddd5dfe035818caefb11d422e9236ab2318ec31c8ceea7bb0874ac846b7a7ba1adaa97c08b2a5d5dee286851f24b1413e292851d0a16413a7b5c5270a1e3daabbccbc106262f72805d005202a14548055777aeee14b428b91acaeef464c28c91889d735ddc7598eb90a2a3b0abbbd7770a5a145c7b557779e9e14647a2577580724a4abb9d3910a3214b488457718d7e1bb2bb7c4e70286410abaad755220e5dbc7795755aeaa5dbc22b8ef4aeab5d5477c576f88c611bc882576da22e442c22e8efcaed75dac23c846b1de55dae77c8473220d5d7ebaf911ea0eb3bf4899827320e95da62fd8646aecb5d94bb3cef9224611d48835765aeca11b423d8ef2aecb3c04237910e9faf3f5c9fc81192c5a) (ReplayFast.packedGroup 6 0x1f6c280875509aa0e0c5948b9519520e4c8304aa7922e23243fc9728922f13ac6a885b70b72338448b85af19f21b9464c49518fee2542464c4eb1aa223242d185b70b7233dc2d78ce10dbe33e2464c4eb122e125cb0f849727e613ac2ab80770f9a16ec0f785b919a232dc59483a72d0a23241f5806719a650fc55344eb892e155c03b808f1aa216ec2b784eb1996333c6508dd31a12097c5968cde9a134d742684ca1999e354404780770aae125c2b784eb1996168c12f9337194216dc676cabf09c23402667cd51011e01dc2ab84970ade13ac66585b70faa3dcc4488dd30b7e168c12f8ca11a022d045d284e102862afc6c880e31d4d32866a885b70dbe1b8c650425f8b7616dc12f4ccb8b5e50fc9ed8dd304023814665889109a9332e2dd85b71552335c6848b2a92a3169485996de89d713ac2b78d510b6e168c2d78ceb19da1b8464847779562138467447738ee61ddc2f544eb8ade01dc2dd907f09d6588466444eb80ee155c2b7849720fe4fcc3e685bb03de58845938cb5074e2324b42806707d62a94a1f8cca892f125c03b808f1aa216ec2dc8951092213ac6678dd31985333e2dd85b909d625442488077092e345c6678cd10aae023c6a887cd03de38146698b29074e2324b42846f0f0e38dc24f8e86999f16e42dd8cce9a2f16e42dd8951092213ac24b8077011e354468b8ccfab122a9c2708cce9a2f16e42dd85570f9a07bc6688e051652334c1d387892d0913ae4a88491011e35442dd84eb1a2e15bc7028cc919bf5c4466f4d1789d62544248849700ee023c6a885bb0ade374c66444eb92a2124424b855700ee023c6a885bb1a2e3a146e98b2709d6394a68bc72112a2124424b855700ee023c6a887cd0b7607bc7028b2d19962c9c1d388c92d0a018c23180670f122a9468b8e4f044a187c7eb4b2d811e1c8403b8d510dbe2cb41d388c92106118c73a4b2d8b762cb4702d3db0fee1dbc101974692a3125c2ab80771aa216dc48b8e051caa41fc4a88b410dc62c424a8c08f0b7616dc4a88cd725e24d762248642a5e3224468084d709c2038c55f495180ee254403b8d5108c639d4963c3a721071f340f781f90f86420a73ac52b0a3239d4727507f8aae16dc4688ceb16620e9c464806300ce50545584e55892e245c702855700ee023c6a885b71d0a374c67584eb1662394e73b83a70a8223242318e529c93394c22b8e3a89d701dc6a8962709d63a2c401849f094e22a471d8d750bf2598a70cc0e309ad381624b856f122d374e74285270a56362e71d952d1b21245e2db85b9122e33d26aad80d09f934261d380671191245e2dc85b70b7633342ab80770f9a07bc48b8cf709c22ce455b83a7287e5a144648cf900c60ff44958b9e922f16dc2dc958909c22ada24bc5bb0b6e16e424b84a50b46333467a84e12ea62ada24bc49d092e01dc71d808f0ade190c325861f1c52118c1488d308b7b2244321861f09ad125e2d1849700ee023c2df85bd040e026c24d856f08ae245c26b88911ca5245e2db8d510b4615bc2df85bd08de16c42ab80770a82245c5988ceb12a30e9c46449178a5a14546c5907f1a7d23263e681ef03f21f0c96346498fbe13242aa45bd8b46125c6a885bb0b6e19242a185bd0936331400780970b6214b49498d09042116f632485410b7a083c3f184d68b7b168c3248543042258b426680eb0a8216f4c068503002201d422b846f1a6919264648648921f151c2658210919316c40ac46499aa217e425286490a2a13ac40188a925a610f40168d548c932324047856f08ae11bc7248d3f0c3e0a4432448d18b7616dc66248c980ee354473b8d910a2a13ac4018e54918f11bc6a448b581c64d72282c00f11a1138e30e87170bd5125e24b8d510b7616dc249856f0b5e331412fccd70dbe336203bc9170a0a60dc12f846d00ee3594a6e846d0d4a16ec24388b508f6231c69884e300aa00c49784077922e60dc6a8825f08da1a942f885bb08f634c402a960700ee381439289510c7a2324487495184ee374a464c8c93076138a48bc08f12a114162828917011e10fc9c0491788f6023c6a889170a5610fc70c49179aa2097c35287850bda23ec48b983f0b99242e01b94488a0b60dc4858d5104be11b435285f11a2238dcb1387851c6619d4716847b0a0a34c2c1fc2bb254d60de236808f08c211ec714843f1a69242e23b846d1c6a023cc1b425f9216097c2368e3e9a3b00ec065425f9a3a242c6a8846d08f634c4230825f1c5160f62308e28b07311ec698450580aa15046d395950bc212442658505026a0044c1c4d1d921611dc2368e349217242c25684a9093e3472c1bc47b087e350a68ec08f1a3a10fc6a893810a5611ec70c538188f6351268ec08f087e4e0423d8d1ca70310fc9c08e4308f634e29c0c43f117223ec23d8d45087e16dc2ce81b51c3354b46904da191f6167201ec03d2529242e047843f08f63532466c7f90b85196632f85ea891f16ec2db808b0cb2123a12fc0550be2374c35796071c0a1c9413b825f00ee18f4485811b119638647198da70a821784315850127024df46d08df51b0e04741ab88cc9c3316dc2dc86bf0a3213cc6c3811d2cc101de01a80550c263684141807684bf0154b038e05306e38cc35f84eb119624b4306825f1b0e0d6cacc8e18b06f16e42a08ce2ac0f00d4b03460d86ba)) (q (ReplayFast.packedGroup 6 0x30cc0a186731b25196630485ea8c6301dc2b797410b6e1964236847b0c6a38cc6988b3f0c623dccbc88ba30286361a32cce3b1cee11bc28b850f1a92364474280330b7e3dcc60044f9886e125c319808f00ee196427c854109ae063c2fe858c89f301dc24b86330cb213e2324c5fd0de518ce34d844909ad13e6047856f0c66135c22484f88c6701dc26497410b1b3924236983c89f3023c24b856f00ee135c27c841b0b1a54ec71d8e7708de18ca2c6c08f09ae151420d87e5089615bc03b846d08f638cc69886310b921e5c37b44f989ae112c047856f09f211b423d8e331a621634318c5bf044a38dc03a85130066361a2c6c08f09ae15142368d110fca199c2a3849700ee16dc2e4890f2aca1e5c71f877d0d4a535c1eb8b3f1a022e8c6578d030c623e5227cc08f09ae151424b807709f2344471d858d0fc913e604784d70a8a125c2b7807708de13e43f2858d1cee18ce6a485170a1e364474280330b7e243c95a81c902ad163633384370bfa17aa27ccd190bfa190a24bc08f092e15bc03b858d09f218ccc0444f98b6e01dc36685e909921924ba08d0109f207fc27085c9157e1254252849d264e1bf45f28e488b1b1f0c0fc81ef0b6e1f3403b86cd0d9e155c36e858d0c66602426486492e82538c0ff85c90c625c0459f8635093a3922318c631072e0e8463c46338d9a1b3c35e85b70b72106c03e8d131a1a0494279953f11a6343c43c8b1f2bc9163603b86cf0aae16342db8f7315aa052c588463187124b7c58d838f162116362db8143029216341c4839725be31e22c6c0770dba1f342db81ef03f21f0c397893f10660634a5c80631ee629349e084a5264d125e04792b109aa01dc2ed97a1092e1af42db8aa7142e28642b78d0108da11ec31986310b1a2cb43648e2c965b1af4a948d390d931954a2684868b1b01dc2ed97a1092e11ec236858d0d91125e03b86cd0d9e1af424b458d80ee176cbd08aa70b6e340436686cf0d7a11b423d863b165a2f8c6fa816b0b192a9e03b86cd0d9e1af424b86a508da1abc23d86c9165a37d42c6c58d154d2cb636685db2a524a542548d3f008235142898d20954f16dc2dc8e2d1c66359409284f3254a390a2c6c5b70b7216342568e2d1c6636e409284f3254a123a364ce3f2a5235322c6d4c71bd5125e2db85b91cbe37f473b812509e6233c45b8487091e390c7458dc9298e35d2047c077011e16343ef84970d9a59fc2a844978fbe5ccc34b80772dd2125c304979a892f01dc24b818e8b1b01dc26a84d70b1a112432c8497086e326232cc4370c1232622c7c4370c061962047c08f250d1636c0486cd0d9208342a8408f8b1a01dc04786cd0fbe5ccc0c7458d80ee182424bc5fd04bf097c71a84771c75097e236846b1cfd023e3ef8b2d0aa213242c74077892e097cb79825f0b4601dc24b825f199e1f446a885bb0b8a07f4112858d1942331c2708aa480ef125c12f8aa70fa6333c04792950b4600342e281ff0aa601dc2284aa784be16ec2dc8aa719861fe4b108cd09987125cb79825e954f097c24b8d510b7616e46658cc30dbe2a9c2e185cb0b4a08049438cd2954f354466186df04be16ec2dc87f7154d330e2dd85b91986333eb10825e9997097c24b87d52de506960d2802099433284290851d0a1638dc2c08e32994338d428a85271ce6160473d44f589ea1c5cb9a4077892e01dc047861f1cfe328423c843f1a9132a66548e3508ae3932654c45f08d638a2653cca71c6a11bc6a14ca788f211ac698458f840a082cb0e858e965b153c2a6820b0fbe135a2e0c3972589097e24b85b703ea07bc0fc85b91996097c67c85c119ee5e94112822316722adc5cf8ce10ace050c03383fd26161f022e0c5b90b6e332c12f8cf91aa21b7c670425f9996170424b8077011e35446548ca717fe097c224864316592ffebd2871317fd32a666784970b8215440ff85cb0faa5e942e2820b0a9a332c0478d511952112426a8643093a3282667c4970b7616dc3e987df0b96080466784d51989333e24b85c10fa6172c0ff854f086a1c6c38987171996023c6a88c991951332e24b8cb78fee16bc2e14ca78b7616dc65381ff0402088c2a997ef0fbe135c6628cd716562e5c0a18569258d329ebd285cb0fa61f543fb85532ffe32a2650c49700ee32822e0cccb092e01dc0478d510b821aaca1f82250faa1f5c3fc85c5026a32a428193370bc212743218ca19cfe11ac71d45c1892e35442db85c10b861fe43fb8cb6957b00cc94945c19942125c2e085af0b6216dc2dc8777194e33d459f8abd0e26159c6a194f92c8e1d5a653c4970b6e16e42708ac1156e293451d87130ace53e41c49060957b2af40338b3e994316bc6a885b7196d17062d78ccb092e01dc0478d510b6e1f543eb87f90b8232a4653813509ae135427084ff089233a43218ca09997125c6a885b704025e942e587f71952038c65bcca709c233a468086df1a0532a62dd85b704be3312653cab1157e1b7c5604ca19ba639fc24e85211c75326624985ea965b39dc28a85191b15254626884d30fbe082c2aa491789a2134c3ed8ca6919306aca1944eb8b52161a24bc4970b7616e4275891712a22324b108cc292a325442dd85b9154f588466948c991921fe448b94d509d6125c2ab8077011e35442dd85b9154e07f40ff82010b7e16342c48dd30fb2) (q (ReplayFast.packedGroup 6 0x4a22471c5b12ca5234638a8382918f106c20e8bed06562fba413c34d18e50ec61a981b316f50cce03e8419083610746e88333076236dc46388271ac60ef46f988e311a234bc13582dd1c2e0ee46258bbf06d60a3c70148e3904e0ef46f98dd10762231c4878e3d0832106c20e8e390d4e3144626832b188923464688827077a37cc6b18dd10762231c6db83330832107416e82911c2e0ee45df48d19ba201f41368ab6904f374403e8ad5076236dc4878e3d1ba2231cb2f885d10a201f4abb8e27076236dc4878e3d1ba2231cb2f92af12220ccc32b82bb05d638e4c1a83b11b6e243c71e8dd1118e597c43088132af2028419982bb1a5e35ac33bc0f901590ec619982bb121e38f46e88419083a5544715842f0caa285c6b18677076203e469782d11c2e209c6f98abf14310ec619983b105a2385a1d8cb1b0cee285c6b1890f1c7a01f420d841d104e37cc50c88d1177a0ec447148d18666285c33b890f07c638f46b188271be6286420e84192aa238acabc8655085e0aec46880ad157e35aa468c6771ba2203c427896711a128661f18d630406082420e8d8503ba0d4c50c4b1b9ba201f456ac26b04da34bc55bd3df1c7119de6e883110ced2aa601581b3016119de20e84192aa238ac4878e3d142e358c32a833305760b4470b88271be619dc6b58aa92ade390440a891b2555209e20c841b1af6359c4a48e311c82209c6c24677956e0ccc1688e17083a1064aa88e2b121e38f432a842f057619dc55fcabf1c820d543608240957f37449dd828d11a119de20e84192aa238ac4878e3d142e358c32a8333057637446c2802b2ade205448d83130ced2ade4878e3d0bea17bc7208e391ace37cc9ef8aa9883a1064aa88e2b121e38f450b8d632af210bc19982bb00fa089c6978d6b008e55bc40787fd0ff66094092811f0ae638c49c48d84942f0b4c199c90f1c7a374419982cd058235e46b14333942e0cccabf8e02942f37441998e0308360c4c327cc1307262bda199d80b155237441898419083a285c15985e508360ac400d834b1be6243c71e8d231ac60b349b58e2b085e193c03e82271c72184c17585ef182630641998910955310746e8890f1c7a285c6918d63059a106c5f7841905661794158801b069637cc5548bf0942f243c71e8dd10832106c20e8db7118e0b045f88bef142e2fb4a4f832b1be5285e20d841d17de10645f88d85142e37cc554c32b17d9285e20c841b083a35ec6b38e311c8214645fa490f9ba2106420e890f142e20846db88c7057a2a9e5f883e517d9285e48783e31ba2080c104841d05aa0b846db88c71ac6285c6f98d67129239046c281dd06be28660d98b6c942f358c1f1807d0832080c104841b083a0ee4c138c4b10ba0dac4288e0312ce0ec46c281dd03662dba4b3c07d051a0a3c69795e71c71243e70b82df1c2e106410182092b32104c20895412fe9238e1b58e0291a3107c70148c780fa0ba46db48819102416490a851724a522064b385230a1a48323e6c22901061fea3e4c38d14f51dde3f6839d265e2264b7b88968cb3048428c86bf09e1092e125829e8c630e3c19587670dc21ac444088892cb516360338186899f1c4c2a641f5883a1a743f2408f8442030c0f140778b721f0c0fc81ef0b6e16ec3e680770dba023c0fa84cf199a23442b78b2b19ae16345cb83a70eed16362dd84cf011e16dc0fa85b9199a15bcbe58076899f133c2c681f50ade18c22c6c1f5099e15bc03b876f27b607f447181a90a821be4a9d86090b19133e0fa8557011e16ec0fc87c30b7215c43fc8f7316522e5460f8c8a84bf187c22641f580ee097c0fa85a311b218242e285c303fa1fe46cb88c683eb01dc04787c90b7616dc0fa81ef0f86196466286dd0b5e16c466c8b97099e2caa32cc5bb011e16dc03b86dd0f9207bc3e185c52ca6170c1128b2b172e1fe43fb8aa919ae335466c8325074e0ff421486592b8123663fb85a50b85231e2c587d10b8506a62d292bc834b06a40d24777828615a4b80425f811e329c12f96a519511caebb9859c8cb301dc36e87cd03de1f0c35286ad0cb11b2611285c4811f023c3fb87f90c6114be3c889552e95023e29796210d9203c404785b70eed1b2604785b70e561aac364472b811e58842db856f19d62cc42ab80770dba1f340f781f90f8641fc1d3847b2da11b26b108ab08a5f023c2db85b92c42338224bc1ab0ef60f720e2c39b0389023eb1085b7011e16e459c80770dba1f240fa81ef0f86125c55b8f73287e2e7c67c84cf87fa030224bc08f0b6e16e42708cf4811f16dc047820101c6588424b85cb0ade33b224bc721011e080403b85c9092e133c304849d0b5e365c4a844cf892e023c10085c90b22172c2ab872101d6038c107820b00ee1b743e687c3099e18bc395893f11b21b2429784571a6a58f454d96472d9e35a47048dd701fa2a72297c5fd0dba14bc27285550fb25d1a364c46f08c638a2267c58d092f023c10085cb0b921c8407580e3041e01dc26784cb0a8a60243f295650f2e1bcc30485fd096a2a6c24b88c71c7519662148c7f0e5918c637b807689f324446ea449788da60e2047d621011d03062cc93d10f81023e319808f00ee16dc24b84f909aa134c34b84350a82112c2b786590c622d04680979b09c2180c55f84b11ee612d42d782252e8603046008ba51a0a) (ReplayFast.packedGroup 6 0x1ab490e4cc587162c4a661c31f17992b0ebee8321063e2b0a53ad7c3063629d2657cab3063e2f72623cc47195e405c2909020995f148c29291c4995349d48ea4ca78fb60bf258ecc7b07362c72650c6270e26115214fc2c105d2195cb1b8007053d3266b6a90c899170a34a894b81a6a600b45c047c98f92183a63cc2cb25d531de07e81b3015d30ce15f8c3298e70c04625c15515e930ce0168c32921f19844874c3381fa555233dc5e50cf53056105830094a70c84185831f1505255e16995fc92430ee46bb82a0921f370c15980950601231697392de90eb0384180486d8cc20b6cb0b478d8ff215bc35546b38f1a248435942c387c63e2c4ab82c290cb2194529806b14552196034806715b5217638f96fc90a31604af947fbab0e4d8a33dc2a712b9185e48793a8864f21744368326849309b435386130bde0834174885d10a21ffc12483950c791856173965e8bab17842ed86428aef1b342c08502891b09441804445843e0fe405293fa877f219499a43b1858a19ec94d934e866b17642f286fa853b0e4ca334245864a2a3a121c321064a2992106c2e92cbd000e0018d0b0665065e5c89530808b010460a4003832e363402280a100063a0421d82030412090470f81dd041a06cc6fc8d671b2a3a0c9d2835f16f908360018e81008a02840cb82411c3e55cc6e283b90419090620c820304120b7c20897f5082508360cb8d8d008a028420c82030412387c0ee83b0832f011405080031d0255cc6e2807d0832080c104841d2b32252470f8df9077237841748c3d06aa588c1fb8e8303c61ea462a404580063a04aa08d708017149cb3140038832106c0018e83001655346fc400b80063a0c03e820d041e080c104800b1b8a01140cb885d10a2182c01d95cd1c3e09041a682391c1e0a3c1468de11cfa350417495e68483573470f83b900fa106420e95191879065e022800b1b8a000c741860b18e6195c03e82c50772546414e41518b024e22022cd71005a002c6e280031d0617dc3368045035a054470f81b32b8e36320a8c2c700fa106420a877f1ada378448882e92d810116163807d1b46203c95795192cbd002e0018e830bee01f41068419041e080c104841b0fc21074aa88e5b0caa002c70f8197008a06b496b8d7103ba0b3c04280b1101e20549dd87fd115a123421e857302a24e2470785511ce20dac1a684e718ed065e01692d71ae101160058e1f00063a0c03e820d041e080c104804527760544707817786d60d345554151851a0a3c6a084751cf901160058e1f083a1064aa88e5b1b1a047c96b842b00fa089c1078d71059e02140d980b1101e1fec02280471a8200d4b0880748017107420c95511d22000c741866d087612e43d685b108321052001c0030a2a39c42968d8d025a149c73c800b2a7235c2005c0030a5a36342938e790a2a39c4096956b1c3e1e1c6ca8df90bee0b3c0058e5b2aa637146b6929b2a8d002e001852d1b1a149c73c85151ce204b4ab58e1f059e19b46ca8df900161b0421586550481002e1aa8c78800717dc2158419083610740018dc52aa2396c32a92d71ae200b49a98085114622b445487fd105224742468d33097a002c6c6815106ae0d7c6fc8e1f068a0b442f296fe82a3232c32a807d044e34540258df91b2a39c435f812109de5dc42bb844512061bac0a887052dc21e0c30a95448097046c11386c1023e240c3fd82452c1d002e03e82271a2a00fc4a48df90d82240c30c86130c2e18547258e7d2d4a3504023800b024a065c02586eb0dda1fa43c08785118a2422025c601041a083c101820906a208e41478e0e8007012c00182431ce1012e32b85f71a2a01f46c6817726a6012c6258df882ef363432b85f70876345403e83bd1bf24b4c025c357023e1b04017842b044e228c45688a90236240c414804b123a583c19c8615066a054437586ed03260efc10a924a800736546fc86c10cae17dc215807d044e10646458d71186639f430995430baa228c43a843d0006387c16e8176991704b46ca8df904ba216c73c83b918f355ac70f4c338c0217dc03e8c79122224646f092af11560ba4956843c8487312c6fc86c10bee01f427281251866090c21e93531ae2378417492ad255e244463c42438cae17dc215807d044e228c45392af1206245463c8d710106597c121802d0ff531e632b8de105824aac639d34d1c3d312e32b85f7087610ac03e8227129236541de8d8d1ce200b4041935302421afc45187fb255e240c121965e986708343f085510bae30cc3008e7c986711d46a0845b1b3e392a1e0d4c9078130660ac978498030c9426f86b697df031c070961097db05cc38f92df070e09441da414d8d7e04840a64be5a56a056a5dfd0a121ae0ee487141ed844a024c99b87d50fc61a6cb6c86aa8217180cae54105820a07b40854bbd8fde226444d8939124a5fdc3994ba58fda06542cb92f4973f087c19280d5279e58625cbc3b507092e563e283c496871a3c18b82ee96830aecb5f4b3f9e0a44f423a9112967b175c2f086fa8c630fbc3184b398e2a1d7a596c58309f92caebbb900a96535c3c5e84b1f83162c6e10e9480866f049419b4ad5a38246f423091ba957f18fc32085ea956f12ccbf584ba952b2a540574a1987462d0a50bca170ab615a459e4a1799ce158c59b49678bbe1764321490fa59a)))) (q (q (ReplayFast.packedGroup 6 0x7421a8439135e1014a71853d8b62389c6f944058196007450780c1135e10144f68d3f143e14f41db85b11c4e35444bd453d8b6e383c2ac8435086e10e426c89cb144614f43f7890911c228844a88a148a7b1a4c5114405886e10e43b187692aba287a060c0cb003a030429e87f1080914f621b84390ec61da4b938a1e880b032c00e80c1141e10147078435086e10e429e8a0109b258844e58a2312a2284450f869315de285229ec01d0182288c2dd80cb003a030450784051c1e156421a84390d221f3c4848835112614f44bd8e270b46287c4a28a1529c627b44c983971aea3e3229ec5bb019600740608e0f0d22064c10b80d5269635d44c944059c1e156421a8437087216442ca8a1f2932161cb108e27040a1f643b18a0112f6288c2aa85bb0d22137c3f78a150a7a2422060c01d019610d421b84390ece1fa406085910b2e16647138a05143a25c450594990b0e588410282070fb227e43dd8d390aaa16ec484972b14050306060898b0182287406587e90ece064c10a8d31080a25344e1894f13f2263471480d312e1263621a8437087258844a884d114221a3c9a5494f8b7638224a6cd31042a032c26c89f91c3e16ec44e81fb17de2642202c0c1143a0fc406587e90ece064c4da8405138613644fc8e1f1bae16ec44a8971120a038469c8a0a880b34c410a8193282e223c41f9515080a27e4714897081830fc406586df003a1fa43b38791129e20fc4a689390326156406094b524e6263439740c181822612577caef128937ce2ac8019002615c471a4d2f819625c450589e50b831fbc31a85c0943b032c21a843914390b8e7e082e31f91007621984370b5e12cc00e84b0944b16bc2584a2189ce5bea50ec7050e0e34ba506c43508721c143838e04939312fc4d649bda096145481249ad886610d481e8515204525e621a8437087240fc82184bf20690b8e28a8fd28197032c2d78a250b4628743b28df30b2228841fe821905c626f4339831b27a90b8e0658df3043216bc51283fd05c6168c50e87650b222884219843717de5d0c4e4866d06264f52171c0cb1be6168c50e85af144a1d942c88a21086610dc4bc821705c612d433683fd064a4f52171c0cb1be625e42d18a1d032a16bc5128e2d0b22288405083fd064a4bd2065ca21141a10cc21b84b1096600745128e2705c634d44bc89ad064a0ff42cc90fc803b007400986bb287e1a2c0654e3780ce25b271ac0751b6d38ce3498691130613644c44e0f886a10e43828e0e939f10dc21c87670eca273c46489d6931b17a42ee85e70bc610d421c87050e0e2634a718986891b03842464e318646518a40fc81f2a0138b63f587e91441040e40b8102942316e42db8a109c5726240b389fa9c5310d421b97249c4f10cc21b84b3018e5f4270fc3a7294d385e21a843913c6538c4fd4d63886a10e46b14d75886a10e40b381651ae9383e3838d749c131a547224e059422538c4f44e038ff2171a171c433086e12c4be882e3096537f6b85888c9bf314349044c018d2230026fac507204d35263f693ee926711dc8f745658fe60c4c35c45598aca15842ac898a8acb37d44998565131524ce2ab8d490aca24ca4c8c0d512e115962b385571a9215944c84df5940617a42ee85e70bc6159c4c64df38b6226b24f9c9f3119228426f5c219032a06fa6f0c7650fda1e426ebc319014a4bd2499c56b141922be2fc86c1066e21e449988ae9ba71c541c04dd1833e0f626e2c5dd002608e46e284331b6e0a449098433086a47ac23091fc9b8b36dc1488dc49b93472422d91da9b8b10cc21a8db9ae36115c236922e972316e42db84f2832f065c5c84db7886610d47aa4d93857608ea6c8c3490546323a6c6c28504c5362e3ec87d10eb5361e3f9896f12ca1a4410e95aa849b18641264d85886610e49d292171af3416c28b92549aef11747e24d7593da538c50a4445863211126b8c5572f25268e4d189af0c622682060c21513be603c06089d29ad716d425c4d6984360194b064d658fbe0bf26b1c96d29c625ca6a8ca2313ee280450f8a25132627b434887ef033216ec06a8769043645ba6a6c5dd002608e26a4c7132e65351615d85dd2e7922ee0a586e51175350e389856f2e6513ae21b84390ede13aa69fc5ab1a7d136634f8435086e03b426c4d41a4a2484428a925c9a7f0684a4c4d39886a10dc347869109b227e23ddc435086e034c06a87ba9a6b0324be84d31886a10e40b281671a5f2794a718a028f7727e43dd89c29a431b5427e49238c6a08741d38731124625043c5889f265d065e1fe81969723065c5c8954e89e34efc2784d19a92e59141804d1788124ec268ac3851a27189c38f8d9e9a23412c28b92429a1f026c24d4d0d8c4e1c4c6cf4d0980aa537a682c0552785340611297a497772f341898bba99ef196c32e87e4998733dc6614cd18642334267cc6cd0df5330e6618a9299ef0c841928a5699eb1a2434185ea99db0c7c5624ceba6ca17ac33082fe95af5aac56b814b1625334e6698ae48ebf1fd43af4ba997522e341fe8cc097530fa45d44ce78bb2557a66fca4f06222dca66cc70d02ce5bac9ff4137826e4b3266bcdd5253621c266ac7ad097533163fc8c42963b2c741c98cc499a70c7c51e4cd194520c945724ccf8fbe1f543af4ccd8dde1bc42f54ccb99961abc9804ccba402) (q (ReplayFast.packedGroup 6 0xa4488c4305838210cc21a9754822304444bf839913090bc6317976283830704088897f0642263a0e0c1c10222260418d898e838304440e089830626263a0e0c111071203042f4801f130a0e2c4c382511b22374a088c1c11c5203046a18111071217a400f83490de6374c11e83a3073626c44ea89d104a226fc06d89d906264f84bd393c8838335340888389018217a400f82f1072607041828e36838300640098075086a10e42028d630a6a538c0e0453589b203044f389fb14260c949e2862f2e6d101626c840513c625b426e8443173e27aa202c0c10bd2007c182c25106090bc629a82f10032004c03a85870b8215646db80c10e920da408887210bd2007c2198439069210147768efb1de63c14326c351115d17062c38019002601d421984352ec6101618884048b0f0e6c4df453580ce1012260c475219d10161cd896a860b0d246e942f182220e4c4f08e3712da270420282f1114213844f542f1843a030440b8d4313ce16e40b388090332064c4f48d3f1341070626c89e313d625b426f80c11a86279c71b8443173d04461c985c109820e6c1d18389022225ac4d88e290bba004c29a89d1137e1a5421a843929c627540b3895f086e23244eb896b1422030410e83b7287e277c18281c10fda273c4cf80cb07fa1da40ca8597047a0bc20e0c96b060a07044cf430581820bce3fc8c0e8383058421c84371192284410e82f3032a2024421883711be0c142cb83fd03821f044b843058ab2285450784e7088614e20e0c21d02c20654404883704160ff40e080a12c210bce00f8013035a055c21c843711920edc0608559086610d43268a050286110c81b9023206a26b4819874908da40ea178c809108a21247048305128e23ac43387090e164afc179931e822313041cd83a305e2044425e80f1086a10e4a718019002627544d889d92fc2161c3f984df2e5624a435c862f00ea5cdc060411185e20e6c21a843929c608744df89d50d2a274c26e811085e313041cd83890e5e26fc4e884350872538c4ea8167086e232450880c10f76082c065823d062210e421b88c913ae087421a82f110d207ec0ca899f200e1342178c2f10d2627623ddc437086a134a3b4c19527551cbe26c89d089831304379c3930b830e6c4e6453d84424ee2260c3a3073613041c485dd002626c429acc8f054608ea260c4c101a626fa260c96b137e036c71489d0880b270406980db12da38a44f140cb8e2a0e12060c01d0a6a032c4d780c1098210142f485dd0de6007c21980131326055c0a189bd12f1032e29a80cb086a10e429e85b129c6264c7138a2313da17044bd464d886e10e44f945358982032c36f8534818310d421b84390c9a2544060464d898217a42ee86f3019610cc2f1843514021b7c321931a8183130420280c10196007c0098437087214d436f89f7142a264c464853d143e055cbb789ae8a6b130420285e90bba1bcc00f8433002610e490292430a2e143c4de92490b62055a260c4050182032c21b8439143a27c450788c90fd228142db8765098227e426c8e29138625c450583150d2618d495444c1880a10dc2f485dd0de61304c079238898314d420280cb141e1fa421c8437018227c44648a050eca10d426092230aea489c2d889a70c9a1a44505464d887210dc06089f1119228143b285b701961fa450e8905112a387c4c544c1887210dc06089f1119228142db8a1d0196156421a84c108b6110c4828a03126e538c39989e5072e262a29ac4370bd217743798433086a603c9bb4405880a10d421b853513f25c9450584e112e114d626d8a0a880b17a42ee86f30a6a1014326872f08ae145c00f8013086a055c81e472f8a6a10d432685e90bba1bcc21c8457245919362028535003e004c21a84390a2a14b422b81572069101629a84050bd217743798435086e10e42d8980f044617243ea84d10c9a12fc916850f2465193606089ef294a5f4229ac5350b6214d421984371a6a12ca29ac4050bd2177437980cb086610d421b84390a6a1cbc3b487bb0dbe26bc3268595241247b427384bf142a254450047bb886610e490d920f0aea26a42cc864c8ed317a42ee86f30182032c21989f713ea1b7c2c9921a8e5f17a42ee86f30182032c2198435086e10e4464891713ee27bc36f93768a6b10142f485dd0de6032c2198435087214d490791e90dbe12fc5008e2912f613845114535886617a42ee86f30e5e10dc21a93770196168c29a87bb09ce27f4714876912e91eee2198437086a4ddc4fd8e2912e61da62708a1a8a6b10d421b84390a6a254470b8a01134a4ccc4c4472f880a17a42ee86f30182032c00f8013086a10dc21c86df0a3227dc4648a1f09ce28544a88a0102ae2722202c5e90bba1bcc2198437080a603c8fc44058bd217743798439086e603c91e850f080a16c421a843708721cbc28a845724411cbe2f485dd0de6007c0098437087248f428b8157208110162198437087247dc91d8515247d0a1e38383950e5d0306060801d086a10e429e85b129c6389c1438d2f13150a1e00e80c10b62389c21a84390a7a538c69f80cb080a1d9c1f582870ed2087c10e89648ed31b7c3f48559084a14bc44c8593127228341dd40c1819603044d385e90bba007437983b70ab2007c0098435087205744cf8d851346538c2b8458793b21a444e844058182) (ReplayFast.packedGroup 6 0x5f40a644ef8242145c27749e193c205b42a749f9a57e34cc94e92ee93ef1dbcb5e49f5901e368a4f9c7130eb527c60b395f48ed306543b449ef8ac65c4a4f6d05724d640aa2e5c7f909aa134410085cb0ade114a4f2c5ab034227924f5c5fd0df527a62fd868c80bb0174b2049558fd61b841ce878f12aa569a4f3c09d0cd60ad24f2c221272d278e075802093c31534a4e8717068d0c9e15f83272cbd277e3ef87d50eb1040e06a816700ce177408149d982920e6c2ae81672dca10824ebc0412a35275631197e693a70e74933950a8027004c67549d1802633324e7c01319e91a060098680939b004ca4d467b802619ea4e5c013157d1dce009877289c7004c27141a5802606924e4c0132fbd270e00994689383004cc0049bf802650da4dec013304126d60098cda9367004ca3649b180264d5a0cdc0130335063e009818e935f004cb1a49ad80264dea4d4c01329ed269e0099502934b004c98449a380264d924d0c013193d2576009895c933f004c995499380264c524c8c013256d263e009928e931b004c94846fd80261bf2010c013004117ae00985ea93170fbca51436f91322254441888906dd2626356958c904b1e142e643a986ba247441283a8930f0874bc645ad8b5a12d24c2c58b156d006619280188bd30c94bec451d8fda17a221bc51d086d159634985649307137c5cf4241aa8209024c0c3fd174913d62f084f492ff087cbf647e781aa1f9a4bec5fd2f41219e3f8886692f71b54596400b8bf2002a4bcc21f2ff925de141982292eb15bc5ff49738e1e5fca4b8c0771b1125be03b8ddc92db01dc717496b80ee34f24b2c0771cd1257e03b8e6492b301dc6d2495180ee37da4a7c0771c19253603b8dc0925301dc6b7491780ee39b2484c0771cb1241603b8e60919301dc73748bf80ee391a458c0771cc522be00993a6815700ac055438f871e22c2433c3a72c751f0610a87c0838b08740e24849874e5a2a422c7ed117d210e1cd9282906b0e9c7ce47cf8a4a5dea3ddc39725c911fe10c847e879b2f3c1e645ad897616ac24d408f8b5a023a3b4c59729691cbe03b8e1a8e176014208470981aa4fba00cc21f0fe60062379c85d0ae11a5610f8c008bd30facbed45e79072225c21045e38ede1ed21b7cb9506dd177622194648b67150464240b38ad602ca2acc7390e8a1f92290c2c12bd9142e2948517235513ae3ef87d50ead13669d289591ae235e2211c7ed2b4a108a21ccf5509b210e423584591ea1136621c8f4108be3d0a21cc46708f211cc8f344378a42142c90444358a3a146c283920e88673eec8e881b520310c165298bc285e30bc41fb83f517390bc664b83fd16f9055e657832506422972088ce67084103063f995aa803f3344669401d803a3cb423491c0803b117422d8f3a8027004c0ab801f0626351400e89b317de26fa00fc2f1002615640ab811101821fe400f84db278226244fc85af181e280483089a4803f03043fc801302ae0444182801f2eae0864607897c803f15646e2830502ae38cc3f9889b124a1ae431c801f12fd0c162ac80c11a860bc40ab801d022210cc21a821d2eae226441788df13a227544e98167088614e40c4851722090bc67148013803a055c009832512d50066a1797fc80270c1426c8157022200642198013086a01d421b896f09b60bc46c344378ab203046a181570fe6044410f97fd113250bc4178e2b29722622182c1570fe60074088896b137e1384069898500ce4fba0e0c21d2ff658aa00fc111086610d400f84eb0522439a00fc01d02ae04440608559086610d43aa83ad130a273410e81652eae226441794e7031900762ee80131b26055c00e801f09b613844c48e2912c9007e00e85591b8a007c0e083052cc210dc379814b0ab237140ab81110bd200642ee85e70866178c00984392e5a01d44be8221281e030c4c19667062659e40ef90e9265a4bea21bc98b003b15646e281570222030400c8013003a070418280750fe657c421b8d31134e1fe49e0943b0b660fdc5074437803a004c00f85591b8a056c384401d8026007c2ac8dc502b6055c0608435086e136c27086952e4a1fe49e089f90b62168c00e89a513fa28040ca82150fd6100c3b288ba8d2b044406080190866004c21a843900ea25c434a9632838304440608433086a018cb198755038211748c3470982921bce08880c1086610e482190090e9a26f234ac7490eaa2caa2e0c3151ddd055e4c780190026055c03a897700ce0c120abc9d902ae27ac4c781110182156400f8433002610d421b821d2e4a27fc6a18a1302b6282c221814919b2408c2379032860b15646db8111018210cc21a96330eaa3c641828f1a82af03040ab83ad1a9913ae0888433086a4f9a0e0c111086610d48c2846f2329055e4c784350872538c2e084eb086a10e4a718a130222007c21980131c52282c4ff81c10886286c78d91851a7e11bc28b815689d7284c0b3821d0222156421a84370872018c0c6882b11b638a44ff84431772465c3df8a1b2876232469f84eb1751170600c801312ee01d44c784350872538c088801f0866004c50581c100ce286c78c8f1b1a7e145c22b815782ae40222c3d185231e11a478c45359e36116c793440588ba11d48cd430588ae3c7a0e0c111086610d421c919723121174790411182220c140e08433086a))) (q (ReplayFast.packedGroup 6 0x389e15e95a31c3f26d415d82bd267a4d146394a719c3e29c479784571e5929c6231846f237526d615d8eff057b29c44da82bd1ce931ce16582c92ce10af653889b505764a9c303823b001e00d4a628e49136a29c415d86070476003ca628035254e0af41648e971f2211bc7c94a71936a0aec9538a7118e6393c71386012caa0a1411d8e4b292e00349bc845d1cfd389e53889b505764a9c6398e4f1c7200d4141823b292e175cb3b8e7f08b6389c16691e09c7331cc4da8a7105764a9c6f9ce651c9531ce71c82bb0c0e08ec0068285292e4de46f9803514e24a9c6398e7c9c730aec303823b006a29c495397609be70aec303823b006a29c4953828f2ec129c64da82bb254e0b2c1648e391f8629c43009655050a08ec7529497001a4de47e34a7185920b2c4da8e391faa37cc15d92a71caa0a54a4b80350476175cb3b8a709cab26d471c82cb05920aec9538fc305065a0271cce390576181c11d800d050a525c9bc8df3006a0b244da92a71cf631ce726830118e61f543ed83170d3a1a644e881229c9b082c6ee8e3c9c7337cc15d8607047600d416489b5254e107cb654df385920b2c4da82bb254e0a3c14696710576181c11d800d051a0a0414792a71be6525cb2296329be70aec140830105fa08049ed8e40936b0aec9a185d9136a57f43009541254e38e472a8df31c9938e615e82cb21aa43346f9c46d2c9126d615d934302aa26d46f982bb26864a9c300976105960aec9a18155136a38e46f9c2831be538e615d93431c721804aa092a72cb2094471e96ae9c730aec9a181550c02175caa092a705020a34a4b830126c239a24dac2bb2686055430092a710ea0a0cbb0803b05764d0c0aa965710ea094c010828105060b2c15d93430bb205549f6961703460384b2b841d0c0256f4aa0803b254e39a4bf1898d0422088473084a50f7205644da841f1c5d38de71c81831c6d39fe8e682cd1f71393e8e182cd1f6d39267248e4f218211bc15f8fba9cfb3c5c8ba845d22ed39ee74d8fa908ba3eaa73ccf1722ea11cc8bd4e778406083c08c4e75b07e0aec4dd89e70969397e23691748397072c7d64e4f9f6e0afc85f4e0f9c9e393470784751cbd39ce73991c108ca46ea739c45908e2472a738ce5106652b5656a978f23a6116c8e34e6fa16a42ec23690b89cdb038c9b04e69a46a42247a6845b1eb113067728e6909823b9a734c45b08ba3baa713ce271f79399670782cd2cf63ef2707ce0f23c1398e23d91789c5327043ac401d803a38a48dd4e6189aa38aa72fc2c12185396e31689929cb350a411d4e55a1860b048f04e53863251da727cf3d05823b8a726d0bf0582470a725cf3d059a3a72722ce451f75196e34e865a9c933b8c15f8e9c9c8f1c543ac4e4581fa03e47994e418c0e577a71fce1b0d1938f618d8b1c9c770c6cb784e399d62060479b4e3782fa406a71acf172e9245ea719c7f50f6538c60aa93429c5f46e48d8852b20250786103820103c138b63ec87d10eb138aec0c9632936b0fec1fc8b9c80b7024402d93ca8cb71f7c3ea8155062e196c57a89d10eb125f63ed897d0f6926963ed8031021e01bc4d889b507b9016e04892a3039a016c4d24e29a39611d47974e27acd23eda70fd1c71e6611748de4e1b9382267a70bd8090bd5383e23a91c29c1b04ac010478b8f0a1e2c8814cf98c1233e2704ce091c1a28bc0a58a269c1b050c0a48a489c1328dc5478141149538167c795549bef08846c6c19f03bd36263fa89930f61101e2038c068ee71dcc6c641178406083c08b405180a2362403a4df38602013c54d455f90de157c55c4ddd81960e1430e86429b8b0a449a44dc18d5a20926dbc075002e27326d2c2b50bbe191a6c9d5550f9a203a6c8d455068d3636333849a8763195c1d8427d84fa10a20d3c1a7034600826c4c0c7136d19de01286769b0f3cdc22e91c89b0b48a4b8d4d79a2325e64bb24d759fae5d526b8c3ad191d35beac795f29ac74e3c33084b49aa30ab40d3944505fd35362fd97a29a8b0f2c9734d438fee16bc2e34a5386a2294a69fc2d32b7913be35f84ee9a7b5b3c2804d3986ae425a0b6c55102da056a69acd351a72415429390269a73143c28890309a6b5d6482f4d3384c236ac1d692de9a6308641cd91f090c703543488e308bcf1fa4431447f84320fd42f3847e9a5f071c95d4cf58ff215bcc174ceb8bc21b441c38f5f2819336e4f393f299b31a949764cd385765952668c5e10bb6191a666c27515bd32be39080870dd51836360836b212e4acc3064c9f85a64dd4afe4c0185a64d125ffc6bf2a852f0e3018a1a97531a9cadd4481810608a4023848094cf03e45334ba58c1e0524b4d4b9f85d21a9c1934481890208325cac03f28592cb61c58a3095df1804142932895a301940574abfa5a6228c08d811f0d82425c2fc92d3142222a41cb956294a70dac19b4a238c423632510c0c501925a5250fc6210c8d28764558a12943719843d582d90d19285637685d32555284e2f9802f08792846969802f2a69283e1d29566941b1d2c32549f1843a27c2505c70d07160cacb818424940b0c4cb114a0388321fdc3b889d48207086c08147918dca16643c84a0187425b6a4ffc3fd07d62b424fec70d2df527ee33f8685138101ee16b81d300f524b636085f50f0e195c376892d255e046c490414d86ba) (q (ReplayFast.packedGroup 6 0x1cc18cc601269904de09b92de860f187cc0a42cd9cf60b34157d1911e5211748ce41cb8576595403dc2af15320aec03d9695039634040e58dbb2ea62d04157856f2b2a0a0c68589b72e12032c71e42bf99ee1a320e5c07b039626ac7c182af1b762d0497482bf055e015403d82bb254e0c6c32d42bf87420c1a0e5cdbb06320aec18b82af00f62d04b6e8e310736575495385d71d020abc03d82bb03965c2415f82cd2cee42f44f393369d033ec416691b49b773a04a1f8dba96832d041574e8180f630126ddc2af051a0434087803100f601cc15d96dd2baa36ec718841708264a9c2eb839b016a5c246cf89b1131a084270fc77b2d75196e70f865b08b63eac15f90b686330c641574e6980de581a732c6850cfe1c62730d2df1909125624a84d486fb0df46c84309ad562b5c599430786120c1a462c8c525991c9e02e84528637003400a948304750abe157807b022a3012160c22103bd0abe039966500f630149fc807300f63014730803b2a820aec11d85d92bfa0abc2eb8e771dd23f5c160822108226014acf831b0e4d398615d807b1cc201ca1bec37d06ee0a5218dd6dd06365aaa730ca21082d38e63ce8e649c630c6cb21469d8fb20f3c1c14057883a0bf417f80570d3938be02b82629c1f525c2284a6180ce29826b5c5e126f927867b7921508ea497a03dc2bb00f61c8ca1f89e0982b1fd4c0f4a9985764c124f0c2bb00f61c8c07089e1018a4c14aff49e180e60aec20b48818a825cc2418c2f5070d1a769c282628d33079c4f044fd8a5234d2260cd350a5a4e52206c201040e56fa1e9ca3707262a621e8c65d0eea17aa18cc2bb28f90b2ea2c871b0bd508c600b92e8839f28bc1c98a8882eb11d423491e923e614448f6407b857601ec0e7817507a20b2c18c8c8f05764a9c11892dd057601ccae681db03aa38ec71e8a6f029238bc1608fdc87a3073c07093ed1c6257fa18cc2bb254e01ec0e78bcf05960a0417e82fb01d25914157c4c1058239a20e7c035050620c417e417585764a9c03d82cb00e6105c0ba8c8f052a09540e793ed05fe039468e82319c7a5b320e7c3170d3227444ef417580e60aec20b807b05960a0417e83170d3a1a644e894e082ab10744ea932080f70aec95382cb00e613f403d840d26d605549a68d6a82ab0aec039840d26d61764b0b8d6a80f713f471c8e3b25ba0aec95382cb083a01cc20983cb055e0f4c03d8155001a004401f8035007608c414a8c15076605d43a68747134629bc366814911020b342b38f8082eb0aec18c8e3b25ba05d40e78a6e82eb0aec0398413055e0ecc4e083d307a20f2c20e823705f2268c36d8175055b088c0ef415580f601cc15d841307a60f2c71c831909fa08ec0aa89cd002e0ab49749658908b1604ae242ad857608ec0aa8301041638ec96e82ad076629d41c386ff0ad62112156c2bb0476055420e82371989073e0a4948e80f701cc15d84131c7213f471d92dd05960a04128825305ea38f403d803f007639840a48a6e80f70ab403983cb25ba0aec953841d0476008430581cf00f63a047da407b80e6073c15d807b026a2cac53744fd85760b2c0398411082e0f2c15783d309fa00d41188e83052a30541d98e0f1d093056b9b8719062e30541c341758b7e05d41084e8389fa08c415d8e3917e601cc20882af0796105c20e825505ee3a0c3fb8e1689fb0aec71c8bf300e610441e983d1079608ec30581551d06273400b807509f93a1eae285a9097513f615d823b02aa182c7418301041627342ed85d700e6105c71d92a705960a540ac813909fa3a141d98a7517da4c84b644e858fea552a27ec41d046e0ecc1c38bed272613f4a9196de9d074b74165828104a238f47da81591d0339841ab9149059a3e8271cd43f057603847408035050638e411d4e8181c201cc15d96a9082d39fe69a8eb902fa2caa73ac13526f939963d387e49cc33df416690129cab5334ae2431986320c6c5624e4f9c9e14a429591929c9f463429691b29c57149c8074e1f9f520afc85a465ba1760afc7d842cb857651f495382cb179e196c4dace2b0529196e1658bcf0576181c11d800d254e51f403995990502455417e92dd2c8a3952165c2bb0c0e01cca3e95991c82286c3d78e4f0cb60a5412a89b5059650fc70f8a749c9f01cc15d8e410f4a181c11d800f296e0034953947d083a0a04a4b8e4f2c65395672482bb14de052471d4e4f93aa1142725d43f1c813926724902d1d7e117481d4e499c9211d422d8eb49c933acc23490229c4f40e4815845d1d79387e6858a6f1656417469a8eb91c3e1c9423a8513241d387e595905d0e4a4e5238cc71d0e3217aa707c7f50e7607d44e84df38cce1f926dbc7f90b911d1e39d87470fc9369643a8db6921f243c17e4c738cc217aa4ddc5690292062a4dac41d0cc20bdc71f4753827222ba165c41d0f4a19fc342980d0bd50af63cd87a50fc908de3a087530fc901ce15d82bd136a01cc11b860126464c740078da5137508de15d82bd260a01cc4da82bb057a4cf470f8e0f1be6255c2ec931c80e70aec15e815f05760af46398073046e26d41654c73857a568c11b89b505760af4165d33d268a37ca11bc2bb057a389c1658073806a08dc0aa89cd0602005c03942cb9c4e525c16589b505760af499e8c731cd24c742eb815526c20c0271cc1550601) (ReplayFast.packedGroup 6 0xe461cc83a307222c222a7c7430e6e267cc0489ea8a9b4b34944854d0a9e18a433c50bd88e6116478d50bba17611f4239933d231d42ee793933d08e23c626fccf250f0a3ca22ffc5ff2f4504ce09983de9beb32fc1a444d1831e13424f6d26b13da147c6fa49eda4d637e44f65029a052413428790569fab17947ea4e5baff2585472d50b78ce652ca743ce87096942ce34f97449fe712ac2e44fdd9fba448a333c66700f2031c9824d359756022443a4add8d4a3fca27ec349258658ba185cadd06420c2c58144c1898234d429584fca15705244f8505d8ff21fdc37b4b398ff22ce2570c38b15c11d663f087d70eb12eee82e8bbaa143180c67b87950d19425e7f2850f1fd542267f8913d06ae437a832c1070c765a9a82fcfe121de0d5c86b505d8642417a752c7f50eb1199e9a493df0ccd28662d195888ccf199c03c8d051d4a38649f5860b13be2b9c50c4ea580f256749f585d91d4937ce36786fa97972c3c1d18bca8cc7198c6f9433f867e0e1a333c3af076a01e4a6d905d08363404ba987f90cce419424d50838282062a333c6630cce08da83fc58109fd41ae32b8e049a2f088468b503b88ae40ea82fc30b188941769a4959d09694166aca8d9f0d364cda573ce9715ce0b361d3973a83970b3482c81cb220d4166235847122454156378899e859b0b3488f409989a61344a66820104160262822c41b0e2a33da820c7c727a940fe3fa8e289f8747447e681b320892d2e7e18321169540f69be84d8957f14b455f4aed84220bd40654adb95da2b6a6b1c5df0bb2358a50cc64b2e110e96b4f83a5143140e62ef85d90c8d3a9625d961101ba3a9281bd6972ef140d67f4852b224d40ae3ec87d10ead409e8818fe30a5a43c2422c4b5108a12ea809cea50975402e2879254a00f2f841fe8b509fbb119488a4fd7840607727eac5db0d193f1e0c784d68c5b1f643ed862c9f872d2c1858b7293df1fc44f74fb98e3226fa5c7c637171d0f36130862b07993a9e87d913506be3fb2384c7ed0e1136a643892a11b39016e6d4805a99b317bc66c460d86ba183255fc357157d053628c814c93df0e9c4f7492d86aa24b23c8c4030f21040e26e8102931301cc4c4453b842a14ea5bdc07325f12d765bd8b5c99d70fcc7534b7b87e62dea4ddc3a113751b6636c8cea850f1fc4143467b8bb219ea7dac7f31f693ede01695d285d701cc17543cf8dae0f3a5f9c2d317e5354616a8e4081cb03946a84241ab3209026ebc3cb0bb60b442ec973f056d36e611e8db8924715ac49146b38fd61aca45dc403117514ee0b3853a81671fcc0594cd78bee335a63bc3f91bad0b261648c768ff70b1c3fd4fb58c725eba5dbd76b2ebd0226039808895f32be45db4d638bca358a7d5d1d7237a14b480c41398d9e04e27d0c19329693e76a05800d27053e564c7838289fb144c27e920e8fd32f7c1d38ae28a5f1fa42974f938e320e127c8c39d07362cd27c7c46723093e368c58f2308ba46627c5d80d0aa13e0e16895689cbf397c8bf4bd397a62f7a290c0470c261482765cecb20d53e06876846d21c93dbe17483269eb30d0ca828344838712140e14f55931a15427a8c2d326a2601a260d39509824e8c69a4ee9ae0e5a42773d47d05290b2e16587e49d833b04605477787ee1dda09cc6cd02710f3e1e7834495db0e8c1c88aec9dcb6024a9d4ec187fa2d6275ec7db0f6d3a9e1fb83f516d52ebeae084268e171c2c20b4af9874a0e8c57c4adb95b60e4c5d74db980fa4e126c2c9d50e4d276610e89d89707078c0f280331385027e102809f131d02f61f983fb170502d605a80bd1b092dee1f383f916f5361620d898f004208440998386926736144998db923d611849094933af2e117c4994e9787320e940834e8188d64b6238dc71b0c5939fe01c92ba9c9b5d3c71ece3d08f611bc8c74e3d9e3211b47934e3baa521d62669c5d727650536013814c989743c42398ef0980b38b486597e895cf2b7c1ce8ae695b343fc778847521e12a6687f8ef104e641b2161c2c300e642ac7c54a1ba5be31f24d5c9ff15b10de60398daf058a37a2166d13308da442a109c5f30bde44420e5c477221d01ee0878e8080e7072cae1807b19a60de416680732b3201ec14282bb301617ec0e58e9705fa0bec109895d0fb6312c10087ab0f5e38ecaa081df14de342c73f86d91d810de615d807303960b3403d85fb0cc2577c3d288210f3659742f58285180a525c71d87af14365664c0592ff1c7e2a6439e856f2e6229bc6858e7f0db20e0496e8e3d19f605244d5431b8cbe135218bc20b06f20c02166c07b059a0aec0af42cd80f60a3c18d8e9700f60a14a4b82bb00e60c5c320965504764a9c006800f26f20b3471e8e4d191e374c1e594429d4b168ca0d4e8b883a0c0417e867d01ca52da18dc07300f60c6c18b4e53896a12ec2d195c4862f01ec147807b0576595474b8317050a0c04074949703963a2c9bc8e53254e0b32745c2bb00f659547454e9783963012745c285168201ca508c52d14213a162fd82be9d07180498e4e81821a4ad437e4e31ae322b2c0a58afa9c4f17f43cc97469b771804a274b41acb24d3254cc6612bbe286c4e087a50eb526ae713852720091de62fd92ff2f7a1e943cd97468eeb1f7c3ea875a863719049a641cb8636072c08a465b8eea1de44e5431b80f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x88405a4f5185ba3d42290c6a70a4130163ac8c049c4f1e8c713497d8faa25f24d2c10d134934be0fe8d2e890300942404a0b87ca282a4aac3f712a912669f9876f0932370a53bca77186d3df67d381b9036e3df27e1c301121e081c9bf4133868e04cc1a24e598c0e3962219c4331f853e9e801917d036a3e9a2aac1270aa948be044890f2d294036330900d27c948b604482fd2d29178e3fb85a50bc5489e03996b8a4430944b675021a04246a28a0d227020d35ee3e98d7a9fc70f441ef4f679fc648826b7cd6f1ecd3c867958f190a2a3c827fccff9228148a601f92ba9feb438c877835521ad3f8e7f18ff506b2440a7f1c35b06ba3f8a1d0c86f0742183a913c3a715f5488e1d38acca443438c877835f1fc1486e65f8342a433083c3f184d4a3db1354269869b08a540d6685833e9fb309cc7ec4ceda06a4482552cab309b62a92219d1ed0865090e1218ced17d148568958fef0a3244e282bd05724ba14649285211a4623dc28dfc25313591c5e38b816c9ce70a4c333433f867e48443334dc99ce637248df52138022555c2f09558a4230a3419f46f38de60eca907c4a3119940ee236903a89af039c26b520d8e0e0594b68520b88320d0a904c2a5115d125601080e70929481e3aa8f5ca3f70dd46d5433fadce0cfa882c2d506e93c36bb68f0d08e660426c2cd8500053c36779846722090cfe16f833e93c7116c786433f867e0a3c4f1864a9b0b0ccc2398d26867f0cfcbb297610d1647346c291f98ff23dca6c2c86f12b61bdcb4d86e30e371c6c6c2846d08de3dda658d6c3196104a609481e486eb2f3c1ba433fac660744074856f0c0e0cfa074d7e301d203b4227434192ba0d0445751b1a04a411c23a8eb686eb46c4c0c85d706e947de5f683b2a3e308042e44f5d851e192a722ce451eb90266aa88098a3db06dc0dc8f7ea2a31e543cf9746a0b706d40dc901ca037406c8ee905b06a645b2457c8af05f53b7613682791db9406e80d835f06ae454280dcffd06aa406a8f5d321060147a65998325146d476e6838325158d475611185b129494746096935aa39b564c4ad51c98b620792884d1092226144488651c7af72144cbdf412982b604a40f1433f85aa0cfa122c245192507260e492e0a37332149668daa989f31041f28c4ea36b0f945a751b3a02e407423a8eb0a3632f3cc0c895d2f820bea8d7c4751df11d4e17d820704161d4a6b2c2070402077219fc3b5076608b41408d65067d141e2839108a3570bf44ae82fb0fbe1f6c457812b2e29461645782fe9e8f46840ad898f02560e1a19fc95d05f6082c19f88ae83a33d1c0e8918508e211f47a1518583a248042398f60a12b10640cb4d859e9e11ec90f4b2587ca0fdc59249e38eaa353421c40e781ce278a224c18f08911c6e84a924c8893112438d4d478666000c23984711a8d16164bd91851b0a1614bad41d188f211ac23b8f4a839307440e48210a343003caa44645acba19128cec9930f69466ea4f92850daf1b5ca6943d784220f5c6fa5199931e0e1a690c76f1a41402e5de89ea9ed72f5c2f48a5c886f496c7b54435886a10da7b5d20b0a22487a7a2d2632432145492b4d6f9ed63d142888f4e9a834b449464cbb87ee0f9465d4435886a35042938d6e9a8310d480592168dab2c2c1f58b1687b7563caf983da886f350421b921b0a1249621edc3db07b21b54b695197a482492428a91fea32b14448fd505188ea49826bdc7d90fbe1f841654d6f8a22481a656cd6f1af52f265e483e916992fae9c893a120a214548164bd3a92a5df48f98469243d2ca65f58b29020d0e561ca839d071632b2507ca0f17a54616103820f1b0940868c3851523410e56083839518e93fe6810835d06a23fe2810d021069e455a8bdc02f00523ac27cbc9930f65391672280fd01fe3a727aecf9721ee03ec7784e4f9c9e09d41348ecc99430044b564b358e265b12596cb35073a2c3a558cb2d039d161e2278ca12d8914d65258ab10b2e2ad2202c587080a14d27a9d17b0a2a3d7422b8f52a2f7414c7b25177ad9e15c27c6caf91f1945be22b8eb4a1971c448654b2ba6fa2caa8a4d1751e2e11d48bf514395920e4c5ad5135ab0228aa887d6d723721e248d84baf8fda2eba334c3d50cd141b688191010f0a43f2727d06d04de3bc20b8c1711c9d414e22b8f5a96130dac5844f7b9ef603ec7f44e4f81d6414a715ce4f200a38ac80a50c1acb24d0a85ed0e51dde11bc87450bb86ae450a7fbc02d1b7d0dfe32b8dbe813f0e041bf87190416197c04f4f8f8416027a7c5c7710821361e1aa835f1fed138e6e98390860f0c1c2f584e31f151fa6bce87e8978f11bc8d14af9a17a3e3c78c4adb9b0e46fa4ffc03b27050e461c88bc6935727fc4d583e91649219699e9135221e2be43fc8b3915b61aac4324af9a21e2be4860910f15f242ea89ad33d0c9634043918bb6978f18a45e3513391c6105a3bec7f70f5e170a334c6690ef9152e2a58e74a19b6064866510f82be01cc99e92689e8311f47a050e788a65f8cb3550d58c3e1c9a432c8650e463bba867d65d0bd54336b67844d2ca2189c1c243038d3e0c0a865c71308a53d1e92290cb1eda11b47a350cb88f611bc90950c19e464bf48d7430381da0c0a85fc71907011996332866925911e4e0ca879295c301ccc0149eb843a5d5a314c39b15c1) (ReplayFast.packedGroup 6 0x167e86c90f521e243e42cf90fc8f1b1d3499c47279b46517c6b646b380665ad2278c5db0bae3f42000c6bf0012000428a84f108791aae0f394fb295910c62188bfe8d370c9427080d68d0f06549e94579847a01f482a4539913a1092273c28b292d133611e94968033006456444418e2a328a18ec321074610a20e0c899105e01de0b38561297100665b3801916c6158403b801916c6059c5ac831d0736070203bcfab0d0e00645b1856100ee29140b394b9105e22644bc8b6680ef087400c8b6316ce01dc5a483a3064227ac44c882f02ce1584bbf4077843a00645b1816700ee21d4128823d16b6450c2b0870d29d222144708833177206345af8063282900662668b690ade00646808a4480332d9c2668b690ade1c4c3fc807701e2138403397a50b8625d410082030b2213943f2832500321d8c2c18b5f16ca1354241857911de23cc40d889f114227ac5ab83892286488491b4019930600642208c3922851336266856b00ee2d9c3f786351f560c941908a45169221d411e825112962d6a269c4a52ea5133626684e716d6134c5b044e796ce138486944d38fe208741d38429113224e42b586df10aa2d9a266c56b16ce18d4245c3a72015035e10d80670ad61fc41d394d127dd01de5b384cd16d218d403b80890d1e2b2410e83a7018101de2668b6901121f8c3ea868f1336266403b881716be1a7c5b38b5709c21fbc31a8a45044a1aac9e0943f0ae2168c2ab8b610b222dac5b286df0eca574435987030e0e1c04337867116b6212c0b988072c5a0644269893f126e224c98c94032a5e122c06b8b4289a713345b487d516ce13845228b61287e2dac36f86ab0aae18d456483a70e6113363f187d5103e2b2440b8b5f0d362d9c2708a45044a1aac3c693c101c650fc50c84cd0aae2d8c5b0859116d62d94269816709ce1104393853903222374475939c902f136c5b345dd81aa4c342ee8816903f2b24044831d28f11a1e1cd8b58899b2b245b0849116ca1a7c5ab8b6701121f543ef8567099a23349e085c90ade29140ff8b6312fe1fcc34384e100ce139c5a48b5b1df244742808f5e899b2b24266869f16ae2d9c04484a50b5e2dac3f588ed0c5e4a7452284e101a6086c033881ea53b4f7cb3648ed8b5e2dac2488b65093a16445b08ac90ace132494e893311da15bc46b8b6309ce5a645ac529d96c212742d7893316d615bc5b1848309222d943b29474a53701bc33352938cce0452948c66702314a3e33396e6a50f4f7cba98cf52b2949d61c086cf0bd50a8632b82a089c7138c573456586264e642b24e3f872630ea327c64f062655f230cc0891c7d013630c804c9d7b1f5475e523780f2219270dc5fb1c364bfa918c7c912b534f62d394ea86ef1f941bb981280b70bd402d4cad9a7a32b27e1c3572d110f5616a8eff05aa181c147828d0502525caef92a70476003c0088dc31f8648c420e87f707a946be8d791069f87525c7e19231811235e21eac3d506fa1f92819c5b503c93d5e23984591ead3d6e3fb85af0d0a46720bacd6f02ea10da787cf0f08ca11f47ad4f139e2640ca8b3d23104f209b47664f0fa46e119c7bb46c5822a03140ac86c49853309c31a8c289d833b04787916708ea456a3d2cfab0282092a362c28f0d890246048946a85971e943cd82caa4a7179c8d9c7c5077545a63119310a27f1c4cb09513997f60c4c61b46c5822a55043624fab80e6494a362ce75022a0a04a1f80c7254e031405e86c51f5649d456b91b28d8b1b1456c4e75a87e045416e91688a87150c73a51378f121e2c89f4ae9a26e1e1c89c4669a8aa19a43f2424b80e62ba2026c2e9009a092a7c1cf83082d492603992488d8b01cc0448c2710ea1b12941c5b503c549ce3a497d4a4d70a049a252678faa1f6c3d9440780e6101a931cca92f553ae63fb87b28ebf1d743af86fa93ab27542294beb97d609e475c525f8f2e4f8a326c36b0c99283e3259257141e40dc8764fd99fe23f64755525d8f0e496e32b86e8a4b33f6c84c8517211d495eac897baa4a75a3c5b35251880a493600e841f2ec5492eb88968d181549263628c26a48b017c010518da31a142c8074f8b8f623e2c3dc50fb8bae5f5a76dcf7504da3b6a819d13b1eea09ac84e4ceb88ba40ca4edc7d713b51ba62fa86e8817b33ac05e50dd9e1a54749344c4b989643ea760cec11e2211b47854ec188f611bc8ae40bd817a3b02850c7d90fa242825dec6351779429e0da85a0925b43f489c913721ba24b48535243a38a45341ab9016a48300ec11c523f84e644f291ec7c50a5d48d60fb8100a267441c91a911e8d33527434c477d8efa44ca91dc251292d02f61fc80bc859719fc165520b81125a5420e87e49b23482c6c852398a4e143c897415582aa0c02839c27320e53e1674c82731f0948d62918fe8a313144c8c44f659eca3f4c07c9126a46727444e081f4a1af00e40ad4fe1a1ae438c1a98fe0904f0dac4134a4d8b262932918cf3b04d6422a911d223020d400e07c8f7e8aab056ca8d85549e8b44ac28a9138886f10dc7a24f8f9f1e032a7a8cb271666137c51b4e779ea256f2290c26b0a4134be1048d2e853f09b414f49ed8aae27b2047c1a1011d24b6162892c820715840814c1b87e6306a59ac7f916692b863f68ae09a2f030c68b437d8fa60df26bace771ae9012e1ab804a816b)) (q (ReplayFast.packedGroup 6 0x2d969ef81ca964b08741fa978b1a612ba675f846d1d652b6680b846d203926860f084af1ac9255e9748294925b1f3c82b414f80562aa40d98009029d1b5636a904a8f1718045b246d58daa1e2c81846d5b0621b5240bc2e723711e2e237846d1d864f7c83146d5a0c6412c2368d0b2061167e13386668a870a0c33343d7964a1b520efc2070402077a1d8c1e500310dee301805f0c56114c2a284511b5a1d1467b85eb0d961b3ca2c869f1a65071e0ac86bb1ab105d6366854280b741b489b8ae8809f435cafb92a7038e2fcc0eb944f0bb2255c02d9345009e525c00194511b760a3401c951b039a175c95a93612ec605d4537404fabee513c2ec81c712ae016c9a28003009e59620e3d5f728a255047a381d703aa1ee46dd9345254e26840e3828121ae04ac6e88c0b245a2b620e3d5f728a24a9caa08dbb289e176c7a381d703aa26849a2965906f6321caee8003038e073493887b9035a17642eb80392a363d64716928d07ae008409388d104ca2f3c24d859f00e6489c5379683076235bc23a84368b3f205c4968c1722021e2c2cf43d781763d1a1bdc003038e073493881d5007237446c394d31c1a0dec04683d6990f15543dc95dd190e01ccb4191489eb3075c7748073102e260a4d0cf4701765504afb93451b76000c01c951b1e8e071c0e6935f05060a340ea81d7254e51444d08e0d295237447ac8c7d163a277c93182fd182e5a5440b4f598f7215546438073234e30da7a3d5f719424d6a7a2d0d922060d4487145079e8a141c8854f458a1e146c8944c879fea2efc6434f159fea3ae61a6835b00493a361d983b51cdb0a047a34e3b825603249ad4e1d8baa4d1a6c2d4611d7a267a5f2c28d2ec11f263e488d1074121363e987d90fbe2cb21d8d175229a0d448e240038142000c4268333077a2f946c28e3b1cda129470e92d70fba106420e82e11d720ec4658969b032e256c3728e248763373c6f68dcb1b5e37a46ec85f907721e1c1d84e6d818e387671d84af1b0a2f9400187dd1d72425471d9775109a2f941998003083a389470e85152492373a71dc7d7040617226c2c2030fae075c2e44d0f9bda14546ef4aab86d62aaa5f2c0a1109a0ef416e8be496d30ee461e484d8fae080c7f942139d1a1e1c7444003a776084c14793df27b221349398333083610740018d8508e648c4695484da7be2da4a284213a8a20b8469f95cd0072343c645821301860562109c41b250201f420c841d2a36351c1098def1c22384c6d995f91b99084e03e87d708361f8420e8c7d246238ec6f28dcb1b5e37a46ef82130c260d344264d478836107470092311b9d343e9dd807d047a0a54a9f93d91a8d342620c841d24ee31425f2cd2304122e0e0ea870a8aab443c8c1917d0f0a46020eccf1503b20314110843f0bae155468480552cee3de40cd8b832c5a127490c4555818a10fc2ec80332bc216c460793b729fa12dc3ea8e191a1d076678a843f0bae07641108033278256243e987d70ae22f9473685549e2b08c4ad94387854a0bdc3ef822d137d02fe8cc8387017e5aca77ac56720c1067e20c81fd040e067c9144edd836e14a45bcc02f16f13a163019150809f08c454d804f24d934ee2fd97bd1a76190a3f1c7e30faa1f7c7424e8b81c24a4260dcc1b0a52148c8984c1b9fda146c7f74c0b98363a2c60583e7190d3a2e3bf83fb2d05385e06485ac9b0f067c8cd83d89a771d3c39e8e849a6b1b141da4d2fa2f2474c39291d69a2717e437641a5834a140a61cc65725ee375249dd46f12752ffe35f9604977324ccb3b81d088f3118c77e445f88be11e477a4b6b8c1200f25b4c159018604525b2c285143d2a7630f89778bfa55ea408c35d1421202e020942c8c2b180cbd88af50e8e5f4a175cd1307010a2e145866684774b7c229415f8e2a3a92012cb6b02be0aec16f82dd05a245cc7d290e12162195c11d8f15004a03e4aaa880f102a4abc48d820d2cbe0bac83e82e716d245c211dcb6b02be0b7c8b982d12162195c16e8fa521c22d948a593df22e20924175907d122225dc957861482bf2dac953915f02be3e9418c8bb922e1057e953915f16d62d948a5802d17fe5954300815f1b760a1478a823b200241f400790e100e6022407c8d3b08e6202c8b68811015a555404290b122ca19ac15a90bf1d1621d454e4bffa2e24a9c8af8bb988da45aa5b5d15716ca452c20f90e096d30a147ce4b67ab5e01b25b2cb5f1e2a2d948b8828f2692457c22e847322c62d848b64b6596be3c5423d916a96c70a3c9c14b618c020a3c30f957496bf0a343334b5ba5c2013e027800d1a5e07349af43f18106217c408891526c602c41f88d6c96b30a343624b5796ae3ddc7a784711ee12d5e5ab847320a12d5e90f847d242d2d3669a956c96930ff41fb8b4c96873b7480f48dda5ce538c7ac46498bfa1d2446e8648965b1f942ac9446959300fca8d4a45810a4ae4a2f944a9337361cb8e90148173468405c4999a2820e741cd8b0493072cb47c883a7020d252e3fa863f0c823e5a476c8ed2f6d24fe5d2895a91db17f434588ed081e5f543fa863f1326530a49bc6ef139523be1048fd6909b195c42648ed881e0324bdb93bb206523763d087973012433a396c7f10e59221610f8100909743ec3058e16903f1ec4403876d0ed6272a40bd10924723d12403ce2d0f61) (q (ReplayFast.packedGroup 6 0x80c10482c385c207743458196841f08ac07b8e211c46223408c82e10902351a08cc20f04062444b2a811882f7000c07b8949058605ec7108df1111a12044638e0082f701f407b82c305d201cc00187dd08321f5c20e875928a22fc40bd87b50b6a22023acc07d01ee0b0c1748003052e0b943ac87b3867e107c7084759800610742408d090d160fac65842c3929201f420c841b1bca373c6e5888d0772209c6e6422b852e03dc3ee87d70cda08ac00182e5058651444a487b302f637946e78ded1b96223478a892082f703dc03e8419083a0ba45f88bfb07d605ea1bccb4f1afd08ae336829701ee01f420c841d045622346f28e211b1e0ba43ac80a1077a0de46fd422b8cda0a5c07b807d0836107411582e90eb202841de83d71b0638046f8836b069e30ea1ebc07d05d2106420e841f1b0237bc1bcc35316d108ae33680f70832106c6f28d7f1b9e37349ef83590456349c6e5817d072231f4aa6894b07ad08ae14b866d1b9e0de419985f700fa106420d83b906d6047c606822b1dba0b944398de310be12945e18dd88eb301cc07b84190406082420e82e503ba2fc400c83e902f73884240891081ef0ccc3ac80f702f6222c240891105be0b445084b09911a36c44638db29423223420d841d12b6183c9188d5f1b0236cc709814902823eda488c41d2d29231e03e841b083a0dac53d488b8eb222340bd80f70666573416e888b065a3602445c32d083a38542969248865b107412580730836193a0bdc0f71afe1d641f1807d08360cb4050848102f6231c6e5888d1b9a4f7c1a7836b1a4e222c07d8a88918f0ccc20c8d951ace377c6878ded024217e496988a9123a231c5bc95172ee1231e1ae888d1b9905ee1968d7f066609046f481b102f636546ef821d267d05ee6e58d7f00fa106c4468dcd069e05ec584488d851e5482196c3191ab503de0018759065a25246e5848107c60ccc03e841b28e24f7c6e68d2706d611bc07b8a11151103de03e80030eb20cb46ad95991bd2180499482671292372ca388dcd06d6513c1688daf27be349c0238247066610ac32b82bb08de00b41f188c701ee15944464247848e597a463ce05065e364a196c00309022524199842b08361074300959928e2513c9ef82d114f6256c4638ceb071601f46f78db3065a34aa463c07d2a663572240d3df262d0cb619684808eb30ccc463802d1bca01cc03e84190eb20b7c1688e891b8e17dc1068861255e204c4888da32a2e35b23acc8c701423794039807d047a106c20e8b4d1b86384414a95d70eb2208a6e1c7dd0832083c3eb87e12d7e1044aff920a918f3794039807d083210741de8d731bf63a446e382dd05d2231c5f84dad8a5a1832675c07d1cd637fa508c21f1115223620d8b1c9117106c20e8c3b0aca31ea441c6fd0ccd1e061a895268e0f35ec7aa46eda4820b922a6c1ad02b10f3601f874d109a3a321b8c54d079906be296802f08561b0408f86ed26a628445bc87830f02228c4548215035e046c48e8d391f86549c0b294070e0e2234447888b110607ec4a9837100fe19440254ca19eca03ec07f8f9e97870b141dc808b054124b61678a148f9f24b43e7852b0a2649525c7cfc1036646f250ac7870bea28525adc6ed0ba61ba25a7c1b31b9d2c2e89e86c121bd2ba68d88ae921a12bb65a78b8f17192ba68d8847b15d12bae575846f19d52bae8b78eb68ddb17d437693ad26a5125e9b589e7092e3952490c7870bea195c6b68911255e046c360892094a3038c112929093db14d452885951581270675f8f111f863dda4bec01d17a60d7c724429996162bec14c8aea921f17ac4c98cf70f6d13ee3ed84a509f6592a440c3e90031091e94b824680f7000c03d487b9d164ed2000c5f9000120860018b5a8e7b17dc977431d843a0c72343c5950d0d0f560ff83d48b0f1fdc4fb440f875a199a047c40f011d153e2fe854e86fb1f7c1be454ba6f2161a24cc41d15d90f56105854a85ef27b481442b58b5e5ed20fad0cd2939066e11080c30226103c94141138336044a030c1f500c2208433086851af61fdc3ca87e51ba215bc30c86bb0df202245e186cf02b20f548068bed05ee31f414a8fe1121d07d63fb86851ba219840fa87db10f60184919857083eb01843fb86851ba220843ca8b2c80c318642d787f70d0a1aec6e888211b0e19849ed82010e7a1ed4030903f138233d411b920b1b5a0ad41e581f51346439c36d8499093e4462030cdd10d0a19840308d7b0ae101863fb85af1ba2186439e87b527b608040ff86850d7620846c387e5241615c46d683cb02b20ad44d1869f05ee2fb436d888100c20ecc63e895720be243e83290ec856b1984a6382b513ce25f239ec5af0e7918662d787f70d0a374441086190ade5d1c39ec7711b5918662d787f70d0a1aec6e888211b0e198448787ab0f361de4b2e873d0c3219f46398dad07961b6c24c849f13ce1a7c12f97548933126427f8011194252f26d6c86d26d6370c4bec00f2979243e9ed82010b5e1fdc34288210cc225f470d85e10c3e1884b2e8fc70ee2243c6d64dd1996e39026d6c8210cc24f94bca87712cba386a312c6250529361e16a8e4a97a315140744b4996922f441fa8b549a6749ec2f58259068d321e7be8fa71f5e06cc807487b8cc20ad4007947a87ab2f0c301866107aa21ea60bc2d528f9) (ReplayFast.packedGroup 6 0x229c48e8915065a550c76f837985a22a641a5c35f14290cb613382330472181c78193491de64d4c45188a9123a229c48a834b1df60aec2e986c125563bb454c92e705a20edc42d8ede864f099c78093491de60ae4b39803f2b420cb478183331f0a4d4c45188a9114e247448a832706970aec78085f11d8e184c35f84311dbe0b4454c87870dce18dc2e64337a69249a2199d5f72ce50cb67798515064f546c77d42b99e0a48fc83c4273a0d23bb413990de81bf037c120825507a1091e14084f1047108ee00185fb0e861cdc31f8cf713a20afa0e6d107057251440e682d1065a46f20e6d1872776099ca2882bb007e43240e6832d237a57340858fc12406091c7a1932501f23dbc193908d05ce2bbc900846923ce017c3158dab04761b3caee83b720d5091e14896012402092484641cda192461c9dd8267007e07348de95cd02163f049018ccb28b60a448468f43008e0ba4123836906d64a048ad432d85720732161c9b304ae068a15cc0030c1651c41e68c8b03a1073620f91868073000c01c804f017e056c0ac81cd25690ace56d82b308ce116479642b3a37611cc797429fa55e213c14f42b18ade03a2155c28527350aa69ef96e685334f7c08a42539a16406480b846f15b24f7c758424185460d02115c0671066207491a94b8838706b41cd814103860442109c4dd09c2331a107c3252849082682e85c88407010401c84ba83bb01e4bb241a385560aa47dc411784365feca5c40e585460f64103893a81bf0a8c07283df034608b401080dd84a622ba05fc03b135204ac08680dd0402037c0ee86c52ce608e42eb887b075e34d438a80be81bf077406380030402080c01d89a90256037c08680e301c2081c95393431b76045c2eb90c725be1154928420381c2327c01d89a90256081c16e8b8283bb031ca28417b9e2a3d120bbd12321d2449cab08fe882330a147414117821a4d149a1860116b20a5207bc7250da902e6a9685db2a5502c658d962a815310bc042880080fb157467f40039a16000c19980b108da376a001c0b10c5e0ccc20e80a90142000c1de807d16be02e416e80f712b611d47388d2906a6347a07bc0a901720b74058807d2a822d7c1998419018611d46a58ba91a5902e605880a90142000c03e8b5f077a0ccc20e84072b7a11d46948d1f06ae353a03ec7dd0fae1f8405c920b017202a40508003077a4b5c20d841d05ba29ec4ad807d07ae35f41ac8db280fb01f4700836b1be102e605480a100060ef496b80b1022e0b7406182e1017203da08bc0a925ae01cc058807d083a0cb46d982e91c161abc5fb40a9822e02a207bc41b1c02388c3538b1c8153107420c80a92aa255cc05880f708365a5416884b912b648c46a38e130d4e56ec1fb85b5196103de5af841b0766107420c80a92aa202c403e826d00e6184c19985f30e4255cc23a8d4b1a6e1a9c39e89130c7902a620d80a9163a0c4c20d841d01ee38fc57d40f7883610741c5839b15f902a608c80f101ee02c403e826d066636cc6af802d015209045cf8e128153357c041807d05d201cc20c841d1c0205dc4a48def304e0ee44308c3d10260fd405441779c02357c20c8203041210746c081dd036656ec5028b6c823303dc08c80b10666116c20d841d25d248c402a8e06823302c4317807d047a107414a9317060903de058833316be03dc23a8d2481ef2d7c03e82e902f603dc1208177023105ee058807d05d2184c19985f30856106420d841d262e256c6848a7b065605ec68d8d4b1a5236f4945417b816211d41994177816218bc17286072bb239c208cc0b10c5e0ccc03e823d083a370c5a6828d1ca103de0398419083a2a9c1f1833f05c902e603e83d71afa36c46d98353155502c607b87dd0fae1f840bd80b10232371c96b80b9022e482a05cc177066603dc0bd80b10232371c96b8d73083a1064aa88e5d00e655cc74480b90efe153452240b981ee05ec0588119083238840cb833301ee05ec05881191b8e55cc744841d0832554472e92d71ae638840398203035a2914109833501720ae20bbc0f702f602c408c841d0832371caa88e5d25ae35cc71080730666083c6c781b32ae63a24522877f032d046608c817725ae12041158299111a252470088c71be10a6611584811b0610744468e01118e37c46b38e2506ba256a115c22b111a120420d841d12b62e949188d808457120420e815911da256c1fb8cb082ef04646da817709020b9458489490eb105de05083bd018e2c22058c17b01ee0ccc03e84190406082420d841d1bca373c6d795511bb202c49f28d2305660ac46f48d5b0bca006c167834b1b9605dc1b58dcd28e207741bc801882ef0b3c20c841b181a0fa41f58a448163107420c95511bb2373c199807d057608ac0018d5b005a02140bb81ad0162203c40a811b0ffa246c4a4888d2ae6372c6e68de906d60d3432a982525560cdc2b98ded2712377a0bbc22b28e2373c115807d1b9a25240bb8dca8457083c9ef888d1b9a35fc693817d1b9e10644d5868b0b5e276a107c0c911dd05ee07b841904060824115817b041e37946e78de90586373c6bf888d1b9a0d6420c841d2caa349c0be8298841f05ec07b807d0832080c104841d00e60ba410787b317e20fa41f580192b9e2fea3d9c20f02f608ac07b88270f663a22413c88d0eb2107c70947598832)))) (q (q (ReplayFast.packedGroup 6 0xfb412942ed84362c5214ec21d05390ae60e897a308710ade13d802506be3fec75684751ffd09ee1a983550da901ee03d8666849f003c12740e58812039213bc3a72e9509ce140822f045a0902137cc8f04a20e1c43a426d86ea29c2127c01b241108fec0c878b2c6508d634780cd303908ce8df89cc844f1f344fa4217a9b24f5c4dd415380220cec7ca414f800659746dc829481f7065c07280bc80132efc576400784ce199c13380fb00e6089c0a7802d042e08fc003826d0012566c78986a726a65634451837f1da2046c76282d12ce6521411a936b1d522d0c6eb83b71f863b22004c0fb000e09b411385f3047e085c0a7807304ce459c0048f1326a622b445488a7102a247448a832716864eec75482c91da5002607d800704ee3b2c113843b04ce0eba003c23f042e053c11380fb04ce3b641348ecb0466001c76d8eff08760cfa003d1671db200b4050807304ce4d4c45188ad109e20a440a826f16864eeca888ebf1d42004455480af000e0024186832302a63fdc1a985cf1e22093c1b4914e84df4d4c45389151152247445688151146213c016807304ce28541388c7925560d5475f8323061e173c7889329015a176c003928506d2093a119c0fb047e3b6410b814f044e099cacd8f1326a6228c957811b041a3bac1689673290a08d411985d91bae003cac289c0847f085c113814f005a03ec039826704ea09e407c826b1d9609bc5a19485047e566c168909d20ce57a49a9423f84f209ac07c823f1fb610ec039826722ce06cc139909d152a4d4a139c33f290909be07d827904d6089c0a7821701f209d4765823f1fb610ec039826704de459c13883af213909c61af878716b509be016959b213a4d4c45188ad02362054aaa956f20ce4244168936b076e0f2c7e1907a847f00b403982672b424eecb39909d16864d4c45688a7102a2454aaa906705a2459c63c86ad2125085e11380fb04ce085c13a827904d63b2c11f8fdb007e4eec5a185152a36426211fc43b027614b4291925916860bbc84d4217844e03ec10b8ed904d23b2c11f8ebf0a5a148c28b8b431eda0bbc7b4423f84ce00fc9dd8b430a2a546c7b44217844e03ec133827704da3b2c10b8ea9007e4eec5a185152a363b5210bc52d0a46145c5a18ed705de3b520a7c22701f6099c10b814f04de09b411f8e950a5a00eca888b4284df053c113821701f6099c751803b2a222d0c01c852d1d7d053e0a7822781f6099c113827904d64d24847422781f6099c113826d26923b3a113c26726923d2a10bc0fb04ce053c1139167042e08fc75183331d7d08fe07d826704da3a541998ea8844f03ec133822704da4f1c74a422784ce4f1c7514217829e03ec0398267042e3a8c9c6803b1e2654445a18c010f0e496c7754217829e03ec03982670be609b45098e95114e4e3448a8c011e264bcc762414f81f601cc1338f8904f209ac9c6803b278e422c84e82332a2230045a190670f0e195cafb86e91fb503ee1338217269241bc13d80fb1f3655049e38c0100764d1489d8a992152544415d865705721e1cafb86e91fb103ee13d821704ce09bc765934901f60ebc89d40fb844e2a6410b827b20ee011c133934920de09c401485f7059e4d4c45188ad1152229c4278829102a247448a83f1029e3f6401f93292776176c15c8787125a4aac2e683550b9e174c32890df0dce4a1409587ef06d2093c11f80fb077d08fe40a9303015d053e0a781b315a1089e050827b20ee085c133934920de09c4acd913b26a6228c08d822704e642a45bd823e84e7099c119800f046a1764b398fd9290a09ec6eb82b704e62c2c84483b72d0d08fe9a988ad102a00a40349554844f4d4c4538915115a205445192af0bee011c1138de7005210ac15d82d12152249c42d86572cbe0dfc6b687cd076e1d9c176823f0fd6047495489030d861af41a490de864f1e1c95585cd0ba618dc373427b842e099c9a4847520dd09c610b826f1d9609ec7ec852d0a46145c15c907505de09c213dc21704ce00fc9dd82b90a2a546c138426f84f609bc83b4271a0e644b210bc2671d8e3c041388ecb26923bcc1938f0527763f6410b85230a2e3bf477d82ef8d9a358210bcf0104ce3b1c1388ecb064e3c14a429349042e0cfc78142179e02099c76383271e0a544401d8f85290a0aec01193bb1fb24d2477985f326a6228c45688a7255e205448a82ef15320b4476f8fb710b60dfcb2f95551ada336410b81b50ece4d54069881885df099c9a48ef326a622b440a88291146213c45394850576544401180110be6184c0d983f1029e2aa4057821b000e002403f8b7906a63bb48a78369049e0cb432882ef10d220742368108865b3fdc23694411ad10c9e1338f0126923bcc36e83271fb214b4196801100763e141e68f0326a60de445385d30d7a1b0435f89151dda3bec1a483b710b63b7c6a28a9907a30b3c95543cd9e02099c76382711d960ef69a483af867e3bfa1bccf010dba0c9c7ec832d00763e141338ec726923bcc29685f30856184c1139353114622a4453811b2a86240c48e89151dbe195477b837926d608d41db8fc31dda375c54c835f12590de615d8378865b099c9a48ef3047208cc30382bb1e060cb474c82d305ba3b7c92e8a98865b099c7638f010472181c781823305764d24779852d0856184c9a988a31152) (q (ReplayFast.packedGroup 6 0x23e44549353122e16dc7218909094660b44af4181800a16dc2dc87210e921d2c458894f0a3e06042ce856d11ca23da0f7c9af077d075e2ec8af509025f4a087c5a703420ab205fc6c7024a2e42002c005119224a40f780bf021e24140eb896d0a5a5dd44b841d7800a24a425581ee821f145408740bf83de001449480bf021f12ac4b640bf83de001449482db122e232405f896b005217d4087843c817f001449481ef11920b6c48b80bf12e24b4c087c8a30ffa121c2528908817f0014494803b03de075c02780bf021e0e1a0f7c8c905b6245c2fa80051252257c0f781f912da589c2f6890511ea23ec3fe88a9090e10f49698909005225c4049896b009e04b444141f9800a24a44af81ef05b6245c46484a1305224220f7c2db122e23243c285f5000a24a4293852b12da25c46ab89650942242433a86a712dd001616d88c9122e00144af87851096111a002c8c905b6245c24b844703f224143c488b10bea02842db85b908764b4c2968859114622a42c08851000a046c48e8ce112a215041ab8d392a4e22fc0f78b30892f232416d891703f224143c488b10bea02842dd85b712e204b4244803f0e5e0b3c3c3929f121212742c0885120fe25442a0835512422534422849709ae53349338c6b12de166c681831515811e26685896d0cef11c44b2847327be25aa244c12d2ad507e60fc84479a1625b20fcc02d1d1d07be1cb856b03de07e43e184472cde539423494b0888f16ec2dc844685b721344b6887312e216ec2db878905b6021424488bd102a23242fc88330a2a00b4482896f00e619dc6cd896b035a2af216dc2db12511e263c4890890e721343c482db10b22322434c18111ce15b2430c8a9036a368242cc929121225b42fc852d106521363c482db119218144948909109a12a44af484d8b6e390c45c88fb2a5a25c4295982c8f130b6c46489290f12127c4b64789909a16dc0058527109622a43c488fb0e5e16740da959912e12136251895e909716dc00585272f0d19de0428e43259619da419ce431166598a2cdd29312e22414a1e951a891f15bc3fc89f285b7232416d85b7094e12bc256894d121225b44af848f0a4e22e43fe88fb1146166c969878912e21fa6acc872e85b725bc03994c705b616ec2db84a72562308443684af27e5119665d8c8107d6325a0abd27d02ae11c47ab415782ae119c2328f4a82af3d048f7405d80ba113a066d03702ae0b9c06641eb83d6030cb4d41eb960207ac1cd8c408e6707dc17641eb818629fc580821b03d6108444c889d105e2074449806700ee316c3f4930d18ae1ccc2b78cc5196e58845b8897518c63174272857a8fd3030c53f84e118bd07ae0f58c408e6731840618a7f16021a6c62f431d8dc2050436a427f80ba4de20f5c3f707ea318c35d8b708187030c13f80cd1602317c81b81ea819b2fbc066427f819a030c5f78bc0819b030c18e8ae3043a2f745e0827f019a1fa444e8893287e2f844198b51181e1fe492b8732906719cc1fd883317ae4ac424194052c422f6a419c69109b650623f4cae12c362f8435d8b508e672b8c10e8bdd0fe62f7c3f4856b2eae226444d8939124a1ccca1f87cb2e9a19cc5f0431d8186033418e8b0118be08741d186672eae505444d8c57124a3ed2413c6671e1914f659985571a025bb218ec2251d1509fe06180cd184e2ecc57881eb8fe60c741d1889910b201ac13f40cd80e6309c1908bb281870334061853d26260a0c98980e12c2221d4b7c8bfd03d6269240cc81916320e2c587481987360e4c63a419b845e269a066cbef01872064061819b2492317c580821d18820e6cba8889d11860332061c19b07c649246208c4f07ea0fdc5b895c90442030c9b8419b9066209c5fa884b16e2066c62083f718c5212e41983f5188120ce580821d18be4f3444e88c3104e2fd440c80cd98be340406397170ade5d4c0668c5b27c2315a413c81918be1fcc580821d104e4f3444b892f2b122864a1f859118ba42dc631482787e6310240ccb0118c215ac62f8635287e318c5008c409003324caf78cee8f670fb47d04511a42a1ecc7f585110da91f5e04482ff2d291f3e3eb87cf209e1b523f2d1f11f8d1f861098aa48fbb4c1c1e2819317311f5e3e790570daa144482647cd9ed62f723d9d2150a2614ac89740038006243a0bac00302e91de6001884c8eb3000c69d47478006361239fc0031d091cf6001884a8dd3000c596461580061852324c0030c910b2e00182ca86ef000c1bb46e780062752361c0031cfd19a600186688cfb000c90d4645800619122c2c0030b09072600181c8860f000c183466580063552331c0031dc90f5600183d48a9f000c2a74637800637d2315c00321a917c600186648bb7000c65f42bf80060afa2ecc003214113f600184fc8ba7000c33142bd80060af22e7c0031c7116d60018e2686fb000c1be455980061de22a6c0030e8d08de00182368973000c938405d80060172240c0030ab111560019812886f000c67b4431800619f2217c0032eb51076001962e8837000cc0444198006597209ac00302690f66001935e87af000c39f43cd8006267a1dfc00325910ebe0018990870f000c95d437980064ad2199c0030fc908460018210865b10dc26094ab0e3635bc23d8475232a465a193cce919e226045cd432382960c3e37186d4861b) (ReplayFast.packedGroup 6 0x4342ed477b8dee5c4436a474b86b60d6436a46458e9619148c5474ba3461d2c74046458c8a3c8c01b92db25291d2e3228f2325b61cbe14893ea8cd3123c12f46459a162f1c8c54583a1c606dc87545398a720c4c5994539818647a2285d18d0a164622246ca37166656b459344639c120c94184441d8ade33121dcc3b91f310706231922a820716ac70f94a519b502d69108c9b04a22c4c10e8167016a2dfc0e08a930206301ca4b872f191e323414b82a301aa320cadd81930c8a07ec3de853882072c4c9108c9b00e6040c9ee8106820702d45bf81c115260294589922119361c540818ca286075aac137c15904a5040e34f81031919070605a8b7f2442326c128848d191e09bc91d87df0112301c646816f07020fe485995b7088643ca05acb132442326c12881c101c21234137948b0d761f7c6038ca5228e05bc05a83fb2d66018c9ef95d713de580a0e0cb132442326c54981c1180e489c181816700ce15844c383fb0d763292181c1c1244e2a4c9108c9b1626059c10e82512d421aec08387151ba6032c09780670ac2160c64687f90d3e0c0cc0f86690ef610720e0c72f162608749108c9b0d7609bc6478ca515260a8c64183eb03824cba397ca932476323406a821f191e0a8c641922119360a5c128874b0d7632941f596a10e5e041c0cc8dd301963274973812f0b5635023a5ca932476323406a821f191e0a8c641922119360a5c1288b7f2b76064c397cb132d42059c08381fb1ba6223cb71472b86225f6a393c7f10fda341a391d81730351b5e3e885c88d8f5a6c437895b174a0c3a35ec3430dae0d1a33bc01726f919d63fb87a90b8514d629a89ed0b32293204cd4cd013119ae53684dd184519260398eee8ba3213c08d85d1297519160c981fb111e0f1a2f6d0090bda342c80245ed8bda11bc75746258f3e0cca2f6c46d27be40422eec1590da9176637286d48b971c8c333931317550ae630093490571118e231846f20a516ee06583908b73059cb7745b78f2e1e84199459d82ce086c03385828b37196c9ac40eb89aa03ac2e5458389ba17722c0c7f10ad62c7a2bbc5012d9e079a2b6c8351625057601f98070d7605722a9c0731b8114ae34f83752f321892291c45d1fcd147e40c83131c61146e10f950e899f133c36696e88a1f1b34c0344f98d9e601a27bcc1b1fca147c885426185020982279c4f308e611c47ba44f3a43a11f47a644ed990a47aa233c67b1f711166617845908e6119c8114463a40a47cc2318f4e81ff3dec07f900289d34bec1ca44599d66116475a41ef80624b5460888f103dd125e19296388927256c1519226890f2f241fa91b4888f05041fa8252877f1eac68595cd19a90ee60da8fe8833b003c0ce41af8f2a1e7c3224005800a06ba1a6c0052a1103d600280f48673001448341fb800a07ea16dc00510110ab60028846853f00144a941f98f461e6419941ef87b22a6a0c0ce0d1f2905563fa881e823b4ea40aa40bfa38e425cbdc403d85d236a2002c789116202fc01e8a9d000902fe223811d017d054673091fa817f25944b580bf0a86256205fc1512a8202fa0a8c005017e25bc69f894d122e01cc2f9829f0d4e13e208ec47512c900f645f803d12da047422e896a823b00f44b6845b023900f60028609007a02fa08ed3df12c902fe0c08971017e2e544a840bf888e07bc21d84b5023a07bc48b8005030225c40fc84471252054448280bf100622a49a9850911621d243a2873912ca0efc23a88bf12d65e24199841b0f2e601a08ec447000a06044b8811d12a204ac367953b12ca11d416d411d925207bc48b81f9000a4d0439782cf088e17dc2dd82ad023a049448286cd0aee242494f877f300d0ab649481ef122e07e400293410e5e0b3c2db85b90c161bdc37c877f0d7a1b3448284f3119e24542e685d512de1a9c4b241ef800a07e4a9b85b903de24142db834d000a06044b881f909d2254409284ed11a621e436384870e5e111c19c8677116107be0c081f9000a1ea430189710d9a4e241568d970b0607bc4b2434d830207e4243872f000a25c42748951088e16dc2dc81250d8e142427988b111a621e4a9b8339800a1d344a7834d06720ee42494487abf625c20fcc18112e207e448b87e9090e07e448b895f088e06044b88929005a00142db81b90b3a23f440a92e30927576c4a6448792be111c28789050a3622c40c08971000a1b34a9588bf025a117416dd66112d507e6223843b281106064948447005a16dc0c0891703f2257c2948861126907e622382db12ca07e423888b083f3060416d8965077e22fc00281f9120a111c366843b0a82548c25a43bf88b6111a16dc00503f2241449484470302245c2fb86cd005a17f416d852311621d246cb877f0f2e1e843d684190e5e17ac0d982cf0e4e29144a6866b12110b6e00285fd03f2241449484470302245c2fb86cd0b7616dc41989090aee548c09884f70926063c6bd85eb0c92187c2a94181800a07e448286cd088e24a42dc82db12ca0604251956512121c843a4874b1c8622c44a788b90a4621a20c0c2db12ca001430181f9120a24a44af81b503021cfc6cb42db83f2241422389290b6e17cc156895f0a5206d43959662855b111c00286030f52365c238845b08ea22c445f896b0e8a01542a0897b0dcd07e649484470a2e60ac4678803116e))) (q (ReplayFast.packedGroup 6 0x2243fb83330a9a08dc388870f2ff2380cb9786070402004cb4a48ef986e301c1378af691cf2bdc4728c1307261e8a472caf70d7630dc1378c0691a7006435d8c36919f5504259487b90f63fe2464c607057d231e71881ea841f083c460d3bd280916e634387c50b7122fe94785ca867324e419c48bd95ca2d4c5358be88b7716ec573488f87ee223a45cc2091a6922de4378cb112b61b840e048b3818a013a458d38b000d223e1f58c82911b0d5449047cf82b2382412983f314d20fe452443f387ea0fcc00c4435886a578c3e745b58b6a3872014c0290879222e8fc81588c9b1b44326417787da05da08dc0a102351da620187688b7315742dc459d8ac2167206ec00d01b921ee3a5899a826304c443d47278fe61c9a0a9c01b02a50aae30082aa84ef087413b46d18c46092a1eac6d107a9221e9c98e5a845308a461c43f1858a0fc2327c6230c9d220e1cd8b2489c70e2427148078fea201a165c68505951e9631187a4809b01cc02648819e1e4842224c5d70891152e3fc854a82eb082c0ba487b8a9235acbf8458f8836163a43cc1ff041618da439cbe710e60c4c5e28ac317de172a43acd0b09751ade82086b690e700cc5f384e109b6298c5288bd890d31384019486189064ac208bc4e100ce35240fb81168f8329845724485a84a0ff424287c0899b133413e485988261aec2084509859a2d1c1ce8b168a0f141c89591310a1244322bcc5791d49213621393cd0e4d212e7308dd2908f296c1928bd490671fe47234831841620c240fca1f12b920262b788c49007278c78847fb8ade53d21e6c7150c820f323f4c07322711f0e7b9815881cf1fd44fd83328137039c010809b09a91d862eb85e10e221d7a2a7c63f0a9d1cd67c584168e5353fc04dc09b04210f6600a800d11e24a6c60883d88dd742ec8c946a19a16397a137c3f704de01cc37586a129b2280444c88c118511a8613786a08bbb5c8c2ee46eb84de01cc49e46a180e630d453a86230ec109be3fc8f7300e600640a084030efe105c137464d80e62ec457b4623811221d42a193128c1b26c44c682108be30c9460945d180e629da22dd3452b7a2d62219ce690ccd0ec6370885482ef064ca50412fa49630aa08dc13b0b2206d41d8410b83ca10cc00c8073006502e6304873519f24b9c2f883bf07b500ce685803316ca021e5db8033810e05dc6ab860d0216021c08d803301725d9402cd52b0bc23de4a8f80590391021e68580868237342c08d80879fd2116c01991af22460a14147907121d2021c09743af8c121cd208dc11b075d0576096815c823700cc6ab910722421804a38878b24e643a483891270a4e046c2e8808721b60dac63a415d8d9a0572306c0332ea90ebe1d780412a36042a22dcd0b006646bc8919755087f1804bd141cb8c16490208dc033235e448ca3890e906a22bbc04390da8217042c893911d0066072c7f4803f1a16441c28a91af224610fc01c8f9926a6228c08d845b285a436a22dd47121d2294c5779070887f4494085912703963fa40198d0b223a441c28a91af224651c4874959921ee0d6c77c86bf2eaa18042fc80290c3e32bc32141cb821605dc68581ca875f00ccbb341778066448c68591ae821705dc21d80332ece2a74baa403396be342c87480331fd2441c9ef91230216436c1d791271b5a150c83843afa1d200cc7f4810b0c1600d411c9601087d042e019810b1fd100ce35993df075e449c8918d0b0cce0a348748725220e150c838803308b6546c86d864d22390ebea28860b02b21de435d940f116a5f2c19a8b3d0e8a0eba043d0e90c024f7cbaa85d10c02441c30f93df12ee190c0f38ef9224e1c843a7911d039600a42fc85150d7e3fa401f944f0256527c94282bb1b220edc12085e522d21a8488d84bd010e1bac1ad894321ee0b448524087810e441a2e8cbb72eaa145e6ee85138c3e3de222dc10b28723fa2085c10b0ccd10fe09790708397441c88e93df1df2449c2fc81cb07735d541d5c6012f8d072e3908755029a43a20dbcd0b2ec904be86d834f0712047c133823d06d604bc14a8ef92cb205f42e8888707561c8468597c8825f0a4489190db025e449c6d681779a16441a097c62f071208f414a812f21b60dac1a79529220e116c88a82eb18e904be305812f052200d40bb9529220e145c88e86cd223201546d3854100ea188ca9193372b2905de09d843f226504be86d828320e20a44891828d21d204ec09781772a525f320bbc28d21d20a44891828320e2436c097860b20e243a486d836b069e05dc0838729223e43ec1ca94870ef249d20bbcdd318e904be09d912719da1832085c28d21d2042c148828d0276200c14690e90fd2072a085c29105060a3401a912102ee1f0c890813b0d9e3efc0db835921ee573408582d11f320ee489290a500561fec1db8349068a04bc06541b78d9e4484c0386bb077e43dc2bb81b7223a144c5be4177827605dca4486bb077e43dc1ac81b724451fa609d8291051a1fa4401c1770c164ce23f4c2911a161f0c30586cf0df61e5c24089bd1af11f0e14891231a16441c2f9828320e21c84146912706ba36b429690db0aee44745ff8a1d1261072e148911f1fba072c680890a8c4b1e5431247ad8c8a11debae8e8108ee463a3d4c9fb1d491e8eb91878982b217b237ec1592e463ba42f645db8dfa) (q (ReplayFast.packedGroup 6 0xc2481382ca865b59dcbb042cb8d2a2c9c34d8cc8822307bc02e82930aae0a240b983bd075a0cfc1c4866d0fee1aec34285af233a178c3da81590f9e0964a7687710b72094caf9922f0612130408886950fc22ef466441ef80ba0a2438f83bd075a0cfc2ac81ef0fee1e6c165920b1af107be19f828902e6104c20b82230b621034a6b405d85260a240b983bd075a0cfc2ee844900a6150422586190bce104c20b82230b624ceca6b832d00ba29bc0f797648c330a24149833f077a0eb42ee844902e63d6c5f285ef817a302c11186f529ae22cc4d045e782e61c7c35d86850cfe4f6c3cd82cb082217ac0fe869f067a1b6c1f086d900c117762fd8759048e17543fb85af0fc911262f0825908910a4e14481730e3e0ef41d6833f293a4b3412382932c4257cc7af81d0852732dcbde8bb8851317741de83ad0ae20cfc144829307ae091c30c922d1e1917761de83ad167615c419f828d1ba20a0491697e48b93113402945b996ba1dc405e45a58efe1dea2cac76d0ed6272c71644f782b238242f644d189a201ac0348a3689a329740338ae2880315bc46643ef8baa091c268412f825e17721ebc9e90fc619741eb8966874b306c27b910c857f200c22e847522c108ee2fe823b1c3a1cdc3a182bf05be17f411d8e1d0e6e1d0c15f82a9047638743a18737086e272c3a485fd057e0b549a88cc51a164f7c0cb8c4b02b2065c231825284771cfc345823a842f576420785d7270d025e26c898280bb12cc04b8201040e132c02e8541130907565ee8ae503aa2f3410b839b0dca052443594d8842f07545e6840307de10045a98bd523aa2ed20eacae517ba2fa435d8b53028607540ac8667042e172c3e08eaa842f2b945ee856717d21aec0ac8ae517ba2d4c0a18bcd073617b40ea868b042e102c33387f7074a16545f189f70f82243475d43a597d21aec5a98bd503262b945e6839b042e0f8c0ea94b5107620bc3e09082842f2fa435d8b5315ca2f341fa830283ab2f7457285a510e60e942dc86bb17d22f341da86f70292085c2f691e500c6075408a45b98b4a21cca1f88bc8b4b2f7411287f915ca17247b988bf27b6168c5a98be917c612160ca84848ac72304a12454d8e1e1b6a12dc00d002a096c4df44618ac60a0cb19405380a6533422784612c65014e227963300a6118688c963f089e256cb1992d52e120e849188715006a150c4df405388c2014c2279633182e44646b18e8725aa16b42a682a3032e0b4456a454d8a8600d40448da488c3158c2279633046203749744053ac66113c018807500a608c42d284610b3a0b741698ad5223222bc2a6895a8b4b58cc227882129551186230979e8b3b113cb1992d500624464044823113925a52230d03b08c11536b19835916be5c22230d79f204611848164497892e337a188d27918a20c44550444fa232113c06386230a3f1b44203826f287e1fa2227c51f089e5d4c729451fac6610cc2a689b70a86032c88c9709163a113c25d859d05ca57ec8249155199612d428f88190d7608842d588b50a5a1ca424d83352635113eb1984330a9a26dc2a180cb2e12599c6c386070b3a1a2c16f8ad5089e0bcc0cb459da23201cc32786d08ac7199cb19454d926658cc2a1917718fa5c2207fc0ff1d6d131e6ab9754898b1a9c233c0730025069664782a508cd04d6108813503490c2e1858b4b02822eea23fce371c69113e1ef862d1fc50af668589fb089e0af426487af119d113e22787f50cd23012227d0cd0b5e113cb3b979900aa189c15e87f70d76280c63e8455287e52ac4858a9b10f6321c7158b7c889f16bc227943f219a31f4123981912ae4334ad08eff26920b547158375141d113ec0c8247052a566cc0c8247001a0a549d78f5a850f113422785e10ced091e30f92fe846f187497f4229a47631f210ac6c106aa1e1c68941ab848e003490940d581aa30b457b81670026085400c81ab287e29cc0338883180d085657b80d5185a004c8fc93dd186906ae61b8af701aa30b40098019098e4f7461a82151862588450c81aa842b1fb40098af7042a109c44e88931132237c06a8c2d0b72309a0d5ca730b3a308a06ac0d515ed03861cb920c81ab035435d8c37184e493c06a86bb186e1fb410e8013084e226444b8939125e03840d58229186a1fe469e8c312cea3782114c3a70bce15a48d941ab81c2035435d8c370fda004c10e8427112e24bc44c89390aae15bc61a83a724a5038606a86bb186e1fb4009821d084e225498c88991272088c4dc859318620684b10841d184630d41d385690dbe0eec39882870f8a1c043818c13175e05cc2f782110452514c5fb80e114e619ac06b40d581aa131c20b830281ab301c00c8013184e0354609838d0f460ecc23f856f11b230c206ac3f306061c7c61387f7003208540098411073610843b8847f113a0ccc61888c30d1e06acb6f8483287e29ccb108c2301aa137426240138112004c6038af7046e30b438f88e507e623bc3fb83330ee21044181423795ee08746038237186a1c142b1886713a6234a11bc5cb00262bdc1d68c07073609bc61b86bb0f45004e47786bb00262bdc60383f30605004e1f188ef0d7600643fb88e70712022410c8c0708221dc419980130b2216946138c31029637ac41b883911d2225c212974b0f7a30d434387131859004e47788e70766) (ReplayFast.packedGroup 6 0x5a6c307856f157214040b3827b03120e2491888d103fe082c0ba842f0b0e0b7c43d427b8d76125c1829695105620b446d883911aa27f43d9853114f60c4436e83ad081621ea11ecac9127e256c2b783a10d8e0bbc2f642278c46101a110c6450bda143429291ac842705242ec420397960e641cd8ae283f7490c13d802506be3fea0f1ca9b168107661cd838b159d070e2f286cb0d9e40ba0d9c5c30b8a1f4c1e14191824a49cc0548645031b05fc2f6418b9f5a06cc8bc41638e5a31fc6a9413d923e4a62092c28f1419044e01f83868127024c68e4103840e080436b858a8203142c2f640d9860a00ca061cf4302fa4092058cfb71dc102a66858f1f1e3211ac22b8645153a3c6a047c0b111da023c1858788811f02c432287f511da023c37793df15f2272c2a786972c8a4b842f680650626231a047c75b13e61c3c9ef864515f25474054808f062607aa058c2a9060a18fc476849712b65a6c0a5923102b20f3438a877502de26f4b22983308b102a600b92e11655029e63e8f8c80ef14b4575405d88165172015c07703aa01740158b3280ef01dc64980a701520192053c077011e03545cd8c9307fe2ccc18180a70ff2017455980a500e600741d681c30b221cd4a9e85c281530e6c59940a7811e035403980a6811f023c0588cef015222644178b3300ba2acc03b8309174d02c603b80b119e20194599807717360eb46498159061232ac1fa828904a6102c65c40b180ee2e6ca538899105e2ccc02e8ab300ce02c41d68c931956059469840b180ee0192054c7f100ee2e6c9fa8c9280ef2ccc649805d0056075455980670d7633c43f6821f01520fdca6c839b1132227444a882f103a222403b88a119c607ac20e8cef2dda0e3c06b883519565f140f88bed24420ca413994f1197102a602e8ab323f202a4b5b80a681531aec678805d1566084cb108ce90eca2ccc8fc8cef074e238c2b896ed1ee61f54033802b03aa088c10f80ed299a18cc7bc94d7042232e40c883eb2e9620d444a8165111232ac1e38297299d029e6778b33074e0174559821f19de354c44e8899105e2cccb7680670f76035c9ee8ba7297208ac6558ce302c2028438f8d0b014e3bbc1c2828b1f01029e00e84bb0b620c22032c159061217b202ec0a70a7a1fb40478b33043a02a40668429112e24bc44a8889113a20fc0328ce900ba031c64983f70ed22e6c058813b1a2e32e44c593072b1632ac1948de10b224f04ac4964f0fa65ea2058cb33043a10a444a9319113221fc0618b1f016227c4031816519c624ac6558cc7279208f4b58885c81530194674805d018e2ccc64994d9113a20fc3b48b9b0442267408985b12dce0b040ce86c903b22ada047cb330736324a032cc93011e0194053d43f19e1023e2ab85a30d91019659994d9113220bc3f68065173605040ac839b0bda210c0c58591044a286403188b880cb01740478cf1192616ac4f28b33043a28649e086c919de1f442ab8777251a19b4101951a80bb019435d80650442031402e81a10b56078c06a8b33043a33c45708413113221fc11080c5034216ac0f183e313ca04ec06182e71666040c649832907360d82032c05d01aa2ccc10e80c305ce2e6ca1f8cf115c222544449417197201944f385a327e5019602e80c301aa2e6ca1f8cf11666087457088951112505c65c84172b1d017602e943f19d22e6c0ca80d507f2030c1739249166608745038cf1064e2b842b18597014e227444a8c95107e4c64163939f28a604f4054816301b207ea02ecce901860b9c92480d5044203142d8805d19724dcc6fb936d02760f8c1798b33043a33c4570889910fe324c1cd880106cd0176599821d01860f9ca658889112a50fc179884c80570e8c0158b9b05960174149881b1136529a015cab300ca0e8c18f8267043e1aec67887ed0852226444e882f103a47e44718557031a07dc080807924ae192c015801d1e4d00ae559805d17361f9c66380a104ce00ac2d8933d097500ae1d1831f043e2e6c35d8cf10fda10a444a8889113a224c44c882f00ca0aec5cd86bb19e2088c0508a0923aa16c4b108cb9197a171425b8ce907d6155c24181990afe504ca788987031604940b1802b044d01761d18ab3063e087c05282930fda0ff4a53889d112e224c49787e7198e588467485630b2e1d944fc805c85970e8c559831f043e0b2c40d889b08420fd464942cb9566019418f888503ee220c6494293956633c40528c270d1602842d788748513064c1cd821907ea0594195836f084a1ef43df8dfd02ed07be3de87c70d7104be8fa8c99211901762b1857b0aea325200ec01d287e04bc25484af067e5ef414c975300ba0452097c3bd051a0074ac4943f077a1b14b7397d280bb59dc227401d803a017419f868b0952356446686f680bb0174685867f003a1eac35d83bd0476180c33a93db0e9a07f40ff878d0ae24dfc6bd83b316ba3d7cbb0405d8c2a007600e9035254d007619f801d00ba04bc65b93db040201843eb83b30eaa5d92097c28d077904461f185b90f69017619f97bd003a0ecc02e83d7198a33d42758417017a04442268dc88223483c075405d803a0ecc3fc833f0e82232200ec33f077a19b41d6828902e60a4c02e81ef02225ef43ac85ef025e0b2caad94ab08a20072165c5b103ca0cb42ce412f82b21f3c097825300e6))))) (q (q (q (ReplayFast.packedGroup 6 0x51f4824418b8546329c4204139845a08bc12881a480ef01dc0e040f18e3614b4574407183d20ae2028c04d2dce167cb738667051a00cc03880510a86062c06582bb27be031c09c8721103203c47d69085234a00b430985f3087a22b445288150ffe555431e90b91b0e469a0c5c1390cce150c146807100a2031c9ef843b01e20aec0298d1518fa3eb48d2802d0be610f445688152aaa02bc85c81ad05a205640c541398cce150c146807100a24f7c21d813904d6014c2a18667051a345463e87ac84d715c4a1f96cf0dee31f40298541204104e69ef843b00a6199c063806f02725d4cb224139a7be199c038806f00a2031cb33828d045e04e421d92870e8a120420d925f300d04e6686875d0ec2333c3af96771b3e125409c86cd0e2d062e0c585ec84d30f8c23293b105e109862f086212b61092620a819704a5083609286c4839b4e6435a40b19e523c640588e9a833f1c4c267417f8c6a18e4439412f9676191208fc19f07b9030e7b087251e3d01b635381d4809b342c0114049807e3832011c023009210fc08f4049823e012414791868093047c1c48285050e008c08f8049009a525c127867b2cb20a2c116824106ea0b4c1688e87237a16b40cb404d89ce5a92024c11f00460a1c01993df1e8601248c3828f28e22d84130804d204a47f4846817f04d62b7a024c023023e1804bd18033023e4f7c7a182750516480c1438285211a011c0978049018647f48de818305ba0b447e09325219203e41068c2500d904be124895b0065047e01182870066047c0979105199504be0e68fc1023e48040118249050e00cc0978375054e0a94134801d05a20a3414091bd1e86525c07c8e871c2e4512134c11f00460dd414382d1230e0a2401941cd850e0b4c0118375023d04be01180331a0a075413c8f42823f0a1c08f8033025e480c900824912b607348de82dd05a23f048648269230e0e6c3074269851a0a047a1827b21190736143811f006609244ad822f0186461c14681cd204a0d7c1a9920522b61e340e841cd839a48141aa8b9522b504be1248287006600748c382df237a256c061c35b06b248140e690248047030c011811f84920362061c0530522014c145828f230e008c124803312b610e4024c24924e648141ae835b06a240948de915b009e04acab584ba8047030c011828f00a5008e17780c3003a00cc01182c12401008e8f38049018610b41248287006601cc9c189ff28e2049400680231f82409490280f9009a295c4b4826b211a06ac511915b05e6047c43b88051026020c86482d1171e02ba026c125240a51c481289ff1f820074901835706be456c8de81ab05a2013486440c3849200cc8c3812f05523f041348f4304ea03e402991872716030c5144269825e00cc01a8269270656741654269a30e00cc134854321190aa68c38287055200ca165cccb03a904be8c394cd05ce479c143803300e6099c116822f00a60a14148908d049e06947a180472aee215c429880d10be0b2c16988af05f6257417e812f040e13ea165c24900663f0499280f9059601b2179c36906e634e48ad42ef8cce3d0a165c39307362a22124c28704925b9a160cccb04f20752124c287006610cc8c3824905530b741444249851600cc9ef8ccb2402199c141908d050e08bc219918724063f044db82492192358c7c98b1c85170a1c019801d05be461c144c41f23790a1e01980890b960a1c144828b24060a0c15480330512172c14382831e860a2c9018607058200cc14485cb050e0a2c901801d230e01ccb4a825122690b0607c93431f810aa608a84a7266e08fa149c227244d0a261438033050a172a143c0330b960a1c01985cb0516480c00e8ee6850f00cc03982910c020a24a3f82871f82358c901868d0d7616bc00c91ff036a565c81242899e86180484680330112432417e82e9268600cc0398fc10532299a143c28b05223d0c30082850cda51fc7e08289050e513c812428b806613149004289896a279c04e8d63292e3a1c2d680bc850f04ec01980f900e602840318115237a0a1c8c380c305a228aa143d1bd006619b4039828f05a2332c06a427b81f21482026d08d0cae020c14b80a100664a4c07c826b009a0ba48f3837514a909c62968270800b0d5c002423d832e09048e64209a0be0d741a88fde831301cc5794135a8023782098c5e1026204d20bac1590b62062202ec149060a5a541048cb102ea21bc0b583a10d8e17b400e83b3047a0174188423d8d76399c24b814907da094c0fc871f15721fc4862417584f605d411e8d0b098109eeb4a820919621a2c0a483051a16017470182f7062207fc2b392e71ffa0cac53d83ad11a108f60a4830524e61d3439c85ed246205bc685856f12ae321423042099a1605243bf85a50dca1b543fc823d09f2082211ecd590b8508260a486e50daa16942f6923111a2374c42581ff1c0649cc2a18e4883131aec6588149031247e42d2418994421aec65886e52d2a00fc111812908120c448d0942d2ab60c147b982090fa600941958a7b1cda06020bac23d0a022ae4272895b2d36183c0c486bb02ea125c37f83d50a760e243e44189959224fc4ad969b19621b9428786d482eb5a54564893f060a34843fb833302d605d42c8868b1a1658544de92732b060a1c1188e4882eb1aec7339695159213942ab893f12b6) (ReplayFast.packedGroup 6 0x4e16e83192a82013c0378073234e004a037c04f05ba4a9c872831921da11b4019404f85ba01bc02783d9268a0a0c0f1404f85ba024420b80bb2b9a0b74953806f0076013c9a2809303b65e145a08c1103a612e4010806f00760b749a280911682304442c881904a2263c19d8c9f03d20f82049cb4100e65a54913864d04a20e342f8913481230b74953954100de1aec0498a2480df00c473a4051858a2232018c031018e00c4028804d27be10cc6858f810866342c9ef80530a86199c03789b71a2a092c63e4031ad7e199c03793df00622cd41128db7254e014c2a584d320b100c60268033254e4f7c048844f00aa5654b3b90cd0bbe50fcbde8cd3006212ec25a90130b62069428285470a9209d40564031a87e334c9ef844f00aa0894026810d006203143618f81026213a2048c0e3044a4a9c9ef844f015a5d4c333803103da176c08d809102a20bac63e411b81c6524c30680e8815b4a9c9ef804d1f01021623e804480972d9c49340459a1601148f0804b2a823ef2025c04b239e43fc8e991c1008a478403980a1005a03f404284b3015a16bc4078d510ffa430ca9784bf04f6472a025d0ff23a601148f08287094e128c7de91df01fa012c16a90c32ec2014c33386b305060dd40f2905b06c6422a025c0730236565c1294045aec209ac87f80730cda498c00991c12ec217dc14382832116011486182e51baa0ba4027891919ae094c45591cf005e10f4252852923bd011687f80730cda498c0099761050608bc01a804522fe474c14382d31f7a12d46b1828901fa02747dc8fb2808b012c5af80452ec1012e02591e3191602ae685976080970a2c129842b005e17e429692d311460a6415480ab22fe007414691e1049a3ef4025800522a6498c0d5800703a9012eaec85d7003a4784146812123b24abc04193632cbe195c1db82e725ce50348a9804b21150a268e98287051243fa126d1e105760932154c43b2ec10a6621d976101565afc8bf40ab84a60a6468591c125a6229c48a80ab1f7a55048f091d323be154c87f42999a1647041298abf22a60e241438121015647647de95f30b56150c5f98cac815702ac14391d3053243fa14dc85109690a661ae8289995203f454940ab86ba14b487f91d301fa4b4c4568829102a02ac61991df218616bc6a8424d85a6498c1bf90c282430a2479d812116be45fa090c29905123cec68591c125a622a448e88a3109e00bc01a851902421afc143835d10220ea45ff83970a86422c126944923950a662fc828b9a164702144cd0b2d250a1e02690fe84f71ff4957807310e254bc17484bd3032422a13ac4d9072909ae68280528483344428a852d2085016601d8b62805301640148286829b521c39e405984d60a2c014c6010052576474f826b08e611747e58b611f8900a602c8543029a3f4c02c828500523dfc74f8fad06ba09d46668032829b09ac939814c80b3180402c8fd304821cbc74f424184d649cc2398fca80b31804135805904824f7c74f845d0a2e3f12120c26b029b3f2c239814c80b33e1c02c814da7be3a7a02cc26b04ea3eb40148f7f029a3e8c02c81e71f9105361ae89dc80b33eb40148f7f04d617e40a68721053100a6135843b27be3a7c13d8fcb24e63f4c02c8aef04d63eb413d8fcb24e63f4c2fc93df1d3e00fc300843b005222a448e845d1f8a144c1d580cb0e421d3c3c08fa3025636441a1942703ce0904144916906b612d4acc8fba80534f7c135827b1f9649cc7e985f900523a7a13dd3df04f63a7a14cc3ab1aed09d613a93df04d609d4145c43b00a60154019804d25d10a267e9826b08763f2417195ea80b3149c1718fcd00b235da13ac26b087609d4b7a41ab850206aa13ac28904ea481c7e542899d3e3eb40be8f7f00660a2cafd803305123eb2145c17d1efe09ac21d84bb2b320a2620f8fba850f09ac21d96f484eb09d47d681831d3e09ac333829108e23f3a13dc47304d509d6135827508e63a7a13ac26b08e239cc7e7426b9a163f0212bc21907d2109a113cd0b0cfe014c0d7c7950f3e08ec20c89d1035d027e04f8661217d07a634e84128313007414a40b78902233203dc4e1005501360268bef0c4501360268299022a4a4c4db806f1a16113c03d84bb03d212d203dc04d022a147c949807b0866150c14c8d0b089e01440378d8703121abc3458227016e092eba9854a844f0a640398e6f0d423ec4843918f05d230cc40792af05360f941f58b88831301344db811500f610cc2a182991a16113c68a9667163a0624a7e80648313013408a84331a1626dc2a18299089e345458e85b100c901ee0268115086606240269293022a01bc14c807b0a96083668580528313147c16f804d022a0a6494981891a16113c4db806f097607a6ba981a588a208942d185df0e52126a0c4c1a5031201340f484b70b625a8c03241e985be147a0d2c04d086604520c4c04d022a10cc28f804d053202dc16f91a6816f0c4c4cc407baea6013603d80c70b96013410690c1009a031c08c404d80f6031c04485cb009a02dcc0c80e309aa129c03d80c7009a172c05b981901c6022472b80911b56095c125807301aa3d8c0c491a702a205f401d8e0d209106262e5926b016f116c14a404d80f6031c03980d501123864b18818909b6013203dc0c7021a4f7c03980d5044e02dc9fb807b0f4a)) (q (ReplayFast.packedGroup 6 0xe7e17f8e2f0bae4ca217cc84105464b848c281a702560f8213fc18b13be38b42e5827f054650841038e2f07c2175c2f0950d068d09fe1aa818b13be38b42e5827f10f60b4402bc7f900ad09fe1a18345002e55c20c8c2d100ad062e2e5878b0cf6062c13f87df0c3606442fe9275072205641e985ec84ff062c1aa878b0b960bf418082970546082c06585bb085e075424383ff064a0f020c8c18b02b20d542e58cd127061804008844905460b441a4887a8317172c3c5818b06aa007c0c8839f0c5216ec27188ff04fd06463c5819104025e0c18041918b961e2c0c581911ba6032c13fc20b19a218da0c8c78b03225e0c17e419184fe1d3c2e5878b03160be40c8843885f319f417c845484ff112c3c594970eea0bf418082070402082c24c83910cce191413f934915f1112e35d85fd19a21bea224ccd1103d10fe192828a887b024c1ab8e4888730d540ea801f064a103435d824307ee07543f983250aae15bc14c90ab01990a3600f855703aa0d541828873076a2b9c3f783250872090c35d828b0282307c43385ed02ca0a64acf8bed051910e610e8a010d4e1dda219c1d505aa4d2416880450d4e470c01a8475000109e60008279008910be2e583050546001c0c89383002233441a44191800e0d542e58667003e22c4168819110f50f06145828d03261fcc10c842506560f0207bd04701ee17b20c0c03f135a006c0c0442d844a038c086842d128202cc05d442d81c60f8c44f82770449016680d8059056e5b1a215cadd00650c760a582528103020419d40ab86260ebc1cc833b063a0c2a018c03101550206018808080ff00c403f404f8062013a06cc03101b110860188a8c883300c45584175806205d2188c03106210176018805c847b00c411e441380622eb2206c03109ed101e01888b687ff00c442343ed8062255a1f3c0310ba10f7601886c687b300c439143d7806212321eac0311ea10f4e0188462879b00c491643c78062124a1e1c0310fad0ef601887e083bb00c40ee43b9806213421dbc0311ccd0ebe0188496848700c412143a9806248c21d0c031241508c60188230873300c46584245806209121cbc03123b50e5601891cc871f00c429a438d806245121c3c0311e910dfe01883d286e700c468e436f80622fca0e7c031039d0dae01892c086d300c4704436380622e921b0c03115850d660189694803f00c400f43558062330a182c03106090d4e0188a7a867f00c4b4d433b8062256a196c03128ed0c9e0188ab8862700c4307430d80624892185c03110dd0c0e018909e85ef00c455640ef806203ba179c03124dd0bbe0188a3685d700c451e42e3806229f2165c03112c50b160188960858300c454742bf80622a2a15cc031152d0ab60188a88853f00c451742998062297a148c03114ad0a360188a58851700c45214289806229a2143c03114550a0e0188aa284f700c451942758062291a135c031150d09360188aae849700c451a4225806229020f6c031149507a60188a5c83cb00c455a41e380622a4a0edc0311451074e0188a80837b00c451641b180622a120d2c031149104c60188a38824300c4518411b806228fa08ac03114c904360188a9e81c700c456340c78062293a062c031144d02ee0188ac4817300c4541407d80622aea03cc031152101be0188a3a809b0654a02941f037900c601896e7254e00c408a804d006201bc1dc807880df01bc026822500f200c4741863f1ae901e602680312ec901d650b8b4700fa33ca01ac031006a01d402a807905220832055c60f24622ae42b086448103125cb4d831102960c3203fcc7d0abe1912038c055007b00c4a554001815600f40008f0900e23c5c03f82851d9a0dac0408dd31639020630089670756175485f8a7118f602ec6ab887a80ff07543c58e4e80e30a3c038403d9e6602e401e8f3301023bc43568f3d047601fa040cef11e661ab479e8d4d1a1629c201ecf33010202e479940019e6600f400080b9808a1abc7784001807a000479980819de21ab479e8d0b14e2222c123403d800200f4a388dbb1e2e38ec08a8e4515260e6c51e403d8002202cbb040018156000401e807f9a16007478b82531e7e0d74778804d05260b54170878b1dc639145388ecd05d20dd453c403d80020074939823b08fe3bc44ff9293003d00067998d0b1e5a03146858f2d22f600f41298f3f0a5a02e42528d0b1e5a45ec79f82530a5a3cf479992d30172120c4568815007a164474e8ef11c8a01cc3568b81015e36fc040807f0362194c06382ad11e62404000829b1e69031e79e8f3f04a63ccc6858f2d25a6229c48a803d22f614b445180b91de201cc35685cd0f0636fc32986511d3a39145c080810906232c2c8829b1e6a13bc32c85370afa23ac14f40b99e7a3ccc79680c71e6100f679e8f331e72038c7968ef1017201cc3568f35021a1284798857513fe0a1406a8ecd05a600f477140b981c63cb479e8f3304a63bc435680b9021b3a4c0f281151c8a293a05cc04316c63c5c79c8f3d01723cfc3dc878506ba329205cc1cb075e33e405c893681c73cf47998f3904a610ec8bd8529126a229c48a84bb1de201cc356855306fe3cfc69f8ee2818f262477840c5a4e611ac79b40bb8c121be2056c399073a21ca049c2bf22ba45642348f0a812315749b3406f80625b9a027d0070f99) (q (ReplayFast.packedGroup 6 0x3bfca3d95d5001a003c0088061156e178c0d484110e16079c732811280531a2c3ca80310c061fdc00e8eff28f657540a7800d08a2027a00ac089006a00a400a81031a1608fa081c68b003a0b7c16a95410c0e00c46568d0b006600d401184b30b7e2e546f98241067e09a41364015811200cc00e82df006a0b5430380290062128c24f823f195a040c182833b045a057c939810b002a4de4b3e8a7106b60702085c65f003a5fac7dc86aa82070bf417d824f0206592a044c0291dfe51ec008810b003a00cc039808906b2054441187f91b2105462208ee8826f3aac2918fe48217565caa0801d00660a4c09b9179021616c41f941378066181caea92a7005221641e5823f079900a601a954100620074014815124e61e2c0198d0b004604dc2b78dd304be59f40c0881901f201dc5648f52826f0544685801d006a0eac09b967c82a3342c0a88035003a00cc4da805682a300d4018801d0ae2286c72640bd817a105c6974137803a31f4866805325fe08dc310838080ef00d403b4133967a1722095c21f0399029e01582c10bd2322204fc227039500c606f801d013e04ac3c580310bf653e4247870f0e2231cc4ae833b139e342c09593df28f6003486e409f813e0b546e8409f82560aac01893df0bf61754123895d067601fe6858f0c806304ac9ef95410bf6037c03f801d1a1604cc16f878b10f600fc04f8031048e029a018c12b0bf6007403f954102661e2c06f82df10f605ec01f809f05aa46ac2478030826704ac06f807f003a36ec3be887a825704ac03f80350266342c934801d06b20c1416a81c8826700d4097412b806a04ac16a8375025f342c0ab412ba54e0074432807f02be37440a8815681bf19d437b80df04762cf4bb440df803a333c04bc7f90836366203fc07f012e007459c80df2c1604da06fc07f0fee037c36781b281bf1fdc00e803500fe025c59c860701be2194a3d85af001a00442e3834903fe0df4089c01d086e451c699838481bf181c00e868105be0b5438e80df06921dc49b7814f1b7208145cb40df8e3a004400d823904b226fa03fccb703ce00743038d51035e0b7c03f85e10d9e1b4ca7c92ff02560d0c35e8fe303fa081410385510226037a095d4f903ce004400d812b1eaa037e63e812e80ff06bc16f8d5103ce00743038347068a04cc008801b0fb208e47aa80df0b3601fc63e8190835f3f5472c412f8eba0884097413791c6007404b8b39035e06cc00e80971672073c0fa8137118a4b34a46833d0a05073e00e8501086a04ba0d9c01d012e2ce42e18c43035f168c25481592be61364966812e812f00742fd80970e2a1fe4a7c84370d9e06bc37d4097a5fe259c00e8621046e0e140ff81cf0baa082c31b864b048e1a6411d91d5036612a42bb8b3b02b2025c322412f930604ba0e7cd4313d1072e30181d6839305440af41ab8d1a2bd418d41919a16007401a90bc80ef01dc011418b8d3e50d20c0c1cf073610620afc0350529056e01a8e3c824f00d4bb240fba09210ac7f840cb877e1eda02cc0f91f61015e182815f0196015c1aa805928e21aec0e4824280b3172c02c82d100ae0d540af80cb0d76090c093934909d60bf410b815706e2007c0668ac90425016606586bb0486015c07d835502be049c9a4801d0b96056c275818105ca1bb417e88b309e2085c02c418180ae4d2409380cb02be1aec12180fb02b6172c2198279042e001a0add47102b5057e02b812501961aec1218127269200742e581cb1916055c07d815f05a20dd20afc5cb04f20b9207dc3f706a9032e093934900ae03ec0658125023a322c0ab83750b960a8c0928c8b02bd047639d8125003a25cc37889a30b6e12ea065c1270b96032c08e902b09d606043fa8c1503210606093811d09d640ac06580570b961054168942105fa081c0d58f82823b172c06582d10c021122065c0fb0196049c9a48057003a172c17282a7023a1d445b18601002206049338e330ed60c5c183903d0199060602b80fb2692172c00e80cb05ca0a8c093819702b504762e58057003a03ec17282a3024e40ac719803502bd03ee0938057003a172c08e83e313fe072c1699241205613ac71982fd09e203ea08ec1cb0196049c9a4811d02b7311c066411d85ba172a065d1d10cce056c9dd81272692055c2e584eb0302047430b87f501960bf20c0c12709d640ac9a481570b96525c5e79289054630540af415ba8e2015a08ec757205613ac389811c824f015c1aa86670e9a1d549a480cd024e1aec12186e50e35049e066805706aa199c3a687552692056409381d5087e052c1588e48824f001c5f5871b035616cc21e40cb8546057a02bc18100ae007c1aa80cd0292032c2f6803f285a0564aad815b0d76049c59e88d12512383a065c1810196062c1c8871504b61fe459c856f0dcd060602b93bb06aa007c066814903164d2413f40cb8196060402b427f8cce3922131c43f03a90606365980682bf065c2e5841504f1032e35d8159003e0d541e9839b0bd9015e0c5875d13be015c00383010416032c1c8843880af062c02b815f0486277c38a825b0b9606041aa81c9803e084c06640578316277c716805704fe0be41c886bb0486172c17a932905a20b542eb855504c619e40e442f98b96062c71689df04fe00fc17c839f0b960b4416a8e3306d6065c13cc2790865) (ReplayFast.packedGroup 6 0x19600c86bb0006019427085af1a16037c07a40658d7605641db80dd003202941f180030ade16bc68580f30c5e037c07380650bda38ac0608565118e0f5c34794cd0c3e13b206fc0a50006015c326831301be0552073c5af1a1603742b786bb0006039c07acc190055039e079862f0d7605641db8019014a0f8c00187f5279a1fcc44d892502561ae4073866d0d1e2b4c4fb8665098103ce00187a9100d039e05283e300061fd4095887d0cda1a3c4fb81550cca130410140dd8006362c3ba80dc8033006435d80030b5e342c0198c1900f5037600187f50b5e039c3d8401980320c9423340198032019c10e80a507c6000c20580dd06760c440a0819301ea123c193856102ce061c415882d05b620e407981ba81eb015c1c483ad01ea05941a940dd814a037c02b800301ba33d40748003045e16bc44382551b110376001810100ad006602b80730d7602940018019075e037c06e85570ac203fc080c63f0c8216bc6c440ff8d76000c89f83251741037e16c8bcf0019037635d807300320294205806707c6000c2c38057064a2dfc5d18b8d073603745c383ad00c9037614e94af2945032e2f680ff030102de1e980fa814b000c052801d014f16bc3dc40a5814a000c3fa8595024502966858057000616bc33386bb0f72306400e820307723bba02ecf0506be3aaa001c7f50de202942d7800324e6037c02e8ebd0f6e1d1c2a7876f0c3e015c0cf8d211a16141a02ec0030dde1bc439b81f9134649cc2d780a50d76342c0ac805c8007342c05b85af014a1fd406580a70006037c75e87b726b2582402e811d1a7e0bf2001c0cb0de202dc11c80350b5e1bbc3fa8739000603743db8db90311037606e856f1a4103763a686f1019616bc0528035016e08e40538101052a58a492640cbab9a1eac9f440b78076010c37786f1016e1ce40658625031e0032065c5af008600ec25d40b78b5e037c25d405d874a0cec02e8312814f1aec0ac40a581ba02942408cb6814b02942c886f10dde063c00680dd0fea032a052c0b70d7602940ac8369077e094a052c125016e1bbc378802b13460cfc9f8889d107e1fcc0c7868f014e04cc052930f038a0f52052c0a5183a53bc65a87b3164d04ce9f88219113a230c40e84df261a5864234887c824b02dc37786f10056063c35d81ed0bd22e4a05bc0a70d7604cca7783f2814f1aec5be80a707f20fa460194ef1901029e12280b71922588405340b78d762df40ca82c100561fcc9f8889d112602dc63b8c030d1653bc2d7814f190102de06e8591014e26f405b40dd8d761e5c3cc87710f2a1dbc0928b7d0582320464883e902b22c3c015824504a61fcc06e889d103a224c0a781b509c2019c082414f87d2064c97a9411014250aa092c125111222543b887990d7605641db802b02661fcc12983d3084d04963b787710f321d8c35d81590266094c0a781250fba0d3c0a8815904a60f4c87183ad081e0ee40004151970a2c620a7cb2302822e2a099c3e507ea2e2a092c17729462e6206ecb7d04ae3202054c1250151005e00b80dc8227015c1b0410b82d60c12002c5f50009040e10d822a81ef5c1418640f1874e1602075c0631941030e38c9274817b0b3c138409f8e362ba41af9760812f0adc15481fa810f0eb409c401583fa1622007c0230dee021c011800f001a005401982292e190056011800f003a46a400a803300630cec1cc86e10615005600a800f001a00c400e80ed0d3e525c60492b1299a0bfc24f85b305b240842329178810f021c011800f003a2b9c37b8b292351021e007800d04ce35445e780d8804700543fc80230d12222c7b9800f006a003400a949701b20b7c685822d010e00a611e83d304a5008e00a80230ff2007434186890f1638a2011c00f001a00c493980970d3e0364011837b0419008e0189273003a057a00ac031039600c43ac97bd001a007401180150cbe51ca011c0310eb200a405e8023006a1c6a011c0310eb200a405e800f0046027c083801d0c0e565caea80f701e23934061817d161d02f60068605095a12a4a9681df035500a601887590052027e04f86072baa4a9c38d409f803a181cacb95d5254e3934044c35d15d100a60188759001e007405e8106802b277c075400f802a00a4018800f24e6342c0298603003a1fe42b7837b0e720cd459e87c324ea367c7268ae900222062014d1f9002b1bdc007c00d0062003c8fc80290eb20b7c00a40298052342c00e815a80535a8c270832c802b17ec2de83ef094e49fa007c00f02b200a4270838d06d20052014c159003a0194184874b002b094c16f8416801f003400e866d076e00540078159005200442f6824907260e8c04484e1194a2dfc58e81d52c4216641fe80b5193a0cec64a4089806215bc3fc800d003a0ab414890450e2a20ccb1081531396196c27f9720805300ac27082c0801f005400e82cd00ca138400740159626138414f400d813e005404482f70842003468580310aae0074081832d02161b8401480ba8217464c22b846f08da467c79596a5236d040e33684e109ba087c3bb8cdc813f022400686f6811300540068d0b006247e42b7888b011249cc099408988420ef400886d50dca018601480bb09ba3372014c4e109b60932008cad709c20da2007c32d081900369ed81ff03fa1a1434585af00521fdc35d8d0b2a82)))) (q (q (ReplayFast.packedGroup 6 0x16c4024408381060c94112814903c9020e5a28149005500ee01d8ca48093093ca7587d30faa52fc17e8301106201240f082d703bd02060a295a880f706dc03d920700f62edc0198081051e17fa040c45f08f2445a03dc07b1a162eda03dc09924e6342cbaa83ab0e9e01ec97d97850a8216fc2c2407b80f600cc01584e105dd01ee04c803300f6342c040407ba4e6026401980051e0a3aac0418d0b1de614b4289878b0c02377403d837e8107342cbaa408188de3f940be90e480bb05fc0ea404b80065f5400194870b521e84025814d00b71324adc964480971274029404782b21aec0e38cc50ded010e1f180431ece0d7c0238ff1006a020c02e4047851e00be9a480138086049c9ef8013005e0822009c12727be010c0178f6700b6004c09b835d27cd004e02580130f1618041d583750a2637741e7843122d212d415e800e805f18041479207005e191a021c043008e00d459f404b85a203fa023d3df1e0a010c046911280871b540408dc51e0a009c0219349254e2d8c1338285002e3d9c87790791f3e0b7c168809b02fa011c856803301d6012a040d13d006a020c782403b864a0ae201cc283064a330200bc0c905ba00e400b825307a6029a00bc017007639dc0cb403b802e00eca8882dd05a6005c05480a70072020417082dd002e029430586f90d9e1b3416980a9014e00ec01c87532b760a1405b4009a1da160c00440a7802e029c939803516d65d92054c0a50c1602f2053cd0b00b700d45db402f8c3e3c3200bc0c91a16031c17082dd002e029c017805b166e2e7401c8447192d00be2c882e105ba0b4c00b80c7014e00ac054803b0072028425280330d4a168c0178b6305e20112017c03305760bc47b3802b0d5243d412990f12206428c871808b25a600bc55f88a3115a436495787fd105257cc1508d9d21f2066497a92ce818f0b7417080a700720b741698017018e342c0cb9026818f0f6c97d84ab0a21005e169803b05ba0b8401c80c9018e08bc06680f501e60f4c06f82530492005c11e8273034e0a1471683de81e703d401c82dd05a60324063803b01ee005c07983d30fb609240d394c081ef00e41ee40f580720b8416e82d30192031c93380a507ba03ce17e83d30502094463e85ec819b033405280cd24ce0cfc17e83d313060a042f640cd87a60bc412940c7819200e408980cd06aa1b8c36a814b04c60c8418f80c681cf0ebc19f830b06460cea06fc33b072a0c741d740d1864a079205ed3510df102c61f3864d04de0a4a04ccdbb0f1600e40588d5724e602f417280990756034472982b5292e101a068c0b1017a02641d584c6813300e4172878b24e6037c01f938300662d8c5ca80d102f6108404c848f2ab6547206fc03905ca18046ab9273096a358c02b809d139618fc5ca80d12aa2525c42287730a9903465ca865b023d02f644582d10c02190c30e889107561e2c01f9273235600e40588d572eaa12ec185833b0382173c07b40b181621a2c00740b18bf6513a054c09b006a3c0a04dc08d1a164442046c46f0065020e23d803280db03440844051843a1d943f683fd02861e4a016c6670009008600e83ec801700d4002c0051a163c62002c0051e52002c2d7800e8017002c002800f1e51002e0418f2b1e4a149c0028f290efe008474d800b115223ec2d090a7037217b4acc80008043001479486bb05c20dbc1b9808d07863bba002c0b10c9200847928527017a3a6c01680211e4a24d44538915115223ec002843b00a219b46fc8825013600040dc85a08043001401c80e71e3a19540548021000a10ec74d805100da4d4c79588a7122a0f4406f40e78876001401080a9094a01b47958e9b26a622a448e8051172a3c1c10a80df80020b446dd8e4c80db03cc03640a9804210ec0734021887619b405e80a91e563a6c002802126a60a6c4548f07123a08542448000817b00e40024021800a5dd401040a982ba0012010c021087619b425a40218876014404e80051e3e00fc01080f3025a49140544021807e0144336806d1e4204b401040a988ae3c6a010c09d004241fc0b8884481370b446dd809b1e4d001621d8005017a014405480011dde0b442e582851c9902f621d80de815317b478c8e9b01ea4d4c4568eef102a0b2478f4005800a3cac036c0a900d900162f68f19017a000406f8e9b00a20a5c16880051e0e03fe1e58858817b17b478c80bd1d36037e78c85ed01be01b40548f2b1dde14b496980731152229c48e891506320d2c00040df8bda3c6406f8f2b0a5a4b4c45488a7123a245407f800105ba046479384c51ddd03fe1af8649142901b67938eef000e0a5403640f59e3214b406f8f2a80a33c6402880b19e56020e0548f2708da3c7a028ce9b1dc23c6412e8f2501ea17b402880f51dc23c6474d825d0106195c163802d0bee19b49a98ff710b602c45c088a3114e064c95783f12cbe0c5406984e1107903d674d8ee10106195c1638f190a5a4b4c7fb8b8111464abc2e0965e80a31b747908b9509123c1c028800081e73bbc07986a71e4e0a1402b82aa81e700ac073cf2101bf02a4726409b8d4e3bba02ac4d700aa026a06ec5670b19006600c8cb680cb1f2c060401980ca1d5400e80190d76000c3fa83b70ade161c0ac8d0b0b5e53843d886650ec61dc42608b23161e00ac29c8b2f0fe6282c58c83ad03b9) (q (ReplayFast.packedGroup 6 0x528c983812106525ce45f6407385de016e2d38009044a00ac3fd805a80bb00241128767009209ea02dc11b0056012413d8767002218c4090805b009b5884b2680c90099016e17582870c9a19cc4aa404d8342088c0b982110b4e043c0ce955b2bba2fb4077402b809209ec3b3802d05d61fac09891f902361b7c382804d00de5884125832d0d220ce4015404d8b2604d44a24049a3aa00ce01d8286805b0fdc008402b8e0a156c1dd4011809200ac1928011006500ae0268107005a2c4c2b596a10012329402d8b7f00f2017436f802a80bb00246528049043e01cc02e802a80f3002465283fb111e475406a4073a47a543a02ec009194a164cb108c9c805b01340838b130ad6012403396a1001232943f6802d03aa087c2108c8d00ba028c233833b193600acb8880e118f602d45f6827306522374641888f06ea1d9c2b68277052e07c41e4889480b72c4c0048ca514d600aa026c009194a1fb401681d500922c4c03391f916fe016c026844501aa0564184802b0492159c15190611ae22c72026c05b23f22dfc0048ca50092087c21092b10906124464e80730612165c07e804c80b7002465291f916fe0ff40248b1300ce1fb410f8c450676034c395889d103a0424210962100e500b61338049043e00240168e9707461fe458987f300b60044b108f73162e2c4406c8acd10c2083a02dcb130092218c586402d80920c7c02d802d084218e4034805c805b016c01687f900920c7cb108f730c7201ce004807880b700b43fc8049063e099c004805b2c423dcc1ec807300f332945898b7f193a1214015407380920c7c133821f00221fcc26680d880b7012418f842100d2016c02ec049001232943848c8c80b70124034831f043e25fc3f98979285e030461f827d046a4fba016c267076a099c0164049853e016c0248291074600b61ec802c809301748fc804880bb0a7c00482b9034a0174160836902b2166424280790b463fba02ec0490676016c00483d302b210341248181078e35c202dc38900920a7c3fc800905720b042b390611ee60692024c29f0092164402d96530092002415c81a50b320b0202dc10703c618d4004800f0aae012400882b909160a4c19d805b07c60fac01b82a3057d016e31a87eb109209dc3e5889b2d3a248a024c1e30022002415c804905120a4c33983fb0d6e087402d4049865a01241aa833b053e087408381e30022002415c82c10dee5c448d48273057e1d9c1f5852e80930cb414f810703c6004402489ea80a30a8c01b401189c200440838421053e00243fc82b91ee658840d2838f058201e402886ad09090046270800905721c8400782c100e6108414f86352c4201e42c980110b6201f419686ad043a0172008c01102b21692039c4e100120ae416088e3034a29ac14f405d820e002415c855726625c44160405b843e0a7a02ac767069a1a8c3c740398cce01ea01bc01705c9008631d805c801b11cc8c740099a1616bc00684b100124f6c0fe8cb70fee1aec01084012e3e00dc939879900a615042a281a900b60cca01bc4bb002e3e2a010cd0b0b5e003425d80170b5e003465b86bb006e000c2b8400d801232dc2d78d0b0fee1aec006868b0f361eacb108159004227ec2b783a1007600e40098c0280431a2c00e80828013029465b85af0fee1aec0ac800904a6008475e87b928ba198c07d95ba80430294342868b02222d742dc805503861be2004c6bb00120ad401d9722801302949ed81fd196e16bc68587f7290e43ec04680090ee25174a77936f00aa57f2004c7f71a1616bc05290fb011a32dc35d93db03fe182c05290fb24e60f4c37c877913261b3c3db801d0d1601544368383070e099403980210011023625d84b3001a089c264858e810700ec37e407d8dee5c449324075807e1a7c076949706f212e44d640738076208a031c40b0061018601d80d480ab180c006869f0dd100ee0398024806f1fdc7c540238d76008c8fc803701c621a4683403780ea018435d91f90e4e008c01d821d074e10a444c89390446020c2b593dd016601ec2d88f7310aa01f4086806304621f5436e817301e201540f2813b006e5e12041c0750d3600ea03ac0610d7647e43938023007608741d38429112a222444c882f113a088c05d856b27ba1eec5d38103297233f4659813b0b62588405081610e3e47246c6807b1a060f8c660866728623d7a030c6bb23f21c9c01d802300c201d406b80ba80eb018410e83a7085201262b58bbc8077008c35d8b4510d2089201cc0bf2f9e5e12012c03500f5008e02480250d760e6412183e70076020c011808d019215bc07486bb1a1600d416880871c922f3c90380610195008e01286bb07ce005c01c86bb0046342cafd84ba807300fc11185b10251009635d80750092155c1cc83e7072e026c01f97cb00761424a1686e301ca009401c832b07ca029c38280a9064a32cc5f68cfc815304345f6807c814f146ca87821d0449026e35d86f70d760e5c01d807501060c3a03ac0d10055012635d83e70076012403a809b081200e466283e3007614241cb83b30e4e10b432285ed064a087c5a28cb3084a05e419595068137020c046c39904860f9c129841f07ca17b4139803880eb012435d839904860f9c01f85b129ea53ac28483b30fa61f543228233025a05b403a40498d760e6412183e704a2) (ReplayFast.packedGroup 6 0x1a4109809080bb13ac02e805180da01a410980090121001e0af80068017014400540c185ce5c32035c2e700d5018e1738062817f0b9c073403185ce00c2055c2e7015502f609c800a81770b9c18840b985ce104a047c2e7011d02de8fb800a816b302400540b38a56002a058c273001502a6158800a814f093c00540a397a2002a050c2e7075d026e17383a881330d04005409386ea002a048c2e7073102368d5800a81170b9c27e408985ce0d8a042cd190015020633d800a80fb03a4005407985ce0d4a037c2e7021501b6173833e80d30b9c189406785ce0c2a032c95d00150186180800a80bb0bf4005405b84aa002a02ac2a5001501068d0955b2a5a01044eb90cb0bae3d54229404f87ee0f94141401f80d2007a026d319027900ee042817d0c8900e685a965f232100b6923847b1ee100ae6728b570f0e00aa006c00508fa0032010c0090161001e003801f803e47e4010401f80122d24016802100ae007c10e803b001207549e680550072265c4ca84e1009a2d4201cc01f00120084016805503aa087402b93cd0072138444e881d113220bc0ea804f2c424ac4241820f00de2f6a027c89d103a2264417806f009d01560ea821d00ae4f3444e881d113220bc5aa84e100de2f8201cc009169200b400580d30042015c00f821d03aa4f3444e881d09c20bb2016c02100ae007c01c81e9005a107414c89d9002100b6004802d022900e600f8009022a0a2c008839b1dea07a2010c01f001221cc01c81150ad60084049403990e6007c34d81d4803f199c00f807a801700e400587f30022017402d832506060bcc0048031073201e4a6c8895112e24bc03083af23aa02343b3805526d21e3c3e586ad1245018602d803900ba00241cc800b01320bca02dc03900ba002c030805b04ea1a6c5ba405b8012017401c800b007601940338bf9138a271c63891d509c2016c046406780ca017434d800a80cb002401c805d059a002c4f588991272004413581b10ad60ec2030c01107ea00e402e82cd001627ac44e883f001201840d88c710ed231a4b1085e918b10186004805d0022050401c82cd001627ac44c882f00c22e9c1354061813201760088039001600541898b0500122c1c10f84e100c9016e03381ad00160c9410f803b0ece0fac28e8899113a2254417881d11120bb4082806d03e607dc06783c500220e6c19780810309013644e881d113220bc192821f0ace016c02e8116807347e4005804d064a087c00480112b6a4f3444c889d105e207401c84e11596231c02d81ea807307ac005804d064a087c00480112b6a4f3444d8925112e24bc44e881d107e226446b80390fe6052c37287910b3206fc0f984e103de042423e84750a6501360088039002a08741cd94d9113220bc0268275083a07ac0e98149012101361cd8ef503d500e60048039001609ac1cc821f279a138444c889d160e20bc40e91f901162dda01cc3e3014a47e4624400b80160024637400b8172087c03080391606002c5b9807d07c6102404680110ece0e6ca6c8899105e21fc0f581490dca02441b296252f6631941948c4d0b264b7c63383ad009901f6581877f03d6022463686df03d631b42b480110dee01f40a486d500924772044c1eb00162dcc581809b0022052437280891989026e0f58b030efe004403e8149073617b403590e280172c0c0058c4d0726529c44c882f02ca02e400880671a61002e58180b90136019c008839b0015026e5818039075a31b404cca6b03d5019631a86e1073a0192049ca010021023657f82e318a2023434d8c5280bb05f409f814702120414036805c811b00243fc8c55011a3dcc5b7408d86223144171942511322274417881d09c22bfc045c06f03d502263a680490da900e61828038810f191402485ec810b060c0c640838c3a21e4130407d87ee31ba03cc3f704d501d69b084cb096901265ca804911165eb4379404980120094058955b172a004403c8035004a00fc0ac8223138601ac03a8d0b0092026403e4049802200d45779819009101f6003815f00ae0a3203cc00911161bda039c18b0835003e004800e80d70cfc0ba831280030214000406580ca058a034c06900d60052037c14300b5017606795a880b7086c39980dc801b0014006864480431c8401040459cc60112024c40517a60d44049403381121c6a015c4f313c1005601580c5002a01bc0ca82eb076e1fcc1778009044a1d9445d8010802b00cc00a82eb2c42136c1254015802200ac0628009044a100c1758015037a1a4c2b982c505960edc18994252846159444e88950ce219bc46193191112168cb10824b01b6514ca2b848301164fcc308827b066253ca00ac0150012089200ac2eb2c42092c34885a3009200ac062805b00ba0ff443e862f0c72076c00a8cf5166a0bbc023859906d23fba02ec5a300b9016e2d1805b00bb00ac06282ef0efe00440ac86f72921016eb1085a30ff2015c00a856f0b8e13d4100819a802b1fe4175962104961a442d180490056031409880870242005444e8181294d00560b4870d08862384461941d0a7e130c2ab84e5090600542e3404985d6136c9fe824a80570bbc0398009044a00441fb805d009200ac372805b00de164c2118389065a20240c040738012089400883f70626007c039806f05de012401585930dca09ec6f089471112))) (q (ReplayFast.packedGroup 5 0x342c14283ab097607040098a7106b60d7c2f6401380060eac6858013006a0704321861d1122175416885cf00620192005c003045e00446858013050a175416880650016003620584090155002e14280030baa08bc16880650c860eac0088d0b0026259c01a8083217e342c00780030576019c63e8079017617b41578cfb0c620cac375925b215d001e6858011006a00cc7264003801a002c02b80031a16334481c92730bfa17ac30f8826800700340058057006a4d24bb1926900061d34003400d8016015c0068049002a199ca388336802b0034024803f00164e0c3ae400d8022002c02b802e80071d14001874d190a017cc0c84f9300e4b7c039400b80160a3c00a800d003204bcaad803c803300540068041001600540388047007e003400e822f24d2549400c80a519ca00ac011823c8033003400a807124d20044168806b01250056005828f1a160034499800d001600441d6803524d208bc1168281002a000c00d801919c9006e00186dd07120f8c168809300d201e404881650036102405d876706560db4358401b812201a41f183b7014205041b3887f1132542a00ac02924d10036685800b0eaa014c0548049001600441d6953d00a2004a005c00b006a005c117822d000a003c0068d0b0c7e0a1400a813b0092021c7c6847300ea006caad80848037342c8729081006a023c17490b505a239e400cccc504790056685800b006a001400b85ed0032191401d8473002a3ea407c90e48033002c01a80050bda009c0068d0b002e004400782bb24e6004c00c80a9055e33ec73d835f01f239f400a82d102920504057880f102a4abc4568935007100660448010801b00d4005801902760124043875d27b2003200cc00b006a001400b85ed0032191401d847d002a016487640198032342c003805b0022002c01a8005002e5e0420296cb3032028c04980b301f202d41688579009e011200cc00b0bda342c008803500160224bc0400b80c200640528011001e006c0058035002e02f40c0804d198a07640ac824902962062026c04924e61d2c722401b803200440078037052e0294030862f050a08b400d809b03022c7402e84e1266a1a4c026401b8ff2003c01b86410e2a26fcb678dd3034605bc00d8095013a47b4045401980c21904685806d05a20a1411680bd0132024c0c08b1d0032138420a8cc510320124939807680db004403086410c7e00d416882dd050a08b4036809b00f501b63fc80091a161c546ee96cf1f1e08140ff862b0ba6030ca7c9755009201b2030c007166a3214106405d87360e2c590402980ae08b4117801709d6017416880a500523594030806d80da) (q (ReplayFast.packedGroup 4 0x36001822f000e190c7ae85d50016003c01b8001007e020c1619284800f002c0078037045e0004024803f000600349ec804702ba339c0af800712650036685800d006a0004024893324d22d5c0098003002a02dc03e4015800600c2009cb95000100360058011006a0004024813b1a1633945ab835b08ee021a005c0010092002c00680350f1604ba006c00b0002012401f8003006a08bc1688013011a003400a8d0b1eba3e3400180c0802b004c0068001007e08bc168808d006a002c024800300622202009c0010006011c2da815e801b00d40058001009201fa005c003075608bc01a8001009254b40e84007902e321402a870680030004685800f002e000c25d84b500961bda000cd0b000e0a3c000800b001a004401a809712fa004c140822d045e02c4053808100fa4b9c383400180160034008803500863d9c753828f0001002e168800d004a002c004828f006a04bc0498003006202e4016926080272d5c00180310d7602fa005cd0b004a003400582d1006a000c14a815716ae32148fd809300c62312006c011006a001c903800d1a16027a006c035000e01ec001800d05a200d4003920700f6004400b8d0b001e000c25d805315d21c6c049835700de00c476087a70f3a0dda006c00d0161001e008800f045e005c01a8003000e) (ReplayFast.packedGroup 1 0x2008401240018022000c0008667003e0ed405680048003002400080490006002c01a8011000e342c1d58f5d1c3a00347c68eb90565)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37604 : (runProg 6 (evenMask 217) (s37604,get4 s37604 0) p37604).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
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
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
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
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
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
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h32 h36 h76 h82 h88 h90 h100 h102 h104 h106 h112 h120
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u96 := (R u32 Z1606 32)
  have u38 := (R u102 Z1924 102)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s37604 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3321,Z7106,(R u1 Z4 1)⟩,⟨(R u79 Z744 79),Z4648,(R Z7751 u104 104),(R u79 Z744 79)⟩,⟨Z1518,(R Z5332 u90 90),Z1518,Z1518⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6450,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3572,Z7333,(R u1 Z199 1)⟩,⟨(R u82 Z998 82),Z4807,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u36 Z1844 36),(R (R Z5525 u90 90) u106 106),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨Z2788,Z6682,Z2788,Z2788⟩⟩,⟨⟨Z374,Z3763,(R Z7520 u88 88),Z374⟩,⟨(R Z1180 u88 88),(R (R Z4959 u76 76) u106 106),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2133 u106 106),(R Z5866 u120 120),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3019 63),(R Z6803 u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z581,(R Z4060 u76 76),Z7641,Z581⟩,⟨Z1389,(R Z5113 u90 90),Z1389,Z1389⟩,⟨Z2326,Z6122,Z2326,Z2326⟩,⟨Z3182,Z6896,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3412,Z7127,(R (R u65 Z34 65) u81 81)⟩,⟨(R u79 Z786 79),(R Z4724 u120 120),Z7770,(R u79 Z786 79)⟩,⟨(R u32 (R Z1627 u31 31) 32),Z5392,(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨(R u113 Z2624 113),Z6522,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z247,Z3620,(R Z7399 u88 88),Z247⟩,⟨Z1048,(R Z4846 u120 120),Z1048,Z1048⟩,⟨(R u102 Z1957 102),(R Z5580 u90 90),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2855 u120 120),Z6727,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u1 Z415 1),Z3827,(R (R Z7548 u88 88) u104 104),(R u1 Z415 1)⟩,⟨(R u32 Z1200 32),(R Z4990 u76 76),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2150,Z5959,Z2150,Z2150⟩,⟨Z3071,Z6823,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z648 79),Z4140,(R Z7667 u104 104),(R u79 Z648 79)⟩,⟨Z1410,(R Z5180 u120 120),Z1410,Z1410⟩,⟨(R (R Z2374 u38 38) u48 48),Z6255,(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,⟨Z3215,Z6959,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3458,Z7151,(R u65 Z70 65)⟩,⟨Z935,(R Z4750 u76 76),(R Z7819 u104 104),Z935⟩,⟨Z1765,(R (R Z5424 u90 90) u106 106),Z1765,Z1765⟩,⟨Z2688,Z6566,Z2688,Z2688⟩⟩,⟨⟨(R u102 Z286 102),Z3683,(R Z7437 u104 104),(R u102 Z286 102)⟩,⟨Z1080,Z4897,Z1080,Z1080⟩,⟨Z1989,(R Z5706 u120 120),Z1989,Z1989⟩,⟨(R u49 Z2921 49),Z6746,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z471,Z3864,Z7567,Z471⟩,⟨Z1280,(R Z5049 u76 76),Z1280,Z1280⟩,⟨Z2217,Z6010,Z2217,Z2217⟩,⟨Z3107,Z6839,Z3107,Z3107⟩⟩,⟨⟨Z695,Z4320,Z7694,Z695⟩,⟨(R Z1468 u31 31),(R Z5215 u106 106),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R u112 Z2496 112),(R Z6323 u104 104),(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨(R u63 Z3234 63),(R Z6994 u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨Z139,Z3524,Z7170,Z139⟩,⟨(R Z966 u81 81),(R Z4781 u120 120),Z7847,(R Z966 u81 81)⟩,⟨(R u36 Z1824 36),(R Z5492 u106 106),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2733 113),(R Z6631 u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3722,(R Z7500 u88 88),(R u79 Z334 79)⟩,⟨(R u82 Z1121 82),(R Z4924 u76 76),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u36 Z2049 36),(R Z5838 u106 106),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2978,Z6781,Z2978,Z2978⟩⟩,⟨⟨Z512,(R Z3973 u76 76),Z7602,Z512⟩,⟨(R Z1309 u18 18),(R Z5081 u106 106),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨(R u36 Z2251 36),Z6058,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3123,(R Z6866 u104 104),Z3123,Z3123⟩⟩,⟨⟨Z720,Z4424,Z7730,Z720⟩,⟨Z1499,(R Z5297 u106 106),Z1499,Z1499⟩,⟨(R u113 Z2531 113),(R Z6382 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3259 127),(R Z7083 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3327,(R Z7111 u104 104),(R u1 Z12 1)⟩,⟨(R u79 Z749 79),(R (R Z4663 u106 106) u120 120),Z7755,(R u79 Z749 79)⟩,⟨Z1534,(R Z5338 u90 90),Z1534,Z1534⟩,⟨(R u113 Z2575 113),Z6459,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3589,(R Z7346 u104 104),(R u1 Z212 1)⟩,⟨Z1005,(R Z4813 u90 90),Z1005,Z1005⟩,⟨(R Z1893 u38 38),(R (R Z5559 u90 90) u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u102 Z2798 102),Z6702,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨Z378,Z3774,(R Z7525 u88 88),Z378⟩,⟨Z1186,(R (R Z4966 u76 76) u90 90),Z1186,Z1186⟩,⟨Z2138,Z5883,Z2138,Z2138⟩,⟨(R u63 Z3030 63),Z6807,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z588,(R Z4092 u76 76),Z7646,Z588⟩,⟨Z1394,Z5126,Z1394,Z1394⟩,⟨(R Z2343 u111 111),(R Z6143 u104 104),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3196,Z6929,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3420,Z7132,(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4734 u76 76),(R Z7779 u104 104),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u32 (R Z1631 u31 31) 32),(R Z5401 u106 106),(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨(R u113 Z2635 113),Z6535,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z268,Z3637,(R Z7408 u88 88),Z268⟩,⟨Z1057,Z4878,Z1057,Z1057⟩,⟨(R u102 Z1967 102),Z5626,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2873,Z6732,Z2873,Z2873⟩⟩,⟨⟨(R u65 Z437 65),Z3831,(R Z7552 u88 88),(R u65 Z437 65)⟩,⟨Z1235,(R Z5030 u76 76),Z1235,Z1235⟩,⟨Z2154,Z5978,Z2154,Z2154⟩,⟨Z3091,Z6827,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z659 79),Z4172,(R Z7672 u104 104),(R u79 Z659 79)⟩,⟨Z1414,(R Z5191 u120 120),Z1414,Z1414⟩,⟨(R u102 Z2382 102),Z6282,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3220,Z6972,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3464,(R Z7156 u104 104),(R u1 Z92 1)⟩,⟨Z939,(R Z4754 u90 90),(R Z7829 u104 104),Z939⟩,⟨Z1808,(R Z5430 u90 90),Z1808,Z1808⟩,⟨(R Z2697 u100 100),Z6579,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u102 Z293 102),Z3694,(R Z7446 u104 104),(R u102 Z293 102)⟩,⟨Z1090,(R Z4905 u76 76),Z1090,Z1090⟩,⟨Z2015,(R Z5821 u106 106),Z2015,Z2015⟩,⟨(R u113 Z2940 113),Z6766,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z475,Z3874,Z7576,Z475⟩,⟨(R (R Z1286 u81 81) u90 90),Z5057,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2230,Z6019,Z2230,Z2230⟩,⟨Z3111,Z6844,Z3111,Z3111⟩⟩,⟨⟨Z704,Z4364,Z7700,Z704⟩,⟨(R Z1473 u31 31),(R Z5223 u90 90),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),Z6339,(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,⟨(R u63 Z3239 63),(R Z7016 u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3542,(R Z7307 u88 88),(R u36 Z160 36)⟩,⟨Z975,(R Z4785 u90 90),Z975,Z975⟩,⟨(R u36 Z1828 36),Z5501,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2744 113),(R Z6643 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3733,(R (R Z7505 u88 88) u104 104),(R u79 Z343 79)⟩,⟨Z1130,(R Z4937 u76 76),Z1130,Z1130⟩,⟨Z2096,(R (R Z5844 u106 106) u120 120),Z2096,Z2096⟩,⟨Z2987,(R Z6786 u104 104),Z2987,Z2987⟩⟩,⟨⟨(R u15 Z531 15),(R Z3993 u90 90),(R Z7616 u104 104),(R u15 Z531 15)⟩,⟨Z1341,Z5086,Z1341,Z1341⟩,⟨Z2258,Z6067,Z2258,Z2258⟩,⟨(R u63 Z3140 63),Z6871,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4452,Z7735,(R u15 Z726 15)⟩,⟨(R u32 Z1503 32),(R Z5311 u120 120),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u113 Z2537 113),(R Z6394 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3265 63),(R (R Z7088 u88 88) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3375,Z7115,(R u65 Z21 65)⟩,⟨(R (R u79 Z757 79) u111 111),Z4676,Z7759,(R (R u79 Z757 79) u111 111)⟩,⟨(R (R Z1547 u90 90) u96 96),Z5346,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u49 Z2597 49),Z6482,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3602,Z7374,(R u65 Z226 65)⟩,⟨(R u82 Z1012 82),(R Z4821 u90 90),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u102 Z1899 102),(R (R Z5567 u90 90) u106 106),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z2814 63),Z6710,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z400 u88 88),Z3810,(R Z7529 u88 88),(R Z400 u88 88)⟩,⟨(R u32 Z1190 32),(R (R Z4974 u76 76) u90 90),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2142,Z5915,Z2142,Z2142⟩,⟨(R u127 Z3049 127),Z6815,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z618,(R Z4116 u76 76),Z7650,Z618⟩,⟨(R u32 Z1399 32),Z5137,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2348,Z6159,Z2348,Z2348⟩,⟨Z3200,Z6936,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3436,Z7136,(R u65 Z62 65)⟩,⟨(R u82 Z906 82),(R Z4738 u76 76),Z7790,(R u82 Z906 82)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5409 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u36 Z2655 36),Z6546,(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨(R Z272 u38 38),Z3654,Z7422,(R Z272 u38 38)⟩,⟨(R Z1070 u81 81),(R Z4884 u106 106),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z5650 u120 120),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2880,Z6737,Z2880,Z2880⟩⟩,⟨⟨(R u65 Z447 65),Z3848,(R Z7557 u88 88),(R u65 Z447 65)⟩,⟨Z1242,(R (R Z5037 u76 76) u106 106),Z1242,Z1242⟩,⟨Z2159,Z5991,Z2159,Z2159⟩,⟨Z3095,Z6831,Z3095,Z3095⟩⟩,⟨⟨Z682,(R Z4200 u90 90),Z7683,Z682⟩,⟨(R (R Z1442 u90 90) u96 96),Z5196,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u112 (R u102 Z2389 102) 112),Z6298,(R u112 (R u102 Z2389 102) 112),(R u112 (R u102 Z2389 102) 112)⟩,⟨Z3224,Z6979,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3500,Z7160,(R u65 Z116 65)⟩,⟨Z948,Z4767,Z7833,Z948⟩,⟨(R Z1814 u100 100),(R Z5451 u120 120),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2701 49),Z6590,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3703,(R Z7471 u104 104),(R u15 Z305 15)⟩,⟨(R u82 Z1107 82),(R Z4909 u76 76),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R (R Z2024 u104 104) u111 111),Z5826,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u113 Z2952 113),Z6771,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z483,Z3879,Z7583,Z483⟩,⟨Z1292,(R Z5066 u106 106),Z1292,Z1292⟩,⟨(R Z2238 u111 111),Z6027,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3115,(R Z6849 u104 104),Z3115,Z3115⟩⟩,⟨⟨Z710,(R Z4392 u90 90),(R Z7714 u104 104),Z710⟩,⟨Z1481,(R Z5234 u90 90),Z1481,Z1481⟩,⟨(R u49 Z2515 49),(R Z6362 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3248 127),(R Z7020 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨Z179,Z3553,(R (R Z7313 u88 88) u104 104),Z179⟩,⟨Z979,Z4793,Z979,Z979⟩,⟨(R u36 Z1832 36),Z5508,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2764,Z6654,Z2764,Z2764⟩⟩,⟨⟨Z353,Z3739,(R Z7512 u88 88),Z353⟩,⟨(R Z1154 u31 31),(R (R Z4945 u76 76) u106 106),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2108,(R (R Z5851 u106 106) u120 120),Z2108,Z2108⟩,⟨Z3002,(R Z6795 u88 88),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z556 79),(R Z4024 u106 106),Z7631,(R u79 Z556 79)⟩,⟨(R Z1366 u31 31),(R Z5095 u106 106),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),Z6082,(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,⟨(R u127 Z3154 127),Z6877,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4488 u106 106),Z7739,(R u15 Z731 15)⟩,⟨Z1510,Z5315,Z1510,Z1510⟩,⟨(R u49 Z2543 49),Z6406,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z7092 u88 88),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3393,(R Z7121 u104 104),(R u65 Z27 65)⟩,⟨(R u32 (R u15 Z761 15) 32),(R Z4699 u120 120),Z7763,(R u32 (R u15 Z761 15) 32)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5360 u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2610 49),Z6495,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3616,Z7385,(R u65 Z237 65)⟩,⟨Z1025,(R Z4831 u106 106),Z1025,Z1025⟩,⟨(R u102 Z1906 102),(R Z5572 u90 90),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2847 127),(R Z6717 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3816,(R Z7536 u88 88),(R (R Z404 u88 88) u104 104)⟩,⟨(R u32 Z1196 32),(R (R Z4984 u76 76) u106 106),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2146,Z5943,Z2146,Z2146⟩,⟨(R u127 Z3057 127),Z6819,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4125,Z7655,(R u15 Z634 15)⟩,⟨(R u32 Z1405 32),(R Z5173 u106 106),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2367,Z6242,Z2367,Z2367⟩,⟨Z3210,(R (R Z6952 u88 88) u104 104),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3452,Z7141,(R u65 Z66 65)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R Z4745 u76 76),(R Z7802 u104 104),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5417,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u36 Z2666 36),Z6558,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨Z281,Z3666,(R Z7427 u104 104),Z281⟩,⟨(R Z1075 u81 81),(R Z4891 u120 120),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u102 Z1975 102),(R (R Z5690 u106 106) u120 120),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2884,Z6742,Z2884,Z2884⟩⟩,⟨⟨Z455,Z3860,(R Z7563 u88 88),Z455⟩,⟨Z1260,(R Z5042 u76 76),Z1260,Z1260⟩,⟨Z2211,Z5999,Z2211,Z2211⟩,⟨Z3100,Z6835,Z3100,Z3100⟩⟩,⟨⟨Z691,(R Z4303 u120 120),Z7687,Z691⟩,⟨Z1452,Z5207,Z1452,Z1452⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6311,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3228,Z6983,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3510,Z7165,(R u65 Z127 65)⟩,⟨Z952,Z4771,Z7839,Z952⟩,⟨(R u36 Z1820 36),Z5486,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u49 Z2719 49),(R Z6603 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z317 15),Z3713,(R Z7490 u88 88),(R u15 Z317 15)⟩,⟨Z1111,(R Z4920 u76 76),Z1111,Z1111⟩,⟨(R Z2029 u111 111),Z5831,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u113 Z2958 113),Z6776,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),Z3883,Z7588,(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1300,(R Z5074 u90 90),Z1300,Z1300⟩,⟨(R u36 Z2244 36),Z6042,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3119,Z6854,Z3119,Z3119⟩⟩,⟨⟨Z716,(R (R Z4412 u90 90) u120 120),Z7720,Z716⟩,⟨Z1494,Z5290,Z1494,Z1494⟩,⟨(R u113 Z2526 113),(R Z6370 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3253 127),(R Z7054 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3561,(R Z7319 u88 88),(R (R Z192 u76 76) u100 100)⟩,⟨Z989,(R Z4799 u90 90),Z989,Z989⟩,⟨(R u36 Z1836 36),(R Z5516 u90 90),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R Z2777 u38 38),Z6674,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z365,Z3745,(R Z7516 u88 88),Z365⟩,⟨Z1171,(R Z4950 u76 76),Z1171,Z1171⟩,⟨Z2125,Z5856,Z2125,Z2125⟩,⟨(R (R Z3015 u90 90) u106 106),(R (R Z6799 u88 88) u104 104),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z569,Z4044,(R Z7636 u104 104),Z569⟩,⟨Z1375,(R Z5102 u90 90),Z1375,Z1375⟩,⟨Z2316,Z6098,Z2316,Z2316⟩,⟨(R u127 Z3165 127),Z6883,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4624 u106 106),Z7747,(R u15 Z737 15)⟩,⟨(R u32 Z1514 32),Z5325,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u49 Z2549 49),Z6430,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 (R u112 Z3296 112) 127),Z7096,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3324,Z7107,(R u1 Z5 1)⟩,⟨(R u79 Z745 79),(R Z4652 u106 106),(R Z7752 u104 104),(R u79 Z745 79)⟩,⟨Z1519,(R (R Z5333 u90 90) u106 106),Z1519,Z1519⟩,⟨(R u113 Z2572 113),Z6454,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3575,Z7334,(R u1 Z200 1)⟩,⟨(R u82 Z999 82),(R Z4810 u120 120),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z1871,(R (R Z5529 u90 90) u120 120),Z1871,Z1871⟩,⟨(R u102 Z2789 102),Z6686,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨Z375,Z3765,(R Z7521 u88 88),Z375⟩,⟨Z1181,(R (R Z4963 u76 76) u120 120),Z1181,Z1181⟩,⟨(R Z2134 u106 106),(R Z5867 u120 120),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3023 63),(R Z6804 u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z585,(R Z4064 u76 76),Z7642,Z585⟩,⟨Z1390,(R Z5114 u90 90),Z1390,Z1390⟩,⟨Z2327,Z6126,Z2327,Z2327⟩,⟨Z3188,Z6900,Z3188,Z3188⟩⟩⟩,⟨⟨⟨Z35,Z3415,Z7128,Z35⟩,⟨(R u112 (R u79 Z788 79) 112),(R Z4728 u120 120),(R Z7776 u104 104),(R u112 (R u79 Z788 79) 112)⟩,⟨(R u32 (R Z1628 u31 31) 32),(R Z5394 u120 120),(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,⟨(R u113 Z2632 113),Z6526,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z258,Z3632,(R Z7400 u88 88),Z258⟩,⟨Z1051,Z4848,Z1051,Z1051⟩,⟨(R u102 Z1958 102),(R (R Z5584 u90 90) u120 120),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2863,Z6728,Z2863,Z2863⟩⟩,⟨⟨(R u1 Z423 1),Z3828,(R (R Z7549 u88 88) u104 104),(R u1 Z423 1)⟩,⟨Z1201,(R (R Z4995 u76 76) u106 106),Z1201,Z1201⟩,⟨Z2151,Z5966,Z2151,Z2151⟩,⟨Z3085,Z6824,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z656 79),Z4144,(R Z7668 u104 104),(R u79 Z656 79)⟩,⟨(R u32 Z1411 32),(R Z5184 u120 120),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u112 (R u102 Z2376 102) 112),Z6262,(R u112 (R u102 Z2376 102) 112),(R u112 (R u102 Z2376 102) 112)⟩,⟨Z3216,(R Z6964 u104 104),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3460,(R Z7152 u104 104),(R u82 (R u65 Z71 65) 82)⟩,⟨Z936,Z4751,(R Z7822 u104 104),Z936⟩,⟨(R u36 Z1770 36),(R Z5426 u90 90),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R (R Z2694 u100 100) u120 120),Z6567,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩⟩,⟨⟨Z287,Z3686,Z7441,Z287⟩,⟨Z1084,(R Z4901 u120 120),Z1084,Z1084⟩,⟨Z1998,(R Z5817 u106 106),Z1998,Z1998⟩,⟨(R u49 Z2927 49),Z6747,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z472,Z3866,Z7568,Z472⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z5054 u76 76) u120 120),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2219,Z6011,Z2219,Z2219⟩,⟨Z3108,(R Z6841 u104 104),Z3108,Z3108⟩⟩,⟨⟨Z696,(R Z4344 u106 106),Z7695,Z696⟩,⟨(R Z1469 u31 31),(R Z5219 u120 120),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),Z6326,(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,⟨(R u63 Z3235 63),Z6999,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨Z141,Z3525,Z7171,Z141⟩,⟨(R Z967 u81 81),Z4782,Z7850,(R Z967 u81 81)⟩,⟨(R u36 Z1825 36),(R Z5493 u106 106),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2738 113),(R Z6635 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3724,(R Z7501 u88 88),(R u79 Z335 79)⟩,⟨Z1122,(R (R Z4930 u76 76) u106 106),Z1122,Z1122⟩,⟨(R (R Z2054 u38 38) u48 48),(R (R Z5840 u106 106) u120 120),(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨Z2981,Z6782,Z2981,Z2981⟩⟩,⟨⟨(R u15 Z517 15),(R Z3975 u76 76),Z7604,(R u15 Z517 15)⟩,⟨(R Z1310 u18 18),Z5082,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2252,Z6062,Z2252,Z2252⟩,⟨Z3124,(R Z6867 u104 104),Z3124,Z3124⟩⟩,⟨⟨Z721,Z4440,Z7731,Z721⟩,⟨Z1500,(R Z5304 u120 120),Z1500,Z1500⟩,⟨(R u113 Z2532 113),(R Z6386 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3261 127),(R Z7084 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3353,Z7112,(R u1 Z18 1)⟩,⟨(R u79 Z751 79),(R (R Z4664 u106 106) u120 120),Z7756,(R u79 Z751 79)⟩,⟨Z1535,(R Z5339 u90 90),Z1535,Z1535⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z6466 u104 104),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3591,Z7350,(R u1 Z213 1)⟩,⟨Z1006,(R Z4814 u90 90),Z1006,Z1006⟩,⟨(R Z1894 u38 38),(R Z5560 u90 90),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 Z2799 102),Z6703,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨Z379,Z3793,(R Z7526 u88 88),Z379⟩,⟨(R u32 Z1187 32),(R (R Z4967 u76 76) u90 90),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2139,Z5891,Z2139,Z2139⟩,⟨(R u63 Z3035 63),Z6808,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z589,(R (R Z4096 u76 76) u106 106),Z7647,Z589⟩,⟨(R u32 Z1395 32),(R Z5131 u106 106),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2344 u111 111),Z6147,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3197,(R Z6932 u88 88),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3432,Z7133,(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4735 u76 76),(R Z7781 u104 104),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5402 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2636 113),Z6538,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3639,(R Z7409 u88 88),(R Z269 u38 38)⟩,⟨Z1058,(R Z4880 u120 120),Z1058,Z1058⟩,⟨(R u102 Z1968 102),(R (R Z5635 u106 106) u120 120),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2874,(R Z6734 u88 88),Z2874,Z2874⟩⟩,⟨⟨(R u65 Z440 65),Z3832,(R Z7553 u88 88),(R u65 Z440 65)⟩,⟨Z1236,(R Z5031 u76 76),Z1236,Z1236⟩,⟨Z2155,Z5982,Z2155,Z2155⟩,⟨Z3092,Z6828,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z660 79),(R Z4180 u120 120),Z7674,(R u79 Z660 79)⟩,⟨Z1418,Z5193,Z1418,Z1418⟩,⟨(R u102 Z2383 102),Z6286,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3221,Z6973,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3465,(R Z7157 u104 104),(R u1 Z100 1)⟩,⟨Z940,(R Z4761 u106 106),(R Z7830 u104 104),Z940⟩,⟨Z1809,Z5431,Z1809,Z1809⟩,⟨(R (R Z2698 u100 100) u120 120),Z6582,(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩⟩,⟨⟨Z294,Z3697,Z7450,Z294⟩,⟨Z1091,(R Z4906 u76 76),Z1091,Z1091⟩,⟨Z2016,(R Z5822 u106 106),Z2016,Z2016⟩,⟨(R u113 Z2943 113),Z6767,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z478,Z3875,Z7577,Z478⟩,⟨(R Z1287 u81 81),Z5058,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2231,Z6022,Z2231,Z2231⟩,⟨Z3112,Z6845,Z3112,Z3112⟩⟩,⟨⟨Z705,Z4368,Z7702,Z705⟩,⟨Z1478,(R (R Z5228 u90 90) u106 106),Z1478,Z1478⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),(R Z6350 u88 88),(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨(R u63 Z3241 63),(R Z7017 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3545,(R Z7308 u88 88),(R u36 Z161 36)⟩,⟨Z976,Z4786,Z976,Z976⟩,⟨(R u36 Z1829 36),Z5502,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u113 Z2745 113),(R Z6646 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3735,(R Z7508 u88 88),(R u79 Z344 79)⟩,⟨Z1132,(R (R Z4938 u76 76) u90 90),Z1132,Z1132⟩,⟨Z2104,(R Z5845 u106 106),Z2104,Z2104⟩,⟨Z2989,Z6790,Z2989,Z2989⟩⟩,⟨⟨(R u79 Z550 79),(R Z3996 u90 90),(R Z7617 u104 104),(R u79 Z550 79)⟩,⟨Z1343,Z5087,Z1343,Z1343⟩,⟨(R u36 Z2262 36),Z6070,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨(R u127 Z3151 127),Z6873,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4460 u120 120),Z7736,(R u15 Z727 15)⟩,⟨(R u32 Z1504 32),Z5312,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6395 u88 88),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u63 Z3266 63),(R Z7089 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3378,Z7116,(R u65 Z23 65)⟩,⟨Z758,(R Z4684 u120 120),Z7760,Z758⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5349 u120 120),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u49 Z2598 49),Z6486,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3613,(R Z7380 u104 104),(R u65 Z227 65)⟩,⟨Z1016,(R (R Z4823 u90 90) u120 120),Z1016,Z1016⟩,⟨(R u102 Z1900 102),(R (R (R Z5569 u90 90) u106 106) u120 120),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u63 Z2815 63),Z6713,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z401 u104 104),Z3811,(R Z7530 u88 88),(R Z401 u104 104)⟩,⟨(R u32 Z1191 32),(R (R (R Z4976 u76 76) u90 90) u120 120),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2143,Z5931,Z2143,Z2143⟩,⟨(R u127 Z3050 127),Z6816,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4120 u76 76),Z7651,(R u15 Z621 15)⟩,⟨(R u32 Z1400 32),(R Z5165 u106 106),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2354,Z6163,Z2354,Z2354⟩,⟨Z3201,(R Z6939 u104 104),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3437,(R Z7138 u104 104),(R u65 Z63 65)⟩,⟨(R (R u82 (R Z911 u81 81) 82) u90 90),(R Z4739 u76 76),Z7793,(R (R u82 (R Z911 u81 81) 82) u90 90)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5410,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u36 Z2661 36),Z6547,(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨(R Z273 u38 38),Z3661,Z7423,(R Z273 u38 38)⟩,⟨(R Z1071 u81 81),(R (R Z4886 u106 106) u120 120),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z5651 u120 120),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2881,Z6738,Z2881,Z2881⟩⟩,⟨⟨(R u65 Z449 65),Z3849,(R Z7558 u88 88),(R u65 Z449 65)⟩,⟨Z1248,(R (R (R Z5039 u76 76) u106 106) u120 120),Z1248,Z1248⟩,⟨Z2162,Z5994,Z2162,Z2162⟩,⟨Z3096,(R Z6832 u104 104),Z3096,Z3096⟩⟩,⟨⟨Z688,(R Z4260 u90 90),Z7684,Z688⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z5201 u106 106),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u112 Z2390 112),Z6302,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3225,Z6980,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3501,Z7161,(R u65 Z117 65)⟩,⟨Z949,Z4768,Z7835,Z949⟩,⟨(R Z1815 u100 100),Z5452,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2705 49),Z6591,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3706,(R Z7472 u104 104),(R u15 Z308 15)⟩,⟨(R u82 Z1108 82),(R (R Z4914 u76 76) u106 106),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R (R Z2025 u104 104) u111 111),Z5827,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u113 Z2953 113),(R Z6772 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z484,Z3880,Z7585,Z484⟩,⟨Z1294,(R Z5070 u120 120),Z1294,Z1294⟩,⟨(R Z2240 u111 111),Z6030,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3116,Z6850,Z3116,Z3116⟩⟩,⟨⟨Z711,(R (R Z4396 u90 90) u106 106),(R Z7715 u104 104),Z711⟩,⟨Z1482,(R Z5240 u106 106),Z1482,Z1482⟩,⟨(R u49 Z2518 49),(R Z6363 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3249 127),(R Z7021 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3557,(R Z7314 u88 88),(R Z188 u76 76)⟩,⟨Z980,(R Z4796 u120 120),Z980,Z980⟩,⟨(R u36 Z1833 36),(R Z5509 u90 90),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2768,Z6655,Z2768,Z2768⟩⟩,⟨⟨Z356,Z3741,(R Z7513 u88 88),Z356⟩,⟨(R Z1155 u31 31),(R Z4946 u76 76),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2109,(R Z5852 u106 106),Z2109,Z2109⟩,⟨(R Z3012 u106 106),(R Z6796 u88 88),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 Z557 79),Z4028,Z7632,(R u79 Z557 79)⟩,⟨Z1369,(R Z5099 u120 120),Z1369,Z1369⟩,⟨Z2295,Z6090,Z2295,Z2295⟩,⟨(R u127 Z3162 127),Z6880,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4492,Z7740,(R u15 Z732 15)⟩,⟨(R u32 Z1511 32),Z5319,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u49 Z2544 49),Z6410,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z7093 u88 88),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3395,Z7123,(R u65 Z28 65)⟩,⟨(R u15 Z763 15),(R Z4700 u120 120),Z7765,(R u15 Z763 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5362,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2621 113),(R Z6507 u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3617,Z7389,(R u65 Z238 65)⟩,⟨Z1044,(R Z4835 u120 120),Z1044,Z1044⟩,⟨Z1923,(R (R Z5574 u90 90) u120 120),Z1923,Z1923⟩,⟨(R u127 Z2849 127),Z6719,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3817,(R (R Z7539 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u32 Z1197 32),(R Z4986 u76 76),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2147,Z5954,Z2147,Z2147⟩,⟨(R u127 Z3061 127),Z6820,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4127,Z7657,(R u79 Z645 79)⟩,⟨(R u32 Z1406 32),(R (R Z5175 u106 106) u120 120),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R (R Z2369 u38 38) u48 48),Z6246,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨Z3212,(R Z6956 u88 88),Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3454,Z7142,(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u90 90),(R Z4746 u76 76),Z7804,(R (R u82 (R Z915 u81 81) 82) u90 90)⟩,⟨Z1712,(R Z5418 u90 90),Z1712,Z1712⟩,⟨(R u36 Z2667 36),Z6559,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u102 Z282 102),Z3668,Z7431,(R u102 Z282 102)⟩,⟨Z1076,Z4893,Z1076,Z1076⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z5692 u106 106),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z2885,Z6743,Z2885,Z2885⟩⟩,⟨⟨Z459,Z3861,(R Z7564 u88 88),Z459⟩,⟨Z1273,(R Z5045 u76 76),Z1273,Z1273⟩,⟨Z2212,(R Z6002 u104 104),Z2212,Z2212⟩,⟨Z3101,Z6836,Z3101,Z3101⟩⟩,⟨⟨Z692,(R Z4304 u120 120),Z7688,Z692⟩,⟨Z1457,(R Z5208 u90 90),Z1457,Z1457⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6314,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3229,(R Z6985 u104 104),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3517,Z7166,(R u65 Z128 65)⟩,⟨Z960,Z4772,Z7841,Z960⟩,⟨(R u36 Z1821 36),(R Z5488 u106 106),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2727 113),Z6610,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3716,(R (R Z7494 u88 88) u104 104),(R u15 Z320 15)⟩,⟨Z1112,(R Z4921 u76 76),Z1112,Z1112⟩,⟨(R u36 Z2036 36),(R Z5835 u120 120),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2961,Z6777,Z2961,Z2961⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),Z3885,(R Z7590 u104 104),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1301,Z5075,Z1301,Z1301⟩,⟨Z2245,(R Z6046 u88 88),Z2245,Z2245⟩,⟨Z3120,Z6855,Z3120,Z3120⟩⟩,⟨⟨Z717,(R Z4416 u90 90),Z7724,Z717⟩,⟨Z1495,(R Z5293 u106 106),Z1495,Z1495⟩,⟨(R u113 Z2527 113),(R (R Z6374 u88 88) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3254 127),Z7065,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3563,Z7329,(R (R Z193 u76 76) u100 100)⟩,⟨Z990,Z4800,Z990,Z990⟩,⟨(R u36 Z1837 36),(R (R Z5518 u90 90) u120 120),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R Z2778 u38 38),Z6675,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z366,Z3746,(R Z7517 u88 88),Z366⟩,⟨(R Z1176 u88 88),(R (R Z4952 u76 76) u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2128,(R Z5860 u120 120),Z2128,Z2128⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6800 u88 88),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z577,Z4048,Z7638,Z577⟩,⟨Z1381,(R Z5103 u90 90),Z1381,Z1381⟩,⟨Z2318,Z6106,Z2318,Z2318⟩,⟨(R u127 Z3166 127),(R Z6887 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4628,(R Z7748 u104 104),(R (R u15 Z741 15) u31 31)⟩,⟨(R u32 Z1515 32),Z5326,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u113 Z2568 113),Z6438,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3317,Z7097,Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3325,Z7108,(R u1 Z6 1)⟩,⟨(R u79 Z747 79),(R Z4656 u106 106),(R Z7753 u104 104),(R u79 Z747 79)⟩,⟨Z1520,(R Z5334 u90 90),Z1520,Z1520⟩,⟨(R u113 Z2573 113),Z6455,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3578,(R Z7336 u104 104),(R u1 Z201 1)⟩,⟨(R u82 Z1000 82),Z4811,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1885,(R Z5530 u90 90),Z1885,Z1885⟩,⟨(R u102 Z2796 102),Z6691,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z376,Z3771,(R Z7522 u88 88),Z376⟩,⟨(R u32 Z1184 32),(R Z4964 u76 76),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2135,Z5868,Z2135,Z2135⟩,⟨(R u63 Z3024 63),(R Z6805 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z586,(R (R Z4068 u76 76) u90 90),Z7643,Z586⟩,⟨Z1392,(R Z5120 u106 106),Z1392,Z1392⟩,⟨Z2328,Z6130,Z2328,Z2328⟩,⟨Z3194,(R Z6918 u88 88),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3417,(R Z7130 u104 104),(R u1 Z36 1)⟩,⟨(R u112 (R u79 Z793 79) 112),Z4732,(R Z7777 u104 104),(R u112 (R u79 Z793 79) 112)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z5397 u106 106),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u113 Z2633 113),Z6530,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z261,Z3633,(R (R Z7404 u88 88) u104 104),Z261⟩,⟨Z1052,(R Z4876 u106 106),Z1052,Z1052⟩,⟨(R u102 Z1959 102),(R (R Z5585 u90 90) u120 120),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2871,Z6729,Z2871,Z2871⟩⟩,⟨⟨(R u1 Z426 1),Z3829,(R (R Z7550 u88 88) u104 104),(R u1 Z426 1)⟩,⟨(R u32 Z1202 32),(R Z5001 u76 76),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2152,Z5970,Z2152,Z2152⟩,⟨Z3086,Z6825,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z657 79),Z4160,(R Z7670 u104 104),(R u79 Z657 79)⟩,⟨(R u32 Z1412 32),Z5185,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u112 Z2377 112),(R Z6267 u104 104),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3218,Z6970,Z3218,Z3218⟩⟩⟩,⟨⟨⟨Z88,Z3462,(R Z7154 u104 104),Z88⟩,⟨Z937,Z4752,(R Z7824 u104 104),Z937⟩,⟨Z1783,(R (R Z5428 u90 90) u120 120),Z1783,Z1783⟩,⟨(R Z2695 u120 120),(R Z6574 u104 104),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u102 Z288 102),Z3688,Z7442,(R u102 Z288 102)⟩,⟨Z1085,(R Z4902 u120 120),Z1085,Z1085⟩,⟨Z2001,(R Z5818 u106 106),Z2001,Z2001⟩,⟨(R u49 Z2930 49),Z6764,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z473,Z3868,(R Z7571 u104 104),Z473⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z5055 u76 76) u120 120),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2223,Z6015,Z2223,Z2223⟩,⟨Z3109,Z6842,Z3109,Z3109⟩⟩,⟨⟨Z697,Z4361,Z7696,Z697⟩,⟨(R Z1470 u31 31),Z5220,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),Z6330,(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩,⟨(R u63 Z3237 63),(R Z7002 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨Z158,Z3536,Z7172,Z158⟩,⟨(R Z969 u81 81),Z4783,Z7851,(R Z969 u81 81)⟩,⟨(R u36 Z1826 36),(R Z5496 u120 120),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 Z2739 113),(R Z6639 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3726,(R Z7502 u88 88),(R u79 Z340 79)⟩,⟨(R Z1126 u88 88),(R (R Z4934 u76 76) u120 120),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2083,(R Z5841 u106 106),Z2083,Z2083⟩,⟨Z2984,Z6783,Z2984,Z2984⟩⟩,⟨⟨(R u15 Z518 15),(R Z3976 u76 76),Z7611,(R u15 Z518 15)⟩,⟨Z1311,Z5083,Z1311,Z1311⟩,⟨(R u36 Z2256 36),Z6063,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u63 Z3127 63),(R Z6868 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z722,(R Z4444 u106 106),Z7732,Z722⟩,⟨(R u32 Z1501 32),Z5305,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u113 Z2534 113),(R Z6390 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7085 u88 88),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3357,Z7113,(R u65 Z19 65)⟩,⟨(R u79 Z752 79),(R Z4668 u106 106),Z7757,(R u79 Z752 79)⟩,⟨Z1536,Z5340,Z1536,Z1536⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z6467 u104 104),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3593,(R Z7355 u104 104),(R u65 Z221 65)⟩,⟨(R u82 Z1010 82),(R Z4818 u90 90),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R Z1896 u38 38),(R (R Z5563 u90 90) u120 120),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2801 u120 120),Z6706,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨Z380,Z3794,(R Z7527 u88 88),Z380⟩,⟨Z1188,(R (R Z4971 u76 76) u90 90),Z1188,Z1188⟩,⟨Z2140,Z5903,Z2140,Z2140⟩,⟨(R u63 Z3037 63),Z6809,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z590,(R Z4100 u76 76),Z7648,Z590⟩,⟨Z1397,(R Z5135 u120 120),Z1397,Z1397⟩,⟨(R Z2345 u111 111),Z6150,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3198,Z6934,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3433,Z7134,(R u1 Z42 1)⟩,⟨(R u82 Z902 82),(R Z4736 u76 76),Z7786,(R u82 Z902 82)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5405 u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2645,Z6539,Z2645,Z2645⟩⟩,⟨⟨(R Z270 u38 38),Z3641,(R Z7410 u88 88),(R Z270 u38 38)⟩,⟨Z1063,Z4881,Z1063,Z1063⟩,⟨(R u102 Z1969 102),(R Z5636 u106 106),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2875,Z6735,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z441 65),Z3842,(R Z7554 u88 88),(R u65 Z441 65)⟩,⟨Z1238,(R Z5035 u76 76),Z1238,Z1238⟩,⟨Z2156,Z5986,Z2156,Z2156⟩,⟨Z3093,Z6829,Z3093,Z3093⟩⟩,⟨⟨Z671,Z4184,Z7677,Z671⟩,⟨Z1429,(R Z5194 u90 90),Z1429,Z1429⟩,⟨Z2384,Z6290,Z2384,Z2384⟩,⟨Z3222,(R Z6975 u104 104),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3467,Z7158,(R u1 Z104 1)⟩,⟨Z941,Z4763,(R Z7831 u104 104),Z941⟩,⟨(R Z1812 u100 100),(R Z5440 u120 120),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R Z2699 u100 100) u120 120),Z6583,(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩⟩,⟨⟨Z300,Z3699,Z7451,Z300⟩,⟨Z1092,(R (R Z4907 u76 76) u90 90),Z1092,Z1092⟩,⟨Z2019,Z5823,Z2019,Z2019⟩,⟨(R u113 Z2946 113),Z6768,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z480,Z3876,Z7578,Z480⟩,⟨Z1289,(R Z5059 u90 90),Z1289,Z1289⟩,⟨(R Z2236 u111 111),Z6023,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3113,Z6846,Z3113,Z3113⟩⟩,⟨⟨Z708,(R Z4372 u90 90),Z7703,Z708⟩,⟨Z1479,(R (R Z5232 u90 90) u120 120),Z1479,Z1479⟩,⟨(R u49 Z2510 49),(R Z6354 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3242 63),(R Z7018 u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨Z162,Z3546,(R Z7309 u88 88),Z162⟩,⟨Z977,Z4791,Z977,Z977⟩,⟨(R u36 Z1830 36),(R Z5506 u120 120),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2753,(R Z6647 u104 104),Z2753,Z2753⟩⟩,⟨⟨(R u79 Z346 79),Z3737,(R Z7509 u88 88),(R u79 Z346 79)⟩,⟨Z1142,(R Z4939 u76 76),Z1142,Z1142⟩,⟨Z2105,(R Z5846 u106 106),Z2105,Z2105⟩,⟨Z2990,(R Z6793 u88 88),Z2990,Z2990⟩⟩,⟨⟨(R u79 Z551 79),Z4000,Z7626,(R u79 Z551 79)⟩,⟨(R Z1362 u31 31),(R Z5088 u90 90),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R Z2265 u48 48),(R Z6074 u104 104),(R Z2265 u48 48),(R Z2265 u48 48)⟩,⟨(R u127 Z3152 127),Z6875,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4468,Z7737,(R u15 Z728 15)⟩,⟨Z1506,(R Z5313 u90 90),Z1506,Z1506⟩,⟨Z2541,(R Z6398 u88 88),Z2541,Z2541⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z7090 u88 88),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3380,Z7117,(R u65 Z24 65)⟩,⟨(R u15 Z759 15),Z4692,Z7761,(R u15 Z759 15)⟩,⟨(R (R Z1549 u90 90) u96 96),Z5350,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2607 49),Z6490,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3614,(R Z7381 u104 104),(R u65 Z232 65)⟩,⟨(R Z1021 u88 88),(R Z4824 u90 90),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u102 Z1901 102),(R (R Z5570 u90 90) u106 106),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u63 Z2826 63),Z6715,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3813,(R (R Z7532 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1192,(R (R Z4977 u76 76) u90 90),Z1192,Z1192⟩,⟨Z2144,Z5935,Z2144,Z2144⟩,⟨(R u127 Z3051 127),Z6817,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4121,(R Z7653 u104 104),(R u15 Z622 15)⟩,⟨(R u32 Z1401 32),Z5166,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2355,Z6234,Z2355,Z2355⟩,⟨Z3208,Z6944,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3439,Z7139,(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R u82 (R Z912 u81 81) 82) u90 90),(R Z4743 u76 76),Z7794,(R (R u82 (R Z912 u81 81) 82) u90 90)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5415 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u36 Z2664 36),Z6551,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨Z275,Z3663,Z7424,Z275⟩,⟨(R Z1072 u81 81),(R Z4888 u106 106),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z5680 u106 106),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z2882,Z6739,Z2882,Z2882⟩⟩,⟨⟨(R u65 Z450 65),Z3854,(R Z7560 u88 88),(R u65 Z450 65)⟩,⟨Z1256,(R (R Z5040 u76 76) u106 106),Z1256,Z1256⟩,⟨Z2189,Z5995,Z2189,Z2189⟩,⟨Z3097,Z6833,Z3097,Z3097⟩⟩,⟨⟨Z689,(R Z4288 u106 106),Z7685,Z689⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z5205 u120 120),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u102 Z2394 102),Z6306,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3226,Z6981,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3503,Z7162,(R u65 Z118 65)⟩,⟨Z950,Z4769,Z7836,Z950⟩,⟨Z1817,Z5453,Z1817,Z1817⟩,⟨(R u49 Z2706 49),Z6594,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3708,Z7486,(R u15 Z309 15)⟩,⟨(R u82 Z1109 82),(R Z4916 u76 76),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z5829 u120 120),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u113 Z2955 113),Z6773,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z3881,Z7586,(R (R Z506 u76 76) u90 90)⟩,⟨Z1295,Z5072,Z1295,Z1295⟩,⟨(R Z2241 u111 111),Z6031,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3117,Z6851,Z3117,Z3117⟩⟩,⟨⟨Z714,(R Z4400 u90 90),(R Z7716 u104 104),Z714⟩,⟨Z1491,(R Z5255 u120 120),Z1491,Z1491⟩,⟨(R u49 Z2524 49),(R Z6366 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3250 127),Z7034,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3559,(R Z7315 u88 88),(R (R Z189 u76 76) u100 100)⟩,⟨Z987,Z4797,Z987,Z987⟩,⟨(R u36 Z1834 36),(R (R Z5514 u90 90) u106 106),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R Z2774 u38 38),Z6659,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z359,Z3742,(R Z7514 u88 88),Z359⟩,⟨Z1167,(R Z4947 u76 76),Z1167,Z1167⟩,⟨Z2121,(R Z5854 u120 120),Z2121,Z2121⟩,⟨(R Z3013 u90 90),(R Z6797 u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R Z562 u76 76),Z4032,Z7633,(R Z562 u76 76)⟩,⟨Z1370,Z5100,Z1370,Z1370⟩,⟨Z2300,Z6091,Z2300,Z2300⟩,⟨(R u127 Z3163 127),Z6881,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4496,(R Z7741 u104 104),(R u15 Z734 15)⟩,⟨(R u32 Z1512 32),(R Z5320 u106 106),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u49 Z2546 49),Z6411,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3291 127),(R Z7094 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3397,Z7125,(R u65 Z30 65)⟩,⟨(R u32 (R u15 Z764 15) 32),Z4704,Z7766,(R u32 (R u15 Z764 15) 32)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5390 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2622 113),Z6510,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3618,Z7395,(R u65 Z239 65)⟩,⟨Z1045,Z4836,Z1045,Z1045⟩,⟨(R u102 Z1955 102),(R (R Z5578 u90 90) u120 120),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z2850 127),Z6720,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z406,Z3823,(R (R Z7546 u88 88) u104 104),Z406⟩,⟨Z1198,(R (R Z4988 u76 76) u120 120),Z1198,Z1198⟩,⟨Z2148,Z5955,Z2148,Z2148⟩,⟨(R u127 Z3062 127),Z6821,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4128,Z7658,(R u79 Z646 79)⟩,⟨(R u32 Z1407 32),(R Z5177 u106 106),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R (R Z2370 u38 38) u48 48),Z6250,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨Z3213,(R Z6957 u88 88),Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3455,Z7144,(R u65 Z68 65)⟩,⟨Z917,(R (R Z4748 u76 76) u120 120),Z7807,Z917⟩,⟨(R Z1737 u38 38),(R Z5419 u90 90),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2669,Z6562,Z2669,Z2669⟩⟩,⟨⟨Z284,Z3670,Z7432,Z284⟩,⟨Z1078,(R Z4895 u120 120),Z1078,Z1078⟩,⟨Z1977,(R Z5699 u120 120),Z1977,Z1977⟩,⟨Z2912,Z6744,Z2912,Z2912⟩⟩,⟨⟨Z460,Z3862,(R Z7565 u88 88),Z460⟩,⟨Z1274,(R Z5046 u76 76),Z1274,Z1274⟩,⟨Z2214,(R Z6003 u104 104),Z2214,Z2214⟩,⟨Z3105,Z6837,Z3105,Z3105⟩⟩,⟨⟨Z693,Z4308,(R Z7690 u104 104),Z693⟩,⟨Z1464,Z5209,Z1464,Z1464⟩,⟨(R u112 Z2492 112),Z6318,(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨(R u63 Z3232 63),Z6989,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3519,Z7167,(R u65 Z129 65)⟩,⟨(R Z964 u81 81),(R Z4777 u106 106),Z7845,(R Z964 u81 81)⟩,⟨(R u36 Z1822 36),(R Z5489 u106 106),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2731 113),Z6618,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3718,(R Z7497 u88 88),(R u79 Z328 79)⟩,⟨(R u82 Z1119 82),(R Z4922 u76 76),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R u36 Z2037 36),(R Z5836 u120 120),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2965,Z6778,Z2965,Z2965⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z3886,Z7594,(R (R Z510 u90 90) u106 106)⟩,⟨Z1304,Z5076,Z1304,Z1304⟩,⟨Z2246,Z6050,Z2246,Z2246⟩,⟨Z3121,(R Z6863 u104 104),Z3121,Z3121⟩⟩,⟨⟨Z718,(R Z4419 u90 90),Z7726,Z718⟩,⟨Z1496,(R (R Z5295 u106 106) u120 120),Z1496,Z1496⟩,⟨(R u113 Z2528 113),(R (R Z6375 u88 88) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3256 127),Z7070,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨Z194,Z3564,Z7331,Z194⟩,⟨Z995,Z4801,Z995,Z995⟩,⟨(R u36 Z1838 36),(R Z5519 u90 90),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R Z2779 u38 38),Z6678,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z369,Z3749,(R Z7518 u88 88),Z369⟩,⟨(R Z1177 u88 88),(R Z4953 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2130 u106 106),(R Z5861 u120 120),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6801 u88 88),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨Z579,(R Z4052 u76 76),Z7639,Z579⟩,⟨Z1382,(R (R Z5108 u90 90) u106 106),Z1382,Z1382⟩,⟨Z2319,Z6110,Z2319,Z2319⟩,⟨Z3175,Z6889,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z742 79),Z4632,(R Z7749 u104 104),(R u79 Z742 79)⟩,⟨(R u32 Z1516 32),(R Z5327 u90 90),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2569 113),Z6439,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3318,Z7102,Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3326,Z7109,(R u1 Z8 1)⟩,⟨(R u79 Z748 79),(R (R Z4661 u106 106) u120 120),Z7754,(R u79 Z748 79)⟩,⟨Z1525,(R (R Z5337 u90 90) u120 120),Z1525,Z1525⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6458,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3581,Z7340,(R u1 Z206 1)⟩,⟨Z1004,Z4812,Z1004,Z1004⟩,⟨(R Z1892 u38 38),(R Z5531 u90 90),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2797,Z6695,Z2797,Z2797⟩⟩,⟨⟨Z377,Z3773,(R (R Z7524 u88 88) u104 104),Z377⟩,⟨Z1185,(R Z4965 u76 76),Z1185,Z1185⟩,⟨Z2137,(R Z5872 u120 120),Z2137,Z2137⟩,⟨(R u63 Z3025 63),Z6806,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z587,(R Z4072 u76 76),(R Z7645 u104 104),Z587⟩,⟨Z1393,(R Z5124 u120 120),Z1393,Z1393⟩,⟨(R Z2342 u111 111),Z6131,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3195,(R Z6925 u104 104),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3418,Z7131,(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4733 u76 76),(R Z7778 u104 104),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u32 (R Z1630 u31 31) 32),(R (R Z5400 u106 106) u120 120),(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨(R u113 Z2634 113),Z6534,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z264,Z3635,(R Z7407 u88 88),Z264⟩,⟨Z1053,Z4877,Z1053,Z1053⟩,⟨(R u102 Z1960 102),(R Z5586 u90 90),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2872,Z6730,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z434 65),Z3830,(R (R Z7551 u88 88) u104 104),(R u65 Z434 65)⟩,⟨Z1205,(R (R Z5029 u76 76) u106 106),Z1205,Z1205⟩,⟨Z2153,(R Z5974 u88 88),Z2153,Z2153⟩,⟨Z3087,Z6826,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z658 79),(R Z4164 u106 106),(R Z7671 u104 104),(R u79 Z658 79)⟩,⟨(R u32 Z1413 32),(R Z5190 u120 120),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u112 Z2378 112),Z6278,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3219,Z6971,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3463,(R Z7155 u104 104),(R u1 Z91 1)⟩,⟨Z938,Z4753,(R Z7826 u104 104),Z938⟩,⟨Z1791,(R Z5429 u90 90),Z1791,Z1791⟩,⟨(R (R Z2696 u100 100) u120 120),(R Z6575 u104 104),(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩⟩,⟨⟨(R u102 Z289 102),Z3690,Z7444,(R u102 Z289 102)⟩,⟨Z1086,Z4903,Z1086,Z1086⟩,⟨Z2002,(R (R Z5820 u106 106) u120 120),Z2002,Z2002⟩,⟨(R u49 Z2932 49),(R Z6765 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z474,Z3873,Z7575,Z474⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z5056 u76 76),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2224,Z6018,Z2224,Z2224⟩,⟨Z3110,Z6843,Z3110,Z3110⟩⟩,⟨⟨Z702,Z4363,(R Z7698 u104 104),Z702⟩,⟨(R Z1471 u31 31),(R Z5222 u90 90),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u112 (R Z2503 u111 111) 112),Z6338,(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨(R u63 Z3238 63),Z7007,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3540,Z7304,(R u36 Z159 36)⟩,⟨Z970,Z4784,Z7852,Z970⟩,⟨(R u36 Z1827 36),(R Z5500 u120 120),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u113 Z2743 113),(R Z6642 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3729,(R Z7503 u88 88),(R u79 Z341 79)⟩,⟨Z1129,(R Z4935 u76 76),Z1129,Z1129⟩,⟨Z2084,(R Z5842 u106 106),Z2084,Z2084⟩,⟨Z2986,Z6784,Z2986,Z2986⟩⟩,⟨⟨(R u15 Z519 15),Z3988,(R Z7615 u104 104),(R u15 Z519 15)⟩,⟨(R Z1314 u18 18),(R Z5085 u120 120),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R u36 Z2257 36),Z6066,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨(R u63 Z3128 63),Z6870,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z723,Z4448,(R Z7734 u104 104),Z723⟩,⟨(R u32 Z1502 32),(R Z5310 u120 120),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u113 Z2535 113),(R Z6391 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3264,(R Z7086 u88 88),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3372,Z7114,(R u65 Z20 65)⟩,⟨(R u79 Z754 79),(R Z4672 u106 106),Z7758,(R u79 Z754 79)⟩,⟨Z1546,(R Z5345 u106 106),Z1546,Z1546⟩,⟨Z2594,Z6474,Z2594,Z2594⟩⟩,⟨⟨(R u65 Z225 65),Z3595,Z7359,(R u65 Z225 65)⟩,⟨(R u82 Z1011 82),(R (R Z4819 u90 90) u106 106),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1897,(R Z5564 u90 90),Z1897,Z1897⟩,⟨Z2806,Z6707,Z2806,Z2806⟩⟩,⟨⟨Z390,Z3799,(R Z7528 u88 88),Z390⟩,⟨Z1189,(R (R (R Z4972 u76 76) u90 90) u106 106),Z1189,Z1189⟩,⟨Z2141,Z5907,Z2141,Z2141⟩,⟨(R u127 Z3045 127),(R Z6811 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z591,(R (R Z4112 u76 76) u120 120),Z7649,Z591⟩,⟨Z1398,Z5136,Z1398,Z1398⟩,⟨(R Z2347 u111 111),Z6158,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3199,Z6935,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3434,Z7135,(R u1 Z44 1)⟩,⟨(R u82 Z903 82),(R (R Z4737 u76 76) u90 90),Z7788,(R u82 Z903 82)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5407,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2647,(R Z6543 u104 104),Z2647,Z2647⟩⟩,⟨⟨(R Z271 u38 38),Z3642,Z7411,(R Z271 u38 38)⟩,⟨Z1064,Z4882,Z1064,Z1064⟩,⟨(R u102 Z1970 102),(R Z5644 u120 120),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2878,Z6736,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z446 65),Z3847,(R Z7556 u88 88),(R u65 Z446 65)⟩,⟨Z1241,(R (R Z5036 u76 76) u106 106),Z1241,Z1241⟩,⟨Z2157,Z5990,Z2157,Z2157⟩,⟨Z3094,Z6830,Z3094,Z3094⟩⟩,⟨⟨Z676,Z4188,Z7679,Z676⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z5195,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u112 (R u102 Z2388 102) 112),(R Z6294 u88 88),(R u112 (R u102 Z2388 102) 112),(R u112 (R u102 Z2388 102) 112)⟩,⟨Z3223,Z6978,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3498,Z7159,(R u65 Z115 65)⟩,⟨Z943,(R Z4765 u120 120),(R Z7832 u104 104),Z943⟩,⟨(R Z1813 u100 100),(R Z5447 u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2700,Z6587,Z2700,Z2700⟩⟩,⟨⟨(R u15 Z302 15),Z3701,Z7458,(R u15 Z302 15)⟩,⟨Z1096,(R Z4908 u76 76),Z1096,Z1096⟩,⟨Z2022,(R Z5825 u120 120),Z2022,Z2022⟩,⟨(R u113 Z2947 113),Z6769,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z481,Z3878,(R Z7581 u104 104),Z481⟩,⟨Z1291,Z5061,Z1291,Z1291⟩,⟨(R Z2237 u111 111),Z6026,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3114,Z6847,Z3114,Z3114⟩⟩,⟨⟨Z709,(R Z4376 u90 90),Z7709,Z709⟩,⟨Z1480,(R Z5233 u90 90),Z1480,Z1480⟩,⟨(R u49 Z2514 49),(R Z6358 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z7019 u104 104),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩⟩,⟨⟨⟨Z173,Z3547,(R Z7310 u88 88),Z173⟩,⟨Z978,(R Z4792 u106 106),Z978,Z978⟩,⟨(R u36 Z1831 36),(R Z5507 u120 120),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2755,(R Z6651 u104 104),Z2755,Z2755⟩⟩,⟨⟨Z349,Z3738,(R Z7511 u88 88),Z349⟩,⟨(R Z1153 u31 31),(R Z4944 u76 76),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2107,(R (R Z5850 u106 106) u120 120),Z2107,Z2107⟩,⟨Z2992,(R Z6794 u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z555 79),Z4020,Z7630,(R u79 Z555 79)⟩,⟨(R Z1364 u31 31),Z5090,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u112 Z2274 112),(R Z6075 u104 104),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u127 Z3153 127),Z6876,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4484,Z7738,(R u15 Z730 15)⟩,⟨Z1507,Z5314,Z1507,Z1507⟩,⟨(R u49 Z2542 49),Z6402,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3269 63),(R Z7091 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3392,Z7118,(R u65 Z25 65)⟩,⟨(R u15 Z760 15),(R Z4697 u120 120),Z7762,(R u15 Z760 15)⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z5356 u106 106),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u49 Z2609 49),Z6494,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3615,(R Z7382 u104 104),(R u65 Z233 65)⟩,⟨Z1023,(R Z4825 u90 90),Z1023,Z1023⟩,⟨(R u102 Z1905 102),(R (R Z5571 u90 90) u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2846 127),Z6716,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3814,(R Z7534 u88 88),(R (R Z403 u88 88) u104 104)⟩,⟨(R u32 Z1193 32),(R (R Z4978 u76 76) u90 90),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2145,Z5939,Z2145,Z2145⟩,⟨(R u127 Z3056 127),Z6818,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4123,Z7654,(R u15 Z631 15)⟩,⟨Z1404,Z5167,Z1404,Z1404⟩,⟨Z2358,(R Z6238 u88 88),Z2358,Z2358⟩,⟨Z3209,(R Z6948 u88 88),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3451,Z7140,(R u65 Z65 65)⟩,⟨(R u82 (R Z913 u81 81) 82),(R (R Z4744 u76 76) u106 106),Z7795,(R u82 (R Z913 u81 81) 82)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5416 u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2665,Z6555,Z2665,Z2665⟩⟩,⟨⟨(R u102 Z277 102),Z3665,Z7425,(R u102 Z277 102)⟩,⟨(R Z1074 u81 81),Z4889,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R (R u102 Z1974 102) u104 104),Z5681,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2883,(R Z6741 u104 104),Z2883,Z2883⟩⟩,⟨⟨(R u65 Z452 65),Z3858,(R Z7562 u88 88),(R u65 Z452 65)⟩,⟨Z1259,(R (R Z5041 u76 76) u106 106),Z1259,Z1259⟩,⟨Z2205,Z5998,Z2205,Z2205⟩,⟨Z3099,Z6834,Z3099,Z3099⟩⟩,⟨⟨Z690,(R Z4301 u120 120),Z7686,Z690⟩,⟨Z1447,Z5206,Z1447,Z1447⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6310,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3227,Z6982,Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3505,Z7163,(R u65 Z126 65)⟩,⟨Z951,(R Z4770 u90 90),Z7837,Z951⟩,⟨(R u36 Z1819 36),(R Z5481 u106 106),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u49 Z2707 49),Z6599,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3710,(R Z7489 u88 88),(R u15 Z314 15)⟩,⟨Z1110,(R (R Z4918 u76 76) u120 120),Z1110,Z1110⟩,⟨(R (R Z2028 u104 104) u111 111),Z5830,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u113 Z2956 113),Z6774,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z3882,Z7587,(R (R Z507 u76 76) u106 106)⟩,⟨Z1298,Z5073,Z1298,Z1298⟩,⟨Z2242,Z6038,Z2242,Z2242⟩,⟨Z3118,Z6853,Z3118,Z3118⟩⟩,⟨⟨Z715,(R Z4404 u90 90),(R Z7717 u104 104),Z715⟩,⟨Z1492,(R Z5285 u106 106),Z1492,Z1492⟩,⟨(R u113 Z2525 113),(R Z6367 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3252 127),Z7035,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3560,(R Z7317 u88 88),(R (R Z191 u76 76) u100 100)⟩,⟨Z988,Z4798,Z988,Z988⟩,⟨(R u36 Z1835 36),(R Z5515 u90 90),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R Z2776 u38 38),Z6663,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z364,Z3743,(R (R Z7515 u88 88) u104 104),Z364⟩,⟨Z1168,(R (R Z4949 u76 76) u120 120),Z1168,Z1168⟩,⟨Z2122,Z5855,Z2122,Z2122⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z6798 u88 88),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨Z568,(R Z4040 u120 120),Z7634,Z568⟩,⟨Z1371,Z5101,Z1371,Z1371⟩,⟨Z2312,Z6094,Z2312,Z2312⟩,⟨(R u127 Z3164 127),Z6882,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4512,Z7744,(R u15 Z735 15)⟩,⟨(R u32 Z1513 32),(R Z5324 u120 120),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u49 Z2547 49),(R Z6423 u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 (R u112 Z3293 112) 127),Z7095,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3399,Z7126,(R u65 Z32 65)⟩,⟨(R u32 (R u15 Z766 15) 32),Z4708,Z7767,(R u32 (R u15 Z766 15) 32)⟩,⟨(R u32 Z1617 32),Z5391,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u113 Z2623 113),Z6514,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z244,Z3619,Z7396,Z244⟩,⟨Z1046,Z4837,Z1046,Z1046⟩,⟨(R u102 Z1956 102),(R Z5579 u90 90),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2852 127),(R Z6724 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3826,(R (R Z7547 u88 88) u104 104),(R u1 Z414 1)⟩,⟨(R u32 Z1199 32),(R Z4989 u76 76),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z2149,Z5958,Z2149,Z2149⟩,⟨(R u127 Z3063 127),(R Z6822 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4136 u90 90),Z7659,(R u79 Z647 79)⟩,⟨Z1408,Z5178,Z1408,Z1408⟩,⟨(R Z2373 u38 38),Z6254,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3214,(R Z6958 u88 88),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3456,Z7146,(R u82 (R u65 Z69 65) 82)⟩,⟨Z924,(R Z4749 u76 76),Z7814,Z924⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5423 u90 90),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2682,Z6563,Z2682,Z2682⟩⟩,⟨⟨Z285,Z3680,Z7434,Z285⟩,⟨Z1079,Z4896,Z1079,Z1079⟩,⟨Z1978,(R Z5705 u120 120),Z1978,Z1978⟩,⟨(R u49 Z2920 49),Z6745,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z463,Z3863,(R Z7566 u88 88),Z463⟩,⟨Z1277,(R (R Z5048 u76 76) u120 120),Z1277,Z1277⟩,⟨Z2215,Z6007,Z2215,Z2215⟩,⟨Z3106,Z6838,Z3106,Z3106⟩⟩,⟨⟨Z694,(R Z4316 u90 90),Z7692,Z694⟩,⟨Z1465,Z5210,Z1465,Z1465⟩,⟨(R u112 Z2493 112),(R Z6322 u104 104),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨(R u63 Z3233 63),Z6990,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3521,Z7169,(R u65 Z130 65)⟩,⟨(R Z965 u81 81),Z4778,Z7846,(R Z965 u81 81)⟩,⟨(R u36 Z1823 36),(R (R Z5491 u106 106) u120 120),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u113 Z2732 113),Z6619,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3719,(R Z7498 u88 88),(R u79 Z331 79)⟩,⟨(R u82 Z1120 82),(R (R Z4923 u76 76) u90 90),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z2040,Z5837,Z2040,Z2040⟩,⟨Z2977,(R Z6779 u88 88),Z2977,Z2977⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R Z3918 u90 90),Z7596,(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1307,Z5080,Z1307,Z1307⟩,⟨(R u36 Z2250 36),Z6054,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3122,(R Z6864 u104 104),Z3122,Z3122⟩⟩,⟨⟨Z719,(R Z4420 u90 90),Z7727,Z719⟩,⟨Z1497,(R Z5296 u106 106),Z1497,Z1497⟩,⟨(R u113 Z2530 113),(R Z6378 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3257 127),(R Z7082 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3566,Z7332,(R u1 Z195 1)⟩,⟨(R Z996 u18 18),(R Z4806 u106 106),(R Z996 u18 18),(R Z996 u18 18)⟩,⟨(R u36 Z1840 36),(R Z5520 u90 90),(R u36 Z1840 36),(R u36 Z1840 36)⟩,⟨(R u102 Z2787 102),Z6679,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z372,Z3756,(R Z7519 u88 88),Z372⟩,⟨(R Z1179 u88 88),(R Z4954 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2131 u106 106),Z5862,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3018,(R Z6802 u88 88),Z3018,Z3018⟩⟩,⟨⟨Z580,(R Z4056 u76 76),Z7640,Z580⟩,⟨Z1388,(R (R Z5112 u90 90) u120 120),Z1388,Z1388⟩,⟨Z2321,(R Z6114 u88 88),Z2321,Z2321⟩,⟨Z3177,(R Z6894 u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z743 79),(R Z4640 u120 120),(R Z7750 u104 104),(R u79 Z743 79)⟩,⟨Z1517,(R Z5328 u90 90),Z1517,Z1517⟩,⟨(R u113 Z2570 113),Z6442,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3320,Z7104,Z3320,Z3320⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37604 ok37604)
