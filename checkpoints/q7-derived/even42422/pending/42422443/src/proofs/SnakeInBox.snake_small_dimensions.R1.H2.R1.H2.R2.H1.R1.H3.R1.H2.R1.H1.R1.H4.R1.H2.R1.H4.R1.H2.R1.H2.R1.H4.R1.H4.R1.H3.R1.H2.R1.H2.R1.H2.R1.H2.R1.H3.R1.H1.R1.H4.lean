import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s34888 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 7453367386077380771848) (lf 57349)) (node (lf 8117288054694580748428) (lf 1135014321366990912) (lf 8707773037675025088580) (lf 8117288054694580748428)) (node (lf 12953559227) (lf 8855256902879259574312) (lf 12953559227) (lf 12953559227)) (node (lf 123709890961617) (lf 936853735249412108) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 92918464454791) (lf 3506487) (lf 7748569336651822268428) (lf 92918464454791)) (node (lf 100616656707719) (lf 927820693310373904) (lf 100616656707719) (lf 100616656707719)) (node (lf 15772377291) (lf 16912449580) (lf 15772377291) (lf 15772377291)) (node (lf 13282196226605860044900) (lf 1044957720237375526) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1140957193) (lf 3228003) (lf 7674755343157132083220) (lf 1140957193)) (node (lf 8781505959233624260750) (lf 92369177608216) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728595) (lf 8855364996966898057270) (lf 1728595) (lf 1728595)) (node (lf 16040943791) (lf 909834889686761540) (lf 16040943791) (lf 16040943791))) (node (node (lf 48929945329673) (lf 981891931351760920) (lf 7305793456577180106802) (lf 48929945329673)) (node (lf 35737953558569) (lf 981870486713892892) (lf 35737953558569) (lf 35737953558569)) (node (lf 136904298930329) (lf 9298239990318203011150) (lf 136904298930329) (lf 136904298930329)) (node (lf 113643749955258445145505848) (lf 1062964968028889170) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 1204363) (lf 3195149) (lf 6124985642184786214924) (lf 1204363)) (node (lf 1826977) (lf 1080981565829988387) (lf 8117540281008563880010) (lf 1826977)) (node (lf 1564859) (lf 138549740404776) (lf 1564859) (lf 1564859)) (node (lf 942147) (lf 1004393986301149204) (lf 942147) (lf 942147))) (node (node (lf 5033271307) (lf 3178821) (lf 7748380189865518874644) (lf 5033271307)) (node (lf 7046897705) (lf 7084369458605781860368) (lf 7046897705) (lf 7046897705)) (node (lf 14027366541) (lf 1135043453861691436) (lf 14027366541) (lf 14027366541)) (node (lf 1117020816129425576) (lf 990896932791222314) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 936836693155233932) (lf 3457393) (lf 8707908119275567382548) (lf 936836693155233932)) (node (lf 7583670289) (lf 6862972505321892069400) (lf 7583670289) (lf 7583670289)) (node (lf 5973368901) (lf 9298167921729048674362) (lf 5973368901) (lf 5973368901)) (node (lf 132507192107241) (lf 1044942872669577284) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 119309428007061) (lf 107213658357800) (lf 8707709980683172020280) (lf 119309428007061)) (node (lf 136902151184567) (lf 8855256896282189807644) (lf 136902151184567) (lf 136902151184567)) (node (lf 121510733439131) (lf 122605479125012) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980598971) (lf 6272523563778688778248) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1155205) (lf 3195163) (lf 7231871351402665394188) (lf 1155205)) (node (lf 2214797329) (lf 7084234350616960499728) (lf 2214797329) (lf 2214797329)) (node (lf 680003) (lf 1116988373152940076) (lf 680003) (lf 680003)) (node (lf 860261) (lf 891794096455729172) (lf 860261) (lf 860261))) (node (node (lf 9887580933094851559428) (lf 3359055) (lf 7453286327881157722132) (lf 9887580933094851559428)) (node (lf 90068884478223274941366282) (lf 9298023783451228373008) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100949364644900102929465414) (lf 8043645202929371578414) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16846250187) (lf 1004410481391730744) (lf 16846250187) (lf 16846250187))) (node (node (lf 14161240211) (lf 3391869) (lf 7969876236634862157862) (lf 14161240211)) (node (lf 12550824083) (lf 8265006119719660945432) (lf 12550824083) (lf 12550824083)) (node (lf 12544200349672228290580) (lf 9150593972437638709312) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 16846315731) (lf 1062958376529264710) (lf 16846315731) (lf 16846315731))) (node (node (lf 12550643867) (lf 360483) (lf 8560280143281303289912) (lf 12550643867)) (node (lf 33539064487979) (lf 131951865233436) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718605853) (lf 891817738707189768) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067180221) (lf 7969660047360073564168) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 13355835527) (lf 3162411) (lf 7231970430594467725324) (lf 13355835527)) (node (lf 8265006124671490523280) (lf 9150287701274697891856) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 98531217821735768159698950) (lf 1116994970222805036) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6912794663) (lf 1062954525352886292) (lf 6912794663) (lf 6912794663))) (node (node (lf 5301723143) (lf 3277145) (lf 7305757411287486660628) (lf 5301723143)) (node (lf 4094009357) (lf 8855446040869469945872) (lf 4094009357) (lf 4094009357)) (node (lf 62128917192721) (lf 9298239972726016966702) (lf 62128917192721) (lf 62128917192721)) (node (lf 16980484331) (lf 891817742196850748) (lf 16980484331) (lf 16980484331))) (node (node (lf 5838675991) (lf 878304191582781456) (lf 7674692304856976687146) (lf 5838675991)) (node (lf 103366442500244) (lf 9150593950447406153752) (lf 103366442500244) (lf 103366442500244)) (node (lf 9076798001593970114710) (lf 131956025983066) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130791) (lf 1004418179583852624) (lf 16712130791) (lf 16712130791))) (node (node (lf 85837127663781805736280084) (lf 981891932828155950) (lf 8560226102284798001212) (lf 85837127663781805736280084)) (node (lf 9224227824150619963546) (lf 1008898681950535720) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1135030266232520860) (lf 1004384090159480844) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2023663) (lf 7231925392399170682888) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 548869) (lf 3260675) (lf 8117450172732132589576) (lf 548869)) (node (lf 8117414157133615890572) (lf 15033983072) (lf 8707800059272789360708) (lf 8117414157133615890572)) (node (lf 16980091067) (lf 102265856147496) (lf 16980091067) (lf 16980091067)) (node (lf 8302034753247350751392) (lf 945832893937762316) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 92919001325701) (lf 3506491) (lf 8707800028486463782924) (lf 92919001325701)) (node (lf 1035927981531660455) (lf 1080943082922672144) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 14027415749) (lf 1117005965339246636) (lf 14027415749) (lf 14027415749)) (node (lf 13282196226605860044840) (lf 860290894329774122) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 5435957257) (lf 3178857) (lf 7969930269934786052116) (lf 5435957257)) (node (lf 7583686701) (lf 819738698689380376) (lf 7583686701) (lf 7583686701)) (node (lf 63228026183699) (lf 9298276005921082507318) (lf 63228026183699) (lf 63228026183699)) (node (lf 8855513644349823500462) (lf 936856487451033668) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 84628054144109948558278664) (lf 107212853051420) (lf 7969876243231931924530) (lf 84628054144109948558278664)) (node (lf 66524279136297) (lf 1134992876326191132) (lf 66524279136297) (lf 66524279136297)) (node (lf 136354006220952) (lf 8855446079352376918102) (lf 136354006220952) (lf 136354006220952)) (node (lf 136905708339416) (lf 1004423677678944344) (lf 136905708339416) (lf 136905708339416)))) (node (node (node (lf 1089541) (lf 3326221) (lf 6936642381429482881036) (lf 1089541)) (node (lf 1826971) (lf 1135026965952036954) (lf 8117540285406610391122) (lf 1826971)) (node (lf 4362575929) (lf 9150593959243499175976) (lf 4362575929) (lf 4362575929)) (node (lf 1925349) (lf 828743699524943892) (lf 1925349) (lf 1925349))) (node (node (lf 80396297311661228071944203) (lf 3293509) (lf 6567806583544469602324) (lf 80396297311661228071944203)) (node (lf 11342766217) (lf 8855256889685120040976) (lf 11342766217) (lf 11342766217)) (node (lf 15906611397) (lf 8264961095818015064110) (lf 15906611397) (lf 15906611397)) (node (lf 7449976939) (lf 860288695843356722) (lf 7449976939) (lf 7449976939))) (node (node (lf 3422724115) (lf 3277173) (lf 6936804525309719674918) (lf 3422724115)) (node (lf 7583834129) (lf 8264925054926368129048) (lf 7583834129) (lf 7583834129)) (node (lf 680005) (lf 119859653066816) (lf 680005) (lf 680005)) (node (lf 1085498367919587536) (lf 1062972120760156228) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 7969714099905612644488) (lf 13087604776) (lf 8560172056890246201400) (lf 7969714099905612644488)) (node (lf 12953526441) (lf 8264979100320919928860) (lf 12953526441) (lf 12953526441)) (node (lf 120410684874907) (lf 860264503768612872) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846250171) (lf 7969624018563054534664) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1613957) (lf 3490077) (lf 7231889365801174908940) (lf 1613957)) (node (lf 6509830161) (lf 8855121781696298680336) (lf 6509830161) (lf 6509830161)) (node (lf 1728707) (lf 12214255660) (lf 1728707) (lf 1728707)) (node (lf 827461) (lf 936830092729516052) (lf 827461) (lf 827461))) (node (node (lf 9887652997286160605188) (lf 3211601) (lf 8560090972305744085012) (lf 9887652997286160605188)) (node (lf 129204361715851) (lf 131951059927056) (lf 129204361715851) (lf 129204361715851)) (node (lf 131405666967751) (lf 9298023799943902789678) (lf 131405666967751) (lf 131405666967751)) (node (lf 1941613) (lf 945860937456959544) (lf 1941613) (lf 1941613))) (node (node (lf 1946361877) (lf 3383707) (lf 8707800042780114944038) (lf 1946361877)) (node (lf 133603213598867) (lf 119856968712216) (lf 133603213598867) (lf 133603213598867)) (node (lf 47834326425623) (lf 9298276011418640646208) (lf 47834326425623) (lf 47834326425623)) (node (lf 991347) (lf 1004417079669555274) (lf 991347) (lf 991347))) (node (node (lf 12550627467) (lf 119859854393388) (lf 7674728343549600366652) (lf 12550627467)) (node (lf 94902964506261946789871642) (lf 8043708243428550230044) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 8389369885) (lf 936853734980976648) (lf 8389369885) (lf 8389369885)) (node (lf 139105000063164) (lf 6272640657369000624136) (lf 139105000063164) (lf 139105000063164)))) (node (node (node (lf 7305658333200028598407) (lf 3522861) (lf 7969840193544191967244) (lf 7305658333200028598407)) (node (lf 1384581) (lf 6715371526736136437776) (lf 1384581) (lf 1384581)) (node (lf 1035941177349128326) (lf 963875879145439276) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15638257831) (lf 860285396503117862) (lf 15638257831) (lf 15638257831))) (node (node (lf 9731956871) (lf 3178845) (lf 8117414150532183326740) (lf 9731956871)) (node (lf 11068532865973856059404) (lf 9298239956233342550032) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1513271053890756624) (lf 9150422830154240180278) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16980484325) (lf 945860937725395004) (lf 16980484325) (lf 16980484325))) (node (node (lf 12282175639) (lf 963877532305375248) (lf 7674728333653995716650) (lf 12282175639)) (node (lf 93696104730989123407855638) (lf 7084306414808068325404) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973401625) (lf 136354475212896) (lf 5973401625) (lf 5973401625)) (node (lf 16577880247) (lf 1004423677142073424) (lf 16577880247) (lf 16577880247))) (node (node (lf 86322065875085) (lf 13087719478) (lf 8707809062073997606972) (lf 86322065875085)) (node (lf 35738222026781) (lf 6715398561528040243240) (lf 35738222026781) (lf 35738222026781)) (node (lf 778327) (lf 1004400582834143244) (lf 778327) (lf 778327)) (node (lf 1958079) (lf 7231952413996934955016) (lf 1958079) (lf 1958079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178761) (lf 7969930263337716285448) (lf 77978150488493595035746308)) (node (lf 221207) (lf 963883583041880142) (lf 8707809066472044118084) (lf 221207)) (node (lf 139101174472861) (lf 105564391079976) (lf 139101174472861) (lf 139101174472861)) (node (lf 843877) (lf 1004421473555382284) (lf 843877) (lf 843877))) (node (node (lf 756683911430455428) (lf 3326269) (lf 8560280119092047478796) (lf 756683911430455428)) (node (lf 1384489) (lf 6862972500923845558288) (lf 1384489) (lf 1384489)) (node (lf 14832722117) (lf 1080983764853276716) (lf 14832722117) (lf 14832722117)) (node (lf 136904835915945) (lf 1004410480452206634) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 114908697059465) (lf 3342697) (lf 7969939277134040809492) (lf 114908697059465)) (node (lf 4362461201) (lf 927825091356885016) (lf 4362461201) (lf 4362461201)) (node (lf 133605092909203) (lf 9150449853951027707962) (lf 133605092909203) (lf 133605092909203)) (node (lf 7584211049) (lf 1004418178778546244) (lf 7584211049) (lf 7584211049))) (node (node (lf 84122774184073) (lf 927848736091652124) (lf 8707800049377184710706) (lf 84122774184073)) (node (lf 66524816023577) (lf 95667980976156) (lf 66524816023577) (lf 66524816023577)) (node (lf 51133398278219) (lf 8855446081551400173658) (lf 51133398278219) (lf 51133398278219)) (node (lf 136904768684216) (lf 1062968266563772504) (lf 136904768684216) (lf 136904768684216)))) (node (node (node (lf 1409392645) (lf 3195157) (lf 7748299120674179547148) (lf 1409392645)) (node (lf 1564815) (lf 1117024657037197347) (lf 1564815) (lf 1564815)) (node (lf 869299194305118368) (lf 9298275998224501112872) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1990887) (lf 860290892853379092) (lf 1990887) (lf 1990887))) (node (node (lf 13624254603) (lf 3227975) (lf 7453250299084138692628) (lf 13624254603)) (node (lf 128104447402121) (lf 102264245534736) (lf 128104447402121) (lf 128104447402121)) (node (lf 1062970472298791108) (lf 7084387489496965791790) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 8255266891) (lf 1004410480989077554) (lf 8255266891) (lf 8255266891))) (node (node (lf 5570453523) (lf 3375481) (lf 8707691956389057855526) (lf 5570453523)) (node (lf 11216124835161132302352) (lf 100065759117336) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 761945) (lf 138551351017536) (lf 761945) (lf 761945)) (node (lf 132506990739664) (lf 945864779774967878) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 7969822190145161560200) (lf 1080956277062172707) (lf 7969930289725995352120) (lf 7969822190145161560200)) (node (lf 16711622825) (lf 105563585773596) (lf 16711622825) (lf 16711622825)) (node (lf 9224371956933029609626) (lf 1004384089891045384) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615677) (lf 6124985639985762959368) (lf 8389615677) (lf 8389615677)))) (node (node (node (lf 2617319431) (lf 3440927) (lf 7231925394598193938444) (lf 2617319431)) (node (lf 12953329821) (lf 702640709660016656) (lf 12953329821) (lf 12953329821)) (node (lf 1630279) (lf 1008906378532012076) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 972882532805312532) (lf 15906676933) (lf 15906676933))) (node (node (lf 86321394720901) (lf 3342673) (lf 7453313349478921994260) (lf 86321394720901)) (node (lf 128655344099466) (lf 8265069165716397735952) (lf 128655344099466) (lf 128655344099466)) (node (lf 8191291231262545068174) (lf 138550143057966) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13429788193594314408036) (lf 990896933730746424) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10537312403) (lf 3539327) (lf 8707854085975643488294) (lf 10537312403)) (node (lf 12416606357) (lf 7896134288639582126104) (lf 12416606357) (lf 12416606357)) (node (lf 135804250415315) (lf 131955220676686) (lf 135804250415315) (lf 135804250415315)) (node (lf 2023543) (lf 972888576562495562) (lf 2023543) (lf 2023543))) (node (node (lf 1286173) (lf 138546786959395) (lf 8560172059089269456956) (lf 1286173)) (node (lf 103916399583387) (lf 8855446047466539712540) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709890977949) (lf 1004421473286946824) (lf 123709890977949) (lf 123709890977949)) (node (lf 1056887) (lf 7969741112153366380552) (lf 1056887) (lf 1056887)))) (node (node (node (lf 22541666230281) (lf 3326257) (lf 7453367388276404027404) (lf 22541666230281)) (node (lf 1368103) (lf 8855193839290336739344) (lf 1368103) (lf 1368103)) (node (lf 12175328519692063694914) (lf 1116998268757737516) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16577781927) (lf 882810541465698342) (lf 16577781927) (lf 16577781927))) (node (node (lf 13892706443) (lf 3408225) (lf 7453367392674450538516) (lf 13892706443)) (node (lf 96218744414351) (lf 7084252369413516525592) (lf 96218744414351) (lf 96218744414351)) (node (lf 132506252353743) (lf 8043645207327418089526) (lf 132506252353743) (lf 132506252353743)) (node (lf 7584210991) (lf 1004421476776607804) (lf 7584210991) (lf 7584210991))) (node (node (lf 12282159239) (lf 1135014318145765392) (lf 8707800044979138199594) (lf 12282159239)) (node (lf 135802102669479) (lf 9150341751067296202780) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120967257) (lf 138555109113976) (lf 8120967257) (lf 8120967257)) (node (lf 2039929) (lf 1062963868517261392) (lf 2039929) (lf 2039929))) (node (node (lf 88521223348365) (lf 13087752250) (lf 8707854098070271393852) (lf 88521223348365)) (node (lf 68723570860061) (lf 7600842277067709333544) (lf 68723570860061) (lf 68723570860061)) (node (lf 1827031) (lf 1004406080392364044) (lf 1827031) (lf 1827031)) (node (lf 8658067521) (lf 8707691939896383438856) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 1597573) (lf 3326217) (lf 8560262102494514708488) (lf 1597573)) (node (lf 1319067) (lf 1080977173353726030) (lf 8560280149878373056580) (lf 1319067)) (node (lf 516155) (lf 9298023796645367906344) (lf 516155) (lf 516155)) (node (lf 843843) (lf 1044912086343999500) (lf 843843) (lf 843843))) (node (node (lf 1138699) (lf 3440961) (lf 6789149498030877360148) (lf 1138699)) (node (lf 31338833174537) (lf 8855220860888101011472) (lf 31338833174537) (lf 31338833174537)) (node (lf 14832722061) (lf 1117015860944044076) (lf 14832722061) (lf 14832722061)) (node (lf 136905372803241) (lf 936842187357421610) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 114909770817673) (lf 3260781) (lf 8560262109091584475156) (lf 114909770817673)) (node (lf 3020234769) (lf 1080947480969183256) (lf 3020234769) (lf 3020234769)) (node (lf 1089988771729391762) (lf 8265123232001670463546) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 70926084186193) (lf 990899676537126980) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 119307280507017) (lf 1080971123422527516) (lf 7674692312553558081592) (lf 119307280507017)) (node (lf 12416639129) (lf 9150368772665060474908) (lf 12416639129) (lf 12416639129)) (node (lf 104576584825608357357961242) (lf 9298276025712291807322) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255135803) (lf 1062972122370768988) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 10000343173) (lf 3375385) (lf 8707529812508821061644) (lf 10000343173)) (node (lf 2214830105) (lf 6198790635077291409424) (lf 2214830105) (lf 2214830105)) (node (lf 106115624272032) (lf 11677319212) (lf 106115624272032) (lf 106115624272032)) (node (lf 1990851) (lf 882810540257738772) (lf 1990851) (lf 1990851))) (node (node (lf 13624500363) (lf 3195211) (lf 8707628896098669903892) (lf 13624500363)) (node (lf 128105521160329) (lf 105562780467216) (lf 128105521160329) (lf 128105521160329)) (node (lf 1062970472298741900) (lf 9150422825756193669166) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 15906726091) (lf 1004423675128807474) (lf 15906726091) (lf 15906726091))) (node (node (lf 14161191059) (lf 3539321) (lf 8560136018197622521894) (lf 14161191059)) (node (lf 11289920815357025861650) (lf 7084387477402337886232) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 761925) (lf 9298122889031309770816) (lf 761925) (lf 761925)) (node (lf 942131) (lf 990900776048754758) (lf 942131) (lf 942131))) (node (node (lf 6107389979) (lf 107214061027372) (lf 8117513249515194957880) (lf 6107389979)) (node (lf 136902151184537) (lf 9298023790048298139676) (lf 136902151184537) (lf 136902151184537)) (node (lf 68725987057755) (lf 860290892048072712) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389369917) (lf 7231790284410349322248) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 10134560903) (lf 3162407) (lf 7969822179145682452492) (lf 10134560903)) (node (lf 15100813465) (lf 85771570872336) (lf 15100813465) (lf 15100813465)) (node (lf 12027736550504854511682) (lf 864793387331960876) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7449944167) (lf 1004423673115541524) (lf 7449944167) (lf 7449944167))) (node (node (lf 1171471) (lf 3408215) (lf 8117396136133673811988) (lf 1171471)) (node (lf 7315234859) (lf 9150548910053085855760) (lf 7315234859) (lf 7315234859)) (node (lf 1712209) (lf 8855446057362144362542) (lf 1712209) (lf 1712209)) (node (lf 13429788191944845590572) (lf 1062972119954849848) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10537312389) (lf 79169333854224) (lf 7231952432688632627242) (lf 10537312389)) (node (lf 1548473) (lf 9150548914451132366872) (lf 1548473) (lf 1548473)) (node (lf 9076798002144061571270) (lf 123159664394326) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986798679) (lf 1044946171204460618) (lf 7986798679) (lf 7986798679))) (node (node (lf 51129237020685) (lf 878307492130979886) (lf 7969903270327254335548) (lf 51129237020685)) (node (lf 138001260044443) (lf 819747494782402600) (lf 138001260044443) (lf 138001260044443)) (node (lf 16980386013) (lf 1062954524547579912) (lf 16980386013) (lf 16980386013)) (node (lf 2056439) (lf 6789167505832317108232) (lf 2056439) (lf 2056439)))) (node (node (node (lf 9740061028098481635332) (lf 3309875) (lf 8117450174931155845132) (lf 9740061028098481635332)) (node (lf 88859811120682653817520134) (lf 819734300642869264) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99740291233317385788735498) (lf 14630469676) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66528037642343) (lf 1004418176765280294) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1187857) (lf 3514795) (lf 8117450179329202356244) (lf 1187857)) (node (lf 855780147877691534) (lf 756688303235072024) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15101206673) (lf 123157516910646) (lf 15101206673) (lf 15101206673)) (node (lf 16175194343) (lf 1062972120223285308) (lf 16175194343) (lf 16175194343))) (node (node (lf 1253401) (lf 878297595049787416) (lf 7969822200036403380274) (lf 1253401)) (node (lf 9076653869361651925142) (lf 837755296490553372) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691900407449987498008) (lf 9150566958536455831630) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 8121032793) (lf 990907373118521426) (lf 8121032793) (lf 8121032793))) (node (node (lf 103914386137229) (lf 981891934036115520) (lf 8707755023276515573828) (lf 103914386137229)) (node (lf 68723570745373) (lf 9297942731852075089960) (lf 68723570745373) (lf 68723570745373)) (node (lf 106389051217826615441096736) (lf 891817738975625228) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 8657969249) (lf 8117414143935113560072) (lf 8657969249) (lf 8657969249)))))) (node (node (node (node (node (lf 90117) (lf 3195139) (lf 7674728314962298044424) (lf 90117)) (node (lf 8117414157133615939732) (lf 13826023502) (lf 7969930296323065118788) (lf 8117414157133615939732)) (node (lf 106115557187741) (lf 9150404808059149271080) (lf 106115557187741) (lf 106115557187741)) (node (lf 123709890961569) (lf 936825694683004940) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 92919001325703) (lf 3522871) (lf 7969930265536739541004) (lf 92919001325703)) (node (lf 127005875314855) (lf 963849490866208784) (lf 127005875314855) (lf 127005875314855)) (node (lf 14698504331) (lf 963883575726948396) (lf 14698504331) (lf 14698504331)) (node (lf 108807751488355205487820840) (lf 1062954526560845862) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 44531361882121) (lf 3260771) (lf 7969903248337021779988) (lf 44531361882121)) (node (lf 3154485289) (lf 8855193843688383250456) (lf 3154485289) (lf 3154485289)) (node (lf 6107619411) (lf 8855446061760190873654) (lf 6107619411) (lf 6107619411)) (node (lf 16040911055) (lf 909834883244310596) (lf 16040911055) (lf 16040911055))) (node (node (lf 48932092846101) (lf 1008913529116033048) (lf 7453367409167124955186) (lf 48932092846101)) (node (lf 35737953558553) (lf 1008892084880769052) (lf 35737953558553) (lf 35737953558553)) (node (lf 136354476007638) (lf 8265123247394833252438) (lf 136354476007638) (lf 136354476007638)) (node (lf 136905775456473) (lf 1062972121699680338) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1597579) (lf 3244301) (lf 6272559594774731063308) (lf 1597579)) (node (lf 1269911) (lf 1117010368419266646) (lf 8117540284307098763344) (lf 1269911)) (node (lf 1564855) (lf 8265069178910537269288) (lf 1564855) (lf 1564855)) (node (lf 942115) (lf 860280997248581652) (lf 942115) (lf 942115))) (node (node (lf 5033287691) (lf 3195205) (lf 7969741118750436147220) (lf 5033287691)) (node (lf 7046766601) (lf 100065222246416) (lf 7046766601) (lf 7046766601)) (node (lf 15906611409) (lf 6863008546213539004462) (lf 15906611409) (lf 15906611409)) (node (lf 1117024664621465768) (lf 1004423674591936554) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 936836693155233928) (lf 3482023) (lf 6789167522324991524902) (lf 936836693155233928)) (node (lf 4362412049) (lf 7084333434206809341976) (lf 4362412049) (lf 4362412049)) (node (lf 729171) (lf 9298239979323086733370) (lf 729171) (lf 729171)) (node (lf 132507192107217) (lf 1044957722250641476) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 101715631349897) (lf 878297596123529256) (lf 7748515317645549535288) (lf 101715631349897)) (node (lf 101717107875993) (lf 9297978754052024352796) (lf 101717107875993) (lf 101717107875993)) (node (lf 138003542139083) (lf 107764958093380) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846315739) (lf 6789032397843495747592) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 13221601413) (lf 3375389) (lf 7305658327697637818380) (lf 13221601413)) (node (lf 4362346521) (lf 83572547584016) (lf 4362346521) (lf 4362346521)) (node (lf 1614019) (lf 1135002771930857516) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 1004411578487455764) (lf 7047258181) (lf 7047258181))) (node (node (lf 9887652990688889487364) (lf 3457359) (lf 7674647256766074994708) (lf 9887652990688889487364)) (node (lf 90068884532266470469812234) (lf 113259361976336) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 100949364644900102929465358) (lf 8265006131814288850990) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846250155) (lf 891817741928415288) (lf 16846250155) (lf 16846250155))) (node (node (lf 14161436819) (lf 3416479) (lf 8560172046994641551398) (lf 14161436819)) (node (lf 16308986035) (lf 8855301930079440338968) (lf 16308986035) (lf 16308986035)) (node (lf 1761367) (lf 9298167925027583557696) (lf 1761367) (lf 1761367)) (node (lf 16846315699) (lf 1062958370959122502) (lf 16846315699) (lf 16846315699))) (node (node (lf 14698127515) (lf 548908) (lf 8707908139066776682552) (lf 14698127515)) (node (lf 33539064487963) (lf 136349911810076) (lf 33539064487963) (lf 33539064487963)) (node (lf 8389402717) (lf 891787499385962504) (lf 8389402717) (lf 8389402717)) (node (lf 139105067049149) (lf 8117233999950018412552) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 11208417415) (lf 3244331) (lf 7305757406889440149516) (lf 11208417415)) (node (lf 319523) (lf 9297861653864642740240) (lf 319523) (lf 319523)) (node (lf 127008023109831) (lf 1135009369000722476) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040927463) (lf 1062930883168428052) (lf 16040927463) (lf 16040927463))) (node (node (lf 5301985295) (lf 3359067) (lf 7453331363877431509012) (lf 5301985295)) (node (lf 7315365933) (lf 9150593946049359642640) (lf 7315365933) (lf 7315365933)) (node (lf 1513271053890756686) (lf 9298276001523035996206) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 139104396091621) (lf 891816086688284732) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5838921751) (lf 878307490117713936) (lf 8560136020396645777450) (lf 5838921751)) (node (lf 1499191) (lf 9150666008041444212760) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 136354072559706) (lf 1777753) (lf 1777753)) (node (lf 16712130775) (lf 972891875097378896) (lf 16712130775) (lf 16712130775))) (node (node (lf 85837127663781805736280076) (lf 1008913530592428078) (lf 8707800054874742849596) (lf 85837127663781805736280076)) (node (lf 9224227823600260169882) (lf 1080956277062205480) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1826911) (lf 860278797688422412) (lf 1826911) (lf 1826911)) (node (lf 2023647) (lf 7674647250169005228040) (lf 2023647) (lf 2023647))))) (node (node (node (node (lf 90119) (lf 3285391) (lf 8560172030501967134728) (lf 90119)) (node (lf 270363) (lf 16107724912) (lf 7969939303522319876164) (lf 270363)) (node (lf 139100906021021) (lf 8264979106917989695528) (lf 139100906021021) (lf 139100906021021)) (node (lf 1013431976714764448) (lf 1004418175020449804) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 92919001391241) (lf 3522875) (lf 7969939272735994298380) (lf 92919001391241)) (node (lf 1035923583082487942) (lf 1116971880478507024) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14832771275) (lf 1008923970718318636) (lf 14832771275) (lf 14832771275)) (node (lf 13282196226605860028456) (lf 1004406082405629994) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 82209907356971112272592904) (lf 3211625) (lf 8117504222524730900500) (lf 82209907356971112272592904)) (node (lf 4362461225) (lf 837753097467297816) (lf 4362461225) (lf 4362461225)) (node (lf 102158438020456222074355730) (lf 105565599039546) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1974385) (lf 936856481008582724) (lf 1974385) (lf 1974385))) (node (node (lf 84628054252200188107210772) (lf 878297595318222876) (lf 8117450195821876772914) (lf 84628054252200188107210772)) (node (lf 66524279136281) (lf 6715398554930970476572) (lf 66524279136281) (lf 66524279136281)) (node (lf 1117015867454570648) (lf 9150593984532266614870) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 136905708339384) (lf 1044953867785855064) (lf 136905708339384) (lf 136905708339384)))) (node (node (node (lf 872488965) (lf 3244303) (lf 7231790286609372577804) (lf 872488965)) (node (lf 1237135) (lf 1080987068958376032) (lf 8707908156658962727000) (lf 1237135)) (node (lf 8657575993) (lf 9298167911833444024360) (lf 8657575993) (lf 8657575993)) (node (lf 1990885) (lf 860288693830090772) (lf 1990885) (lf 1990885))) (node (node (lf 9597722763) (lf 3342661) (lf 6789167512429386874900) (lf 9597722763)) (node (lf 15637749927) (lf 9150404794865009737744) (lf 15637749927) (lf 15637749927)) (node (lf 14832672909) (lf 8855256906177794457646) (lf 14832672909) (lf 14832672909)) (node (lf 8255283307) (lf 860290894866645042) (lf 8255283307) (lf 8255283307))) (node (node (lf 3422740499) (lf 3309941) (lf 7231952430489609371686) (lf 3422740499)) (node (lf 11215908652483279650832) (lf 8855220865286147522584) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 5570600981) (lf 123158187999296) (lf 5570600981) (lf 5570600981)) (node (lf 132507124990184) (lf 909835989198389318) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 7969822190145161576596) (lf 927848736896958504) (lf 8707746009480191049784) (lf 7969822190145161576596)) (node (lf 12953526425) (lf 8855274910680699322396) (lf 12953526425) (lf 12953526425)) (node (lf 138003407790235) (lf 630578720997998600) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846119099) (lf 8117197971152999383048) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1105927) (lf 3522845) (lf 7969759128750899150860) (lf 1105927)) (node (lf 6510092321) (lf 9150269686876188377104) (lf 6510092321) (lf 6510092321)) (node (lf 1613893) (lf 927841584031383596) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 1004417076045676564) (lf 15906709733) (lf 15906709733))) (node (node (lf 86321394720907) (lf 3244369) (lf 6936804515414115024916) (lf 86321394720907)) (node (lf 102266259726474) (lf 136349106503696) (lf 102266259726474) (lf 102266259726474)) (node (lf 131405532717255) (lf 123156980039726) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727060930667) (lf 1004418177973239864) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10182728842672787832836) (lf 3408255) (lf 8117540261217354580006) (lf 10182728842672787832836)) (node (lf 1089973376620322962) (lf 123155503644696) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 103367511432038939215151126) (lf 117661569302606) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1024115) (lf 945866978798223434) (lf 1024115) (lf 1024115))) (node (node (lf 14698111115) (lf 123158389325868) (lf 7748515319844572790844) (lf 14698111115)) (node (lf 94905178124558541550665754) (lf 8265069172313467502620) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12839492374438441861148) (lf 1004418174752014344) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 139104999932092) (lf 6789149491433807593480) (lf 139104999932092) (lf 139104999932092)))) (node (node (node (lf 1122313) (lf 3457327) (lf 8560136003903971360780) (lf 1122313)) (node (lf 1876137) (lf 7084306408210998558736) (lf 1876137) (lf 1876137)) (node (lf 1035945575395639430) (lf 981890277923356716) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911047) (lf 860288695038050342) (lf 16040911047) (lf 16040911047))) (node (node (lf 11745239183) (lf 3277149) (lf 8560136008302017871892) (lf 11745239183)) (node (lf 1433647) (lf 9298275985030361579536) (lf 1433647) (lf 1433647)) (node (lf 15101206735) (lf 9297996782744185028662) (lf 15101206735) (lf 15101206735)) (node (lf 1135039063399416036) (lf 945859282216828988) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 14429659287) (lf 981891930814890000) (lf 8117450191423830261802) (lf 14429659287)) (node (lf 93696104730989123407757334) (lf 92369446043676) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526963769431) (lf 138553498501216) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577781975) (lf 1044949475577888848) (lf 16577781975) (lf 16577781975))) (node (node (lf 103914386186389) (lf 927848737836482614) (lf 8117540273311982485564) (lf 103914386186389)) (node (lf 68723839311931) (lf 6862972514117985091624) (lf 68723839311931) (lf 68723839311931)) (node (lf 778319) (lf 860288693293219852) (lf 778319) (lf 778319)) (node (lf 1126035162746568894) (lf 7674674271766769500168) (lf 1126035162746568894) (lf 1126035162746568894))))) (node (node (node (node (lf 1106053) (lf 3211529) (lf 8560226073697495678984) (lf 1106053)) (node (lf 188431) (lf 981897981551394894) (lf 8117540277710028996676) (lf 188431)) (node (lf 16980091037) (lf 8265006128515753967656) (lf 16980091037) (lf 16980091037)) (node (lf 876645) (lf 990868890211549196) (lf 876645) (lf 876645))) (node (node (lf 756688309476966532) (lf 3350935) (lf 8707908114877520871436) (lf 756688309476966532)) (node (lf 3825541159) (lf 7084333429808762830864) (lf 3825541159) (lf 3825541159)) (node (lf 15906463941) (lf 1117012562409111596) (lf 15906463941) (lf 15906463941)) (node (lf 136905372803301) (lf 891817740988891178) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 88520417976457) (lf 3178861) (lf 8117513229723985657876) (lf 88520417976457)) (node (lf 7583834159) (lf 963853888912719896) (lf 7583834159) (lf 7583834159)) (node (lf 133605361344659) (lf 9298023806540972556346) (lf 133605361344659) (lf 133605361344659)) (node (lf 70926084186217) (lf 972885278027612228) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 101715094462613) (lf 963877533110681628) (lf 7231970454783723536440) (lf 101715094462613)) (node (lf 66524279021593) (lf 7600842270470639566876) (lf 66524279021593) (lf 66524279021593)) (node (lf 67626072694859) (lf 9150593986731289870426) (lf 67626072694859) (lf 67626072694859)) (node (lf 2056315) (lf 1062972122102333528) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4630618117) (lf 3227925) (lf 7969660049559096819724) (lf 4630618117)) (node (lf 1826959) (lf 1117024662070427760) (lf 1826959) (lf 1826959)) (node (lf 106115624304824) (lf 819750793317302316) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892547) (lf 846758100181942292) (lf 1892547) (lf 1892547))) (node (node (lf 11476787339) (lf 3293511) (lf 7674611227969055965204) (lf 11476787339)) (node (lf 12416524425) (lf 8264979093723850162192) (lf 12416524425) (lf 12416524425)) (node (lf 990906280788394124) (lf 7600896323561772761134) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 7181262891) (lf 936846585403932722) (lf 7181262891) (lf 7181262891))) (node (node (lf 10134659219) (lf 3424633) (lf 7231970444888118886438) (lf 10134659219)) (node (lf 11216124835160998084624) (lf 8855256894083166552088) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 729157) (lf 7896134310629814681664) (lf 729157) (lf 729157)) (node (lf 1990771) (lf 1004418178912763974) (lf 1990771) (lf 1990771))) (node (node (lf 1269787) (lf 1080956277062393896) (lf 8560226100085774745656) (lf 1269787)) (node (lf 16711622809) (lf 8265006121918684200988) (lf 16711622809) (lf 16711622809)) (node (lf 9224371956382669815962) (lf 860278797419986952) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067517) (lf 6567707497755597504520) (lf 8658067517) (lf 8658067517)))) (node (node (node (lf 4764803079) (lf 3473695) (lf 6936804511016068513804) (lf 4764803079)) (node (lf 15100813469) (lf 6420169578360718196752) (lf 15100813469) (lf 15100813469)) (node (lf 56630687948871) (lf 1080963973643681836) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941733) (lf 972858889748545556) (lf 1941733) (lf 1941733))) (node (node (lf 9731940485) (lf 3162451) (lf 7674674278363839266836) (lf 9731940485)) (node (lf 1053944579064422538) (lf 8855364976076177129488) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 8781650092566125297806) (lf 8265069182209072152622) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 110016824881924623630630956) (lf 1004423675531460664) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 86321931657349) (lf 123158389325859) (lf 8707908129171172032550) (lf 86321931657349)) (node (lf 1548467) (lf 8043708241229526974488) (lf 1548467) (lf 1548467)) (node (lf 119311441748119) (lf 136353267253326) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147479) (lf 990902975072010314) (lf 8121147479) (lf 8121147479))) (node (node (lf 15944730714125) (lf 138546787147820) (lf 8707746011679214305340) (lf 15944730714125)) (node (lf 138001394393259) (lf 9298167905236374257692) (lf 138001394393259) (lf 138001394393259)) (node (lf 16980353243) (lf 990866691188293640) (lf 16980353243) (lf 16980353243)) (node (lf 1056863) (lf 8117315064743311228936) (lf 1056863) (lf 1056863)))) (node (node (node (lf 79790579942186610048679940) (lf 3162419) (lf 7674728317161321299980) (lf 79790579942186610048679940)) (node (lf 30239724216359) (lf 9150341744470226436112) (lf 30239724216359) (lf 30239724216359)) (node (lf 12175256455500754599946) (lf 1135012667535654956) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15503777959) (lf 882796792805621798) (lf 15503777959) (lf 15503777959))) (node (node (lf 11745222791) (lf 3440993) (lf 7674728321559367811092) (lf 11745222791)) (node (lf 131403384971431) (lf 85772107743256) (lf 131403384971431) (lf 131403384971431)) (node (lf 123709085573265) (lf 8855301946572114755638) (lf 123709085573265) (lf 123709085573265)) (node (lf 7449927727) (lf 990896933999181884) (lf 7449927727) (lf 7449927727))) (node (node (lf 14429642887) (lf 83565836787736) (lf 8117540263416377835562) (lf 14429642887)) (node (lf 100617327796375) (lf 9297915703657241051164) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288921) (lf 8265105228598277226574) (lf 6510288921) (lf 6510288921)) (node (lf 8121147497) (lf 972892981051457618) (lf 8121147497) (lf 8121147497))) (node (node (lf 103914654638229) (lf 1080971125435793466) (lf 8707908141265799938108) (lf 103914654638229)) (node (lf 35738221912093) (lf 8264925063722461151272) (lf 35738221912093) (lf 35738221912093)) (node (lf 1827023) (lf 882810539720867852) (lf 1827023) (lf 1827023)) (node (lf 8658034801) (lf 7231970428395444469768) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 1138823) (lf 3391755) (lf 8707836055084459556872) (lf 1138823)) (node (lf 1319063) (lf 1135020368882270286) (lf 8707854102468317904964) (lf 1319063)) (node (lf 516151) (lf 123156577386536) (lf 516151) (lf 516151)) (node (lf 942187) (lf 1062954524816015372) (lf 942187) (lf 942187))) (node (node (lf 1006739467) (lf 3506497) (lf 6936723450620822208532) (lf 1006739467)) (node (lf 57728185999399) (lf 9150368766067990708240) (lf 57728185999399) (lf 57728185999399)) (node (lf 15906463885) (lf 1135030259721961516) (lf 15906463885) (lf 15906463885)) (node (lf 1117024664621465828) (lf 945860936517435434) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 720655664502898824) (lf 3309933) (lf 8707836061681529323540) (lf 720655664502898824)) (node (lf 7583670313) (lf 1116976278525018136) (lf 7583670313) (lf 7583670313)) (node (lf 1089990970752647314) (lf 8855419042361449857082) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7584194641) (lf 1004423676336767044) (lf 7584194641) (lf 7584194641))) (node (node (lf 88520954912905) (lf 1135014318951071772) (lf 7969840217733447778360) (lf 88520954912905)) (node (lf 16711622839) (lf 9297942725255005323292) (lf 16711622839) (lf 16711622839)) (node (lf 104576584825608357357895706) (lf 9150666047623862812768) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599027) (lf 1062977068226936936) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1122437) (lf 3408153) (lf 6272640659568023879692) (lf 1122437)) (node (lf 2214830097) (lf 684626311150501904) (lf 2214830097) (lf 2214830097)) (node (lf 565315) (lf 927837185984806956) (lf 565315) (lf 565315)) (node (lf 1089999768121016514) (lf 882786897200971796) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 7453250302387237781643) (lf 3244363) (lf 6936777493816350752788) (lf 7453250302387237781643)) (node (lf 1044936279962468488) (lf 8265006115321614434320) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1695823) (lf 9297996778346138517550) (lf 1695823) (lf 1695823)) (node (lf 15906726059) (lf 860290895269298232) (lf 15906726059) (lf 15906726059))) (node (node (lf 12013723795) (lf 3187075) (lf 8707709970787567370278) (lf 12013723795)) (node (lf 12550856883) (lf 8855274908481676066840) (lf 12550856883) (lf 12550856883)) (node (lf 6241689621) (lf 8265123235300205346880) (lf 6241689621) (lf 6241689621)) (node (lf 7718199347) (lf 1004423676470984774) (lf 7718199347) (lf 7718199347))) (node (node (lf 85232590957988797898440714) (lf 107214597963820) (lf 8117540271112959230008) (lf 85232590957988797898440714)) (node (lf 136901614182553) (lf 113260167282716) (lf 136901614182553) (lf 136901614182553)) (node (lf 53332555816989) (lf 882810539452432392) (lf 53332555816989) (lf 53332555816989)) (node (lf 68726792364093) (lf 7453151213295266594824) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 11208302727) (lf 3211559) (lf 8117396131735627300876) (lf 11208302727)) (node (lf 12953329809) (lf 7600761199080276983824) (lf 12953329809) (lf 12953329809)) (node (lf 12027664488512300269574) (lf 12482723884) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7986815079) (lf 1044940126843371540) (lf 7986815079) (lf 7986815079))) (node (node (lf 3154255887) (lf 3424599) (lf 8560117993903508357140) (lf 3154255887)) (node (lf 33538124898317) (lf 8265123208911926280208) (lf 33538124898317) (lf 33538124898317)) (node (lf 62128917192783) (lf 9150593962542034059310) (lf 62128917192783) (lf 62128917192783)) (node (lf 13429788193594314358828) (lf 882810542942093372) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 702645114753925252) (lf 107212047745040) (lf 7969822195638356869162) (lf 702645114753925252)) (node (lf 12685090965) (lf 8855419023669752184856) (lf 12685090965) (lf 12685090965)) (node (lf 8191327264458147414166) (lf 131955757547606) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986798647) (lf 1062960575552520266) (lf 7986798647) (lf 7986798647))) (node (node (lf 51131384569877) (lf 13087653934) (lf 8560199080687033729084) (lf 51131384569877)) (node (lf 7010609527555859234970) (lf 837761893560320040) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15101304989) (lf 1062924286098661384) (lf 15101304989) (lf 15101304989)) (node (lf 2056431) (lf 6936741458422261956616) (lf 2056431) (lf 2056431)))) (node (node (node (lf 9740061028098951421958) (lf 3326259) (lf 8560172032700990390284) (lf 9740061028098951421958)) (node (lf 100617059377319) (lf 837748699420786704) (lf 100617059377319) (lf 100617059377319)) (node (lf 14698537163) (lf 15033172012) (lf 14698537163) (lf 14698537163)) (node (lf 66527500754985) (lf 1004421475300212774) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 9346855575561) (lf 3539297) (lf 8560172037099036901396) (lf 9346855575561)) (node (lf 1071961176664260774) (lf 6420223625954293252120) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16174948497) (lf 131953610063926) (lf 16174948497) (lf 16174948497)) (node (lf 16175194319) (lf 891820491177246788) (lf 16175194319) (lf 16175194319))) (node (node (lf 13745439023113) (lf 13087473688) (lf 7231970451485188653106) (lf 13745439023113)) (node (lf 9076653869361651826838) (lf 864776894657429532) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136904298930391) (lf 9298140911126400680014) (lf 136904298930391) (lf 136904298930391)) (node (lf 8121032761) (lf 1004423677276291154) (lf 8121032761) (lf 8121032761))) (node (node (lf 121506572181645) (lf 1008913531800387648) (lf 7674755369545411149892) (lf 121506572181645)) (node (lf 11658900736126696767516) (lf 7084369471799921393704) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 106390194929471084095537184) (lf 891789698409218060) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8657969217) (lf 8560136001704948105224) (lf 8657969217) (lf 8657969217)))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 7748515291257270468616) (lf 155653)) (node (lf 8117414157133615939724) (lf 14362894422) (lf 8117504248913009967172) (lf 8117414157133615939724)) (node (lf 139101174472891) (lf 9297978760649094119464) (lf 139101174472891) (lf 139101174472891)) (node (lf 123709622460577) (lf 1004417075508805644) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 84122371432581) (lf 3359035) (lf 8117504218126684389388) (lf 84122371432581)) (node (lf 127005875364007) (lf 981863889644126224) (lf 127005875364007) (lf 127005875364007)) (node (lf 129207314800843) (lf 1008919572671741996) (lf 129207314800843) (lf 129207314800843)) (node (lf 13282160193960349040680) (lf 860285396771553322) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 5435957261) (lf 3309923) (lf 8117477200926966628372) (lf 5435957261)) (node (lf 4362461229) (lf 9150341748868272947224) (lf 4362461229) (lf 4362461229)) (node (lf 7718264915) (lf 9150666024534118629430) (lf 7718264915) (lf 7718264915)) (node (lf 16040911023) (lf 1004413780731969604) (lf 16040911023) (lf 16040911023))) (node (node (lf 48932092846089) (lf 1080971123154092056) (lf 7674728338052042227762) (lf 48932092846089)) (node (lf 66524816023607) (lf 1080949679992438812) (lf 66524816023607) (lf 66524816023607)) (node (lf 123159866687640) (lf 9150566962934502342742) (lf 123159866687640) (lf 123159866687640)) (node (lf 136905775456441) (lf 990910678095855704) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1597587) (lf 3260685) (lf 6567707499954620760076) (lf 1597587)) (node (lf 1269903) (lf 1008926176385433690) (lf 8560262142076933308496) (lf 1269903)) (node (lf 1564847) (lf 9150512894450206359592) (lf 1564847) (lf 1564847)) (node (lf 106994141370981130044981282) (lf 1004396185324437524) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 5033385995) (lf 3227973) (lf 8560036929110215540756) (lf 5033385995)) (node (lf 57728185999369) (lf 7600878292670588829712) (lf 57728185999369) (lf 57728185999369)) (node (lf 14832771213) (lf 7084369475098456277038) (lf 14832771213) (lf 14832771213)) (node (lf 1117024664621449384) (lf 1044940128319766570) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 936836693155217544) (lf 3178869) (lf 6936741474914936373286) (lf 936836693155217544)) (node (lf 7583834153) (lf 95667712540696) (lf 7583834153) (lf 7583834153)) (node (lf 6241804357) (lf 9298276008120105762874) (lf 6241804357) (lf 6241804357)) (node (lf 132507192074449) (lf 1062957277017636932) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 119309428007049) (lf 878307491728326696) (lf 7969876246530466807864) (lf 119309428007049)) (node (lf 136901614297257) (lf 7084387479601361141788) (lf 136901614297257) (lf 136901614297257)) (node (lf 121510733373595) (lf 115461539487826) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846315707) (lf 6936606350433440595976) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1220741) (lf 3391773) (lf 6789167508031340363788) (lf 1220741)) (node (lf 6509830169) (lf 7895891089861657165840) (lf 6509830169) (lf 6509830169)) (node (lf 1630403) (lf 837769590141796396) (lf 1630403) (lf 1630403)) (node (lf 893029) (lf 909808494965243924) (lf 893029) (lf 893029))) (node (node (lf 9887652997286160605194) (lf 3490127) (lf 7969795161945964691476) (lf 9887652997286160605194)) (node (lf 102816082649227) (lf 119856431841296) (lf 102816082649227) (lf 102816082649227)) (node (lf 100949364644900102929432590) (lf 8855301942174068244526) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15772246187) (lf 1004411580903374904) (lf 15772246187) (lf 15772246187))) (node (node (lf 7748434236364146507923) (lf 3539325) (lf 8707745999584586399782) (lf 7748434236364146507923)) (node (lf 16308920467) (lf 9150449835259330035736) (lf 16308920467) (lf 16308920467)) (node (lf 48934106587207) (lf 9150666030031676768320) (lf 48934106587207) (lf 48934106587207)) (node (lf 16309182643) (lf 936859785985917002) (lf 16309182643) (lf 16309182643))) (node (node (lf 12550627475) (lf 1597484) (lf 7305793462074738245692) (lf 12550627475)) (node (lf 67624059232307) (lf 138548935098396) (lf 67624059232307) (lf 67624059232307)) (node (lf 6510321693) (lf 909832137216704520) (lf 6510321693) (lf 6510321693)) (node (lf 139104127525053) (lf 8559955857719852957704) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 13355901063) (lf 3326251) (lf 7674692288364302270476) (lf 13355901063)) (node (lf 352291) (lf 756683905188560912) (lf 352291) (lf 352291)) (node (lf 1035945575865442498) (lf 12885426220) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16577798375) (lf 1062972117538930708) (lf 16577798375) (lf 16577798375))) (node (node (lf 81605370723237347941498886) (lf 3391835) (lf 7674692292762348781588) (lf 81605370723237347941498886)) (node (lf 7315234829) (lf 9298167898639304491024) (lf 7315234829) (lf 7315234829)) (node (lf 1513262256791076880) (lf 7084387493895012302902) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16175177957) (lf 936852082962071612) (lf 16175177957) (lf 16175177957))) (node (node (lf 10268893331) (lf 13087408144) (lf 8707709972986590625834) (lf 10268893331)) (node (lf 31339772796967) (lf 756690502258327580) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510288983) (lf 138553095848026) (lf 6510288983) (lf 6510288983)) (node (lf 16712130743) (lf 1004421478118785104) (lf 16712130743) (lf 16712130743))) (node (node (lf 85837127663780156267462668) (lf 1080971124630487086) (lf 7969939299124273365052) (lf 85837127663780156267462668)) (node (lf 1548349) (lf 1116985074618040360) (lf 1548349) (lf 1548349)) (node (lf 794719) (lf 860280996711710732) (lf 794719) (lf 794719)) (node (lf 2023615) (lf 8707664918298619166728) (lf 2023615) (lf 2023615))))) (node (node (node (node (lf 155655) (lf 3293443) (lf 8707745983091911983112) (lf 155655)) (node (lf 270359) (lf 16644595832) (lf 8117513256112264724548) (lf 270359)) (node (lf 12953559197) (lf 9150422822457658785832) (lf 12953559197) (lf 12953559197)) (node (lf 1013431976714698912) (lf 972882532268441612) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 6198790635083801870468) (lf 3178813) (lf 8117540246923703418892) (lf 6198790635083801870468)) (node (lf 1035927981128999046) (lf 1134986279256424464) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 15906513099) (lf 1117010363385823276) (lf 15906513099) (lf 15906513099)) (node (lf 136905372803303) (lf 882810541734133802) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 79724190736521) (lf 3228009) (lf 8560226080294565445652) (lf 79724190736521)) (node (lf 3154452497) (lf 864774695634173976) (lf 3154452497) (lf 3154452497)) (node (lf 133605361377491) (lf 8265006138411358617658) (lf 133605361377491) (lf 133605361377491)) (node (lf 62129856946281) (lf 1004417079266902084) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 84628054252200188107210760) (lf 878307490923020316) (lf 8560172053591711318066) (lf 84628054252200188107210760)) (node (lf 35737953443865) (lf 6862972507520915324956) (lf 35737953443865) (lf 35737953443865)) (node (lf 136354476007576) (lf 9298167937122211463254) (lf 136354476007576) (lf 136354476007576)) (node (lf 136905708208312) (lf 1044957723592818776) (lf 136905708208312) (lf 136905708208312)))) (node (node (node (lf 1409359877) (lf 3457297) (lf 7453151215494289850380) (lf 1409359877)) (node (lf 1564823) (lf 1117015865977405536) (lf 1564823) (lf 1564823)) (node (lf 96718788228421268288241696) (lf 9150666016837537234984) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1876163) (lf 1004403881905946644) (lf 1876163) (lf 1876163))) (node (node (lf 10403029131) (lf 3162439) (lf 6936741465019331723284) (lf 10403029131)) (node (lf 101716168335497) (lf 9297978747454954586128) (lf 101716168335497) (lf 101716168335497)) (node (lf 15906414733) (lf 9150404811357684154414) (lf 15906414733) (lf 15906414733)) (node (lf 7315742795) (lf 882810542271004722) (lf 7315742795) (lf 7315742795))) (node (node (lf 3422773267) (lf 3342709) (lf 7969822193439333613606) (lf 3422773267)) (node (lf 11216124825265393434640) (lf 9297942723055982067736) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 679957) (lf 131954281152576) (lf 679957) (lf 679957)) (node (lf 132507124990160) (lf 909835982755938374) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 7969822186296669536392) (lf 981891932425502760) (lf 7969885253729721565240) (lf 7969822186296669536392)) (node (lf 16711688377) (lf 9150422815860589019164) (lf 16711688377) (lf 16711688377)) (node (lf 9224371956933029675210) (lf 860268901815189512) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9298289549712696230074) (lf 8559919828922833928200) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1006706695) (lf 3359007) (lf 8560054939110678544396) (lf 1006706695)) (node (lf 10805813401) (lf 9297843639466133225488) (lf 10805813401) (lf 10805813401)) (node (lf 1459221259480481796) (lf 963870381587218476) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15638241477) (lf 945837291984273428) (lf 15638241477) (lf 15638241477))) (node (node (lf 9731940491) (lf 3260753) (lf 7231952420594004721684) (lf 9731940491)) (node (lf 128655344124075) (lf 138548129792016) (lf 128655344124075) (lf 128655344124075)) (node (lf 113813078204559) (lf 131953073193006) (lf 113813078204559) (lf 113813078204559)) (node (lf 68726792478765) (lf 972882535221231672) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 86321931657363) (lf 3441023) (lf 8560262118987189125158) (lf 86321931657363)) (node (lf 12685090995) (lf 131951596797976) (lf 12685090995) (lf 12685090995)) (node (lf 103367511432038939215052822) (lf 119860592590926) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1024121) (lf 1004418179181199434) (lf 1024121) (lf 1024121))) (node (node (lf 14698373275) (lf 131954482479148) (lf 7969876248729490063420) (lf 14698373275)) (node (lf 94905178124558541550600218) (lf 8265123215508996046876) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101305051) (lf 972882532000006152) (lf 15101305051) (lf 15101305051)) (node (lf 1139548160517701820) (lf 6936723444023752441864) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 13745036271623) (lf 3211569) (lf 8707709956493916209164) (lf 13745036271623)) (node (lf 1876101) (lf 92368640737296) (lf 1876101) (lf 1876101)) (node (lf 8486466157489704943750) (lf 1008911876090232876) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911015) (lf 1004403883113906214) (lf 16040911015) (lf 16040911015))) (node (node (lf 13892722831) (lf 3318163) (lf 8707709960891962720276) (lf 13892722831)) (node (lf 3154468903) (lf 702645107706527768) (lf 3154468903) (lf 3154468903)) (node (lf 16174948559) (lf 105565330604086) (lf 16174948559) (lf 16174948559)) (node (lf 1957999) (lf 1004418178241675324) (lf 1957999) (lf 1957999))) (node (node (lf 12282159251) (lf 1008913528579162128) (lf 8560172049193664806954) (lf 12282159251)) (node (lf 101717107957927) (lf 8264898035527627112476) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287348761) (lf 136355548954736) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577781943) (lf 1044949469739343952) (lf 16577781943) (lf 16577781943))) (node (node (lf 121506572230805) (lf 981891933365026870) (lf 8707836083671761879100) (lf 121506572230805)) (node (lf 33539064438813) (lf 7084333443002902364200) (lf 33539064438813) (lf 33539064438813)) (node (lf 1843423) (lf 1004403881369075724) (lf 1843423) (lf 1843423)) (node (lf 8658067577) (lf 7969822176946659196936) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 1138821) (lf 3227913) (lf 8707800026287440527368) (lf 1138821)) (node (lf 778263) (lf 1008919579315667022) (lf 8560262135479863541828) (lf 778263)) (node (lf 1135012671898730652) (lf 8855301938875533361192) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 876647) (lf 1004423672578670604) (lf 876647) (lf 876647))) (node (node (lf 756688309946753158) (lf 3375425) (lf 6272640663966070390804) (lf 756688309946753158)) (node (lf 2751782921) (lf 95667175669776) (lf 2751782921) (lf 2751782921)) (node (lf 13624713357) (lf 1135026961187029036) (lf 13624713357) (lf 13624713357)) (node (lf 132506789388457) (lf 909832139498405930) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 114908697043081) (lf 3195245) (lf 8560235087493820203028) (lf 114908697043081)) (node (lf 7583686673) (lf 981868287690637336) (lf 7583686673) (lf 7583686673)) (node (lf 1089990970954113218) (lf 123157785346106) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 62129722695761) (lf 1004421477313478724) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 119307280507029) (lf 981891931620196380) (lf 7305757431078695960632) (lf 119307280507029)) (node (lf 12953526455) (lf 8264925057125391384604) (lf 12953526455) (lf 12953526455)) (node (lf 50033349713947) (lf 9298167939321234718810) (lf 50033349713947) (lf 50033349713947)) (node (lf 8389615707) (lf 1044956066809110620) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 4630683653) (lf 3293461) (lf 8117234002149041668108) (lf 4630683653)) (node (lf 8191210140627507527822) (lf 1135039060579942512) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 869299194305118368) (lf 837765192095219756) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1990891) (lf 1004406080929234964) (lf 1990891) (lf 1990891))) (node (node (lf 11476885643) (lf 3342663) (lf 7969759133148945661972) (lf 11476885643)) (node (lf 15637881001) (lf 8855274904083629555728) (lf 15637881001) (lf 15637881001)) (node (lf 1062963874826322060) (lf 8264979110216524578862) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 16040960235) (lf 972882534818578482) (lf 16040960235) (lf 16040960235))) (node (node (lf 10403094675) (lf 3449251) (lf 7674692302657953431590) (lf 10403094675)) (node (lf 1466419) (lf 9150404799263056248856) (lf 1466419) (lf 1466419)) (node (lf 5973254165) (lf 8043708263219759530048) (lf 5973254165) (lf 5973254165)) (node (lf 1007731) (lf 972886377539240006) (lf 1007731) (lf 1007731))) (node (node (lf 3959660571) (lf 1080971124227833896) (lf 8707800052675719594040) (lf 3959660571)) (node (lf 106115288604825) (lf 8855301932278463594524) (lf 106115288604825) (lf 106115288604825)) (node (lf 1810525) (lf 860280996443275272) (lf 1810525) (lf 1810525)) (node (lf 8389501021) (lf 6789068426640514777096) (lf 8389501021) (lf 8389501021)))) (node (node (node (lf 4765048839) (lf 3490079) (lf 7231952416195958210572) (lf 4765048839)) (node (lf 10805780625) (lf 6715317483540607893520) (lf 10805780625) (lf 10805780625)) (node (lf 47834057990151) (lf 1116992771199516716) (lf 47834057990151) (lf 47834057990151)) (node (lf 1876165) (lf 1004421474092253204) (lf 1876165) (lf 1876165))) (node (node (lf 10537279629) (lf 3490133) (lf 7748461254658811691028) (lf 10537279629)) (node (lf 4094009387) (lf 8265105194513416765456) (lf 4094009387) (lf 4094009387)) (node (lf 8781650092566125265038) (lf 9150512897748741242926) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13429734148749317144620) (lf 1044940129259290680) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10537345173) (lf 878285499884830736) (lf 7231925411090868355114) (lf 10537345173)) (node (lf 12685041813) (lf 8265105198911463276568) (lf 12685041813) (lf 12685041813)) (node (lf 135804250415303) (lf 138552290541646) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147447) (lf 1004423676739420234) (lf 8121147447) (lf 8121147447))) (node (node (lf 33537319477261) (lf 138551552344108) (lf 7969885255928744820796) (lf 33537319477261)) (node (lf 102816351084699) (lf 9298239962830412316700) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832853149) (lf 1044940126038065160) (lf 14832853149) (lf 14832853149)) (node (lf 974943) (lf 8560036922513145774088) (lf 974943) (lf 974943)))) (node (node (node (lf 9739988966106397196292) (lf 3227955) (lf 7748515293456293724172) (lf 9739988966106397196292)) (node (lf 30239724199943) (lf 9297915697060171284496) (lf 30239724199943) (lf 30239724199943)) (node (lf 12175328513094792527882) (lf 13825065004) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 9076870068535266164902) (lf 1004410480183771174) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13892706439) (lf 3473761) (lf 7748515297854340235284) (lf 13892706439)) (node (lf 131403384971407) (lf 8264843990133075312664) (lf 131403384971407) (lf 131403384971407)) (node (lf 132505178595473) (lf 9150449851752004452406) (lf 132505178595473) (lf 132505178595473)) (node (lf 7449731119) (lf 990895278490615868) (lf 7449731119) (lf 7449731119))) (node (node (lf 14429905047) (lf 83567380365336) (lf 8707854088174666743850) (lf 14429905047)) (node (lf 7010591510958326464662) (lf 783712100156801052) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120901657) (lf 9298122896727891165262) (lf 8120901657) (lf 8120901657)) (node (lf 8121147481) (lf 972892974609006674) (lf 8121147481) (lf 8121147481))) (node (node (lf 121506840682645) (lf 13087801408) (lf 7453376426261984362564) (lf 121506840682645)) (node (lf 68723839311917) (lf 8855220874082240544808) (lf 68723839311917) (lf 68723839311917)) (node (lf 1843297) (lf 882782499154460684) (lf 1843297) (lf 1843297)) (node (lf 8658034785) (lf 7674692286165279014920) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 1204359) (lf 3457291) (lf 8560280116893024223240) (lf 1204359)) (node (lf 1319055) (lf 981902379597906006) (lf 8707908145663846449220) (lf 1319055)) (node (lf 516143) (lf 131952670539816) (lf 516143) (lf 516143)) (node (lf 876611) (lf 1062926485121916940) (lf 876611) (lf 876611))) (node (node (lf 1812045835) (lf 3522881) (lf 7231871355800711905300) (lf 1812045835)) (node (lf 57727112241161) (lf 9297942718657935556624) (lf 57727112241161) (lf 57727112241161)) (node (lf 14832771269) (lf 1117024657037197356) (lf 14832771269) (lf 14832771269)) (node (lf 9150666052579048063144) (lf 1004418177033715754) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 7674566190327676371080) (lf 3342701) (lf 8560280123490093989908) (lf 7674566190327676371080)) (node (lf 4362444817) (lf 1134990677302935576) (lf 4362444817) (lf 4362444817)) (node (lf 8929206034056095482002) (lf 9298140900131284402234) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7584161873) (lf 1044942872669356095) (lf 7584161873) (lf 7584161873))) (node (node (lf 119307817394325) (lf 92361929850915) (lf 8117414170323392626744) (lf 119307817394325)) (node (lf 106115288719529) (lf 6863008536317934354460) (lf 106115288719529) (lf 106115288719529)) (node (lf 121510733439179) (lf 9298240000213807661152) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599019) (lf 1062977062656868447) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 13221568645) (lf 3424537) (lf 6789149493632830849036) (lf 13221568645)) (node (lf 4362346525) (lf 6420151563962208682000) (lf 4362346525) (lf 4362346525)) (node (lf 581699) (lf 1008901980485435436) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 1004410478975811604) (lf 1876069) (lf 1876069))) (node (node (lf 1155085) (lf 3260747) (lf 7231925398996240449556) (lf 1155085)) (node (lf 1400875) (lf 8855301925681393827856) (lf 1400875) (lf 1400875)) (node (lf 44535523139655) (lf 105564793733166) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943819) (lf 882810542673657912) (lf 16040943819) (lf 16040943819))) (node (node (lf 14161207443) (lf 3219847) (lf 7453367402570055188518) (lf 14161207443)) (node (lf 12282388627) (lf 9150422813661565763608) (lf 12282388627) (lf 12282388627)) (node (lf 761877) (lf 9298140903429819285568) (lf 761877) (lf 761877)) (node (lf 16577880275) (lf 1044943978019749958) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537361555) (lf 107214866432044) (lf 8560262128882793775160) (lf 10537361555)) (node (lf 9150449853405433495704) (lf 119857237147676) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 8389369947) (lf 882780300131205128) (lf 8389369947) (lf 8389369947)) (node (lf 114852675792889672121417788) (lf 7674512142180183867400) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 13355786375) (lf 3227943) (lf 8560117989505461846028) (lf 13355786375)) (node (lf 15100813457) (lf 8264843985735028801552) (lf 15100813457) (lf 15100813457)) (node (lf 12027736546106338197510) (lf 1008908577555300396) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7047274567) (lf 1044916484390510612) (lf 7047274567) (lf 7047274567))) (node (node (lf 5301739535) (lf 3490135) (lf 8707691946493453205524) (lf 5301739535)) (node (lf 59927477723179) (lf 8855419019271705673744) (lf 59927477723179) (lf 59927477723179)) (node (lf 53331750412305) (lf 9298167915131978907694) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104396091627) (lf 882808887433527356) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1237015) (lf 878297594512916496) (lf 8707691958588081111082) (lf 1237015)) (node (lf 1515669) (lf 9298140881439586730008) (lf 1515669) (lf 1515669)) (node (lf 9076798002144061571222) (lf 136353804124246) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986667575) (lf 1062960569982378058) (lf 7986667575) (lf 7986667575))) (node (node (lf 51131384569869) (lf 927848737299611694) (lf 7969930291925018607676) (lf 51131384569869)) (node (lf 9224227824150620029098) (lf 864783491727196200) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139103322218653) (lf 860268902083624972) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056415) (lf 7674611221371986198536) (lf 2056415) (lf 2056415)))) (node (node (node (lf 9740061028098951421956) (lf 3359031) (lf 8707745985290935238668) (lf 9740061028098951421956)) (node (lf 96218610196615) (lf 864770297587662864) (lf 96218610196615) (lf 96218610196615)) (node (lf 15772278987) (lf 16107044908) (lf 15772278987) (lf 15772278987)) (node (lf 66528037642341) (lf 1004423674323501094) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 44531361898505) (lf 3162467) (lf 8707745989688981749780) (lf 44531361898505)) (node (lf 1071961176664260750) (lf 6715371531134182948888) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 132506252353681) (lf 136351656640566) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194287) (lf 891820484734795844) (lf 16175194287) (lf 16175194287))) (node (node (lf 18143619751945) (lf 927848735823216664) (lf 7674692309255023198258) (lf 18143619751945)) (node (lf 9076653868811560468630) (lf 10469343260) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509721) (lf 8855446074954330406990) (lf 123709622509721) (lf 123709622509721)) (node (lf 8120901689) (lf 1044950569250971730) (lf 8120901689) (lf 8120901689))) (node (node (lf 121508719730829) (lf 1080971125838446656) (lf 8117477227315245695044) (lf 121508719730829)) (node (lf 11658900734477227884572) (lf 100066832859176) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 106390194929471084095471648) (lf 909832137485139980) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8657838145) (lf 8707709954294892953608) (lf 8657838145) (lf 8657838145)))))) (node (node (node (node (node (lf 286725) (lf 3252619) (lf 7969876220142187741192) (lf 286725)) (node (lf 8117414155484147122316) (lf 14631329882) (lf 8560226106682844512324) (lf 8117414155484147122316)) (node (lf 12685107357) (lf 7084387486198430908456) (lf 12685107357) (lf 12685107357)) (node (lf 1013431976714764496) (lf 945860934504169484) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 92918464454789) (lf 3391803) (lf 8560226075896518934540) (lf 92918464454789)) (node (lf 819750800968704134) (lf 1008885487811002384) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 8634058124478159274122) (lf 1080977167783411756) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13282196222757368004648) (lf 860288695306485802) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 44532435656713) (lf 3342691) (lf 8560199058696801173524) (lf 44532435656713)) (node (lf 3154485265) (lf 783709901133545496) (lf 3154485265) (lf 3154485265)) (node (lf 6107586579) (lf 9298239977124063477814) (lf 6107586579) (lf 6107586579)) (node (lf 16040714415) (lf 936856480001851455) (lf 16040714415) (lf 16040714415))) (node (node (lf 84626873552489231146975240) (lf 1116999920173121560) (lf 7748515314347014651954) (lf 84626873552489231146975240)) (node (lf 31339772715033) (lf 1116978477548273692) (lf 31339772715033) (lf 31339772715033)) (node (lf 1117015867454570648) (lf 9298140915524447191126) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 136904835801273) (lf 990910671653404760) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 873778601320824964) (lf 3293453) (lf 6789068428839538032652) (lf 873778601320824964)) (node (lf 1564827) (lf 1080983770423492698) (lf 8707836094666878156880) (lf 1564827)) (node (lf 1581121) (lf 8855446054063609479208) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 1004400583371014164) (lf 1892581) (lf 1892581))) (node (node (lf 5033517067) (lf 3260741) (lf 8707610881700160389140) (lf 5033517067)) (node (lf 12416524455) (lf 8264961079325340647440) (lf 12416524455) (lf 12416524455)) (node (lf 15906513037) (lf 100067235512366) (lf 15906513037) (lf 15906513037)) (node (lf 1925227) (lf 1062954526829281322) (lf 1925227) (lf 1925227))) (node (node (lf 1204243) (lf 3228021) (lf 7231925408891845099558) (lf 1204243)) (node (lf 7583637521) (lf 7600842268271616311320) (lf 7583637521) (lf 7583637521)) (node (lf 761939) (lf 113262583201856) (lf 761939) (lf 761939)) (node (lf 132507057856721) (lf 1062957271447494724) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 6789122479188201341064) (lf 11274616867) (lf 8117450199120411656248) (lf 6789122479188201341064)) (node (lf 136901614297241) (lf 102265050841116) (lf 136901614297241) (lf 136901614297241)) (node (lf 138003407855819) (lf 127556167467103) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846250203) (lf 7231754255613330292744) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 13221666949) (lf 3440925) (lf 6936741460621285212172) (lf 13221666949)) (node (lf 4362346513) (lf 8264825971336519286800) (lf 4362346513) (lf 4362346513)) (node (lf 1663171) (lf 864791188308672556) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 1004413777510744084) (lf 7315693637) (lf 7315693637))) (node (node (lf 9887652997285959254020) (lf 3178833) (lf 8117369114535909539860) (lf 9887652997285959254020)) (node (lf 129205167055019) (lf 123154966773776) (lf 129205167055019) (lf 129205167055019)) (node (lf 114912858300615) (lf 9150449847353957941294) (lf 114912858300615) (lf 114912858300615)) (node (lf 9224444023324234301610) (lf 1004417078461595704) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1220629) (lf 3359103) (lf 8707755006783841157158) (lf 1220629)) (node (lf 133602945163411) (lf 117657945423896) (lf 133602945163411) (lf 133602945163411)) (node (lf 65426781003847) (lf 9298239982621621616704) (lf 65426781003847) (lf 65426781003847)) (node (lf 1126035163082014898) (lf 936859779543466058) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 14698111123) (lf 117660831105068) (lf 7453367414664683094076) (lf 14698111123)) (node (lf 67623924949019) (lf 7896134290838605381660) (lf 67623924949019) (lf 67623924949019)) (node (lf 68725987057693) (lf 909801897895477256) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105000063196) (lf 8707529810309797806088) (lf 139105000063196) (lf 139105000063196)))) (node (node (node (lf 13356032135) (lf 3391789) (lf 7748479264659274694668) (lf 13356032135)) (node (lf 417827) (lf 6420223621556246741008) (lf 417827) (lf 417827)) (node (lf 963883583311200390) (lf 927847081589604396) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15638257863) (lf 860280998456541222) (lf 15638257863) (lf 15638257863))) (node (node (lf 9731956875) (lf 3490139) (lf 7969840197942238478356) (lf 9731956875)) (node (lf 59927477723149) (lf 9150666003643397701648) (lf 59927477723149) (lf 59927477723149)) (node (lf 1513271052884099088) (lf 8855274924974350483510) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16980517101) (lf 1004417078730031164) (lf 16980517101) (lf 16980517101))) (node (node (lf 10268893319) (lf 927848735286345744) (lf 7453367404769078444074) (lf 10268893319)) (node (lf 93696104730989123407855654) (lf 6420223628153316507676) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8120901719) (lf 131956428636256) (lf 8120901719) (lf 8120901719)) (node (lf 16577880279) (lf 990906273606893648) (lf 16577880279) (lf 16577880279))) (node (node (lf 85837127663781805736230924) (lf 878307492667850806) (lf 8560235109484052758588) (lf 85837127663781805736230924)) (node (lf 35738222026797) (lf 1134999473395957800) (lf 35738222026797) (lf 35738222026797)) (node (lf 778331) (lf 1004396184787566604) (lf 778331) (lf 778331)) (node (lf 1958111) (lf 6936804508817045258248) (lf 1958111) (lf 1958111))))) (node (node (node (node (lf 155659) (lf 3326211) (lf 8707754990291166740488) (lf 155659)) (node (lf 778273) (lf 16913031292) (lf 8560235113882099269700) (lf 778273)) (node (lf 16980123837) (lf 9297996775047603634216) (lf 16980123837) (lf 16980123837)) (node (lf 1013431976446263456) (lf 972854491702034444) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 684626317392527492) (lf 3244349) (lf 8560262104693537964044) (lf 684626317392527492)) (node (lf 1035927981531652230) (lf 6715398548333900709904) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14027415693) (lf 1008926169741606956) (lf 14027415693) (lf 14027415693)) (node (lf 132506789404841) (lf 882798991828877354) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 114908697059469) (lf 3309929) (lf 8707800032884510294036) (lf 114908697059469)) (node (lf 7583686697) (lf 10200907800) (lf 7583686697) (lf 7583686697)) (node (lf 120410953375891) (lf 8855301948771138011194) (lf 120410953375891) (lf 120410953375891)) (node (lf 62129856946257) (lf 945863680263340100) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 84628054252200188107194376) (lf 13087506460) (lf 8707746006181656166450) (lf 84628054252200188107194376)) (node (lf 66524816023593) (lf 7084333436405832597532) (lf 66524816023593) (lf 66524816023593)) (node (lf 1794139) (lf 9150666042126304673878) (lf 1794139) (lf 1794139)) (node (lf 1121531562716496056) (lf 1062968272133914712) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 4630585349) (lf 3178773) (lf 7674512144379207122956) (lf 4630585349)) (node (lf 1826967) (lf 1135030264486920288) (lf 1826967) (lf 1826967)) (node (lf 106115557171361) (lf 9298239969427482083368) (lf 106115557171361) (lf 106115557171361)) (node (lf 1925351) (lf 846758098034458644) (lf 1925351) (lf 1925351))) (node (node (lf 11476770955) (lf 3211591) (lf 7231889370199221420052) (lf 11476770955)) (node (lf 128105521160359) (lf 7084387473004291375120) (lf 128105521160359) (lf 128105521160359)) (node (lf 15906611341) (lf 9297978763947629002798) (lf 15906611341) (lf 15906611341)) (node (lf 7315742763) (lf 882803389875388466) (lf 7315742763) (lf 7315742763))) (node (node (lf 5570256915) (lf 3252619) (lf 8560118003799113007142) (lf 5570256915)) (node (lf 11216124835161132335120) (lf 7084369463003828371480) (lf 11216124835161132335120) (lf 11216124835161132335120)) (node (lf 6241853509) (lf 136352327729216) (lf 6241853509) (lf 6241853509)) (node (lf 132507124957392) (lf 936857586962661446) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 7969822190145161576584) (lf 1008913530189774888) (lf 7969903268128231079992) (lf 7969822190145161576584)) (node (lf 12416524441) (lf 9297996768450533867548) (lf 12416524441) (lf 12416524441)) (node (lf 8191345281055680184474) (lf 666607518017028104) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2072701) (lf 8707493781512778776584) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1543577607) (lf 3408159) (lf 8707628891700623392780) (lf 1543577607)) (node (lf 10805813393) (lf 6198808649475800924176) (lf 10805813393) (lf 10805813393)) (node (lf 125357547602052) (lf 981884780365135916) (lf 125357547602052) (lf 125357547602052)) (node (lf 1908965) (lf 1004418175557320724) (lf 1908965) (lf 1908965))) (node (node (lf 10537246859) (lf 3293521) (lf 7305739396888977145876) (lf 10537246859)) (node (lf 128654538793098) (lf 7896134284241535614992) (lf 128654538793098) (lf 128654538793098)) (node (lf 8781650092566125297862) (lf 136351119769646) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727060930605) (lf 1004421476508172344) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10268876947) (lf 3506559) (lf 8560280133385698639910) (lf 10268876947)) (node (lf 1515699) (lf 136349643374616) (lf 1515699) (lf 1515699)) (node (lf 119311441748167) (lf 123159127523406) (lf 119311441748167) (lf 119311441748167)) (node (lf 1675407239156744292) (lf 972888583004946506) (lf 1675407239156744292) (lf 1675407239156744292))) (node (node (lf 8043618171440365453450) (lf 136352529055788) (lf 8117450201319434911804) (lf 8043618171440365453450)) (node (lf 103916399648939) (lf 9298140883638609985564) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103322218715) (lf 972852292678778888) (lf 139103322218715) (lf 139103322218715)) (node (lf 139104060407996) (lf 7231871349203642138632) (lf 139104060407996) (lf 139104060407996)))) (node (node (node (lf 22541129293831) (lf 3244337) (lf 7305793435686459179020) (lf 22541129293831)) (node (lf 15302197380) (lf 8264898028930557345808) (lf 15302197380) (lf 15302197380)) (node (lf 1663051) (lf 1080969471201902636) (lf 1663051) (lf 1663051)) (node (lf 16577781959) (lf 860290894061338662) (lf 16577781959) (lf 16577781959))) (node (node (lf 11745222795) (lf 3375457) (lf 7305793440084505690132) (lf 11745222795)) (node (lf 91277957943849737030778894) (lf 6420169582758764707864) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14027448465) (lf 7896071254737473241142) (lf 14027448465) (lf 14027448465)) (node (lf 7584211023) (lf 972882535489667132) (lf 7584211023) (lf 7584211023))) (node (node (lf 14429642899) (lf 1080971122617221136) (lf 8707746001783609655338) (lf 14429642899)) (node (lf 101717107859607) (lf 8855193845887406506012) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426882073) (lf 138554572243056) (lf 66526426882073) (lf 66526426882073)) (node (lf 16577650871) (lf 1062963874087403600) (lf 16577650871) (lf 16577650871))) (node (node (lf 103914386186381) (lf 1080971125167358006) (lf 8560280145480326545468) (lf 103914386186381)) (node (lf 68723570860077) (lf 95668786282536) (lf 68723570860077) (lf 68723570860077)) (node (lf 1827035) (lf 846753702135431180) (lf 1827035) (lf 1827035)) (node (lf 8658067553) (lf 8560117987306438590472) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 1204357) (lf 3293449) (lf 8117513223126915891208) (lf 1204357)) (node (lf 86441664369572614215221262) (lf 1080977167783411747) (lf 8707836088069808390212) (lf 86441664369572614215221262)) (node (lf 532543) (lf 9150449844055423057960) (lf 532543) (lf 532543)) (node (lf 942183) (lf 1044940126306500620) (lf 942183) (lf 942183))) (node (node (lf 756688309946753156) (lf 3408193) (lf 6567788569145960087572) (lf 756688309946753156)) (node (lf 7046766631) (lf 8264925050528321617936) (lf 7046766631) (lf 7046766631)) (node (lf 15906611403) (lf 1080987063388209196) (lf 15906611403) (lf 15906611403)) (node (lf 136904835899561) (lf 936853737262678058) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 114909770817677) (lf 3244397) (lf 8117540251321749930004) (lf 114909770817677)) (node (lf 4362444841) (lf 1008889885857513496) (lf 4362444841) (lf 4362444841)) (node (lf 981902380672499858) (lf 138550948364346) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7584194665) (lf 990899682979577924) (lf 7584194665) (lf 7584194665))) (node (node (lf 101715094462601) (lf 1008913529384468508) (lf 7453331383668640809016) (lf 101715094462601)) (node (lf 12416639145) (lf 8855220867485170778140) (lf 12416639145) (lf 12416639145)) (node (lf 67626072629275) (lf 9298239996915272777818) (lf 67626072629275) (lf 67626072629275)) (node (lf 8389615675) (lf 1062970465587028060) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 9463472261) (lf 3326229) (lf 8559955859918876213260) (lf 9463472261)) (node (lf 1318945) (lf 5756068777307456864272) (lf 1318945) (lf 1318945)) (node (lf 106115624304800) (lf 864786790262095916) (lf 106115624304800) (lf 106115624304800)) (node (lf 1925315) (lf 882786895388991508) (lf 1925315) (lf 1925315))) (node (node (lf 13624369291) (lf 3162443) (lf 8560054943508725055508) (lf 13624369291)) (node (lf 15637749897) (lf 9150422809263519252496) (lf 15637749897) (lf 15637749897)) (node (lf 1062970471896088716) (lf 8855274920576303972398) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16846266603) (lf 1004421476105519154) (lf 16846266603) (lf 16846266603))) (node (node (lf 12013707411) (lf 3506553) (lf 8117414160427787976742) (lf 12013707411)) (node (lf 11289920813158002606098) (lf 9297978751853001097240) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 729109) (lf 9298086860234290741312) (lf 729109) (lf 729109)) (node (lf 942163) (lf 1004421477447696454) (lf 942163) (lf 942163))) (node (node (lf 6107144219) (lf 1135014319756378152) (lf 7969939296925250109496) (lf 6107144219)) (node (lf 136902151184553) (lf 9150449837458353291292) (lf 136902151184553) (lf 136902151184553)) (node (lf 6510321755) (lf 860288693024784392) (lf 6510321755) (lf 6510321755)) (node (lf 8389500989) (lf 6936642379230459625480) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 9597689991) (lf 3522847) (lf 7674674273965792755724) (lf 9597689991)) (node (lf 12953329817) (lf 7084252365015470014480) (lf 12953329817) (lf 12953329817)) (node (lf 56630151012359) (lf 1135007169977434156) (lf 56630151012359) (lf 56630151012359)) (node (lf 1892455) (lf 990873288258060308) (lf 1892455) (lf 1892455))) (node (node (lf 702640716170477700) (lf 3359063) (lf 7969822183543728963604) (lf 702640716170477700)) (node (lf 3020251149) (lf 8855401004873196158992) (lf 3020251149) (lf 3020251149)) (node (lf 8781650092016033906830) (lf 9298086850338686091310) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13429788193594314407980) (lf 1062954527768805432) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 10268876933) (lf 878294295977984016) (lf 6936804527508742930474) (lf 10268876933)) (node (lf 1466517) (lf 8855401009271242670104) (lf 1466517) (lf 1466517)) (node (lf 135804116164807) (lf 119861129461846) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986896983) (lf 1044946177043005514) (lf 7986896983) (lf 7986896983))) (node (node (lf 33537050976269) (lf 878301994572759086) (lf 8707755018878469062716) (lf 33537050976269)) (node (lf 138001260109995) (lf 783718697226567720) (lf 138001260109995) (lf 138001260109995)) (node (lf 139103053766813) (lf 1044909887320743944) (lf 139103053766813) (lf 139103053766813)) (node (lf 115457138689183988937637950) (lf 8707610875103090622472) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 9740061023700435124228) (lf 3277107) (lf 7969876222341210996748) (lf 9740061023700435124228)) (node (lf 88859811084653856798556166) (lf 783705503087034384) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12175328519691862294538) (lf 14362001452) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1908841) (lf 1004411579695415334) (lf 1908841) (lf 1908841))) (node (node (lf 13892968591) (lf 3490145) (lf 7969876226739257507860) (lf 13892968591)) (node (lf 131403384938639) (lf 8855139800492854706200) (lf 131403384938639) (lf 131403384938639)) (node (lf 16175079633) (lf 9298023804341949300790) (lf 16175079633) (lf 16175079633)) (node (lf 16175194347) (lf 1004423675799896124) (lf 16175194347) (lf 16175194347))) (node (node (lf 7896026202252887867526) (lf 107212584615960) (lf 8707908131370195288106) (lf 7896026202252887867526)) (node (lf 9076653869361651925158) (lf 819740897712635932) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769369) (lf 8265123242996786741326) (lf 66526963769369) (lf 66526963769369)) (node (lf 8658034793) (lf 1004421478253002834) (lf 8658034793) (lf 8658034793))) (node (node (lf 103914654638221) (lf 963877535526600768) (lf 8560181070686570725444) (lf 103914654638221)) (node (lf 68723839311901) (lf 9150368779262130241576) (lf 68723839311901) (lf 68723839311901)) (node (lf 106390194929471084095537232) (lf 1004410478438940684) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 8658034753) (lf 7969840191345168711688) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 1597575) (lf 3178765) (lf 8707908112678497615880) (lf 1597575)) (node (lf 1564833) (lf 1008923977362178134) (lf 8117540278809540624454) (lf 1564833)) (node (lf 1581247) (lf 136350717116456) (lf 1581247) (lf 1581247)) (node (lf 876579) (lf 860278798225293332) (lf 876579) (lf 876579))) (node (node (lf 2885787659) (lf 3547567) (lf 7674593213570546450452) (lf 2885787659)) (node (lf 3825541129) (lf 6863008529720864587792) (lf 3825541129) (lf 3825541129)) (node (lf 15906513093) (lf 1135039055815114796) (lf 15906513093) (lf 15906513093)) (node (lf 1080992019110461608) (lf 972882534281707562) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 936828446616682632) (lf 3285391) (lf 8707854076080038838292) (lf 936828446616682632)) (node (lf 7583834157) (lf 6715398552731947221016) (lf 7583834157) (lf 7583834157)) (node (lf 6241853523) (lf 8855446063959214129210) (lf 6241853523) (lf 6241853523)) (node (lf 111225898279995991999184976) (lf 1044942878508122180) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 119307280490633) (lf 92363473387560) (lf 8560136028093227171896) (lf 119307280490633)) (node (lf 106115288719513) (lf 100066027552796) (lf 106115288719513) (lf 106115288719513)) (node (lf 138003542139091) (lf 9298276037806919712880) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599003) (lf 5460866824533992112136) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 10000375941) (lf 3490073) (lf 6936723446222775697420) (lf 10000375941)) (node (lf 6509830173) (lf 6715299469142098378768) (lf 6509830173) (lf 6509830173)) (node (lf 614467) (lf 1080959575597105196) (lf 614467) (lf 614467)) (node (lf 7315726437) (lf 891817739512496148) (lf 7315726437) (lf 7315726437))) (node (node (lf 24740957921293) (lf 3342667) (lf 7305712375291212873748) (lf 24740957921293)) (node (lf 32438747504683) (lf 9150449830861283524624) (lf 32438747504683) (lf 32438747504683)) (node (lf 61028197556295) (lf 7600923345159537033262) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943787) (lf 882806688410271800) (lf 16040943787) (lf 16040943787))) (node (node (lf 12013756563) (lf 3375485) (lf 7748515307749944885286) (lf 12013756563)) (node (lf 16308953267) (lf 105563317338136) (lf 16308953267) (lf 16308953267)) (node (lf 565269) (lf 8855446067257749012544) (lf 565269) (lf 565269)) (node (lf 16577880243) (lf 1044943972181205062) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537361547) (lf 107215269134380) (lf 8707836081472738623544) (lf 10537361547)) (node (lf 1531963) (lf 123155772080156) (lf 1531963) (lf 1531963)) (node (lf 6241869853) (lf 1004410478170505224) (lf 6241869853) (lf 6241869853)) (node (lf 139105067180253) (lf 7748299118475156291592) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 11208351879) (lf 3309863) (lf 8707691942095406694412) (lf 11208351879)) (node (lf 15101075617) (lf 8855139796094808195088) (lf 15101075617) (lf 15101075617)) (node (lf 12027736550504384708614) (lf 1080966172666970156) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047274535) (lf 1044957719029415956) (lf 7047274535) (lf 7047274535))) (node (node (lf 5301723147) (lf 3539287) (lf 7231970434992514236436) (lf 5301723147)) (node (lf 59926403964941) (lf 9298140877041540218896) (lf 59926403964941) (lf 59926403964941)) (node (lf 62127843434513) (lf 9150666020136072118318) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175177963) (lf 1004410481660166204) (lf 16175177963) (lf 16175177963))) (node (node (lf 3691192343) (lf 878301992559493136) (lf 7231970447087142141994) (lf 3691192343)) (node (lf 1548437) (lf 8855446045267516456984) (lf 1548437) (lf 1548437)) (node (lf 9076798002144061472918) (lf 123159932829786) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130803) (lf 945870277333106768) (lf 16712130803) (lf 16712130803))) (node (node (lf 85837127537679366701088780) (lf 963877534318641198) (lf 8117504244514963456060) (lf 85837127537679366701088780)) (node (lf 9224227824150620029082) (lf 11274649640) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16980353181) (lf 666609717040283660) (lf 16980353181) (lf 16980353181)) (node (lf 2056383) (lf 8707628889501600137224) (lf 2056383) (lf 2056383)))) (node (node (node (lf 84122371432583) (lf 3424567) (lf 8707773006888699510796) (lf 84122371432583)) (node (lf 127005338443943) (lf 9664036880) (lf 127005338443943) (lf 127005338443943)) (node (lf 13893197963) (lf 16643981356) (lf 13893197963) (lf 13893197963)) (node (lf 66528037642281) (lf 1044940128051331110) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 18143082815497) (lf 3195235) (lf 7453376399873705295892) (lf 18143082815497)) (node (lf 1071961176664227982) (lf 7084306412609045069848) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1080987069898670224) (lf 7896134305132256542774) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16040943823) (lf 1004411581708681284) (lf 16040943823) (lf 16040943823))) (node (node (lf 31337759285257) (lf 963877532842246168) (lf 8707709977384637136946) (lf 31337759285257)) (node (lf 1515577) (lf 927827290380140572) (lf 1515577) (lf 1515577)) (node (lf 136903762043033) (lf 9298167932724164952142) (lf 136903762043033) (lf 136903762043033)) (node (lf 66527500640313) (lf 1044957723190165586) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6936696433977169445004) (lf 1116999922857476160) (lf 8560199085085080240196) (lf 6936696433977169445004)) (node (lf 11658900736126696652828) (lf 8264961092519480180776) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 106390194929471083827036192) (lf 909804096918732812) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3162371) (lf 7305793433487435923464) (lf 3162371) (lf 3162371)))))))
set_option maxRecDepth 524288 in
private def p34888 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9a485c79903720f2a42cc25f08710826075825b0235081e10382190411204e31292c10db1201e330805508bd201649e881290031bf439644d389a6193c8de46218d5a46ba269c6211fda4a6486b91af087e18f432a8653234a46fc22688a111462004402885911fa204c48584d304d6201c896891722f246b432e92bf0546269a8bcc62d0c4e019c23549178c5a18ac39b92b10a3246da403c2630cbe0a74028827700ee0c5434244d38c423fb494c90d7235e10fc32a91a50c7a194c8df844d09a6229440389170d5a0d4c8cd87b72535134e3108fed0caa469494c90d7235e10fc31e8653237e11344528807122e228440088fd0d5a18b43138ecd1d9e45e495182670e724afc32e865f235a44b4033828f0e2e1b4436a87b505ca0b648dd905922b6129417882f309a611a294dc7170da14a6601792aca1af435c956529591ae252441c50d78a7e14e429490d7237646dc09c9294916f1ed436c46d38056040c0614621a55a4af436980210c424a548d74623a4ce2282310c6d30c424164057915b116e186c94c8653116e1ce48bc861b237e0b6431e929e8c4322dc39c91790c46188430d86170ca64a6c8df529f8db21edc95c529b80664aec1a982e723354a56316862b0a524a7a45bd2a10da618f432a91a5252a228440088b7235e02e4058915b20b200cc16f929aa52b10ec226803320b202b494a48b78d5a1b4c32a91a50876026400d863d116e23f423a84bb258e46b432e862525320994962915b23361edc05786d905ce4162963c62d0c4e11a2962c26706a645e294cc43b01320084316862b1226200445b84770b1e14a494c52c38c4a4b06489893b11f94afe21f86ad0c494ac639b8739236e050c8bc52a581f2023a926c715115b1ab436a46d38da618b401d80270caa469429f90d70a5204e48db48778d5e0b7c36a48618f6e1b5a369c8ad0ca646fc369919b0caa469401a835f21ad1b4e02d912d052e18f4025805b225a01748d6865d003a22b4369915b05ba1abc3db886110024932430c2dd0d5e000c131862b10b221844398279058621dc1b183bf069645e2369c8ad00b644b402c8057002618a47668ecf0caa194c8d291bf006600d482c90d7059e0bac36980d703d207c411a48ad80b644b402c8057002618a47668ecf0caa469432991bf2562456c4569059059e0b4417592a523364afc11a81c1012e1b4e07c82970da54afe009811301ae07c429f90d6a54b016402b8013255e0f4411a48ad80b644b432a91a50ca646fc02e91ad0cba10f4025863d089a228440088ad08ba12ec172863d0ca646fc22688a5100e245c131862d0c524aec35691af090e4a948cd87b70dae1c548d8848b257b14e48dd52a586be4a9295dc63d089a228440088fd0ca646fc31292b70e721edc8bc92b986a6466a958c655234a194c8df86af00ba46b421e863d2562466c16e87b7256f113436c92b5914a4ace4978916a563016c8968655234a194c8df86af00ba46b4131843d0c7a0b649589059013e1134450880110c20bb416052b180b644b402c8057003a004c3168ecd1d9e4abc11a81ef01ae48cc14b8bdea55f07dc08980d6a55b19548d252ab85da456a952d2a521ad4aa632e92a78e2e1a12952c53d0a5a46ec2ce91b6a5471dbc0ba8378a543194c8df529fa36e167428d529d916e24ec450529b8ca646fc3578655234a10ec32791bd089a22944038917252d4a6628d91b6a52f1c5c36a5295887614fc86b8021002a3b34767844d0a7200cc01791bb20b23fb40fd80ab02b6066e0cd819104694a4e39087eaa52308fc10b85fb109a2524477528f842e23944a1884ea51b22dc49d881ea51705843a99289831a1e04943c83f11f224da942c4ed0df61cb2941c21d04360bfc3f0837aa5031aec31d802305a149fe37e82fe9263106c0af875506d61e0443e89491261025e05780d6812b025c0098094a4fb17b4307527b8f061faa937c62d03d207c493752798cd20abc1b786db80c60a3236bc6db0c261b5a93bc6ad0db149b63d483dc8da71c5c31f82e30f6e0cb4436886f100a201c48a890d0da618543424135800e00149364133826a04cc11a5263a4c6216293ac70709a549ce21282fca4e317cc38384d6a4df08d491e8063026648fc9208176a49f0024001924ea4db1ce419b526b8be6134a459c8ed116549269248860a4d324ec45b5267900222b2932c0070002197c13b4877800e001443b526392762422930c93b10c1497e45788b8a4bb001c00186af0581496e3db86d8a4b305ac11a52578d5e1ab48b3525580120004929c65d08b94946402890a90ef0f0439c83389017202c43b48af900a22ba927c6ad08e9493648986d8a4971b6445b92499276244a42dc93d10b5491e32786550ca6487217cc42505f1491649d8858a487110c227486390ea24bc431482d924620b2920c16f02e6009a91fc17102da009a91ec16702ca009a21bc41f086d48ee396864b0e5d48e6033828ca46f17bc276847b09a548d64428949127d48ce0408087004d459617282d722c92d662b985710aca2d62918c71d0e36470a6c9c01f0c660a3a4f2c21d044a08124b7c96f13fa258c18a89d892df364c4f2831112dd48be38d871d23e5364e189832912b9360e02f8063046914be29785710ace360a297cd930aca3612290c5210a5e444a916c24b0859) (ReplayFast.packedGroup 6 0x21422fdc93b0bf5234e49d88d28faf25443eb490192961f5a47fc94f0fad23f64a687d690af251c3eb46259206189242ac9010c49214e47f862490a323f4312484d920e1892420c9050c49085e42a82169057214c10b481d90ae085a40dc851042d203e4268216837721040dd40e590560392054c81b0151203640e80a88023203c0084809901a0042401c80900211ffe40180108bf71ffc00843c988320f221e5c41907950f3620c83cc8b33179c2cc454b8bd2152a2a6c5e90a9913062f584c0898b17ac2624473887e11ca23bc43f08ed11c621f84708bf317942fd45f78bca17da29ac5e50bf1148629a8520a6a7092c9a9534d85524d329a4c2ab2691113e221844ea64b0aa499252e78be24b9a986c42126194c862249320886b0eac21a52e38d664b8a962c7452589242e20c890a900f10f4403527f884a49fa9b9c64d248549b6210926c85f7109417d4301884a0c0226bc5f309ad16b62f785ac890f111c24344d18be61342267c5f3099d13562f984d486ef108c1bb437b88460dea1bec42306f91456224851487c710841f143dd88420f721edc42107b51476224851c8a2f112428b446b888a11aa2b0c5f10ac1157e2f8855e8abb17c42ae437588460dd21bcc42306f111b6222846c88d311142344465888a1192233c44508cd146e224851a8ab317c42ac455b8be2156a219c41f086510c620f84308c1717b430552378df648da2d9c5ef0b6516be2f785ae8b6317bc2d846098bda1822303c5ed0c0d18362f6860ca6bb11149ae5355874e4d529b8c65325594c5e22493168823094420852a388464a8a9b7c6fd0e5d4db6091805f05154dae0c5936991e620f649a883c85fb0a1c146866d05f9213e427821691bb23e446e487f926a21fa9b3c05f04694d9637e872aa6c70954091536184a210da371c6710cd21e2a36ec6dd0dc618ea9afc7eb05ee08d29aec0670ce611b29adc0f301de009a9acc0190c5a09ba9abc633003e0a2a9aac4230eca05a41bc53538bca1ff42fd535186320c6c55e51418ffa15cc2e2814917f64a6c9a35111a22244fe29185370a6643d2888d1110a5a14a487b5111a22214fc905451988921462851d13f228214fc851513f8a6e14cc84e50a1a6a2428429f913ea6a314b4294909ca69f1094075927ea69b00ec98c934b8c4e09ba9a4c6692576004c1465347847a0fa40da81e0a68b14b490653438a7e14b490748d98396039c11a420d8fea17a499b850311c623944a4894311de236410692daa68306d42f493370a06238c47289491286210c46c81e1041b08342a5533f8c961a8299ec7f50ae217145fd823f267723ec0f0884b913e212a99cd33914ca0c7c5385339863a0ca45f1533783721e642818598a66b09540d345ff8bca17fa227c03d089d4cce2f885ed0b054cc633486a096ab15d42b8856716a94cbe37c86f70c754c46211816906e93fee4798933926a24ca5fdc5e5047e17142fd4afd9ff62fec57f838515f92fee1c8838b17f53fee1c98389071e2cba7d5cffb1f5a075c7e24cf599ea3eac0ed81dd1f3d3eae7e181d71f554b7e334869c99eb3edc7d281d91ff12ede32a92de8a331d1428c4b0599ea2c125d6d311176e2eb41f38b868a33050c28c532d983e2d165a7807115952cf65a28b3d07ce2c6a995c4470d8a18ea988d31118e20fa463053298c66007c14643df88420f7a993c2190446069a992c03b00b60232432c89310c933d667a838d0706300a67acc17070e33d259ac221045e069a582cb35160a0e045a25323a626093411182028a5f2d6429785031b154c8609c851aa63f4c5498c531d8be217b42c3531b8696009c16281c907c14c6602d828ca62f17bc2f88514a62b19c433687ea866f099c19b5313849a069a988c3ed07e63442987c44902721462986c7a107bd4c2e2248518a6131974029868700f24c1e487881791da205a982c255035d4c0e222866708d14c063348288886b107c12b840f08690f8621083e0a5ff10843d083e0a5fb0704102506d8d8a02e416842ff884a0bfa827c41f04a210c2823d04f208e0b64836504f85c60b54827516585c2459297dc6430d0d4be65338a6b062629c297bc6af0d66480297ac2fb25e71c14380863aa5e3099404f82c2a5df4bbc0c28181204d4bbe82c817f20654bb608281091f454bae7ec90ab0302456a974c7d90f1d407e7eb8297203d4b9e0b5855ca5cb086411181a8a5c7099405382c2915323b445452e18432088c0d7483591da20d241bc893106d4b7e024826ea02f405c2949008a5bb18bc31887aca47319cc91c52db8ae217ea96cc4f90c194b5e12f8436a5ab03ac0904411882210da969c7f108594b4612d8436a59f10ec323844ca59b027c369525b8c8a496a965c79b0fd54b2622285f30be211b293ac25d24e94b1e3c287ea90e7029c1604125927621ca08fc125043a047a307c30f064a2a4a0d8c5ed04be183a0d6c1ad043606c2962c1430a390da620d8368a58300bc2268075257f201445152bb8c9e09ba95cc02f08990d1e013923f068e0de2958c64f255b010413752a1843e08c408e529f8bca17f40ef929b91e221164a188448f3b15dc498479b8f3a1e6c31d529984b649d60758122a36f1af43844439883e0e8421c51ad883e10e28bcc1b70b35435e2f980f724e9269e44d88f791f223da48bc03f0266)) (q (ReplayFast.packedGroup 6 0x521612d843706b246b2a41c5c703c552060b087530a9551fe1d691aca8fb1b3c63f547b911617e2a3cc629255951dea32888311f551d61ca91aca8e748fc013833d06f151c620093c2a8df096ca334917815e245aa36c4ef190951ae26d8bc0a8d308fc0db85bb270b4e142fc5467875246b2a28c38b28a149be3cb81b524dd51961c5815f0eaa0daaa31c7790efa470aa30c571169d517e0ed81dd20652e065c08c950b762e225c0c5b90b8e2e02a2ed06d0b6602d40e382d10c6e009aa2dc03b012551660ba8560a79309149e454578f2a4d02a2ac2450319514e0af8161189951460af944aa89f06f40ff413d828204f411a52fd840a4bf40df82d0a89b005400d8092a8971fd412285772791512620792d0a88f0eac0d3544583820f82a21c70701ee1352a15c16328555106057943f8d760b3aa1ec2cf016602bc090543b8f32166a352cacb09ba354a351c6a30c4e1a9296cc5e50ada058496c85fea85b1c1ca1654398d860b42a10c7950f79230ea1081e08987130c46188f4a86f05d42af543582d6157aa19c32706422f923ebc8830fad50c613e93c2a6831fbc9a0542fa6b60bfaa16c0f705fd50ae3ae8368a853435c83693748907120c0e585b0a84f071c11a5425844a49aaa11c39d2359212e42581e2a84321244444945928a0782a0fc64308995076028865f1011506e01f80d6a83308942d85417a4a2214aa0ac67300ce11aa9bac0f726e9504e019844d2823030c41488aaa81f4944451540d80d609c4a05c67705755026129860ca7d310849f4540780724b340135405a1ce14fc8e65403a59a023299bd3370bf150061128122a72b1e7c9ca418f847e15cc0a4818f17f54ffe42281e2a7fb05a40d553fb91ca23c246bc8d711de17fa9fcc05b004d4fde32786a0a7eb06f40df9232a7a306d49e853f3837a06fc01353f184e20aea9e8c3f127a1063e9b4818ea7df1b649f6c82912394fae3b387eaa7d31e941ef873f8e7e1faa9f3c89b27cb23dc2ff53e38066031a9f0c05d011d4f7e0da83e903c54f7611d93d727b70fc437953d991ee14d29ebc5c70fde17f29eac7db07c14f4e0da93d18f2e0f329e7c6bb05994f2e37e80eb0e5e4f2c09152598be249629e6c153029a009a9e5c2b124fd231646288fea79317fc9b4818ca78f494448a53c58bb224ba9e1c2f905fe1c0416853c1811609549da93bf8456069a9dec4f710014eee12c860aa77310b49be818ca76f48fc1bd49058f5616ca1dac257076a46b2379c797036a10642e387ef047e179447788f1110a211448283cd079607840f187bd245a027c357873902521b544899261024a214416083370eb61bcc42b53b581164ece12a811aa76305a41bc53ad8f4a4eb29d7c0e902454eb60e2834907c52516422884e9097212c4a2459b8372166a9d5c21d045606a29d4c16906f54e9e02d828aa74b0b3c1f153a38df603b49428121093649aa9a0d3410bf94e8637e8728a73f19a4145539d84a61774306539b8bb2183297ac25325e94e660e185b0a72f089408e539588f616c29c9c47b21ad4e4606a8120a71f069404a538d839a1eac2d8538b829207829c4c7e10abd4e1e0759272a70b4a6c0f1538381d64dda9c0c9a70bf94dfe0da81e2925f0974497483b908a20ea9bec83f11354dee0db87950a0616629bcc62b0b9a14529bbc6fd24e54dd63839272a6bf13e493e53518f2a16629a0c7bd266f24144784859883e216297ac5db0c192196432884ca5b7215c47752d9901e23ba969c25123594b3602b8059046920264048840a583192c34e52b984ae46b295bc21711fd247e3ca891ea55f1fbc94fc5c70bf14a4647b85f8a517025c06b80ef05f14a0e37e82faa4df0f34445c88b11f5494e05e811ea45b19143de5179884a4d7a582c5bf26810d1e211834692a31794948494f88764ada4a6c03f24dd08363a9820c8a5f2d54297494b884a4bd24a4c23f253d251e21d92c0928715bc94549418fea4b6a498c38b126122de32288b68f3b0e2c3ce493d862e4d4246cc5ef11b124ee2f39336926b2bf4582460f864e183a497c5ed25b124a620b92d2924710ec95c48738d6621ca490c2df2599247e2f3917891f3087c94148ed887a494a473c037255d0b0e13282c2858309941604479887e11e22fec5e50bf9116621e845888bf10f422f436b88360daa13cc26304f109de131827688eb10fc23a436788360d9a177c41d05dd0ce61338338913f105c916442d882e10b2226c43b0899116e21e845a88bb10f422e4461887a1182285c4410a15166e2f3859a898717ac261481d913e207244ec89f1139222e44f888a9107227c4414869913e21a210bc8f9042d235647c88d4909323e442448c591f22312449c8f911cd20fe47c883e8023224c008489191262242438c89310e120a644988289033224c40c487b912621ea404c8ed1011233e47688ce904f23b4413480d92462032483c9231241230e49188c290d7248c43548db926a236a054c943015124164a1894091cb250c47248879286221a433c94310cd215e4a48856901f252440748e39292238a46bc94911ad23064a488c0910b2524442487d929221f2481c91f125123ae48f88ea91c3247c47040e5925e0392465c92f119522ee49788ba911f24bc447486f925e21ba411c92f1045232649e88c890db24f443648519276) (ReplayFast.packedGroup 6 0x49449548ea50c7e1c5c17293c7110653646e08e930202539406180a11e554aa631f92a91bf14f1e32e86849d4b246c413891324c2027c16f82c10186107c38b831118dd3a5ea7a891a9d2b18fc32e87150d0a4f1c36a4db590e65374a7f888329b21fa4118821f29e6532408d8e8d1d4a36d47498de50202127c24984d51d2e1cbca6d8e94a9bb3b0c43994ff11065364a7994dd1e3e3cf46ea8e17093e124c08082d7013e3dac7ab94e9097a1acc40f926908e95376a818493093e220ca79829129ce5372a81c88329e653fc6dd94cb1be6040416b890f29eb209ca7454dd8462087c08d94ff11065364a7a8da91c03380408494dca9eb1fa4a7f872f110653649a5810100ee205441182d729d1539e44194f30462087c08d94d929ea124ca81849f29cd540e6d480531bf153d66dd80531df5539e3f494ff11061cbca7994d92696014c77d888329b23cbc11887e909aa087c254860d29514d2e11887e909aa37046e48dc50e3a041425e8ad2a5f31cbc090871d020a2b4a76ad25f08e9396e0848e5a9d874d2c4414e5b884a107c15192f890e7220ca79844b29fe220ca7a853f10e637546d694e7089a228445588a324c220a49288e3f0d0a1c5c38e8dd91b92532424684a71b6a37146d486b3014e0b5c0618315058138fe150835d1b6d21ce29f8873054614fc4398883089653fca7a89231146494445588291032536472d8ec31c7e3a4a761d4f7110538fea7f888329b2108c2128ed50d0a195c144828f054e012c7618e3f00f13b5644194d90e2e1c747a08f2f091a129c7958df9014e040416b80c29cb714fc439844b29fe53d449188a324a222ac40c8425083e014c32e80770d0a0c541948cbc90e7220c22594ff29ea248c45292b311562064450926129b23cf4a7b8ea51cb6014c1328ed500ee04040848e171ed6129c2478f9b1eae1abc16c8873062a1b5276ad4ff053e0d7476a550198220c445f754ff9106108c21282ab260153f61c18a78a9f733b41c58d2ea9db3a34a728f0090cb1acc43292e2a997536477d865d054e3af414894f51dc31dec3434e3f8fca05fc71f878b0ef60d7ca6582d51dc1387e3f2805329da01dc3c581790846107c70f94cb29d70e2c1c88c469c3f109420f831d060e387c663534b884610941438013269553361e08c589b7353cc6db87e50f1653aca7b94f31b6a14fc6d6835f1b720b54a66534b884610949a58288a9f3004c13754f78842108c21294cf859a533c16554f58c82192478f54f3855252c240dc87f103553c6943818aa9df167428a54ed80a601e2a75c77b1b6d53a604f80c2a9cf536421184250cae1974147805b1b815396210842505a71b1405c82d2a9c71acc23a53e5a7ca220256ac56f0aee2b5256ccad9149615b457154e18bd6038c10b4a3f947e0e1452054df83021de45a754dd8fd21364397823109aa385c6fc8dfd29b712f438e8ad2a9b3108c21294d78ce6019c14754cf8c5e006c14753738cba116273fc7150da939c62a78e6f80ba11aa735c0a10da539a630085849ccf220441f818a9c3f108c212841f194a0e2c5914de388262dea688c4210846050c3a2834a99d318042c64b3d808e4dca59ccd45071633ca441c421083e378c02094d51cce2cf495d82b711062ce470f835706be39a473783c105aa3162441cb3d110639ac21494cf1cdd2cf66f194d51cce220c735842108461f9420f8e7f1ce2387c1ab835f0f1639a4737877b175a0f0467481551a220e0c59e4db38e5e129c3954b39828e378ca6a8e67110639ac1168421043e109420f8db3034e05fc59c8b23057e2c32a6ac421084a52ea6f1cde306be387c738c53f1ce2534e02494d18caa490aa67c64f06be387c29f8e711d0701249214de39bc639bc74188831cd6087c113841f299e387c0ff81d708522deaa67cde31d06220c73587e5008a533c73f878b0ef65332a67cde31d06220c7358231043e107c95d82b71b66046c214810114f95336210841f175a532c0aa8b1a9d070b9c16d8e82a997108c20f94c798e20e0c62a48838462087c113835906ba39bc70f88831bc607fc0eb853f1ce22edc1598db3298b046c170810114a13a0e74194c91ccd220e1ae8e1f069e39a41ac8e6f084208c410f8423084a107ca6383af07620acc15a8db3298a532473382d50782311461a8b0b18c23164188831304860604a328a7b18be220c3fb812309fa23ec26c85ff18b953262108425279d531673f8e6f0fbe1fa4a6254c780820d6473787df0fd24aec9b88e7f298b1cac74187c90e2e530e3db82e3193d530627d8120a97f18fc94b54bd813e031a978c3c10d5e4bc2a5dc0af059552e632e805308bd4c3e2a7930ea96f153c333846aa96b011c92154b38c9a113aa58c423084a52be02d828689e313c493e54818ade5202a56c4190f2e215aa55c87d112952a6a5494ab1a9e137c56354ab89c2136c56154a99592354426e8d668a2318c423485110ac1529e34c872a8e7f1d0c39f47bd8f2e1ef2a52c25d09fa1832a51c25d09fa49f2a50c2230b65527e3f0872a8987092406e84c30bfd527606a824f0409526e12b8430a933039c0748026a92f06fc0de9495810a01fc01343cb836a1e5c1e5549384be1832a48c76d06f9523e129860aa91b1d740b1836aa917096ca44c3b723594f4e1fc82bf27a5521e1fc83f118bd))) (q (q (ReplayFast.packedGroup 6 0x1de476755198ee24ccaa8bd2c30a4e3d32a8ac8390319544e2f885f30cbe1974a88ce7526ba3bfaa87c5f10be639ec9ae8f369f134b0c7bd95030a463e22a81c7e32a06539aa86c65124853cee2948f7a9cfb17c42f9865f0cba39f49ae8f3aaa1717b42f8819f0b09542635d86eaaa0f494434052c9926623f27c6c0550cc211727bfce2b08593c8e2f885ef0a2e4c5c00e86312591397e122852f8fea17e47fd878081c314bc791853f0a52038472f452faa0a3dfc29787e30a5a148c72f95031f1954162f885ef0a2e4c5c00b862b2485493e2f885f3249d540e0d0878b266536e616f8db8a9ff18d428e54f78bde17cca7ac0b90d8a121aa79c01b01ad14be2978f8d29cf17b42f885848a5f158c3f194e70f12397c29780e1a5863dfa06fc0df01c217eaa76c9330f0114be2f685f10bde161c2978f8ca9cf14dc7c654dd8be217bc92a54d986f20dec19f82830c75532e3c5858aa8d71b9c3e354598dce1caa9cbc5f10bde16dc6c3534b89f61cba97ac1b71291497e02889469c23497c2998e10a58717c42f792a0a4bf497c3f192c30f164c72961c53f1bc217c42f7814f0a2e14a470552a18272145a92fc35d0a7e378292ac4492589385e3428e1700ed493e02e8466a4971774a474f9b89ee4bd27b7c257077246b27b5c40926192eeea358bba9eb70e8c1bd4f57a81e1a127a2c2a3254d2b6610c939695ab2b5456c4f41877e0b4279ec05504ed3cbe34f86a10df64b1a795c7870d4139fe9618e7e9e2f040c0644f098142030a097c441025e02742fd41c3838616ca780c58d0ec6161276bc0a11dad3bee32e805308b93b5e356847490e719744394ec986da0a32761c7a10f913a9e32e868690b7216c3ff4ea5816e02e41f04e9b8ede5162749c0a10d5a492c23a486f84ee0cb442ec86f10b9396e2ce93209c7f06a415c81aa99cb33947464e2b901e2252711d4e111fd387ea6a8e8c9c37003c19c4e17862a09da703c6a11c030ebc2c64dfd8d5e1b626fcc89d1271347668e8d210b762eba6f5c33910f621326eec2ed171933961768814973b1084211841f19ca33ac1fb8b9c9b930d5c688834f1b9238ac2968ec89b930d4c1ab8d111b92377471894d51b8a388a6e4c52d1b9137562118425186537267038ee929aa371474d4bad8f161dec5d64dc5902a109420f82d51b8901ce028817f00e537161768429186d37062948ec89b731abc45b4db580420d2a439c05310e536b632e8da98e2a1a12441c65d11052b4e03b93070d09220e38e868490e712f422e48238202030a40ad4ff1106205456988231c2e53cc0158dd49047220ca79881515a621cc44194d9104600b40158ddd1bf20d7432e8deb054a3a9448692b329ba1abc3568dc89047220c40a8ad31c0236a40188dad29b2370422588730d9253fc3f48231043e046c3958e3f0e2e3cac48692b329ba1ab44114ad3902a53fc6dc8ad3005e00d46ea8dad29fe36d44414ad39b7221cc36494ff110653643f48231043e2b4c6e28499092a123c3068f0909aa1ca409194a895a753fc118821f1e3e12840918ad29b8b36e443986c929fe220ca6c87e90462087c6e28e1f1df637f46e04dc58d9253fc3f48231043e3c046e28dfd89421ca470d81231bfa396a70fc8730d5a19746dc88151bb2386c25084a51b763c5c31f82a30e2e1a1448692b30f6a1b4270dc231043e3c2432a81231bfa4ab26ecc4bd249e497c92a4db9a9e6220a439c815110653cc4398db91bb23806700802f005637ca700cdbb006636a26ecc88329e653fca6c87e9093e124c950872f1bb237549a58da89bb353fc44194d9005638026dcce1b00563762439c00329fe220ca6c8873094212542568f6f1eb63e6c7a084bd24aa22c445d84750d6653dc7534873910653cca7f8873005e00d46ea8dad1b6b0d746dc4873910653fca6c87e904623bec78f8f250936129c26b8f011e1212f4397871d1aa12056a7f888329b221cc7618291102a3a4ca7982a71b6a36ec77d8f1f29963af448788171c3d36d644194f329fe1fa4118821f094212b43948f6f02463e6c6ec871d021236d2749c6c9102a3b0c43994ff11061fa4118821f0e5653cc6fe812329ee128478f8e8d0e2e0b6463e4dfd8fd253fc364872b110653cc56987171bfa36d435786ad29da128424a8f4502123712569d4ff1e3e2b4c24a8f569bfb220ca7987e929fe1b24395829129b218fc38b8db51bfa1b5448a9251299612847958f2f021237026fec425083e3796183831d198936d6212841f157a2a641828a8895a71fa444194d9046211bc26b94ff0d921cac78f8f3d1baa12847b5871b097a042456948159d860a4443994ff110653643f48231043e36d4a79811b0e56205478f8f3d1baa3e6c70b805302020b94544871b1ed612247ab80a1018620844028076902b1fa4a7f88830e5608c410f94f302360a9c14888151d261abc3568dc90e2e208a6e4cde529ca37f2411c88329e60b945448101020a36ec6e484891b8920563f494ff0e5608c410f811b110653642128f251e82376476b8e1b0cba014c0808077102a2064411891129ce1c747b784891eb6028406183091529539e211841f0d122af41c28aa89d273a4ca6ec63f11061c5c36a82d905ca53dc6f254db8e2e4aa617286d49e571974752c63f254d3a4e44194f30522536448d8915104e) (ReplayFast.packedGroup 6 0x382c022852929a237da16dc6ad10a109963bd8c2c800f1f7400387c704ca001c16d85910f6a1ee477c45919f321edc1af8ef685b7099400387e70e5603843f1835d0f1608848d682db0e2e3b643bd8ca1063e352216dc2db0bda17bc6cb85b71b390b6e7cc8ed30e2e1dec6cf42659cb2001c73287b50fba1f1c0048de104ca0b6c2dd859101aa399407087e7046608843958717193e2ba418e83070632351c6708c2f235a0a9c17f45919cca03843f3872b0e2e2f5216dce6501c21f9c2f7872b0e2e365a132ce6501c21f9c2f6872b0e2e3672003c009000e09946f084a71c950996132835f01c21f7411082290fc61f2c16d84a706ae0d747738ec707be10c43c587b90ef6349465083e71a910b6e7088df7093e3812132ce15094e3da2003c4d90012001c6f0849b26e2391c14882db04ca03843ee822104521f8c1a9834f040638d41f08e2d08622eb2132c0e10c8238943598265087e3964a8e87dd0452389c1f1873910a649442c88e3506b23b8471645918fba17b411082290bde0f943dc83c104061f2c68e42dba6e2010432985910d7602bc16887e708120b6a2c8c0af287e1aec3ee82210452080c3e5809727961baa003c4d90ca61f9c3ee835f000e1aec3e582db8e5e1baa003c00712420b6c1af82290fba0f8407087e306ae0d743c587cb095a379c6f88de90b2237b216dc4ad1c29001e1af80e10876190c70882db0936001c00283570a723d547518e7d1dee3ae43598739078237aa490c35f04521f741f080e10fc63a4478d8edf06ae0d743c587cb1d623b042c8c7b907821dec69242db81c2507c70888a326e249441ae82910a7239f4769877b25f5002607085ef0be60024a7b8591092e1ae42468493090e026456b892105b63a8c748835f283e3a2c45581dd1052536c0634921817a03843f382330bda088411485ef00663c6c78681210e5e0d7c082871d15ba2b8410285bb14bd0b6e2f785f30d72121c04c8493091a125c07082db1ed23c341af941f1dce22ac4148e4285b7124c246849701c20b6c490941e85b702f411082291e360d7c76f820505b6077408280bd046608840908a509c870b6c6e5c1dd018d2b5e7128e4b1c7a190c019844d124322ac41482d7020a53a22c8c00901c2164456b892129ee389431f84911c7a00cc721492195ae0024a7b8e250b22396429c8db91c7a246c32a8489089e209c72589211b612b5e07085910012497c56b92c329ee372c73f87371e9a3a7273fd2c30e6e3c426e5d2c30c7e53dc6e58e912a263c4413282df0d5e110473f848b1e19372ea7b8dcb1e9b00cc31f8e43889a1abc16f809f0066390a79dd40f25f5372e96185291d392b5e92f94f715ae3a8c74892c30a4a3a7256bd25f01c24b0c56b85391e752b5e35782df04ca18fc78895131e3611043da87371025288635782650c7e10ec22688a1114a214495986790da921be176886e8b23002473292c31f06164424885271f3116467328f29258614262948f82801316442848221144200cc00484a925f22b5a004c0e1005600cc01492c31f1200247a68f111b96493c24e8f331bb23d82004cf930c7e00cc00480071e0a544c35682e5252e244c39b88509f2700a4a684f89a9a23ca2510c509258628847c48f832a06148c7c94ef986be3be27c4c50925863e243ee82290fc601141af865304de0d5c1ef87472502536e17082d71d154a063f382330d760b34940827f05fd4be61af82e11dbd3e262c88509095208847c48ad786be10dc56b4f8d82620ce27c4d2c30a5214cca818f769e9312f47c64ad786be3b7c07087e306ba1e2c76084290ef631c2510c7e70d921cac07085910a124b0c1728a211e9a1c5c56b849d0a523c1256bc0bd046617c411085ef1e9204840828ad69443038431f92c31f12288492fc04729a1288635680a1087e1f9c364872b01c218fc2f8844d1e22544c39b8717252e244c934885108ee140c5104f898d5a0284721c5ed0bde22ac45288292566031c36c81d10f5e17826d0c65f00a20a7413b4ad795ba140c56b4d5186be1f22462c6bb05a114262c88e470a12231472584bd1c9602f407087e7046608842f992f8918b231471e803301c2190c22688a52566128c73286ad29b5231624e80e10fce17cc72584bd09523994420c7290e2a3542284ce470b22038472188c5108238f428484a91cc914262f985f126ba38849278db100a20a740158f231c9e098c050843f2a3a18fc3568509121236a424e8e4a8a1317ec28488509083164472388c50be617c4721935d1c42098c21f80e12a3a190c019844d1152368473286ad10821ccc98b85051c9d36863218033089a228c928951d0be617c49ae8e21052e1a1c3b887791caa128c927931d1c9636c40bc810324bd231607085f30be2390c9ae8e212a3a36842f1924f1b623e244628e3c9f1312747c448c58c82014414e802b0142113445088ab11464914934881924a209e413b847708e601dc34386850eaa038c37886b102061ddc46284c48b23164472c9517aa2e14e471e551d8be217cc32f865d1c4254669ae8e42aa2f54142938e4e9f1302f411982210bde392c7c48e43249e547c6d84f898bde17cc25e8d4c8b233e24a8b95192a064b0c3f187890a6217bc7bb85911ac554667c492c32a325472a8fc11d02062b12a8ec0e10ef2149c7bb551b8ef6)) (q (ReplayFast.packedGroup 6 0x14445088ab1146491440c92511c2d253631e91e30caa0a9c15991c9226a3fd432f8923281e3d12046c08d129a3a9675282e305c24222752d06505ca478a4a6c94d0fb63a9414b9149226a1c5c3e491609d4b18a43ed8655096a1f248be834f0fb63a941ee83df059e073438386bc929b18a4313894d272a3f76179828b00360b3a4a6c6290fb60d3c51087c9129928863ed83dd07be0bcc05a82ce929b18a47ee917d129a45c451082f3059945c621b93611fc60c9c12d8a5114f60fc45464a2194421c5c64f8c5f07d631ba510d19122e20f045108c5e929b0a8c3138ff5274e0bcc4a6517d97c62f9c5ed937b0e2e4d848f183eb17b902361b6808d272e0efc9e593d705c644d414b917ca7af1954904835d0a7e443a8bec63d226a478c131865f0e2e0d741a789b3185e43948be86cd02521ce46f553cb86da4e5c9e587db26ba2f8c5f38b650e2e478c1fb8bdd069e10dc10c83dea72f18a47329395272e4f2e14b9149226a4e8e38b91618f6e327a1b6c7db0f91023631486270fb60234144828b06da006c167939507ba4e5c61c8ec9861e31f2046c6270fb61f9c17982f7011a0f741f0944506da3b2410c80ad1b16004c09180d6811b01047ee82f3272a4e5c15187db0fce02344a68fe30e2e45c480a8a21072a362a7f1cb85290e327a510c717064a53348c8494d85464e543ed87e722fa478c8b08ff50caa0d7438b8d8b23920e6c8728c9d006a1ce4510408d9fba0bcc9ca82f70c5a1fa43f380d5019e4e8c4a6808c9fbb18ac313836d1d9200741a5408d811a3f8c7ee408d8fd21f9c02d808d004e068c0b2813d037a05127f1d0151fc61c5c1e08c5ea7471f6c3f38ff500b602341cc8d8aa72f4d749bd5395a72a0b8c16a9170a72b478c16c9160a6f72d945f18be717b61c5c1f891e2a6bb035499c9361182a29ac1908bdc90cb10fc43252d9848a4b621a3c639068d253e323894e9c4f16dc7134073853201ca6d4c63f1b514c7e019844c9e2f00ac78b4f458c7e3d1298bc5b928ad130e26e84c2a5f708fca4152f989f64e8a106c56b0419362ea58931e96b308fc6c54b5596aa2d62716c5bb1c59235e2b588d69b5b18fc6d652f58b864e5a978c64724ed493631f924c9bc7103c6f152c5883a538294bc2dd25e14a0612b9446a4bf16fc9bd49418bca25023cec7f50f393b1e0b88ec69eb705a47ad43cb87e20f2a841c23f27ad3cce2e99394913f1ff444f4e8180763cca73ec4eb1cf9347668e8e80a0230ea420a4f99843208940904f938c86248a7c4c76f286d3e0e33186650fd50da63aa83689ed3193c15d45d18ba250227aac0af015649ca3bac8950eea215a7a6cd5f158a13746a64f33856e4aea77cc7e10fb61d1c9974ef78446086c1004511803a05bc28846bd8d7a121a770c2b901293b6633584689da7018411a4ec785020dea762cec5021204147d44ec5a02204048414eb986420ca46324ea38a7214fc88e4e9d85660252745c65f04ed39fe121818a9b1716ec2fc497f92fe18ea5b0c5e50bd2362a5accb5916c22d642b48d8a8dff1bfc31d4e7d8b9a11ec73cc60d043208742d887db24d539de06e84df0dde1312736c25f0c15399605782d09c9f1f6c3e348d984aa2364a4a8e4b8bde509a723c25d09fa0482068c3df04460dd2065c24d2782022c06880cb247a069a721c74d193138d627d872c9c5b06dc7104e278aca24ec9fd85349c4b08fc0f04e21847e078a70ac23d27bd384639c833691af1fd412288d72901382e3fa94689c0b0aa40484d1d8cee34740034ded87661e2a692c2b301253476a6986770a5a349429f85ed0be217bc73a8f11054e14dc28b93171e2a00743188d1c9a4b051c11785f10fc617bc29f8e751e2214dc22492c50a2e4c5c78a8379003a18c46928dec9a9317b42f88d489be307fc3e485e09bdb17b42f887e3166a532a6f4c677000e534c29f8de09bcf0ecc2c24de18be217cca884d9f83f2506a6cbc03b04dd3496154828c95bb0494133885106721a9c7a04a318732024a3bfc677000e197432f86571462543c56e8e770efe365c2968d249b2f0a9c2f685f10bde145c00e8d1d851a0e641cd8586975b229495986d0946319dc29b80068eff19dc003822f04422eb40a381ab0cba197ca878a3103061f8c33b878f0efe2d3a5d6c5ed0be22eb468e81471a932cd42c24d258be217cc73c935d1e65347633b8006975b3474a6e865d249e3ccc5d6852d2a392eb60cf8bac9a3b3474a73822f0fc60de432e865f0cae2cd49278e7705524c6268ec6770883051c2204bad8cee17b42f887e329952b762f885f308c928c62f885f31d8a4d747364a17855a4c62490d2451021214e05782ce8e27170c6bd45919c2237da284d4170d09001e220850901c21904a8e8591000e1f9c24c84af094a391c73287291c9610fc35687151242214c3899506924317c42f98263142e388425e95188e272154959874d0da114262f885ef0e6e1ce472792551c4d11062c88007095e001c2c8835d258611042848591000e12941ae87e70e5207ec3f1878b26661f8c3c580070b6a0024070951b0bda17bc6b68bc31ad2358c389871525e911063f384a50e5212ac24c80e112424b0c3f18f292a263b047888f051e1a1c5422086ad0f161dec39b8a3110a22b5e4848680924318fc32184ab1e5116460048de12586) (q (ReplayFast.packedGroup 6 0x9ac60a4a7585c60b9483584330e360c7c19086cf14ea478456081151ed11b2e046826504da1b2a7adc17504f60dea57ec27b1eb51b2e21987db0fc2193c3e4878b0d9631bc64f8c9d0f6e193c8cf838f04d62f8a365cafd0f6e10cc3658afd84d64582365c64f0e36195431586cb15fa09ac8ba4afda3c21ed48f784a520d6122c8ed80a123a200cc57e8f09103e49a423b858f0a524c848f3535d8eaa1e02992c75529d903263e48c80818b032400180c4a2a700bc8a9529180ba4c0a932c31d0632305253ac31f06421b3c18d8a7525a230628b0cbe722c20c949688c72a3e313746435191a2ea29f41928a64a2fb31941928bdea2eb0c9c1948bdca2a701dc95f892284db1f6c3e4826b04d93f8e075874b849e035408d426d8c9e19541ae826d05c62bf2136c35d0c9e19543ed826d22a62bf43a58325193e3f8c1fb93dea2e307041ef426d8fb610dc10c826d0e964f5c8b8426d8c9e19548e8835d04d945865f383271519454e327865518e61edc57ed1d104db14fc8754265811a0994136864f04d6470c21484330fb61f2457e82e105aa424c8bb8fcd22a60a4c9ae917495fb470c21487e10f1631cc3a68c70946303ac17c426d811a09b2483c8f50e3f241c38f426d8c9e0d74890853f248d099632791f2811b09b40468fdd0caa09ac33b87e10f161c5c51882a104c928c616c82e305ca1c5c314863d2326414c8ab80af1f9a0b3c89482eb052e0bda4a6ca890eeb0c4461f426d8eea0234135916105aa1f6c3e4843304da45f415091911f9a4572136c6550cee1f843c587db0f9210cc31687e90fce0c7c1908309063625345188a6b17da305c0e09445049e03ac17983df058a08d409d826d0676009c91e805915fa44c48d589b31fe1458633b87e10f1610cc8d0877b054209ac85ccc2d063e305a3bac08d04d619dc3f0878b0fb61f2421990b922c21dd45ef9191852e0a8489847758cee1f843c590b90fb61f243168fcd07c207240e2877505420a8c7f8803b27f145867f191370cfe0c94638513797ba2f9c1f58bdaa17346843bd82a117c9362e00d808e980f0864112811a936700bc490c0511b42248403b49b1849e07fa4a6c31f14624d8460c83ef180d1d2e3ed8be70e962f6c9eb877597ce1d2c5ed8219038210dc8f8474b87d60fc45ee936116c90236135808c8d9b1c7463e42f78cbe1b32046c08d05ee2532366c6851212243c92288a924ca113217bc71d0fb61f24a6187db0f920d7432a82f705b2362c36682970ee91b3638e89b3136230bc366835d0caa18f43ba865f0d0a24243a588509c97049419c4d8b86ba19547e690ad0a7e457a17bc35d0caa1c745f1829705460bdc3bad09b0a7e44ca17bc7db0f92327c32a84d90c4e1f9c376913718be10643cb8e4b097216d485c8d8b274e1c1c17b8c870bd60dfc1ca8399073631bc58c9325193a090c3f881211252097444d87752522325a85cc4d9023e3e940828a889c9744dc62f835d0caa0dfc31686270fd21f6c3f380bd00824dec02d8d8b274e0dbc1ca839905ee31bc58c93250486033406a81131252009c5c28e4b1136324442485c11c29253638e84d90c521f6c32a835d0f9225348b082d5069e42e48c88e65272b41b425a51918fb60f7c10c81c1086e45f418b8d4707f22ed28becc2f07ea305285cd0b90a7e45ba8b0c7db0f920d7432a8be31fc60a5c89b9394a2a31ce40948338a26f18a48b0494d86ba19548be408d811a09ac4a6513580663d5e7ab844c9fbf197c89a4fdd8e2e31f2510c65f0d0925364a68a210caa0d747ee82e305c241f429f90389fbb0d7432a917d05ca418429f90289f9b18a43138fdc94630c7c1909175086e096c53a83f9149d28863ed84a50f9a19dc314804106ba3f3417182d5226e0c6c18c8297054628848a8901f0f72503a510c34f146228847328fdea26f0b54171935d226e025ca42917507e60c7c5b7517598320fe45b45137a2ea42e43dc81db16e53f363ed84a50f9a128431491910e2e0b6499c8319052e0a8c9cb91371f9a1ed4a07c11515d14e5e1a78a31144239947ed53398e2e30724a6c94d272e4ce29fdc6ad129d4e8e48d88a9263d4e5e3ed86550f922f7c14b93a3272d4f7e5c281c127af0d3c1ef539786ba4e568a2853f214d4ce64a6865526720a5c899835d0a7e426a99ccbe30e2e46424a6d395129a18a43ed865506ba28c43e4933905464e5c38b91611fc54e5e806853f1f8d4ce65f18be7272e2d949b08bdd06264ce45eb80eb2797093c08d539787e245845ed53958caa0d748c8871717c60a8c518937b9fe614fc7db4a318fb61f9c02d803b1462362a8c8c35d22f93a960948e10929b1f6c25284a10f9a25348c88ea50cee1f6c020834f07ba0f7c05782190382035c21b811523e20a8c9d1901ea3e32f9c5b283f717b946461ae917d0e2e2f8c64f82970f6a44da8bed1d30a7e43b24a6c7db094a1f342508629129a3a948b0c34f14413a967f18ea522e20c946324ea5a6ba2f9c5ed83f116c925363ed87cd129a1c5c5f18c9f05463a928a4c32318dd3a963ed87e71d4a362c08a839926493a963da8ff8929b474c29c91f0811b18a4046894d22c20b8c9ca8ea522920bcc4295161929a0db415393a322913f8e64f8c5f1fc60fac9b08c6ea2930a4431e91490cbe19541599209202a44d60178f931c2f) (ReplayFast.packedGroup 6 0x4df69be8e7eab072d346b68cfb1ace2f04a3283f310fa225444f52e7a6424b9aac0c24527c955fe3fc85feaa63173c2d853e5a8ca15dc9f255239bca1b2c54487758eea31ba7eed5312a463f74637830b187d55f6a9c957ba82e31f2abccb0d160e0c4c58c5577969a55d618f8b3eaae755cc184831f164555ce5a18305165555c6a418234a78f4c1c9e3556f9a5a0e0c67d556d826605da91fc0d3247d0f561ea8234aad71d541c587809a4f0c7c26d95450e0e349a483c7f9120e17faaadc5ff11e623bc43f88c1098a556c6445569827e08d2944c75502be4a22ab3c4db28a155968208f3d20dd558e0e681c50a3555861d48c64aabf04240c6555d82ea0deaaadd4651895556600e808eaaaf319c1948a80aaab0ea442c5553aa4a554a79ec6611e79554e75c8c7caaa3311c1948a78aa9f0eb4a075507aa0e540aaa6c23d07ee24a2aa5d17d18f955264728896aa6704f428d5531aa463f745f1542184ba13e4090484b836e212ca10420ba78a327a0f2c1e50416079aa89c1b52679511610881e0a77310349b0537b8b6a12da8e1c1b50f2e54428c8c4dd22931e5c2e39340a25f1dc4351503daa662f7a42ed26510ba2f8c544830d187d3f7e49e919117c645245444fcd8b6617826c7cd9b16c615b46c74e8b9a5e0c7c6b6485f8cc2015442f8276811b09ac0464a75863e0c8455f4265838a48ca046c08d14ea0994a89953499bf491474540d18fee4ee2046ca7504ca02348e1826b01a1300666f830715cd034632780d12a6129a6539832118590346a07926505d646b412b821b10b218f43f086550f1629a4a228fcd11f2552426c80d1180229c45708ae714922aa4897945098030c649bd8b03184e30b460082e528a240f482e8fdf20a9034619080d105ca1c5c82e55498fc2503c8d6821b04ae1e2c534944508024e52534ca692a920c645818c2d0716551c600554994e22b9c1c98a4894d30c8418d8a7314720e2c534954786a60de2a98c26b2a695116a22905f05ae4572a22c2e505b241128e1ca7504ca02348e1826b0fc2189c8d6940f04a2499410d804101ae51141a9801b06f20a328e1c26b2a8d37966f2831f06420c245494fefa46246d438b91b29f9744bc7f782971f9544be1518295225d03468e18ff1235603444d99130a17342e418b831b1a894ee612193b8aa5b33841838ae8aa4b54c4a924bd7815a2f5a932d52d06420c2418d8a66927b499449e831f064229aaaa3d53504c954e6a9c9545863e0c2465e55438ba61f1aaa0cd6d169a359c2bb8d6f1a5a359c5e085c7134d548ea91831f06120c6c5f64c1daa7e30741818cccaa7f0c2418d8beeaa7b5214a9ad5352a770c7c18d8c10aa7333341828d2caa47548c60a830517e954de033828aaa6b307418b8d2ca57f4afc03e5533864229b2a23c0ef288d498e32f8da124c61a12a55c7f7048652aa6fcc42d1bf21e02a98c321063e2ae2284c65f0a1154be35e84b0a9070894a4182f8aa5b54b45388303153154b6183831917e954ae5248307165554a656483071999549e60e831915915496564831d1a5951862b994609bcb379455e83051531548e18b830319894996932893d14e124860168920aa43204403b551d8e2e4822a8cd51d2a31382e2bb8e0aa84f1f6ca13551f9d4643eaa8ec71d0e364482a8cd10f0e2e4432a89d1ad281e095c04a55118eaa057c95b5279a4f208d202cc05b00b20df2a87c7f5048a15dc2ff54f3802653caa83c5770ade322aa81cb1b193215b46464bd783de035a42ecbd7061e0c9c53b432b84ee21741954bd794ca0c545eb53e784964f9aa76c4c900ce11a275cceb914fd362e00a8d8aa9cf2f7c1938a7ea9c315f4a1a54db80ce4c0aa68cc7f07223192a55d465295610b2a66ceb9161e022c53f54cb870a2c22a43c4f924e922ce12e935e90bf217c4598806a9070f4405a93c2a83f0f4416853df85462f7a132d3df04ca507c04652478486491aa0fc64f0caa1f84135835906be2f8c3c58c9d283e520a9efc265011a29d49ef91ad04ae086ca07864f0fc21e2c32a826b06be0d4ca1983792906515c51d832715f1515e1c5839317b14f7e53a8265011a193c3f0878b0caa09ac1af835327be520ca4394cb2762515c1c4838517b9532e57c83251619521e1c8839317b9520e8d494698a7e436aa2bcc47064a2f628b0d16114fd511e05782f8a88b08740fb809705f150de9b585fea86750cc5454fdd9fba0c4c1928bd69fbb2f741878c3684cb3f7413254278bb21f1a923c57727cd09960468265248d507e1c7839318de4ae458c52478c9e491c1af853f22410996046826514ea09ac32a8be305420d7c8d5853f21b94fe6115811a934f4d4c4d3889ea7cf1ff49f3889ea60f4c1c03b42658c9e1f8453a878b04ca503c9fc541798ca0c4c61c53f984d64fe2a07c25b23594fe69ef867f17bd4f7e638832517c90996327826b04c94e5e0299152a6f73fc4080905ea3b731c48bac329151509963f0878b04c9458e3cc92daa2c30c5461c513989de048a80fc02101ad29d61ac808c8d971b2c18a831314f91b2e61b832914ed09b609e851c84cb2f7c193867f15150346151901e811b0234132826d0d960b6417182e5086618a43ed87e10c9e1f243c5919f20d6458c73280af059e0bcc89c829314ea458413590b9070a300419d80d0a2c3))))) (q (q (q (ReplayFast.packedGroup 6 0x562c34d8c7f2b025144138806b05752486a7594c68983476caa8838b09811cd62a18b13048a1fe40b1917d05221c1c17586ed06fe130407c8c492b1631fc0af958128a21d542bb933b286e0144479802d126601dc3c08cdf10211ac60af959d2b0219f6490935c898309143fc85e523b6555caa887552ace15dc26d841b02be55fcac0943711e623bc131885f00a200b449988c110ae39dc260807726ba1cd43588959102219f433c8850962709143fc816322fa1f8413d94d12b1631fc589960118ed2c4e1cb955c96230cfc19d92f300464f0a2a6c4490e8a18ea229c3b5086646b410d821d28e216342af41638e0e583c7ad816318f645f41da87f9161e114c22ac56d18ed114e8be88f90bca522411b85ff11de31241db84330dda103c2008c771902316c3ae94ac82c7058c63d432b8f2e06d495b41639eb61c1c8be960f11f20ed4213829105d61bb42f287f902c6323458d8c892a0631540b0824508361d742ff88f311de236c43f88570a961534280845508a62c44545832b281e0dfca464b118bca1f6c37680dd0986203c2378597036616cc6494163a90a058a2c9d507048a514c9e49437005a01dc026805300a2556a0b1c7f91eb61c1c8be960f11f20ed42c985e50fb61bb45888b0914762c4c20d81630eaa092406e856b0bfe130c47988ef08de236c42b880f0a96165c0d985010b662c522c9c7f91eb61c1c8be960f11f20ed4a8382450bfe23cc4999423086646b410c9617048a17fc47b85e50fb61bb46258c4d14f2235c3a984c30a0211bc2d98c4f0b2623fc20c84011889508e1d4917c91f30e74a11827b11f13d6e383917d2c1e0ed43808705011a1f847ad9561291652241db823704360874128843328e231ec3fc9614a8e311a400d827d28e158562f2855f0ac2158c22485ff18ea2c3c6248a7f16fa23bc31d841b02be0374286880f036e31e2ab0cc7f0e0e5584b07cc7b09b631d2ab0cc7b2c1e1f848be8f5b076a109c3838b0f2ac215dc3f982450bfe23cc4778933118258541d4961787165036ac09451281a4d72b0aca791cee312ab07d60f18f5584e1d49611881e10cab07c54305d645f4148885f0fe61f847ad83b5161e56046245561aac2503ab06c9cf0c75582e4e5863a9eb70e747ad5609867e0de2b03c38526b958162e6860c806f00dc04955fb8eba058c3ed87e111b621fcafd5603867e4ec2afcc2450aee4cec0c688f2a6d715cc122814926d62fea8bec6fd18fa57e48be56018ae6058446b852d286d57fe3cc81b90b3157e6a4295f8990709143fc871d09b632244a18c82abfb49042af55fb8a9650ac28083350e8d2c5e2ba8571162d57e637e94e718f9256e4ad863aabef100421955f1abe20c14af655e1abc22f82afaca8b06223102ae3d5c7150d57beaeb8307198537b63f08decab7f57bc61c408d811a2fdcadf55f38dfa57b2af8d5ed060e2ae2af7c31114fd219642982cf01664ed2177c86505dd57b665e831d152957ae2ef8b7497ef1b9427d864f0e6129ce539831906062a6a539cbf7060e29caaded5bd17c156deadb8b64a3872114716416f8abe05bc2ac4c2981660b3a611c4fb0e6130666118c29060a0c0c60c4c2999920c5c5fc4c2398862f9c1858c72982716cc111856098170fd49f34bff97fe0c0c6094bff99860c5c5f94b6d883a308c61485eb0fda4ee41ca840116da2ffc8e18c0aa66f4cdc3de52478722491a57fcaff062e0c0c5914aff95f60c1457f4c13860a304a60bcc17062e0c0c6634c1797ee0c1460b55e9abd20c5c1818cbcabd32fbc1828c10abcf057c1ca8c54abcb0b3c059811aabc72f94638830b1881578661e830b18d9577e5ef8c65061630e29b6d3a726d957763cb818d11f9470e07182392385576e0da9510abb306d40af8950abaf2aecaeac305152d574e51e8305148157462eb93989877319c1888c3aab9f310c1888c72ab9b2c1c1888b0cab8f31b41888c3cab7f09acadf533b8aee1fd42ff453598c217140da933b0a695406a8095c72b9a0c5c1818a92ab9b29f41858a76ab8f54045328a67060a29aaa80d50106320c8c1868c36ab7f023437e95bf2b8e5722ae5c85906b24b5aae4ca95060629b2ae3c08d2b7e1bf418395c586322fbaae1c17506f9570627b825f273556fe5ef8a7f011a1bf41868c38ab7b2a1c1868c3cab7728ec1868b06ab732f94545830d188156de528830d16e956aead58c26ab6b0eac95c55b382c6152aad8d44727854b9e2d892e6a3232aa46808d0719ce46445d0418d82be20f4499818d05464d72490c921286d50ce2709432ab5f300464e55a9ab52325aad6c3a10f1556ae5708319192d50ce26d8a8094d350cc18d8a68a5374a6c2fc4c2d985a0c6457350878ef6421aad4cae1060e3362ad3ca5f060e2e5aa73d4e72a7f0c6c81e430faa7e2f7c1878c38ab4b1f841db878aab470c241908a9aab430c241908a8ea2c34584acfc30906422a52acec15f0fe65144a2a871d107e24dc9ae47d788361d743eb948cab370c84563559995960c8463f5391849e4e42acbca49063a2d0aacac5cd0c0d34161c883831a09564e2e383f7134d5646122890682df05bc28d558fa84212bc497558d98f6562e26d94170e0e31d2ac4c33b1ed5561e0af83688fff20143ff537f847e0fb49bf53818ffa4e0444f55858fea5602046c6530119) (ReplayFast.packedGroup 6 0x3fee2da8de38dce393a61dd32f17f626224eac3910fc203243fa8c771fba2e141cb914126d6317c0ae94ac92eb15dc3fa87db0fc231bc4df8b7b265e0cfc3a3850112ea2fec1bf88f32546236ca408c6892eb2dec3ed81490b8a3d6c46bc3e512e905c61bc837702e20a2a41fc74d190114d629a83dd03920b3a2cac0a52892165458e874d16351656052883f0b2a51246504595907e165462a815f19320294a07837f0fde4dac9dc8b86907f029441f94490e9a326a460c22b0245217e85982ed213d20fe052940f06fe16549dc94490fea1d34a388b888b2f26ec997418d8b8e063447985f88b2b320c05244c584560482261c9d50c750f1e27d811e814b029453f418f848a4cec7fd8de2814b03240c781bb078e0294ae382452a020a4463b808d0dda1dd437d8c3b01ba137499d88f311de24cc46084c50986248442f8de30622311a261c0c9078e571c1228c770eea1bec61d84dd267623bc3fa86ed0aee130c23780dd0bca02343ed87e10b2e0e4461b89bf083a4cbcb04815d044605d44078c6911ae14042ca883e8b2f1f8406483c72b8e091463b87750df630ec26e85770fea02342cb831127ce26e41f2932f2c120cfc0ae8361028e50da2cbc7e10fb626fc9979609067e05d463488d70a021d1a1e3d5cd147506eeafa8c70814b29fc064818f2b8e15dc3fa824506fe1794a80829118ee023437687750df630ec06e84dd09864cec47988ef107a21fc49988c1098a503442f841d062226fc623932f02be1d54a2895fb06d24d74a29818b101e215ca5c8129014a0f1c2cb88af0375217e122933b11e615dc3fa89b918664cbcac095fb10bd514ea298c46a81b03241cb95009c872dec1888b749bc715dc3fa940c9617582499749758dce1f224b9c4010a6a1bce10c84368a6b1bdc3ed83df07c20d0c1678023265d07962da946a831f4ee458b8c77031e46b4219823707ca079464e8a8b163632645c386fb0292322426e84010a6907960c7843303ca103c7218c9a83cb063c21983e5162e31dc3fa81e512e625d45768bfb0802103c58586f316390796219842703ca378ca63c74d171107963fa843307ca46b410d82370fc217140a48bfb267a3d6c47988f1042206d41c5883d108a06240f2810114f229eca56c33b06f1063e1d4818e962f2c5c58d857319315236a298c52a8e3315ca29c15f26d5063e1bf80c92b7256dcade87f5162e08fca2985c517f605240c7936b11e208440af884503be04041ca8a78a8a756ec57c54458dce1cc2a15c1ad2626508e0b58582a82f337c15d53d784aa1fa43ed87e7262a0a3c02f8167276a08d40d380bd0366051c0ef535f84ba313401f9420992718dc3844c77992631dca0780c9061f0ea418751db8d6a1baa8bec3e322c31afc4294f5b847217e447988f1107a211475cd445031539de3ed84130f91392e2f4925f0f2a36864728900918717241e583f1036a230a66fc6630d35324e0649416991b0c4c5ba4c83872a503a63bc0c922c11c0e19f92a28dff1c0c37f4c6b836a2072625c4f926c525de1a183de92930dfc1c8885918dd22ce3f088f68193032437e8c7c819303244bb8563116625224bbc9770192252412e8c4b26be16045874c4b8192252412e935f011a45f4064897718962522627c5db125d31363f487e70266056a625c57b162a31944e28c770ff64bcc9e2870718ea17ac12184170dda1f8464088f718920e0c3ae95fb113223f43d8842c988b434c86c8539093e43325bfc3b10f192c5612f9488962309ec588837692ef02348be80c912922c5412e80eb09f2508493e9275019a022c4bb8b139626162258ac1790dfa1c14046917d0192252434d825d01d624bc27c958f2842176c93e9275019a034c2c48b13004a26240ad81492a312c4e38387e125e61444919495983823daa4a4c0c922fa555475c493991321f2c1f2842c91ef0e5c13d88f68193032463d43bb875e0aea1d2c35927ad058e01f815a8193058c8be87e90fce1fe41d280c91d7203ac49c8b0f04aa4ed404583bb017a271406a80cd01a62df491e8235034e06cc0a385c5129124e60b1958c91ef0cfc1bb483f8b6631aa064c0c90e6715c463f40c982c656340b183a51d7203ac3fc85e522fa1f6c37687e118ca2c3c63f94cd082e092c9da8afd26c655fc62484a711de1d541c2885727ce1ec41f280c889831f841d8878a874b15cc1d241738aba15640b98468874b45f40b184c1074a1cd4046958d0e651cd6632838318911cce12287f90e021c143ed86ed0fc231240af9437028e31944e293e70c760f941d883610f160d0c33b8c5b2b220fac36480c88b2711242228558874b45f404687e104f60e941bb837b04562c42260c24502f21fe40b187071626248439a94532a0e130426c871d09b6320c63395571912312c03580eb26ba048c49b8939049e23dc41f889d16fe4d4c0c581db113d13060bc87352a0e2c4ca298163124209143fc85e522fa0a4438087050e0e0234376957f286e23cc477887f098231c46468c552c1a105c19493e70eba50ac399859310ae04a41e28e4b102113060bc87352a0e0914abf88f312662c4ca2987f902c624849e4917d05221c1c17586ed098203e42c98811248a2564ac08da126b9256612296011899130612287f91242580426047359626058c39a87f922fa1bf4382808d1892)) (q (ReplayFast.packedGroup 6 0x420c47a877b0e3d26ee11f85fd11e623c443f884506d6084471046b1848a4cec47989330aee1fe435849b9882642ca4dad36b042225224adc34322e1255e1a187469293052499e49399a022e848c88ce71a0e316416c926e91bf0e2c0c748d7954a295454f8aad09b61b3c8a4489b93fe0c7c519489592ae0c844da477594020c7c51a436794d230b21a6c4fb288903262b98b0e814b02941a680c901971a6426040c981960324a07836681930324aef83ad0149032e06480cb18710e8e19f81708377198c34f417582d20e8c9d88357034d032e53f830d17bd02960528c770192032c12c8175193a273c46f81bb2bc613f4045936304560ebc261c1a70417053c0ab949882eb029406580c9069a082c2b194a302ea165a105c34d0dee0294065825901921f6c46f836704165294a5184fd011621942be811f26c6089411580e901ce0ebc0d38147029e07ec0ab93c50b9a130c1af949907c226fc4c489bb137a271c4e4875507d22c12261c6f90dee02343f08c6b276251cc2618335067626fc4c489bd047a230a105c8df0415165eadf8c6486cf0324aef434d98ee31f20bac3ab10b1032e63f8775014a05d446f80c9011a032c4e595c718da578412a808b075e0d3446b8b82869b1f8437b86f92c1631ac62883850eaa0ebc3fb86fb190a17ac61e841d0fb61bb411e874d19360da462e83e9036a10b444c889b112a57ec9628857191605743cc81a7191e0d5c63440cb814a05d446f80c918ca0d341bf83850852165c0aa83671376319c0658c3a8b2f092c3fa80c90fc2165c31c8c6b16ee319c61d85c517f6095404588f1108a4f5c15d872504d24d8c1159499113f053c0d345978df21bdc064808d0fc2256c2cb89b904aa022c0b493b1034e4cbc19d81471312544c4de434d819202940ba88df18ca0d340aa889f0c7224e41d780cb0e9a25d44a44939819254043a689cc913f02940aa81750df21bdc064808d12b626e404583af28552276a1181ac86cf055412686f90dee032404687e102d20e6463581a712b6022c4dc434d811a032463284170fea17943f487db0fce1bb43f0889d0e9a227c1a683691b260c2c6f183af1272022c6318b7716f21d547fd9353134e23cc47783e510fe215c3e483c525264fc41b34c638116092c3f487db0fce1f842e28bfb134e23c41f288450f924f5c94982ba9273364c188893918c629ea6f1cb6518c62f6a6c9cb75186a318e2e283e9134d30ee619830b17b10d3637c86f7019202344ad89b9075e022c2cb87f518764cbc4798d9312660d324dcc63b13720c2c4d0489f8df21bdc2618b890b8a269c1f283e90a6a318a44ec08d0fc205a41cc8c6b06f230ec997833b11f6262477c889d07d2227a635c3992c0531a6286874698cf30cc1888a7898b3092426e85fe939b275460c41e583ca269a46fd5b501491dd62b88c7a82eb029463b80c9139a327464b95b51fba1dd45448175170a0ebc46bc155019505d604582552b6a31bc12585710fea1f845fd85c511e623c44998845075e05d462993d7069b502cb03417582d24ec40d3833b028e4d1c62f40a5961e31fc05281751f3631dc064834d0eea313c544487d8c6218d4384434d881a4b5a105cc65019256fa0bac8d7014a032404687db0fc2082c37d834d02ea0dfc1c894eb186e26fc5bd8c67265e107407182390bd60cfcb0492a30e8e05741118c690a023daca408c5918d6237a0bac34d014a235c9e2817486d3102429a41b3872e514a0bac20b0df603240468575127205240ba81b30fee256c6f185b506d20f941f4853514f60c4461a436984723ae421641b3847230dc6338c47083a038c2f5815f031620e443e880f06d206cc0da83351ed6316249cce4314a105d60649501072e1f842ba808d0fb608e40a492950fee256cb04833f02ba05d40b687471cfe145c41e85cf1271256e37c86f7019202344ad932f281b0c444dc52958fb61f844df932f2c120cfc0ae81750e8e062c634850125294df610d860c869b235c1a6839110771d34639434da98e0d3404680c911ae02941058239287a50342ba94a50b6a20ec1f2874d18e6315c3fb842d0292057c9be543d8df21bdc052808d0fc250f4a51874d0986514eb0481750b1150f6064940c869b531c3ed808d0192235c052820b0dee503412e8575294a13f42da943d28a60ef441d8415069a0f8c11281230572563c398483b82921be437b874d18e6130c62b853502be318c73f883b268d514e06483970e9a3062a06c74d1293573c54645358dee1f6c1a18534841731dc0648c6f0eea2e144a48a890aea082c494c14904860fdc2e489291d73226444d883d10923ae277cc9bd265d235eae580a5961e029463f459584361572052c595014a31dc064808d107e235c64b95e118da30f477c89d517053be637d8c8501c6090c1c884170df632142f58b1702923be4628815f031620e443e880f06d206cc0da83351ed6317277cc9cb265e1f841cb833f2c123be4951815d0a02322c0c59295a52a520246bc0a50b2a20fc46b89d5082631dc06489cd1fba42ce06a85df293a06fc0de9233180d275627d80d50bbe1b9c39884b92966047a4bac5df1bc5235e41f859512ea24844ea88d70fea31dca468b8493ab1fd4a298b7a92eb31dc046897511ae275284fd2ad04de00ec08f48d78fb6235c1c88577134e) (q (ReplayFast.packedGroup 6 0x37944b1932f06d22abc4b0897514ad25860da83ed129125464a88a9b063a331a4a8c307060a2afa49cc0d1014a24e4b098a729273063420792d69167572c0c6454dab8a2a520c6c3cb28920f2c052818d060e0c0c2a6961314dd15361e5818d081e10440528307060610cc2a683a9149d1536219837f0a99221e2f2916316b1114e1d48432879702940c6830301a21bb41e584530df6221ca0792d107522db461548878df602941838303083a023437687e115ca25b45688a6f0fda4cbc2f593b9075225cc52e91ad1566086c9e987972c12221c55387551201114e1e580a5031a0c0c18780d12b5251bc61343cb814a0634183830307964ee4229940f0cfb0ea43a68b7288a74ee452c43cb814a063418780d10796503c1bf81de879715dc3fa8245014a0c1c046845312e615341bf838b235a086c1e58aad153e171ca3d93d287971f84b048379265e0cd44b889610796171ca3d454d83be0292229c0a5060e2ba442e85c7075217e421988ef080222149e98ab4831f16ec0db8950831b0344052818d08225124207843306fe0ea422981df1165063618780d1011a1bb40c6940f06fe063c2a693b912e60e541d48b8b17362e545b38b8d08361d543f685e5048a15dcaee454d84b610dc2068b96831f0634a07837f01a202940ef874d19b9063618780d1014a02343f0818d06fe0e2c8d6821b04a2063c5c595a713162c2a0c7c43307ca46b410d8219046e0294046818f0a9a32a45478caf0fea15dc05f897313fe06d4651454d8dee0f943f487db0fce1f841bc837b262a1534b04932f088e25742d980bf13c2382c4f1418f87ca33646708a990fea15dc05f840113fe06d465b418d861e0344052867d031a24e40c793b91729063e37d93b914a62e2c2298b930752063a49cd3b9172d063633e80a5011a1bb411c89390df625cc0c68a9719ba334c6548cb50fda1e5c2f580dd0836576a0c6c2390bca1fd42bb818d075210cc1f289cf153a2a3c54885c70f2e106c3aa92db0bf1273e2bb87f5047202fc4e781b513fe32bc0c78cd693ff171c94d92fa939f328c659818f89ba063a0c6c5770fea08e44e78a67153a063454749cf86322fe45f88be917d6171c06e841b2bb124e611c8cd919c2217454c8cab0fea15dc2e3815f0bf20ea4479818f107a557a459ca9706322fca33ec7e1072a46b4219821b2a8d114e529831916cd077e3fa81de868b5514052432b85b24132187c70b01a20294a9c832b061e503a195d59f0149077e2bb82450b8a26d40a48bfb26d60b844788211108a077a068c0a5011a1bf4068832b068a114c5a18b5f063a0c5c5248b030dfa261449c4453868a0cac2294345868a19f49e288b29333006c07993c2868b0cac37e80a5011a22cc33e8345113624e485c4345811a1bf4052832b068a22cc33e89cf062e0e442ba89ff0dfa313c49c8999125228d24ffc391185e24a46278b6e939f1bf4696493984ba03ac27c9421019a49d4589927c91670d1406886fd1acd0d161a2867d278a029418f832b01a234aa358d4f10f010d16052831f065603441a2867d189e34aa33ec0a506561bf4a924345814a0c7c1958d2f011a0294068832b063e0d1433e80eb0dfa476c4598bb90292337c9af86b09167023405280d106560c7c1a2867d01d61bf48ed86cf19be4d7c2ba8bb102921724a8c911b0c02447a33ecd4106cf1d346a14345814a0c8418f832b14ea1d34560432ba90a0cac06886fd014a0d145af8a4910b20c641d48b0286571bf4068832b0cfa366c42c80a5290a0ea41b346b189f2546233ed485014a0c8419580d10dfa2b8caaa8a6886574ee4a42832b10b21bf433e80a50752549a195c67d01a21bf4a42832b2c2656aa195c6fd0e0e1bb4ad58bd11afa367457088f9047217ac3f680dd0752340c219841b0eaa057c200832b1a3d19f6a428345814a0c6c068834510b20ea481e4345ab360292068c0d10dfa2d341a280d108a755d40524345a90a1bf40688b4d01a202941908a4281a31bf40688d6d01a2029418f8d2f290a5664068c0a5011a114c35889391166273c14889ff0cfa1bf452a85770e0e33ec6968a0b02be4bcc1a2806b01a20fd41f98d6f13722eea1a2cd2d01d617d4091811f0e96086406980cd1776560c1a283f304e255047b593c28cfb1bf4175867c94ab0e2c1c88cf28cfb03e467d838b0cf922ce49c86b108a6023437e89cf14aa0dfc1c58391116633ca52ac9cf05221364358845301f21bf417589ff0cfb19f467d49ff939e023422983971165273e49c86fd139b54d405246b1811a029422989392a760c7c358837f071633b4459c0eb0fc22c42358c0a51272349c18f831b08a603e417588b30d6233b2459c08d014a24e44e688b32a75273618f89f525e524e6a4284538dfa0294229952491af010404b44538e0e1bf42fa84ff295215dc3fa82450e0a02943f088d7139a23e41d48453235a10cc2c5825107ca100420791b1071624e455449cd8dfa235ca9380a491af1c1c37e85f509fe52a42bb82450e0a02943f08321139a23e41d48453235a10cc2c5825107ca100420791b10716235a4e6d53f0149272e4e582e305aa45724e5d15705b246821a2c639068a0d0ca1880268cfb091499d88f3126615dc3fa815f27ca19f4a2849c7a2ca411a4dfc7db0f9212bc3e5495b880e256a38fc6cf0ff2) (ReplayFast.packedGroup 6 0x362251cc56b16ad19ae335846c9403478c38b91e093fb111c38f89fb81da13424fcc7f71bf127de074806893cf2ccc1c28b4293b3341459c49d58c8e4e5a4e7c0630689272e125823f048a2bc24ddcec728e526965a38567169d26362df8d3a92e719ac232497184364fe244dc6271135258e6a38bb507e2343a1a3cec7068d25862c995fc9183086c4604957968208e45d94949875e06ba44fc64b19bd226e3148708879322141e448898c8e454a38fc63319250d163f487db0fce0d121b3c0ad015608d20bac36702ea0344052871f0dfa56d449e48658fd21f9c17982f52ae120e6a7395268eeb0184234471f82ea03441b386f9ab6a54022a6c54d060e572233ec4f9023d0f2e35f82ce86cf05d41b380d1014a0c3ca9a43bb82360e8e0758fdc86cf05d40688189061f0eaca0741898dfa57a4052417581a2062405283b52a4a0344187808b290e1f8404680d1011609540c4830f19be05d41d7830305760a3c0748c4a868b4c54147430f81a20c3c04680a503120d1418f8367145619f21b3c08b01d64d8c38293b519be0eeca7684d9094e1f8457e83670cfa0e8c51a8a3313de0e1460543678ac650d46b6856b1ab50c3e0528189061e03421a2c0d1011609543f0817506ce03440c483b5011a0d1466189fb0cf90d16068836703120ed4052808d068a0f2c44d867d811603ac9da83af04aa337c15d80d3019a09f429a43cb87961fd4068808b06ce0d14075936309b24ed405e83af04aa06241da80a5011a1bb466f874b0576034c066827104fa14d44fe877513ce26341fc85c70e3e1d544dd4535a47a227c01343cb86ce0d1406880eb276a022c9b184a707471f6c25287c6868b03440c483b5198a03441da834486d30d4c1f1436781a2062405282eb061f0ed4a9c43038cc619b415d418981a2029418180d1031209643f0808b02ea034437e83b5014a0c3c6978305199d0c3e3ed87e90fce1f840c484fd01a2022c37e86f904b2048c074828f07764a4c11586f710ca0ed4052830f075e069c0ab835f029e272ca4c89d7070a2762187c18909fa034412c808b024608aca51857d294a0ed405286ed083a0c149e283af034e055c0aa814f293217344f38a0113ee26344fc87ed0eaa392a0c4c0d103120294181c3b52be60ed44b180a48313062406841e5849a05541d79323040602240efc08327e506263f08255011605d437c86fd0df61f8427d808b04aa0ebc9b1822b01d24c140d3828f02ae053c1dd93030b061584224949881a30794052818901a2077ca428afe83bf02940ef818901a22c941828b3e83bf51bc0f2418983ca03440c481df290a3f72108c2192801077e0c480a503ca51bc068953883670cec7b5822306f106260d98189014a0c3c18293b91a5d06ce0c486fb014a0c3c0f280d103660c0c60b8b71184a503c9689449080208e41ca8c31181a300c9e981b502be4b1444441b383120294187830503ca51bc697418d8ae635a20c4c1e5031227540c681890df20294187830506060794068808d0fc206cc5b489a5265e4f145ff81df06fe0e8c49a41b383ca13ec0c68189036615d418781e501a2163437386f7014a0c143ed8731056e047c4298bb10292354488d82d92169079e010815a836706249e281e4831b0624ae0818c83130624052830f060607940d9940f031a3e6c33e41b3814a0c3c182874d1a6106260f2948503ca0624a518563294a08e437d80a5061e0c1420e80d1011a1f843a68a01183234dc99785eb01c605240d98cf70716057c0c58839101e06dc2e68d3c8313023405280d1061e0c141e581890dee1be41f283ed07f2280468985350c7506260f284fb07960294187830506ce15dc3fa823902922fec2e2894911e623c4108883d108a06244ab81e6861f0da4068830f1999255e035925286d30794a42836892730d64a07436981a2333c49c81e501a20da44ea8b9086d324e40f293c501a2332c37380a50fb615dc1b4839107e6269c2da87c686d31b9c3ed836907ca1f221b4c08d13b24cbc4a481b506d232c249cc0d11272333a262c21b098924e6068874d19a122ce3ed87e10a1a255a424c3911271079606880a503ca1a944598307060628e4b0988b303ca02941838a4b0e9a29323dec5c727a61ef444482e510924dfa459c0d103ca02943528a3d06322bec4599555165122ce04680a5147a0c84595831915f61a94b098b2d11664ee457748b38df62c9c26e80bf0b8e420c478884526fe25cc59046a5aba60c1c18e8b2283cb03440528961116629ccaaa80d112c222cc0528971060e07949dc8a6083cb07940688961116602944b8830715d60c3cad780a5060e2b8c37d86a5139d1ef61fc93d3246a1ef24e7c0a5011a0c1c571908311de22149e98973156d25c6068830f03ca258445995af014a29cc54d955501a2023467180a519b625c49dc8b9892e31bec66a84dd017e171c84188f112e621149bf8cb892c302944b08963860e0c1455c4961abda029249cc5751251079606880a5011a24e46f286fb12a225840f2831d197e276499789632bde1fd42bb8c5911e221141b48cb10dce25d47278b8f0b6a02fc9bf41e592c20294068893912a2379404687db12ba2a4c997839112c6575c2bb836915220f9c0f24961814a034449c89511bca0c1c18289611576258e373942692c302340528305060e)))) (q (q (ReplayFast.packedGroup 6 0x20e463e4c1980ba024260bc6b70dd5304e1d993a8981b1f6c3964c0984b2160493e4c038d321cba5ffc0530e2e18fc15193c697f346b410e927e97e730245b583e918212bfe1f58bd4949b2bfc5264bf18c864c7a5f5c647263d08362db820c831307ec0c44be98f3e54c247bc76911ed2ece1c595868a231d9c288495b8f4a256a5d4c79f2ba12e863b7955c973319cca9b4b9584ce37aa5c9c7871c0d2d7e2f98f2e9137226c6b485651ab90e265af8b9307120e3c6764b9399fa0e0469749bb8e4226ea5c8cd671ac216ec5e045f98fea17e25c6c25d0c192e2e00b801d01252de601d8b6e913715c444d4b7380ba3b625b8c52d20e92dbe329826e96db20a448e86d696d303ac08d466d8cda0a225b3cba12282339a5afcc11183e0e145fe4b5bac1e31f25abcbdd17ca0e145ec4b4797ba2be41c88be49683153c0a24b3b92e24c1259ccfe722520a748cf4b3389461f2a596c0a729c52ca64328c6e9013096c207843080ab01544044b2785da26ca588d23d26692c0e866852921a92bd61c78389188d27f6336828a93670a744d949cf8a7e14b48d149cd80a6251a4e5c9cb1f7214a47df49cb8a7e14b48024189807e28e2039c073289206240399449139926ee331864b0d3d226e2b38d588bfb16342c1816b0ac10f2689691bd053a3fb2181cc1f183615dc580420b983e15c460d407380e605d43f08b7e81a3248c01792be80e74f1444d830301a24f1414880f90fb6047c27783c9076213043e487c70812127410582eb01d62c0c15583532786026400d9303014a01cc17285fd131b3e7c38fc53f1f4d17f638f898d205641bc8289565005a10f413385fc931b222438fc05300a2410a039c073201e3f5c7e38fe5201a10f413180551e7a00d42fec12910b501ce2fe871f20fa47e48c790fd228a46ac015843d04ce04a4039471f8bfa19248a945fd80a601448a3420b8606047c3ed80d1278a0f243e385d30b6a1f2420483e5098219dc73b83b109de13ec26c946f0ac61c7c105889f0dda0294ab98af5165234b43fc85fd0612241c4788cc1171e0b948e1420b92e24cd410593b48793047c27d8c070fd216342c18255075e49644e580eb07910c0e9e283031137022c2c68e8109810c0e06680d10fb60c0c075889b09822d9c3e44303964e034472784a528de0c0c44d86991659226e0688b2716064f14588858c8607084418180d3019a03449e287e109820aec39889fd1376273c12a858c89870ec470041438e8a050a1e4c66d162206540ab814f04aa1f842c18b330ac21124261949909de21f444d91b70792490c4c684b6966719b422294ed09852c4612a889c96071f6c6a847ff8d5e0b7c04f93ef018501ce3ff8072937326e45d88c6507da342a57ac305063e32dc5cb914119b1227e57a889e95ef248458649cb9ed2505a261c255023a2c0c26149b993720fcc1f48c5a93732df41f38ba6934b09a4013498d8fd249642d08a94913b22740d349579242532c58d489f9396255a432cb11170a0f9c5d5442b934a15d42b48d5c87931fa43f3953283a7534458740d18fb62ccc0758b69094e128c9da81d30792008c06884c10f960ac420493c287932da459981d30232021c04080eb094e4ed424f84a309b21ba437393c528de1b243ed86ed0fc24bcc47b87cb13720f94204842b076213043c686770562158c51893c3057a2194010848302ee154c6268b39066a02941e48d2d113e272c483489f97662d044c6814910cf444c29490f887932bd418f8b5f0ffa4f9c2ff8b3b15ee23bc0da83c888572da459980eb094e4ed406841d3966603ac5b484a7276a123425184d90dd21b9c9e2946f0fb61d2c6038971023608dc5a387cb0812074c0118b5683a70f9444f83b10fc21e342b186770fb616c435a86c90dda2c145ab80bb057a0d7c0528b6d0fc21e342b1831f0d922d7c3fe93e70bfe10ac57b88ef11e2221443382e903a62cec1e6879916b52cee673838316752d7e5898b5f17a205246224b6d9a5a241c695442b863e10ac57b8b130bfe23c44228b6d1a362d6e8a08b5a96db06dc2dd8e2496d32da47408b6901162d1a5b4cb3301d64d8c08f80cd168e26fc5b3c40916af0aac9e14b478982034259cc7db0fc21d1a599c6e728de2cb6a9c80a49653330c1848d3e964f0d644df4b2386b20aea0c6d461031a2d2a590c55f16a92c4e681838316bd2c461f983e918bd2bde57b838317412c2e066923e960b0e5ca6c4b03843608ac08e4af59396090c11e8af495ff2bfc1f583f717512bfe69083e917a52bf609c87469117420c44593d092c3158c4b04afb844608ac05d923c95e3415c0808fea95df17249c54aeb8fda15dc94f496192c22d52572c77923652b8e8d8877b24492b5612585fe94c3298401349cf8fd21f9c4e79367051d2afe17690aa8287050c28d4aab82aa4c4a4fcc755070a27e251fcaab147e0e441c58aa095572afc525838315552b4610c860c95771c8444f418d8aea063255bc5e12a5d2ace0bc8ad4955b46b410d837a954f1c743ce4aa58e723e3254fc1dd14c52a6e262837c952b1f6c3f08c12952713ec25a4a7382863a6a537c5c7266d29a698b8d2894c31fa43f3813b2ad109960e4826494bb1fec2164a558fee10b24fec44513f929365d98d0d07e2350a51cc13902b515be6c7856f14722d7a2b7c5770ade) (ReplayFast.packedGroup 6 0x34fc45e88b911c222bc46485791a863624272853702f23bf46de80f91c7600e49f04e0b895e126c7058e0f8a6614c478c4e0b9e26349c7a84daf9e26383c227cd9b1ea1011e02384ad0952124c31e844f118e49a46d78d3f1c2614f47054daf9ea614f4a5a8e44889f18f42278ddb0a7a382c6c48dae9c1752d46ef4ddb9c2636246e94dafa96a36ba6c4c5eb0bca36226e3c5eb0bce3994429938d21ae3532023c63d008e3874021c0432485011e31e844f1bb617ac2f2810309ca231c9348d3f1eba12449218f97008e14f47314dab8a6214f47294d89820613926a0c46f1b11349e32085eb0bca35042f585e70bca000c2398d271171366e0198d3f253a1132341c5330a7e14a43414d839c12366c6fd8dab0c62382a6aecdff1ea63d2c6e38f511aba3912341c6350d723d2c7968f51261e391223cc5eb0bce029c3598478824f0174320871d1c323afc3bd82a11afa1a0c484812511a638847878e710a9e18c43398519261639cc75781271b0538862f385e90e6e14b42858e3b02620d5c7574d7d8076017432b865f1ce239cc78782a91afa024a70cc1a51a4b00ec6924e0b9ce2383a703c6150da138162f585e51aa2138c700c8c9117137ae6a188b1119617ac2f284e29ab700740ad4ad78cba350c3bc926715ad34362f385e50baa176c6af463d8caa194c686863d0bd617947938deb1c02231c6ad4e01a4d235446fcc4991e0537ae31e8df50c9e3c84793871509b21cc41728c7c9bcb14dc2918e3b1cb63c3a686c63d1a1a193c7904d0d8c7a34326f1c5270a7a3c3c9878e3a9baf22bc6c7cd431df934363158f191a1a194c7934d0d8bd6179438a852709c63c3c46392671a863bf429e85311c764c3c789463d9a1a363c329863d006a14e43158f971cae34dc29988c71f0e499c6a18f390a524c3c7bc463d8ca618f42948533089a136445088a324ce23246a18d371f023d0c7c8854f1b4e12c423d8d929a6f17ac2f28d369b4f179c2f48d569b2717ac2f48d4a9b1f3434315863d0bd617946c780330a6614a422688a11146499c93488c91a8634fc27187150ca63e047a18f5d1f2216742a785149b1f14a46868d93095e363a6cec8b124ce22ec4508473000611326c7cd0d1b2616d46ce8d430a6614fc6c74d9d8c7a17ac2f385e51162499c46588bb1142138c2268715000611cc6c44d8f8c5617ac2f28d8f09c61c547c08e631f224c3c7a14d8f8c5618f42f585e7118e232493488a3089a000c2398d9d1b1e12647a5930f1e59364e31585eb0bca194c70e871509c6231c9338d430a7e14cc2948d9a9a7f17ac2f38d3e9a1b34343278d929b3b12647224d9b9c12377c6fd930f1c1d364e6eb8d930a723e526c9c63d0a523df43158d93264214fc72e4d938bd6179c2ce8f59124622849348d5108e63e7405084af1c31343631585e31a1a193c6d3803b0a6614e429f85291f163e5472e8f7d033e4c8451c85a104d607d4a014d8f8a6614e47c38f751cb63d426c1c3651c21343607c8d0d009601742f585e90bca1394463926708b6193c79f4d0d81f218f42f585e51b0634342264d899f2e387424c8f5c9b07193c01a8033005218b42f18da71c323974089810d026603340134d7d833e14b471d4d618a7214fc79c8e411abb067c0c44d5b8e36138a6a8c5eb0bce1ab42384d438bd617a49b94d41889a228c693c8c91a4d34fe05084729a6f1c542714d278e3a138a690c139004d347e2f285eb1a9d346e029845a9a1b31ac272473b8e760cda683c07f2609341601580769a07092c9c04d018076016c7024cf388461d943f54cd58dfa300a033c06719a9339e20987ce99c71a4c346863a99bb1d8c3c54cdb811a48ea66bcd83051d1f1637e87c5112d3356339846899a71dac2af4ccd87a650e2657c6fd24fe32bc17d4cc38c5e18a435047c58f8a32fe27b81b098b32dac0388af28f8b1bf466186010e5a1b7c96b8cc30dfa180439687c510b217b420f83a9080232fc2e68c58998713dca494cc1a4f249fa65fd2d710b21bf41ca8401196a0b4465cc2fb24e603cc1464cb5803603bc146927e8e7b1d0439e87ea99671d9c3f587410ac132be07782d0995306947704775a606199c3ba806724fd328e334828c992719a442383a1051931de2748c6b9196229244bc4f70e5d211e15793308fa305440ac935a885b3b3c766823483c3192c34d418782be07844238845107a21fc44b8187085a0a543e8836a98d31d843af863a98c70eb496946dd8dba1d7c3c54c259e124a3476b4bf58ff22fd260ac0bd03fd2fd612484e10bfd29c636b93ed018901f63b1855e80f7144c2d9400180fa000403d4a6b8c4e18ac0b9816f0a3600742344a6794ce2fd453883111829077e7cd85db184a0554103840d14d650845f68c2504a6176c0aa82011f36081c77b8413081a29aca108aab03be02247ef4c3b8d72121a0efcc3b03be3f7a62ecf830d35316696e8f82989b4b941004bed875e3f7a535c2530bb6309411281550401299e53583290626299a535cbed062a29aa4b9d41505fe1c1c4b9415382a60534212935b046a06fc9e64c4b804e4d6c02d82fe988b111c22184b69877111c22186370c5a1bac25b4c3181aa554a612cf9b01aa30941da955295cf2b9c18e8c9c985b31c453a8d44985727140134c2581aa3e6c6124c278c4e18bc3754c25a9ce)) (q (ReplayFast.packedGroup 6 0x12067be85290a5a1202271c4cf09a21f841158560838708942d941278ba20d54093863d0bd217940e1855508921a0c35884e31b191ac62e8812709b21c0c2e986b08e070d542aa85e90bca153c6ac46838bd2179426c926b099e08942a78f331b1915562e8812706aa070c26c86830bca174c6b5420f89b21a0c2f485e50ba636320e1c3550bd217946ac81270f4e136431e85d10e0611143b384d9024e17443d387030aaa11142e7874d06aa18f410785e50fb6070c6b48bbf1a2a1bfc2bf874716960cd40a488c28f4f136431e812706aa174422487a30a9e143437f84ce8f4717a42f28d588d63133c26887db28311a0e2d685af0fb650922e8c5eb0bca0d546a745cf839a241228cc5d30b59138e28686fe86ab049c1aa86b109c613642e785eb0bd239f46ba44e38d06136435885d118120d540938563008e18f42f585e90f46086410d821d0c06097c2d885af09c61f643ed85190f0e49ac1bc8b51178e34cc67f838312511e8e35884d92c091ac61aa8da68d070d5434185cd0bce17a46c285d90e9a361a341c3551b4e049c26c8e791b260d562bd84d90c7a011c09383550f461a0c3d385eb0d611e9e935821d0c191a0e26c863d008e049c2bd83550bce1a0a3d1c57b02e91a0e2e6847880c317ac2f3806086ab178c2ec939b09c6087434187a306aa49aa3d1c5eb0bce35322e7c5cf15a22fa23b3c4cf24d6153c23182250af216ca358c6b11aa51c0e54a84ce8af31e8c3d3863a824f17a42f5857908f6049c6a5421587220852093c57908f617ac09387030af6354a381c5eb0bca15e423d8d4e824f049c023863d09c615e423d8d1f0af211ec09384d90bc618f43b886830bd61ac63a68d548d074e6c3cf821f28d631722bcc1270ac6179c6d38579090615f45a484d92926011c2f384791ac634a49ce8391177a052410ac7d5041e08543e986b08af3369c2f385e50af6357a271cf950a7214f4240cf21296a3972093c5e70bd2049c6ab85eb0bd217942e6847b1ae5049e09385e70902049c241c5e70bca357a240c57b0bb211e66b2874d1ac50d5637d8cde824f049c023863d08f2168c2ce84470bd6178c2f284970b9a174c23d8d7f0a7e14a47be8f811b4a393422887b706aa3baa23cc5a30b3a049c22380470c7a17ac2f185e50922125c2e685d308f63c846d18f0f1e4e35fc29687b708a238ec76e835586aa1d1c7c1863a83cf00540f344518cca1d9c31d4127890217ac2f385e508fa35dc2bd85d900c335e43a68d7a808f120c23c804700c2049c6fa8df90e2a3812093c48308a2049c02380610e2a19042f585e509c623244678915121e15e46de8f450c2a4aa22bcc64100ba35f470c86810ef63afa23cc479090718f47414479808e018478c804700c21ed438a86410c7a17ac2f284e31192233c48a890f0da214f430a8e3b0d0a0114148826e88a3011c03087150bd6179422884791df9114602387151c0a11442f585e70bca138c46388cd24ce23ac6a18f391e5a1ed429e84950b9639046fd81dd06be3b8a228c04700c21c547028579008e1c546f54127808e018438a85eb0bca049c702848308a215e423ccd4308f222c22bccefd09223cb2241c7150bd6179427188c724ce350c2988f3488a319047c38ad71e71049e0238061024e15e424184510a4e14c47ba45799e26148c7874483824e011c38a8e05090612447a84483808e1c54702852309223d2a23cc8cb09c511467c385231ef1049e02380610e2a19042f585e5024e1de470284e31192233c48a890f0d021a2c30a865f05221b443db8bb70a6e14c47818f191c7639cc76e8de50b3a04e491c835b0e06145a093c127008e018478987151c0a3d446d584911f0d049e02380611e2618f4a5a40618e2a190469b8e050a66231c46492671146350c29f92cf124614e429480290066360c6ae84470162018479a8e531b9e049c7ba40618a5214e4491806108a212647bc44518162111c29c89230a7e126472b8dd3024f04e402e802680c314a47988d611b85011e320804700c23c9c2998f910a7214fc2948f971cc63e04228854f1e86350c933812711423d7422680331a81114609c85e90bca145c2e68d5880c3018425780470af2114478c849b1e0617ac2f384790d4e18d42388de31bae22e223cc0470af2018422884af1e32149c787853d1c7604e424d8f030c7a17ac2f284d91b8e3a3c23c88b9115e23246a184e509c63bf407c870b1bc6153c37587410a2e2ea4241941a88a3126c257845088e7010406b44518a72349c7a941278bd6179c6ce40618af2011c32085eb0bce136403084b3024e11445678d431162499c45d88a1089a000c01984731bfd114632085291b1214fc2b185eb0bca11442a786830e16138c46488a3089a248c0198d828d0719042948d891a4e14fc31e86831c8a1bac09c85d30a2d36267048d9b1e95049e6fa8f031a7e22e445788c91b1236f40938d8e959f37ec6cd8f2c80c315e402384971b5e3c642938f0f0a7a38ec09c8df50bd617a42f284d9020a139446392671a863bf42a7930f0a2e18c423d8e71159e35cc12e811d00c211b26d7c6410bd6179429c853f1c26395c019844d1142228c93388c91a86376c2728f39033e00e402e92a48af3011c7058579092e23867078f13117b14e47c345798c8217ac2f485e51b5e1de42998df51e06) (q (ReplayFast.packedGroup 6 0x12125a8c69318d12d26146930100be49ca2cac2ed0b292cde13d82fe960f1d94609481b82be206c5d942dd85ba1b6492492e2909706d41f881e284eb170442541e583ca3ad46888f730a5a0d5c72841e5960e0ae440a822d0fbe08c410f822708462d24777827506ba10b41b281e5095612a47068f8f0f920b9c3db8c5683cb205410f8227045a08c413a835d085a0d943f2878d16923bbc58382b908861f7c2108423083e3e143e587b91a1233dc6758391071e0fa459b8c0503ca2e8a13acb491dde205413187df0842087c1138423084a39440948b5f1f0a080c0ed8b531d3e0b4ca6494d51e9e3e3c3e68e0d087e028417387bb00622d445d18b9b04ea207a5a9c815084210945a94b5f960e0ae42558e5116923bbc19a8b07057208c410f82271c1a07fc0eb8361176e0acca628dcc96a70f046ee4b518142372a5a4cb07057208b4118821f044e108c3f2841f06be0d6421681ab0f1a155c5a48e0d29aa3a7c16c84ad1f1d2d2616b8e9f29920b947c74b07960e3e3ca648e9f045a08c410f822716a23bbc5a4835d1b8a10b25a8c35f169314fc7284b078a523dcc6888eb50a7e394429c8f850d92205411687df0462087c113835f0f923bbc5838e0d29aa07ec74f835d078210b41b28b9c960f14fc72885291ee60d7c77787b71a223ad432382e7160e3d3ca728e9f1bfa492494b4b078a7e39441af8eef05ce00cc3db93fa960717c49f54af78c6218ac3504ad781d62b4612780d529812b3e200845286971cfc1a54ac381d6391c54ad4a509fa12bc39649cf90b2404421b497785622aec17f495793b22d8a4a6c0391a41241620d815f1039233614c829d0f01232e3d289769187309c96048bb875210c2458c66d26021cba42dc5df19cd1f561ca8ba08fa7273c58147a782863a6a39dc1310e751e8e3bd90928ecf1a4434b863a8e0755b411a46cb896630ec25c45578aae2bda34ec62f0c521a72358d1d523ba12f48ec46878c5e18a434d4683884605b4ab4863d8eca0de219ec33d06e9178e3ed83de8ba34fcc0ff45b3a65e1caa2cac85b04ed09d613a85fa8573165479282b905ca0b6470f8df285730ae475e85e30b2a1fa42d985d10d0638d431e46838b2a0ae475e85e30ba220541188423084a30cc1b283831d5a2c1c6e480bd276918f62ca82b91d7a178c2e882310846339418994d518a64ed41c18b188ba31fa4212841f0d961744a53894c8bc720542108423084a107c61b8c4719ca0d9416682cb1d5a18d46da45d188461094afa838518cd16ce3f48425083e3f7471a9500857310842ca8f250b6641b4a6a8df30bc60ae431e85d08573178c2ca8f250b6653546f982e5102a08c410f8423084a107c623827317ba1a0c38b86cb1e3e0ae408d4683883e165479285b329aa37cc17288150bc6108c623827317ba1fa463782b50e5518f61728313062218f453d8a9318bd18f61f483eb14e1178e2ca8f250b6653546f982e5084241b4212841f186e30d425b83591db60fac1f495eb188516ce2ca8f251d1a339416c85b30ba30d6476d45b3884a108461a841f186e1f7c1f283eb0f92310a2cac421043e089c212841f0b2a0f94a648e8d19ca0b546e28c37186a3af41e083e91d5a2dd41a88c151b9116562ca8dbb1db653246728e8d102a08b410f8423084a16cc16b8dc91d5a0d7c1ac8e39034e3af40bf8365163d16ce76d83590846109476d94c919ca30cc20f8c370b2a08b410f8ebd07060d7c0d38b068b2b3a0476d94c919ca3a3440a8423084a16cc16b8c3306b23af41a985948b6737247568f1f102a108c3f2842506b23af43c583650ef632b22cac3651d59156633382b70c9e1cb434f4557884e255a13cc03b056e024a006c65f06ca0a6c3438909248a049413c800d066d155611985ed044217cc09094a889e3011495d44cb8242132a266c1051585132e39694a88903534c2408f1a80ab098c02a448582022ffa241c4ad0e59120629f85291cb24b0c7bd447da822248a23cc49f0e5d118e5cc80f700cd0ee610d91ac86ab4cbc3974253847e4e1210ac66708c9083e2e98d768397072c10741cd84b610c2093c1cd0f560f7a030c3b92935011e26c812700c25654023420f838e009a023c5eb0bca353c03081270c7a178c26c804708921e8c28686ff041e155c23185790c76121493582310fd5083e37f84cf09aa12141158cd30c75011e030847b042a018409380470c7a136410782530b66089493587e10df61d342408b6116fe06ea129c4d900c217a42f28215143e011c31e87db0af2133c3338480842b018409384d9042a094c3f087db099652842ae425389b20184129822b06a9094e26c8127042a01842ae87d904a60d5623d926a84a7089426685b2842b156c2ac822b0fc21352030c4830bd2179c6ab825306aa049c023863d09b20854222847900c2118c2aa84810d3613c437d821b24d6157423e845088f349f43b1859484a7136409385d90c0d08560d885eb0bce49f410d821d04b2094c2af807d0fc2135469a8d7916a62f240a4857504290d56241812709b2181c23c8483024e13642aa863d24fa087c10d85eb0bce178c2f48d571a9a1d8c03e83550f1a1e2423187db16fe2d7a23cc4830bb2179c23c435588921cf426a926b0a2a118c1aa4555824e136410e927c86ab11f431d412786aa179c2f281271abd) (ReplayFast.packedGroup 6 0x523c2b489930c6e18cc316863912fe01840128443003211240ad81490a4243e428f90f48adb15b45024a238ffa1fc45174987849a07fc11181aa8adb15b44bd406180c2158c5d1856514462b442b9c573130d288e2b88a22974701842b185930acf15945024061941235d46bc8567141a35f46bc85690bb2283c0308ba29afb110c224835f227d35e62b18d7915a228126bcc5631af2164c5024d799afa35e45114d7d8aea25ea030c3e507ee01844fa45698ad225ea4c3c571130d35e62b185931af215d45064d798ac62b444bd4d6986520c546b44d758bb6263a6b4c1c313bd2e8e22184490a66148c8e54ad1888a11246b44ac38eca0dda519c1c313451ac64e28a33158627d42228447063a0c7c18289651416276c5d184fb01d6280c3588ad107e6263a4ffc7ef13fd2b0e6ba896514662b0c0e64d75804a007c01180191856355e183831d0386276a633c3e5085210cc4fa4c458cba2d7a519c35f14652b0e1ae8a32946b1f643c64a33888611248884a2b8fb21f22365c5190046110c2ef80d50d95289e2768445088e355a4c2c16b130927ee27789fa89e713cc4fd49a18dfa2b0a4cdcd751342266a4f9c4a7024527c6039938693df110c22380d50bbe12da0e1c1c3290a27d20e1c9f503864ee44c749cf8dfa008c31b83a9159e46b410e8d828f270dc414641e384a252220e1c9f50f26070c0f14985888a11242be855a83c7078c4e2484b804a007c01180191855078e0f187c512ca35845048a030476283c1fc80bf0b6a137484188f1108a212c7168895888e11244f885cf140d078e4b281d10046006406b85b51ac24d6447c83210c5a18dc37580bf03a2111c2248a19146a27bc44a83f903c6289c2e789cf13e628ac3cb8c6705b2222a0f1c41b01ba17ac11d81b703c6210c407815f076a261244ac443088e136425a47c388024b5a0e1c9f50f2625940e881c32c22584c00f8633081e0e5421b828d043a225417f41c3804618dc0e191ad0866087420282d126ed070eb0980230c6e111c2248a33086e10143e182d11afa070c9bb4a338dfa109410e82211b0a49fc3f583712651273e12f89cf26b125a64af8e9b12d128a610c84308f2725944fa93b90f251fe65148a2d0ff228ca514c7f30fea28aa4dbc2412a2126be16882fa912b225405249ad84a20ea420684308f2727d4011801901ae1e4a4d0ca29145d1e4e4c78d87088e110c25984d9188a35e411d8d89136e1b243168637088e112437589a10f8a0fe44d7931718ce26b43c985ac9b130c644e24a298b7628a26c3c40f1b0d225618c88949b0f31143738447088612cc6b092d709fd361601186370fb61e846c1c2d124e535f6012801f004618dc3198caf05a2073c1469377043a08cc11591ad06e245e26bcc443088e12dc01186371af22b3c1d482d1235a35ee10e93769af318b431b96130dd51bce20286f3261935d66ba85c10b8e28926bac9970b7226526b4c16b0ab5164e3b185929ac7479c8f7852523a1146622384490f3e14626b0c707088a111c07b84d69abb111422386fb09ad356691485292425355e37d84ce9aa70c74a064d4d81ee49c26a5c24d02aa080a31ec33b0c7935061d0876506f2086c21c45b38c4e18c434685b2837b06f40a8820295ff2d1c57f4d37a47250b269aca6d063a3042699ca7f064631921cfcb7b0646294213cc257073e46b2049c27900ba00ec60c80eb01260c3ea168ed905fd024e212805d0076024c60c80eb12e6095492c844500ce48e49ba830f073202d4a394d298fd6169c3374d278f7e1faa691c4ef092e49aa635c4ef00cd2dce12d84388e8331ac273466f8e7a146a13cc05d04f200ec04844f58e5a1cbc333933e861f19bc3b78e6e84f30174a2d84f504f22e641878d148ab3480c29f910889eb13d45bc8c2289eb09e4351866725224cfc5b984f50ab109e613c811928fe1d02633c5c7047e4d023a0c7411fb929767158a5c8e8313ec13cc05d0e82319c5b9872f0cce39bc2bf82788e831d04633d54f1fb91d0602e844516e61cbc3968667252239bc0768ba30d721d0412a8d2296e71bec5b94741806e13140908ce318ce087c3a08b029a47126c09046b58d6a1adc3f54d159a2a3f72690c57702be0e2ca2a4c3b987610da68acfdf02ea2f1a688c3f314c50f56979863b0d7649ca1b9c37307a9182612e8609095e0482684c59d0bc12eae35a86bb270d2bfe57c8be117ba2d945f28be70aee564a4b1c96315fe2eac1fb8d2295ff0fa457f4cff951247c464b4ceb85921c049c3478f8fc21e3a672c21d24e530b6616871d2a3930b6903871b24392b9e3bd922a94eb30b45738a7522e9337ea0285370a66437a500d22f1401331629890f8995b14fc299911a90c30b8c4304c6f820a075c0624c678ec61572604cc090a6614fc88c4c0986ba302260ac2ff24fe2fa604691da957b1aec5f4460f8c1e2af460a4c3b843a0bfa55ec30d06162af260aca9906463312609d2ab2259302629991bc980b1ce419c42f78c860bda161c3c11c360b0a5f4c8c5059a02cc17f4613820a00cc04f80c3103e20a493088ab0582184c2264bc781d60bfa5d4c03b011d2e8e07686fb09ea49aa5cec6bb1cc92e6e37393648db705a436d400d8e7200325bfc0a50e552d8e5ef8a7f00e22c3a5b0c76f2b852d7e79d8f9296a716740a144858056)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdfca07843506fe27d41c689a9088b07043b28443141510d6222843513e9111606d837f281d0bbea4589f485831f843c541df886605761a98d4081b74d6406d837f0382008c0ae81c3070627a413d825304564f0a0aec15d13b5063e3ed87ca82bb007c00c8025004625941838c2a81b7077c1c189e9058207043b280db03be0e341218383082e112422385cf06fe111431e833b03660574111822b158626a413d82ef09e6288c27184d70a3e063a271c1c10c7a088c19d80230c6e138a0c7c061142628540c7899089e70dfc27981c10c7a08ac22284470c5a259a279c1c106fe1d9431e815d0366112422385cf088a3a6c31c841709e6284c2b98a1b189e264492f81b7251d13ce222844709e50bbe160837f03821d940d9863d03be0e3406d89a905de11142248e9b0a0e2594627898e8a0f057422484470b9e18e412184170a0e06dc4078843141e0fdc5774507877e2252177c3bf112a07043b281b314460cec561827b04e218f4111815d0892111c2e784451d3618e41218417077e141c50f89e312a628bc37a87950a3e265c4cd81b707ee203c427882b0a420c1449f88e510d61d5c3ac922d05de247a28fc0230c6e101c16783da8a0f07043b281b3144618f40ae841700c2063c0e0833b158609ec31e8223004618dc16783db080e262c1828988858307040ef838d06fe0b046a981de81b7036c0ef8435870627a206dc1df07060e3406d837f03820b0619d8ac304f626a206dc37f058210d406c81c1004618dc222844701b603744ee863d0676141a21ac1c105821d9406c837f086a357428f80e3088626aa28fc1c11346110e34c878a886b0b0406c837f0382008c31b8445088e110c4ae863d067610d4283c22309ae138e3ed93a48887164c4ed843581c60c4c50c42c193ae036c071895f0b2627aa129c76506f5077e1bf95f713e907060e0844304a6282c37381de84a72714221831b063e264c4d441df84a6111422484fb0e5a1f842fe851e8383156c16083370886077c2ef81c113790cde6ab89648583263c1298061066e156c12984430a0e0b0427f8d61086a25ba160c50704a6008c00c8445088e112427194a901ae009400f80230032259461580bf0581141e22284490ab605ac2b087d90fc2150c22186e70e5a110c373855b09b227ec22187c907ca141c506825300c2159c9f3831d070a15b22b3c31d12d9156e12980610b1a1ac2129c253278a110a129c443004a007c011801912ca094c27b8a0b064230aa205c7a1081617743e54521883a159a221ca0d0e9a283a0e0c1c10816352a160c44308920b02283c1df0a0d14663ec87ca8a0f10244de450580e61cb20efca0d0e9a077a19bc5830d61077e0ef8a0e841b17ac2b341df8a32083419b8a070a0a283420c8799278a077c27b81b90b7e141c3cc85e70832282c50287f30dde1d4c6d0893a83bf0834290855b03be263a2adc0610b121ac2290c337041a106450387990a0a13dc0dc85078bce283422284491d3626144bd8a0b12ca27a43f986ef01ba26da282ca03066e13ac106433784a60832160d0730a524202129c443088e176456884b2841b2834290820d144a27243fa80610886111c37382c112d613ec54989ef096202f44ca85b5036a0fb412942c1863a070c18389e0841b148450486e710b6263c2db86e703721e6450680610886111c4f688ef11e2221447188450b3616642838505041a0bac0e183e9268e385448589a7079a14ac050838525ee0b5c1608863066d08362db8061141a27b44788845041a289c3738443088e147c2ad89f507d238544d380bd070a2a4c2b483110ad9156e11f8a0d0fea06e43cc85e7083217dca24855a8bef018450689ed11f608fc0dc85e70bee27742b480dd120a25e22fbca0d0fea106403084450892036c0c7815d0bee15cc37a88870ea2158421a85868bef01844f688fb047e1fd40dc85e708321d5448288870dea10d44be455b92ce25742b6843501c61bd4a8889548a43282c3fc85f7144a14845098d610b26278418a896a8a43179420c8061088a112426d8521132a08fc0da8bfb11f61b2c0e189f513c210d4071898125b224142ad45218a421b2e18f89c88bef28243fc8a0d00c220744b285930bee1bbc37889dd041a16dc0e18573070a4d4c4798711264917de3fc881d12ca1b2c26d87990bce10645068061088a112410685b70bee23bc42b875513d23a6c50246cb8b261e642f38419141a018410685b70ae61d5442b888711de26442fb84d90d9520760dc8799083209242708e27141a179c6b4806117ea23ec4778249088a112459b8ba310ae1d442b0815d103a036c06e8b5897471bbc3788b598ae635842b44b3780c22fd4477875510ae1bc44ed8329038525e621a897895a3008c00c939d278a035a516c073178d287620787ca94230914a1b49fb886a27d24f6c7f516b1277e9b485f89327584c4fa498381d62cda4bfc30513b525a69ac83b513e90afe15f888a8c7317a42f38a1c8c5b13ac2684593888a111c4fd4573888a11244f58e9b142115b6222844912d115a6222844913ae3a6c4ef45678dea388a2adca1d1d3627b228fc6b100c301842b1851f15a2164c2b940618ac61114224851f0ab6086c030860b15a2164c4c185751459148620889f48a3f159c2b180610a3e4eec504451f80c2158c2b68569143e) (ReplayFast.packedGroup 6 0xef4423837c8acb1f9c1198564931f088411983ad2562046c1cd87e70acb4d242b2498b887610f477f48838546220a4c4c161093a12022b5ca47148a15ac525498582c212bc2404981930200d40178db0930338f40168dbe92fb0354a914351846608bc110822906a1120e25084828e2719a434f45bfa9fe121a2dec7171e51159617f95008a4b3c14a7b8e9089b7005c95d4351885a37440bf8e5482c31f742da816106a21f1a0b0c1610bda17bc03084db0b6e16f45e944db8bde17b40308bcf0b862f321a8c1610bda17bc1a884db0a4a01842e286e71b2114962f78bbc89b716dc2de85bf17a61b9c5e843518bda17bc1a885bf0b8a357a1a8c35102c217b429284db177d14962f685ef0be62f2c2db8bc886a3149c1a892c30a7a545a1a8cf610a72127c788416182c20d4411785ed0be208843f185850b060ecc0d38e810f150586292835902c114961108351045e17b42f887e303561e345aa853d1ca90d461af81618bde25f41a881610407170c2db8c9482c308a42da8221040625f4389835125ea051ca4e85ef0b8616dc2b2897f1a962d74292816106fe413c18e8d3c8a4b1fd43fe8d9918c634f21a8c713045216d41108205130a26041a88ee70942149476f49818bda17c42f78c8b0a06323a1a8c97d130a26042da82210452080c1fa83ef0b7a1f742f682290bde34ec68c92d306a20f7a4c2c7130b6a08841148203258608147b084a10a723c42389c97d0b6a088411482032586527438989851dda26242f685ef0f7236524c4c5ed0b7a35aa4c2c97d045216d4a4e8713130217b42f785f30b7a3d324c0c5ed0be217bc6c685031b291c4e2db85ef0be625fc26e871292ff170c56f497d8b6a1f743e5416182c2284247bc05100a637a239bc7370e723c44a6e8eb08ebb09ec47b826904d605b4422894a8a3f1d74ad94449872a112428f837892f71b7c372863a92f31b84374890a8197032c60147f784861fdc944496f883e1cf20fbc1f7012d25b615a8bb68b831e7caa141b78b8206da4b5c799035125a632586ea80cb01947694967922e08024b2c0b90d8a0b3a4afd33124fd2576126932703fd255607a802692a70e649fe41b7836e4d44aa4954c929b2e6486b80669107014c084930711051a2e334866700d2009a344c6c30c750f5634586110d11006600c83d48b6700642d9494b803250ba49fc01916a124ee00c894c8ecf00643b34579803215e2228c01908a1072e00c81ca8ba300642e8435580320d5248fc0191895245e00c93f28dbb006436e490b803231a23e8c0190fa1054e00c8152920b00649db48fb8032338a478c0191621239600c8a6091c7006458548d980322bea45dc0191609225600c89a484cb0064132488780324fd229ac0190a691bfe00c86fe90df006446c486b80325252434c019292d218e00c949890af00649e6484b8032245a422c01925e5210e00c9406903b006499747f980324c6a3ebc01912951ef600c92ca8f3700643cd4799803248f23cac01924811d6600c9232804f0064013463b803218ea3abd5a318011d4643c88cf09cd1c46094873917291bd63ed872e8b3708fc2cd46f1847e27fa2ccc38b0b31164e3fa859281b714c406d401f8102007a19ec0ed1a45071e3fe8ad482cf059c683416d82da0cf203dc1c700f51bbe0578ccc808f011c72446cb808e3c2a358c0471ed918f60238f668c73011c7594637808e3a62319c0471c0518b60238f708c47011c7a3460f808e3d7a2fbc0471ec5173e00c935a8b371fbc53745998aee56722c9c38b2bf10d1e3b483468b031fd44da45738fde1ef22b6c5e90fad15a611c8aea8acf0e0ca55455b81da49aa29dc2590c1914ae0238ee48a43096c45d451f843610c2283c21d235913ce5b0858887730ee41ba44e3815a0482224c7d9080228a41ef44478032022c58844458a9e505221ac3df07b61b0c429433785b221ba18dc61517590c2e311844c85df35ac5df85c11abd070e29d852b2371070600c87a50f52338a02ac66100a9036e2998523241901862df85c90b8a3652012d06523be076487240238c1e299a00fc27d13ed00664e280190382007c18f82ef066d007e00c830906360c7c5194019804a007c011801900c2282c61580db12ca070c18e89f481b7070418584351416522c9b7897f13e901860e084450616036c0308025003e008c00c84d9141630ac2238965291613f44fa8c0b1411111e0118025003e00646158a0b09b2111406d806101f2070c4fa8c0b0891070e21a81c106160ec40e1801f0c6600644e7828f076a023c15d44458616283c0e08a0b0196516421ac1c1086a0c2e22381c31352282c4b2801f0c660a349a78445061627d2222d54f03810c2e18589da838707041cd884b088a070c18b89a8889313dc50441c3838227d40e1844526ae0ee412944358d32282a174c4d709fd036e21a81c10892522c4fa80db12f60184358858114121ff4125837f18ce271418f83051416276c34c80eb270633549b293b5057a136436480bd0bfe0ba443488fa8893036c012801f004600644bd896512d20c746154435886a2594223cd89135110d6223837f135227a41c08434888f111c0e080db12f626a49aa8b0726ae0cec224832514151126011863705a24e0a223c37f086b503c4fa40db81b610d41bf940f13ea0c7c425443581b6)) (q (ReplayFast.packedGroup 6 0x13fa408d4a90c234b5caa9427780a200bc03b88111032491445582770c22248a4ecc3f91a61275e3218f56938b271417741a38346065c070468580a2197c151802f0c861a124e7c64322692726536830717dd27162dc8cd1060a34c2342d2630d0a0c1c98349bd80a2197c56949ab8e4226aa4dbccbd164a0e4466749b5998e0c246a249ab8d1e192c136863a935313ec5fb909e934b13ec37286df11f60d524d1c2ff2a45239e1da8433235a362c473499b95462b2c1c28ab8932f1f04265451d803a14724cac68f12f5262e4c58a7e8b5b15e42d649938fc21cb24abc9d913ce255a4c8c25306f6199434d498b931631d24c7c7df0b61262e26e8c7a93130e1459f49858fca1e32331c6a10cc61cb24c0c073082925be37b89928b5716ac360c6c1090d0f661ec82d085bb1abc16e4947885233da47bc5790b61219e93f9500818715e406141c1884207040b04857883e132a2dcc5c70b722ef2425c1c5004d1bee21087df0f8e10520ddc6fb0375208e0bf829f01a108060158822821b093403f886901c2039c0868857040105a610e93be82a7108c0b480e0811310940b5824d02a649640d38089122d210e0a781570b9d210612a80eb01c11fae5928309161d1f9e653830918911f8e276872e8fbb0edc34c84432b4a1d843af897b294d112619d840108911ef699586bb09691dfe16281c927aa49ca006d1a10ef619041ab917f29a6474c00685330a5244ec8f691e90efe11148eb477f8ef60a94622406380c6017c070473da1da475c7fe873d103222ac7c994d323a51cf602982a50e791cfea2182ce8e7b05fc01680788b230a8c32f8e1689b7109421184db10290e9e43385270a7243d21b9c7a1080a1f2a0e7c119022205a41d3935501c221bc2c8837310d202d40e747378aee1fd4ab592871a411c0e05a80e08d6b1d94ad64689822e115a341c41f1a8213342408688800f001c4b74065800e0192337c0070d6917ce0038d288be3001c33745ef800e349a1b9c00706e517b600387028b2b001c93d434b800e0d2a2c8c0070d05161e0038cb28acb001c62e4153800e054a2aac00719810d9e00383668a4b001c39e4523800e335a266c00719e5066e003819a8997001c7c14481800e1cfa22bc007109504f6003813c86a3001c421426d800e4fa211ac007259908ce0039314845f001c9634229800e1ef2110c007252504ce003813282c3001c3f540e1800e08d2061c0070e7a09b2004c00f000a030a003c00901c2001a004c53f001104762c2878c81c33a0408e409f80b60ac49cf405587ee340a004c16109020024254800913121f9c39681610902002402a84ab1312155202ac00900aa26247b285232a0a3d8202ac009023a17b42f887e30b061614a5981a50f1500261148f1501c20d446fb80551c7a00c408e800901f2027c9278eff13161cdc0b084810916128c7828f290c8a1ab4172859106a6030c6128eb1103e20a41338129109a115c2fd4055aa160472004c0e106a237dc04f811d249e3bfc4c5873702c212042f685f309fe340424584a30e1639d47828f2904c6198432286ad10a2244c45682e71d023b7c004835300623ac4094805481c308bc7828f0d01c237dc08e924f1dfe12f411982210be6048426640e1930a3c3408e924f1dfe08bc7828f29097a3a043f385f310820382117c22f02c2120424b8f0d0fce08cc2f682210be6132a281c6310c561a7a26dccf904e6332a220c66110a1027e050809f0a4910b6081894686a305842528480845f058424c8480845314dc29985231c7a4b0c788411d823a08bc2f685f1044208a426d8441034e161c5aa8e5506a23744016842d01c21904a8d82a526123cdc2968f231eed10b62f885ed0b0e2d5472a822f0fc615941a983791d6e165421685028b2b1f9c1198221055639ec17f91ad0aae0d9458f8305165d15962f885ed0b0e2d5472a85ef06c24954281c52d1eed110626d8229023a08bc2f685f104421f8c2f792c308820d5c1af837908624ccc0d78b55126a3ddc75b8ef1055639ec1b2842919de140c67844db823a058424087dd0bda17c43f185ef0f161e3426d92c3008a0d5c1af87470b0a05542f087c90dc21d9c95d44db8fc604746a4878c885b17c42f784db0a2d08a62f685f10452161408e8b352586110459e8ecb0a523b02114c11d046608bc2f685f1044208a43f1878d035e2d54216411d823a0ad4003853f0b2a15922dec8cb0c7516560b084810952047415a82a704661f9c17f81610902088439583a92a4612740914565823a0ad4070877f054e3474003829106ba058424087e70fba08a44c08dbf11ee0d641a78eb107be04a42b284971e0a165455e8e908b2b10fc13180a70b29159676f80e10fce1f743958f290b7a1f24a61411d9322265408e856501c2058424087e70fba17cc25583591e523b7c6df87c90f6e129424c87291e1a3c1438a8c2f131e36024cac5650a7e001a4c8c11d06ba0d642c8c16109021f742f68221045217bc6f8411d86ba1594003835926e2058424084a90a7e088411481ff0be60584240849701c208cc2c88edf1b7e3c140eb84a3023a3c340818a4f14b6263e14e84bd1bc115964c7816109021f9c2b29371094a1cb4351456586b208841ae898f069e193c11984370236264498e83990ac9264e36f872c932308bc11087e30352) (ReplayFast.packedGroup 6 0x11e610885af01d24d8c182c30508f11a2e00082ab0a422784a9c4689843e08c409144298dd601cc50843d580020ad415583d508a61c84219868f0c22265437389f512b610a2308c269288e4a0c507894a88a70004155826904d6184422995228c2328a450d91db0bbe063a1eac3d50a42035437389d887ab129c00082ab13c251042908e8104d2230410883d500360074074868b02460f841278a0887ab0004740821105562784a208521019a03541ea45bd976a0fb468740cb849a07fa000c00108e20004290953909f6032a23cc9c523390c164db830508f1163e60393cb14de26c223ac8232ae5032e0008521019511c622995f08853296c52f830507ce2a421eac89514120d0451240d1886657c2065d539019605d4397400180020344260872a838711a4233862f0a9e070a000c00108a61304198cbc72aa5070e1688341028902660e18a1a80030344260872b29a60004006c4532aa500060688001055202641538291023e31ac07c8a4f001a0b9483089d520c5026606884c10e5603441548001138e0bc413f827d0efe0cc44f184c101a200044e382f104fe09f43bf906d05c60b84154833107aa0a9c4da8099093a1f3c2298428813313040688001138e0bc413f827d0efe41b417182e105523ebc849833107aa41fc15389b5052241f4aa9861125ae584c25d84b71f2622849348471112a026423a86150f462d7a238d06d20fe008416886a708e2163c2f043d5a4d620448444331a90a046c12789b880030344260872b0001070e25281bc800313047aa826913fe16f413e826b09823d5444a827b04fe0aa415380d104d20a44178877f000226b4aa9826904fa0a4413584c101a20a9c154827f04f63d5444a85bd05e21dfc06a8001a0da0bc47aa842505d6025ca42800109420cc2000c09701f241b419884f9022e13bc25286890a6a04f403385ad0e7a070c4ab87711ac61c5c1ea8b9100023fe24abc957063e11e239ec73d23410cc607c926b14024d8c0338d2d169a33ec1c183308b7b13047aa82690b7a27fe9c380d713c726b4aa945bd85e209fc13e877f04d216f44d68c308b7b025ca4289b881a3130413480d1285a0bfc17d894b178e089410e822b016603cc55e89ff06820f7c3ec867508ce16f4159808f121f210c5a081aa8b7b034426082ff05f6089455e826912960d04568872f1ed613dc24f8a99155e16f415d835d07620ebc4ec89e281a32b44557826904d60a9c154827b04fa2b7c0689377043a03bc29a890f086628fc36f8aee947f28fc18e8479a9f62cfa068cad1054e09ac26086bb15de11e40684aef92161e2a068c26b04fe0bc400c827d13fe00843bf8ad115be0a9c13d8aaf09821094577872f069614941b082a708660aa427b80d102aa16340c691e50a524732068c26905222bec0ad817901a2266c18e80bf176103468cf8fe7232604040684afba0c214a48334aef80420b841a5852506c22bbc0aa8f9b0b1a0634845852920ed2bbe21989b895d706540ce80e095bf0aa455783c695a313041348a29054e27bc56896130862284c6724ad1854e27bc5688ad5a70e5492568c27f155e284c568955295a7421c82b4ad184d61e6c1548b33023d2abe13484c115a2278417f894b155e286a568cf5504d209fc13e89ff112a4e1c93980d7155f087425781bc953310cc1d6817518752a4e07582ff011a2114137801500764f0c60388ca94df054443145bd898216f40a8894a94cf12ac7f89131235627ec8da4a61a1ba3fc40c091be94bf2abc1f78ac094b70c741838cb107de33222dec2ff12960874a27457394be2ad45708ae90ae62a621f0c3e10f5216f252bcfc9224605fc84a4a4f9ffa0b947d24a1b80824a2a342c2d505c240ec8268fa10d0a41224d9ca1b20c91a164d983090d09281650287c8949740fc172913a948b02bc21a82ca948302b406b4a33a24a0b5c81f4a2f93de28a617f894b044a0bec5098abd06823daa513cfdb05ae3e92512c3db1413282418f886494470e542194a1f8582529a50dc10502023fd250cd08702121dec7d64a1596de004c1ca82869427194ca8447938ce21e4a506c36d0e551dfe3bf8a0d112927d64fa831d060e33241fc8b8e93ff283c44a49f593fe27d23d1c2e305c21e8a4dac9b505c60b8482f40d18c860342214c42913ea0c844b14a1193ba1baa487c90f05aa0b848224a0f918a28360e28a069417282c18f9596830b06140bf911a941729041908b42936b414c17291a0921f414c16b91568e7b1cf48f9482392ae0c7c4da41c3a326070c8654331a3323f9c8cf91a1232e46546ec8bfe801b3ff48f991a123a60034321882321d900064878911102e21c4000833116260e0c5b34a0994120c245054a0994122ed2505ccb107da2e3a4dac9b506120e2c6524a0987f20fb46a392ff1a1d13062608174940f0b1c2dec26b0b790c5e18b8d34940b1f643c549d9940a27645d84a0587ea0fcc5e2426d81d6006437e9383042209b45ce4a03843a06f24ffc3f51a2116462c8892293f7042414a827693c303ac4f049f594ae0fe456049ef8fc21e2c0ba49ed982a0bfc3ed8b32861f0174033830e93d71d047c949b38d0a0c844d94317862e0c6455c49e980ce47123a8c7511c21279e60f958517f9278e2c68cde93c330544df82fe93bb242c11449db937630ec49e46118c22))) (q (q (ReplayFast.packedGroup 6 0x5140478331035507be0f795528663058429283308a2711ac28947c7827a4c2a3d5d02b0a5240c20f7c00106b20aec17884c104d20d7c0f793b51eaa111a2c0c581169e1dfe2e082e514c117069778fa28b03160417287aa8b0341643bc905c83df01ec135800106b20aec13f879b05e209f4138875d098210941f2816103de149431d82c9112a04f412e8f010f221dfa0f7d4d300f609ac0008359057609fc3cd84c1084a07bc0b082f104fa0d4c1af85810236097478091108b033d5444a84a5042223040a243318aa2170428a41ef80f609ac0008359057609fc3cd80d10f8d01ee260807b05520cc203dc00106b2130415d827f04fa0bc40f7807b2aa50226178827d06b20d4c1af808902d610540a282c51129144e27f848b24e101ee135835306be01ec603811b12e24f2c12e8415058e0b1431d8895028a144c2f0407b84d63d5444a84a524ea01ea0f7d55300020d6415d82f104fa09fc13584c106a60d7c21281ef180e25c49e58415058e0b14258c63b112a14940a241ef80020d6415d827d0eba1304134835f01a23d5444a84470b0200040f783590f220bc41a9835f29a612c44978584896310943ca80e1028a045c2a7850f09620f46a2194f483df0f440f7458180020d7ca6994870b0107be0f784148b03255c2c047a39a1212d218fc7a3063a0c7c57447aba8c646fa03dc6ef03fa12642f0841500f61eaa411c58f0a7a14fc8d3458fa19a14e486c40d181a216bc2c789ef0a0e49ca2d7d6131425163e15383b702ea0bea0c0c58f0b5e4bac0c082d71f451db629b87698a7e14f49094611a16a0b5c81945afa2b60b5c82c458fa04e0b5c85540d1898203449c3955281a3554c3b482690ca61304514800114261f0413f8409173a03442c7835906be4f042d7861122211da601d82a9056628ba2b7c76d0ed218ea2b5c56f06422acc2b5481194860c845a641cb8af2072c2d847a395820c846a3468580020f94abb87010d0a1e8c12286cf063e29a23d5c2c70c751e8eab795768eff1c04abb8e8b0e971d2c67d85671a591d2e18f801f19d91606abb8e8b0e0215dc075842500020f942c6877f222216043a5813d1776045c2ac477f9d1603ac21280010b1a44443a6813d0d0a045c20494288e8714fc29e921a8e7b2af417d47058d7618ea089cbc70fb61f84040808701d61094a2381130eb2239409e87468e0334ac18f8d668d1733ec1908aa28d0b35bc18f8d308c2303ac21286e928420064581858a82ef00840bb45af893e047a2c7c4250d760bcc50845218752554a23ccacb064235b218ccaa91492561457042d587a202d446240d1884a1b8437485250c75007e5539584801b1f040b040018002003400f80d10c9e4aec9568015138e0f2c16782cb0d86330c210822f086657a2068c01f001a000406895e90e5610cc1d68174805351e4429401f801a0004014864f255a271c06886fd003e2a4c17f821d086e0c5a00fd2bb008a193c99893490cd211c43b284cd003e0d840e086c30af21d0c3d6402981a24d94006c0010ca64dc45b78b7900260054014800d287e4e7c18c8727213e0b54513847914650b56000865300520c64393909f16de004c006939f002a50fc5bc937105aa0b847d0903b08f30a544e443198632003601480010ca60034393909f062e2a64511934888e34cc41cd9348801b00a40008b7926e2194c34f8669001a276a014c00116de00545bc9371176e00a4a1f95e908664b4450a89c90d0a28cc14a8a268633000460e402980022dbc00a80130d92109406886fd08e200a44d4831725ae2a6421b872f075a0e541d582710f2608dc10e84d90cde05849bb82d10f561e8423c83191602279c60d4479959a2b1c98b8ac488e30004068843313520c5a014c2e10002034437e870b16de0114014801316f24dc45db89a9062e2a649b0872f072a0a3432b84a3131a11c483d902b20f20a8c0ed8b6a88e30c1429f9036860b0a8c4eb40d180020266a9e8838801b03ac4f6811e8003000415a843308f257c41828099138e000415a89b508f2003434c817508660aac740826924fe252c10e80b301e605b429a8a3e8133000415a847901320342171cca5060e2a8204cc2e308f20004006869902ea0ad421982ab1d0209a4175927f1436252c10e87d102d205b404c81bd147e12ac89491991fce27ec8c942e385c611e4000800d0d3205d415a8433060a0aac740826908e20bac93f8a1b129608741158aab02da06f404c8a3f14cd11e600680010d3205d41828e34834f08741158843034d007e3cd87c8801b007c00644538e0221144ad82d0803f148400f953886970d2c1b0401f8a4203e41828001056a0aac740867704d209ac14882eb285a2f1c51880eb0fc21bb43ed81750e0a1c0442280730f1a158c00f8e65023e163c9da942109b2227c2298a4f149609dca6991d305ca4182229c2e3149a241c4b1401f81d61dfc503834304461d1c00f854f08c90c1600082b505560c14229872108661a3caf88269250649fc4a580b3141d114e0068305860a00041558e8104d6047c2908727068e0f565e39538868f01cc8ed430580020ad4182845308660aac390868f0c2257c2182c0011d021a2c393868904221c8434c82ab13c214841ea82b504d203344ca849b095e035437383470a4a1204a5285af06c211e444a814f0609) (ReplayFast.packedGroup 6 0x225205dc6e90dc215ba046c17f017600041a2872b011a0d6437b8aee868b05fc05d827982ea1caa0bbc01b02ed02ee03d834501761532119ca8f152e237c51e40bb82fe1b7c372856b076a107c03d800106be2c8caaa827902ea1cbc253849f091a128c2768067017608cc4bd800716061f9a05dc3a9235a087410c86df0002100416680bb04d255541da87d912c216343b686108fcf162c888477b8a4a4c2a23fc47f24d51bd603d95f08dc757bc18e95d48ad701ecaf8834582fe0f1c06a8344888f087c118811a868b05fc1a2825b28fe0e760ba934a868b0d1403d95e8868b000403d817f09f61cc408f821128821b9c37a836906331054808940e86130c2455a8307196d0c26190830915210ba6ad08344850754b41908309153905fe41c8001081a20e4000840f02fd0a06a958321061228f213cc3b715dd05fe03d828324ca0a0441c800108020ea41a9885902fe077c13c92a30eae15ac2c5832b0d920b9408b877b211d05fe03d828324ca20e41d482bb10b200041af84010502533c1748f6f125e158c19582e505b241147d0902302fe2042174c07b0506499441c83a90576000420094cf04e221641af826904d60a043ab839d05d2111c18c81ad2502158c46c8799065611fc17284ff15a5111e000883900f649941d4885908020a0426c871d0ae64bb40828a18873b1d5c0ba94d704e21b2461386eb06560a3c35c856300be135c0d694a906310d16554830719550cae00083e5065615cc1838cd919c22e5c2cd8cb6865700041f283210612294c54e8a910b362a5a141c6e30506255a174c2e90656424a174c2d705ca45da141c83929160a0408f84f904b6046c07384d900f600041af835904d2111c15d827112fe0a0c6b68b4d2b0a33ea141c3090fce1fac00f8cce850320e4000840d10720d14000807b1272499435a898d08e602ac0588175073a0aec140885905060d4c951846b05d1263649c8473015602c40008839068a01ec49c9265073a21641a981df04f24a8c0ba87570ad649ac2c594a915c524e61a286e3990620e223cc35f019a111a1a2c93900f6499441c83b500f624e49328001107210341ac847310b20aec00d80b10156535c147834509ae1b8c23c4319931a0c641838cd919565614595498d86420c2454b8a3d2b0a2a3a4bfcccb0612359a49cc839127200024b1c01317ae018a4abc07b183920e603d953886e34bac16c8a60822f416417291be8113045c08780e080f702241b8938300f60c5c9bb821d235a0d64000408980f620e4a42808891cb15bc0b047d380021adc3e0842505f649cc02f88e48d6f309c5f48cb886e30dc435b8f6f02ea1f4c395807b12ad1ade03d83710d6e521404a46b786e21adc10487d300f64d9441c492f875a1e4235bc92f0fa6258c17a872b0d6d258e4b1800106e21004ad849638fa601ec179872b12af20e4497d48506e301ec04487d306e21cc20d8c1b1094639b2483c6fd084a242c0b048e584660a323e9c00100f62dbc00a88c50812284c4d48401062d1ade03d883886e30c5c27d953485930dc40b04089aa6a01ee03d82c901124ddc10e9466859301ec16493648b0314fc1d342c980f61b9c000835300f602249bb82c92506017c077822b044a10543e88895028a022403d928304fe1bf421285138a4a25ea164c07b05924d920d3c3af034d0b2603d8089250609fc9bb805f01de0894000865306a60b2444a41c38d6e1e9431d408f96061dac31d408980020224154807b0dfa00ec4a5802124fe08ac10e801d290650b428982b306be0d4c0a2808f0356070c2c093648d172ae44cd93e7158d0bc600083e505e20c74698874d1a5d0bc64cd82f08b03225c2c0897b0cea15442c1408f81120aa403d86fd0076252c00e934f011d17c63e9858c811301ec00080890dfa1cbc395835f0ca61f14212849f09da0d648d68bf90436087413f80670032001c2c387dd0b0644422dbcf010a3f17c4888408980f62e6c03d808926c9130667b851f1a710bc656384c11571022603d86fd0002225c28982f10ca60d7c1ac8169057609fc00c81ad05aa144c37e84250a4a02242c145818a22160a289c6fd084a529c32986bb121605841e98caf054e110a178c07b26ca194c000835f00f61bf42128359057609fc17880190a26127c27b85250b1a4442289d36f00f5143e5ce8407012d13064d385b712fd03462e1934080f701ec28780d1135a130456a450f8552130417d40d180f60344000835f04d213041ac938724e60874077816901ae2b5442c94890b1a160428782e505b2412c8118fa129be4132164d3ad07c61ea431d407b800201ec206807b076a000403d84010752521416482bb13322ea2287c7910a1e2d3c0c2c1851f8e060c80d42c9a9a60b22287d46315cd14369778f9f03063ea2164c07b075200042868791080241b442c948504d2025c20788f901a2143c25b82f104fa09fc134826b0bc215e4a2e82c90a25143ea148479a95211e2286d4d30d150b2613e827f04d6143c2868895059218ea345c07b0752216434587d39e021e2a345c00100f6100483683a910b25214134809711f2034425a84d908f311e4408868b11be566c6b343318b3a53d20f7c3a7139605fc3e9407b81a21094000835f06a609a4260835900f610240f782a92906252c17f8bc71332008410e822b199a)) (q (ReplayFast.packedGroup 6 0x5b42c6818482db023453a807b00020aac50d84130e9a0c7a058c0d7011a548caaa807b1d0202c406b808d2a4605b47b78281076e078c000835f030a07f62b181ee8163035c046952302da01ec34b83b703c6023423988d703de02c42b1878d146a1f84363890a82db023406b95230752035c046952302da00041af81fd035905b606b808d050205b4a91800106be06140fec563081a07be046952300021004207832b05ca07ba0b6c08d01ae548c1d4808d01ae548c1da816c83df0234141952300020f94206840106560c243678573060e07bc0da8b9682db023406b875700f60a04155816d0ac6023406b952300f619dc0008041081a0d4c200840f068a0cac1dc828305b21b3c17487ed0ae60e2c9ae830704823f6449b8cd90f6a04249ec416d811a035c000816d05020d7c0d6416d80f60aac04680d72a4600040b68041068905b604680d72a4600041af835306e20ee41c582e881af01ec74080d7277a05b41d480d702da01ec1558bf882db01ec15a831902da035c03d869902ea05a415582fe82db01ec34c858d000201ec06b816d06be08ca0b6c07b056a05b400081fd06be0612119c1ad055e49fc10e822b1c7d07f60468b3f063a290a0b6c001011a01ec34c817501ae3d541ac82ab008211cc93f894b2506101c20981fd034e05b4377906d273202340c682f081af01ec74080d7011a1da206bc23301ae0234000835906be4b4c35281851f3601ec000835925a61a640ba82e309b21cb2119c00100f60d641ce88590d3205d439684d9055610a42c58ba10802103c03d8699011a100c1ea8233060e0afc6654233811a08cc563442980020d7c1ac80d707aa06160c2877e85c70234352807b0d322544155800106b20f94371858b11be491c5d082e287ab023452183071649035e03d869902ea0e7439684a1076a1a54347808d00020d64020835f10b210345eb80d7094a008405888f70b1a0f5215fc8df194d08ce0468ab10466296415f8acc87ab107c0ba851e873b0234af842798c964b7c68a841f0855023603d8e8107aa0e741048279011a54d21cec39d04f20234214427987aa09e223cc0b505a10e76046839c885710ac46144758f8226ec0b0442b932e4b02214c6a300f5105614a90a087c74cc4a4843d5811a4ac403d42298d1a07041148414878f218c9b1431986be00020f7ccd919c21bc45cb41858a1a0b940c2411381a60334478408d82260ea40464113a81e02360468319022607bc9da43698cd2148a18cc08d0116044c1e3411d82ae14d2089c08d00020d640208478811b01ec18c808d0c96044c15883d5068e2f1a089c11300f6023432583190002111c1ea8bab0dd61f0426584290ac9045e32581e1184e1f042b2411380f60234325831900020f5421280eb17561bac3e084cb0032045c1588112822f0234000807b0c960c641ea8bab0dd610943e084cb08520c64046807b0002192c34d8c27094e1f0434485648187030c0b0408d80f63a0408b8369011a01ec000811f09f20f541ac82ab178e1f8408e411780f63a040ba8369011a0c6403d8001023e25c427c858b16aa0d6432782ab022e26445e3847486d301ec74083690ac60354046831900f619dc00083e506b2193c155835307c61e0c561842b01d62f1cad886ed0fb6211403987470a02144426c84a509f2123c9c6889f2aee1c0434293e71a5a5644abf86cf11e6236c2604511a4ea1612215c0d5085613e42c2442b8d1208443b387db22fa26021f1c369011a16221b4c36900f600041ac82ab07aa2f1c3f0878c87ab0c64a9c436982ea023418c807b00020d6432782ab178e0334069807b0d0e1a6c1678665120a11d421586f6811b01ec740808d01aa0c64127811b03df03aca9c408d80f63a04000807b06320f5404681ef088e1d9c4c087db023e13bc60389710ec61a5c34882ab06d228c41628845079e14443a3854f13ee22521b4c7db00021c2435f836887ab1d7c046c1ef011a047c27c86f483df01ec740874b0632034c066879500f600041ea87870d2e490c1f184a509de1bec0448767130201ec00082ab06be520c43e95732ac607ba1f1c74b07aa034c03d8697248615ec000868904221d9c4c087db019a0aac1a9807307c64584a16884511662ada3b3c6970f061a441148595082a1e943d4876687ab05d418c807b05560f523a5c74b0ebf1d8c00083590f191d2e18c86f509f249d4a9c46f582ea0c6400083e51d161c04abb9539178e09ec138874a8c23199c669455f8fca08b42af41c383862c0a18cc4fb00f61a640ba82ab178e000413c83531d02084439680d528822654373831908871e941f14279878e0236740807b811a09e403d84430df20252221c27900f63074611827916f202321ced54f2bd109e603d808d073a09e415988e72be1100e6678307159509e613c8563011a0acc3af86f5076a21640c642798806023422186110ebe09e23b4c3b52be118462218403011a1d7c0ba872f0002110c1af807b093e1bd420093cf0c22128c3b446f5873a1bd2221c39d0806023403d95f1056621641da87dd0b190e76201844307391d7e15987908887100c04682b3143e110c3af89a48807100c3b647e786a60ee23b6c07b2b3e01eca9446f7a2b60b648df456b819a2252201c839281e0ea441c4345812e02bc20182ca82ff0d4c1f181c9038a) (q (ReplayFast.packedGroup 6 0x3e6c28894a30b1213ec12e92f90a9a13f42ab83cf0cee15942b987f700d6047c0528a948ae7315c4248b768acb1d3458e437d89820c64a07800103a613041f985110632503c000837d09f603542aace81023d13f6211825d09fa2e843b792a31d3619a49b681430e8a1a542bc881d02c115369819291275d148e63f851f91be3122288c4fb085d143e0008b0e8a1b0cfc40e45058232044407044c189820c6427d84b089831a644d444b185821cba047c08f02c111d6138881500b6084403143198632115400083af17bd0d3627d847486330c6415a89a886330d3427d8318890f0fc42cd43198e620c6408f837f000226a41d883a907e6035425794a506f90f661f9837d96fa320463d959318c90c6615989a885171b6c12a806310820a2a136c0af07b108a621186df12f615bc240837c830b0a240c2828680b3018c14540378d1a1a4c5b987650846000439387210cde00dc08f88c1093612bc06a94a5045223ec136848102e20df41bf894d090e0c6201bc765084619bc39087270d1a1a4ca2688fb05b21204462805927060a2c01b8a9a890f158c7c4839c88eb1b9c2824455852226a2171c8b127061bf44008bab26de48ec16c82e2885f0004052872e87030e341c08b088193032463d442b8e6631ea214cc8107ee2df2201ce9710ed0fce000856329462c5a1eac53f0a5a472a1e7cc7116362e1c4948ca0827b04f428d43b9838a21aa1cecb0f08aa31ea1c7c153016e21aa1b8caf518e20e0462a4345868a31c41c68b1a868b0e3c1c98b0c86572f7457c838317b10c7e36e87610f150c7663293e718f50c666408b0f18ca24a45be43178c820b52184c9dd267d09b63258727269e19a413642ef85de16e45e285bb1ac90c1e6108c1b0b8e2daa174c227131d0b9648b85ec85bf161c669863a85b3242c0e042d798ee4c7a16ac29d13790a3e24385a509710a063a092ce84f312f42738e01165908ce2bb8e5e814f1acc05384bd1daa3d220fec799004e04cc0d541178d860b3204cc099022e2e941f78bb883df46ac82a82df22b105c6211863b0ade12040b841858c4e53e20c1c255023a4cd20c0ccb50599045e1f383f5175d02661f983f907da344a046c08d1a620fbc685408d87ea0f9c68b407b80f62d3c4c48b3080f753ec1c1839119f9001e669828e8003000403d808d0132001c08b9265127a09e40c08183074226ec3e941838302045c046800700f6026449e9265235a08744dd92728303045c0468007000201ec04c827924ca109432586bb2a12242c23a411780f63a0408b416d8812231208bc117076a05b208bc185000201ec1558359000e023408b82f9043a46b4aa94117830a0264000807b05560d64003864b011a0a04a91841f10b2045c348948903c6086410d899105d208cc0fe800106b20234003952310b20d7c172818105ae295c1b2835303de060c8544233811a001ca91800100f6026420f835910b20d7c32584af08e612b424d840f004223dc5f48c170b6e05820c2c099000e16bc0b6c0070465035e020850e800f001cada8184800f001c0b6818500f6035c04c864b011a15349bb928301e6324a0b6c00701ae06148d6821d26ee05b2141c48111f5001e0c283a900f61a640c288590b1a01ec04c81850e42192c34782d90c76001c000835f04d2543488840d7813201ec0c28001083e035c18382d5085e155405984011189070e2b7837881af061418391ad04ae01ec0008099043a49fc334821b0c961aec31d80d70d761c843258283267e33343418cb481af01ec93f866904e206143e2841f01ae02643908727011a19dc34c88f912ee070c2c3858b16aa3b145218acb15461e745634307813200040c28401279d0bc60af8e6728c90616000835f03090b9628685c0830b02340c2831685071094325890709964cfa0e1c4250e421c9c325877501ee50a40e18972830b01ec347839d084a0264390864b00020aac39e948324fe4a0c16382c5079e08ac07984b081af026403d80d7030a4ac40fbc727095e524c34c83b50b19035e04c807b0e420234000818505060b9406b864b267e4cc442b86ef2505035e20f81f7235a10e406b896319450b960b68283800202340c283b50506367c0fc81e685b31b7c04c428380f602643908185095a1a3c4bd8007222106160468317000201ec0468099073a0aac020850f250502c605a941e813302c40c2809883bf0d6495d91ad0802077c00a821d26924f0a0c2c28305b2061403d800106b246b40ef821d269249fa171c2d1195e19a465a42d982ea0a0c0c280b100f600041ac864f2576100400a82d90d3a4b7c4d742d9a35a08744af41f7843a1a4c34686fd26ee49fc34181f70026328a141c0b1011a0c5a0c2c0b102db02342a640b182da0ec405840d7884a08bc37782fa81630614141885929a601ec0b6808d01620aaca44821d05f250b406b84ff272a01ec0b680b1055650b404680d709fe1a5ca44821d05fe21143ed87e105f2078c00083cf080a1d1c3d184b881df109417f82fb0b2a03bc66641858162000403d82ab01ae02340c29552857f12d425c85cd29e905b60b69555050505b60b680d7075208ca141c0d704670234a92416d800202c403d82ab02da05d417f80ef05f6035c200868705a106162068a1a82db01ec740800106be02c40ba82ab05fe05a406b808d1416) (ReplayFast.packedGroup 6 0x23ec29284f100022d8c4e541cba57613c400b834a81af3fa40f78b62814f08cc05382bb058d029e11980a70002074a053c4cd079e1c9c1198611006e029c0008a7f161e31fc762838b0b162e8462440a7a35a0874325843325a61a3c3908727006e010424d84af01ae53cc0fb81cb2c2249ac1778469014d13362c68344879f133411984db09b200040e983cf0fce10ca26dc233132600040e98b0f18fe0e2c5568c48899b08cc163c001099908ce26d82330e4e0b1c3bfc29b006e0c460008a7e858f08cc30880010e4200dc53f82c7250630e41868c1306222f7c0fb8c64858f192ca208b9d285a0b1c4c583cf25611d4e7e582bb006e0a6c0008a64846708cc26dc2bb1f960a62119c77f0c2208cc26c84db07ca0c76000831c89b71e34000875304661364308870b09b6162c5d083ce89b700047f691bf20b2466c08084db0db6122c8dd47538b1a06b2119c78d0cee00dc14d8001151628ec54384b90b6a08cc3a9875515062e8453c478da5621844152878d0b162e8400084d9079d1e368d284a525791dfe30882a50b1a46b410e927f08663fb400080370e161dfc82c810109b629dc4b28c128eff0d7c252882287af4ad42264377926a1b7c3b442c7858e1bd42b783d706ed0c6e226831b13ad1dbe11d8a468493092411f8a368d4b16d411946118ac606b415d86990319148e01b950088a3184431d84510a45134e326933088ab0a4c14f8fce85171bf44a541ad89a61a943c886a5006e06b422a89bb0e4e216493e821d051649cca8046a5835a1a943b1c0a5112d1a960d6803708aa192c393933110b249f4342c21d074d115622a84d3800206b442c954a86e30dc45ab44cd8ec62f7a260c6a518c911560d6838989ee0a96052872c835b06b414cc00117bd06b60d684cd0f210a2e35d84c0835b115415281ad25c213341ab804506be2dbc137949b0c4e0a6414583892762527c7ef4389854a06b41af949b008a09bc00083710856134a14cc4cd054a06b4970829906ae05541af931108560e2459c89d91ed626e2266c2a509e206b2152c4cd054a1e42266c00117be1a141a282a500021d8c38091bc868b0a940008685068a1e3c97484cd0efe1dbc195477f806e1dfa1a2c685006e00043b783450eff2d8c7f6476f8d0a00dc38582a500024b4c21996110802166c5b18fed054240622cdc99d17c2267c5b28be717b64f6c2cd4763961e0e4c63f4685854a00043c88b16873b4b4c219961108021a12152c2a5073a503c327869f0cd21cca1cec2a5073a1a8a152c2a5000200dc5b18bb709e20f26803853f1f810e7642e8fdf03be10ca152c001073a2c5c3b1878c85374bb4578429987920a641528fd085330a6c14c9018854b0a9414c914c8edb19a45a447698ade0dda3b3c64d0e250c0611283008ec32d2c0388ac68ebf03ac61443dd87ba0f7c162884a8d8314cc2b245a3897212d42d186c08d2318d4348475d83b640da3abc6fd0dbe25ec2b782850ce91d2e09d87f88e8b07740eb90f88cd71c1c335474189561832399c0371fba02945e343878fca1e2209fd457070e315209dc13b027d16f643285bd16510e9e4338fde869b0d3429e83a68e131f943c5470197be31fc33f8c7c8dff0bf451845edaa3e3a8c2f646fb814a4e1c7ee46f78b3a145a16fd38905bd1bd621188e48ddf477c84281d722151bb669b94428dc742340eb91168dbb01cc2f74381a6ea41b46a6432b87020caa2aec62f0c52157236dc7bb03ba29c2363c62f0c521a7a1c0c381188e0e1c58646a5864a31f234ec05d1a491a5ea108c7a8d2b1f643c44261880e09822dbc03b014a2e2ca2685b7123e1a22198c4b5066212e2348c62b0dd510a62148c648d13000461c8ec917bd1a165b28be117ce121c5ed46218dfe13522d3c84505fd12ce2d3859f096517b629e921885fb52c402d94af01d60bf22e0c4ef0ab502ee05d85b980e600322dbc03701290e861d08aac8b5f0e5c3ae4347806e0d1a2d6c00116fd13f600094be86670004199432f80020cba196c0010659115622a84fc87e71e941f9459b847e4aba23ec42510810e363388160830f0e340c3441d805e11f2106c41d0419160620d881a85c30b84637457b849a3132052c001014915e61e08710814f45cc90f914b2446029c910434986920f7a1a2c345168d15ce10d84368acb159429b8cc48acb484c29e90f68abb18d43de428f851e12d21f1c3e30d410a0e39082828a9b3fe415191ee89b7136c31091be8a4714942ae45118ac62c8209fc13f01c113f640a82951b6d0c1e1838c1b1a06304227dcf0927da22b226dd1a520b246fc8d7864700661b549f68f08898324fc3c64455852620521fbcb6b18420fdc608433780a2197c19b41ab829e06aa1f9c34307b90f6626d8c1a86fb14942d64215842a27da139cccf04e633f21a6c581268a0e9a034c7950a9e01a218ccc7f18ca0e14624403789f60c644d480370116095408ed36301ce03a408e8168863f4d8c460847501ce060a171c699063e287a01bc34d0632503c22a800106fa26849a78ad7006e0b8c13d8afe85c700041be89a1006e2b5c18c940f0aae0f6201bc4fb06fa4d3c37e880119aa1cbc01b82e2879f2c3c2918c7a86fb0c64a0780010982144427d83f306fa528c12e8f9b0b124be42a684fd0aae0f3c41d800106fa13041f98319281e))))) (q (q (q (ReplayFast.packedGroup 6 0x13bc0744169819a022c042826f0c562edc088819f03320694399841f101221bc09e85e1069904f612a886f0279047601b86fa8227044408a942081d314140888067039221bc17e80e78f4e4a8a066c2550b8a0474066812301ce03a41d98169007e14d2066c11d1ede00dc1f781830b8a04742bf8041019a17140208001030604747b78255006e0aec1388815022606541b3853504fa55ea066c2ab0226065412a80cd09de085429a41838766047612a8475023a171423a8183039a0d7c089418389f211d42e281832562000401b870126e2095444e858306be0d5c95184a506e21f3c2e191c088eb0eac01b83ef0307060c01b864f0d36199c2e282ab08ea06540a789f70ad511d62e283af02250c7e6468b8483070ebc15d8255063e13e41d782bb04e220542e282550b0605ac1b386c108ea060a360c2550b8a0ebc44e84a5094e0d7c35fc7cf0b93000434e45c588d2095408d80e901ce25c40c145c38b9217142e18b888d3b20fc63f4699893626fc93545c9993617245c146858c9216fe320864524390cde19b91d287e749b41f94337a3a23fcc899833722bd16a612a80d303510fbe000954a86f326e4986822881a703340698798867f022c9a6873281df03bc19f8bc507de2e9a077c0ef19010dd61ba83790ce24db2297c08b006e1a221dcc3ab006e3f720a0c1c9077102de0a080b70b5216fa1f9c3f30c750eee01b83ba88d30ebc01b83ab07464eca1dcc73305fb022ca57931905fa11f43178478839307241dc43f584721dba1a5c46906950f9e1f383f5181d06de0db8c8e84930924297466d80663e7a268c4d105460a5c7e946118dc2023a303c0a52a4610940b045f3834a16da2e6cbe70e9a2f922d5cc4316ea30d42438c3c8b3710ec21e91f4848317942f485eb1ae5042e120810a871b0a2433692dd07190cde14a833685b31a4c16c45978ac61b02202c4051d85114e0d2869c85eb1afc17a4377872e0dda1f0c0b70b550c264dd830880d3004c03441cf839e2c1a0c3c23d030d0cde38b8336871f09541c743cb88a60f2a182ca0707c1080e017830480c3080c0308b828adf0d0c1ee44df99fe50cc54384df190911a667a82a308d21d74835454d831e476a291c48103ba076c813451585fe1cf4112930c8a1b309c3488018804b00943774481a19646740ec905288872dec5c2832914a10e86052873d2a450926122824885eb0bd4614437d95c61df457242f98742405a174c56f117508d631882e906f9017e91c8d4d00bd03d686b8b9901e90096240802483e71f5c17c8225088507ae0f981eb046913ce00b955888ff009c078847e855f0abc38940f792e603cc07b846689b71f5c9d6845489af04047de44d1a03a0a548a741638766058a267c2b50d45133617f8843275512060ed81dd205d105620a89ca88d307640ee90ea88ab173c17c434b8a9a33d4151834a85cb056417244298a2a444220ec00b08390bce13f82f313b90e163bc874e85f703841c24287a15a437c8758fb7164e426a07ac4d1099e03d44fe41f5844a08740ff413785f61f5c17c87e10fb6173c09b8afc83db173c939405f97320a1c336805f09ad03c6078895481c307d40f680e0873b13cc1de4389873a0e221fcc79b0f950d2e88e81d72121036e1a580da879f2cc40388aa2874314e42939004869714c429c834a873b14c429c91cc81b7036c6ac4389a3d614cc8e7430187e60f6c4228300870b004c6ad437b8fb21f843f2808e86ef0e642db434b8a4e482a1a2c3d70da90cfe1f683f91a2d0cee9a191150a5243ea195c7ab0a7e2dc2183c3f7060d0bbe252834c858f31b464c838518a10b067f9810120c10a6e01a802f1f6d029e05382c1008a053c145829a8583029c0b4927f05374ae4129c037046508de4d9810502123e92119c0010b2d07de1b6872c816702cc38140d7802e407a056c19506ce506a053c0a7015a035c160889681af02b415d823303ee029c37284f701ae24d41bb850d058d07de0fb80ad014e13dc3a941f7815a0aec0fb422993b210a20fbd371046502b6056823303ee1a3c34c80a710b2192c36f897b00f60cfc3b440ad84661c9c01b80ad05360c42056c1f70d1e08cc4bd80a71f361a6442c864b0e421c9c33b803708e612bc46b80ad0c1a181c11b821b043e158c00082290902110c62489b918fe27e463241f7814e08cc0fb8253014e08cc42c864b0e421c9c163c93508461b9c36f83770dea15bc240833b0f5a0dec2e6937c83ef21643258721006e1b7c16c81f684a708cc393877f04661c9c0538859006e12bc342860c84670e2405341d38aa217ca06bc859014f035c15d8001014e184401b81d3074e08ac129832b1f962f7a0e9c5ad0d920aec00081d3073a0a7c14982a11fa9074e15d80011f960e720e5ca3b29fa29f20e0c735161d03be5be83f118b5035e05380d704a608ac93f876507421a6429140d7814e035c34c8425083e148a06bc0a7006e074c3928699035a035c0e080ef2a01070605381d30e4a1a640d687830382072a0fbc73d2a0107be00992ba81af029c34c8611006e1c2c21991ad18c658442008345043a1e0c93f81d30e4a1c9c0b0811703de13c406b800116c6166c22a82930a7e3ec206bc0a70d3213c401b80d700022d8c29f8fb483df029c34c92b083a7029c34c83450f0600dc15287210cde) (ReplayFast.packedGroup 6 0x65c0d583b1075e000458b816114fe163476241ab8ec614820cccc7d14fe138463d4197875e3a720b0c061084a107c119406180c21c9c0b081ab0d45058603087270c960abc1d883a90d0e2aec0f089690cca05843d083a08327005c00e809082270eac1d4809480c3018474e83af16f1018625381990226130c08981990ac613641bf806107ca076418e406180c206640c984ed00ce1b940898723032e0e641ca839b06de162c2c387572a01065e251835d040e01840c986e7022613641bf8197035e0d2c18341af800206c20cbc20704e20eac1d68001035e2d8c67a41138226064e03081990326130c24684ff00be0e547ef41938a423f7c0308197072a103c2008c27051a0a2400d88c50d6d01860cc81c900c2044c261406186b2073c0e4872303320d7424f834f03b2128c10386e703260ecc00095010b9a1cf4268812700c1064e5b78017069e0004a8083a70e7a089409388cb0a36064a0ecc3ab075a16320e7c113039306640e484c303920ea40cc860106b2194c1a7854d039e1454a9141cf8ca6309c50983f3074107260e484ff285a21720e4c359032d06660e4819907560d741d984d906fe13dc25186e70af608a4000810e839306641d58bec83330d6424f8198835f2bb45c18b772b0a2e1a0ccc1c906ba13640cc83a9072a0eb49dc800116c62c5c7d48fc11fee075c5768b8316ee51445c3419983920664391835d069e073c5b78013000254045b181af0f122c5c1e441cf83320ec400086e70d390726089819883630e7c5b241af8fb21e4c17f873d044a0f7a0ccc35d035e06c41d483ad000206620d8c3590946081c00080c902d2110a0d7c359094606c47ef81b10ca60a9c305854d043a268a0d5c3ad1fbd06665b18701162e40620cbd2d71fbd06560f6950083272d8c17c41138e46225a044c4d902ce00dc27c8359032e0e54044834f0326060c08980010329064e0b3819701120e540c9824f0775064e27c8197072a059c03f80370002044c57f4089832e0e540b388e301124ab43148037023a09b40c9419782ce01fca4283bc832b01fc5ee8be515f22d945f0924707d22f6c6038f6a832702941648d14832316fc90090fd231e45bc21f86b30af1060e2ef87ce82cf0d740b3416b859e0b2c361917082d305a4a2f86e282d3439c83481d923d5059e15a808482cb1e2434a89790f91058e25d84e482a703541278ad903fd05363e08610827b31ec4d38c64804300841a088c482230004088412198fe31246328567161d044603f8037189231fc63d8b0f003e31f2074c7170659034e13a8c78810b02140888359069e0a9c32983470752129c06a84ad178e084421a9441095e00dc07c800101d204342f68149050e16f4069871d10be30da088c08506b20d3c0908211027a2914a698110827b0a9c0758bc72b621f6c1d2411182420d3c1d48359010a0a9c06a821107b628c401b80f9000203a40868111029254645944121810a0d641a794d3054e048409e80d5075208a209ec4a50f9d048607c80a502222f1c42980af0596291431a956305dd0446143853f066d0436000831f16f503a6000807f006e55e2069c00106262dd41f48c34819b075c83e408b8a3a11b2042cc07010a0d644d84085823e534c1bf807f07620ea41ac834f010a13e42c6808a810b301c08f8f6b09f20212045c22919bd021608f84d9000226e4087407f81a6022c03f881504e2107c399407f819a03540698085019a01fc0c8814d01d2043203fc255022200dc069808b00fe033404285d1081a0e8c0904111819a055408880d282270004260411184aa0444066807f010a17444348153019a103419f40d381a61712074c86301c1034e06a80cd806e033409e80d301d2022c35181131309034e066813d070e03a404580d304aa033409e927d03ca082c40a8423084a0f642b88272828305940d5413d84aa034c074807f028203ac04280cd022607f409e814104aa034c074807f01d60214066811303fa022c4a980eb0dfe048467582c51cc904f6271819a822703a40cb8399028203ac23e81c9027a044a0a0c52f01d104f617e95b0822703a4045825501a64b541dc40e981a6047c074803f029e0f1a074c0d3019a095446081a881a7034c212841f006e03a40458fdc81d3034c212841f006e3f7412a80d3045a03344a440d381a6022c04980d30222022c07480cd04aa044c0b592591f12503c0a04113a9a6034c08880e901160214066825504de18ac3e3811304aa022c042816703fa066c1af80b529360472089c0cd2221034e07480cd04aa06bc069811282770de41c4411381d2033459d40e9875e03a40cb85050756065c1cc8140821f31ec632842b27cd03a6234810f019a09540898193026600fc1b3816301d2129425386be822703342d4846881d30d6c4b540e796d62f0c33f8bc0819b00dc066808b01ce00047b7954a81cf033404580370d46000438080e70afa03a40cf8bb7213e0cec9bc85ec81cf033404580e9033206942c180e70e6603340d2940e81cf022c042825501ce03ac4318463295e29cc1ba40e7811652c403f886f01ce0a3491c86310ce204f42b040e7811652c412a92a301ce04ec1c7894c81d303340d2808b1d0203a47b787090e663a04045808504de37b4313934d274e073c9c340e9819a044c066808b033206942c181692962)) (q (ReplayFast.packedGroup 6 0x1fc15c8231043e108c27c812303b237043848556858f068403f818900460d7c15c85291dd107ee1578425083e25f20f2c35f03420b1c0fd87df044e126425781e4858f0abc212841f059206220f2c7c91f9906860d094d5017a372440a87df084210941ae835f0f96079475d8e871d521ee417683c119750796a6a88150846107c00081e506ca37541768e890f72251a0f2ceab1b8a3a120d0d4d51d420d741af8ed11b8a3bca011c1a1004608c410f84a10429008e1578425083e008c0d0c2cb058e0bbc0f281a10b19079610f82e303ca0bbc3ef82270fca00fc921818d113618ac24a84ab25cd0bbe1d882c7858e2cf438442c785960b1a171c60b093a49f2165c21f09421d02163c2c729660b2c2f8818d03c90b2e3ef87e90462089c3f2819f008612840f284950956226c2d8926b14d50b2603f9522858f20541388b3d05750abe3f48db3055e1fa42418060855f20541388425083e06da146c7df0fca107c30342899ae251f46b64253814a1cbc7ef420da42214b487e40cd819a43f20f7c3e7226d02ce0bb80b282e701fc37c40e38bd6057c3aa820d01c60f142c041458092036ea69806080932edc0b987270e423a040d680490cce13d40f780db12f5012674081ad0c96012401b801d028a0a1c57b4145976e1c9c278937102e61b7c11087d9028a12cc88842218c960884265893f0d4107be0f7846a82e7109420f825281b718d439087850e4e192c292845102e608ac935849701b50a1e1d6950084df00049ef426985561c4a121c2ad0b6d08de1bb8a16807300e40cf8a38833b016c04840ad833a02b2097c8dd042e04bc2a540ad80fe02b2101c2a1267107e61768c3e802f005400b943e83eb193c15a86671e5507ce323834483970ad495841c58e2e18fc00082030c2a0d120e1c2b316f106f600086cc83730acc0b341b78e6654020d5cc39061a29fa02cc0a500b221747ef8a1324e61adc10e947480b3016403f85b726e2047a02ccc27036e129c0fe8447180e00040dc805903560824aa541ab9fba096c0d54059814a04749c3825b00b106e60528bc70d1106de42e8fdf02c2309c34886530a0e00620d5c6bb288257920c7c44d124619b20bfc0a125e24fb49f1416f83860a34053414582de10a2030c2b500c105060a085dd19cd05062098141273a1774253820682834e740a0848d02824e742478141273a492c30285dd082608143e684eb07c105069ce85dd028207e425387ce828317740a281410826063a0a2d39d0bba127c673414188224e7427c8f9b0816492c30285dd096e1b840a0841304090506112847924e6548a07bd4bd27da37f2077c07f110e16da042c1d900760adc60c40838e2a0d12034d42d0ee90086010800114fe2f7c191843318c9008600e80f30ca60d741a78161054e005c5bc826f00261e4c010828924e608940fa83db01de000411b8a7e80930a9c2384021a6ea2de40798425014a49cc2f781f500022df467a802516c614ec4c5401d803a029439e401d8ca6007401d804900420d641a98409014e284c0f94021803a09a4024803b0042029c2198fde8043194c1a7801706010076329842516de136c162801d0fc21f6c422828905ea0d0c20487cb0e8e3dac04283dd024e088c1b092a105f6020c03492e0803b194c26d8b6f084a252c17f81c5004208ac7b58a13003a0d7c0a285131296194c26d8021038a0bfc1158b6f003a0d7c0a28f6b14261aec1e98401080e0d641f282e9043a1a3c15d872f112e14043298907038a3dac251848d09e64e340a0856300022df407b8b81063204f207bcc9b18da0b1c0db401d8ca6136c35d894b038a3dac50982ff0456087400e808507ba0c144d587d9057619d407b890f09e503ce3299371008203cc1438b9d0d7602bc3d08409034e28b423984af079605fa0d3c27d04fe15bc31d40f380824dc432982891eaa03cc01b849b08e6129c25789ad281233540bf82a904fe09ec4bd895b173a49cc0d381aa82ff1cf44a582ff080e280a079c65305123d5402093710dd6129c60b8c270a1a1a44a8486b91756435c25780d9044a08742e780f30fae11cc47b81bd02fe0aa413d89ad07ca069c15784170002072c64f8a891632321c62f8c5319221fc4123815f0bd60e0c0dc8f7e8397000420b832914762a0453c8a85039629ec0af82430bd606e452e42af98ca2ae41908d2c85131bf48ed428793e212bc05280411eaa49cc0f68473043a104c0de427584e250b2139c3b705c509b63fa87ef1941095612a825d2736172212ac39700d6000403f803718fe31f45878c7b0b323122116c5b7023d085603f85b70245082e2bb824513be062a0fec07f0b6d07863db906083b301fc15b85b6839f191443a880b024a4acc31289250da219e43a741b18f9e1f242528c0c832f00dc53640918b6e01fc0484195814a0652030c2ab056e029a00bc6bb010a2dbc00a88c5032e194c1ae8bb716f20d3c5b78017084a00dc030936f0dfa049c16c8af7108e145428d8001082a17320cbc08516de00541a78653032e02145b78015118a0d3c32995091ed62de49b88c06832f2314a8486f31fbd02160d882b3056a0d7404281968393177c1034197856a065a0d8c2b3056a0d743298041173a0d3c0428161012e25644ad8355142506ae0008271046631ec6248c7f161e435c4c59584832f) (q (ReplayFast.packedGroup 6 0x42ec39c82670002191404a8291054e0ad484d90eb0e2e142204ac6ad008219145db92bb21be43ac14d8539010643a425290e480b70acc1ae8359030e07f49c78cde80971264874400f86ba0d641a790bb0e72099c71886450d9240a400782b3007606cc86f80330a7243a4048804b0036015c02e805b21c2426c33081c521ca1134450926701fe117435386af097642b415f828f0342068c04a41c597d6228407f86ad0916438a0d9c00f030f0acc096c6551b2d03fe21e8440801f0d741ac812d06b20d74814800f215a1abc7db802b069e42ec39c82670002191421d8101013253a406b90eb103e1c2c15a864f030d003e1ac835d20523edc07f81b321be10ec015835d06b20d3c85d873904ce00043228101013243ac15a864f001e438c3568f0909f6207c385818790a2195c34f400f8a7243a416982eb001e122c872400f820200ac29c8645259e504c38d88a11156002c007809d024a20a4438842d1112384478b8187065d06ce1ae83591f6e03fc0009029005604040d9906d21c506ce32286ad1e1220a427d891d0e3622dc872849d21d103fe1ae8359077e03fc096d0df1f6e40a401580010202191409690e90922438c27d871b093a4392096c35900021b242da87b502571f3c64040ff86b20d748148fb7069e42ec39c8e2f1c6600043228539031e2284455812510520ce4007812b001204b49f180fb01fe2512014c0290335069e0008d3317bd063615485b700fe34020a1c5d7028505de39983a68047008c22b416d884e01ca0b2c23f07e9053621f859a827f0764654400d806e0032086c15505c902ee31f831a816b074c3bd40b38abe0b7a058c38b05e1023e320838481030b9c36d407b852204fa039c233006e55f200cc0db0e5d005e39781610e550036006808f0d761d7c27c8608801b194ca8480171012003432995090032023c0ec80170f22532403f86bb00e62d541bd85b880e705b40ec879100e602e43e086bb0162532403f814d0dea17040bb81a10a0a01ec8d84019801a01fc2db80b3002e194ca8481cd011e00340ec879100fe00643df818d010201cc19e408183b21e4403f86bb034246c41a386f500f5006632995090a9a003400c9441016a2e7200cc00d0ca6542405980870102153428c801903421aec3af9391002e073404781d90f2201fc26280bb059a26e4187851123b902ee32980b30d76003400b9509010e02042a68519003206847cc875f2722073498680b506ae009408640b58f42021c35d81a7178d006635d875f0d32170423f8f9912ca006483640b3801a128c32995090d76129c00b94c9011e02cc0f282cc816707f404080870a32046497e81cd03b21e443af807f0f4209947b581b311961d2c1ab807b016a043200bc6532a1200340ec808f00fe005c0b285b7055a02cc2a68abd0f421f2a059c4a304a9005e0598409279d0036329800d0176059c00b8b6e817700340e6957d0d76023c0d6875f038a086c174824f04320034a8481cd068e532403f8a2d05e609fc38288cb173a41b408f85c10946019c4dc85190a2201ec8cd400d8d761d7ca64807f07ca07a43299509068e003405d8409029a242c5ce811f09b22d5403d831c83d3096c0e2c9f3023502ce03f85b7055a28b2047c0b3011e03acac740b3942602cc04780eb00fe029417f81e904121ba40e283ee83d3129c059811f01e6023a059ca13011e01fc35d80b300fe16dc07580a505fe090c13d827103b21e2c08840b38dd202ca0f2c07f0b6e0aa451641c5884a1aec179858c80331e842128707027600341a480188117153c045408f811e284a05ac5230902416c0eb90d8811f023c9e783732af9023e04786bb059e02d4ac493ce81670dec485858a811f01fc35d94c9059e023c059825d0b09023ea6486dd0d761f843b5808e836303ac2d341178d76192c06d872129920c2411086690f421cf408b408f8dd21e6c04741a1806e00045ad419b80fe08b20c9c3a90575056e217885c827750b43399442826f193c134411da5a20472091c643083a454a06bc6470805033e01b8a7e815b165411781ac815716dc03f95010b6e01fc01d8d0103260a2c7ef406180c21cc2031d18d22a243ea01fc103062d001e011803f00c6035c00380ad02b5001ea698063283600fc0f3835f11ae035c0d08257000e26fc0f695230dce06c2003c0632836079c0d0825704b2086c1ae80ab007e2904011819b035a0d5c1af88d729e6035c09b82ab000e048ca91813b095e033a091c0f303da4dd49bb87e10cd6048a003d4f301ae4a8c00380a503d9001ea6b8006826f018ca0d81e70342095c1ae80ab007e2904011819b035a09ac46b8137014e548a091c791286a226c27f812283430d7c1ae843100c6506c055803f1482008c0f3819b06ae068407982328343290446b80d7014a07b4a9180cf835a018439884a50275018e1ab835d06be018c27882ab167a033c0a881f103d2008c01f87d10342115c22a40cf80c2413ca91408d811a3202031c35d25a60d7401f8151019e009c01181e903e2018c0f281c5057606da0f2c1e902a207c401180cf06a107160f8802303d205441ab835f007e068406780268343018c4cc85e31295048e3c894a9244e0df41444099805e0712011c2af051a068425781a100fe06240fd802306be07943ef87c9058e0d74210841f0132) (ReplayFast.packedGroup 6 0x2a22007c00f00830a9c1d481b9003a01ca007c359001e0096006811c801f058400283590042056a004c2b3025a0acc2f9800306ba070c0044005800a003c0128145099d0096002800f056a0d641a783ad028a193c4dd81370d8e1bac28a8fdc801f0014001835d12da002665690fc800b0d7400180050f0e04fc32782b50d464cc40048001019e041426b4009856a00249b88f9f204240bc0848295032d00260e59038800b1e1c09f864f056a1a8c39393311f8e429c000829517bd000e3228001001e1edc00480050066000c1eb86d680070094364835d2a320094004800306ba1c5c2458ea2804b1c2c004800f0f6e016c00280330c8a0ad422688a7120644bc3a7400580060d740028001001e0d3c8128009004a071481180b90d8a112c3db86450d920cac29983312066010436b891b1152248c7cf84530e7d01061ae8005004a1c6c81740258012000c002835d091614e481a400986ba002400294d320550026a6980250ac6016c001846f000a0d7400787b700021914364834f06fe42f402090fb009643cc38a86d71226246c48e8919024a209c481874f097216d404090ef08a63ee401581031e2e01d418b800903aa02c470840818c8a1c5436b891912061d3c3b98777122a494448988d3024a099c71d8e37087a19746d688130d521aac47f889311aa15040988aa50e7650ec28582970ad9012e1ae804121f60094001800f00963ee408087170102122c87c404186ba009409f8fb903ea1e1c15a86770ac6016c0018005001e1edc00086c906b20d3c02086a3006e040424582070f9e1d145314041a1de014c85e864521e6020c020874e80ef41b44b2812707a10106081802b0e361b5c489891b123a049440b8827119e01d403b800909d20a5470887f5126100961ae8025030e010474090fa80830d7400787b7004a061c87b805b0002023c49392b30e2e1b5a012c00306ba00947dc848906ba003c0018fbd020a1c6c24880811f85009602d800506ba003c3db80010c8a1b241a7802521ee021487981030082020c3a791110aea15c403a833111a2058a03ac10300562064414807500161b4a041c083124d02161ae85650916000a012c0030912000c002835d001e1edc36483590922081c3e7811f010a00940808a62810b040c566405b86ba0d3c39c805b29a642f202dc61b00020d74322800f0f6e0d3c0028739204a4e8c36c4003800a0d7400787b7000219141a794d30006186c39c86d9204a4e8c85e400386ba1b2400294d3001e1edc000864526f6016c0428003205a440498f88a501074acc38d86d6800702141ae86c9001e1edc00294d326f6016c000864525e2246c4548097031e0d7400787b700021ab4023800529a604fc041894f000600cc81b4097a5e2246c45485330c8a4c7c819408586ba1b2400787b7000a534c9bd805b000219141a7902b217a43c48798e9304ce10fc3569277097a204c48d90ef0cae209c7358fb908a6021411b90a30cbe43ea02dc35d000a534c322805b205a43c40d985332206025c883804b01323eea04bc13f0f0e07d46748fbb21fe05e408089cc80b70d7400294d3001e1edc0008645069e10fc35686d91226246c413805b205642f405082670402204c7dc86570566024c11b90ef01fe427202dc35d0c8a003c3db800529a6000435686d91232240c3a78771122649a46a8891b1152209c959843f06b20d3c1bf805b014205fc04b80bb000617b4604820119d206947d540bb8a66431c86290c91f2633a40d28fb2812f0d3c1ae82b50c9e1a84998865710aa098c133909680b70d74322800f0f6e000435686d91232240c3a78771122649a46a8843f000a0d3c81282670006204c81b8657056a4fda020d0bd038a42ba002c12b0956072c095805b00820d7400780010d920d6425281a306da060c2ec8083038a001488690b7012e156c0d0400586ba0004007805b0256129404181c50e72099c36483590346060c1b6872f00821edc322800521e242bc879843f0d5a025c9268715102606e448c8be3120619ec3a7400586ba0004007805b0256129404186c906b2068c1b6872f008e16d400191010e2a31f2001c43b0e72099c3db86450d5a4bc40e788131226246432c865b24d2240c3a785290eee19ec33c80bb0006001409a8477180a106c1e28da12bfd020e1ae80010c8a0d3c86090c9217a430c35680830a6600bc6ec90c51f66114c85f41c58f6e19143578dfd1226498409281c4839b0f0416e41a38256129402d835d001e1edc000864506fe068c36c891b1152073487d8c091246012c7e241cd80020d74322800f0f6e1b6448a9251069e073430b873921861c543a48680839b191436c89191206274c4e886c910261d3c33d867917ce018464f41a38d921a9c35686af220e44048588715034504ae000800f0f6e0d64364812a838b1ce416141b3a1e214e4882405b86ba0d3c24c849500b6431c29c90bc80b7126424a804106ba016c2f682b52575016e1ae873906b21b2424c87cf091e125400787b7000219dc02d90f30e2a1b5c4899261024a06cc85786af058506ce36281a390a64e8464f405b892a0d7424c8597091e003c3db80010a72442c88b87150dae246c4548f931f86012e15985f2801f003c1ac835d00b6438c24a90df0a72012a04ac71b03e5016e356843f00b6003c1ae8359069e)))) (q (q (ReplayFast.packedGroup 6 0x948049003201a402c7d38fcf09321c543db82a7129a40047ff814d0d5a197403a40298e72099c00181db00420014342802500524024801900d20163e9c24c87150f6e197c800843f0d5a01d642889130da100a639c80030252076c01080050d0a07441a7835d005a0144014921b243a033424c865f053a48040c8843f015e235c56e80f92a4100a600181db0042001434281d1004a0d641a787b700ea486483d849923fe10fc35681cd22da02bc46b8167255a00a431386290c56435c16883bf024e1c4429b8661242a47dc296808b241d01d63db87390252099c0ed865f053a012c0209205093247ec21f86ad00bf2e541f6881280971edc38a8da91212243409292b322a20fb436b401580420014008802500060d648e48ff323a647440168715002a44cc0848316802b00141ac91d10022472401091d30e2a0d3c8bd8003025200947f9802d0d0a0a9c44191c50212005201fc021000a0044012800306b20d3c05e803103ae01047f9917b23a6474408181290e2a00fc89982a7002a12148e24015a472019c1b184bb0ea1004600280250042000c1ac834f29a61a14025805b002a01d403e805f03ae473c8bd91d323a2122c13381290e72471c21f80a10d5a507489982a7002222fc4268ed70cba12ec4f440118252099c43d80111d4a014c1b192392389017e001802529a6012c02d801500ea074401080050d0a0d641a7805f0f9e473c90c918b243641e43db82670e72123c8fe843f0d5a07340e7916b22a2235c1f683e9290a31ca02fc003004a534c025805b002a01d401080050d0a0d641a784a5091641f4830907b20a241c40f082670e7210fc35681cf1d4a45441b183ed1026197c32e904100be41ba03ed0091fe612940eb8fa6802b00c40168015094a402203ac34f06b2000c0108025000a534c025805b0d0a0d7403e91d324364874806918f094a122c133812920fa480421f80a100ea22d4488892d0a6e485c30080810f621ecc041405f854e017c033408386fe08343a680830a9e379c2c14083887e099c80691f900a63a9c32e845f11da12fc401829d0ada202c70840818a6e485c39c852d0e9e48443b885830a86153ca5c91f880fb0d3c1ac800300420014a69804b00b61a141ae807d0f9e473c90c918b0f6e099c39c8081091e47f421f86ad039a073c8b59151077e399431492ad07520232040d1cf20f2081c1738b7c80fb0d3c1ac80030042009400294d300b61a14252848b00fa471c7f9917b23a2418421f80a10d5a099c094873900ea22fc4268ed70cbe197425d89e9226501f6000835900421edc5be8183190101d641b88290296004403680c080d312ec033405b8a7e000a025c53d000501261928bb0800b001415a864f0cce1a841cd923900960eb40348072806b1abc04a4005856a193c956896d0009005601680351f4d0016024800506ba0d640018021056a0054025805b00ea01f404086bf06ba0d640018021004a0ad403e80750aa6158c01b864f069e020c26c8b930b1a4cc41f183ab0a7e01d40e882b90996167c2f08f6b010a075c5f98fa7052a4102042c2c10d15020e1ae83590006008403a81d103ee1e8a040c0050aa20d3c1ac8021056a193c025805b09ee538425c93310c0610dc1ce407d80ea160c27b84b9096a2bdca7740758656075c1ea4049856a012c02d804909ee193c15a80210cc501261ae8359056a0054025803700920eac06581ae8093001415a804b00b61632002c35d069e0d640018025056a193c00a804b00b600dc33b837f15ee1a8440e866500ea0e541d58049197e01f45cf8bc315e62efc002873680fb012401b808100fa15cc288407d82d201f42da83cf168a1d54124876081030c0c5808bfd183e306c0b487550d4901f67fb81d71f5101d6998807500e613341de407595ee4cc41f180730456169a02dc037075a069a025c2b5099e0eb40254057852a2222025c64f026e3f7c28181b100e5012612881fe802b0ad402480152575012611282190c9e0ad40128359069e0d74024804b0e4a10dc02b8787266249fc0db4057844608640d4805707c60ef202bc2190446089c112868d0f0a01f4061911080970ad426786c7044e089411182190c9e0ad41ae87870166140c3e391108093089432782b50042012431a828f03761352024c021097212d42d28227044a193c15a8621051e168c35e862f045e1a82020d07303ae4722012c2b300760ddc9a6809100ae07f4089817680430104012865306b2427c010885d0ca6009484f83590042194c012909f06b2056c143950102e6012496b858c804b05841ac802503720582007c72f0f0e0512004c3ad07561622002cc5914b1000e1ac8003076200249b8800507620eb4007802502c1003e0cd82528013000c1d8805a80070d740048003001e3f1c02590fd005e00148908075221e190439880010546546408482d5214e0a9c5f1404b80060d740078075221e012c0048fc7000a448439882a32a320424255835d00060d64876911f0f9e1ee457481b9185d01d602584a106ba0024001800f1f8e43f401780052242190403a82a70b22429a03ac00f00b70d74001800500123f1c137912080970d740018005001e44840048fc71cc20d6481c800105460404025808900b6127409190fc80b740e4876911f0f9e081c3dc8a9e80970004398811f2a32) (ReplayFast.packedGroup 6 0x432042c01101c1020e00880b481030044141407d80220da203cc01115d50196008806480eb0044337406f8022161a036c0110265018e0008c3914fe0c5463e406182aa261a02fc29f05263ec202dc0110159015e5d98335008101561c88a54809f171c02a404d8dfa10e43418d7a8097000c148804b025a012c02682910b6e013c149914300ae42940cf85332299015e026804f052614fc8a1404f809a0a44025803b0b6e46a405281731296053ca34404d809a0a4402585b70006526c055404d852e0a841488003176e0d7c895853f2131012e026804f1faa0a4c025404f8542012a026c29f0097000c7e5404985ce496a020c00306c100b635388528053014402b40258002184a010c03716b5005615592b08023109420f8072801303e416b84e70bea12ec0d0400588223f7a001d4d30006016c00a40038006012c020864100b600441a7835d0f6e0134002918504ce1ce429e85370ab2481424c91fb087e1ab40e681cf22d245441df8e650c524ab40dc84c30bb6235a002c04b00821c5443080030052012c3db891d112214f400283bf00020ff2002c91324ce016c1a78003004a00a4020804b00221b2c026802d231612648c1887323020d3c02d800300520104025802500221b2c026802d23161edc29691870e2a001401083590a6e4624024854f088a35bc004912700c234c414e81ee805b1c5405e87b7005a190409487390a7a013c031814b02fa017c43089131236247448c8125119e21c448191511d4a13a4273874f07861ff415180e301d1018e3db882f106604949599151077e0f04031405f8e2a00b405e804f062e19043db853d0e7205f402f812522a23a941df83c100c6246c48c88cf120613a43a794771281018e36886a70d5a39948b3849922d5017e39c87150f6e190444688c7122624941fd84e90da21d3c20c83c50d521dcc3bb92db1281013e09487150f6e00b432080fd020e013c0a5817b00e201b402f89091226381c6d4405f8e7204a413387b70c8204948a88ea508320f041e182171056220402f86d11232245448192510e9e2884a32405f8c3a1ab440685fa809f03f439c812904ce1c543db802d0c8220bc4198831106a0494959925112564544368874f08320f141e083c30c2a187435686a90ee61ddc6d4890100de02a42fd404d80961edc00180250082016c0148011000a00841ac834f0972013483987150a6e41dc024807c809b12d401686410f6e1b2c17380f7009a3c1c8c2916902521ce42ae804f10f221d40928835104e223c95989250296031406383fd07fe1b5c3a7817b02fa03ec04e83c50ff61c343b992b6809f02e47a09150809b1c545b68f16804b012c020864100b60044012800306b2534c7f990030f6e1c54026804f1236209c02f82e10e3d017e012805b0082190402594d306b23fcc3db801120061c541a78003009a013c48985b51fc21ce413380bd093201d4800865f087e0b6a027c6d70da20b9c3568fa709324002026c53d2011012ea69802500b60084806804100960d648e987af0052000c29b874d009a2f0c1d683b105460fda026c02100b6485c0018025201a00443a1800506b20d740a985db098601343988fde809b0eb41d5932c8097010402d802900220014012802100060d641ae94d32412403429b8743242e01245e2815302122b32024c36d0306176439484c31782039c5b583ad0091010602d800500420104a69921c8083016c00280250082534c80540418c8a004400286b100b600a40018359069e0d741bf802d0a7a14dca69921923a23c748c692070f6e099c0948739008241ec24c91ff087e1ab40e6916d00961d3c492892b124e049442888352566018c752875b02961b441df83c5078605ec0be870f0e3252ec95b82eb01fa037c02680a301c9012ea69800500b60dfc1ae834f000600a400886b10a6e0d648e89207008241ec322918d0f6e14f490c849923fe07348b69215005a00843b8804b093247fc356918d02521b44489891b024a20d4031814b077e05e4a5d858d2742176c2ec8bd4809700846164041a31a1ce43db8f1d0c8a0b9c78b881f104a20a40928903123a018c752874f24b61b5c1e287550fe61e0435492c88053000ca69853f005100fe39881bc8053000c0e8803f002a076c01080050d0a0044012834f0052462c8289185231a3f848c784990e2a1edc8c186ad0da2244c48d891524ce49a4467925110e6460402084bb00ce449c14e8a2080832cb4273915501f2235a014c003007e00540ed8021000a1a14008835d04ce1ce40148075005a0104904921b243a03348a28499054e253444191f88083004401f81d1002a00a400181db0042001434283590f6e010490c907b2286481c24c82a7129a03d48ff91f7039a12f48b68d5511ae283496883ee808300fc00a87b70006076c1338739002200a403a802d0d960084002868506fe010430a86190cb619640e78ea522a2106c1f683c524b6246c48c881712061d3c0a487770cf623f403c887f009e0daa020c03f002a1edc00181db04ce1ce4008802900ea0d6402f80410546012a02fc003002a076c01080050d0a00441ac805f09321f3c902871500fb1cc46b7405f800604a40e8802506b20d3c03e805f087e053489e82a7129901f6353925710a6235c94c821106f1017e133805e80eb008400286850022)) (q (ReplayFast.packedGroup 6 0x13202dd485003501360008be318a6164c64e401b834e00dc1f74013800204ec4c5400f8522003c009804b003648e40c283ad2bee0e0200dc6b50027003c1488f6f0b6e02941d691ad043a006c00986930d1a13b494286e712de48dc0b882d901160162009c2910026217400dc3ad001e0a4402684ed00350136219815d0dd9006e007942d014a4dd41d6843325a6004c1488f6f0b6e00043b38b63035a016c66683d300360e04a5b81e71395008602f8fb5052a4262009c00f05223dbc2db80ed04b644e2007c00f002616b4009804d006e008202cc291176e029a026c3ad235a087421980130d26003c2d982911ede16dc02686fd26ee32d403b4021800206aa009c00f05223dbc2db8001075a503c42c8433010621745b194a9202a3fac10181df2025003e00780030522584402c400f810a0a447b785b7014a008466d800f0e5e46b43c1868d043601d404092bb176e004c0b74085875a020c39386df0dca2bba041d40f10b213fa03cc64f266101de666805a80cb036c5db403ba7fe00ea006c00d270d01860e0813c80bb06041684057803e29e202ac32d012a0cca024c001008f2c3c63f8c492b0a31ea022cc7b16fa010662d93dd1901001e003812e8077001c4274039800e203a013c00711fd001601c80270822548c00280db12ea5162013c5df000a00e42098ce704d6007413f83f880331bf400c4005800a01142098141008e01240aa824d00c2032c103804112ba513c0df814300762de40138a2b140a01742fe4049800a16dc0d680470282216c048858c808f011420984f103910016023815102b2216c02480390822001408b81948093216c01c81610822094a023c04508260722022c41326e2060a01cc0d50826093c2ef89e5040a03bc9e5401f947615dc122801f007223cc2fc85b50e9a2a342088b7d0b762a143cf8a1c8073007c3aa838b02be1fd42bb883d10fe24cca2a836b2ad6233403582710cee064c532401f8716057c2bb824514fa00e400f883d0a7a062a00fca7d0e9a2a3400f8a850f3e00e42da8245113201541f287ca803f29f401c874d151a15dc12285bb16fa011447981c709b2007c37382a4808b0e2c0af883d10fe062c0a3841300ad00e61c5815f0aee269c9a9820b07ca23cc0a3887f00ad007e2fa8a892a46137c13a801e80430294397814505490046010898a800f534c00880450072011c6fa8f190a7a001c71d40478072011400885390146001c7094039807217ac2f2800109f251b2022c039002202a4252848b1c3a37d46ff86ad1aa249a4489853f1bbe0d7c6f7800124b500e600886330072011430780490d9614fc023818900fe001a024c0110c6612ac01c40458a5212ac36540118022011401cc63d0a7200e2022c011008a14fc01c4045802202a431680450c1e01242fb86450bd6011c09c835f0a560b9c3db8e930c462d4c37b86390a9e071403b86368093534c29986ca808b14a401cd4d30d950046041801100720304a698f18807300440568039008a1274024848b1e0501262f586ad1dae49a4489835f00923b72022c039008a14dc24e8e3a808b127478940398c8a14cc245844e802302b432294d3002200e402285eb091602bc7814045802200e405686450bd614a429f8065091601140578e4480cb180404280650bbe17ac2f385e5091613bc2e98f4b15b62f3405f8e9280cb18042f28d6a808b004401c80791cd2154c0328045147101e63008085027218042f385e502ae03c403c85a11abd02162f585e70bca083c6bf406582721804042806502b203c2032c5eb0bce17942ea8d768073534c04180bd01523c6405280ab096d0046a698083015a191405e80a90f6e02c478c80a31dea00cc2948f791e3212dc0328f39016613e40088dd30616025a008c039033e362c008893a8167179c2f28d1f08f6357a058c5eb0bca18046a780ad09de13b468686010bca2efc63d86cf017e2b82041c5390a4e14f4058808329a63c3a058c5310a72534c7894083815a16d405e808329a602a477e8065096d020e3da85b5017a17ac2f385e529a638ec05d85cb11d223ac9339269123236e474780831dae3c0a041c139010636f401c819f01720d7c1ab85b713ca05ac154826b07960bfa041c0530bd617a477d84611e42198473981370e4a020a057c0011d2502b605480ad29a63c9a056c0a9015a14cc7c840658a9e131c2338241016e181403240ad8c9202a42f385e51b3614a429c8f5d1f023e5c300859d1abd02a605780c30d9602b405980b5015237d40588e3b09463c6469f88b9115e031c2938f0e818f194c36580c71dfa17ac2f48d4308b611644038f2100a6195c73987270d3e0ac46de40c782724c3c2a786310c56119428b84c90469030e05986491b3602a431985390946384a05ac0af016a2382060c533117902ee0ee835f1db902d605784a30d9614cc2fb40b3815e02b43118f030a72128c7a940b1815e02c429f853d09463c62058c53f0d9502be24f8651015e12a431e40afa96a14f402340ad891a02b424986ca815b14e424b863c815714a405185331ef23e1c09c80828153129c25784ad0d9614e431e40a38a7214fc72b409d8c7e012c95340978bd617a468d409585d605b2048c9790f1501f60ec8b6900f9023e0ba8018811b2df411e823b14f9004600881ea811700441c640898022) (q (ReplayFast.packedGroup 6 0x444a4380070002004c052800f130624845e3827d04e24e1c075800d00fe00dc0ec8087048631f46328c81024204447f783e507d608a412e811518b61744162800a8027000400940078002001c009c07f161d001e00780a5178e09f49c380eb1306001c1d88013049e05640448023122e01f466e4013814a003c4c180eb270e2f1c13e800700fe079c005825d0002170c03f800f291603241148060801701b401187590235001e00780a5178e09f40758983001a002c7f1800116fa0524007948b00fe000400181c1000d002e007948b00fe00dc00081d9010e090c63e8c65038248c40038fef0292046408a8b7d12ce17442da83e51a061a5a004c001014a003c4c18c48800f002400390d300161274866400b8012002c86e80070946434a005c009000e434c00584a5204d002e00990db0012001c869800109164344356800a8027003c7408fb5055642640808028801700cc38b81f28013534c2c74007800e4334005864d0012010c813400b800e433426c80168013001c86684d9002e00247408fb48013001c866800b0926437438d81030016001c866849121b2000400490db09b202f42aa802b0c8a1ed43ff90ab0d8a02e41678bb700322a22005d0d10012436c00390cd00ca000405082011042201400490db020601ac09b9099004201446824009800e433426c86770025001e00380090e3a436a004c00921ba006c7da800b002a03cc84c80212882042455f82768017000400490dd00363ed4813810309b2155453f40098e36001e0038fb500124374225800f1d020aa401690da800f002486e8007204e042404c802921b6005484c4009801242ac003902701e65102004c0091f6a006c86e86470d5e000436a891324c2002c86d81f324ba0bac176809f2131002e00d90dd089606340164009800200bc004803521b9002600390270212126c9b880f321a209e4867800921b6005406d81f921310026003902726e20424035867713d601a415d4007800e3ed4081800921b600cc05e84d9023e002c86780252156007c86e8281005212eca6d9098804b009417582ed21320aac5cc401f8002007c3738a888017001c7da80530c92002a00fca1301b6003a005c10322a60a4400740078012436c01980bd08961364714801b21ba191c000810501ae42ac98f81f305ae0a04a0988a11156229430a861f0d521aac25d800b0136499c41492b325220cc406286d7219e435411f87ef08be151c01385490a8a001a004c01f0036002486e401f9f6a040c00082a3024500265f886c911462324321867700121364398801e805b433438a86772132197c01690270096273a016d0990cbe433438a86770096027417b890d05d60bb495990ab005a13f200dc00f014a006c01882b721a6436c39781bc8063128c411401b893e3a0400bc0131f6a00f400b8291033a012a00bc0131f6a436c869871d002e006c3988031092a007c8134031a1ba18fc869871d00024344356924d1d2a24548679251012628841549098803f0414564401ba1b6434c38e8001095a409c08280cf1591005e86d8037037a434a009d0db21a600fc86d90d302120a8c38e8001095a124c81390d101420804410886d00a9003e0008bdf001e016c1938310801f0a64000801f18fa006c3e1801b2b6a0004587801b2b6a00dc00780a5000200c45458c99061a01c42248401188201ec62a84331876004c0af80170cd22c5c99f93c9080a09b2018c01b2b6a00dc0008031150e112402b4031803600dc0528001061a01c40188c3d0892100461984330e6e19dc00b40318036003c0188013806e029426c82a50e5e004c99f40318036003c00d8449014a100461d82712b6a012200fc01b0002007c9dc8b7c803f00ec00f804d003600c412f84f70c1a12bc15240318062006cada800116c629fc00095b5001e2c5c0e880bd061a01644c58c7b001e000402e810b007220b463088f52a1d017610980dd19120e4ca2540398472003c000810b105a23d42ff950f04da00e4b084031803656d4287401f80360004ada8b0f0076013403a8031014a1f8c02f81d1003e0c3402cc00109da4a14a1486c90dce16aa00fc01b001e19dc00095b516c605945458a87003e0e4c3fa8a7912862a0c03c87d48063000401d804d00ea017c00d95b50b6e003c05280770726017453d8a87003e06d43fa8a79072a0164219961107ca2a342b485c7090e1e5c37888ef1eb61b2401888850e560f3426980d716c63fa202ec07500ee0e4c02f8067061a006c0528017072a006c00780a50002262c661805d195e30f42c98c3280bb19a402e876c80cf0c3400d95b50b6e074400780a500024bb402c91ad035a09c410d80670b1601bc04080790e561b244bd85ab050a011a040d611003501de00d95b502ca017c00780011516318464c8c89061a01c406e84dd188200e48d6821d26ee0af44459611194100e60da841906fe579c01c4075ab96006a02fc01b0ac632fc00d80012b6a003c58b403980725452026c00118f900ee000803700fe16dc0268c970cfa000401b804d192e02f427c801b25ae0f9442c8001006e01fc58c823918be06d420c825b042a2e3406c85b50076057c1ca8c52809b000401b8c5f036a01fc58c801b001e32742bb804d017a512464f83f10de10136000803700fe2c6400d800f0b6e096c08f84d928ea) (ReplayFast.packedGroup 4 0x8005290a00060018001001d000eaa98009001d000600180db001201cc37e9459001201cc37e80db112e000400480730dfa036c2d7800b001a1b246408c650fe22df4114808d14fe1b9436f8aef000e136400881052726034a006c0db0e62529c26c80068017002c06d800900e6256c2d6897b04fe0072005c00900e616bc37e8001001a319463d8c8118b6002c3cb83eb00261b240684013a94e0c64087400d801201cc00084d928520042003c319000d0026000800901b600341398b1503c60edc56784b109b21c2c4e189c1008a29fa006c00325a600045678b7d0012000c42c808f09b21c2c00096131386270453f804118f5002600480012aaa31ea004c00d001217d4a5483b50002018c5878c7f000623e428f400d801217d4a5480012912078c10e80a500c62df49399613159e0af4009400987522164b0989ad076a0004031819918f632045be942d26ea003415e84332912222c0048c5a802732044458c5a800f001c5be400d84e2003c000806304f6011a005c24704962a1a002c00500e500262008260800f320463d804f18c9001600780a513062f1c138800500160442002c00f014a260c00480070016522c000800516fa01fc01b8b0f038231f46328c7b02be1fec9b5400ba78a001ea428007001e02945e382711306)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34888 : (runProg 6 (evenMask 217) (s34888,get4 s34888 0) p34888).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H4 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 33] [30] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h24 h36 h42 h58 h82 h86 h88 h90 h100 h102 h122 h128
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u106 := (R u42 Z2136 42)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s34888 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3318,Z6840,(R u1 Z3 1)⟩,⟨Z719,Z4552,Z7746,Z719⟩,⟨(R u90 Z1527 90),Z5244,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2491,Z6074,Z2491,Z2491⟩⟩,⟨⟨Z173,Z3578,Z7016,Z173⟩,⟨Z951,(R Z4791 u86 86),Z951,Z951⟩,⟨(R u102 Z1905 102),(R (R (R Z5381 u36 36) u86 86) u100 100),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2668 u36 36),Z6284,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u24 Z365 24),Z3769,Z7145,(R u24 Z365 24)⟩,⟨Z1181,(R (R Z4927 u36 36) u100 100),Z1181,Z1181⟩,⟨Z2083,Z5629,Z2083,Z2083⟩,⟨(R u127 Z2847 127),Z6538,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z580,Z4104,Z7588,Z580⟩,⟨Z1399,(R Z5083 u86 86),Z1399,Z1399⟩,⟨Z2287,Z5836,Z2287,Z2287⟩,⟨Z3096,Z6667,Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3373,Z6885,(R u65 Z28 65)⟩,⟨(R u79 Z746 79),Z4681,Z7808,(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5276 u36 36) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2521 49),Z6108,(R u49 Z2521 49),(R u49 Z2521 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3632,Z7062,(R u1 Z201 1)⟩,⟨(R u24 Z988 24),Z4827,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u102 Z1963 102),(R Z5417 u86 86),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R Z2697 u100 100),Z6334,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R Z403 u88 88),Z3829,Z7170,(R Z403 u88 88)⟩,⟨(R u24 Z1198 24),Z4954,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u42 Z2138 42),Z5704,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z2886,Z6559,Z2886,Z2886⟩⟩,⟨⟨Z607,(R Z4192 u86 86),Z7641,Z607⟩,⟨Z1427,Z5124,Z1427,Z1427⟩,⟨Z2328,Z5882,Z2328,Z2328⟩,⟨(R u127 Z3154 127),Z6716,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3443,Z6922,(R u82 (R u65 Z67 65) 82)⟩,⟨(R u15 Z763 15),Z4740,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5325 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u58 (R u49 Z2543 49) 58),Z6135,(R u58 (R u49 Z2543 49) 58),(R u58 (R u49 Z2543 49) 58)⟩⟩,⟨⟨(R Z269 u38 38),Z3680,Z7099,(R Z269 u38 38)⟩,⟨Z1046,Z4858,Z1046,Z1046⟩,⟨Z1998,Z5459,Z1998,Z1998⟩,⟨(R u113 Z2743 113),Z6456,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3874,Z7357,(R u65 Z450 65)⟩,⟨(R u90 Z1267 90),Z5008,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u42 Z2158 42),Z5748,(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R u113 Z2955 113),Z6594,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4273 u36 36) u86 86) u100 100),Z7682,(R u79 Z647 79)⟩,⟨Z1452,(R (R Z5154 u36 36) u100 100),Z1452,Z1452⟩,⟨Z2358,Z5994,Z2358,Z2358⟩,⟨Z3212,Z6743,Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3517,Z6982,(R u65 Z127 65)⟩,⟨Z810,Z4766,Z810,Z810⟩,⟨Z1791,(R Z5361 u86 86),Z1791,Z1791⟩,⟨(R u49 Z2610 49),Z6162,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3729,Z7119,(R u15 Z318 15)⟩,⟨(R u24 Z1090 24),Z4898,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2050,Z5507,Z2050,Z2050⟩,⟨(R u102 Z2787 102),Z6498,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u15 Z519 15),Z4004,Z7437,(R u15 Z519 15)⟩,⟨(R (R u90 Z1337 90) u122 122),Z5052,(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨Z2241,(R (R Z5780 u36 36) u100 100),Z2241,Z2241⟩,⟨(R u127 Z3049 127),Z6632,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z694,Z4352,Z7715,Z694⟩,⟨Z1497,(R Z5204 u86 86),Z1497,Z1497⟩,⟨(R Z2397 u106 106),Z6032,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3257 127),Z6808,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3323,Z6844,(R u1 Z7 1)⟩,⟨Z723,(R (R Z4576 u36 36) u100 100),Z7752,Z723⟩,⟨(R u90 Z1533 90),(R (R Z5248 u36 36) u100 100),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2502,Z6079,Z2502,Z2502⟩⟩,⟨⟨Z181,Z3595,Z7020,Z181⟩,⟨(R Z965 u81 81),(R Z4796 u86 86),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u102 Z1951 102),(R Z5395 u86 86),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R Z2672 u36 36),Z6306,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u24 Z372 24),Z3793,Z7153,(R u24 Z372 24)⟩,⟨(R u24 Z1186 24),(R Z4939 u86 86),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2102,Z5652,Z2102,Z2102⟩,⟨Z2855,Z6542,Z2855,Z2855⟩⟩,⟨⟨Z587,(R Z4128 u86 86),Z7592,Z587⟩,⟨Z1403,(R Z5087 u86 86),Z1403,Z1403⟩,⟨(R (R Z2292 u100 100) u106 106),Z5857,(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,⟨(R (R Z3118 u122 122) u128 128),Z6676,(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3380,Z6890,Z35⟩,⟨(R u79 Z750 79),Z4708,Z7833,(R u79 Z750 79)⟩,⟨(R u24 Z1617 24),Z5308,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2526 113),Z6121,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨Z218,Z3639,Z7069,Z218⟩,⟨(R u82 Z999 82),Z4835,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u102 Z1967 102),Z5439,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u49 Z2701 49),Z6402,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3847,Z7332,(R u1 Z414 1)⟩,⟨(R u24 Z1202 24),Z4962,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u58 (R u42 Z2144 42) 58),(R (R Z5712 u36 36) u100 100),(R u58 (R u42 Z2144 42) 58),(R u58 (R u42 Z2144 42) 58)⟩,⟨(R Z2906 u128 128),Z6564,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z613,(R (R Z4216 u36 36) u100 100),Z7649,Z613⟩,⟨(R u90 Z1431 90),Z5134,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2339,Z5954,Z2339,Z2339⟩,⟨(R u127 Z3165 127),Z6726,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3456,Z6936,(R u82 (R u65 Z71 65) 82)⟩,⟨(R u15 Z767 15),Z4748,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5342 u36 36) u86 86) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u58 (R u49 Z2549 49) 58),Z6143,(R u58 (R u49 Z2549 49) 58),(R u58 (R u49 Z2549 49) 58)⟩⟩,⟨⟨(R Z273 u38 38),Z3690,Z7104,(R Z273 u38 38)⟩,⟨Z1065,(R (R Z4865 u36 36) u100 100),Z1065,Z1065⟩,⟨Z2009,Z5463,Z2009,Z2009⟩,⟨Z2753,Z6470,Z2753,Z2753⟩⟩,⟨⟨(R u42 Z472 42),Z3881,Z7381,(R u42 Z472 42)⟩,⟨Z1280,(R (R Z5016 u36 36) u100 100),Z1280,Z1280⟩,⟨Z2204,Z5752,Z2204,Z2204⟩,⟨(R u58 (R u42 Z2968 42) 58),Z6604,(R u58 (R u42 Z2968 42) 58),(R u58 (R u42 Z2968 42) 58)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4296 u86 86),Z7690,(R u79 Z658 79)⟩,⟨Z1468,Z5167,Z1468,Z1468⟩,⟨(R u42 Z2367 42),Z6002,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R (R Z3225 u122 122) u128 128),Z6764,(R (R Z3225 u122 122) u128 128),(R (R Z3225 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨Z139,Z3534,Z6987,Z139⟩,⟨(R u90 (R u82 Z904 82) 90),Z4771,(R u90 (R u82 Z904 82) 90),(R u90 (R u82 Z904 82) 90)⟩,⟨(R Z1814 u100 100),(R Z5367 u86 86),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2624 113),Z6242,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3742,Z7124,(R u79 Z331 79)⟩,⟨(R Z1101 u18 18),Z4902,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R (R Z2056 u36 36) u38 38),Z5596,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u102 Z2796 102),Z6510,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u79 Z544 79),Z4028,Z7446,(R u79 Z544 79)⟩,⟨Z1364,Z5062,Z1364,Z1364⟩,⟨(R u42 Z2246 42),(R (R Z5784 u36 36) u100 100),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u127 Z3057 127),Z6640,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z702,(R (R Z4432 u36 36) u100 100),Z7721,Z702⟩,⟨Z1503,Z5209,Z1503,Z1503⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6052,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3261 127),Z6819,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3351,Z6864,(R u1 Z18 1)⟩,⟨(R u15 Z731 15),Z4628,Z7757,(R u15 Z731 15)⟩,⟨Z1542,(R (R Z5258 u36 36) u100 100),Z1542,Z1542⟩,⟨(R u49 Z2509 49),Z6084,(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R Z190 u100 100),Z3604,Z7031,(R Z190 u100 100)⟩,⟨Z970,Z4801,Z970,Z970⟩,⟨(R u102 Z1955 102),(R Z5409 u86 86),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2682,Z6312,Z2682,Z2682⟩⟩,⟨⟨Z386,Z3800,Z7158,Z386⟩,⟨(R u24 Z1190 24),(R Z4944 u86 86),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2125,Z5661,Z2125,Z2125⟩,⟨(R u24 Z2866 24),Z6548,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨Z593,Z4160,Z7616,Z593⟩,⟨Z1413,(R (R Z5092 u36 36) u100 100),Z1413,Z1413⟩,⟨Z2300,Z5863,Z2300,Z2300⟩,⟨(R (R Z3123 u122 122) u128 128),Z6683,(R (R Z3123 u122 122) u128 128),(R (R Z3123 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3413,Z6895,(R u1 Z40 1)⟩,⟨(R u79 Z754 79),Z4721,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1653 u88 88),Z5312,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2531 113),Z6126,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3645,Z7074,(R u65 Z227 65)⟩,⟨Z1006,(R (R Z4839 u36 36) u100 100),Z1006,Z1006⟩,⟨(R u102 Z1971 102),Z5443,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u49 Z2717 49),Z6412,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3858,Z7341,(R u1 Z426 1)⟩,⟨(R u24 Z1207 24),(R (R Z4981 u36 36) u100 100),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u58 (R u42 Z2148 42) 58),(R (R Z5716 u36 36) u100 100),(R u58 (R u42 Z2148 42) 58),(R u58 (R u42 Z2148 42) 58)⟩,⟨(R (R Z2911 u88 88) u128 128),Z6579,(R (R Z2911 u88 88) u128 128),(R (R Z2911 u88 88) u128 128)⟩⟩,⟨⟨Z617,Z4241,Z7668,Z617⟩,⟨(R u90 Z1435 90),(R (R Z5138 u36 36) u100 100),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2345,Z5960,Z2345,Z2345⟩,⟨(R u58 Z3184 58),Z6732,(R u58 Z3184 58),(R u58 Z3184 58)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3463,Z6961,(R u1 Z91 1)⟩,⟨(R u79 Z787 79),(R Z4752 u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1765,(R Z5348 u86 86),Z1765,Z1765⟩,⟨(R u113 Z2573 113),Z6150,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨Z284,Z3696,Z7110,Z284⟩,⟨(R (R Z1074 u81 81) u86 86),Z4879,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2025,(R (R Z5472 u36 36) u100 100),Z2025,Z2025⟩,⟨(R Z2774 u38 38),Z6478,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u90 Z491 90),Z3886,Z7393,(R u90 Z491 90)⟩,⟨(R u90 Z1317 90),Z5030,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2218,(R (R Z5765 u36 36) u100 100),Z2218,Z2218⟩,⟨Z3018,Z6611,Z3018,Z3018⟩⟩,⟨⟨Z671,(R Z4309 u86 86),Z7694,Z671⟩,⟨Z1481,Z5187,Z1481,Z1481⟩,⟨Z2378,Z6012,Z2378,Z2378⟩,⟨(R u63 Z3233 63),Z6774,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨Z158,Z3551,Z6993,Z158⟩,⟨Z917,Z4781,Z917,Z917⟩,⟨(R Z1892 u38 38),(R Z5371 u86 86),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2635 113),Z6254,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3759,Z7129,(R u79 Z341 79)⟩,⟨Z1167,Z4910,Z1167,Z1167⟩,⟨Z2064,Z5603,Z2064,Z2064⟩,⟨(R u63 Z2815 63),Z6516,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4048,Z7472,(R u79 Z555 79)⟩,⟨Z1376,Z5071,Z1376,Z1376⟩,⟨(R u42 Z2254 42),(R (R Z5788 u36 36) u100 100),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3071,Z6647,Z3071,Z3071⟩⟩,⟨⟨Z708,(R (R Z4476 u36 36) u100 100),Z7728,Z708⟩,⟨Z1510,Z5214,Z1510,Z1510⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6060,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3268 63),Z6827,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3359,Z6875,(R u65 Z23 65)⟩,⟨(R u79 Z742 79),Z4640,Z7763,(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5267,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2516 49),Z6091,(R u49 Z2516 49),(R u49 Z2516 49)⟩⟩,⟨⟨Z194,Z3616,Z7056,Z194⟩,⟨Z978,Z4810,Z978,Z978⟩,⟨(R u102 Z1959 102),(R Z5413 u86 86),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2691,Z6323,Z2691,Z2691⟩⟩,⟨⟨Z397,Z3814,Z7164,Z397⟩,⟨(R u24 Z1194 24),(R Z4949 u86 86),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R Z2133 u106 106),Z5698,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2873,Z6555,Z2873,Z2873⟩⟩,⟨⟨Z600,Z4180,Z7636,Z600⟩,⟨(R u90 Z1423 90),Z5100,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2318,Z5868,Z2318,Z2318⟩,⟨(R u63 Z3140 63),Z6696,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3432,Z6899,(R u65 Z63 65)⟩,⟨(R u15 Z759 15),Z4734,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1657 u88 88) u128 128),(R (R (R Z5317 u36 36) u86 86) u100 100),(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R u113 Z2537 113),Z6130,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3663,Z7080,(R u65 Z239 65)⟩,⟨Z1016,(R (R Z4849 u36 36) u100 100),Z1016,Z1016⟩,⟨(R u102 Z1976 102),Z5452,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u113 Z2732 113),Z6436,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3864,Z7350,(R u65 Z441 65)⟩,⟨(R Z1260 u26 26),Z4991,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u58 (R u42 Z2153 42) 58),Z5742,(R u58 (R u42 Z2153 42) 58),(R u58 (R u42 Z2153 42) 58)⟩,⟨(R u58 (R u49 Z2921 49) 58),Z6587,(R u58 (R u49 Z2921 49) 58),(R u58 (R u49 Z2921 49) 58)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4256 u86 86),Z7674,(R u15 Z634 15)⟩,⟨Z1439,Z5147,Z1439,Z1439⟩,⟨Z2351,Z5986,Z2351,Z2351⟩,⟨(R u58 Z3196 58),Z6738,(R u58 Z3196 58),(R u58 Z3196 58)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3498,Z6977,(R u65 Z116 65)⟩,⟨(R u79 Z791 79),(R (R Z4758 u36 36) u100 100),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1786 u36 36),(R Z5352 u86 86),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2595 49),Z6156,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z300,Z3718,Z7114,Z300⟩,⟨(R u24 Z1080 24),Z4892,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2030,Z5503,Z2030,Z2030⟩,⟨(R Z2778 u38 38),Z6488,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u90 Z502 90),(R Z3987 u86 86),Z7424,(R u90 Z502 90)⟩,⟨(R u90 (R u82 Z1325 82) 90),Z5045,(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨Z2236,(R (R Z5775 u36 36) u100 100),Z2236,Z2236⟩,⟨(R u63 Z3035 63),Z6619,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z689,Z4328,Z7707,Z689⟩,⟨Z1493,(R Z5195 u86 86),Z1493,Z1493⟩,⟨(R u102 Z2388 102),Z6022,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3253 127),Z6781,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3560,Z6997,(R Z165 u36 36)⟩,⟨Z941,(R Z4786 u86 86),Z941,Z941⟩,⟨Z1897,(R (R (R Z5377 u36 36) u86 86) u100 100),Z1897,Z1897⟩,⟨Z2652,Z6272,Z2652,Z2652⟩⟩,⟨⟨Z353,Z3763,Z7133,Z353⟩,⟨(R Z1176 u88 88),(R Z4921 u86 86),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u102 Z2071 102),(R (R Z5613 u36 36) u100 100),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u127 Z2837 127),Z6528,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z565,Z4064,Z7573,Z565⟩,⟨Z1390,(R Z5076 u86 86),Z1390,Z1390⟩,⟨(R Z2267 u36 36),Z5830,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u58 Z3085 58),Z6659,(R u58 Z3085 58),(R u58 Z3085 58)⟩⟩,⟨⟨Z714,Z4536,Z7739,Z714⟩,⟨Z1520,Z5221,Z1520,Z1520⟩,⟨Z2476,Z6066,Z2476,Z2476⟩,⟨(R u63 Z3272 63),Z6835,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3319,Z6841,(R u1 Z4 1)⟩,⟨Z720,(R (R Z4560 u36 36) u100 100),Z7749,Z720⟩,⟨Z1529,Z5245,Z1529,Z1529⟩,⟨Z2493,Z6075,Z2493,Z2493⟩⟩,⟨⟨Z175,Z3579,Z7017,Z175⟩,⟨Z952,(R Z4793 u86 86),Z952,Z952⟩,⟨(R u102 Z1906 102),(R Z5391 u86 86),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2669,Z6286,Z2669,Z2669⟩⟩,⟨⟨Z366,Z3771,Z7147,Z366⟩,⟨(R u24 Z1183 24),Z4934,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R u42 Z2084 42),Z5647,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u127 Z2849 127),Z6539,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z581,Z4108,Z7589,Z581⟩,⟨Z1400,(R Z5084 u86 86),Z1400,Z1400⟩,⟨(R (R Z2289 u100 100) u106 106),Z5853,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3105,Z6668,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3375,Z6886,(R u65 Z30 65)⟩,⟨(R u79 Z747 79),Z4688,Z7823,(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5288,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2522 49),Z6110,(R u49 Z2522 49),(R u49 Z2522 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3633,Z7063,(R u1 Z207 1)⟩,⟨(R u24 Z989 24),(R (R Z4828 u36 36) u100 100),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u102 Z1964 102),Z5431,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R Z2698 u100 100),Z6336,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R Z404 u88 88),Z3830,Z7295,(R Z404 u88 88)⟩,⟨(R u24 Z1199 24),Z4955,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R u58 (R u42 Z2139 42) 58),Z5706,(R u58 (R u42 Z2139 42) 58),(R u58 (R u42 Z2139 42) 58)⟩,⟨Z2888,Z6560,Z2888,Z2888⟩⟩,⟨⟨Z608,Z4196,Z7646,Z608⟩,⟨Z1428,Z5126,Z1428,Z1428⟩,⟨Z2329,Z5915,Z2329,Z2329⟩,⟨(R u127 Z3162 127),Z6719,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3451,Z6923,(R u65 Z68 65)⟩,⟨(R u15 Z764 15),(R (R Z4741 u36 36) u100 100),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5326 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2544 49),Z6136,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R Z270 u38 38),Z3684,Z7100,(R Z270 u38 38)⟩,⟨Z1048,(R (R Z4860 u36 36) u100 100),Z1048,Z1048⟩,⟨Z2001,Z5460,Z2001,Z2001⟩,⟨(R u113 Z2744 113),Z6458,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3875,Z7359,(R u65 Z452 65)⟩,⟨(R u90 Z1268 90),Z5009,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2189,Z5749,Z2189,Z2189⟩,⟨(R u113 Z2956 113),Z6595,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4275 u36 36) u86 86) u100 100),Z7685,(R u79 Z648 79)⟩,⟨Z1453,(R (R Z5155 u36 36) u100 100),Z1453,Z1453⟩,⟨(R u42 Z2360 42),Z5995,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3213,Z6744,Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3521,Z6983,(R u65 Z128 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4767,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1808,(R Z5362 u86 86),Z1808,Z1808⟩,⟨(R u113 Z2621 113),Z6163,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3733,Z7120,(R u15 Z320 15)⟩,⟨(R u24 Z1091 24),Z4899,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R (R Z2051 u36 36) u38 38),Z5508,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2790,Z6499,Z2790,Z2790⟩⟩,⟨⟨(R u15 Z531 15),Z4008,Z7441,(R u15 Z531 15)⟩,⟨Z1341,Z5054,Z1341,Z1341⟩,⟨Z2242,(R (R Z5781 u36 36) u100 100),Z2242,Z2242⟩,⟨(R u127 Z3050 127),Z6635,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z695,Z4356,Z7716,Z695⟩,⟨Z1499,(R Z5205 u86 86),Z1499,Z1499⟩,⟨Z2401,Z6038,Z2401,Z2401⟩,⟨(R u127 Z3258 127),Z6811,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3324,Z6845,(R u1 Z8 1)⟩,⟨(R u15 Z726 15),(R (R Z4580 u36 36) u100 100),Z7754,(R u15 Z726 15)⟩,⟨Z1536,Z5254,Z1536,Z1536⟩,⟨(R Z2503 u128 128),Z6080,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨Z184,Z3596,Z7022,Z184⟩,⟨(R Z966 u81 81),(R Z4797 u86 86),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u102 Z1952 102),(R Z5404 u86 86),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R Z2673 u36 36),Z6308,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨Z375,Z3794,Z7154,Z375⟩,⟨(R u24 Z1187 24),(R Z4940 u86 86),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2109,(R (R Z5653 u36 36) u100 100),Z2109,Z2109⟩,⟨Z2859,Z6543,Z2859,Z2859⟩⟩,⟨⟨Z588,Z4132,Z7593,Z588⟩,⟨Z1404,Z5089,Z1404,Z1404⟩,⟨(R Z2293 u100 100),Z5858,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨(R (R Z3119 u122 122) u128 128),Z6679,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3385,Z6891,(R u1 Z36 1)⟩,⟨(R u79 Z751 79),Z4712,Z7846,(R u79 Z751 79)⟩,⟨(R u24 Z1624 24),Z5309,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u113 Z2527 113),Z6122,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3641,Z7070,(R u65 Z221 65)⟩,⟨(R u82 Z1000 82),Z4836,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u102 Z1968 102),Z5440,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u49 Z2705 49),Z6406,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u1 Z420 1),Z3848,Z7333,(R u1 Z420 1)⟩,⟨(R u24 Z1203 24),Z4963,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u42 Z2145 42),(R (R Z5713 u36 36) u100 100),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R (R Z2907 u88 88) u128 128),Z6570,(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩⟩,⟨⟨Z614,Z4224,Z7650,Z614⟩,⟨(R u90 Z1432 90),Z5135,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2341,Z5955,Z2341,Z2341⟩,⟨(R u127 Z3166 127),Z6727,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨Z88,Z3458,Z6941,Z88⟩,⟨(R u15 Z768 15),Z4749,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1712,(R Z5344 u86 86),Z1712,Z1712⟩,⟨(R u113 Z2568 113),Z6144,(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨Z275,Z3691,Z7107,Z275⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R Z4866 u36 36) u100 100),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2015,(R (R Z5469 u36 36) u100 100),Z2015,Z2015⟩,⟨Z2755,Z6472,Z2755,Z2755⟩⟩,⟨⟨(R Z480 u26 26),Z3882,Z7388,(R Z480 u26 26)⟩,⟨(R Z1287 u81 81),(R (R Z5017 u36 36) u100 100),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2212,(R (R Z5762 u36 36) u100 100),Z2212,Z2212⟩,⟨(R u58 (R u42 Z2971 42) 58),Z6607,(R u58 (R u42 Z2971 42) 58),(R u58 (R u42 Z2971 42) 58)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4300 u86 86),Z7691,(R u79 Z659 79)⟩,⟨Z1470,Z5168,Z1470,Z1470⟩,⟨(R Z2372 u38 38),Z6008,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R (R Z3226 u122 122) u128 128),Z6767,(R (R Z3226 u122 122) u128 128),(R (R Z3226 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨Z141,Z3540,Z6989,Z141⟩,⟨(R u90 (R u82 Z905 82) 90),Z4773,(R u90 (R u82 Z905 82) 90),(R u90 (R u82 Z905 82) 90)⟩,⟨(R Z1815 u100 100),(R Z5368 u86 86),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2632 113),Z6246,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3746,Z7125,(R u79 Z334 79)⟩,⟨Z1129,Z4903,Z1129,Z1129⟩,⟨(R u102 Z2058 102),Z5597,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R Z2801 u86 86),Z6511,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u79 Z545 79),Z4032,Z7449,(R u79 Z545 79)⟩,⟨Z1366,(R (R Z5063 u36 36) u100 100),Z1366,Z1366⟩,⟨Z2248,(R (R Z5785 u36 36) u100 100),Z2248,Z2248⟩,⟨(R u127 Z3061 127),Z6642,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z703,Z4440,Z7723,Z703⟩,⟨Z1504,Z5210,Z1504,Z1504⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6054,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R (R u127 Z3263 127) u128 128),Z6822,(R (R u127 Z3263 127) u128 128),(R (R u127 Z3263 127) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3352,Z6866,(R u65 Z19 65)⟩,⟨(R u15 Z735 15),Z4632,Z7759,(R u15 Z735 15)⟩,⟨(R u90 Z1545 90),Z5264,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2510 49),Z6087,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R Z191 u100 100),Z3613,Z7034,(R Z191 u100 100)⟩,⟨(R u24 Z975 24),Z4802,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u102 Z1956 102),(R Z5410 u86 86),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2684,Z6314,Z2684,Z2684⟩⟩,⟨⟨Z390,Z3810,Z7159,Z390⟩,⟨(R u24 Z1191 24),(R Z4946 u86 86),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2128,Z5662,Z2128,Z2128⟩,⟨Z2870,Z6551,Z2870,Z2870⟩⟩,⟨⟨Z594,Z4168,Z7633,Z594⟩,⟨Z1414,Z5094,Z1414,Z1414⟩,⟨Z2312,Z5864,Z2312,Z2312⟩,⟨Z3124,Z6684,Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3415,Z6896,(R u1 Z42 1)⟩,⟨(R u79 Z755 79),Z4724,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5314 u86 86),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2532 113),Z6127,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3649,Z7075,(R u65 Z232 65)⟩,⟨(R u82 Z1010 82),Z4845,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u102 Z1972 102),Z5446,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u49 Z2719 49),Z6423,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3860,Z7343,(R u65 Z434 65)⟩,⟨(R u24 Z1208 24),Z4988,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u58 (R u42 Z2150 42) 58),Z5726,(R u58 (R u42 Z2150 42) 58),(R u58 (R u42 Z2150 42) 58)⟩,⟨Z2912,Z6580,Z2912,Z2912⟩⟩,⟨⟨Z618,Z4243,Z7670,Z618⟩,⟨(R u90 Z1436 90),Z5144,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2347,Z5966,Z2347,Z2347⟩,⟨(R u58 Z3190 58),Z6735,(R u58 Z3190 58),(R u58 Z3190 58)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3464,Z6971,(R u1 Z92 1)⟩,⟨(R u79 Z788 79),Z4753,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1782,(R Z5349 u86 86),Z1782,Z1782⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6151,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩⟩,⟨⟨(R u102 Z286 102),Z3697,Z7111,(R u102 Z286 102)⟩,⟨(R Z1075 u81 81),Z4880,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2027,Z5484,Z2027,Z2027⟩,⟨Z2775,Z6480,Z2775,Z2775⟩⟩,⟨⟨Z496,Z3958,Z7395,Z496⟩,⟨(R u90 (R u82 Z1319 82) 90),Z5031,(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨Z2219,(R (R Z5766 u36 36) u100 100),Z2219,Z2219⟩,⟨(R u63 Z3024 63),Z6615,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z676,(R Z4311 u86 86),Z7695,Z676⟩,⟨Z1482,Z5189,Z1482,Z1482⟩,⟨(R u102 Z2382 102),Z6015,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3235 63),Z6775,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨Z162,Z3553,Z6994,Z162⟩,⟨Z922,Z4782,Z922,Z922⟩,⟨(R Z1893 u38 38),(R Z5372 u86 86),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2636 113),Z6255,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3760,Z7130,(R u79 Z343 79)⟩,⟨Z1168,(R (R Z4911 u36 36) u100 100),Z1168,Z1168⟩,⟨Z2065,Z5605,Z2065,Z2065⟩,⟨(R u63 Z2824 63),Z6518,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4057 u86 86),Z7479,(R u79 Z556 79)⟩,⟨Z1381,Z5072,Z1381,Z1381⟩,⟨(R u42 Z2255 42),Z5824,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u58 Z3073 58),Z6654,(R u58 Z3073 58),(R u58 Z3073 58)⟩⟩,⟨⟨Z709,Z4504,Z7730,Z709⟩,⟨Z1514,Z5218,Z1514,Z1514⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6062,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3269 63),Z6829,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3363,Z6876,(R u65 Z24 65)⟩,⟨(R u79 Z743 79),Z4648,Z7764,(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5273 u36 36) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2518 49),Z6094,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3618,Z7057,(R u1 Z195 1)⟩,⟨Z979,Z4811,Z979,Z979⟩,⟨(R u102 Z1960 102),(R Z5414 u86 86),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2694 u100 100),Z6326,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R Z400 u88 88),Z3816,Z7165,(R Z400 u88 88)⟩,⟨(R u24 Z1195 24),(R Z4950 u86 86),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R Z2134 u106 106),Z5699,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u24 Z2875 24),Z6556,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z602,Z4188,Z7638,Z602⟩,⟨(R u90 Z1424 90),Z5101,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2319,Z5869,Z2319,Z2319⟩,⟨(R u127 Z3151 127),Z6702,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3433,Z6917,(R u82 (R u65 Z64 65) 82)⟩,⟨(R u15 Z760 15),(R Z4735 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5319 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6131,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩⟩,⟨⟨Z244,Z3665,Z7096,Z244⟩,⟨(R Z1021 u88 88),Z4855,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z1977,Z5453,Z1977,Z1977⟩,⟨(R u113 Z2733 113),Z6450,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3866,Z7351,(R u65 Z446 65)⟩,⟨(R u90 Z1262 90),Z4999,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u42 Z2154 42),Z5743,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u49 Z2932 49),Z6588,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z643,(R Z4264 u86 86),Z7678,Z643⟩,⟨Z1440,(R (R Z5149 u36 36) u100 100),Z1440,Z1440⟩,⟨Z2352,Z5990,Z2352,Z2352⟩,⟨Z3197,Z6740,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3500,Z6978,(R u65 Z117 65)⟩,⟨(R u79 Z792 79),Z4760,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1787 u36 36),(R (R (R Z5353 u36 36) u86 86) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2596 49),Z6158,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3719,Z7115,(R u15 Z308 15)⟩,⟨Z1084,Z4894,Z1084,Z1084⟩,⟨Z2038,Z5504,Z2038,Z2038⟩,⟨(R Z2779 u38 38),Z6494,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R Z507 u106 106),(R Z3988 u86 86),Z7429,(R Z507 u106 106)⟩,⟨(R u90 Z1326 90),Z5048,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2237,(R (R Z5776 u36 36) u100 100),Z2237,Z2237⟩,⟨(R u63 Z3036 63),Z6622,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z690,(R (R Z4332 u36 36) u100 100),Z7709,Z690⟩,⟨Z1494,(R Z5196 u86 86),Z1494,Z1494⟩,⟨(R u102 Z2389 102),Z6023,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3254 127),Z6782,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3561,Z6998,(R Z166 u36 36)⟩,⟨Z948,(R Z4787 u86 86),Z948,Z948⟩,⟨(R u102 Z1899 102),(R (R (R Z5378 u36 36) u86 86) u100 100),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2656,Z6276,Z2656,Z2656⟩⟩,⟨⟨Z354,Z3764,Z7134,Z354⟩,⟨(R Z1177 u88 88),Z4922,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u102 Z2072 102),(R (R Z5614 u36 36) u100 100),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u127 Z2840 127),Z6534,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z567,(R (R Z4084 u36 36) u100 100),Z7578,Z567⟩,⟨Z1392,(R Z5077 u86 86),Z1392,Z1392⟩,⟨Z2274,Z5831,Z2274,Z2274⟩,⟨(R u58 Z3086 58),Z6660,(R u58 Z3086 58),(R u58 Z3086 58)⟩⟩,⟨⟨Z715,Z4540,Z7741,Z715⟩,⟨(R Z1523 u26 26),Z5236,(R Z1523 u26 26),(R Z1523 u26 26)⟩,⟨Z2477,Z6067,Z2477,Z2477⟩,⟨(R u63 Z3273 63),Z6836,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3320,Z6842,(R u1 Z5 1)⟩,⟨Z721,(R (R Z4568 u36 36) u100 100),Z7750,Z721⟩,⟨Z1530,Z5246,Z1530,Z1530⟩,⟨Z2498,Z6076,Z2498,Z2498⟩⟩,⟨⟨Z178,Z3589,Z7018,Z178⟩,⟨Z961,(R Z4794 u86 86),Z961,Z961⟩,⟨Z1911,(R Z5393 u86 86),Z1911,Z1911⟩,⟨(R Z2670 u36 36),Z6298,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u24 Z369 24),Z3773,Z7148,(R u24 Z369 24)⟩,⟨(R u24 Z1184 24),Z4935,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R u42 Z2089 42),Z5650,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u127 Z2850 127),Z6540,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z585,Z4112,Z7590,Z585⟩,⟨Z1401,(R Z5085 u86 86),Z1401,Z1401⟩,⟨(R (R Z2290 u100 100) u106 106),Z5855,(R (R Z2290 u100 100) u106 106),(R (R Z2290 u100 100) u106 106)⟩,⟨Z3106,Z6674,Z3106,Z3106⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3376,Z6888,(R u65 Z32 65)⟩,⟨(R u79 Z748 79),Z4696,Z7824,(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5290,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2524 49),Z6112,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3635,Z7065,(R u1 Z212 1)⟩,⟨Z990,Z4830,Z990,Z990⟩,⟨(R u102 Z1965 102),Z5432,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R Z2699 u100 100),Z6338,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R Z405 u88 88),Z3842,Z7296,(R Z405 u88 88)⟩,⟨(R u24 Z1200 24),(R (R Z4956 u36 36) u100 100),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u42 Z2141 42),Z5707,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z2891,Z6562,Z2891,Z2891⟩⟩,⟨⟨Z611,Z4212,Z7647,Z611⟩,⟨Z1429,Z5127,Z1429,Z1429⟩,⟨Z2330,Z5931,Z2330,Z2330⟩,⟨(R u127 Z3163 127),Z6720,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3452,Z6934,(R u82 (R u65 Z69 65) 82)⟩,⟨(R u15 Z765 15),Z4745,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5340 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u58 (R u49 Z2546 49) 58),Z6139,(R u58 (R u49 Z2546 49) 58),(R u58 (R u49 Z2546 49) 58)⟩⟩,⟨⟨(R Z271 u38 38),Z3686,Z7102,(R Z271 u38 38)⟩,⟨Z1063,(R (R Z4863 u36 36) u100 100),Z1063,Z1063⟩,⟨Z2002,Z5461,Z2002,Z2002⟩,⟨(R u113 Z2745 113),Z6460,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z455,Z3879,Z7360,Z455⟩,⟨(R u90 Z1271 90),Z5010,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2191,Z5750,Z2191,Z2191⟩,⟨(R u113 Z2958 113),Z6602,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4276 u36 36) u86 86) u100 100),Z7688,(R u79 Z656 79)⟩,⟨Z1454,(R (R Z5156 u36 36) u100 100),Z1454,Z1454⟩,⟨(R u42 Z2361 42),Z5998,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨Z3223,Z6745,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3525,Z6985,(R u65 Z129 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4768 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1812 u100 100),(R (R (R Z5363 u36 36) u86 86) u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2622 113),Z6164,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z323,Z3735,Z7121,Z323⟩,⟨(R u24 Z1092 24),Z4900,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R (R Z2052 u36 36) u38 38),Z5587,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u102 Z2791 102),Z6507,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4012 u36 36) u100 100),Z7442,(R u79 Z539 79)⟩,⟨Z1343,(R Z5057 u86 86),Z1343,Z1343⟩,⟨(R u42 Z2243 42),(R (R Z5782 u36 36) u100 100),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u127 Z3051 127),Z6636,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z696,Z4360,Z7718,Z696⟩,⟨Z1500,(R Z5206 u86 86),Z1500,Z1500⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6042,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3259 127),Z6816,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3325,Z6846,(R u1 Z9 1)⟩,⟨(R u15 Z727 15),(R (R Z4584 u36 36) u100 100),Z7755,(R u15 Z727 15)⟩,⟨(R u90 Z1538 90),Z5256,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R Z2504 u128 128),Z6082,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨Z188,Z3598,Z7027,Z188⟩,⟨(R Z967 u81 81),(R Z4798 u86 86),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u102 Z1953 102),(R Z5406 u86 86),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2678,Z6310,Z2678,Z2678⟩⟩,⟨⟨Z380,Z3795,Z7155,Z380⟩,⟨(R u24 Z1188 24),(R Z4941 u86 86),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2121,Z5659,Z2121,Z2121⟩,⟨Z2860,Z6544,Z2860,Z2860⟩⟩,⟨⟨Z590,Z4148,Z7594,Z590⟩,⟨Z1411,Z5090,Z1411,Z1411⟩,⟨(R (R Z2294 u100 100) u106 106),Z5859,(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,⟨(R (R Z3120 u122 122) u128 128),Z6680,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3395,Z6893,(R u1 Z37 1)⟩,⟨(R u79 Z752 79),Z4716,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1629,Z5310,Z1629,Z1629⟩,⟨(R u113 Z2528 113),Z6124,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3642,Z7071,(R u65 Z225 65)⟩,⟨Z1004,Z4837,Z1004,Z1004⟩,⟨(R u102 Z1969 102),Z5441,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u49 Z2706 49),Z6410,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z423 1),Z3849,Z7338,(R u1 Z423 1)⟩,⟨(R u24 Z1205 24),Z4965,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u58 (R u42 Z2146 42) 58),(R (R Z5714 u36 36) u100 100),(R u58 (R u42 Z2146 42) 58),(R u58 (R u42 Z2146 42) 58)⟩,⟨(R (R Z2909 u88 88) u128 128),Z6571,(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩⟩,⟨⟨Z615,Z4236,Z7655,Z615⟩,⟨(R u90 Z1433 90),Z5136,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2342,Z5958,Z2342,Z2342⟩,⟨Z3175,Z6728,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3460,Z6943,(R u1 Z89 1)⟩,⟨(R u79 Z785 79),Z4750,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5346 u86 86),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2570 113),Z6147,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3692,Z7108,(R u102 Z277 102)⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R Z4867 u36 36) u100 100),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2016,(R (R Z5470 u36 36) u100 100),Z2016,Z2016⟩,⟨Z2762,Z6474,Z2762,Z2762⟩⟩,⟨⟨Z486,Z3883,Z7389,Z486⟩,⟨(R u90 Z1315 90),(R (R Z5018 u36 36) u100 100),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2214,(R (R Z5763 u36 36) u100 100),Z2214,Z2214⟩,⟨(R u58 (R u42 Z2977 42) 58),Z6608,(R u58 (R u42 Z2977 42) 58),(R u58 (R u42 Z2977 42) 58)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4304 u86 86),Z7692,(R u79 Z660 79)⟩,⟨Z1471,Z5183,Z1471,Z1471⟩,⟨(R u102 Z2376 102),Z6010,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R Z3227 u128 128),Z6768,(R Z3227 u128 128),(R Z3227 u128 128)⟩⟩⟩,⟨⟨⟨Z146,Z3546,Z6990,Z146⟩,⟨(R u90 (R u82 Z910 82) 90),(R (R Z4774 u36 36) u100 100),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z1817,(R Z5369 u86 86),Z1817,Z1817⟩,⟨(R u113 Z2633 113),Z6248,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3756,Z7126,(R u79 Z335 79)⟩,⟨(R u24 Z1130 24),(R Z4905 u86 86),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u102 Z2059 102),(R (R Z5598 u36 36) u100 100),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2806,Z6512,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z550 79),Z4036,Z7450,(R u79 Z550 79)⟩,⟨Z1369,Z5069,Z1369,Z1369⟩,⟨Z2249,(R (R Z5786 u36 36) u100 100),Z2249,Z2249⟩,⟨(R u127 Z3062 127),Z6643,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z704,Z4452,Z7725,Z704⟩,⟨Z1508,Z5211,Z1508,Z1508⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6056,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3265 63),Z6824,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3353,Z6867,(R u65 Z20 65)⟩,⟨(R u15 Z737 15),Z4636,Z7760,(R u15 Z737 15)⟩,⟨(R Z1550 u86 86),Z5265,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2514 49),Z6088,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R Z192 u100 100),Z3614,Z7053,(R Z192 u100 100)⟩,⟨(R u24 Z976 24),(R (R Z4803 u36 36) u100 100),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u102 Z1957 102),(R Z5411 u86 86),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2686,Z6318,Z2686,Z2686⟩⟩,⟨⟨Z392,Z3811,Z7160,Z392⟩,⟨(R u24 Z1192 24),(R Z4947 u86 86),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R Z2130 u106 106),(R (R Z5668 u36 36) u100 100),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2871,Z6552,Z2871,Z2871⟩⟩,⟨⟨Z595,Z4172,Z7634,Z595⟩,⟨(R u90 Z1421 90),Z5098,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2313,Z5865,Z2313,Z2313⟩,⟨(R u63 Z3127 63),Z6691,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3418,Z6897,(R u1 Z44 1)⟩,⟨(R u79 Z757 79),Z4728,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1655 u128 128),(R Z5315 u86 86),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u113 Z2534 113),Z6128,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3651,Z7077,(R u65 Z237 65)⟩,⟨(R u82 Z1011 82),Z4846,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u102 Z1973 102),Z5450,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u113 Z2727 113),Z6430,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3861,Z7346,(R u65 Z437 65)⟩,⟨Z1235,Z4989,Z1235,Z1235⟩,⟨(R u42 Z2151 42),Z5727,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u58 (R u49 Z2917 49) 58),Z6583,(R u58 (R u49 Z2917 49) 58),(R u58 (R u49 Z2917 49) 58)⟩⟩,⟨⟨(R u15 Z621 15),Z4244,Z7671,(R u15 Z621 15)⟩,⟨Z1437,Z5145,Z1437,Z1437⟩,⟨Z2348,Z5970,Z2348,Z2348⟩,⟨(R u58 Z3194 58),Z6736,(R u58 Z3194 58),(R u58 Z3194 58)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3465,Z6972,(R u1 Z104 1)⟩,⟨(R u79 Z789 79),Z4755,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1783,(R Z5350 u86 86),Z1783,Z1783⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6152,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩⟩,⟨⟨(R u102 Z288 102),Z3713,Z7112,(R u102 Z288 102)⟩,⟨(R u24 Z1078 24),Z4890,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2028,Z5486,Z2028,Z2028⟩,⟨(R Z2776 u38 38),Z6482,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u90 Z497 90),Z3976,Z7413,(R u90 Z497 90)⟩,⟨(R u90 Z1320 90),Z5043,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2223,(R (R Z5767 u36 36) u100 100),Z2223,Z2223⟩,⟨(R u63 Z3025 63),Z6616,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z685,(R Z4312 u86 86),Z7700,Z685⟩,⟨Z1490,Z5191,Z1490,Z1490⟩,⟨(R u102 Z2383 102),Z6018,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3242 63),Z6776,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3557,Z6995,(R Z163 u36 36)⟩,⟨Z934,Z4783,Z934,Z934⟩,⟨(R Z1894 u38 38),(R (R (R Z5374 u36 36) u86 86) u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2645,Z6256,Z2645,Z2645⟩⟩,⟨⟨(R u79 Z344 79),Z3761,Z7131,(R u79 Z344 79)⟩,⟨Z1171,Z4917,Z1171,Z1171⟩,⟨Z2066,Z5606,Z2066,Z2066⟩,⟨(R u63 Z2826 63),Z6519,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4059 u86 86),Z7484,(R u79 Z557 79)⟩,⟨Z1388,(R Z5073 u86 86),Z1388,Z1388⟩,⟨(R u42 Z2258 42),Z5827,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u58 Z3074 58),Z6655,(R u58 Z3074 58),(R u58 Z3074 58)⟩⟩,⟨⟨Z710,(R (R Z4516 u36 36) u100 100),Z7733,Z710⟩,⟨Z1515,Z5219,Z1515,Z1515⟩,⟨Z2454,Z6063,Z2454,Z2454⟩,⟨(R u63 Z3270 63),Z6832,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3366,Z6878,(R u65 Z25 65)⟩,⟨(R u79 Z744 79),Z4676,Z7766,(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5274 u36 36) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2519 49),Z6095,(R u49 Z2519 49),(R u49 Z2519 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3619,Z7058,(R u1 Z199 1)⟩,⟨Z980,Z4812,Z980,Z980⟩,⟨(R u102 Z1961 102),(R Z5415 u86 86),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2695,Z6328,Z2695,Z2695⟩⟩,⟨⟨Z401,Z3817,Z7167,Z401⟩,⟨(R u24 Z1196 24),(R Z4951 u86 86),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2135,Z5701,Z2135,Z2135⟩,⟨(R u24 Z2878 24),Z6557,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨Z604,(R Z4189 u86 86),Z7639,Z604⟩,⟨Z1425,Z5115,Z1425,Z1425⟩,⟨Z2326,Z5870,Z2326,Z2326⟩,⟨(R u127 Z3152 127),Z6703,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3434,Z6920,(R u65 Z65 65)⟩,⟨(R u15 Z761 15),Z4736,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5323 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2541,Z6132,Z2541,Z2541⟩⟩,⟨⟨Z247,Z3666,Z7097,Z247⟩,⟨Z1023,Z4856,Z1023,Z1023⟩,⟨Z1978,(R (R Z5454 u36 36) u100 100),Z1978,Z1978⟩,⟨(R u113 Z2738 113),Z6454,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3868,Z7354,(R u65 Z447 65)⟩,⟨(R u90 Z1264 90),Z5000,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u58 (R u42 Z2155 42) 58),Z5746,(R u58 (R u42 Z2155 42) 58),(R u58 (R u42 Z2155 42) 58)⟩,⟨(R u113 Z2952 113),Z6590,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4268 u86 86),Z7679,(R u79 Z645 79)⟩,⟨Z1445,(R (R Z5152 u36 36) u100 100),Z1445,Z1445⟩,⟨(R u42 Z2354 42),Z5991,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3201,Z6741,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3501,Z6979,(R u65 Z118 65)⟩,⟨(R u79 Z793 79),Z4764,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1788 u36 36),(R Z5359 u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2597 49),Z6159,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3722,Z7116,(R u15 Z309 15)⟩,⟨Z1085,Z4895,Z1085,Z1085⟩,⟨Z2039,Z5505,Z2039,Z2039⟩,⟨Z2781,Z6495,Z2781,Z2781⟩⟩,⟨⟨Z512,Z3992,Z7432,Z512⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5050,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2238,(R (R Z5777 u36 36) u100 100),Z2238,Z2238⟩,⟨(R u63 Z3037 63),Z6623,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z691,Z4340,Z7713,Z691⟩,⟨Z1495,(R Z5197 u86 86),Z1495,Z1495⟩,⟨Z2390,Z6030,Z2390,Z2390⟩,⟨(R u127 Z3255 127),Z6786,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3572,Z6999,(R Z167 u36 36)⟩,⟨Z949,(R Z4788 u86 86),Z949,Z949⟩,⟨(R u102 Z1900 102),(R (R (R Z5379 u36 36) u86 86) u100 100),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2658,Z6280,Z2658,Z2658⟩⟩,⟨⟨Z360,Z3765,Z7135,Z360⟩,⟨(R Z1179 u88 88),Z4924,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2076,(R (R Z5615 u36 36) u100 100),Z2076,Z2076⟩,⟨(R u127 Z2841 127),Z6535,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z576,Z4092,Z7581,Z576⟩,⟨Z1393,(R (R (R Z5078 u36 36) u86 86) u100 100),Z1393,Z1393⟩,⟨Z2275,Z5832,Z2275,Z2275⟩,⟨(R u58 Z3087 58),Z6663,(R u58 Z3087 58),(R u58 Z3087 58)⟩⟩,⟨⟨Z717,Z4544,Z7744,Z717⟩,⟨(R Z1525 u26 26),(R (R Z5237 u36 36) u100 100),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨Z2478,Z6070,Z2478,Z2478⟩,⟨(R u63 Z3274 63),Z6837,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3322,Z6843,(R u1 Z6 1)⟩,⟨Z722,(R (R Z4572 u36 36) u100 100),Z7751,Z722⟩,⟨(R u90 Z1532 90),Z5247,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R Z2501 u128 128),Z6078,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨Z179,Z3591,Z7019,Z179⟩,⟨(R Z964 u81 81),(R Z4795 u86 86),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z1923,(R Z5394 u86 86),Z1923,Z1923⟩,⟨(R Z2671 u36 36),Z6302,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨Z371,Z3774,Z7149,Z371⟩,⟨(R u24 Z1185 24),(R Z4937 u86 86),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R u42 Z2090 42),Z5651,(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R u127 Z2852 127),Z6541,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z586,Z4116,Z7591,Z586⟩,⟨Z1402,(R Z5086 u86 86),Z1402,Z1402⟩,⟨(R Z2291 u106 106),Z5856,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3117,Z6675,Z3117,Z3117⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3378,Z6889,(R (R u65 Z34 65) u81 81)⟩,⟨(R u79 Z749 79),Z4700,Z7825,(R u79 Z749 79)⟩,⟨Z1606,Z5307,Z1606,Z1606⟩,⟨(R u113 Z2525 113),Z6120,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3637,Z7066,(R u1 Z213 1)⟩,⟨(R u82 Z998 82),Z4834,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u102 Z1966 102),(R (R Z5433 u36 36) u100 100),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2700,Z6342,Z2700,Z2700⟩⟩,⟨⟨Z406,Z3845,Z7322,Z406⟩,⟨(R u24 Z1201 24),Z4958,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u58 (R u42 Z2142 42) 58),(R (R Z5709 u36 36) u100 100),(R u58 (R u42 Z2142 42) 58),(R u58 (R u42 Z2142 42) 58)⟩,⟨Z2897,Z6563,Z2897,Z2897⟩⟩,⟨⟨Z612,(R (R Z4213 u36 36) u100 100),Z7648,Z612⟩,⟨Z1430,(R (R Z5128 u36 36) u100 100),Z1430,Z1430⟩,⟨Z2338,Z5943,Z2338,Z2338⟩,⟨(R u127 Z3164 127),Z6721,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3454,Z6935,(R u65 Z70 65)⟩,⟨(R u15 Z766 15),Z4747,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5341 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2547 49),Z6140,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R Z272 u38 38),Z3689,Z7103,(R Z272 u38 38)⟩,⟨Z1064,(R (R Z4864 u36 36) u100 100),Z1064,Z1064⟩,⟨Z2004,Z5462,Z2004,Z2004⟩,⟨Z2750,Z6468,Z2750,Z2750⟩⟩,⟨⟨Z459,Z3880,Z7368,Z459⟩,⟨Z1277,(R (R Z5015 u36 36) u100 100),Z1277,Z1277⟩,⟨Z2203,Z5751,Z2203,Z2203⟩,⟨(R Z2961 u122 122),Z6603,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4292 u86 86),Z7689,(R u79 Z657 79)⟩,⟨Z1466,Z5166,Z1466,Z1466⟩,⟨Z2364,Z5999,Z2364,Z2364⟩,⟨(R (R Z3224 u122 122) u128 128),Z6746,(R (R Z3224 u122 122) u128 128),(R (R Z3224 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3528,Z6986,(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4769,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1813 u100 100),(R Z5365 u86 86),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2623 113),Z6234,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3739,Z7123,(R u79 Z328 79)⟩,⟨Z1096,Z4901,Z1096,Z1096⟩,⟨(R (R Z2053 u36 36) u38 38),Z5595,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u102 Z2793 102),Z6508,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u79 Z543 79),Z4020,Z7445,(R u79 Z543 79)⟩,⟨Z1363,Z5058,Z1363,Z1363⟩,⟨(R u42 Z2245 42),(R (R Z5783 u36 36) u100 100),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u127 Z3056 127),Z6639,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z697,Z4428,Z7720,Z697⟩,⟨Z1502,(R Z5207 u86 86),Z1502,Z1502⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6044,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3260 127),Z6818,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3327,Z6854,(R u1 Z12 1)⟩,⟨(R u15 Z730 15),(R (R Z4588 u36 36) u100 100),Z7756,(R u15 Z730 15)⟩,⟨(R u90 Z1539 90),Z5257,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R Z2505 u128 128),Z6083,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R Z189 u100 100),Z3601,Z7028,(R Z189 u100 100)⟩,⟨(R Z969 u81 81),Z4800,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u102 Z1954 102),(R Z5408 u86 86),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2680,Z6311,Z2680,Z2680⟩⟩,⟨⟨Z383,Z3799,Z7156,Z383⟩,⟨(R u24 Z1189 24),(R (R (R Z4942 u36 36) u86 86) u100 100),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2122,Z5660,Z2122,Z2122⟩,⟨Z2862,Z6547,Z2862,Z2862⟩⟩,⟨⟨Z591,(R (R Z4152 u36 36) u100 100),Z7595,Z591⟩,⟨Z1412,Z5091,Z1412,Z1412⟩,⟨Z2295,Z5860,Z2295,Z2295⟩,⟨(R Z3122 u128 128),Z6682,(R Z3122 u128 128),(R Z3122 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3412,Z6894,(R u1 Z39 1)⟩,⟨(R u79 Z753 79),Z4720,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1644,Z5311,Z1644,Z1644⟩,⟨(R u113 Z2530 113),Z6125,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3644,Z7072,(R u65 Z226 65)⟩,⟨Z1005,Z4838,Z1005,Z1005⟩,⟨(R u102 Z1970 102),Z5442,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u49 Z2707 49),Z6411,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z424 1),Z3854,Z7340,(R u1 Z424 1)⟩,⟨(R u24 Z1206 24),Z4980,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u42 Z2147 42),(R (R Z5715 u36 36) u100 100),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R (R Z2910 u88 88) u128 128),Z6574,(R (R Z2910 u88 88) u128 128),(R (R Z2910 u88 88) u128 128)⟩⟩,⟨⟨Z616,Z4240,Z7662,Z616⟩,⟨(R u90 Z1434 90),Z5137,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨Z2343,Z5959,Z2343,Z2343⟩,⟨Z3177,Z6729,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3462,Z6944,(R u1 Z90 1)⟩,⟨(R u79 Z786 79),Z4751,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5347 u86 86),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6148,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3694,Z7109,(R u102 Z282 102)⟩,⟨(R (R Z1072 u81 81) u86 86),Z4877,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2024,(R (R Z5471 u36 36) u100 100),Z2024,Z2024⟩,⟨Z2768,Z6476,Z2768,Z2768⟩⟩,⟨⟨(R u90 Z488 90),Z3885,Z7392,(R u90 Z488 90)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R (R Z5019 u36 36) u100 100),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2217,(R (R Z5764 u36 36) u100 100),Z2217,Z2217⟩,⟨(R u58 (R Z2987 u26 26) 58),Z6610,(R u58 (R Z2987 u26 26) 58),(R u58 (R Z2987 u26 26) 58)⟩⟩,⟨⟨Z669,(R Z4308 u86 86),Z7693,Z669⟩,⟨Z1478,Z5186,Z1478,Z1478⟩,⟨Z2377,Z6011,Z2377,Z2377⟩,⟨(R (R Z3229 u122 122) u128 128),Z6769,(R (R Z3229 u122 122) u128 128),(R (R Z3229 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨Z147,Z3547,Z6992,Z147⟩,⟨(R (R u82 (R Z913 u81 81) 82) u86 86),Z4780,(R (R u82 (R Z913 u81 81) 82) u86 86),(R (R u82 (R Z913 u81 81) 82) u86 86)⟩,⟨Z1871,(R Z5370 u86 86),Z1871,Z1871⟩,⟨(R u113 Z2634 113),Z6250,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3758,Z7128,(R u79 Z340 79)⟩,⟨Z1155,Z4906,Z1155,Z1155⟩,⟨(R u102 Z2060 102),Z5602,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u63 Z2814 63),Z6514,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4040,Z7451,(R u79 Z551 79)⟩,⟨Z1375,Z5070,Z1375,Z1375⟩,⟨Z2252,(R (R Z5787 u36 36) u100 100),Z2252,Z2252⟩,⟨(R u127 Z3063 127),Z6646,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z705,Z4460,Z7727,Z705⟩,⟨Z1509,(R (R Z5212 u36 36) u100 100),Z1509,Z1509⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6059,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3267 63),Z6826,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3357,Z6870,(R u65 Z21 65)⟩,⟨(R u15 Z741 15),Z4637,Z7761,(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5266,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2515 49),Z6090,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R Z193 u100 100),Z3615,Z7055,(R Z193 u100 100)⟩,⟨(R u24 Z977 24),Z4809,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u102 Z1958 102),(R Z5412 u86 86),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2688,Z6322,Z2688,Z2688⟩⟩,⟨⟨Z394,Z3813,Z7163,Z394⟩,⟨(R u24 Z1193 24),(R Z4948 u86 86),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨(R Z2131 u106 106),(R (R Z5671 u36 36) u100 100),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u24 Z2872 24),Z6554,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z599,Z4176,Z7635,Z599⟩,⟨(R u90 Z1422 90),Z5099,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2315,Z5867,Z2315,Z2315⟩,⟨(R u63 Z3128 63),Z6695,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3420,Z6898,(R u65 Z62 65)⟩,⟨Z758,Z4733,Z758,Z758⟩,⟨(R (R Z1656 u88 88) u128 128),(R Z5316 u86 86),(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R u113 Z2535 113),Z6129,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3661,Z7079,(R u65 Z238 65)⟩,⟨(R u82 Z1012 82),Z4847,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u102 Z1975 102),Z5451,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2731 113),Z6432,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3863,Z7349,(R u65 Z440 65)⟩,⟨(R Z1259 u26 26),Z4990,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u58 (R u42 Z2152 42) 58),Z5731,(R u58 (R u42 Z2152 42) 58),(R u58 (R u42 Z2152 42) 58)⟩,⟨(R u58 (R u49 Z2920 49) 58),Z6584,(R u58 (R u49 Z2920 49) 58),(R u58 (R u49 Z2920 49) 58)⟩⟩,⟨⟨(R u15 Z622 15),Z4252,Z7673,(R u15 Z622 15)⟩,⟨Z1438,Z5146,Z1438,Z1438⟩,⟨(R u42 Z2349 42),Z5982,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u58 Z3195 58),Z6737,(R u58 Z3195 58),(R u58 Z3195 58)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3467,Z6975,(R u65 Z115 65)⟩,⟨(R u79 Z790 79),Z4757,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1784,(R Z5351 u86 86),Z1784,Z1784⟩,⟨Z2594,Z6155,Z2594,Z2594⟩⟩,⟨⟨(R Z294 u86 86),Z3716,Z7113,(R Z294 u86 86)⟩,⟨(R u24 Z1079 24),Z4891,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2029,Z5487,Z2029,Z2029⟩,⟨(R Z2777 u38 38),Z6486,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u90 Z499 90),Z3984,Z7423,(R u90 Z499 90)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z5044,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2229,(R (R Z5774 u36 36) u100 100),Z2229,Z2229⟩,⟨(R u63 Z3030 63),Z6618,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z688,Z4320,Z7703,Z688⟩,⟨Z1491,(R Z5193 u86 86),Z1491,Z1491⟩,⟨Z2384,Z6019,Z2384,Z2384⟩,⟨(R u63 Z3247 63),Z6777,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3559,Z6996,(R Z164 u36 36)⟩,⟨Z940,(R Z4784 u86 86),Z940,Z940⟩,⟨(R Z1896 u38 38),(R (R (R Z5376 u36 36) u86 86) u100 100),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2647,Z6260,Z2647,Z2647⟩⟩,⟨⟨(R u79 Z346 79),Z3762,Z7132,(R u79 Z346 79)⟩,⟨Z1174,Z4918,Z1174,Z1174⟩,⟨(R u102 Z2070 102),Z5607,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u127 Z2834 127),Z6520,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z562,(R Z4060 u86 86),Z7486,Z562⟩,⟨Z1389,(R Z5075 u86 86),Z1389,Z1389⟩,⟨Z2261,Z5828,Z2261,Z2261⟩,⟨(R u58 Z3082 58),Z6656,(R u58 Z3082 58),(R u58 Z3082 58)⟩⟩,⟨⟨Z711,Z4532,Z7738,Z711⟩,⟨Z1516,Z5220,Z1516,Z1516⟩,⟨Z2475,Z6064,Z2475,Z2475⟩,⟨(R u63 Z3271 63),Z6834,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3372,Z6881,(R u65 Z27 65)⟩,⟨(R u79 Z745 79),Z4680,Z7787,(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5275 u36 36) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2520 49),Z6106,(R u49 Z2520 49),(R u49 Z2520 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3620,Z7061,(R u1 Z200 1)⟩,⟨(R u24 Z987 24),Z4826,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u102 Z1962 102),(R Z5416 u86 86),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R Z2696 u100 100),Z6330,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R Z402 u88 88),Z3823,Z7168,(R Z402 u88 88)⟩,⟨(R u24 Z1197 24),Z4953,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R u42 Z2137 42),Z5702,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨Z2880,Z6558,Z2880,Z2880⟩⟩,⟨⟨Z606,(R Z4191 u86 86),Z7640,Z606⟩,⟨Z1426,(R (R Z5117 u36 36) u100 100),Z1426,Z1426⟩,⟨Z2327,Z5872,Z2327,Z2327⟩,⟨(R u127 Z3153 127),Z6713,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3437,Z6921,(R u65 Z66 65)⟩,⟨(R u15 Z762 15),Z4738,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5324 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2542 49),Z6134,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨Z261,Z3670,Z7098,Z261⟩,⟨Z1025,Z4857,Z1025,Z1025⟩,⟨Z1989,Z5456,Z1989,Z1989⟩,⟨(R u113 Z2739 113),Z6455,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3873,Z7356,(R u65 Z449 65)⟩,⟨(R u90 Z1265 90),(R (R Z5002 u36 36) u100 100),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u58 (R u42 Z2156 42) 58),Z5747,(R u58 (R u42 Z2156 42) 58),(R u58 (R u42 Z2156 42) 58)⟩,⟨(R u113 Z2953 113),Z6591,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4272 u86 86),Z7680,(R u79 Z646 79)⟩,⟨Z1447,(R (R Z5153 u36 36) u100 100),Z1447,Z1447⟩,⟨(R u42 Z2355 42),Z5992,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3211,Z6742,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3505,Z6980,(R u65 Z126 65)⟩,⟨(R u79 Z794 79),Z4765,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1789 u36 36),(R Z5360 u86 86),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2598 49),Z6160,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3724,Z7118,(R u15 Z315 15)⟩,⟨Z1086,Z4897,Z1086,Z1086⟩,⟨Z2040,Z5506,Z2040,Z2040⟩,⟨(R u102 Z2782 102),Z6496,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u15 Z518 15),Z4000,Z7434,(R u15 Z518 15)⟩,⟨(R u90 (R u82 Z1331 82) 90),Z5051,(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨Z2240,(R (R Z5779 u36 36) u100 100),Z2240,Z2240⟩,⟨(R u127 Z3045 127),Z6631,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z693,Z4348,Z7714,Z693⟩,⟨Z1496,(R (R (R Z5198 u36 36) u86 86) u100 100),Z1496,Z1496⟩,⟨(R u102 Z2394 102),Z6031,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3256 127),Z6791,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨Z172,Z3575,Z7014,Z172⟩,⟨Z950,(R (R (R Z4789 u36 36) u86 86) u100 100),Z950,Z950⟩,⟨(R u102 Z1901 102),(R (R (R Z5380 u36 36) u86 86) u100 100),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2665,Z6282,Z2665,Z2665⟩⟩,⟨⟨Z364,Z3767,Z7137,Z364⟩,⟨(R Z1180 u88 88),Z4926,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2081 u100 100),Z5626,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u127 Z2846 127),Z6536,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z579,Z4100,Z7586,Z579⟩,⟨Z1394,(R Z5080 u86 86),Z1394,Z1394⟩,⟨Z2278,Z5834,Z2278,Z2278⟩,⟨Z3091,Z6664,Z3091,Z3091⟩⟩,⟨⟨Z718,Z4548,Z7745,Z718⟩,⟨(R Z1526 u26 26),Z5243,(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨Z2479,Z6071,Z2479,Z2479⟩,⟨Z3317,Z6839,Z3317,Z3317⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34888 ok34888)
