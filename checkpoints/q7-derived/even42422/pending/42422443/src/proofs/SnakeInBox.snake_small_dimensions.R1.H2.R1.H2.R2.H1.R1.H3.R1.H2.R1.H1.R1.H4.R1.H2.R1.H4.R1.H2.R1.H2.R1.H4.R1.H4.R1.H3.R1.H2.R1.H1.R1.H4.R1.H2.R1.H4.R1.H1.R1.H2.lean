import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1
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
private def s34588 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326211) (lf 6272640672762163413028) (lf 57349)) (node (lf 303139) (lf 927848737836482614) (lf 1098989367538319434) (lf 303139)) (node (lf 5704818693) (lf 9150404810258172526636) (lf 5704818693) (lf 5704818693)) (node (lf 7852564517) (lf 6272559592575707807752) (lf 7852564517) (lf 7852564517))) (node (node (lf 10268844169) (lf 3178821) (lf 801732000385220646) (lf 10268844169)) (node (lf 102815948431499) (lf 8043465042451602014224) (lf 102815948431499) (lf 102815948431499)) (node (lf 44535523139655) (lf 8264979114614571089974) (lf 44535523139655) (lf 44535523139655)) (node (lf 7449960527) (lf 1044909887320457224) (lf 7449960527) (lf 7449960527))) (node (node (lf 936836693155233928) (lf 3252619) (lf 909824986230259762) (lf 936836693155233928)) (node (lf 92487031319405306755432466) (lf 9150548910053085855760) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1744981) (lf 8855446081551400173658) (lf 1744981) (lf 1744981)) (node (lf 136905641320629) (lf 7305712370893166362636) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 101715094462613) (lf 1008913529116033048) (lf 945864778902454332) (lf 101715094462613)) (node (lf 1107986675685179542) (lf 9150666008041444212760) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 9224371956933029675210) (lf 909828286174543928) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980598971) (lf 7231889370199221420052) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1597575) (lf 3424537) (lf 7453286336677250744356) (lf 1597575)) (node (lf 810742502000967812) (lf 1116999922454822970) (lf 134155183489132) (lf 810742502000967812)) (node (lf 14027382981) (lf 9150593961442522431532) (lf 14027382981) (lf 14027382981)) (node (lf 16040927463) (lf 7231862342004387381256) (lf 16040927463) (lf 16040927463))) (node (node (lf 1155085) (lf 3408207) (lf 8560172046994641551398) (lf 1155085)) (node (lf 33538124898317) (lf 6715389541134645952528) (lf 33538124898317) (lf 33538124898317)) (node (lf 8781650092566125297806) (lf 9298276005921082507318) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856946257) (lf 990906276358258696) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7748434236364146507923) (lf 3359103) (lf 8560199075189475590194) (lf 7748434236364146507923)) (node (lf 31339638579221) (lf 1080947480969052184) (lf 31339638579221) (lf 31339638579221)) (node (lf 14832804037) (lf 1044909887320743944) (lf 14832804037) (lf 14832804037)) (node (lf 9298262528114529304756) (lf 1044912086343712780) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 6107389979) (lf 123156241842204) (lf 127558113624124) (lf 6107389979)) (node (lf 12416622745) (lf 1080959575597105180) (lf 12416622745) (lf 12416622745)) (node (lf 794719) (lf 1044942872669577284) (lf 794719) (lf 794719)) (node (lf 139105067245789) (lf 801722104780570644) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 4630814725) (lf 3244331) (lf 1044925280483246116) (lf 4630814725)) (node (lf 1035927981061849222) (lf 1080980466318344227) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1712265) (lf 7822347324439237607470) (lf 1712265) (lf 1712265)) (node (lf 136905372803303) (lf 8560036922513145774088) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1171471) (lf 3359067) (lf 1098969576329019430) (lf 1171471)) (node (lf 11611226276) (lf 8855220860888101011472) (lf 11611226276) (lf 11611226276)) (node (lf 16174948559) (lf 8265105228598277226574) (lf 16174948559) (lf 16174948559)) (node (lf 7852679251) (lf 7231790286609372577804) (lf 7852679251) (lf 7852679251))) (node (node (lf 99516071190661) (lf 774708755769425936) (lf 120958627577912) (lf 99516071190661)) (node (lf 64324987297813) (lf 7822230218754297856024) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430134471) (lf 1044912086343999500) (lf 14430134471) (lf 14430134471)) (node (lf 9150697582724241866934) (lf 7748569336651822268428) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 270363) (lf 1080971124496269356) (lf 9002920942854914785348) (lf 270363)) (node (lf 137451504222362) (lf 1080980466318344220) (lf 137451504222362) (lf 137451504222362)) (node (lf 15101304993) (lf 1098989367538212938) (lf 15101304993) (lf 15101304993)) (node (lf 2105595) (lf 1044916484390223892) (lf 2105595) (lf 2105595)))) (node (node (node (lf 4765048839) (lf 3424567) (lf 990906278237306916) (lf 4765048839)) (node (lf 7046897701) (lf 1080987068958376032) (lf 7046897701) (lf 7046897701)) (node (lf 1053962173196812426) (lf 8855274923874838855732) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943787) (lf 8560090965708674318344) (lf 16040943787) (lf 16040943787))) (node (node (lf 1187857) (lf 3309923) (lf 882798992701292586) (lf 1187857)) (node (lf 3154485265) (lf 9150422809263519252496) (lf 3154485265) (lf 3154485265)) (node (lf 102158438020456222141603906) (lf 8855419056655101018196) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727597867123) (lf 738667311950757900) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14429642899) (lf 1116999919636250640) (lf 9002956965054864048184) (lf 14429642899)) (node (lf 1499191) (lf 9150512885654113337368) (lf 1499191) (lf 1499191)) (node (lf 1745049) (lf 936838888822538276) (lf 1745049) (lf 1745049)) (node (lf 136905641238713) (lf 6567779561946705330196) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1269903) (lf 1080959579020197934) (lf 8560199086184591867974) (lf 1269903)) (node (lf 1507488) (lf 6715398563727063498796) (lf 1507488) (lf 1507488)) (node (lf 1892515) (lf 134148204101727) (lf 1892515) (lf 1892515)) (node (lf 17249050873) (lf 8560199058696801173524) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 155655) (lf 3293449) (lf 7231871364596804927524) (lf 155655)) (node (lf 1351843) (lf 1008906383028650038) (lf 1044956073788506192) (lf 1351843)) (node (lf 56630687948871) (lf 9150422824656682041388) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638241445) (lf 7231790284410349322248) (lf 15638241445) (lf 15638241445))) (node (node (lf 5033271307) (lf 3293509) (lf 882796790993616934) (lf 5033271307)) (node (lf 8633913991695816810658) (lf 9297843639466133225488) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 61028197523471) (lf 8265069186607118663734) (lf 61028197523471) (lf 61028197523471)) (node (lf 16175194347) (lf 7674728314962298044424) (lf 16175194347) (lf 16175194347))) (node (node (lf 3422724115) (lf 3449251) (lf 1098976173398392882) (lf 3422724115)) (node (lf 102816485367955) (lf 9150593946049359642640) (lf 102816485367955) (lf 102816485367955)) (node (lf 64327135043605) (lf 9298276029010826690656) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028069) (lf 801717706734059532) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 101715631349909) (lf 1135014318682636312) (lf 945866977925742652) (lf 101715631349909)) (node (lf 66524279136309) (lf 810742494416699420) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956382669815962) (lf 107758515421244) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846250171) (lf 7748398204264028389396) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1335443) (lf 3440925) (lf 9002812838871671652388) (lf 1335443)) (node (lf 8412526040113556504708) (lf 981897981551394894) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15638077639) (lf 9298276000423524368428) (lf 15638077639) (lf 15638077639)) (node (lf 16040911047) (lf 8560027915313891016712) (lf 16040911047) (lf 16040911047))) (node (node (lf 1946296333) (lf 3211601) (lf 7674755353052736733222) (lf 1946296333)) (node (lf 3020201997) (lf 7895981161854204739600) (lf 3020201997) (lf 3020201997)) (node (lf 6510223439) (lf 8265105217603160948794) (lf 6510223439) (lf 6510223439)) (node (lf 7584194641) (lf 945830695786921992) (lf 7584194641) (lf 7584194641))) (node (node (lf 15944596496389) (lf 3506559) (lf 8560226096787239862322) (lf 15944596496389)) (node (lf 29140480991253) (lf 6641602569237720039448) (lf 29140480991253) (lf 29140480991253)) (node (lf 14295802005) (lf 666609717040283660) (lf 14295802005) (lf 14295802005)) (node (lf 8121147479) (lf 7674728317161321299980) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698111115) (lf 138551552344092) (lf 134148204101692) (lf 14698111115)) (node (lf 1531963) (lf 1080962874132037660) (lf 1531963) (lf 1531963)) (node (lf 1843423) (lf 909835982755938374) (lf 1843423) (lf 1843423)) (node (lf 1153060609606975708) (lf 7305739396888977145876) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 13221568645) (lf 3391789) (lf 7674728330355460833316) (lf 13221568645)) (node (lf 2617548809) (lf 981902377450422358) (lf 2617548809) (lf 2617548809)) (node (lf 1663051) (lf 7896161322331974303790) (lf 1663051) (lf 1663051)) (node (lf 16175145189) (lf 7231889363602151653384) (lf 16175145189) (lf 16175145189))) (node (node (lf 5301723147) (lf 3490139) (lf 882798990016872490) (lf 5301723147)) (node (lf 11611177100) (lf 7822230214356251344912) (lf 11611177100) (lf 11611177100)) (node (lf 132505178595473) (lf 8855446074954330406990) (lf 132505178595473) (lf 132505178595473)) (node (lf 7718199347) (lf 7748299120674179547148) (lf 7718199347) (lf 7718199347))) (node (node (lf 954862087250813074) (lf 878297594512916496) (lf 7674728341350577111096) (lf 954862087250813074)) (node (lf 134702591025331) (lf 8855256894083166552088) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804116164807) (lf 882786897200971796) (lf 135804116164807) (lf 135804116164807)) (node (lf 13872528070710259515496) (lf 9002947933666353479692) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 221207) (lf 819750800632234030) (lf 936856481880997956) (lf 221207)) (node (lf 33539064438813) (lf 1008923970718318620) (lf 33539064438813) (lf 33539064438813)) (node (lf 942181) (lf 114356457824336) (lf 942181) (lf 942181)) (node (lf 2056439) (lf 7453367392674450538516) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13355786375) (lf 3359035) (lf 9002956954059747770404) (lf 13355786375)) (node (lf 860169) (lf 1117024662070427760) (lf 860169) (lf 860169)) (node (lf 5436432397) (lf 8855364995867386429492) (lf 5436432397) (lf 5436432397)) (node (lf 1126030764498567338) (lf 7231952413996934955016) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1140957193) (lf 3178861) (lf 8560226092389193351210) (lf 1140957193)) (node (lf 7583686673) (lf 8265069165716397735952) (lf 7583686673) (lf 7583686673)) (node (lf 102158438020456222074355730) (lf 9150666041026793046100) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727597867061) (lf 7231871351402665394188) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7896026202252887867526) (lf 783715955561054232) (lf 1044936275868319800) (lf 7896026202252887867526)) (node (lf 93696104730989123407855638) (lf 9150539907251877609496) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1117015867253227672) (lf 1098968476817285156) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16712016057) (lf 7674584206371291693076) (lf 16712016057) (lf 16712016057))) (node (node (lf 2214830105) (lf 1135014320159031342) (lf 8560226109981379395658) (lf 2214830105)) (node (lf 17181376672) (lf 8264925065921484406828) (lf 17181376672) (lf 17181376672)) (node (lf 1990819) (lf 6567671468958578475016) (lf 1990819) (lf 1990819)) (node (lf 17249018097) (lf 990906277163565076) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 1106053) (lf 3457297) (lf 8560036937906308562980) (lf 1106053)) (node (lf 1351717) (lf 1135014320695902262) (lf 9003056057440805912656) (lf 1351717)) (node (lf 12027736550504384708614) (lf 8265096202707324796972) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1099005867796758692) (lf 990873291008933896) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 10403029131) (lf 3227975) (lf 120957419618342) (lf 10403029131)) (node (lf 1417261) (lf 954842291477118992) (lf 1417261) (lf 1417261)) (node (lf 131405666967755) (lf 8043744286519220420662) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040943823) (lf 882780301003620360) (lf 16040943823) (lf 16040943823))) (node (node (lf 10403094675) (lf 3219847) (lf 882803390747803698) (lf 10403094675)) (node (lf 133603213631667) (lf 774702701744455704) (lf 133603213631667) (lf 133603213631667)) (node (lf 14295916741) (lf 738665112055087112) (lf 14295916741) (lf 14295916741)) (node (lf 139104664461525) (lf 990893082486964236) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12416393365) (lf 107214463729692) (lf 1098989367538040892) (lf 12416393365)) (node (lf 3825639449) (lf 1008900880973791260) (lf 3825639449) (lf 3825639449)) (node (lf 139103322218709) (lf 7248273468) (lf 139103322218709) (lf 139103322218709)) (node (lf 68727732084797) (lf 9002776801278559600660) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 1409359877) (lf 3440927) (lf 7674674287159932289060) (lf 1409359877)) (node (lf 6912663591) (lf 1080977173353726030) (lf 6912663591) (lf 6912663591)) (node (lf 15637995657) (lf 9150395804158429397038) (lf 15637995657) (lf 15637995657)) (node (lf 15503777959) (lf 6567788562548890320904) (lf 15503777959) (lf 15503777959))) (node (node (lf 95117487743115) (lf 3195219) (lf 8560226090190170095654) (lf 95117487743115)) (node (lf 7315234829) (lf 9150359758868735950864) (lf 7315234829) (lf 7315234829)) (node (lf 53331750412305) (lf 9298167921729048674362) (lf 53331750412305) (lf 53331750412305)) (node (lf 141303419314385) (lf 1098999264485212168) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 46732801187861) (lf 95668450910254) (lf 945853785531105330) (lf 46732801187861)) (node (lf 33538930286613) (lf 8855211858086892765208) (lf 33538930286613) (lf 33538930286613)) (node (lf 134705007206549) (lf 828739303625916428) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712130791) (lf 882782500026875916) (lf 16712130791) (lf 16712130791))) (node (node (lf 33537319477269) (lf 878304193461829676) (lf 990900782826569796) (lf 33537319477269)) (node (lf 94905178124558541550665754) (lf 1116992771199516700) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843297) (lf 1044943972181205062) (lf 1843297) (lf 1843297)) (node (lf 1056887) (lf 990893083023835156) (lf 1056887) (lf 1056887)))) (node (node (node (lf 11074183301) (lf 3162419) (lf 882795694166409252) (lf 11074183301)) (node (lf 860199) (lf 1080981571400237142) (lf 860199) (lf 860199)) (node (lf 58829174300683) (lf 9298113871936450363438) (lf 58829174300683) (lf 58829174300683)) (node (lf 7449976939) (lf 765686710691774472) (lf 7449976939) (lf 7449976939))) (node (node (lf 9731956871) (lf 3440993) (lf 1044928579018129450) (lf 9731956871)) (node (lf 91277957943849737030778894) (lf 9150395787665754980368) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 132506252353681) (lf 9298239990318203011150) (lf 132506252353681) (lf 132506252353681)) (node (lf 16443662515) (lf 9002677717688710758412) (lf 16443662515) (lf 16443662515))) (node (node (lf 1237015) (lf 878304191582781456) (lf 882806689282687032) (lf 1237015)) (node (lf 101716973625493) (lf 8264979098121896673304) (lf 101716973625493) (lf 101716973625493)) (node (lf 1843415) (lf 945837291984273428) (lf 1843415) (lf 1843415)) (node (lf 13872528070710259417144) (lf 1044956069225103372) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 778263) (lf 927848737299611694) (lf 945863681135755332) (lf 778263)) (node (lf 68723570810909) (lf 1008926169741606940) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892581) (lf 115455969452114) (lf 1892581) (lf 1892581)) (node (lf 1153058960071049438) (lf 8560172037099036901396) (lf 1153058960071049438) (lf 1153058960071049438)))) (node (node (node (lf 13355901063) (lf 3522875) (lf 9003056033251550101540) (lf 13355901063)) (node (lf 32438613270539) (lf 6346364587667236257808) (lf 32438613270539) (lf 32438613270539)) (node (lf 7315529797) (lf 8043744285419708792884) (lf 7315529797) (lf 7315529797)) (node (lf 7584194605) (lf 990893082218528776) (lf 7584194605) (lf 7584194605))) (node (node (lf 79724190736521) (lf 3211631) (lf 1044956071238369322) (lf 79724190736521)) (node (lf 925713) (lf 7896161305839299887120) (lf 925713) (lf 925713)) (node (lf 120410819158163) (lf 8855419057754612645974) (lf 120410819158163) (lf 120410819158163)) (node (lf 112434676557187077582389332) (lf 9002758782482003574796) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 18143619751945) (lf 878304192119652376) (lf 936856480001851452) (lf 18143619751945)) (node (lf 101717107957911) (lf 8855401009271242670104) (lf 101717107957911) (lf 101717107957911)) (node (lf 12765696389844702937114) (lf 97860763222066) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 8389615707) (lf 747678906030800916) (lf 8389615707) (lf 8389615707))) (node (node (lf 6509830169) (lf 954862082686615587) (lf 8560235117180634153034) (lf 6509830169)) (node (lf 614467) (lf 7822230229749414133804) (lf 614467) (lf 614467)) (node (lf 7315726437) (lf 7453115184498247565320) (lf 7315726437) (lf 7315726437)) (node (lf 2105569) (lf 990907376675209236) (lf 2105569) (lf 2105569))))) (node (node (node (node (lf 1597573) (lf 3293461) (lf 8560054952304818077732) (lf 1597573)) (node (lf 88255274414894044026257412) (lf 981891933633462330) (lf 9003056058540317540434) (lf 88255274414894044026257412)) (node (lf 13893165191) (lf 8265105209906579554348) (lf 13893165191) (lf 13893165191)) (node (lf 7047274535) (lf 6125057697579801018376) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624270987) (lf 3162443) (lf 7453367402570055188518) (lf 13624270987)) (node (lf 7315234859) (lf 1116971880478375952) (lf 7315234859) (lf 7315234859)) (node (lf 131405532717199) (lf 8855446061760190873654) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040714415) (lf 8560199052099731406856) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161207443) (lf 3441021) (lf 990900781618610226) (lf 14161207443)) (node (lf 8929043885775664726162) (lf 927825091356753944) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134705007206611) (lf 909801897895477256) (lf 134705007206611) (lf 134705007206611)) (node (lf 9298276040563618513108) (lf 891789696731414540) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 6789122479188201341064) (lf 116561319460892) (lf 1098992666072973372) (lf 6789122479188201341064)) (node (lf 12416639157) (lf 810743593928343580) (lf 12416639157) (lf 12416639157)) (node (lf 138553499295962) (lf 909834883244310596) (lf 138553499295962) (lf 138553499295962)) (node (lf 14020102025499227619436) (lf 7674647256766074994708) (lf 14020102025499227619436) (lf 14020102025499227619436)))) (node (node (node (lf 2483134469) (lf 3260709) (lf 882795691481989156) (lf 2483134469)) (node (lf 127005338427527) (lf 963886881576763476) (lf 127005338427527) (lf 127005338427527)) (node (lf 1908933) (lf 8855256906177794457646) (lf 1908933) (lf 1908933)) (node (lf 8121032807) (lf 7453232278088559411208) (lf 8121032807) (lf 8121032807))) (node (node (lf 774698310208405636) (lf 3424597) (lf 1044956070969933862) (lf 774698310208405636)) (node (lf 59927477723149) (lf 6862972500923845558288) (lf 59927477723149) (lf 59927477723149)) (node (lf 7583965201) (lf 7896161339924160348238) (lf 7583965201) (lf 7583965201)) (node (lf 140753663541456) (lf 6272559594774731063308) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 83418980840616371454885892) (lf 123158389325859) (lf 1098999267303784498) (lf 83418980840616371454885892)) (node (lf 64325255864341) (lf 7600842268271616311320) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426781003847) (lf 909804096918732812) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577880247) (lf 990902978091761676) (lf 16577880247) (lf 16577880247))) (node (node (lf 10478020867438799962132) (lf 1008900885470511148) (lf 7748542345840383574084) (lf 10478020867438799962132)) (node (lf 138001260109995) (lf 1116994970222805020) (lf 138001260109995) (lf 138001260109995)) (node (lf 12987084341976450596896) (lf 945866978798223434) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 1007711) (lf 882786895388966932) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1006706695) (lf 3326259) (lf 990902979702374436) (lf 1006706695)) (node (lf 466981) (lf 1080983770423492698) (lf 466981) (lf 466981)) (node (lf 120410416439435) (lf 9298167915131978907694) (lf 120410416439435) (lf 120410416439435)) (node (lf 7449960523) (lf 7453286321284087955464) (lf 7449960523) (lf 7449960523))) (node (node (lf 13892706443) (lf 3539297) (lf 7674728333653995716650) (lf 13892706443)) (node (lf 130853629149350) (lf 8855256889685120040976) (lf 130853629149350) (lf 130853629149350)) (node (lf 63227757764691) (lf 8855401042256591503444) (lf 63227757764691) (lf 63227757764691)) (node (lf 16846315699) (lf 7231862344203410636812) (lf 16846315699) (lf 16846315699))) (node (node (lf 10268893331) (lf 981891930814890000) (lf 990906279579484216) (lf 10268893331)) (node (lf 1098979476296319140) (lf 7822347312344609701912) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1761433) (lf 1098959680724262932) (lf 1761433) (lf 1761433)) (node (lf 136905775456441) (lf 9003056020057410568204) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1319063) (lf 981891932828155950) (lf 1044942872938086468) (lf 1319063)) (node (lf 11658900734476825231388) (lf 1117024657037197340) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 1876131) (lf 14764834911) (lf 1876131) (lf 1876131)) (node (lf 8658067553) (lf 9002902902068126203924) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1677860873) (lf 3309885) (lf 8560054953404329705510) (lf 1677860873)) (node (lf 90068884532266470469812234) (lf 6862873421732043227152) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1495239061718728716) (lf 9150593965840568942644) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 7584211051) (lf 882780298319200264) (lf 7584211051) (lf 7584211051))) (node (node (lf 114909770817677) (lf 3178869) (lf 828760191998033970) (lf 114909770817677)) (node (lf 63225878454323) (lf 9298113855443775946768) (lf 63225878454323) (lf 63225878454323)) (node (lf 8043744303020015894674) (lf 9150593984532266614870) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 112434676543674628493180980) (lf 8560054939110678544396) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10330428900450345598996) (lf 963859940656201752) (lf 107759387836476) (lf 10330428900450345598996)) (node (lf 135801968418983) (lf 9150566928849641881624) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003542139083) (lf 120958225211442) (lf 138003542139083) (lf 138003542139083)) (node (lf 8255135803) (lf 8560036929110215540756) (lf 8255135803) (lf 8255135803))) (node (node (lf 1319057) (lf 1116991674574110772) (lf 120959835930698) (lf 1319057)) (node (lf 1663171) (lf 9297969755648862617644) (lf 1663171) (lf 1663171)) (node (lf 7852630117) (lf 630578721870413832) (lf 7852630117) (lf 7852630117)) (node (lf 3219847) (lf 1098999265290518548) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 90117) (lf 3178761) (lf 6567788577942053109796) (lf 90117)) (node (lf 319523) (lf 954870335600754742) (lf 990907380701741136) (lf 319523)) (node (lf 11953940565910645915652) (lf 9297978762848117375020) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6778560549) (lf 6567707497755597504520) (lf 6778560549) (lf 6778560549))) (node (node (lf 684626317392527492) (lf 3195205) (lf 828753594928267302) (lf 684626317392527492)) (node (lf 129205167038635) (lf 8264825971336519286800) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535523106831) (lf 8855274924974350483510) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449927759) (lf 74774038937608) (lf 7449927759) (lf 7449927759))) (node (node (lf 936836693155217544) (lf 3375481) (lf 936846584397135922) (lf 936836693155217544)) (node (lf 102816619602099) (lf 9298122862643030704144) (lf 102816619602099) (lf 102816619602099)) (node (lf 64327135158341) (lf 9150593986731289870426) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664576213) (lf 7453286323483111211020) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10268893333) (lf 1080971123154092056) (lf 120959567183932) (lf 10268893333)) (node (lf 1107986125593821334) (lf 9298239960631389061144) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8191345281055680184474) (lf 120958627864632) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846315739) (lf 7305676346494193844244) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 1204363) (lf 3490073) (lf 7674647265562168016932) (lf 1204363)) (node (lf 1026919682631049378) (lf 1135014320964337722) (lf 1099005860212736104) (lf 1026919682631049378)) (node (lf 1630405) (lf 9298167914032467279916) (lf 1630405) (lf 1630405)) (node (lf 16577798375) (lf 7453223270889304653832) (lf 16577798375) (lf 16577798375))) (node (node (lf 1140957195) (lf 3457359) (lf 882796793678037030) (lf 1140957195)) (node (lf 59927477723179) (lf 6862963493724590800912) (lf 59927477723179) (lf 59927477723179)) (node (lf 8781650092566125265038) (lf 8265069188806141919290) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584211053) (lf 8560226073697495678984) (lf 7584211053) (lf 7584211053))) (node (node (lf 1220629) (lf 3383707) (lf 909824988512075826) (lf 1220629)) (node (lf 33538661834789) (lf 1116976278524887064) (lf 33538661834789) (lf 33538661834789)) (node (lf 16443482325) (lf 74774039224328) (lf 16443482325) (lf 16443482325)) (node (lf 9298276040562678857908) (lf 76973062193164) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 12550627475) (lf 123158389325852) (lf 14764834876) (lf 12550627475)) (node (lf 16711622837) (lf 1135002771930857500) (lf 16711622837) (lf 16711622837)) (node (lf 778331) (lf 107759387836479) (lf 778331) (lf 778331)) (node (lf 141304224719069) (lf 9002812830075578630164) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 9463472261) (lf 3260715) (lf 90167201726500) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 1080980471888609364) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15638077577) (lf 8265069182209072152622) (lf 15638077577) (lf 15638077577)) (node (lf 16175145191) (lf 747672312182259720) (lf 16175145191) (lf 16175145191))) (node (node (lf 1140973575) (lf 3391835) (lf 7231925411090868355114) (lf 1140973575)) (node (lf 95119165653132) (lf 9150368766067990708240) (lf 95119165653132) (lf 95119165653132)) (node (lf 14027448465) (lf 9150548944137946316878) (lf 14027448465) (lf 14027448465)) (node (lf 7852679219) (lf 7305577262904345001996) (lf 7852679219) (lf 7852679219))) (node (node (lf 117110136283269) (lf 774698305241579536) (lf 1044936275599523896) (lf 117110136283269)) (node (lf 93089501971846011145191444) (lf 8264952076524132401176) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16577650899) (lf 76973062479884) (lf 16577650899) (lf 16577650899)) (node (lf 2039929) (lf 990906276626694156) (lf 2039929) (lf 2039929))) (node (node (lf 270359) (lf 1135014320024813612) (lf 7748569367438147846212) (lf 270359)) (node (lf 1126002723126591642) (lf 1117009263874179100) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 141302345474257) (lf 945870277333106768) (lf 141302345474257) (lf 141302345474257)) (node (lf 2105591) (lf 81371108704276) (lf 2105591) (lf 2105591)))) (node (node (node (lf 9597689991) (lf 3473719) (lf 8560226089090658467876) (lf 9597689991)) (node (lf 7046733833) (lf 1117015863829921888) (lf 7046733833) (lf 7046733833)) (node (lf 8634058124478159274122) (lf 9150422829054728552500) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846250187) (lf 801715507710803976) (lf 16846250187) (lf 16846250187))) (node (node (lf 9346855575561) (lf 3342691) (lf 9002893906963499352106) (lf 9346855575561)) (node (lf 7583686701) (lf 9297996761853464100880) (lf 7583686701) (lf 7583686701)) (node (lf 102157552558725185994768402) (lf 8855446078252865290324) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 66528306159701) (lf 9002749775282748817420) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12282159239) (lf 1135014318145765392) (lf 1044956072177893432) (lf 12282159239)) (node (lf 30239992635415) (lf 7896161310237346398232) (lf 30239992635415) (lf 30239992635415)) (node (lf 2040033) (lf 120957285687332) (lf 2040033) (lf 2040033)) (node (lf 16712114361) (lf 6789140490831622602772) (lf 16712114361) (lf 16712114361))) (node (node (lf 1237135) (lf 1080971124630487086) (lf 1098999268645961798) (lf 1237135)) (node (lf 2097336) (lf 7600842279266732589100) (lf 2097336) (lf 2097336)) (node (lf 1990891) (lf 5460866824533992112136) (lf 1990891) (lf 1990891)) (node (lf 17249050865) (lf 909808495837659156) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 155659) (lf 3326217) (lf 7453232293481722200100) (lf 155659)) (node (lf 1368227) (lf 1008913531129298998) (lf 120960238583888) (lf 1368227)) (node (lf 12027736550504854511682) (lf 8265069181109560524844) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16443547845) (lf 7305577260705321746440) (lf 16443547845) (lf 16443547845))) (node (node (lf 2885804043) (lf 3342661) (lf 891803990382575654) (lf 2885804043)) (node (lf 8633859947400709554314) (lf 774698303697944592) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100949364644900102929465358) (lf 8855364996966898057270) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194343) (lf 7748515291257270468616) (lf 16175194343) (lf 16175194343))) (node (node (lf 5570207763) (lf 3506553) (lf 7305793456577180106802) (lf 5570207763)) (node (lf 133603213615283) (lf 9298167898639304491024) (lf 133603213615283) (lf 133603213615283)) (node (lf 1531287650685304852) (lf 9298276037806919712880) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 139104933028021) (lf 828739301277106188) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10805780629) (lf 107213926793244) (lf 120959835652156) (lf 10805780629)) (node (lf 3825655833) (lf 819749693805658140) (lf 3825655833) (lf 3825655833)) (node (lf 123709890978005) (lf 114355585286204) (lf 123709890978005) (lf 123709890978005)) (node (lf 16846119099) (lf 990885386442326036) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1597587) (lf 3490077) (lf 828752495416639524) (lf 1597587)) (node (lf 1368103) (lf 1008919572671741987) (lf 1368103) (lf 1368103)) (node (lf 14027382921) (lf 7822230230848925761582) (lf 14027382921) (lf 14027382921)) (node (lf 16040911015) (lf 738665112927502344) (lf 16040911015) (lf 16040911015))) (node (node (lf 3020038157) (lf 3244369) (lf 8560199068592405823526) (lf 3020038157)) (node (lf 7315234853) (lf 8043555114444149587984) (lf 7315234853) (lf 7315234853)) (node (lf 7583965263) (lf 8265123232001670463546) (lf 7583965263) (lf 7583965263)) (node (lf 7584161873) (lf 9002956938666584981512) (lf 7584161873) (lf 7584161873))) (node (node (lf 29139004497941) (lf 3539327) (lf 936846586276347954) (lf 29139004497941)) (node (lf 64324987412517) (lf 7600833261072361553944) (lf 64324987412517) (lf 64324987412517)) (node (lf 16443416725) (lf 738667311078342668) (lf 16443416725) (lf 16443416725)) (node (lf 8121147447) (lf 7748515293456293724172) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698373275) (lf 783720904101576748) (lf 7453376426261984362564) (lf 14698373275)) (node (lf 33539064487979) (lf 1116991671687872540) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827035) (lf 936857580520210502) (lf 1827035) (lf 1827035)) (node (lf 140754468946140) (lf 7453313349478921994260) (lf 140754468946140) (lf 140754468946140)))) (node (node (node (lf 10000375941) (lf 3457325) (lf 7748515306650433257508) (lf 10000375941)) (node (lf 7046750245) (lf 981902379597906006) (lf 7046750245) (lf 7046750245)) (node (lf 6107553867) (lf 8265096203806836424750) (lf 6107553867) (lf 6107553867)) (node (lf 16712081641) (lf 7453250292487068925960) (lf 16712081641) (lf 16712081641))) (node (node (lf 5301723143) (lf 3318163) (lf 909820588183748650) (lf 5301723143)) (node (lf 1433647) (lf 8043591143241168617488) (lf 1433647) (lf 1433647)) (node (lf 16175079633) (lf 9150593980134220103758) (lf 16175079633) (lf 16175079633)) (node (lf 16577896691) (lf 990873291277369356) (lf 16577896691) (lf 16577896691))) (node (node (lf 7822230218758660702340) (lf 810727101253836816) (lf 7748515317645549535288) (lf 7822230218758660702340)) (node (lf 99517816152213) (lf 9150404799263056248856) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798001593970114710) (lf 891794096455729172) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445950943288) (lf 990907376138338316) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 221199) (lf 878301994572759086) (lf 9002947964452679057476) (lf 221199)) (node (lf 68723570860061) (lf 1080981565829988380) (lf 68723570860061) (lf 68723570860061)) (node (lf 942183) (lf 1098992666073096272) (lf 942183) (lf 942183)) (node (lf 2056431) (lf 7674728321559367811092) (lf 2056431) (lf 2056431)))) (node (node (node (lf 11208351879) (lf 3391803) (lf 1044956070835716132) (lf 11208351879)) (node (lf 7046897673) (lf 1135039060579942512) (lf 7046897673) (lf 7046897673)) (node (lf 7315480645) (lf 8265096207105371308084) (lf 7315480645) (lf 7315480645)) (node (lf 68726792478765) (lf 7453313342881852227592) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 5435957261) (lf 3244397) (lf 936842188229836842) (lf 5435957261)) (node (lf 368657) (lf 8855364976076177129488) (lf 368657) (lf 368657)) (node (lf 120410953392339) (lf 9298239993616737894484) (lf 120410953392339) (lf 120410953392339)) (node (lf 66528306045013) (lf 7674593209172499939340) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1253401) (lf 878297595049787416) (lf 9003056044246666379320) (lf 1253401)) (node (lf 93696104730989123407757334) (lf 9298113859841822457880) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1794139) (lf 882796792805621798) (lf 1794139) (lf 1794139)) (node (lf 9445854497302812360888) (lf 7748371182666264117268) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 2214830097) (lf 878301994975412276) (lf 936859780415881290) (lf 2214830097)) (node (lf 1597507) (lf 8855220876281263800364) (lf 1597507) (lf 1597507)) (node (lf 1597603) (lf 6789032397843495747592) (lf 1597603) (lf 1597603)) (node (lf 2105593) (lf 8560226080294565445652) (lf 2105593) (lf 2105593))))) (node (node (node (node (lf 1138821) (lf 3178773) (lf 747687705345048612) (lf 1138821)) (node (lf 3557138469) (lf 927848738104918074) (lf 1098992666073202768) (lf 3557138469)) (node (lf 98531217821735768159698950) (lf 8855392013067104190508) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892455) (lf 8559955857719852957704) (lf 1892455) (lf 1892455))) (node (node (lf 11476770955) (lf 3260743) (lf 1044926379994873894) (lf 11476770955)) (node (lf 3020251173) (lf 963849490866077712) (lf 3020251173) (lf 3020251173)) (node (lf 114912858300559) (lf 8265105215404137693238) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040943791) (lf 9002893888271801679880) (lf 16040943791) (lf 16040943791))) (node (node (lf 12013707411) (lf 3375485) (lf 9002893911361545863218) (lf 12013707411)) (node (lf 133602945163411) (lf 783709901133414424) (lf 133602945163411) (lf 133602945163411)) (node (lf 16443416787) (lf 74773166522376) (lf 16443416787) (lf 16443416787)) (node (lf 139104664461493) (lf 8560117989505461846028) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 101715631349897) (lf 107214597963804) (lf 120960238354492) (lf 101715631349897)) (node (lf 8120639541) (lf 1080958476085461020) (lf 8120639541) (lf 8120639541)) (node (lf 1135030266232520916) (lf 7248535612) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 70926889558125) (lf 801722101559345172) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 2483101701) (lf 3490079) (lf 990893084097576996) (lf 2483101701)) (node (lf 56628540203047) (lf 1117005970372755534) (lf 56628540203047) (lf 56628540203047)) (node (lf 1712325) (lf 9297969756748374245422) (lf 1712325) (lf 1712325)) (node (lf 9076870068535266164902) (lf 6789149491433807593480) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 95117487743109) (lf 3277139) (lf 936839989206581286) (lf 95117487743109)) (node (lf 33538124849165) (lf 9297933711458680799248) (lf 33538124849165) (lf 33538124849165)) (node (lf 62127843434513) (lf 9150666026733141884986) (lf 62127843434513) (lf 62127843434513)) (node (lf 1153054011731804368) (lf 1044909887589253128) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 83417800140907063963435012) (lf 107214463729699) (lf 9002956961756329164850) (lf 83417800140907063963435012)) (node (lf 64325524332597) (lf 9150359763266782461976) (lf 64325524332597) (lf 64325524332597)) (node (lf 134704470204565) (lf 76972189777932) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712130775) (lf 9002893890470824935436) (lf 16712130775) (lf 16712130775))) (node (node (lf 33537050976269) (lf 927848737165393964) (lf 891820485607211076) (lf 33537050976269)) (node (lf 94905178124558541550600218) (lf 1135007169977434140) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1585337444088922192) (lf 108858899685446) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 1056863) (lf 8560117993903508357140) (lf 1056863) (lf 1056863)))) (node (node (node (lf 13221666949) (lf 3227955) (lf 9002893903664964468772) (lf 13221666949)) (node (lf 3825524745) (lf 1117010368419266646) (lf 3825524745) (lf 3825524745)) (node (lf 58829979607051) (lf 8265105211006091182126) (lf 58829979607051) (lf 58829979607051)) (node (lf 8255283307) (lf 9002776794681489833992) (lf 8255283307) (lf 8255283307))) (node (node (lf 11745239183) (lf 3473761) (lf 93465736609834) (lf 11745239183)) (node (lf 96218744414351) (lf 9297969740255699828752) (lf 96218744414351) (lf 96218744414351)) (node (lf 1080987069898670224) (lf 9298276019115222040654) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16577880275) (lf 6125057699778824273932) (lf 16577880275) (lf 16577880275))) (node (node (lf 3691192343) (lf 927848735286345744) (lf 9002893914660080746552) (lf 3691192343)) (node (lf 134702591025317) (lf 8855274908481676066840) (lf 134702591025317) (lf 134702591025317)) (node (lf 16711950551) (lf 120956211945492) (lf 16711950551) (lf 16711950551)) (node (lf 13872528070710125199416) (lf 120955675181068) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 516111) (lf 954870335063883822) (lf 1044956072983199812) (lf 516111)) (node (lf 68723570745373) (lf 1080987063388209180) (lf 68723570745373) (lf 68723570745373)) (node (lf 1925349) (lf 1098993765584724050) (lf 1925349) (lf 1925349)) (node (lf 2105473) (lf 882786898073387028) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13356032135) (lf 3178813) (lf 1098968476817391652) (lf 13356032135)) (node (lf 58827831877675) (lf 6420151563962208682000) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436383245) (lf 8265105214304626065460) (lf 5436383245) (lf 5436383245)) (node (lf 8389500973) (lf 8560117987306438590472) (lf 8389500973) (lf 8389500973))) (node (node (lf 114908697059469) (lf 3285391) (lf 1098999266766913578) (lf 114908697059469)) (node (lf 1466419) (lf 8265096187314162008080) (lf 1466419) (lf 1466419)) (node (lf 133605361377491) (lf 9150566962934502342742) (lf 133605361377491) (lf 133605361377491)) (node (lf 112434676557187077582389300) (lf 765688906493804556) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 31337759285257) (lf 927848735823216664) (lf 945863679390810172) (lf 31337759285257)) (node (lf 135802102669491) (lf 9150548914451132366872) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733439179) (lf 97862910705714) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615675) (lf 7231871355800711905300) (lf 8389615675) (lf 8389615675))) (node (node (lf 6509830161) (lf 963877534721294388) (lf 945866979670638666) (lf 6509830161)) (node (lf 680003) (lf 8264952087519248678956) (lf 680003) (lf 680003)) (node (lf 7852597349) (lf 7674476113383164837896) (lf 7852597349) (lf 7852597349)) (node (lf 3162371) (lf 8560235087493820203028) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138823) (lf 3326229) (lf 765702103854563364) (lf 1138823)) (node (lf 99517413499013) (lf 1008908582051905594) (lf 1098993765584830546) (lf 99517413499013)) (node (lf 15503909063) (lf 8855401020266358947884) (lf 15503909063) (lf 15503909063)) (node (lf 7449927751) (lf 6567779555349635563528) (lf 7449927751) (lf 7449927751))) (node (node (lf 11476885643) (lf 3391821) (lf 7674728331454972461094) (lf 11476885643)) (node (lf 33538124898341) (lf 1134986279256293392) (lf 33538124898341) (lf 33538124898341)) (node (lf 131405532684431) (lf 9298167919530025418806) (lf 131405532684431) (lf 131405532684431)) (node (lf 8855513644349823500462) (lf 909801898767892488) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12013756563) (lf 3473789) (lf 891810590002561074) (lf 12013756563)) (node (lf 8929061900174174208146) (lf 954846689523630104) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 121510330785941) (lf 936823495659749384) (lf 121510330785941) (lf 121510330785941)) (node (lf 9298276040563618513076) (lf 909804095509331980) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1269787) (lf 117660831105052) (lf 1044950569250865212) (lf 1269787)) (node (lf 101717107974297) (lf 819750793317302300) (lf 101717107974297) (lf 101717107974297)) (node (lf 138553297944788) (lf 936856481008582724) (lf 138553297944788) (lf 138553297944788)) (node (lf 14020102025499227619388) (lf 7748434233061047418900) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 4630618117) (lf 3309861) (lf 909817289648865316) (lf 4630618117)) (node (lf 819750800901554310) (lf 981901280086278228) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1613961) (lf 9297978763947629002798) (lf 1613961) (lf 1613961)) (node (lf 8121032805) (lf 7674593206973476683784) (lf 8121032805) (lf 8121032805))) (node (node (lf 94567664820362) (lf 3359063) (lf 1098999266498478118) (lf 94567664820362)) (node (lf 90673421238057828838834188) (lf 7822203192758487072784) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 62128917192721) (lf 8265096221399022469198) (lf 62128917192721) (lf 62128917192721)) (node (lf 1153054011731804368) (lf 6567707499954620760076) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 83418980840616371656237060) (lf 123156241842243) (lf 1044932977333436466) (lf 83418980840616371656237060)) (node (lf 33538661720085) (lf 7822203197156533583896) (lf 33538661720085) (lf 33538661720085)) (node (lf 47834326425623) (lf 936825694683004940) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577781975) (lf 8560199054298754662412) (lf 16577781975) (lf 16577781975))) (node (node (lf 10478020867438799962124) (lf 1008913530458210348) (lf 990902981849858116) (lf 10478020867438799962124)) (node (lf 102816283967642) (lf 963883575726948380) (lf 102816283967642) (lf 102816283967642)) (node (lf 12987084341976450596896) (lf 120959835824202) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 974959) (lf 909808493555843092) (lf 974959) (lf 974959)))) (node (node (node (lf 2617319431) (lf 3391797) (lf 8560199067492894195748) (lf 2617319431)) (node (lf 303113) (lf 1117012567442522202) (lf 303113) (lf 303113)) (node (lf 1053962173398212802) (lf 9150666020136072118318) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7449960491) (lf 7674647250169005228040) (lf 7449960491) (lf 7449960491))) (node (node (lf 11745222791) (lf 3162467) (lf 7748515309948968140842) (lf 11745222791)) (node (lf 130853629149326) (lf 9150404794865009737744) (lf 130853629149326) (lf 130853629149326)) (node (lf 47834460741651) (lf 9150548947436481200212) (lf 47834460741651) (lf 47834460741651)) (node (lf 16309182643) (lf 7453223273088327909388) (lf 16309182643) (lf 16309182643))) (node (node (lf 10268893319) (lf 1008895936393117712) (lf 8560226100085774745656) (lf 10268893319)) (node (lf 1098979476296319124) (lf 7896134288639582126104) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16711868569) (lf 882795693293994020) (lf 16711868569) (lf 16711868569)) (node (lf 16712130745) (lf 1098955282677858316) (lf 16712130745) (lf 16712130745))) (node (node (lf 1319055) (lf 1008901980485435427) (lf 9003056050843736145988) (lf 1319055)) (node (lf 516155) (lf 1135039055815114780) (lf 516155) (lf 516155)) (node (lf 1925351) (lf 134155183489119) (lf 1925351) (lf 1925351)) (node (lf 8658034801) (lf 7674755343157132083220) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 9739988966106397196292) (lf 3326269) (lf 765703203366191142) (lf 9739988966106397196292)) (node (lf 102816082665643) (lf 7600743184681767469072) (lf 102816082665643) (lf 102816082665643)) (node (lf 1495254455284219916) (lf 9150666023434607001652) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 7584211047) (lf 909801896486076424) (lf 7584211047) (lf 7584211047))) (node (node (lf 720655664502898824) (lf 3277173) (lf 9002839868166017318962) (lf 720655664502898824)) (node (lf 32439284424723) (lf 8043744265628499492880) (lf 32439284424723) (lf 32439284424723)) (node (lf 8929188018558074372242) (lf 9298167937122211463254) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 112434676557187076642734132) (lf 765688909715030028) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10330428896601853558792) (lf 963877532842246168) (lf 1098986069003108412) (lf 10330428896601853558792)) (node (lf 828762948696850582) (lf 8855446045267516456984) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 121510733373595) (lf 97863783145522) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599027) (lf 747678909252026388) (lf 16980599027) (lf 16980599027))) (node (node (lf 15100813457) (lf 1116999922052169780) (lf 1098999268914397258) (lf 15100813457)) (node (lf 1728707) (lf 7822239236948668891180) (lf 1728707) (lf 1728707)) (node (lf 7315693637) (lf 9002641686692668473352) (lf 7315693637) (lf 7315693637)) (node (lf 3260675) (lf 1044916484659019796) (lf 3260675) (lf 3260675)))))) (node (node (node (node (node (lf 155653) (lf 3211529) (lf 6789149506826970382372) (lf 155653)) (node (lf 352291) (lf 963877534855512118) (lf 945870278205522000) (lf 352291)) (node (lf 1026937276495052932) (lf 8264979109117012951084) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443580645) (lf 6789068426640514777096) (lf 16443580645) (lf 16443580645))) (node (node (lf 1138699) (lf 3227973) (lf 7674674288259443916838) (lf 1138699)) (node (lf 102816082649227) (lf 8855121781696298680336) (lf 102816082649227) (lf 102816082649227)) (node (lf 61028197556295) (lf 9150422830154240180278) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449731119) (lf 1098953083654209544) (lf 7449731119) (lf 7449731119))) (node (node (lf 1204243) (lf 3408249) (lf 1044932977064640562) (lf 1204243)) (node (lf 100617462112403) (lf 8265123208911926280208) (lf 100617462112403) (lf 100617462112403)) (node (lf 46734814781461) (lf 9150666047623862812768) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664576181) (lf 7674647252368028483596) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 101715094462601) (lf 1116982327987077144) (lf 108858899480636) (lf 101715094462601)) (node (lf 1515577) (lf 9298275989428408090648) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675162) (lf 1044936275599810616) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846315707) (lf 7453250299084138692628) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1335435) (lf 3375389) (lf 8560090981101837107236) (lf 1335435)) (node (lf 1026915284114751620) (lf 954876383787122766) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15637995717) (lf 9150666019036560490540) (lf 15637995717) (lf 15637995717)) (node (lf 15638257863) (lf 7674584199774221926408) (lf 15638257863) (lf 15638257863))) (node (node (lf 1946263563) (lf 3539279) (lf 9002893904764476096550) (lf 1946263563)) (node (lf 59926403964941) (lf 7600833256674315042832) (lf 59926403964941) (lf 59926403964941)) (node (lf 8781650092016033906830) (lf 8855392020763685584954) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722695761) (lf 936823496532164616) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 15944596496403) (lf 3408255) (lf 7748569357542543196210) (lf 15944596496403)) (node (lf 33538661834773) (lf 1134990677302804504) (lf 33538661834773) (lf 33538661834773)) (node (lf 14832803989) (lf 1098953083654234120) (lf 14832803989) (lf 14832803989)) (node (lf 2023543) (lf 1098955282677465100) (lf 2023543) (lf 2023543))) (node (node (lf 14698111123) (lf 131954482479132) (lf 127550597431356) (lf 14698111123)) (node (lf 16711622809) (lf 954862082686615580) (lf 16711622809) (lf 16711622809)) (node (lf 778327) (lf 107759388057668) (lf 778327) (lf 778327)) (node (lf 1153060609606975708) (lf 828743699323617300) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 10000343173) (lf 3309867) (lf 1098968476816998436) (lf 10000343173)) (node (lf 319525) (lf 1117009268907638868) (lf 319525) (lf 319525)) (node (lf 1908873) (lf 8855364992568851546158) (lf 1908873) (lf 1908873)) (node (lf 16712016103) (lf 9002758780282980319240) (lf 16712016103) (lf 16712016103))) (node (node (lf 3154255887) (lf 3440987) (lf 801734199408476202) (lf 3154255887)) (node (lf 11611226252) (lf 9297942718657935556624) (lf 11611226252) (lf 11611226252)) (node (lf 132506252353743) (lf 9298122896727891165262) (lf 132506252353743) (lf 132506252353743)) (node (lf 7986896979) (lf 7453151215494289850380) (lf 7986896979) (lf 7986896979))) (node (node (lf 810731505810817156) (lf 878296495001272336) (lf 101162318004280) (lf 810731505810817156)) (node (lf 101716973740197) (lf 8855247886883911794712) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430134423) (lf 1098955282677751820) (lf 14430134423) (lf 14430134423)) (node (lf 66528440393833) (lf 8560226075896518934540) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 270351) (lf 810743601377476654) (lf 990906280384790596) (lf 270351)) (node (lf 33539064504349) (lf 1135023662652096540) (lf 33539064504349) (lf 33539064504349)) (node (lf 9445746397716005126304) (lf 120960238477392) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 2105583) (lf 1098959680723976212) (lf 2105583) (lf 2105583)))) (node (node (node (lf 10134560903) (lf 3506487) (lf 936838889694953508) (lf 10134560903)) (node (lf 466953) (lf 1117015865977405536) (lf 466953) (lf 466953)) (node (lf 5436432453) (lf 7822347327737772490804) (lf 5436432453) (lf 5436432453)) (node (lf 16846250155) (lf 9002812823478508863496) (lf 16846250155) (lf 16846250155))) (node (node (lf 1140973581) (lf 3178857) (lf 8560199070791429079082) (lf 1140973581)) (node (lf 385041) (lf 7822347307946563190800) (lf 385041) (lf 385041)) (node (lf 102158438002440724053245970) (lf 9150593983432754987092) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727597867109) (lf 6272640659568023879692) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14429642887) (lf 107212584484888) (lf 120958627971128) (lf 14429642887)) (node (lf 93694038668630720082395158) (lf 8265096191712208519192) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1843353) (lf 1044925280483532836) (lf 1843353) (lf 1843353)) (node (lf 141303956185273) (lf 738671706776043540) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 999887088542466190) (lf 1116988376039227438) (lf 7748569370736682729546) (lf 999887088542466190)) (node (lf 17181376672) (lf 7822203208151649861676) (lf 17181376672) (lf 17181376672)) (node (lf 1925315) (lf 6051162634893771505672) (lf 1925315) (lf 1925315)) (node (lf 17249050849) (lf 9002920916466635718676) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 548875) (lf 3293453) (lf 7674593222366639472676) (lf 548875)) (node (lf 1400995) (lf 1080971125167358006) (lf 1098999269317050448) (lf 1400995)) (node (lf 12027664488512300269574) (lf 8855364991469339918380) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16443547813) (lf 7674512142180183867400) (lf 16443547813) (lf 16443547813))) (node (node (lf 5033517067) (lf 3162439) (lf 909818389160493094) (lf 5033517067)) (node (lf 8633913990596238000266) (lf 783705503086903312) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 100949364644900102929432590) (lf 8265096208204882935862) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194319) (lf 990899679288393736) (lf 16175194319) (lf 16175194319))) (node (node (lf 5570453523) (lf 3539321) (lf 7674728338052042227762) (lf 5570453523)) (node (lf 133602810945683) (lf 9150666003643397701648) (lf 133602810945683) (lf 133602810945683)) (node (lf 1531287650685190164) (lf 630578720997998600) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 136905641205973) (lf 7231952416195958210572) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 101715094446217) (lf 95668450738204) (lf 1044946171204288572) (lf 101715094446217)) (node (lf 8120639543) (lf 954857684640038940) (lf 8120639543) (lf 8120639543)) (node (lf 139103322218715) (lf 115455096930364) (lf 139103322218715) (lf 139103322218715)) (node (lf 2072701) (lf 8560054943508725055508) (lf 2072701) (lf 2072701)))) (node (node (node (lf 7158066364012550996100) (lf 3522845) (lf 7231952429390097743908) (lf 7158066364012550996100)) (node (lf 3691372583) (lf 1008919577168183374) (lf 3691372583) (lf 3691372583)) (node (lf 1908935) (lf 8264952088618760306734) (lf 1908935) (lf 1908935)) (node (lf 16577781959) (lf 9002749773083725561864) (lf 16577781959) (lf 16577781959))) (node (node (lf 3020136461) (lf 3342673) (lf 909818391442309158) (lf 3020136461)) (node (lf 4094009357) (lf 8264916043329066860560) (lf 4094009357) (lf 4094009357)) (node (lf 5436465169) (lf 8855446063959214129210) (lf 5436465169) (lf 5436465169)) (node (lf 111225898279995991999184976) (lf 1044956068956667912) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 46731190542357) (lf 107212047671312) (lf 9002947954557074407474) (lf 46731190542357)) (node (lf 64324987412501) (lf 7822194189957278826520) (lf 64324987412501) (lf 64324987412501)) (node (lf 134705007206597) (lf 765688908842614796) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986667575) (lf 990899679556829196) (lf 7986667575) (lf 7986667575))) (node (node (lf 981886983751221386) (lf 878297596391964716) (lf 7674737355146901635140) (lf 981886983751221386)) (node (lf 33539064487963) (lf 1008906378532012060) (lf 33539064487963) (lf 33539064487963)) (node (lf 1827031) (lf 945864779774967878) (lf 1827031) (lf 1827031)) (node (lf 139105000128732) (lf 7674674278363839266836) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 11074117765) (lf 3359023) (lf 990899681167441956) (lf 11074117765)) (node (lf 466983) (lf 1008923975214694486) (lf 466983) (lf 466983)) (node (lf 7181295691) (lf 8855392014166615818286) (lf 7181295691) (lf 7181295691)) (node (lf 1117024664621465828) (lf 990885385637019656) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 5301985295) (lf 3375457) (lf 936842186350624810) (lf 5301985295)) (node (lf 3154468903) (lf 8264952072126085890064) (lf 3154468903) (lf 3154468903)) (node (lf 15101206673) (lf 9298167932724164952142) (lf 15101206673) (lf 15101206673)) (node (lf 16846332147) (lf 8559955859918876213260) (lf 16846332147) (lf 16846332147))) (node (node (lf 954862087049461892) (lf 878300893047848976) (lf 990899682509619256) (lf 954862087049461892)) (node (lf 134702322573477) (lf 9297978751853001097240) (lf 134702322573477) (lf 134702322573477)) (node (lf 15101255893) (lf 909808494965243924) (lf 15101255893) (lf 15101255893)) (node (lf 13872528070710259515448) (lf 8560235083095773691916) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 778267) (lf 837765199141748782) (lf 990907379896434756) (lf 778267)) (node (lf 33538661785629) (lf 1117010363385823260) (lf 33538661785629) (lf 33538661785629)) (node (lf 942187) (lf 120960372695122) (lf 942187) (lf 942187)) (node (lf 2023663) (lf 7748515297854340235284) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13355835527) (lf 3440955) (lf 120957285793828) (lf 13355835527)) (node (lf 1400875) (lf 1135043458626453624) (lf 1400875) (lf 1400875)) (node (lf 5033730061) (lf 8855392017465150701620) (lf 5033730061) (lf 5033730061)) (node (lf 8389533805) (lf 7674674271766769500168) (lf 8389533805) (lf 8389533805))) (node (node (lf 5435957257) (lf 3260781) (lf 9002947950159027896362) (lf 5435957257)) (node (lf 925741) (lf 9150512881256066826256) (lf 925741) (lf 925741)) (node (lf 133605092925651) (lf 9298276022413756923988) (lf 133605092925651) (lf 133605092925651)) (node (lf 66528305913909) (lf 8560036924712169029644) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 13745439023113) (lf 878300893584719896) (lf 891820483057057852) (lf 13745439023113)) (node (lf 93696104730988573316399126) (lf 8043744270026546003992) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12765570287405265141786) (lf 882798991828877354) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 2056315) (lf 8560027921910960783380) (lf 2056315) (lf 2056315))) (node (node (lf 6509830173) (lf 878304193998700596) (lf 9002947967751213940810) (lf 6509830173)) (node (lf 565315) (lf 9150368781461153497132) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 630578718649188360) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17248952545) (lf 936830093601931284) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1204357) (lf 3195157) (lf 9002758795676143108132) (lf 1204357)) (node (lf 3020201989) (lf 954870335869190202) (lf 120960372801618) (lf 3020201989)) (node (lf 14430101703) (lf 9150539918246993887276) (lf 14430101703) (lf 14430101703)) (node (lf 7449944167) (lf 666607518889443336) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624254603) (lf 3293511) (lf 91266713354278) (lf 13624254603)) (node (lf 4094009387) (lf 1008885487810871312) (lf 4094009387) (lf 4094009387)) (node (lf 131405532717255) (lf 8855401025763917086774) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040911055) (lf 891787500258377736) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161191059) (lf 3391869) (lf 7453376416366379712562) (lf 14161191059)) (node (lf 6863008549520194945170) (lf 819738698689249304) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14295916693) (lf 882780300131205128) (lf 14295916693) (lf 14295916693)) (node (lf 139104664330421) (lf 828739304498331660) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12416458905) (lf 107214866432028) (lf 1044949469739221052) (lf 12416458905)) (node (lf 66524279119897) (lf 1116987273641295900) (lf 66524279119897) (lf 66524279119897)) (node (lf 123160135155924) (lf 891820484734795844) (lf 123160135155924) (lf 123160135155924)) (node (lf 70926889558077) (lf 7231925398996240449556) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 4630585349) (lf 3522847) (lf 8560118002699601379364) (lf 4630585349)) (node (lf 100617059360903) (lf 1135020368882270286) (lf 100617059360903) (lf 100617059360903)) (node (lf 15638077637) (lf 7822239238048180518958) (lf 15638077637) (lf 15638077637)) (node (lf 1908841) (lf 747672308961034248) (lf 1908841) (lf 1908841))) (node (node (lf 774698310208405636) (lf 3293523) (lf 9002947947960004640806) (lf 774698310208405636)) (node (lf 59927477723173) (lf 6641611572038928285712) (lf 59927477723173) (lf 59927477723173)) (node (lf 7584096337) (lf 9298239979323086733370) (lf 7584096337) (lf 7584096337)) (node (lf 140753663541480) (lf 9003056017858387312648) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 83418980840616371656237074) (lf 117660831105059) (lf 1044956071775240242) (lf 83418980840616371656237074)) (node (lf 31339638464533) (lf 9297933715856727310360) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002017000365523092) (lf 882782499154460684) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130743) (lf 7674755338759085572108) (lf 16712130743) (lf 16712130743))) (node (node (lf 85835946946058649289785356) (lf 954870334929666092) (lf 9002902928456405270596) (lf 85835946946058649289785356)) (node (lf 94905178124557991190806554) (lf 1008908577555300380) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1585320401457250336) (lf 1098987168514957382) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 1007735) (lf 828743702544842772) (lf 1007735) (lf 1007735)))) (node (node (node (lf 13221798021) (lf 3277107) (lf 891802893421166628) (lf 13221798021)) (node (lf 7046897703) (lf 1135024766928781398) (lf 7046897703) (lf 7046897703)) (node (lf 99740291233317385788735498) (lf 8265123225404600696878) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742795) (lf 801715504489578504) (lf 7315742795) (lf 7315742795))) (node (node (lf 13892722831) (lf 3490145) (lf 7305793452179133595690) (lf 13892722831)) (node (lf 131403384971431) (lf 7822239221555506102288) (lf 131403384971431) (lf 131403384971431)) (node (lf 1728595) (lf 8043744303011894837332) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 6272631652368769122316) (lf 16577880243) (lf 16577880243))) (node (node (lf 5838675991) (lf 954870333050617872) (lf 8560199078488010473528) (lf 5838675991)) (node (lf 134702591025301) (lf 9150422813661565763608) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101255833) (lf 1044916484390510612) (lf 15101255833) (lf 15101255833)) (node (lf 136905775554793) (lf 1098999264753647628) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 86441664369572614215221262) (lf 963865988708352046) (lf 120959433277508) (lf 86441664369572614215221262)) (node (lf 11658900734477227950124) (lf 1117015860944044060) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1990885) (lf 127558113624159) (lf 1990885) (lf 1990885)) (node (lf 8658067577) (lf 9002893894868871446548) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 7305658333200028598407) (lf 3244349) (lf 765703200144965670) (lf 7305658333200028598407)) (node (lf 58827831894059) (lf 6641512492847125954576) (lf 58827831894059) (lf 58827831894059)) (node (lf 7315529741) (lf 8855419039062914973748) (lf 7315529741) (lf 7315529741)) (node (lf 110016824881924623630630956) (lf 828737105475076104) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 88520417976457) (lf 3457393) (lf 1044928579286925354) (lf 88520417976457)) (node (lf 32439284441139) (lf 8855391997673941401616) (lf 32439284441139) (lf 32439284441139)) (node (lf 120410953375891) (lf 9298140915524447191126) (lf 120410953375891) (lf 120410953375891)) (node (lf 112434676557187077582258228) (lf 7231889365801174908940) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 84626873552489231146975240) (lf 954852741401444376) (lf 120959432949820) (lf 84626873552489231146975240)) (node (lf 101717107859607) (lf 9298122867041077215256) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003542139091) (lf 882803389875388466) (lf 138003542139091) (lf 138003542139091)) (node (lf 8255332443) (lf 7674593213570546450452) (lf 8255332443) (lf 8255332443))) (node (node (lf 10805780625) (lf 981891933230809140) (lf 9002956974950468698186) (lf 10805780625)) (node (lf 1614019) (lf 8855247897879028072492) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 990868892962357256) (lf 7047258181) (lf 7047258181)) (node (lf 3187075) (lf 1044956069761974292) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204359) (lf 3375385) (lf 801730897652367396) (lf 1204359)) (node (lf 125906229502117) (lf 1008913531397734458) (lf 127558113656936) (lf 125906229502117)) (node (lf 127008023109831) (lf 9150566939844758159404) (lf 127008023109831) (lf 127008023109831)) (node (lf 7986798663) (lf 6789140484234552836104) (lf 7986798663) (lf 7986798663))) (node (node (lf 13624369291) (lf 3457357) (lf 7748515307749944885286) (lf 13624369291)) (node (lf 24741897609229) (lf 6420241635954756255760) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092566125297862) (lf 9150666024534118629430) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1974385) (lf 9002920909869565952008) (lf 1974385) (lf 1974385))) (node (node (lf 14161240211) (lf 3506557) (lf 7674755359649806499890) (lf 14161240211)) (node (lf 8929061901273685835922) (lf 963853888912588824) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 134704470319301) (lf 945830694914506760) (lf 134704470319301) (lf 134704470319301)) (node (lf 9298276040563618382004) (lf 936825693676208140) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 3959660571) (lf 119859854393372) (lf 115455969345596) (lf 3959660571)) (node (lf 12416639129) (lf 954858784151683100) (lf 12416639129) (lf 12416639129)) (node (lf 138553499295956) (lf 945863680263340100) (lf 138553499295956) (lf 138553499295956)) (node (lf 14020102025499227553852) (lf 990889784488902676) (lf 14020102025499227553852) (lf 14020102025499227553852)))) (node (node (node (lf 2483200005) (lf 3326245) (lf 936838887815741476) (lf 2483200005)) (node (lf 1035927981531652258) (lf 1008922875703066708) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15637979273) (lf 8264979110216524578862) (lf 15637979273) (lf 15637979273)) (node (lf 8121098345) (lf 7748380183268449107976) (lf 8121098345) (lf 8121098345))) (node (node (lf 94567463469188) (lf 3408215) (lf 1044926380263669798) (lf 94567463469188)) (node (lf 95119232770189) (lf 7895990169053459496976) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396716473473078771728) (lf 8855392031758801862734) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 140753663492304) (lf 6789068428839538032652) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 99516071190675) (lf 878285499884830736) (lf 9003056040948131495986) (lf 99516071190675)) (node (lf 64325524299813) (lf 8855220865286147522584) (lf 64325524299813) (lf 64325524299813)) (node (lf 12618104422856248672278) (lf 945832893937762316) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577781943) (lf 909804097791148044) (lf 16577781943) (lf 16577781943))) (node (node (lf 10478020865789331144716) (lf 1080958479508570156) (lf 8560199085085080240196) (lf 10478020865789331144716)) (node (lf 137451504287914) (lf 1008919572671741980) (lf 137451504287914) (lf 137451504287914)) (node (lf 15101305041) (lf 1044946171204460618) (lf 15101305041) (lf 15101305041)) (node (lf 974943) (lf 936830091722719252) (lf 974943) (lf 974943)))) (node (node (node (lf 4764803079) (lf 3359031) (lf 909817291930681380) (lf 4764803079)) (node (lf 860197) (lf 1135026965952036954) (lf 860197) (lf 860197)) (node (lf 981897982089117834) (lf 9298239972726016966702) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7181262891) (lf 7748434226463977652232) (lf 7181262891) (lf 7181262891))) (node (node (lf 13892706439) (lf 3195235) (lf 990899681570095146) (lf 13892706439)) (node (lf 130853629116558) (lf 7822257235954015617040) (lf 130853629116558) (lf 130853629116558)) (node (lf 63228026216531) (lf 9298122900026426048596) (lf 63228026216531) (lf 63228026216531)) (node (lf 9224480056519836713138) (lf 7674584201973245181964) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12282175639) (lf 1008913528579162128) (lf 936849884811231288) (lf 12282175639)) (node (lf 1098977826827436180) (lf 8265069170114444247064) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1843413) (lf 891802892548751396) (lf 1843413) (lf 1843413)) (node (lf 141303956283625) (lf 6125057704176870785044) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1826977) (lf 1008901984982138926) (lf 1098986069003436100) (lf 1826977)) (node (lf 516151) (lf 1135043453861691420) (lf 516151) (lf 516151)) (node (lf 1990887) (lf 127550597431391) (lf 1990887) (lf 1990887)) (node (lf 8658034785) (lf 7748542319452104507412) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 9731907719) (lf 3350935) (lf 7231925408891845099558) (lf 9731907719)) (node (lf 96218878664843) (lf 7822104113566684741648) (lf 96218878664843) (lf 96218878664843)) (node (lf 1495254455284170764) (lf 9298239976024551850036) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 7584211023) (lf 936823494652952584) (lf 7584211023) (lf 7584211023))) (node (node (lf 7674566190327676371080) (lf 3309941) (lf 882803388063383602) (lf 7674566190327676371080)) (node (lf 63225878470707) (lf 8265105194513416765456) (lf 63225878470707) (lf 63225878470707)) (node (lf 8929206032956583854226) (lf 9298239994716249522262) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104933028083) (lf 801717703512834060) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10330428900450345598984) (lf 981891931351760920) (lf 909835981346619452) (lf 10330428900450345598984)) (node (lf 1107986675685277862) (lf 9150593950447406153752) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 138003407855819) (lf 97863783407666) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599019) (lf 9002758786880050085908) (lf 16980599019) (lf 16980599019))) (node (node (lf 1843361) (lf 1135014320561684532) (lf 1044946171472969802) (lf 1843361)) (node (lf 1613893) (lf 8264961094718503436332) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 6051198663690790535176) (lf 7315693605) (lf 7315693605)) (node (lf 3285391) (lf 9003056024455457079316) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 286725) (lf 3227913) (lf 747687702123823140) (lf 286725)) (node (lf 417827) (lf 981891933365026870) (lf 9002956978249003581520) (lf 417827)) (node (lf 1630279) (lf 8855274919476792344620) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 666607515668217864) (lf 15638241477) (lf 15638241477))) (node (node (lf 2885787659) (lf 3260741) (lf 8560118003799113007142) (lf 2885787659)) (node (lf 6862972516324592599178) (lf 9150269686876188377104) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 43435743043599) (lf 9297996782744185028662) (lf 43435743043599) (lf 43435743043599)) (node (lf 110620845065368920025317422) (lf 7453367386077380771848) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1812111379) (lf 3424633) (lf 97863783120946) (lf 1812111379)) (node (lf 133602945179827) (lf 8855446040869469945872) (lf 133602945179827) (lf 133602945179827)) (node (lf 64327135158293) (lf 9298240000213807661152) (lf 64327135158293) (lf 64327135158293)) (node (lf 134706483601589) (lf 8560090967907697573900) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12416393367) (lf 1116999920173121560) (lf 936859778536783932) (lf 12416393367)) (node (lf 31339772813337) (lf 783720896249823260) (lf 31339772813337) (lf 31339772813337)) (node (lf 9224371956933029609626) (lf 101162318291000) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250203) (lf 7674611227969055965204) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 1597579) (lf 3391773) (lf 801730900873592868) (lf 1597579)) (node (lf 1026919682161262724) (lf 963883583041880142) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1712327) (lf 9298239971626505338924) (lf 1712327) (lf 1712327)) (node (lf 15638257831) (lf 990882087102087176) (lf 15638257831) (lf 15638257831))) (node (node (lf 24740957921293) (lf 3178833) (lf 7674737338654227218470) (lf 24740957921293)) (node (lf 4094009381) (lf 7822194185559232315408) (lf 4094009381) (lf 4094009381)) (node (lf 1712209) (lf 9298113878533520130106) (lf 1712209) (lf 1712209)) (node (lf 7584194665) (lf 9002947931467330224136) (lf 7584194665) (lf 7584194665))) (node (node (lf 46730922074131) (lf 3473791) (lf 990906279176831026) (lf 46730922074131)) (node (lf 64325524299827) (lf 6420241640352802766872) (lf 64325524299827) (lf 64325524299827)) (node (lf 16443416773) (lf 1098953083654496264) (lf 16443416773) (lf 16443416773)) (node (lf 8121147495) (lf 7453367388276404027404) (lf 8121147495) (lf 8121147495))) (node (node (lf 12550627467) (lf 136352529055772) (lf 1099005860212703292) (lf 12550627467)) (node (lf 1116994424628740248) (lf 1008905279020367900) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 778319) (lf 1098986069003329604) (lf 778319) (lf 778319)) (node (lf 140754468946164) (lf 7231952420594004721684) (lf 140754468946164) (lf 140754468946164)))) (node (node (node (lf 11074084997) (lf 3326251) (lf 7453367401470543560740) (lf 11074084997)) (node (lf 3825524773) (lf 1135023667417153620) (lf 3825524773) (lf 3825524773)) (node (lf 1044949476048404616) (lf 9150512897748741242926) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 136905372803301) (lf 765686707470549000) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5301739535) (lf 3473755) (lf 828755793951522858) (lf 5301739535)) (node (lf 95119165653132) (lf 6862999522521609830416) (lf 95119165653132) (lf 95119165653132)) (node (lf 123709085573265) (lf 8265123242996786741326) (lf 123709085573265) (lf 123709085573265)) (node (lf 8255332435) (lf 7674512144379207122956) (lf 8255332435) (lf 8255332435))) (node (node (lf 954846693886673028) (lf 783715955024183312) (lf 1098979471933276216) (lf 954846693886673028)) (node (lf 101716973740181) (lf 9297969744653746339864) (lf 101716973740181) (lf 101716973740181)) (node (lf 16577650887) (lf 828743701672427540) (lf 16577650887) (lf 16577650887)) (node (lf 66528306077753) (lf 936825695555420172) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 778273) (lf 878300895061114926) (lf 8560226106682844512324) (lf 778273)) (node (lf 68723570860085) (lf 981902372551442460) (lf 68723570860085) (lf 68723570860085)) (node (lf 843877) (lf 1044949469739343952) (lf 843877) (lf 843877)) (node (lf 2105567) (lf 7305793440084505690132) (lf 2105567) (lf 2105567)))) (node (node (node (lf 11208302727) (lf 3522871) (lf 9002947946860493013028) (lf 11208302727)) (node (lf 860217) (lf 1135030264486920288) (lf 860217) (lf 860217)) (node (lf 7315529803) (lf 8265069185507607035956) (lf 7315529803) (lf 7315529803)) (node (lf 15772246187) (lf 828737102253850632) (lf 15772246187) (lf 15772246187))) (node (node (lf 1140973577) (lf 3211625) (lf 909820590465564714) (lf 1140973577)) (node (lf 925743) (lf 7896134284241535614992) (lf 925743) (lf 925743)) (node (lf 102158438020455122562727954) (lf 9298167936022699835476) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727597867093) (lf 747674507984289804) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14429905047) (lf 878296495538143256) (lf 1098999267706437688) (lf 14429905047)) (node (lf 93696104730989123407855654) (lf 8855392002071987912728) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2039961) (lf 90167202013220) (lf 2039961) (lf 2039961)) (node (lf 17249018041) (lf 7231862348601457147924) (lf 17249018041) (lf 17249018041))) (node (node (lf 1318945) (lf 1116999921649516590) (lf 990906280787443786) (lf 1318945)) (node (lf 2097312) (lf 7895990184446622285868) (lf 2097312) (lf 2097312)) (node (lf 1990851) (lf 6124949611188743929864) (lf 1990851) (lf 1990851)) (node (lf 2105597) (lf 7748569341049868779540) (lf 2105597) (lf 2105597))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440913) (lf 990883188492779556) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 1116999922186387510) (lf 1044949470007853136) (lf 1466531)) (node (lf 12027736546106338197510) (lf 9150512896649229615148) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15369543845) (lf 7748299118475156291592) (lf 15369543845) (lf 15369543845))) (node (node (lf 9597722763) (lf 3211591) (lf 936839987327369254) (lf 9597722763)) (node (lf 8633913991695749628042) (lf 810727101253779472) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912858300615) (lf 8855392018564662329398) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194287) (lf 8560172030501967134728) (lf 16175194287) (lf 16175194287))) (node (node (lf 10134659219) (lf 3187075) (lf 8560172053591711318066) (lf 10134659219)) (node (lf 102816619585683) (lf 9298239956233342550032) (lf 102816619585683) (lf 102816619585683)) (node (lf 14832804051) (lf 666607518017028104) (lf 14832804051) (lf 14832804051)) (node (lf 136905641205941) (lf 7674674273965792755724) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10268876937) (lf 107214061027356) (lf 111057922768956) (lf 10268876937)) (node (lf 66524279136281) (lf 963864884028997660) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103053766869) (lf 14764728380) (lf 139103053766869) (lf 139103053766869)) (node (lf 68727732084845) (lf 765693307761541140) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 1089541) (lf 3359007) (lf 7453313358275015016484) (lf 1089541)) (node (lf 3691307015) (lf 1008919579315667022) (lf 3691307015) (lf 3691307015)) (node (lf 1630345) (lf 8855247898978539700270) (lf 1630345) (lf 1630345)) (node (lf 16577781927) (lf 6272640657369000624136) (lf 16577781927) (lf 16577781927))) (node (node (lf 80999653353768227677749252) (lf 3162451) (lf 990906278371524646) (lf 80999653353768227677749252)) (node (lf 7315365933) (lf 8855211853688846254096) (lf 7315365933) (lf 7315365933)) (node (lf 62128917192783) (lf 9150593969139103825978) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192074449) (lf 120955406745608) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 46732801155093) (lf 13086515228) (lf 8560235103986494619698) (lf 46732801155093)) (node (lf 33538930286629) (lf 8264916047727113371672) (lf 33538930286629) (lf 33538930286629)) (node (lf 121510330671253) (lf 801717705861644300) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130803) (lf 8560172032700990390284) (lf 16712130803) (lf 16712130803))) (node (node (lf 33537051025429) (lf 878301994438541356) (lf 7748524331441874059332) (lf 33537051025429)) (node (lf 67624059232307) (lf 1080963973643681820) (lf 67624059232307) (lf 67624059232307)) (node (lf 1827023) (lf 120959567388742) (lf 1827023) (lf 1827023)) (node (lf 140754468896988) (lf 7748461254658811691028) (lf 140754468896988) (lf 140754468896988)))) (node (node (node (lf 13221601413) (lf 3457327) (lf 8560172045895129923620) (lf 13221601413)) (node (lf 319497) (lf 1008923977362178134) (lf 319497) (lf 319497)) (node (lf 5302214667) (lf 9150539919346505515054) (lf 5302214667) (lf 5302214667)) (node (lf 1925227) (lf 8560054936911655288840) (lf 1925227) (lf 1925227))) (node (node (lf 9731956875) (lf 3408225) (lf 120957688053802) (lf 9731956875)) (node (lf 61026049777679) (lf 8855247882485865283600) (lf 61026049777679) (lf 61026049777679)) (node (lf 16174948497) (lf 9150666037728258162766) (lf 16174948497) (lf 16174948497)) (node (lf 16443662547) (lf 666609717912698892) (lf 16443662547) (lf 16443662547))) (node (node (lf 954862087250813060) (lf 878301992559493136) (lf 8560172056890246201400) (lf 954862087250813060)) (node (lf 134702322573461) (lf 7822257240352062128152) (lf 134702322573461) (lf 134702322573461)) (node (lf 1761493) (lf 936830092729516052) (lf 1761493) (lf 1761493)) (node (lf 13872496543863466164280) (lf 9002956940865608237068) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 188431) (lf 878304193596047406) (lf 8560235113882099269700) (lf 188431)) (node (lf 68723570810925) (lf 1135024762163740700) (lf 68723570810925) (lf 68723570810925)) (node (lf 106994141370981130044981282) (lf 1044950569250971730) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1958111) (lf 990899680093700116) (lf 1958111) (lf 1958111)))) (node (node (node (lf 11208417415) (lf 3506491) (lf 1044925280752042020) (lf 11208417415)) (node (lf 32438747504683) (lf 684626310076760080) (lf 32438747504683) (lf 32438747504683)) (node (lf 7315480589) (lf 9298113875234985246772) (lf 7315480589) (lf 7315480589)) (node (lf 68727060930605) (lf 7748461248061741924360) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 82209907356971112272592904) (lf 3309933) (lf 9002956957358282653738) (lf 82209907356971112272592904)) (node (lf 7583670289) (lf 9298086833846011674640) (lf 7583670289) (lf 7583670289)) (node (lf 133605361361107) (lf 8265123247394833252438) (lf 133605361361107) (lf 133605361361107)) (node (lf 68727329169461) (lf 747674511205515276) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 31337759301653) (lf 878301993096364056) (lf 909834881834975292) (lf 31337759301653)) (node (lf 101717107957927) (lf 8265105198911463276568) (lf 101717107957927) (lf 101717107957927)) (node (lf 12765696389844703002650) (lf 93465736896554) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 8389615723) (lf 9002749779680795328532) (lf 8389615723) (lf 8389615723))) (node (node (lf 2214797329) (lf 927848737702264884) (lf 990907380299087946) (lf 2214797329)) (node (lf 581699) (lf 9297942734051098345516) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 7231754255613330292744) (lf 1876069) (lf 1876069)) (node (lf 2105585) (lf 9002947938064399990804) (lf 2105585) (lf 2105585))))) (node (node (node (node (lf 1335429) (lf 3277077) (lf 765702100633337892) (lf 1335429)) (node (lf 6778363941) (lf 963877535123947578) (lf 1098999269451268178) (lf 6778363941)) (node (lf 15503843527) (lf 9298113870836938735660) (lf 15503843527) (lf 15503843527)) (node (lf 7047274567) (lf 9002677715489687502856) (lf 7047274567) (lf 7047274567))) (node (node (lf 11476787339) (lf 3342663) (lf 1098969576328626214) (lf 11476787339)) (node (lf 3020251149) (lf 1080943082922541072) (lf 3020251149) (lf 3020251149)) (node (lf 113813078204559) (lf 8265123229802647207990) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040911023) (lf 7674755336560062316552) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013723795) (lf 3416479) (lf 7748524321546269409330) (lf 12013723795)) (node (lf 8929061901273753084066) (lf 837753097467166744) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 121510330785989) (lf 891787499385962504) (lf 121510330785989) (lf 121510330785989)) (node (lf 134705544077493) (lf 882782497342455820) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12416393353) (lf 113262784528412) (lf 114356457701436) (lf 12416393353)) (node (lf 8120639513) (lf 1135001672419213340) (lf 8120639513) (lf 8120639513)) (node (lf 1135030266232520916) (lf 909834881834975295) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 68727329366077) (lf 7453286327881157722132) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1409392645) (lf 3178789) (lf 9002839860469435924516) (lf 1409392645)) (node (lf 127005875364007) (lf 963886879429279828) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027366537) (lf 8264961095818015064110) (lf 14027366537) (lf 14027366537)) (node (lf 66528037642343) (lf 7231871349203642138632) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 79174300680324) (lf 3342675) (lf 9002956955159259398182) (lf 79174300680324)) (node (lf 59926403915789) (lf 6715398548333900709904) (lf 59926403915789) (lf 59926403915789)) (node (lf 6510223377) (lf 9298276008120105762874) (lf 6510223377) (lf 6510223377)) (node (lf 132507124957392) (lf 1098953083654602760) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 83418980840614172431630340) (lf 119859854393379) (lf 120958225317938) (lf 83418980840614172431630340)) (node (lf 64325255864357) (lf 6641611576436974796824) (lf 64325255864357) (lf 64325255864357)) (node (lf 1761367) (lf 891789698409218060) (lf 1761367) (lf 1761367)) (node (lf 16577880279) (lf 7748542315054057996300) (lf 16577880279) (lf 16577880279))) (node (node (lf 10477894764999764770828) (lf 981891932693938220) (lf 7674755369545411149892) (lf 10477894764999764770828)) (node (lf 102816351084699) (lf 1080966172666970140) (lf 102816351084699) (lf 102816351084699)) (node (lf 1585337444088922144) (lf 936859779543466058) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1007727) (lf 9002839851673342902292) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1105927) (lf 3309875) (lf 7674755351953225105444) (lf 1105927)) (node (lf 7046750217) (lf 1008926176385433690) (lf 7046750217) (lf 7046750217)) (node (lf 129207314800843) (lf 8855446057362144362542) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315742763) (lf 7231925392399170682888) (lf 7315742763) (lf 7315742763))) (node (node (lf 11745222795) (lf 3514795) (lf 7453367404769078444074) (lf 11745222795)) (node (lf 96218677297294) (lf 8264961079325340647440) (lf 96218677297294) (lf 96218677297294)) (node (lf 50033618231379) (lf 8265105231896812109908) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315731) (lf 738667308729532428) (lf 16846315731) (lf 16846315731))) (node (node (lf 5838921751) (lf 963877532305375248) (lf 7748569360841078079544) (lf 5838921751)) (node (lf 134702322458773) (lf 9297996766251510611992) (lf 134702322458773) (lf 134702322458773)) (node (lf 2040023) (lf 81371108990996) (lf 2040023) (lf 2040023)) (node (lf 136905775554745) (lf 1044912086612508684) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1319067) (lf 963877534318641198) (lf 1098999268511744068) (lf 1319067)) (node (lf 95509714816837451367415836) (lf 1135030259721961500) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1876163) (lf 14764834879) (lf 1876163) (lf 1876163)) (node (lf 8658067569) (lf 7748524305053594992660) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1122313) (lf 3277117) (lf 7231889380094826070054) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 6715299469142098378768) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7315431437) (lf 8855446060660679245876) (lf 7315431437) (lf 7315431437)) (node (lf 1957999) (lf 9002839845076273135624) (lf 1957999) (lf 1957999))) (node (node (lf 114908697043081) (lf 3482023) (lf 1098971775352274986) (lf 114908697043081)) (node (lf 32439150206995) (lf 9150539902853831098384) (lf 32439150206995) (lf 32439150206995)) (node (lf 8929206034056162730178) (lf 8855446079352376918102) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 112434528969722038816768052) (lf 7674611223571009454092) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10330320810210796666888) (lf 954870333587488792) (lf 1044942872669356092) (lf 10330320810210796666888)) (node (lf 135802102669479) (lf 8265123213309972791320) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733439131) (lf 936846585403932722) (lf 121510733439131) (lf 121510733439131)) (node (lf 8255266907) (lf 7748380189865518874644) (lf 8255266907) (lf 8255266907))) (node (node (lf 1319065) (lf 1008913530995081268) (lf 1044956073385853002) (lf 1319065)) (node (lf 1630403) (lf 9150395803058917769260) (lf 1630403) (lf 1630403)) (node (lf 7047258149) (lf 8559919828922833928200) (lf 7047258149) (lf 7047258149)) (node (lf 3195139) (lf 120956212051988) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1335431) (lf 3408153) (lf 7231925407792333471780) (lf 1335431)) (node (lf 125906229436549) (lf 1080971125435793466) (lf 1099005867192123496) (lf 125906229436549)) (node (lf 8486466157489704943750) (lf 8855446056262632734764) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6912794663) (lf 738665109706276872) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624500363) (lf 3359055) (lf 990899681301659686) (lf 13624500363)) (node (lf 59926403964965) (lf 6641602564839673528336) (lf 59926403964965) (lf 59926403964965)) (node (lf 8191291231262545068174) (lf 9298239977124063477814) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856946281) (lf 7748569334452799012872) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14161436819) (lf 3539325) (lf 990902980641898546) (lf 14161436819)) (node (lf 1482805) (lf 1008889885857382424) (lf 1482805) (lf 1482805)) (node (lf 134704470319253) (lf 120955406639112) (lf 134704470319253) (lf 134704470319253)) (node (lf 9150688575524852891828) (lf 120955674787852) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 6107144219) (lf 123151745048604) (lf 1098993765584617532) (lf 6107144219)) (node (lf 16711622839) (lf 1008901980485435420) (lf 16711622839) (lf 16711622839)) (node (lf 1826911) (lf 120959433171012) (lf 1826911) (lf 1826911)) (node (lf 14020102025498824900668) (lf 8560090972305744085012) (lf 14020102025498824900668) (lf 14020102025498824900668)))) (node (node (node (lf 4630683653) (lf 3162411) (lf 120957285400612) (lf 4630683653)) (node (lf 1035923583015338118) (lf 1008922877850550356) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1908945) (lf 8855274920576303972398) (lf 1908945) (lf 1908945)) (node (lf 13282196226605860044900) (lf 990883186613731336) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 94567664820356) (lf 3424599) (lf 9003056034351061729318) (lf 94567664820356)) (node (lf 95119165653132) (lf 8264925050528321617936) (lf 95119165653132) (lf 95119165653132)) (node (lf 15101206735) (lf 8043744299713359953998) (lf 15101206735) (lf 15101206735)) (node (lf 1990771) (lf 666609714691473420) (lf 1990771) (lf 1990771))) (node (node (lf 117110136283283) (lf 107212047613968) (lf 1098976173398786098) (lf 117110136283283)) (node (lf 64325524299797) (lf 9297942723055982067736) (lf 64325524299797) (lf 64325524299797)) (node (lf 12618104422856248573974) (lf 120955675074572) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577650871) (lf 9002920912068589207564) (lf 16577650871) (lf 16577650871))) (node (node (lf 10478020867438799912972) (lf 1080958476085649452) (lf 909834884116725828) (lf 10478020867438799912972)) (node (lf 137451504287898) (lf 1080977167783411740) (lf 137451504287898) (lf 137451504287898)) (node (lf 17248821469) (lf 111057922941002) (lf 17248821469) (lf 17248821469)) (node (lf 115457138689183988937637950) (lf 120956211658772) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 4764852231) (lf 3408183) (lf 7748569349845961801764) (lf 4764852231)) (node (lf 3825508361) (lf 1080987066810892384) (lf 3825508361) (lf 3825508361)) (node (lf 1053955576127045770) (lf 9298276001523035996206) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943819) (lf 990889783683596296) (lf 16040943819) (lf 16040943819))) (node (node (lf 13892968591) (lf 3260771) (lf 8560172049193664806954) (lf 13892968591)) (node (lf 385069) (lf 8855274904083629555728) (lf 385069) (lf 385069)) (node (lf 50033618214931) (lf 8265123246295321624660) (lf 50033618214931) (lf 50033618214931)) (node (lf 2007157) (lf 8560027917512914272268) (lf 2007157) (lf 2007157))) (node (node (lf 12282159251) (lf 1080971122617221136) (lf 9002947957855609290808) (lf 12282159251)) (node (lf 1098979476296204436) (lf 8855364980474223640600) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 2040021) (lf 909817291058266148) (lf 2040021) (lf 2040021)) (node (lf 16712114409) (lf 6272631656766815633428) (lf 16712114409) (lf 16712114409))) (node (node (lf 1269911) (lf 1008913530592428078) (lf 7674755370644922777670) (lf 1269911)) (node (lf 516143) (lf 6641611587432091074604) (lf 516143) (lf 516143)) (node (lf 1892547) (lf 1099005860212703327) (lf 1892547) (lf 1892547)) (node (lf 8657969249) (lf 990902978628632596) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 9731907717) (lf 3547567) (lf 8560090982201348735014) (lf 9731907717)) (node (lf 129204361732267) (lf 7895891089861657165840) (lf 129204361732267) (lf 129204361732267)) (node (lf 1695823) (lf 9298276004821570879540) (lf 1695823) (lf 1695823)) (node (lf 7584210991) (lf 120955406352392) (lf 7584210991) (lf 7584210991))) (node (node (lf 936836693155233932) (lf 3342709) (lf 891810587452342322) (lf 936836693155233932)) (node (lf 92487031301390908245950482) (lf 8855401004873196158992) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8929206034056095482002) (lf 9298276023513268551766) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905641320661) (lf 7231925394598193938444) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10330428900450345582600) (lf 1008895936929988632) (lf 936857579513495612) (lf 10330428900450345582600)) (node (lf 1107986675685277846) (lf 9298167903037351002136) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 120410684874907) (lf 882806688410271800) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599003) (lf 6567806583544469602324) (lf 16980599003) (lf 16980599003))) (node (node (lf 1335331) (lf 878304194132918326) (lf 9003056054142271029322) (lf 1335331)) (node (lf 6778691653) (lf 8855256905078282829868) (lf 6778691653) (lf 6778691653)) (node (lf 7852564549) (lf 6124985639985762959368) (lf 7852564549) (lf 7852564549)) (node (lf 3293443) (lf 1098959680724369428) (lf 3293443) (lf 3293443)))))))
set_option maxRecDepth 524288 in
private def p34588 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17ae2f59328a57f183495f52e984124ba2923c20b248d14ce0298532a713181438d538782120bfc9648138a70b0404035823ea70705e49c0c8d110432424410502da05a142481b537f8476090431582daa6fb00fc201537b82724de696f84029033232c40c8136a6ef181432693758bba1c6a430c90910c14dce34786b4a6e307d4080536f836637e29b6c23b047a00442e88226a6d71bdc9b4c40326cf222447e536582124cca85bc1b31ddd3dce7b990b6a6c714940a4536183ee0f9a9afd2e511f94d760398631083d4d6e06d80d70059100e1f68402a6b300642eb80bea13b177c010823e9eef05741bf4f739ee63ddc284909c9ee7141c2818f72a6af082402393170ba202fa9aac2090c4e4ad40088240a6a706740dc53518a0e47329a7c5090a0e473a9a4c1a9019e079245ec7dd0b4a4d2426b88c11186248c48b88cd117a16dc0e1853ca69b1f7499f934b83da23640dc882d90fe20b29a4c1a10ef2135c2b7534783ea06622ddc5a10b754d1634586890bd94d0e0ae837a8e9307b42d087dd0b6e1d249a0c8d1120f2424483533f8b4207b42db533d9cfe38440d98df4a677189c32652838bda19349519282a67311ac23b8f3ea5bb183c96e533790a2220299acff923ae141490b533387da00fc09b92df08054cc63f187a6a16f3df485b85052149467e7e2919f0a0a45ea997c98700f22582996c7e325064c542f6532b87f2199c2f653298bbe00841205327808e019c04153258cae021c2e7827711c6211e43e8846a64738d46ff81b31bcd4c8602a8404a63f045427e531d80320084041531ba62a4c5a98cc01d01054c5e0338240a62b18bc31587d0a62709ec1de42ff840e0bfa27dc3fb022a13ea988c781077d4a0e3f1928287cb1f9c1f2530f87f613ea404c8cb101146d68da91c10902472a986c20b0c4e08f2985c1f707c94c263c083c0a60f199c04f828ca60b1f54374879aa6074c0477982991e454c0615782951df548d61569234a5ff0b6497ec6970d2617b297dc205010e09e279ccf391e5a11ac7a952f98bea100a97bc47308d246ea97ac0eb01da37aa979c05102894bc6134824f1dd9390e72182511d654bbe3eb879aa5db11b48ea52eb840a023413c488991962222974c60f00aa089a973c60d0e354b964658818a5c701341104229809a08a2970c5230e394b7e445881b90fa206a96ec055017d244e3188912a5b704c40dc52d98fe249fa96bc7e70f554b563f892d383fa0f9a968c0d301fd4b3e3f383e6a59b16843ef84bb0b714b2e0fc83e6a57f08241ab92bea4e717e40199272a593214440952c783f64a7a3acc7590eca1f42962c08d04ed21464878850a58719c43368c22a58308241a892bf80a2089a95ec1f501aa03f295dd2bb0c0217f48ee52bba0a217e482952b984b6093c80444ff823e13fa1b4c3dd06d14ade4028882a56b182405f52b387ee01b406f841e862700b40af831306fd4ac630492af857a4ab602680bea557025422e484d92462132954c5a10b7206dc953c8cf254b245c41352a38efa1dec2f652a183f24a7e0698100844b197c34d40bf8412089205dc0bb002602fa11fc20b047d4a7604a845e9227082c48952938fd60e7c1f44f359e6a472494991b69e6b3cd4236846b1e8d3cd68f584771e694a6e12490649d2f3a24752846b1d2d4a6630287610c994a5e1fb81f9020201b406a841e820707e40815295833e15c2949c46f08d63ca2250c5af01be1282948c09508c14a3e7a1920b08ee471246ac8d711a94a360fc8100a5171fac3bd86fd0f4d4a26025924300594a1e3bc81a107614a163c492838d121f42940c5ab0f161f4293fc1fd07d149f6069927b83f203ea93cc32d0a12042409c52778c3e018420848059222201293ac68f0d7149ce100833d056a0862938c8bb12462072937c7f5110149b62e788e9121e236a935c20100720adc10c526981ee02e2442c88511d724044755267867a49963cb86f88ffb1ff447d86f8a4c71cfc0b3837ea4c3179c2ea8404a4bf1b643c5831aa4bb141c0858138a4b718041a08218a4b307b40ea85b7105e248c466481787e61b0408584e68ebb23cc40b47558eaa1d743e8525782aa1ca492ac17d0ea2494e41188d7121549462958148a49f1a3435c524d8d1e0b72925c3dd02a61cac1b5875110ba248c481414f8c12088a0a4c14f002a0522924c093016949161fc9244a48f189c1ba806f04811af635e818902891af692181e50302051235bc6b70f8a1af2922c667013e117a91fc7890779001e0038005247d490e088810f03c9490610483510441128634c84a08f5f16bc34c84a48f5b1eb43e087aea467083c1a79232a47f1b0c17f48998b5e128244ac8cb1129223648788988feb1fd4446489d91ee2272299c3f50a6520fe487883ea47b195c32a90d691671ff445948e78c2e103a3fcc7f911cd21563fe8854911f1fe444745338c1614cc202523b90a621064808840a4730824114481191a6059647b881082c305840b2802c82bf058c0af802c82b3056c0ac802c922701cc120472390d2248c489471d8e46175438e523785560aa41498efaa46b0ac414b90d2a467044c3688318a4631f1c3e283f707f21292916c3f907ea48b48c7922f88ee45ba916c46f08da45e2915c6a90d564692914c7c700d601bc0f25227809e1012912c04b0299) (ReplayFast.packedGroup 6 0x30c661882e718f550c609681b6a85f230c467542d873a4b62a15c60d0e3d4f8e9f18402a8531f8c93a53f580ee111a9f9d3f504f60f9c0eb81db27e5509e0ed83e6a83727e4267941aa84b22ec46685baa8471fbc965541b93f21334a0d541f84f64c22a0dcc79283631eca0f82ed17ed507e63d8c79283e2eaaa10c12302f1507e3ef89f9283231fc2dd88cd10d207e41f387c505ce30c406993cf05b6318c13693ef833a4fbaa0ec07702f9506e0f68baaa7df0f2c9f7541983f24b3a450c8c31141505e2dd9415a70205faa09c7c30f921eaaa08c89f0915503e39b87d0a81b112ca05c685091550263c283bf0dab1b543e854078fde0f9aa02c7c505b9500e96a8c78a803199414753ff8f120f029fdc26d058927ee3bf858d0f5527e696a93fb175631e456889fb13f21fbc1f383e303b607740fb83a705ca30c4347924d046e0ddc3e882eb17ee4f3463193fd18fe4a8c3249372a7fb07ac9fc93d587964f529fdcad105e231ea9fcc7d90b754fde3f39360a7eb09ec3e087c5078207849e653f3a79a1f2c1e053f1833a4fbe3b983b2a7db1fbc35d53eb8b764e040be53e985ae0b74349828ca7cf06740dd93e5a54a233c2da53e3907a222a9f0c1e303314f7e3bc844b0ae11236066848ca7bb1e2c2c453db816602c401653d98b12161c275859ca7af055c29f53d5833a07b446792a5015206ea9e9c04b016d4f460688100a79f034c9e6c27b05b521f633687d7033e1dc4225879d10fa15c29e5c829104205e29e4c79d105b20b448f53c781aa04029e2c1a10ef20eca9e1c1a10ae14f060409370a77f105c2f653bd80ce08fa218c43102014e4e9c985baa777189c11f53b982aa05f29dbc81f02ed4ed633e848a90fb21f448e52bd81024af29d9c1ab0f16161a9d8c415093d4ebe09681b8a75b07b42dd53ab81a60b6a9d4c047044d4e9e95381baa74b034c9cd53a380360a329d0c19d03754e7e0dd92a70b754e76023932c903f4a9440f539b8d1e0b6a9ccc69905b54e5e4598886a72b19f435653938f3a4e4647988cea6ff129c2dd536b911220c2423c84710654d26028932d8c12089a992c8dd11994c6e40088cc80cb018c03281e4a6031ffc41852f983aa237a976c68d09454b1605a92a98036020a94ac5ff26d549e63b888d6a4cf1a3435d525b808e088292cc7d92719492e43888d89257047c36d831a92531e6c2fc879c924f082c9964925840a4c92491c5a124b12486105937e917b1ca445e491784164c6a48ac1ed2551244615693008b6f1f742db46018c02499a487c38f249524262d59348920311bc97648fb806a4be2202c3f9080923de32e92c491cf1fbc35c48d78b464a52465c3ef11cd232601e925a90ff00fc93c4279840a09e213bc20504ed11561f8845488170fbc205441187de10421b5c3dd06d50db61ee836c86cf0f741b3436587ba0d92168c3df05a1086610082188603081c18044e587e61392206c3ef0819103e1f7840e88270fbc20944e187e61382274c3f309d1138e1f984e28adb168c2b645718b4615c2245c5a7091520be43f882e90e321fc438486790fe219a0eac8d703a920ae46b882a90fb235c464482391ae208a007c87d001d21ee43e887a907b21f441e480b90fa202a42cc87d10b11ffe46587fe901b232c40648b5919622d247ac8f711e9228e47b88a2909f23dc427484b91ee212a45cc909117122fe48488be91e7245c48a48c3922e230a44dc917113521ae48b886a90b7245c42d4849922e212246ec92311b9200649188009183248c46048bb924622ea44fc923113d21a6491886890bb248c42e48f191e623ea43bc8f310ed22ae48088aa90eb240443a468792221a1a454c911115120d648788348fe7243c3f948af921e22ba3dfc9270f7d238e49587be91c324943df48df92521efa46ec9210f7d1a1e47886868b9f237c2e748db91ba173a41ac8db0b9d20ce47185ce906323842e741d590660752417c83503a9209e41881d4900320bc0ea400f9002003a3ffc7ff001d1fee3fd800e8fef1fdc00747f38fe6003a2dcc1ed0b4216e44678917104e06740dc89150ee61e6c466892310d20cb41d8538f80a614bc9ae43b587b60ed21d8c3db07610ece1ed83b28adf168c2b7453d8b4a14f229fc5a50a7d12362d3848c89cf0fcc273538d8b4216da2d9c5a10b6516d62d085b4a62f082c98b522787ea489a990c3f526414cae106932aa63f0fec98f530b87424c2a114c20904514b8e10492e2a59b07cc96652eb8cba4baa968c1f925a14aae1fc92aa89ff1b6c27f529187f24a42935c5fd24d5497e107925ea50f0f6c943414f8412053a94ec3f9253949de1f79276a4c3013c930524180a24902113c209044d088610482208447082411144a58b5e1292143c20d050d0a2e106828a85130834144538b87f2489a2c0c5ab0b014d761fa840488c70fe4231445d87f2117222dc3f908b5127e2d7849e893b16bc24e44a38b5e128a27bc3fb09ed09061058240847b082c11e42438416090a146c20d05190c5610783148633083c18c44f987f613e211dc20b0475152e2d6854a863b083c18e4317841e0c5a18dc20f06350a3e106828e883f0fdc20f445f87f2117a230c3f908c113f61fd84fc8b1316ac2c445858b5616122c1c5ab0b05161e2d585868b8b16a42e2532987ee4d72983c20d260d)) (q (ReplayFast.packedGroup 6 0x18f42d093f3162e12d43b987bf0cfa2c64261946c8f7f1ab447a87be98033acc12d906e976707e41f04bb18c06100a3ddc3a30fd60fa223dd49919062ecc3ec81f102d607e406994710126334c115826d041a0284a11847b01660af49f983e707c21f0c3e383990bd6244c3dd8bd917722ec43b984b50cda054c2dd88d1119e2184479836506d61e64179872d0dbe2f341ae81610a96490c28a81468f7707c4600866d0f7530760ce83cb28651eee3ec81f1181e3214a2e84b502a62344469886111ea0dac3dd86ad04d24faa607c3cb2791300665983cb292d11eea118c83176607c4a38826d014211ec6008c0f07a60bb4a4b4c0188f65274a118c83176607c40fc80d328e2334c1f083991802303e1768bd898031f6404980a107a60a140088043009a09048218627234a098c74142858bd607e41f3820d01a60a140cd81a3037600b49528067119e4dfc950447ba93a508ca4c8c8317661f640f881f901a651c466982d5045602846128b9529220f9c1f087c10732244c600815328ba12d446888cf10c2226c23d8449094a0d9460782f308960efc0d58c1ca923526ca48549fa43a09a4757549da846320c5d9866d0ce63092a4dcc0907962e52a19d43327e152660fc838507c1525e5ec8cb327e20674a19549198124f245ca4c8383f2320c1f04f399e7209a412d90349e7339cc12e8e1c9907508c5d987d903e207e40698cd3045609b41c283992922320c0fc80d319a60b549e68f38a92307c40a9948910ca235441185bb02fa129c03b92a099075244a4b8baf0796320aa4bc63d0fb212d4336938d24532344469890711ea48a43a85491a92218f43ec938d11a2233c48388f30ea21ed4336879ca9231f645d78c8327e2492c9c64f3983f20f9c3e387c1280e034ca388cd307320e145d987d903e208aca0c94910022010c02682412542176c31384a70b76234443094891e722ebc5ff83d30ce651268d282691d053ce60f887d90b76234c47a88d1120e20842d8816b0c7a1d4c3a88f390f7616742cc86ad28921e5ca4ac25b2081524696194709e731d4c3a88f3924531eec3564f398f2e4682142c5eb0f8e1f0491481e504820a1479c4bb3a9222ecaa49c5bb2912219e43388d8a92307e43e983e6976707e40698cd304562ecc67fc39907c133b60af802d060a0dfa669c2dd190f1f141f34bb3a8e2024c10680d303f20f9c3e087c505ba17ac64392a10086019c98b802d0bb62ecc14681a319430c241df4bb3a8e2034c0fc83e70f8a0b7464392a1262e17449578077122651b41f083850fd6501c13680a128324fcc6508bb3095212d46684ca19942342c669815309564faa643c0d303f20f9c3e282dd122617ac1f083850fd61f0ca0381f128e2024c136820d01425064253949101660af49f98bb317ba328465b8153033a16ec48a88d1024604b44308ced06ca0dac179872d06ba33fc0b085130a952ece0f885bb11a22334430890710d252246438c9f1766067431e87530ea2245436f87b502460d7417983b4a923129c0f885bb11a22184a48948918060bb464f549198520bb4685548f8482004405e52898126083494452c3812602f264dc90f193530c661892c3183d52360f6819f274f4e9c9c6546383da518aa45c38f28f952261c781530e560daa618d2c30ce6341a142c20d050a30c41df487d995e34245ea83cb10f9521e31e890ea90b4c1c10685890136069414685e5005919be337879ea907059c2a5548183e205f2a3fc7290e9951f60a9946e9e73176c14649019e7224048dd847723f151ee08e811903c951e60aa946ea8ef19c43368c28a8eb2cd43368b30a8e719cc3388b82a89351240d581e502a205f2a24d307051a008c04d890928921622a38d27d08824b42a37c7dd27d707c49f5487d999634146848d0310fa2f52a34c011003602f2584d4691a092bb65768d05161a12c46674aed95da12ec2598cca95db2c242578aeca8db1a6406f84a2a8d74d9c378544582ae51129e1c779278551a62548ccea8cf519c58484b51619519e25b84b91a095196368871ea8c706743bc83b3286750cc0dd531b808602d20dac5a102aa4c6c2dd40e7833a0f6c0f580e7036a03940749461904e20840ba40e790522094410880101ce05d2a23c699288d517e21384a4a8bb07b425a93f8a8b71dc43ce5459a86606e292fc31b24be1b6c2c254578f92497c1bf54558916514e45188d2a8a34e349c8d3910f35513e43388e2a7271f649c9544d85ba08d41d3544b87f60fe42c1544989d605a2a23c0df05b951163968368a8871284983903ea88300740a2543fa83605f240fc81f0369229641788a4a87b06940f2543b8b0e50e60f08898a86f20b40dd5433905621ba9e4c19d0ee64f240dd541b9042209aa0ac1910291186602d86192601500e416879aa7330f6c434880107620544179837ea12307842c3503f81be4e6263fc7f10b890196032808298f74e449c64c799cfe4244124903e95a3078408049f9a80627e45689423096a31ea631c1ed025a505499f4ad195a227e463181fd096e31e2631cc63280e31ea631c4b913f130c608b802c97ef174c2f1871e9757183411149f9975650644fc4bab9756506c63f8c3117ee0f4c339919698632eac63f89f928660f2c631942327e630c2a1ac0c1100150ce63f89f92836508c63d866d232d) (ReplayFast.packedGroup 6 0x17fc999453b873a0fa229cc6d10635121e02b87f2890b14ec29c8487090a4be2065c5230f4d032606480cb0fe5548e483875084531834114535fa6be1be227fc4ff0a691f1e3e381dd07cd4bce08992f2a9db1b0c08484031102222c4438851103653b227fc3fb09fd54863ec879eaa3f1e2c0d583c0800f17fc47c88fd10a222240038402aa3b1d34a8dd341271954660fb83a507d1545e26084a2aa2b168437385b72a274d043a652c9a5920c02a88c62729fd386e70d832b065a37f270dce030682386a45ac8b510ad543e3bf8580aa1b1774120550b851654262ed823eaa0f199c23055058f1a166aa81c61700ba103aa80c33f24ca06cc47e92e524b953fe1b78240a9fb1e043d354fb86de0c62a7cc7c90f8653de38987a6a9eb027404f83c0a9071cfca4154f380820862140c281034e0eeaa72c10d06460c04a728218a8cb0d3ca3254f1804602f2a77c573263d53b647894eb860221fc1e586f8a9d31e3c3c994e791ba240c3a854e590a220daa71c203045e08c498054e1821a1b2427354a9a952237a005c00b0601537e3b1871ea9bb23c447648338602216441954db90a221caa6cc5d30bc61c62a6bc109007e04dc96482fea9ab166c2ae8598a9a71fcc40954d1802a533e01180b6a99b16242cc52658a0e1b0493240038756000aa65c10b026d53262f1828ea98f038405b52b7a56e100a418c895106153163fe8892908f197442392eaa987004405f54c182aa51fca5fd25302f152f62b984f6a97700440a553658a124d92a5cc5e30e3552de00e8242a96b024c14754b38bb6184c94e847f081d52c6333809f051d52be32b8834a95b00549ae54ab9166224aa54c5a7019a0752a53c88f0fed529600d80b6a947123c92254a18c2e102aa4ec5732521526e30b8834a92f1424201548f8c16523aa48c6cf0e31523e2969226a90f047c36d831ca8ab181c913545191d619d2001c003000a09e491d83008def04dc9af86f6a8671b4418b52fb8756195c97d540b8c0a1c7a9f8c6172793017420853bf8d9204342725395822a052a9c8c60b0a4e4bb29bfc015044d4bb6024935ca2bf1b0c37b4d098d9e4c7a669c047196718341134caf80ce08ea264c4c925d9328e1ed877311b91b66106820b05b11b5636c86d486cf1cac17a838906cd326e3b9879c990b3eb48af83412061320e05481eb037532063f681fb09a2171263fc0cd281530c622b93be97fb1f0c3e686b48a7f1ca40aa853e97ab1dc43ec81ed27f20f449c84bad83e6031ca2a85ba96ff07dc1f04b578e5205543ee81f102f22074410882311762344485853f0b761d4420384a70c6a111a5a8c1ab0f161612595c7d928a12c9606780d100592c7e0ce877307612c5e0fe8c7e962b1cf41c1487d889612a48f348498e5a1efe0ab836a8ce30f4c1e58c06850b07e40698285190e0b6a23dc1550e5214f2142c1f90f765064069826d19a608aca11828508f61efc9f992d507ce0f843e983a1073219c46828d0717a632b45bd8849193119c6338866d1a1119c6336867090930f2c9f8948910c221b2338c67116fd1efe23d82852846506496a8c3088f707e43df92d5283251c40fc87bb28460a1423d887d01a6024c669822b04da02846828d0716f6307c5d983991932522442f8849162e2c541e98bd2962b0aec12e91a490fb02840fc93f325aa0f9c5e98d07195a2dec3e98b1488f70a140fc87bb2846034ca388cd3283211ec9f992d507ce0f843e087c7073217ac4898b1f01ee4c5c592946d0c4e21f431e8b2a963f5064a38828508f64fcc96a81f907ce1f4c1f083a101a6334c1cc82bd0f7608ac9508b4d16a22c7c1e58b7f0ce234225a8c4a716a2320465794890c7a130c4318ca311ea4e5258fcbad163e521c5ea4b4da086096c7414b1583d2303a23dc1f908f61efe1d083e088f74b5414281f90f7611ec1768c2088f707e40698cd308f61efc3eb8bb307320a14115863d05da243c5fe47bf83f20f8423d828503f21eec0698cd3045650641cc92d507ce34243e986718c7a326a23dc28525aa0bb4597428583f22ecc1d087bb08f650641428b150f7e19b43388b348f7f0a1458a87df0f7e07b45d9839907420e140fc87bb08f6034ca388cd304560284a0c82bd27e619b45c28b4d16ae18f4395819d096a16ec48a88d10246218448383670e96307617986df06b92c563df81ed17660e840fc87bb08f6508c1369471014250645c18b1527e630745a94b1597660e840fc87bb284611eca0c8b830ce62cc2142c7bf03da2ecc1cc83a103f21eec23d942301a651c40498cd305aa0284a0c8b1517022e0c3ee8c0f16a64f3458b8b3107a60a14021804d18022c6612e9042962b1efc0f681f901a651c46698bb30732244c2f583a10f7611ec2d89423014250643ef83e70f821f1c58a82bd27e62c6431e8b2b2676491c31392990baa0794120931703360074950831d094e0d74091891496570af490e859918022c9610680d301ee019ca3693db248a51ec0d2858896332e146078b54962b07e406994710126334c5d9839912260e843dd847b162e2c5431e82ed16652c5e313948e962b024c1768b1501ee300405e821f255d2c56907946d095e2caa3dfcbb307320e840fc87bb08f6508c0698cd328320f9c59287d312262c8c5908b1507ba1cac3df82ed16211efe590866d1646))) (q (q (ReplayFast.packedGroup 6 0x4e2488c1d703c203ea3a2d1dd240211b47ad442b885626fc353825104d21d141578299200e56c480b47458ba617446048ee70c161d14238846708ea402471090472b9a3b623a2c60b0ba63bc43898bf5211a301c48885d50ba61f2cad88744a11b0f145c94ef1ab66568c488d009201a11ac488900a9dcf1f2c3e787c50f4e309cad18797202a38b4ad695ae9813174c2e890071c3e4ef434c8c090c1640e423b846b1dae4a7481d4c098c6a10ec30849bf8856410c3e587c504a209a480995b120360a5460449118f961244a7a845e8e8b0f04ad781a329f510ae3e587c50c1e18343d3842b0d561d14128826908e224441578c272b461e5cae290a49223174c2e8847108ea119c73c90891e2e57348b7474588561aac3e587c50c1a1e9c30785d3289e09441348745055a0a54ae183452b4e573c14a85d30ba256c44888e5121c24ef42328699253a439a3a2c7cb0f8a18343d392410c1e174cad195c5214643047bd8465067e42b45fa83452afd10ae3e587c50c1a1e9c30795c90d4e10ac1578c272b4609443cb95c5214a11dcadc8ef0885757243e587c50c1a1e9c21582b1053209441348745211e38d47739075008e024c9344745ab6256749818e472b6a4b8a215c6a70c1e174c613825104d210ac844908f08d611dc84695d31dcd10ae4df92410c1a56c4ae2959f180e0f6c3b9842b04422fd40238e851c0e0cb472a442b8c1a183c2f785d10e8a45c48bd90c921fa39e4361842b277a56d48b682cb1e2e185c49247458c1a174c2f7867708d611dcae895d50f26575c75f8d330e8a3bf2aebd5b52ba639eaadac7cb0f9e1f14ada55d59e4a4644ae9c491253957462e985d11cfa3c748c395cda77a1a6494e55c98f961f1430687a70ba65724a2782ad052a0bb412882692b860d14ad395cd2b9f3bbcab5907aab9b0a543e587cf0f8a56c4ace89112b6a3942ae4c7cb0f8a18343d392410c1e174ca2782512b92568cae290a321823decadc833f1dde2fd423683452afe42b2ae4c60d289e09a412892410c1e18d431e95c921823dec721833f008e08841a290812146572e01f85090d864a52ae4c7cb0f8a18343d395bfab8a56aaadec15527d5513e920860d0c1e17bc2e8917923523f0c01f85090806220442895bc8e8b0cb43618509007e4a543a2944f2aa13026adf8c090e121e9aad3c7cb0f8a569aae3c6c302120c02ae2c5d50ba61f2cad895af07820dbc1a2811b063156f69208fc30f961f3c3e2825104d256f484a55c3ab860f3c1e98ba8ab8731f41e68bdaab67568c61395b32b5d5706ae082af055a3b82ae0ced70562410aad8c5d30ba256c2813c345077d30262e985d11c56019c9de94ff05aa56bc813901b0756301c31e8c08ab7f174c2e887c51c56019ca7f95af2b5556f67418067008e245ca7f822106c2441c18f95bb8212557aadcc7cb0f8a4b8c1a295a6ab6f075c1f355b5922e03dc1cd9326ab670d245fa83d1172555fe3e594f5077a0efc14581ab0d3255faad8c2d5047e006c14555af8f960ef41df82d501360a2aad6c36f122d56ae1f395a305e207e4ad4ca8b15460f2c55955a787ce56960eb83beab472e4c3388c26ab43064c041559f8baa17441b794ff003a0c72aced59d055e0a54875559da32e0a64866554987e65522a9cc5072a71539636494e4908f0fc4423541783e2505a0dac1f10369513606d944c924b0a9449243138bce0c4a932c33f24c954563ea9514aa0317e4a804bad89622eb2337c7d70cdd16e61e385b8ab2b0b94aca559b8bea4df297dc2a325f55036066940ca7bf06849ef536d84124db22dbc5a10b6d56663ee890eab230a94ac855978fde0fa2a8bc68d2a2d4af626192bc963f0f2c58f48fb83da4fe247bc3ed11f5232610288f6840308044644d09808e4ad228fc51f1a11132606a84c8a6171f9c985559585be25027aed0151eba142480455939e7209641338e28ab23021c32b8276ab1f15cc230558d808a063c0a5558b8c42188c3e855898da20d2438f43698e560da2ac3c27b2a3d5616049808f05b5560e011801501f202daac0c7cd0f961b749a2557f8cbe118a036c06d03c955f62848ff4aaf755ec89e83411f3d55ee19583291ff925ee36a831a8b5f16bc06a81e492f325e44bd85ecaaf345d4235918aaaef16842d28cf8aaeb2c8c0978bc2aae7135c7f855718d2217b2ab7c6d10e3155b604e857b08c155ae049828caad306741e287dd03da4e3446888cd119e241c43492a50ea64a1c19681b8a87b16aca1e55198fd65462ab3c19f2ac555960f681b8aac707b40dd55618fba51faa56d4ad09f1557e36182fea84b1f740f8942508f555761a48318aab71b4438d55598c1a0d4c11155578c1a0d4c113548d8fba5232a6fc60d06a6537aaaac1130299554e3059226a92f00fca4b5551807e100c440885102120bfca449332aa9f024c145554d86de0c5aaa5c5250b2952be10285f1295d552608686c91065551e3768ceaaa8b008c0a653218c1e4c82aa1c10d06011fe63fc8882aa8314842ca553f903a05f2452c8a5091554f6089831a8ff31fe431f553b8da2044c1a7831aa9e7180ca7955398d824d7c92e55378bfe4da2a9ac8b30ff554ce0f895318fba4e34a97d3410ea154b645f8826aa5705540f887d92a534e0c9c65527872e495aa56c5d529591ff63fe8886aa4b) (ReplayFast.packedGroup 6 0x2c32b15cf450e8e3d22b14c32d06824092411c1530fb6522ca4086ab1046242c93456279c520cac730562582d604acaba5271a4e205f2a37c74728dd588e25781f121cd58860918534ac3f0c0c988561da09e096c7475619ac3209a412e8e24ac37054c1b453a183da0f249d05619a0c6096c75156178fba524e0f89492ac2b1f7c2dd561382a605e2b08c7df0b65583eabd8f6c903f07a440f8178a9ef53dc40e560da48605a2b05c72b071e1d42873c7df21ce16ea9b8c0d509864dc234dc4150d35506ea0d8178ac13046c0f256078e56054c92a5605a4a605f2b01c79722cd58060d581a309f957fe3ee95f782fa494c3a655f582ce0e02ae7c6e70ea556c63e587c50f55204640880eea9ef21741b55325a3fa3d5c23691d882eb1f1496581749c37084470d8e17065239920e1c1c31c2519c63e292ca8383468c2de9196837b06f40e081be843f1ba43eb88291056241c48e93050f3e1ed4afb417f8f961f14a7b4175843e02ec1228175055648dc15495b11ddd05d63e283e32bea2abcae28699181a096c122825d04b22e4caff95f30ce2307c0ba9519073a30945ff93250e561d3c481885d1092155460d4175955e571434c8c0d0ce2307c598812b02ea3094992817f0f6205ec929874e82ff05fc992c6df264905d609581eb073e2ffc0a98175103a217442495ce8ce307ac2589601166254641ce8c250ce22ffab00c12b2c022ffc1cf8c250fba505ab00c1eb02a605d440e882110ba23441b587b10b7557fe1d083a307322cc46128bff2b3257f696a8c1eabeb571434c87c507c60bb4178824504ba1f14afe95ff26c2096c12c92d505da56b477182f1155a57d43ef8c630e1a2a9aaffc7c526c20bc4176825d048a57f412d82591dc60bb4ad681e905e22a7c0958aa50f961f1496a87a7155a57d484784af11f60e7c4688aa11042054c0ba55fd87420e8c1cc95ad2b422a84acc92d51559070e1948e6082ff1d4c485882302f705fc0e1817aabf707240dc55f991f64a9c0df55f78d4e1d2aafacee305da0bc4ad695a1153e2ab4552812b0fb612bca0b55f397ea0bac56755f18dd204ac7e24ee385da3b8aae2d5db2b8a2abc1728bea8b731f642dc52b3a6524acc16b55ef84ce093480855e3abc657b673982511c65578e134824f210d217eaf1885eabd7025405c55db85da576aaf4d06505623b72338c72b0ce141b626b9424a09b413483655e780e608faadcce1904a238a2770c06f2b71217e80d82971dc1216e42d885eab57035cad555e585d62bd2af1c2b105323b52af0ce1b1c59577e57584a9160d57760aa81531929544e39586ed2a2616eaaa3c6e92a8d54563959514abb70bac16f8ac0abaf1a9c8e44febabae3faaaecc2f506d1575e35586a91ff53fae7f686a71fd549b69368674abab1f54374874ca5f31cac0a992f8aba31f740f885baab9f154c60d55cd85e22ab2ae4c2f1154d571617382f11539570e1738b26ab7f054c9f555b986ea0902adad5b90d5256d2adcd06f0d564192711c46b1c4556d63539062ab6700c471055af819223e2338c7dd0ce14c963e587c5264956b61788a70ab57024c16b55a7a70616eaad1c5bb025e4e0aad0c2f115615676609854f18354c9637686e918264c94613557f8ac6307aa69d2430289513e0f180faa64b16443d2503983f20fa276cc7792649305e5f88c170dd23052721c2f10c7a2ac2215c2691c85087e3e2842b2072087c1f14671aa5e16ea10fc7cb0f8a087c302860d20820abc76c83e703ee075c5c98671184e1c443898c1302922fd40988f6c8ce319c41e883bf06922fd29d1c12f171945b624892449db3087c76c86050c1a410415787c522da1c44389941907ce07dc05d81491dbe3db40d98ee385e22a2a76cc60d0c0a41043c686a920c60abc3e283e703ae07e405d8edf1db211047144ed9a0821f2c07495a9049e0f04ad89010843f1f2c3e287a7043e3b8c76c52698e561d42826d04d08d64162771c2af0f8a3b8c613879720e20f9c0fb81f916622abc03c84451c593b8e15787cb0f8a1aa48b6879720e2419c1f381d703f202ec2218ee31c5a03a4ad4824f078256c480a4ed9843e3b64820516da596423a76cc6071db143062588c0c9db3174c76c421f8f961f143d3821ea17f4d042dd421f8c12183c2e9821f05620abc14c8f2122ee4344971956b068a55fc235918c843f18243e587c507ce075c0fc821f2b5657141df83450442011c48b8797211e309a48bd0bf049e3ad210fc7c507ce07e40ed81d703ee490430485d30f961f3c7e090c117262cc4557812b00f20b945fa8e8117d6087c1a28399122e56841df93a305ad43063e283e703f219b4847c2f1156540e6215908f20723bc2847c6050c1a41ba846c72b29cd40e63e587c50f4e10ac81c85d3211a0a5484795c12036024cad8828b20260bb4ae182952036570404982852636093c715508f852a0ab42e986091eae43d4adc956aa11b1f2c3e287a7085640e4846906f2072423c8609012a1cf234c47a86aca183093c2228e2aa11f1f2c3e295b107ce075c1e095aaa11b1f2c3e287a70c121f2c3e2908d217a093c759804704420d141f395a52b5542363e295bea073469430490429de31f141f1442b8f8a10ac1f14ee79e3611ac78b4ed9a07211dc23584711dae40ecae9903c981311b479149bfa9a6)) (q (ReplayFast.packedGroup 6 0x1f3c3e69345124e0834107882682c70dfc1be8163047d5a5e2a78b8e8ea719c43a956578fb23df609595fa9563078c0804aa59ede09147be4a9dac8a23449c64827ad2e0e0a3a9c6930ea62ac2073c3c501cd1d4e349965b0f8a0f8c349969f0ea6595c0f883850fba168434981752b8a596434683992d525a9454e8aa115462a94b5383df02a606740668826ad4b1a4c0f887dd2d495aa63e295b72d415a9eb228aa0ad4b4e3446882e52c8a2f824d6c2e513595a8e17289aaad431a243e583bf0782083c185828b004e4d12b4fc693164d1d4e34996570fba0c7c1c286932b8a0e9c3458689025607c40ba87cb280e075cafd938d078a23444678821254a05ec0bc81c9036e03a4551875312812f96213854a954f2a9c5f2569b8faa5a6ab4ec123036d5a6e0f6967eaa93081caa452db833a0f1496d5699a7024e32b4bc1df07855a560258144ad27082c107837cad231984aa7568fa6821a5ab3fc3d12cfd57ee0f4938d11a2233c41092a52bf605e2b3fc6e92cfe4e32461c8c311c15a360b585b10ad11886310864ca8b32c7c1e5819d28b15a2e338968aaae31a54ab8568b8d265a2634e95c4ad0f0c2c1df567d8faa1b9c3a65641870a4b62604d18f181245e2b1cc019004e02f2b19d243028d578609786ed2ccd573e4dd9482ab9b012c0a355ad8f961f143d349bb841e0fec36d85ec937326e44dd85ecab430c1c1bf5523abc2386a7bbc3071eed544e394815503e216ec9f5947991a209a4a9153838c7a423a721c1f1025a4e0c99f475386220efa2b7c779034215ba3a7d3a316522cb40988b108d271f14965868f0d261d3c2b295a08e9f1f140fb83e907420e741c2868f2a321a64ae6874f0ac257223a7d5930fba1d4c5578bf50e9e2ffa3a9d59305e2390cb1c8aa10dda1cac3a48ee28e9f07cca894693a5aa1a4a34bc7530f621d3a349c6930abe1a4c34794792b411a4e347869702ea1a4c32687c52b471da41f14941928a25042f654798d1e56b434c81f12b9a564cb2988d1120e1f741cb854f28f20bc47218aa9211f1ca43a84693a11e1a3cad695a12b9207c434c95cd0d261a5c0ba87c50f9a573c2ab95a3137a270460d8b930bda055409686fd2cfa4f92ad1c6990d1e5734349869702ea0bc44a28aa9128217b40aa86fd2b45573e34795c90d325684ae695ad2b261f741cb95cf072e07c4b2988d1120e1f743e587c51c861d4c36f87a6a11f1a3cad695a12b921a64ae687c5211e155cb198aaf1836309c03c81552c7e59aab19c6990d1e57343e282f115520554b1995a38fbe07c43e287cd2c821dacb1c83852b4558ce3b183e2a11f1a3cad695a12b9207c434c95cd2b261f74b2988d1120e0e5c84795cf955e01e46318b92a11f423c72195cea8f32abc60d807928f15736b149632ab5b56b459855a1ab9a307aac9d5a118493ce6ac982651e715726ae48c12ad0b1f642d956838dce1e6ab40c2eb05be2b0a0bac7c526c205d2b3fc8d1119e241c479874d0f6a4c12553c2e5154d59f61c2876a91434f7c450940cacf716240ef854aacf307c40a993e4acef233c05692a5274120b63cd882d037159d637789f8ace7153c9944c7b98f6326ab38c50f0b1159be12e82451c8159ae3ec93eaa70b59ac8318245216106fe9de938482eb05d4a1181beacdb067497c566b84ba0944806523784d2093c12d901090bf48dc42f5669954a12a45565667a97e1d323cfc3cd0faa1ba433981bd105a1e7aafcc12b2bf1594e3ee85baa7cb4e0c2da53d982ce0e0a5d6c22d121d06fe0ba868f0c921adc25384cb175a06fcb2e817f01760bac16f8a8d158a19cc1e980ad1e4506fe34782eb05be29cc55f8a8d03e20f3409580ad27ca06fa5d6c1750c921adc26584a70d1a1a3c5d6817f164e596cb2b965303e223ec46888cd11a6227c0b293d9154a2a7463f940d08922aacb338ab10e1e5902b33c1750d1e596cb2987d903e21f2c3e283972c8a2a841cc83e903ae59962c396638b125986287859ca7b30b9403c8be3018e02a40774bad82ea1a3cb2c8b270722192435b84cb2cb6129c34687cb0f8a595c0958bad154a2a749ec8ab30f4e18343848711156205243ee941704d2597e12d8f6ca7b304ac3c683d111f654ac46688cf1552227c9528c7f281a55942248aab03364f625d6c1750d1e2c9cb2c9657025602ec0f8868d0f961f1433b82e517c602a4afc8bef0f4e182c3848711156205243ee8bad1d9e11ac76055f987a257e2b2ec2eb05be2ad2b2dcaad05ca2fa2a90c1e90faa31eca904b2794e20b945935659953e0b945ef4ab195620b945f65657951659561728b86aca72acc1728beea6e302049b856518f8a4d82b27c2eb1509570e17695c2ab5b0bb4ad6564d82ae14f2b25d5ab27d159261758b0eac8f5924b238ba8ac9304ac0968c6cac8f04bc5e053a3ac8e4e8c5c45647825604b45f85635ac6a591ab22c1531042241cb22817cac8f07c43ee85bb11a2241c1758ad9291659161349268ac8701e4a4556418f8a1f341d1876aac7f0e141f1563d8f8a58ee1cc83e2ac6b0bacb1a534ba69616eab14c4bb2c5158e61788a9eac6f0e7c3b5563589522baab19d0c1155d58c65c982eb152d58be58382eb183d58a62578aa4ac1f0bb4ad055e184d2096caf0481f833a207aabdd57b2bc3583cb1490709c37386caf0562d85d6) (q (ReplayFast.packedGroup 6 0x184101808d26015b5636086c31cb93a2e7458e091c1e140c70b4e8b9d1614242828eaa9d173a4c2838e8aa0d3141483456d38096146c08a54f1802a53c2b3fc6c10df1412e8258f670a0e414a348c691252255d214ec29d21e9089624a8224ac13083cb045295807e142494a46db8db659fab68c03d1c115b3e2fd92baa14f017402d90a6abd357a41558f47055257a2b66c7130c215b2e42f869282ff1f2c3e287a702fe1c14ab853e783da4f9aa29d45318fd5b267a39197054243aa7f8cff10a063f3aab2c19f2ac91dae385876a81fb07640f180fcad8f09ec16056c58f961f143d3817f0e0a4bf2925c8fb24964fbaafdc1a52bf52c262dd84b516115b0e277859c8d3718a434d56c18a424c82b24c7dd217e5582330c65f0922116a04bc7cf0cc20a3cb24809703c95afe1b481c907614e7e0f9939ead7b1b9c59556bb8952254a3a9d40d28a61d4a9cfc0a9273d5ae678780e91cd90afe1068209057d5ade0eb83e8ad6b24aca415399a7322332b02c1552c0a51fab59c7d527195ac61ca965690c719b464d47238e464fba427c84f10c55abe02180b6ad5b024c1604cb187a232c2b55c4ad19915aa635586a924455a9e90985bd24415a9619d8feead47240caea56a182565162b4ac72b2ba9594e0f99652ad1723cc3cc5609ac1200b2408c8110b75544e3e5951302fe4d12b44c1132d2940363ee900cad035344b4a55cf8d221054ae7567f823e13f2616c303185a0efab3dc6e90dda2be2b3bc82b037959b616083e70126075caf9565d802e009405b565b8d565662a52c0112949550e3619542acb31f2c3e6967a85a30334168545985ea51621e0c3c1063558263e781172c11593e7fa906b065244d28b4d1691e2611dc8a7564981365682affc1f12bfd58fe896832320cd58f681e910306564662b1ac5130b09045608a8146ac63054c1b2562f8cda4882b16d1970d4e4652b12c46d1fa557eeafd8588ac1f19b49c9557581aa127aa8ad5152ae957ee2c384f10b3901d60688074abe71f2c1df95a082b301bc0ac55e5872a5a6a64ac7290e563252ad0c661051d513e0ec944eaa2b58940988b68aa271c149984ab183b22ac2a60c2c5077e0a3a0acc7cb0f9e1f140ac534d8cbe117a7bec6d125cd3bc6048808f03c9029e3e29361014d3b66330828a98a70bd4a224c3d888e156420f4159a62a090a09ec159027a00b261bc3ff26012b460eb8ad0985b077c1bf4ba38cbe4a72053c671014d2e6e011814695d7148c2879580953b0e3c9a64753895216d2053c69305be1d4c0538a7305d61a4a391c7231935029e3a986932d024b54053479f8b423b6499f40a78d260b7c05341e7833e248a053c7530d2605d43e280a70f3e50641f381e703ae576cad096a1153a53043ee967727192a761758ab88f3f1d4c3cf80a70d260baca0c8abe8f3f029c3a9879f0d265064ad0479f8ea6029ca0c87c52c7e1a4c3ee965d079a3df2053c7c52596029c1c28ef0814f1d4c3498aeb2b422e8c34981750cee07a4ae2868d014e5aa43cf8abf18b2310c61b8c3d0faa1dcc2d380c707ba59b23cfc7dd03d20bac54e8ab6814f2e6c55f8c59185a029c095879e973707a45cd4ba39746314aa60c2eb157d314ead08692974707a4b1e8ba318b230b43ea86e9025653042a78c52974758f40f4869317371f74b2e967f05d62b12575c7530d26544c5758b9d151a2e8c5cd8b9f03e65452575d5fb15d631649a68c36aa271d4c34995132b430bac5465513abca1d4c34981750f8a1f340f495f32bf604b4a8996a907320fa4b4981d92b420dfc9a282f3139e51644f455138ea61a4c0ba82232cba1bb4a8955fb85d62aeaaf9cc57189a2bae3ee8aeaabcb1d4c3e292cb2d112bae0f88aeb025a4cfc72182ad119e072495281b6aaff0e54af0552f8e520554a5fd4bf0ea11d4e3e292cb0ea54d363ea934c8ea754bc3a9868f25aa58baa89c1490e3a3dbc1558ffea69b07a409686e72d4d4c0e96a895ca46b48d49814aeb9c86072457547538f8a4b2c3a94aeb825a4d323a9cef1070a1a3c3498aa70ea654bcb2786930d321a3cb1a47538d1e1a4ca97964f0d261a643478385073254bc5758aa72afe1d4c2a7951295d70bac57555138fba0bac57f84a92a2555fe5538be70fba04bcb1883cd2bf554be1768692a01b594c394952e97cf0bb4af94b279dc658c2553d60f2c591ec617696488ea70bb4af246938ea6159c34994230f61250611688488d271d4c34989410ac6596a4a0c693164e1d4c80689410abe2a9a4a0c7c507c61d4c34996a302a607c41c283a32cb204bc0bc881d10ba22ec1c287b1128217a42f387530d2605d43b1855717ce1cb4a2296a50a79403634987b112821a2c3a987c50f9a0e7c0b186d10c961daa3d8c7530ace1ec42af8752935b38ec12d900c8f635a2c5988c132d561a4cb458beb0ea61f1481c838507460e7c5fa8bff045a55fc0a9812f03e205e440e882110ba23441b587b113595aae34995c4ad472f841728aa0827b04f40cc4f7787363ddab28c1f3096216ea3a9d6510ea526b699f8b929187169c9ef8779118525060ba86890d16250434989ad2d452f9e55482e517cd1d4e96a8752ad4f054c3959666ad471a2c344869302ea2504b519344ad4b13541799580a9b7536c1eb569f89525032493d2ad017e011c08148278f96) (ReplayFast.packedGroup 6 0x22cc45588e5097a18fc23a80e111b6532c29088a8a99736746cc8d35012a5c9246dc5f30a1e22a46cc8d350ae6527436d94cb0c9e35d4371820711b522a69769227264222a2b98c04f2e5f025405b4db58b4616942d08db519a935761318d5cae3f4d7421185210a2236bc6e694a12956374a454c8a91a55376e6ec8ddb1ad314849908d689bb736942398da51a8a17cc6ed85031bbe374c01a88b11a46223ca50842f1b65376e6ed84651b7d376e2248dd11bb2376c2b985e3263e5c7c6ab572d885e5c8e1348d149a23169c2d1808d0cba1152453c5a70b4616942d08cef082a331a0adc551083d01a6034860f02b65c8c35285a70b4210ec12e8d1101da229c25e57238c1e35a66b48d66a98f044c0a54d698876098c69148ad867a34ca453c8a70fea52842118d5c9153098c686415b80d2181c0ad8d410c0e11d46ee415b80d2013c30786071aca37742e98d450b4e168c2d285a10d520aac0ad80b701c212f445388ad115e20f41008d5508ce37546de852f293a4a746e793710d8213a4082814682b702542338dbc80d3174c6a285a70b4201a4b918da508ea119c69a8d99012a527494e92911b3a15ec0ad88b71162206c45494c71b4218246ad8d690d5212f2a63cd4500d25c8c6d284751a6a174c2338d99293a367404a929d252215ec0ad88b11152169c2d086350d4a184425e804d298d5c966e980b70a0e5c926b4c0e10ba60254a4e8d9d016e010c6b480791a295c960258d48ae47367c034c0691b8311c46ec4db58aba33ba2f7c5a70b4a16842ae8cc080d311cc6e08d450bb2175c2e985ef0b3e5c8cb9285031bbe374c0178035007e22c444794a108e211946ab8db31a4636fc0348095253a00b40878db4ae4b174c23884651bb55c8e2388d42ae3f142428794caa9df15cc2328dbc9b8337046a254cb8b4616942d08cd50aa2337a98fc51b263d378628d94ee80d3169c2d2805700d210346d94ddf8a0637826e0cdc10a0611c423984651bbd37062f7847308e211946e08ddf1bc3100c9cb8dd29bbf174c6edcdd91a8636fca4e8dd09ba7168c2d286c109c137060208dc10c12359a6e0c4711bb936d60219291092e02542bd81e501ea02da6d3d2651b1135a6017804b1a92141c1a094ca82b71b042ec85d70b46169427484e1020a042c2808d49009600b405b814702b6062c2d74d59812a00b26a2cd452e3e369a6a2c4390876349c6ef97231ab235146e98db5112622ccb9485012642098c6b44d45ae4a174c6f0847508ce35146ed949d1b815c96b928d45009e5b6aa50c5a70b4a5282b95d3972e53168c2d2810b09c536d62d2843b0846349c9f88db4ae4f01742065723ae3e369cb918d690c1e4e3c6ed572588ea3782b91d71f1b4e096c693843d04ba377ab90c2691bbd5c7e2388de085ff1b2417f571d8fce0f8ab8dc0550c1e48e2b8cc7970bf219d2b8bd3a90ba24ef2b8ac58d162d5c4e37e87092ae15c4639a87d0aa4f07bc03c9526aa0f027ca83501f8fda1a342e281db09452e2680f834106563e52055c0ab153e02b454740ab815202ac5c4501f9ece0cb480f40db85b6036c12056758dce59d2b87d24501ae117ab86c0791c351b4e36b86d30fa1035e06b82daae17189c12057098d9a1b2c3e857078c1a1c82b82c0790ac22dbab81c7ed09a249d2397c7310e5e17b2b80c7eb20715bfe028822082771f2c3f3813aadfb08b41b5451d8a3a4d72b7dc5ff10fe1b0c9af56f98c5a1f42b7bc6d9005a4d6c03382dca10f091412c9086833305740cc56f58cfe2372834d06923b55bce54f82f117e95bc63e587c10d695bbe321864925455bb6a5a82c0add70284162413b82761ad2323c7cb0f821ae209dc6470c824a8a09ac13b000a04d28a8c3f722a1328604f94b1194200b2b74c5091ce549962fc9264aa0300dca8056d78c065b5a7bec34d1ef94bce1a592f2ac370e3cb0d448d8d0a12327bbc7391eed57d639f95f4abcf18c4af355d38cbe574a242c5a7090922962d388a49067081c419551d8faa54728a8c6290bd93cd679a8ef39de611c423a84671e4d3c368a896e908e211d478656e99e1e11dc8a45151a2ba45442398f14adcf07ec2e256e5888a1ada76bca5114b2135c5214ed59daa3b5aadcc65f08b50a76837829d1ead3bce779846908e646fa779cf3108ca3cf276ac2b905460ad476a4ed7ab723b5c14f8ef2ab730adcadc56e38f961f342a581df0b0915fe04e857f035948662838f2aa0033b4c1509000a0d348642828ffc9ed73dac8348f6e9ed7140c2848f6aa6d317fc01f850926d21bea8a9c44b09ae3f72125c24b22a6098c12490b88c5718ac11e56e1819a506ab6fc51726415b76a418568adb714449ae566f8c121882adcc2a50572405a94dd0b325363a92772c2b305363b929f1c3ab29c9092e71f8e2704963ab291bc1f907c9454e8358257201d404691b966f2b7139cea79860300824f8a714cfa71f6e140c7d74e1986be0dbc1ae42558f4e523c3d54247a022091c7148e1904aa3872123ce7304c2091c7204e73a2a639ca808d6db04d6094c12f9010adb75b6c802825720695b6e1318249210d5b6674b846508e23a6ab6bc5fb0bea41ba2fbc5f70bfa180c8ec50ad88ca42b2980c62b047d4586832846b20ad454e1258e32a297145408a42038406142428291608407454c283914a80c3))))) (q (q (q (ReplayFast.packedGroup 6 0x11c46cc44f3834a00b2205c1e1092e162207ec12d015234a2034c5a70b4616942d084a701fa102c0348cef198e13cc2a0849d093e229e3e2942689e7129c07e840b0b4e168c2d08069198e169467788a7097b127424f87cd04eb078c2a5406981fa12f46a284a704ea01a449d849d093e1f2c0f0858880d309d407e84a71412127425380fd04ea2824aba83fb081601a42d0868d13ba13cc50dd57114be12e44ad49dd8b4a16844ee8cf6941312f421684231b4253bc6ea49dd8b4a16842539575121f12e457e46458efe16222f7c49d093e1f2c84845878b02160c3e5943884eb19142058d450b4e16942d08cc104ea33343738557199511a60d593dc84eb169c2d0840b0b4a330432280fd097a01a46a2877f0b0e17bc2c48275034a15642d085a7177a14045ae890f025a36646a48469028e012c69a45ef8b4e16842058d45097a03f43228587177a169466085010ab227745ae890f025a36646a484692da634d22c3c5a10b4e2ef43bf85a51982161c0eb85590b4a16842d38cc116ba04b42ab8ccb0bde0e141f24645881603f403484a70c8a169c2d185a10a9e32ec51e8cdf147e1054455965909e655c2322c40b01fa12f40348d450b4e168c2d285a1094e293c6778cc1149a335c32287cb2ae213bc49d858903c2127a322c5a50b42102c66b855f19f215845b785a7198203f425e84a71132076c322440b8ac6154425e8d450b4616942b2840b19e636d45b686e719ea1f945e3812d0bde0e1493f440b8aba03f420589dd1b7611946cf49dd81fa12f40348a08881715942ae855101fa12f40348d450816243c4ee8a09a44e10e46a084691b79277607e8d9908ce3692205cd45081603f42d28a0908462772504c4a7093a55d43468af1097233624eec4bd1a8a10b449d94ef1b41243e281847308ca14246dd8d391a9a5b4c6dc48ab893a22642a0841d03c21e0c2c44787acb212723c1c7830f0e17b2454c66d1bb103f607e84bd1baa10e407e880b9b82367a375c417094519161cb85a50b42129c3758077278e01e457e45ef8f7a071c0e887b3297d0c1e06a84a281fb03f425e80691a8a16942d084a7115615cc49d89dd08160c1c264864b101619142c5856115fa33e45b797050bdd19162d285a119ae2bc466d85650c8a2d8a405c57313ba192c49d840b099215e42d285a1101633e4373933119f5202e2d285650b1a22a42e386e716ea191603c85ef872e1baa2e3c1cd038e07442d28bcd16e604b405481b700f24eda205c5a70b4a168466085ef0ac6163465c8cc30dce3312183c4a71a8a01a425e88ab0ae6277421c83071b3a11c46e84307894e351425e88ab0ae624eca36845700d2277422284390af203f41fc85a30b3e169436085c70816225c449880b1166374c27485010a06141c0028009020a043468a8d491aea03b403d816b060e1914ac585bf0ad10c1e10784451a2a17b432683070ed235ac1298d7e860f193411e823f0ace0c1ca5d45c79b2a243c68b440b8b4e1694205840d0b8e000402e8ddf1a29277649d85a70b4a36c46e78a09087636842ff85031bbe374c00089dc9413373c49d8db10b4e16942238d2104ea01746e989dda956103249dc423085e10b46908da11b9e243e01a88db8bfe377a455c0fd1a8a168c2d285a119de36d42b18cf30dce33d44558cf10972506457d48ab81fa129c2d285a30b4e32fc34685a119de16fc35c48a996061b9c58040fd81fa22a2414c09d08c11bae3de81c703a21ecc92a44958f9a12542a540fd8aa203f2371c8db0fa103f62a786e308b2351407e85730dd614242818d51105211cc69e48298096167439bd419016d1bae25e80fd08e2377407e84710ae6374407e8d450b3a374c45788f90bfe1e34b3f831f0bfe377c2ac8445006a00fc9b18d0e8dc720a407e929d08e20f0e2398d4281fb154407e4233802e00a40a341ff80262e6a07ec8ab0a0215cc0ff80fd03fe351403484bd0ae622ac13a882907f208ca13ad38f0872373c2838d54846710542ab84bd00d235142d385a30b4a129c6d08d9d1b2a11143608d1500ba103444988b309d204346ba820f11b6152c0f18621094503f641483f9097a01a42d385a1094e117c94e8a2d1992004c25c840515d23684222842d11b603f42a541ff9156140441484bd00d2351425385590aae2eb4280857b0af215cc1fc87b30b4a168420a948328da545c0f1854b0e6e1cec99585ed002e07fc1078a63127625fc4ee8a09080a0f0c37586e3121e35b46ca8a1b046649dc13a8830975b01a422f8013080a4a744728d34915715cc2a8854f1155239623a8da491b7188c39b85ec9157155c2d385a1197612f43d984a719ca156420a8b65290651b46468bad189520a6331865f115215cc22b88290aa2169c2d0854f197520a645584750aa2155c25e8d450b4e167c0e681c70f66168466586e7199a2ef42ac8b5d286220a4483960b19121cfc3f387d0915712f46a28ddd1ba210e46d285ff1bbe00d42228d229153153c2a885949123150428785732b1e178c27b44bd912212f46ed84712e59224621184bd9bb611c425e8d9f1bb612f403488910c7f11d431f935c912312f46ed80691a8a140423a971f0c7f013c69f44bd9bb611c403484bd1b2a148423a88a8897b376c35284671a8a11c42f980690b4e16841f786172942224c44887f5111e) (ReplayFast.packedGroup 6 0x5fc2cf84a709d616140ef84950fa2151c251417f82b203f403485a30b4a16842538cef149e293466b817f039a33ec381877f0e2255c4a1d84570bda1bac2d085a502b203f466b8069039a33ec2d18cef02fe1dfc0f09634839b05642d085a5179216842d2806902b2168c67781cd1b1e05fe07e81590b42169466b85a319de01a42c78cfb179205fc0e6c3d1079631cc65481ab0f160efc1a483e282ff01a40ac80fd0b42169466b85a319de163c5e48cfb0a5a1b7c3dc81cd038e1ecc3cd891d105606ec23988e482b301a40ac85230aa2056407e80690dbe1ef43dc85a30f66169466a858d19ba05fc66c866d0f3224642b28563120e2d8c66d8233872e1d320bfc4a700d21a342d280fd0aa2168c66a81590b1a167cb84868d0786158c38c41598aa203f46da84a72dce03f40ac85a50aba2bc20acc4a70b8a075ca2580fd03b601a42cf85a50972157451b8cd90d1a407c1e197091862226207ec5a30b4a129c07e840b04660564b8a8bc682b3129c2058b1702b2102c11980fd0a02168c2d2858d149629240bf8c71026215940a4875682b3102cb20823308161b2c4fd823300d21834302860b2d9a102c0ac80fd0f7a168c0e381d10f66169463885652bc22db2365c233081605643a180fd0a0201a42d1859f0b4a129c58b97152e121c7c96c930b06aa2db409687568467169411980fd08162f3c0ac80690dbe1ef40e381d10f6615944548b74846701a428081590e8608cc38c86cb0d9e1b3435f956f0e3a0c7c20580fd0dbe1ef43dc85a30f661694380872f0d1a2f2c33687991ba235f448c810d0aca241c2748b1d0e9a22dc1c7885905fd1cbe2cf87d08e0301a428081590e8608cc38c86cb0d9a167c3e8840b0d1a08cc034850102b21d0c38c85dd01fa15943a1864d121d08ce25380690c0a499c07e85a504662f3c5e5866d0d563772119c40b0aca102c3978701094e01a430292670c16056407e85010b3e16944ad8cfd16ea24ec4ee812d08b215cc1198b030eae170406a963292b701a4302890f80d21b7c3de81c703a21ecc2d288a916e219b431e8ddc915304b4b2096668e5f01a40ac87430a021c7420580fd0b46169467a856516da2a74648839925b11c0620584a7162d102e0ac874301fa01a4253840b0e0214042cf872f0d1a5c241e187188e5f16942d08cfb115233da380c5010b3a102e2d185a10b4a03f4677850100d2167c253877f0e5e1c0449d890f1132127406a840b2e124c3c00a94d126ba3cd2487c5a50b42168c677893b179201a4280877f149a293c253957102fe1b3c6398589026206943ab92250a663cd2380c5a50b4203f425380690a021cbc5e487010c16183430296cd18e604c43ab814924ce33dc25c937115f91c062d185a10b4a03f4677806902b21d0c280872f0af62f243bf87010eae14cca3283bf1952243c63983c51b1211c46c9490f8b4616842d28cef08ae1dfc5268a4f00d21c140bf890f0bd91c062d185a10b4a03f46778457094e01a42808bc90efe2934527812d02622dbc639870502fe17b4487938b0e0233dc32186b2921f168c2d085a519de167c2538a632b1618b435984a319ee0354487475780d2355c23a84711a52523c6a4472f8b4616842d28cef0efe1eaa387d30b0ad1126e0d5878b077d05660ac85a101fa169424d8b6f0ace55da380c5a50b4212e495e8afc8b8f37442828da4893716940ac85a101fa01a4abb849b179115262cf9708893716942d08a4d149e168c67786df0f7207340e387b30a9231cc387870b0e0233ecab88afb07960f4c6548c190936547a2a4c5a50b4204b40b585010dbe1ee40e681c70f660c7c0a4854919f60f4457d45498b4a16845268a4f0b4633bc2cf877f2e265c443e88c930eae0e1c6a3415981fa056224dc2830e5e4a020acc5650ac6169496585c7160103f607e81590aa2168c2d085571a0505662d085a302b203f42a8841501aa2c142ac850100d21b7c3de85a3038e07443d985a116ee152464b838f0935152636f94830db6498c1c2849b80f257da1e1c6050d6503f62a880fc84672c0c6d280b7078503f624d84a702b228242a4849d08ae0fe439d87330e7e167c034970901aa14042d0855914be17b44ad897f134208ccb2e80fc94bf01a436f87bd038e07443d985a1094e182c30286b3088e519c03b8a5f09722b5c5b98a8294bf32645b98b7a8a931f242a4840a9413078c2cf84a70fa210542a5857d0939126e3e6815903c6126c2a580690d9e0fec24c80d50aa2282250dc38507d1282634685a11276286a0acc557175a154450484a70b42105424f95170946056452f84b92832256a0acc3f900d2056424a86cf0ae655c4597c60b1015056622c83f9094e1054a3685590efe14040ef854502ce05640b0858502fe2cbc581847108ea35ac69a8043009a34541248d5a965f01a492885a10c1610e49c593210e3e1b4498895a1058e2f3423a8ed51a524e8c5974bcd9ad237725d6c5511412140403484a70aae10542518bad0c161c64367859d2dc52eb6280859d10152e6e22c83f902c200b427a849496e70e3cafb4a638b3e298a581cdd11b4a14142398d570096350a57dd403275d298e3e88579101528b634a841d094528262d185a1094e154420a946d2a2e31541738d0093bb11c43528da0927701a4305893b1b7e11946d2493b88ce)) (q (ReplayFast.packedGroup 6 0xdb62d6940e86cb0724a0c836516660bac543436583921f8c9b9836d0ae2189c1b2821d0592508cb8e94a5073209022b8c66f24990d961b28571130e26142f6827f05b619be0ed940686db0db40ee940686db27e41b293f316aa07243f193730ae2261c4c292d52e3a2df45919407074e0f140ed82dd05b6189c1bb826d0fa24a0c3bf860916f20b24050946286cb07243f185710ef6501c99881dd2e110aee9f7819d0cde492a0e4cb8525aa15c44638a8701a607e416e836d03921dcc3b88b5516f216ac0d581e5050a07e41f08375074d072614289f903f22e145be8b01166619cc59183cf0ae2034c16d826d05ba08ac3ec8987130a23ec3ce84a71232247448d80ff02022184415884b0142561402180672ac6559c0de82bb005a07245bc8329066a0d94a1e815f16952c062b880d305b609b414289f903f24f3c5aa83c7164623ec9f7819d0cdf129c43780ff10560284ab1436d9646233c47988cd10d223444308571118e2a1c06982db04da0a144fc8b8525aa2df43ec93ef07a22d549f98b330ce6516c3ce8b79035619bc2b880d305ba08ac0fc87b50ee22de42d581e502a20db45a5837520720bb43f78b808cdf2e142b888c7150e034c16d826d119a21a49f78b5527e62ccc14289f907a24b545be88cf254a0b740fc87d916021ed43b88b790b56079433780ad037919be0a888cf11e62344430822b06420cb41b5866f16962e041ba8a3c96030f4447992a50f3a1e6c158832d0379231e5c292d516fa231c9f98b55160223344678869254a2c8c1e5819d27de558c581c26d2dd52c0696a8b7d0ae22c8c5c288fb259a129c4738b80918f0bac59948a38daa0c722b8cb0125aa2df20e2c44b0ef206849ef8571118e0714451848a96032c0c5808b8496071a3c5c08af11646029c3478b810d322d8425793f316aa0a142dc89f896031a3c5c0941915e30bc454346f78d82042c37b4a5f8a5a2926305935c93bb0f740a9882e92eb112c2b8c5bb285e15c2371c7eb03970e8c1f1413b96022d9c5248b650dc62da458d89dd14fa07ac4ba8977015212dc57d83a316822bc409d8b6b0b3a1f6447d88d307a2468452f816504d2072c077413b8fd604ec94593310e121bfa578c6e316d22c043258b6694931b8c2b18b688dc727743718a7d05d62cb2516c25304ae1d42371c9dd14fa28b45b587e716022d9c96a8b650dc6129c258924f16b11b8e58d8a2d16d61f9c5808b6725aa2d9457d8385280e07740ed89dd14fa07ac4ba897714922cec9b98635201a1b8c5b14a4993ba0b9453e46e38d1e4dcc16d827f2dde19243714a2d949228b45a089dd14fa2c045b3940715f6076c1cc8af105ca2cea578cb6713ba29f458d93f3249a2d3c48993d52a2e2bc2580c9dd05e229f257dc7ef07c52bc65ac8ad7896223ea54ec7852d0d28b63a18b1b07264b545164a638f024b5a52fc4b7273d292696a8b6490c71f5c4314a3d8fde40e24eec9dd28322daa4eecb1b28462d9c4ee8b2d147a0f2c5248b4e949b1fac9654a3da8462d9c4ee8b2d147a1f5c5248863169d29269f982e7167528f658d891d11aa4b54a2e8b6493bb508c4ee4a378fd60f9a516cb692d362d92504c5d10bba1c824eec2ed16cd26861e384f292ff0e64afa47cf8f961f3c3e2958b2531256e2ba84f68407080c71448ab91563d6c79984711e9124ee1c8839713f1243e36d948291cb0fd437542ff821a0bfa455c8ab08e611dc90948aba3ba11d48e548a9915211cc23b920e9153476423a91c6901758340f246cd88e21b323f6c2111712444c1948fd48f7317ec2fa85ff24451e2e239847720c91e1ea3b8c250ce6342a3abc5db0ba61932397c5df0bae1932386c5e10bb21932380c7ed0d1e1f4237fd3450d691bae79a85bd12011b361fe928f08e63d4a365c205010e1fca31fc4b5181517be25a96148b8b042c283859f8d82139a2c3c5871f46140c7cd45878a12141489941a5834a0482279c38905ea1cac3b984f32d4515263f786b489e7217443496be893307b4595449583b20fa2205c70d0dfe17b21e1cde91bf60cac6f241cd8ce6303a03fc1ed274d01a62d3806900fe168c0e685a50aa232fa034c069094e2c5c0e64069839a01fc03486df0f7a169c0e381d10f6616942c585510ac615945dd8cb916b622a466141cd8b42169c03f8bbd039a01a20d4c1a909e509d60218d58839b16942d085a719821b7c3de81c703a21ecc2a785570ab232ec6658b5d025a0e5cb334159a86e1e6a03fc06900fe149c291880a80ff01a403f8159039a1e8c2ce40fd81fa15a20e6c80b00d2182c31f8dd882b31fc403f40fd882a09d4251407f80d20734291806900fe07340ac80fd0b4215243468ce309722bcc0bfd4190b3901fe0e6817f02b203f403485a1094e0f0c2058523147a01fcab888ab08ae17b439d8a09145901fe2d0815901fa01a40e68523147a0f0c0bf84a70c1618149338ce3127612e457980d5082a111c251807d00fe2e6a205c3fb07f20fdc3c343c3839a056407e80690b4616842918cde839b168c0ac85a1039a05fc07e854f19bd07360bf84a7039a161c2a085ee839b05fc0e681e1093228243e485430b0907360bf84a7039a1f2c20a84a2839b167c034817f0786129c516845707f2073459785ec839b056407e85a1039a28f21e1c6cf0b0a077c24a9708839b) (q (ReplayFast.packedGroup 6 0xf2c0ce931d02b24b546a3839907c626044c187c327324b320acc971033a26241e5877303d6179c01585d700320c6c0a2896d044e35a44c3871b0faa1ba470d80e902b115560f585e700562e6ca8c831b0aaa05745078a1113d627fc3ea86e90ee60f2c054815882bb07dc1ce815d19ca0dfa2aac02b07f20fec0cd819f033a28644ff8589073a0574a2b44f39c5214ec9f983f907f613cc0cd819f033a28644b885890f824d8229dc5a10b4a169c51789730aaa289a279d3f303d638a42f588d9121a20445cd9519105e055c438853b2a324b541e5886509e627bc56b89f690cb299456b8a32905f24341ee880103aa2094432886f105e21c651189ed14420e24b4a482f905e27f453683892bb120be48f83dd1c520b2c1f5877307961e749f78b1f05ea0bf44f789f90faa1cac76a892911c61a0c492481192e6262496a8ad7130117ae1ee836127e607ac2f380210bae17942ef83f707f621c4417815102ae090429d85eb12e225e49f7854b04da1f3416c45eb973654642ac89f3142e2684529453b9312156452a42eba5aa260205ac3cd05d6009c00c80b501524d6471489b3018e270c0f585e70bae17942ef82f113824b544dc84b10fb2204403c824f04b6259c769853b0bd50bae17583cc8e1325f4234897083bb407c38483cd05d60f340ee82f11381077657d87e707ce1a3c0ed81dd201249343e883770bd51c263f385d7004e0064b8e83e703b6442492685eb0732089c3845109804e006405b9108a267282ca418a4ea2134b5471483f507f2134c79a4fa387ea0fe437543cda60600842ef83f707f624fc0f683cd12be1fbc884913326e618d47d189632e3a0e14a0381db249a0904a41839f12ae40344b04fa3a2664fcc4a8924b04da3e8a899ce292d7544261e6895f0fde009c2f29109051a509c9cd5109879a257c2d880210bbe0fe41fd8469280e2bec0ed924d29fe35ae7c98598879b24fc0f68e2912a619f43ef84af0b76233c46a92a5226625843f58d6b128a48944a89109079a072c4a6510987f60fe42348959033e44226b5c7eb1c52254c2d383f707f64fcc4a883db2456237c3928d6b07ce253c0ec872d0a96255a899c7df127e07b47148953095e16ec46a867d0b4e0fdc1fd913312a20f6c915925591be1cac3949251929e520c4ab522b87f20fec3b687730ef2258c4ac87e72b6e1622912c0ad274144ce9f982ed128944260569562a1831f742d950918fd635aa843c3852e39414e8298a650fbe29a2829c7db0fba2982828c3f9146a297443e8a66a06b11ac8f3501f804e006405b8dc0a027264ca41899aa0171f041f35009804e17943e58781051a0b6a803c3f907f6543a802c4b7095a28ba7d1c66f2735039e4fe89a91312054c095838701cd3e4e3f395b726213db6054879c9ddb3bb4a144f6184f60b12776c43f26e520b609886ef10593b561e58c9a9c531a641fb83f901be12926f2c4cf0c96111a6efc3f707f21a342524ddb8d1a127258bc4cb162d37061fa83f9120136f696a8a3e9b734c443c0834f0f5136d61fb83fb02a6055450147af81be1eba501ca03290628e26b5c39f07c535a61cf873506fe076494946418ba2177432086fe864306740f687dd267e234446688cf120e21a4952928703720c84196947e9ab307c4b5988672c35351e1cc8afa9a8b244ca23453b83ee1fbc29d44e7a72e139a681cd03067a212a681cd031ede0c9c7b04d03864a0cfc814457d8fa215f467e472387961c8a680d04104a2401a67ec6d309f933ee1ce934280ff06741e480ad00fd33e60f6934a97132dbc79a4b6d83da4e4a5b5cb6b2bde2db25bacb89048a2dd25c4ceed04ba3b4a3f6cb890fd933d60a9838f290133ce5b983e699e30bc45644aa7954e564a672c7c307d13376b238b2102622d1266dc7c10db9335655790c1183d33162388467208d330e5e391d89923511c9a68c909953174ca5c4c978e5a055493893d69927076c3e282da9923491416c4709816e0b222fbc5f72dae41442f8904e8dfb1bf438485ec991b31dc25b8ace9913322435595d69913471c35491d898e348acb164c558e661cfc1d34c318fce53f25e7c35319a522a64548f5711522f3c7a24bc788e22f1a5e7c8a908e23cba5e6cbcd04a209748094bcda0de091485e4bc788ce46f25d6c5730b312e6e1d08b7e970b57ec2cc4b7d9eda0c948124b7996f24024128904e96f3097412290a096ef2ddc12e824521552dde82d825120152dd61288ede96e7076c16e4b6f81aa033c22f4b6d96d64014128903496d709748434b69ad5a0b225b2c2bd2a9d041e0d781070271002e1d5800b04f12d8e0aa92710a7d2d8606982dc96b71f8c9b94135a6f204d25acc73f27b11fb63f6905296ab15cc36d4b4f89860c1a0ccc1f703312d2e1a9834d24c5246648c847708ea443421f891908ee443c23b8475123244342208b4184d2395a4c2c51913092cbe30680be965b118458d9508963b198c2bc84609637541c81f845c95e30264249845c923310cc48c84750a42449a48cc919264211d4578843304c6408a580c47f2a052bc621984392251246623a843b12312616367891b8ae613f248cc4331cb5231e195833d06823e4a425c84b06520cec884484b9f8a0c8c7d1479d833a0f2c0dd45adad6a498a1b2c5730a3d07261b2941903910d961b28af11701) (ReplayFast.packedGroup 6 0x21843ec8ce513261d4412b9488819b03344d4496386060e641ad40cd87f20fec066819f033a29742348a22819b26240f88a6d0fba4e344668989046607c42d080cd016a27a2066c3df1002031406689629437234441085eb872e05e2119c3f707f605540a985ea82df05bc53689890dbe26a450d890b072e08ca50dc7dd11aa4cfa119c7dd07ee0fec3a69561035f1cac2f5416f816a286c2918e1b07f60fe42c087d90dbe168459582330f861fbc0b7898712fa25944b589830ee24cfc1e583df0cfe233446e87290e563efc4b7416f8fde0fec1fc85810fb216840f8938d119a233c4798ddf079606bc0b78a5b14d21dc4336879882df07c49c688d1120e1f0c0b795610e9a1cac7df90098a9e28127dfc3f707f6520c1cc8c2d142d3b4e1fb83fb1396520c4eb416f8f860e141c7816f1da6273c61689ca9da71f0c1ef8923018203349188a13185a28026efc9a7131e26744d28ce507be1dc4b7a42338dbe1f6476981f1271a23444838ddf134e33941194ddf8dbe2cac76987d9035e4b2c98e8fbf03e24e3446888211bbe279c4a4839700f205f26efc3df03e24e3446889070dbe4c747df892301820314066896112a60e5c34b8ddf0c7a257a7dfc123004e00640b680b72679386e3e08e1b1da725ac96582e51279386e3e08e1b13ce4b2c17289609c371f640f8938d11a2241c36f83970d2e18d4965909d263a092c1a983e299cb0fdc1fd87290e56404a641c0b5131d2dce34294a896570fd41fc83fb14d61db43b8858114b626744be95792a41286e2918a1a9607292ca418a0695af5a2c4674a1b8a56286a535c499165607c44b24a1b9f7e1f6436f83f507f2286c7e78fdf14d625944ce81f10ee24e3446788f308d61e62535c3f91fbe0fd47e787d90dbe07b49c688d1119e241c479846b0f321ed43b88a5b0e9a0e5c4be4a1b8fb20fdc1fc83fb08d2512c2c081d703be1f243e0854b14d60f2c4b289a71436266a535c7d9144225c450b8a1b8e5205540f88a1b2ccd258e4b183cd1469212e364884a94a703542524a1187be02d44ef49c3945e38a44ef49c185d202d44b5951913cd262e0f684af0cfa439a4b3c0b513ad24a62348594923f12dc48a48e5889649e2471c0b51395231e510846914b521c61ef80b5138d21964f5948313e5212e086882f87560c0491d92ea89d316942d184e89057031c41289ef1c52271a412c0c5019a25341e689ee9023009c00c80b68e671f649d3467189e6295a322c7c90f4d17ae508948314a915c625489ee8a770f741ef89ca879b0fdc1fc83cc89e70fe41fd8644898b1a341fc83f70989131e1fb83f91bb51316260849c879b130caba42bb87ee0fe434684c5093905662639574816b02d40ac80d31c5200ac00c83f707f607e414283cd27e613cc0a2942325aa0f9c1f087c50fd60e149d5826d0ae20aec4cb89a712ca26a44d289a3095e14ec37481f1290659244cd42bb83f20f9c3e293ab04da0a142f385d70fd61c6c3e992d528464fcc2f582bb14ce2994af889808bd70f441e28a2285774fcc15d8a2314425ac44b842bb83da07e40698e29033a0aec51a898914d612bc095934a8ae326444fe89ed13ee15561e582ba8a7726544d489a1132513ce2f3828500560f349f9831b01a600842ef815d048219c416e43cdac7251c20acd419016903962c69006816b407c05a815901c90776463884a82b30f340ee8158870f02dc47241dd86c200842ef82410ae106f63f583e281cb02d480f83cd01ca264c6a3815985e22692072c3cd01ca05620dcc377048105662f3802b12ca264c0fb839d2b2e05649f9831b02b905664d282ef131503961e6816b01ca4c744d38159073e264a0acc5d70032089c0b5802b1322051403c83911c0a387419d8e6681cb0f340f783f707f6264ca41899113360e540aa807902fa208446885b725aa268a05ad01f079a38a42f3802b00320fdc1fd81eb03ba02d49f9815902d603940de831b028a0e1c2798a0113d627fc2d380c7078e04ac1ed819d0ee606e4412882b100224740a88155260a281450787330a9513ce2f3802b063605ac71485d707ee0feca418d69263a1c6c03c85d70032089c0b5802b028a179c18d81eb1c3627bc4f689f313f2169c06383db033a05541cb943e870f05ac2f385d7003227f45088d69263a089c38d970c837b4fcc71483f707f64b540de8a351446284453380c707b60674a418d470962295453587df036906f671481bd1402351c1788a30837b06f496a83871416351c1788a60870f07ac25888fb2496233c13692a5058a02843ce41bda7e627fc6a380e785e2287a072c159016a4fcc1e681eb1c5200842ef83f907f60d841ee815301ce4b540de80e5142628742d380c7096223ec46688010336067c50c85890f821f2c1f3824116e503960a983dd03d638a40ce83cb070e28bc3ec892301ca4e9a1c3c19d02a60f740f585a7018e20040ea882510de1e7458193ee837b07ac51a8a2314ce169c063819d0962277446c92cd2ba229ac53683a315f5039e0b581bd146a288c2d380e6837b054c0f584f313da0f440958387279602a40de44f382a60f740f5819d07965a844f785a7018e20044128c8282b302d49f983cd1c5205640638a35142625cc5cd95190aaa27bc4d08a3282b338a429d80b527e60f340f584f30aaa26244b789710ee6)))) (q (q (ReplayFast.packedGroup 6 0x16dc46888bf0a7e1e342808865125a0e5c02fc05f03e2055428083eb0d02592480681290be620acad786f890cb07c42db88d1117e14fc02f878d018e421cb24900d105717cca6288ca8a9b055417580cd0ae221c44c8854d13ea25342ae89f70fba20ac0f345718b1e401a2a6c2eb132205540f485710aba27dca1287dd126621c4066878d0a020fac1e689ef104a1a042a69649201a04a4092858f0d8217cc4fa86f92b5e079a412c385246d15c659584a707ee0fe425b894d2aea15c22a6c15507ea0fec3ee81f12c92569c36f9620870f24bc49e42eb8a9a0e1c18f802b07ea00641fd814512ca14d436f82eb063e1f7499f88d1120e26e4ab043878a9a169429b80cd0b22163c4b2898112fa07b42db819f119a02d444f896b07be506449e80c5096e2004a0682e9070e13144c1471b887e1ae2340c1f102f219c6410858b91a216da2a6c0cd0fce50642c5812b127e19c42a6416f894e12ec258816f134919c63ee8155072a12dc03c93ea8b1750641198155072a16940bc882111a24b542db94190466162c508895d039a506c0cd819f0ce1162e3f3854da5a6268a119c1e903de24fa066c5e70bae033438d854d14da27f42b0898904660e5405a89e907be153c52a85a5104a21943408a670b7a162c4d48a5d02563db40cf96e114692196066854d14da15844fe8989072a08cc3ee81f1271a23444108179025626a2412c02b07ea00641fd81450a6906be1fb83fb0e5206ba340c1e9135115362b0882507be1a042f385d70bca177c4638923130e270c3ea95d5120625444c0854d12f216944e388dd194621924e3c67f0d0a260c15d897292a35a6c4b249238d02231c49189a712a207c43ea8ce52a3657524a8c9511247179c2eb80cd0e361a0446383d12cae2094165909d12da006401581450256175c113892292db157453249238dd22a92463c3f907f60e14491898725b229944d387d903e20f44095938d119e4a94ab28ddf118d248e1c286e9072a4b644c0896507a212643b988658ee206da412c6810ac2209405a896b072a279a412c6c50ac21a0437480b512d615742a789df13ae07c4394951c8d0315840668e1b13f221943ea88710bce175c38d83f707f625b405a89c716e627dc340838f13d6520c4f98155104a248c4fa81e713212dce4b6887100560fd400c83fb0a9a27cc2d28155028a264429a81e90b7a3db42c589ef13ea067c5b94f6d87ee0fe4aba88111f451a064b68e1b13f21f5449988710a0227dc0f8854f13e60554412892313ea079c9c688d111aa208445f89070d01248e43883f907f611a44f68991033a248a70dc3f907f61dcc3b889ed08d227d2432c3f707f61ca439588648d0316843ea83eb0e520554ab0952b08f6423c46f94810dca1b843404b2b8aba27da4e1c5e70bae17942ef83f707f61ca43958979290625ba4dcc93b130e0e4c4b6416f898e265a066c561019a05bc4a8c55d1345218e25384c720091fc6a11895c8e13153c527445387ee0fec394872b22650e1e4b98155144d05be066816f0aba299a0e6c0c7018a270a0b7c0cd02dd06de1fc83fb0e1105be0738a650faa26040f480e707f60fe40b7859908d228742f385d70bca177c0db89b9015a07320dbc0e707f60fe40b7859908d2287401380b50bca0a3c16280270032028405b8c0f284619b4530416f816a039c4ef80270032370405b942305ce2982073c7f1004e00641fc92cb070d03361fa83f907f616c40b780cd08a6218c07384690b3214d409181b71c36296a073c863019a114c0b787d903da4e3446792a511a221847b681231bbe28847df8b2b15f6039c4a84f6d8fb207b49c688cf254a234448388610bce00ac1fb83fb1eda28847df835b063a520c50b8afb072e4e0c50f4fbf816a273c1cc89ff045a52227b6c3cb245a1e7276ac0c512b1386e3ec81ed271a234441083f707f60e5c0bc952b02a62c0a6efc3cb26a528061fb83fb1402520c5134a0f87ee0fec92841b7833e1f640f6938d11b2168405a81b713ce2cac4b080c505e227745348d47141d06de3ec81ed271a02d40cf877111a220846ef81b71c36054c1c781789c3714ec4e580c51246055480441b78fb2067c0f6938d119e4a9405a87711bbe06dc468882107ee0feca418d471c36055407481769c370bc45284ddf8fb24e3446888211bbe2cac4af8afb1a8e0e14b09894e9bbf1f649c688d50b420fdc1fd8b2b12920f7c33f9254965707e43ec938d11a220841fb83fb25961f0c1f08385073205e4a95815102a6152c5024863819a114c0b787d903da4e3446792a50b620fd41fc83fb10c624f47b680a912e211a44be8599033e5a7429a486390c624be1e6897290c71f640f6938d119e23cc95288cd1182227c43483f907f612a4472897d08d225c41e5879d27de3b54431826d08de260c63f93a512d5114e4b28453134d1b1605a89e688a707c406687d92d32033418f83f707f62caca41839708a51a0601886150216497440987f5115e20d427286812a0614fa229c1f10fb214041f583f507ee24bc672899b02aa52040bc807700624e3446888cd117e241c44f853f08f61b143a687510c2e017408586e524ba18d440984470fea22bc41a87f3094e232c2cf845301921a042454b2b96560e3c4c94b2b83e21f649c688d1120e2cac67a89928d8b1b14370874c9657) (ReplayFast.packedGroup 6 0x17c9b0856889bb017c03f859d1b81132626781e1278101fe03f84f303ae4b3a245c3f507f20fec8dd91ef0a0a3f7a175c12900be0fdc1fd848a84df0fdc1fc86770cfa12744cb407fa5aa01fa0e2cf2905d63d0205cc02700321cda03fc3a9038a01fc05c89b70343009c2f280b5051e137205cd42312b20b8405a89d880ff0714a1184c90252017c0e287dd016a01fc45e80270752179414784dd03421de400c80b926b209bc3ee8945096e07cc4ba84c5136509be84e802707521794147826f13ae3b4c4a484b72c8614ea137c26f05c2283c11690751dca400203fc0270752179414784dd136a01fc4cc44dd804e0064a0c80b7058913260e280b513be13242638a2f1142218c3f844c9816a277c25388a1098228ba245c7290e56280a0e2d4190252017c1fb83fb038a122c71484c91486298452c89e312be22f42d081a1018a12dc0f98a512ca6520c46c8a0d13ba15644c144c9838a122c71484dd0992277c29fc2e912b913260d087790b4638a482983db0252017c1fb83f9096a16cc46c88d50992237c33b867f094a274c4a480c1117a07cc76989d713ba14ee2ac896a89931ca43958ed305d2283a0e2d053016a132433e81c509bb276417489588993298452c89e309522282229c3f707f61ca43958b02838b114c25481c488a70f6c09484531185122e82983db0252017c5128a2f146228a42d088bd096a1de450085b30e56235446f867f016a2742094c1292832122a094d2d514ca269c0f6848b00be0fdc1fc83fb14da167492c8129119a233c26488c1254a28cc4728a5b08d2512c51081d703c21e7405084cf01fd122e4b0848b05ca279a245c961091629a426e853b0fc63bb229dd2d500be009c1fa801907f2137c2c980b71201137e1fc83fb0b3a160226ec68f0f821c6c9b9448b85d21b12244c3f507f6470c2849206890b3fbc2818fca87cb0fd41fb8fd90a063f1a1b4c3f707f20fec7ee8fe709023f5a175c5031e9104a602f85e70bae1c64534805f148a0fd41fd8a6d0cda033690a91d50a06488202fc05f12da017c094896105d628cc25880b513ce15844c381ef019a15c43a98a5a85d716c417584c520a50bae02f8561130e04a44b081ef06d216ecb2892cd094e0bac519436980be04a44b088d302ca12dc1b480a9134d0da602f812912c202d44f380c50ac2261c0f7932f01dd0bae2638a6880bf158402f423383e2569a02fc54f0aba08cc02f80cd0bce175c2f283f50bbe0fdc4bc82eb06d20f94397844687cb29442b88a4b094e5744466889f07ca0f34178895687cb129c513940d12cd0da6220844500ee017c1758a510aba08cc2f285df0bae179c4bc80cd0ae2292c1fb83f9096a522c1b48a012aea4c721b4c4b52ba2233444f887d08964ed429191e9039e51bc8f642eb8aba08cc2f285df00be175c2f3897903e203342b88a4b126a1f7428083eb07ea0fdc1fc82eb0882131c513887d0952112c9c691df236e23344cd84450a4a230446b91e91fb61ddc3ba83218bea566c30b936a85d7157411985e50bbe017c2eb85e712f207c4066857114961f749c6899b11a223340cf8907113e0bac25384cf0982255c51380c7089625d43db848a85d707c43ee83f507ee131c2238a270c6a12a44ba87b5072e1d42119c05f0e11079e0fb940680bf158402f41d3878a0c820e6c3f707f2294a02fc0cd00be506449e80b502df0b944b540e38fba4cfa02fc0cd0ae20fd41fd81550a9a1c54071899d03d2017c40e88cd02de14d409185ea82df15c42c885b714ad017e066857101c626740f4854d02aa0bac2d2885d1176017c0b78a291c5227641ef88010336067450c961f2622281c179838f06d105be23d857102de157452b416f8f1a140425483970fba07a40aa95a72c924034092859f0be622bc47c967e80bf14fc23d80cd0ae2038c49b899d02aa0bac39485a50f1a0fd40e9855d14ae1f740e695d111a2235441081e71452122406388df12b21b1c412816f16ae049402f41e79c520f3476a89d8839b03041fb83f9094e120c24f8a2881c703342a680e303ce04a41198155039a2074843817c839b1f9c05a82330e2a05542d285370ae200ac010802707ea0fec42e8485134628444ae819f039a20020f3c0e30a9a03341f2881d025208cc42e871502aa169429b85710056008401383f507f602d43f381e7090b16a42c881fd25b214d43d483990f0214ec0d68fbf10160684a1a43e581c603342a6871502aa0fd41fd81290466079c2c892d90a6a0e14a1041e780f22572094d4190199038e06681550e521f740f880e3025220940be94790b6d05be03b8825290104a60f8867081c7153417580cd03e21f7438a81550b4a0fdc1fc8129024605bcae894252b4e234446684dd070a208445f88c1033e245405a81770a7e1f9c1f281d703b614943d48db90eda1f2c46b84a509be079c24280e312a5137e1ed83df139d05be26f816f127d137e0f887dd02aa286c99f412983e21f7438a81550b4a16dc46888d9117e14fc26e819f02521a0425383f707f20304241849f096e254a26ec8d110c2233449f84dd09be200406380c5132e38a44c744df833606844ca93112c3e0bccb0d899289bb0f7c641412983e21c542db88d1117e11ec26f84dd11b21f740aa85a5033e04a4340c1e713ba0f6c1ef80b5139e258c4e5412983e2)) (q (ReplayFast.packedGroup 6 0xffc03f806107f2539476d902f104a20420ddc07f01ce018402f85e70bae0fd41fc83fb236e47940dd83ff080214148f68fdb0e3e51941ab911d20ae461c8f581af856a5392072c07f00be0fe40d780e504f607348f3427b899603320ddc3f507f20fec0dd41af80fe0334073805f0bce175c1fa83f907f61c640d784cb037746dc28191e4835f0fe48f685bd23f501fe06680e700c204a402f85e70056175c01383f500320fe41fd807f037611a4072871914461b9c13d80b709a2472c9038505035e3fba0ddc07f019a0aec073812900be179c2eb81bb0e32112c373827b004e00642cd8c81016d09ee1fa84dd0b7a0b8413d444b94ba112c51a41bb80fe06ec02f81cc83772c5c066407f81ce018409483f907f6114c2348a1d0fba16cc46792a500fe13cc4ca819b03da06ec2369431122a25c4098930b13d906ee1fd83f908d201844ca81ed09e6066c3bf81290fba16cc467889b254a234445c85ab019a039c0dd93310dbe14340968971019a01844ca93310dbe1f8c09480270bca11f4147868f26e61f4431a87250e9111f6066802700320b1426480b683770fec1fc8469132a00841fa801913625214b1c80ad1dea11f415181ba80ff04a403083fb07f2114c2348a1d0fba0334073805f0bce175c1fa871909be288c3b687c10f961b9c03f91cb087e1ad2229c0cd098a114a26ed1d708da3d5225ec781266111ee26280cc88a712f402f847b08a628a42ca81290fba039c02f85e70bae0fd426e8719146a1b9c3b8807f23ad13760308a13019a017c2f385d70a7d114e25e80cd00c2017c2f385d70896286426e84530a7f1e043f187a926161c7a229c12908a61f742d988d1120e03340738a5d2cfa0e1451e901e89bb017c2ca44bd819a018426284bd12e6112c0db44bd82520334262847b01ce0b8c25e844b20da280225ec05f07ee0fecb6e8a0688f7295c2258a2e85c704a4137c72b0fba16cca45949311a2241c516415987f20fec8fa8465240d033606683fb07f2018450f846914b204a402f89a5033e0b8c53081591462112c2a88ed714a215b446288bf0aca11ec4c14159819a0b8c53083fb07f2018450f846900be09bc1fc83f702b109be4d2802707ea00641fc83fb016e257c054826f097a3b5c7958f3708ca16f47a044bd87ee0fe41fd85bd097909be13785511dad0b8e06683fb07f2018450f846914b226940cf80e70252017c01383f5003216c43ee933f0b2a233444f80b513c65a7c51883cd016e257c13780a91e5a141448f42e188da472a13dc3f507f60712137c3f507f20fec8f791cd08da3d2a0d7c565028d033607380610252017c2f385d707ea0fe41fd80cd0e521cac137846904f61c640d786e70cda0b8490091dd0b22164a13dc129019a0fec03087290e5609bc39283f725aa0b8c26e89af140a152c0ef930904f63b4c1749419141d137602f83f707f6520c9fb856884df0fdc1fd8a17290627fa066c1290fb64b54066826f096a16cc4688907210e04a4177c7db0c7a1d42171c2e305de02d4a0c894884df02d44ef94190a7d033696a81290fb6039c02f85e70bae009c1fa801907f20fec38c826f08d2164c48082e114ce12d42d988d1120e03343538751070a0bae5d980b6819b0fd41fd80cc85c31b9cb17426f8bce175c02f871902521f6c073806107ea0fe450e8a230dce19b490091dd244201fc2c9876d09bd039e02f8dbd00be018450a80e7148604a44cc83fb07f211a451d80e3096a233444f80b513a650341788a25079a25520e6c02707ea00641fc85950e6e1baa073c05f01ce291c0308a150f0202d44e9942312aa02e40e682e1136907362f3933115f6537c16440e7a5aa017c0308a1502521f541fd83f908d228ec3b885a305d60fdc51f80e701c6233446088e5144a38a44e983df11ba19dc33f84a50cde290a073c05f1331018602f81cd00c2266203fc46508d62b5cb42406189ba179c2eb805f00fe1c641d481290056008401385e507d60fd42ef83f707f20fec373826f063a02d4147824300c2039c338453b8e8a4ce48e0846f1e6501868fd921723ae478c89c90f321761b2408683ff0802187c32e806084df137409486e70bce175c02f807f0e3200ac1fa801907f609bc99a8147029a159429d426f8bd60fdc1fd948309ba04a43ea8773039a0f6c338899b0b4a15c446e867707ee0fe42de85bf093a09bc4cb89a50d0a263cb8186bb0aca24fc31a952712c919c602f807f0b3917ae09481cd19c9164623584652d4d15c637387d512065904a3f453b839a04a426e805f133202d401383a90bca0a3c37385e70bae01fc38c802b07ea00641fd853b21de438c2828f911736051a29dc1cd025213744d1805f13321b9c3b985e70bae01fc38c83a900560fd400c83f707f62e6c0a3856914d6520c1d5831d0b0e444a26ec1cd00fe26a20e6c1cd07961dcc03f805f0a76166c2f385d70e3204a42b880e7039a0f2c09487d5033a017c51f81ed274e028426e45718faa0fd41fc83fb0dce47ec90b91d70f3611b428296771239073603f805f0a76166c1ed8129004e00640d78a5d0ae2299c3ee80e30f3e233433b88c127be28d40e680b709b915c602f8a4714ba00ac00c83fb0aca051c4c4812d2ae6154452a453ba5aa01fc02f83f707f6167426f944b0f921f040ef854b0a751536abc91a28a77) (q (ReplayFast.packedGroup 6 0x9c2af85670ac6017c03f802b003200844c089f7147e0e8c52689a3028e4c744ae812d00f23812010c0b5004e157c010806105ce274a030c0270ace00840308a4d05e224f2030c0270abe159c03f802b07ea00641fd80e70746051c1019701004e1d7c05a909d03e2159c066802100fe0fd41fb931d088e0564253961500c2234403c81a110c2255c4a0894881cf00843ef80cd00be01fc4f981551c862642072c5ff08050186010807f004e1f7cadf93eb02a20554502839f00c1017e072831f004e00ac00c80cd0abe158c2b3814b02de017c5278a3901ce04bc0db405f82de0064013805f0ace00ac18f855f0296158c1fd83f908d2039403f83f507ee05540948a1d147e04bc0db81bb04061da4223807702f620741cf885d18a6282a0ddc02100fe009c3b1875f1f661a947da41b780fe009c1fa83fb1fce3eb43b18484825305bc01380cd0ace157c072802101ce04a49c0961082df009c066805f0ace157c2b1856b01ca00844c080e72c22233c952816e8253006401380cd0ace00ac18f855f0296039403f83f507ee039ca4081b727e9017e0138563019a039418f807f004e00ac1fa801907ee0fec02f8a4f14ae157c2b38a3f0296260409784d706d23ebc5178769079a4c74223405f804e157c06680e5063e008403f80270bce00ac2eb85e507ea177c00c83f707f6159c0a580e7036e111c03b805f025225dc4bc897d070e135c1b491570ec612220dbc0e5063e01fc01385d700321d7c3b482271909039e01083f707f212bc25d8387036e039c4aa9575144906de51383cd12ad039e01087df00fe07c40aa812f2a510396013856301ca008407382f112b9039e013855f147e00642b3802b063e052c4c0812f036e0334527843f088224e42f383eb07ea0fdc1fc83fb079a28bc0738a5708d20c6c50e844d089e07347cd8ff31c1e3f5c7e682f905ee185c02e81ba839b06dc227844d127201fc01383eb07ea0fdc26d84d9039a1d8c7028fa91f4e017420481ba839b136426d83fb07f2039c52b84690bce0c7c015831b1272175c1f583f500323a2c1f2805d081206ec11387ec837700d461b41b780fe009c1fa83f907f63f747e48fab0a061d8c7f240e787f20fec8a940e581ca01dc21f80e682df25dc0db896503da4b6a073c019063e175c05a8227213a4042072c4a7063e01fc013802b07ea00641fd855f0ace11040a5805f12ee3a2c3b18e691cde1414702405f80421f7c03f93eb282e04bc6da402180be01fc01380e5037600840738a0c8043508c013864b0042177c120894f00fe009c2eb8019016a2524a8c822d263a05bc71940e7819a039c2b18246837703840dd80e7263906ee072802100be177c120807f004e073432581bb2bd907360e680270ace158c06680e500fe091e5288a6113061cb40ab9481016a20744f1885d2df9073602f82e511c506ee01387690bae00640b7d0110746089a072c0270ace01dc02f807f004e03342af856302de0f340728a311306290c53095dd03e212a49f2812d134905be02f81a102de260c03c895e82df01dc0138563019a0fd41fb864b088e129c0b741a192de01e44a7416f80fe02d40b7807912ae25744a481f1045a16d4433884882df05bc49e405f804e0e7c02f4159804e1cd42eb85df003242740b18247069a089a094c0270e862702073c567004d039601383f507ee3792066c557004d02e63f0876a80ff0e1402f40618e6a0e0202fc1bd004f0184094805f0bce00ac2eb83f500320fdc1fc83fb01ce033403f84a7098e02e438c80e5004e11a45118a130dce46d423281590aca14140a38fe4804f02e402f80e7019a01fc2f385d70e3203942cd802707ea00641fc92f704f6320423280b71e59039602f80e70172179c2eb8719019a01fc25384c700c204a41fa83f907f60394234859320a209ec373846523ad039650e84a9142502e603f83f507f202e4779407f81ca01fc073805f0bce175c0d087190b3a09ea0d0c07f019a039c030812900be179c2eb83f507f206ec38f81a123821bb425e89ec8343175c2f3805f03761c7c06681cd097a06820e6c0e700fe175c2f3805f03761c7c13d82b301ca01841fc83fb125226c20ddc061019a01fc0dd81cd0fc6039409484bd143a11ec8608a13119a10fc44f937318fe273a159c29107f20fec15996391e6e0ab48c442b385220fe428196391e7e0ab48c8427b87ea0fe41fd91bb23de140c8fd41cd80fe039c030805f0bae0fd41fc83fb039a46ec8f7848b07fe1004a328357223e41648c582a729c9073636f831f0f1a039403f80e700c204a41fa83f907f607348dc91bf22de0abc1598f2704f6430446888b90a1a042c0d9803707ae21cc43c887710a24b9441c813324d60b8c82382ff069a246213dc06100be0fe41fd827a8567039403f80610252017c1fc83fb014211e444e88d3218209ee4948a1c839b01fc1fc83fb039a47cc1fc83fb00fe11dc79b8027003209ea0e6c0e700fe009c00c83f90a0a07347f184771d8a09ee05b81bb099e03320e6c0e708020ffc03f806100be175c1fc946506aa0d5c0e6918f22464174a728291056658e479e41cd80fe0fe423b81cd052258e476d82b51e35073623b831f037601fc03083f904f6043436481cd060240ec42a883929e509ee1fc8f032042204407b825b1cb1073623b80e70802) (ReplayFast.packedGroup 6 0x29f4564812b1521231e3e187cd0d71230e1a08fbc8dab1b5418c48bf868a0b220d3c1a7034600b2181d45311f509ee0ed93e083bb077413d8f6482f30c0c0bc48bd84b6097475a423180de01ac0f2422f84620d141179106846301dc45e939d234908be5e791a90d86011c041838500ee0c7c1a88fc3087645e42ff9295007e14244388701080607a444088870fea214447895bb0df20d843ea8285047642542178251045e08c48c29257082122f6741825104ba22f484a9043262e17449d448bd84a2097484a887d2085228e15e822889cb1b04272489ba086228c194910706de226a451c03f08062204428889b06c20dbc17f91068a3b182c28e48a1808e2cba31fc4ab0c7d226e07391a511362c6244ec763074d226e0cb93170ba2019c11d93a9050a4c9a43ec067008e226cb8b887d1f86063404180d303f21e6a43ec89b273a46941b7910706c22f3c8d4832d2b76215c444887c91370dbc8838361179e46a418f83511f8656ec42b888910fa11148d2487f8bfe4df243ec5f30876525c8bc4879865a56ea438c50910fe4b7c0724865808a1e6a431cff11ff1211e3ee960b24a633d239ac7352c6d12663b983cb093120ce1a096e89063117c22e86630b091f1e07c84da80db1f1c03640658f8e01922f5c7c70bd515f63e3857c904f1f1c67e48258f8e228a411c7c712f5207e3e38ef08da71f1c36948118f8e5c22405c7c72e211fc63e3958a8dab1f1c36a44db8f8e136a3f6c7c728f51f963e394088eb31f1c3ac47558f8e1d523e8c7c725091af63e386bc8f6f1f1c92147a98f8e1f420f2c7c703c91e7e3ea96828f371f1ca6947838a524c823bbc06727751dd60cf8cf88ed717543264753857a4b8a3a6c07915911d2636094ae8e0317fc38047458bba1c7a399c02305191cbe29187208e5b0044a204725802208fa386c75f28c91c26292958c8e030cb49b246ff8022090210ac3ab042904d601f81348dfb0cb4b7d423382aa08ca218c0d5098610c425145a98b521f943c085ea8def1f8c35c44958e5a59320bcc39902f230b41bf87c1092915c63f185710d711bae30492c08db31b0c2fc87970cae1be447c883f10a2002a366c33902e61bda272c10b0a0a1392038c6050ec2556a036c07100d91b1e3ef93ac8d8b027c333828a8d771f1c98a427b84f64112348c0dd00591a16a3480fa84271dcc10946818d9e0026b0093108003000400481368cef20c420746718efe1e9a168c68505a119be94e84688c831dc446e88cd24b117b6306834d26fe14e22f5c6292df1006600c8ca08bd3006437e45e7803219022f2c0192d89102e00c840a84eb006413a45df80321e0a2ebc0190dfd06a600c81a88b670064b7b45ab80325bba2c8c0192c1115c600c9512827b006409e456d803255c229fc019104d143600c8aea89e70064ac044df80322c9226ec01919d9136e00c928889b3006497e44d780324f6a268c0192689133e00c92fe89930064951415f8032057a0b0c01902c100b600c802c898f00642f640d7a48a2c6cadc80d6898b0b5416196ca897b56ec99b959a891711bc23b909889130424361883286d307b41b4447d83da1cca23dc38f104511e625386cc88a7024caf942df8bd20b7a227c6d712b511363f7927483330e740cc444b8b521c02034c0691a9d10260348d9a880301a468d43ff80d2371a1fdc0691b890fe60348d7687ef01a46b043f580d234ea1f5c0691b910f960348db6879b01a46e143c980d2372a1d2c0691b550e2600c82cb002e4d6a1c3c5b116110e061ee92f886fb0e2cb2243698fb231ea189c3fd2db10bf6348830685f71a54ae742f987a2595a17bc29117cd0bb60f495f885c719f4b1142e1840a211a16fc73906250afe0f496b2857740fc95942b392323bfa14bc155287d09ce0cb808282b30e3c0ac88d084e31f944fd424783b20e0a10bc0691b150856364800329c900ae00b82e70056508c170801705be26f2109c19d105900ae0159595002d051638a87ac802f005c105820d0db2229c16b40298256007e03c817a802f0bb410b8969005227241718247139a24c41c58145002e0e8c15f89c4802f085c4b482e3003e082400b82130566508c15d894684270b8c105820d0526091483a4145841e0824105820d205643e48638215210500a6176821712d2083c1058b5913aa09c41cc89c5070a05541718247139a00a4104820d002e084c4c6814502563d7c14b881e84e3083c105837d06f61f0c24a4217841e082c10b8cfb1391085ea8c82e3048e273410789e505ee2e6c4e282f5071243e210ac27304e20bf417d8217042a538a17bc1f70742271417b940713c10bde12389cd13ca0bd4171820f0d3a18f4386910485db0b844d542e3848e273417089ab07922632170c209041a0b0215fc213048e2734107820904160e7c4e482f52006094417690250c96278215dc08300f2387a159c9e504122784386863d208109ee196901c848f083c10681cd8776075c80583bc8377425c82282491d0906de1d283a10e3906860f696b282f31f243e196b7077d05be3ee926882b31cac0a9882110c2241c0bc961b0e9a048c60e41298d324d32073c627262d03361df83bb0cca553a05ac09527a501fe12b8f7280c35b5473286c91d55017e26086ba8057597415f40278b12160c3bf859c804312e42558a7a8033)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14142848f4e92071fb498748e59d823b442818ec8919758947f148a19d823b3c2358ec49137453428491668e7b1cf439c84c68f6312d43d8487d8cc61ea23d8c4b72bbd1d6e2e9956a890314248ea42b1804605a2153c4b515990a663f68534852b59ec564428bacb6585a144d64719ba04ea143c75b0ece1ea2117c04d25c6024c1cc84dc83474d7c09c40cd8306062c0f240adac563c3a053c0cd0522029c971925b029e0a9a053c0cd052208bc05380ad256a004c91a828b050e19940d18afb280e0d14ad241a3ab8a1d5c0bac3a3176502b6053822f019a0a4491a82a7008e02fc2e9817505120a2c2a4809b2b8a2ecc0fc834503460f9a053c22f015a03341488295246a0abc1d18299014e1fbc67942af87c20f8c0ed940485334ad400983450746029c3ab82dd19e60a340f081a2852b0a4406680ad045e0a541538047017e05d416e81e103b60f841d08064852b00ac06982dd02ea136405f8013008e4fa44888a9c845f0a4405d80cd0522013495a92ad0ba602b41588b6510fa020403e8bb3052a12040668251045e0a648684295852a0abc83d825121e90ac60ba82dd05b2034c92442ad888e15042b442a7854e1ec415682b104d2469243ec89b10fa09a486882992349226e14a82af21ea09a4728487d9d060a6472347b19d060ac46f6466ba48a3cd2156c2691e410a9e15782ad1bf209a47ab40b9854e1f2405c4481a0ea0a6484a43cf8a121b0c19043bf87de0fc48be40ad819a0a44056860926aa053c1cc909115f64cea187d33701c90aae01587e30b561e9a0d1c7c1077d02b618781a3019a0a4405695db119648d42a482ab00363b62056c30f034602b4149c68f0a9102b60668291164e02b4b8e8b7f0f624c9c1e98293079e0f4c15882651d050f3e1338f20815b03341489235015a1ec43f383e703ae0f3c11082230022004c2e885d329fe3e4c14643cf8fce0d4c1a2839926221e9c332828d0026006c05f82f78ba20902056c3cf019a0a44056822104460bdc00885d10c1a09048488aa70dd23c9415891a8815b0f3c066829124824b741a9834507460e645538913015a3c847918f171d7e3c9477e8f190cd60fb428486e1040e0c821e7c0cd055e0ab41e98f570f624fdc99382691bf106e631781b885270a4c15782ad1e290c3e48181a3819a0a441e781a285273c2c158914483470c3c14881a305262ecc0fc848101f6033c068950b246916462cc859d0bbe59c225ec54f0a82009c2ca4481819a0a449ab836124b60c7c96e88a124820d1443e82b11e423c9478b8ebf1dfa142425e430f819a0a4418783cf8c1210fc493430f855a0abc14a80cd0522068c1498efb176607e4155807d122208c2155c23f2a1608ec2e88013073248e2149c1a3019a0a4495692e3176617441cc823c8347068c2208291019a0a4c93e42a78e161f843d34293809a4ab40ba82928347033414881a3054e5c5c9ab82a987322eca153c0cd05224b740d195e7088d068e06980ff01a603340158291009a0a9c9ab80f5124e174c0ba95850b664eac0af956b03460792153c0cd05224b7414884470c620a9c9d582bb0aae029a153c291019a01349614293ab0a02f2066c2a905260a9c70f80cd04d210fc82042a785520a4c1578e2b019a10fc15788e4819b0aa406692a1052202ec15342a9854e033414882a9055603dcb7242a9854e0a4448f82a7008603340158291061e56ac15482a7019a0c3cad58590861f0c3c15782a700860a4c066802b0522019c49680d301ea10bca368923012600b483290550fda226c82e8481079e1114ada43cf850a506463483cf19a124b6153804305224924491c30f055e0a54149901a861f0c3c1538291123f03dc05d430f854e0a4c8218299202e024c02180cd00560a4448f830f0553034c07a807d2c960b7401681a30f960aa248fc2a7008600ac14990430532405c0498067005a0334169903d05220c3c07a87ed085e51b444d84672075226e0498667260e19bc231430f854e0a4c187459185224c6a155c68f2b0a4c6a153d5c105270a9c155829312450aa62c883be8527033448f82ab054e0a4c86982a91e46024c148889b22f2013c05e489b969a180c16a80d30126010c03380f50b66136c3f68fc3233a141412c889b2289247e15582a70526434c1548f230522247a491c2452129247e049931b169924568a383411f49230e461919891b3097446bc25b1d011d963f38cf2819b2454a118915019a236446b829103f20f9c3b295c112460a54157891f2035248e46c95c111ae033448a81f907ce1d9414890430532405c48fc7572a9d245646c89032b81238e40884c6861f0a448218299061e405a066c0cd11b2238c1578e2b11cb09a483748e3819a23640c9d04104d2387a066c8d92b820a440668295055e239480d40cd91b2570414890430532405c0668d00830b064c0c2881e91b3235c46c88e305560a4c153829121a65a44aa785db0ba619943ac864d2846240a471c2a905560a9c79148d985560a9c46c88e31699240e14880ba91c70aac14888e311cb03345e648e385260a9c12e90d091b30aa4153825d1e4103fe0fc80fe861f010c92440cd8086019c066424386724112066d54f0126176c143802b005a090c0d1830f0199235e5d988cb95f6576a097c8cb025e29d40988a6e825f04b40978a8e9197) (ReplayFast.packedGroup 6 0x2f3c04185d3192222ac031845f2ada24dc25180652b5a07f42ce855f13d61ba43df478b81fe22a412e878a93530b24ae2478ba0921e2c76e480b825e0bc414447779352167207fc43b01fd1c86b80875713c103fe22280ff0ddf3c3413388a88cd719ac8e946ab8da21c82262c0670eee131440540ff8876111407f89fb136e111407f8019085e51b449b95c511521aac1648047179e020c4558063094656b496a87bf0dd21bbc4f5855f15ea12dc67149838fce260a07fca150032286496880ff16de176c2e993bd2752284250cca15248a00644db899908be174c45493a9014e1aac1618aaf095a303243ec65f10f927ee06a80fe89f315cc27c49c793f6271a50bccf118d9285621d8f3493f7099c12c906293ef0c9c19e9022926b05ec0f896989017202c49a49c7938e40c249bc93705ca0bc46174937959e0b9c55a4097893e1274a3681db03c6025a362c9fb0d89006621d80188917122c774466baafa487a00cc441085e00644db8f35126e19acb80807d050a27842ed85d30eae08fc4938b6a8cd710bc79a866b126f0f8c1f082c50f8a076c25192448cd7571434980bf05b6076c1f045b3a3263d0c0d98fe8817f51b43354019926e082402385b300fa0a140fc83e70f8202fc162801908823cd205fc047017e174c22089e1971203fa2d9d2d5068a011c21789b71332278499385b301060b140318a131e6a24042698a0d0f5e27da509cc9113e524de1cc89b7088a11041648f3514261a4c4cc95c51416324449b970e94270a146578b7916ea11cc9c24a11979a2de423b8b74941f126ca834a0d893635aa505cd4528d9281e2bb84fc940b0edc501d4c90639278e13f89e2940340fc98387ae93ff498c5aa94828b671a4c2d995c493fb52c44fdd46d248927dead084a493eb140499049f3aa0e126ca5849ef8e56054caff476b8bba1daa3dfc7bf05ce0bc456249ed879632b23dfcb0f05ca31723a8cc95271a23444108861120e27b43a88b4916e209443df49edabba52024f5c9eb05ce0bc456149eb98b60b9458649e98ada128a4f3c7e7284d27965ac856893c708dc26349e1802a4c624dbc4412dc91fe63fc833b06463e7a3fcd10506523f022fac5f50ff2100a3e3c0f30f8d1b3628386cc8db30c9c36c4213878e084a438c03f10e11a0628c86808bcb00ac2f246fd8a121bf2267c02b099d1e163c289b68c071f6c301492d857a24b24efc1ed24b12766368955c80e30d2403849d780822ec24eac5730a2e174c23080230baa13f24e9c02b098d27463ed9228905b0f4441644ddad2613724e7c5132921272625095e68d27029c34949bb86760cf47db4247848e501a4ccc013255120a602192c48033199c414801892db521c14189ba91b30b040eb8a9d296922d63688998832723640c9473da9c222d417f437b8e7a082c1bd496ba9ba19d24b4c969139225b4127896a92d33a5c94d824f12d1273614182c0939739b412d903093933314233825b048a38e24e3c25d22b5271673f89c384d24682442c8850ce92706815825b1ccd26e63959532936f0c2c1de41a58ae606924dad14304d2399a4d9ce6908ee39d24d8d38516ee11945bc49af934a11a4a0049ab8f5a26a633885948bbf177c36e494f929e0d7214cc1a9005a166414c49a7934e37c42358df8934f11dc2368e9a9267026c1474863a66a24cc9a88862934b598c2cc49a384d2267612d906a93370c4c74647e982a25074558436d86da1ea22f3c7e90bcd0da61e583688f571f8c3d549998d9e04824afc23d12be08ea4cbc68f0c55265604e845c8fa31f4418e4993846208fa4c8c6cf06b9263e32484c6931b119c743495992b238fc1228e2693131f74376968f267d261e408940a93071dfc3d44981a32e3c7423b917092fb25f44c0904104be3a024c0c26104d6387a4bed1432056098c733497b8a12141c8b9497988e211d478b43c18baa0f041c14977995e10bc31949758d7608f24b9ce7904ae42224b8c65d091120a60d488288e7739c48b1826320651ace39d863288371cec20d45e99d0a39e470395cb1ca90ade01585e90f4d09563f186b30f96095209ec209268e04f4b7f429f853e0adc77c43cf87de432c8808fbb23220f3c8b74725844608842e88724879f081432b83ce8e3317442ee87188d9b00c4366496fa16625b685690a292d70c4c7484969a13611ac854496785463bd2152c2a505720a8c77b405b80ba016c84542a59e3a0a9486649658d86419a4b0c9611dcd258e76f82a520312586237922e92bf1744a61495d844608842e9801308bd04f60fa813d268d1cf639e837e85bb078c92382dc84f7111413d495b8e7a0e0a334c669098d256612d824f201d255eb61859892ab1fc494c495380fa4f42498c6092559180e3ee87d51a0d05062ff86032d9e41ca09ec14102791f463d487d1126104fe09f802c92a322d49df494fa90e14d24a6c7e30d69252640f80bc8563006c15849478da64c3a39ac7eb0e692516118823a927f52dc18c493d8a224c8249cc0f901e6079249bc5db262d11a62ce85990a1e11a217bc2210446004417b49358d7609020d0c1a106fa2342499c8630a124cd2498c785098d0db61b6873b098d24be2f1828c8837106c31944ed95f22b2457b8ad513422b720b4c6dd0fda13b40b442bb8576111a496c04d2491248e28994de923f)) (q (ReplayFast.packedGroup 6 0x2946087854a9497294424d8a0087730ee43d449bb9402109ca2148c38fba292a39cc4270f5d07ce0f881f2897312e425a84b7155d12e655684b9183d0cde2ee873902c5090e46183371376090c7b249bb86660cc47b748c3918626ec81b833f1ec526463e18990885310a42524af7a6761dac2674aef80323ce2576c18f00310cde19a832f066e3f12575c0ff06292ba616a93ba89e3008c09084f108c128fe48987af147d037625095e701b90b4e169823a95af0054562d4fb0bba53fa4fbc9f7096a12dc5874ac38d22128a13ac02b29a209d20cbc19700312a96040801894db2d1453a82e9166d27264e4823e94d73ab412790b8914f3a4c1958e5685b30b5c45382d894d32a141738a7294cf3a9c12790b494cb093c1228e24812f52c404b432986520cec1918f9894c340441b79522917b22f483882691c5921961348ffc8f631ec47de9199065a440a1e3c86517ba0f1c5dc4a3194620f146584a5785e2295a51dc25104d239124a7c9c5267a09a451d44ff929e4ecc27f4a5d84d209747134a5b888e244c8084a599d1a39cc713499d933a3ab252bc2e51741295617882e518ad294e134825d1c41294681f95070f5d293e01a803f1bf9292e51985ba81bb127c24e80dd2601291e0c88051298d1ec63d88f99067e44b23d8c325064e3fba38bc7b10e2d2916a2f84d28503547c140846094870c947b44a3fabce08ec315806b09491c5e38b8ae90956577a46fc67f11bd106e20d86e915d927de58584b91a0d1a4606c86908d671c1ca9e89f689ff13fc1ae46338f8a18ca20ec41d0d6528f607285ff28d527de4fb963c82bf057c1c14a3b9fea28e60d98f508f171f2c3c54a35803a53fa36bc6d309f50eeea8f86db077a0eec36b9600946718f44e8457f823a15fa518cbd7078e2ed2517c03b1db927de4fb963e93231f243e6836c87370e6c00c47218db6264427e47078e421c1a153c2a719191c863909067067e3da248fc46d08ee47f2399c25f04d641aa332d069269e3fcc2818fd0877319941dc873310492396472891f24323cca514c5430f51289e33986f8944b115c2ca4747807e00d470344c989921e9a366c7470be61b32118c5470461288e2a1857c9443134435c4a1fac06459243ec87d2521287623b8e8c9427027c509489b91363ec24d9c9b31bd5286e8a68f1108ee459250cc1eb150507ce0f981ed14dd28563818711098d284640f80b6940f087430849fb84b2099471249e1809a4cb2442c5fb110a100a4edce6d049e42124e4c01d03590c6607f8318937b4f544ef49b1894603749dd4977a5ea5ae24b2c7f1098d1d06303933a84631ea42f58740835b006c0d682308003000403d4941806a01ea37dc6050c991bd637d85c90de9050e4e49328827f050c09f491584624eea461c9152055228607f831a854f12e41534865878a0f4465b48298ada12723f4c5230b391f4e0f287ed140d1d4623991788653440c1948fbc8e430cf4b524707918640f223cd28f08f21c1a38bc4b92d551c1e8ea84751e5919a67b5904a897712ac25c8ae48837106c25d8b0b0966333225dc4af09762bba26dc4ab197507764b2902281eb417c28190668123340c0ee40838ff2410203ec49b0b2d0066222801880ef06a42c44019810601dc00c80f5146d01de21d807700fa0e9c04841698ba24dd203ec0770032010c0b48291085e020c07b807d01ea03c405888650056135c0af87ed01fe50f40f2882905fa2654a0c92d50ad2140414c8cd30b32136c2cc904d04ba593a26dc4db209a097473991c689b7413412e8e73198511ee487856888372c3c68384b119a105a60b48bb30e4105a60538721284605a400b82e7137905a600c80770e4253c400c807d25c603d407b8043005a09d440f8375136101de0418bb300ee006404180f101ea01f40218351068e0d540158399050a0f9c26d87b7195e1f0c3e087c5005a09d40a3881f056205a420d86110cd101de03b80919766020a03bc019010603dc21780f101ea01f40218077070a0244058839925960a14a0c92d50fa61f0c3e087c5005632bc4bb830709ae1fb4450856908f62f3c383871705824cac4d8447b8a0200ac26b87ed020a02c418f82990a6a07945c2844902a2508c23d8751191231c47f582e707da1ee401f840303624ccc44087e9103a208444f88d1271a276c62184ab01924ed23a8d42312822dec5c081ed0ea12506a1181e90fd22074410885d11a24e3464c8c57128233da23dc47b19123fac3dc88a9807e4dea23dcbdb177e2f4c59084a92cd5024600c808301ee10bc07a804300ee1a4c1838399050a506496a83e7195e1f044548927179e508c4d485d3014e4a7405e894901220ac42a289a50a9e218c23d49a9814e570c59848cb89523032454d38516f211c45e6447b97f6304c608847b182922860b0842f0a9520a621794828f17106c26440838032010ca5280828e4320a400c46ef8f6e052a331c8a10cbf232c23784771f91131605396f2823721f422d4117ab1e178c48d40ff8236045c0f2401988820062031c87d08c1006621d80ff142a00644db806325a227842ed85d3277a4ea49c280650e41018e21780ff142a00644db899900c64e744d4946d251e117c6488b1d0eae1fac26240658cbe198c3ac875680c71bbc07f928f085e266450a8019136e1e2c02393a9264e) (q (ReplayFast.packedGroup 6 0x338a0fac02b0c2213220bfd161209102060408b7e827b269c59240818aca02042b081f5027a10cc21c83a1073a506495092e90b3a254c11d824a827b020409e817f04460e841ce81032542278498689588447156409e8081088e0e841ce8103252e244c2e883c1202105fe2b2856102fd04f61d0813d06320b040c382c9127203cc0c881f5073a50641118a19012215942b0859d087e02041db43198742130c21f813d0ab21594040856103ea1d1407983c1057a17442e985d5253a240c1ce941925960c642ce87c10f8a0ef42c093ab139229aa3a2c4c3027a15942b082c5248a50642ce890088d319941348e8a87a745dc1348e78876f297433589a2851b541c51f42238ac250640db413d810204f2110c90f24c504f62b38bb3027a07d40c38221009a2522110c1f50442040406a8ad1253e04f42b09423073a251411194550eae4a744b4422384422b440fa929f073a25148084221827a08841d092e28443159409e818703ea207c1ce83a1087e03cc0c8856128d253c44a4804f0ab24dc4808892104822b1492285db0bba0edc9fb8193051a240c048846910c60f4a09ec565020610fc0fa80fb01a2033ca278221027a3ce2110c3a1020610fc0fa80fb122215843a2971b0442088c00a85d30baa15649878b6f004e1654480474583ea0e742c890108283050495d473b841601cc01645f18f7217c42fc91da813b027422f47338e661cea1dbc5d10e89026e04d83b7125e22825b5c9910a951f2619691a681971f0c3e480cb28252d9619d8e72969b38bc71885e71c892cbe3dc8b2f23b617e48ec4b2f8be217cc8ee4aeb8bce3982521ceb7067e38524cac9951fa528661db8aea933b3acc12790bc853f48fc14f4995867e4772195cea71c4a0cac72d4941928200d495b49639c4638aa319c633098d1fe690890e9241e44a42f3919481071fe45be80828af715ec4ca491f923e11bc8de496192c230223fec5ff0ff9232e7a8921d08ee474a3d2d1a51ff60cfc911478594ba267236ece631c560cac75b42158cae085231fd6271d691646488927d12890a7e3c284c6853b0a744b1829f053914d631f88cb183d13fe0f280ff0cf50ca61949023148640f2090c1e302421a42277c1e91431046e277802b0a4a046c3f187a5048f16acb78411b89de1454292855d0abe158427f824700561fbc35b86b90c9213cc1d3802b0fde1ae435b864909a20c440898019249e231c226940703ae497c08d44ef848e13bcad688e689df13bc12384ff0d6e1fbc92788c7089a11142ae811b8236166479a94a513c24eec4ac44ef8056091c35b864909fe157c2b087ef0c8e231c3d484d10aba13bc29a8b650d6e0e9c463802b0c921fbc32387a909a21b741888689089a16444f096ec8b231adc3f7924f0c8e231c3d48591248a4d3416180132659164635b86490c861642123c43f048e2cba499c62d083d132e8bd90fd065a3ee21e0c04d044d091e21f85490d121fbc9b98bfd0abe158427f802b074e0f0430885d70592529498096ed0622091a1e0c4ff0ac2157c1d3843f0fde4dcc2a48bfd2de2132c15e94d1294a0134a039301044e075c0ec83c0899710fc2a495ad099624cc3308599120124ce21f85492b5a5bc426589332a3e06ac8b69664926710fc2a495ad0d121fbc9b996f109960b148b689332cc913fe3f784fe92f307cca9842a5854a5b2227fc4ff169a2d923a8c9790ea12d9634986b892cf259c7984b579722308c1e58c04969b10fc27f8b2f8d2615224c6c98d1d212c6695c8e21048a38da3a8c7511e4526de7a38fed0366465a4cdd0e1010e3cc246ccb2f22ed13fe4db84ff087e1924015899b089a0b2447394070d122364268499b89fe10fc324899b14a71fbc927499b868a00ac22688e707324c34344850d09a213cc277845b12df266c127896f213e11c485744ff8d6e13042ae854f09fd26be529961c89ff2c64160924505922da49e9835d05825bc499885490732534434784ff0cf626ba58cc345043a00ac58c8b4d14d729ac13482511c7d2d36286854896572cac7498b3784d2476a595cb3704d2443c5959176966f3a4472b8e790bce3922597d1db221e2cae86f85e723b12c9e2358fde964b3a44743846f1bdd2c66b7885490fde0e6434789749453307c6128b3128fa2ffa190c6c3064115d62ba8a28962f079c1d34a59814e59520c6c18d003101fe745807f0cc9268e05389a314b11646015940703ae164220cc011003a10624fdc5a10b4a169c66049cb93f6272a587cea701d23d22579c52726412b960f780ee8c671f0c3194ac39d02291e1279092940b0624025818114210ed60ce83b492af255c57984ad1975255e25484b715c9213e42782d08bbf16644ab85de8f3709741348dfc83ff07fc9e947338e663ab41308e26882f105c4f446d9813227a214dcea120c2098c90442158536085213ad4a504e91a561a38a468cf7026c50245e785461b62169c06b05a5107634a841c8bc317842f3429983ae0a62117c20d045d12f62a884bc8c83168c320467787de19da244c1d70f350c8e1968488842b0c8c10a432187de0c8215bc7e1056d19e633c867b1069127e414849f061a1a4220cc41915852c361f18c9307c112ce66a9629155a12cc6054b0b83e616da584c7dd1269007e1cb801e960737cc1318f4487a72fc45d283d318dd) (ReplayFast.packedGroup 6 0x96c82d4947868217e436085070b8a22dc457883d11f2289c10044ff89fe0204a119474837f27240df41a78056069a106c20d12bd1b56238903489df1f3436a439b80ce0e6a24fc1ed09dd083e107849e8db3288c4a346b3863e1aca117c2bd045d19063ec864080530e440144281a47e0a0226dd2d51419118610689e286730ce4a92445b88c21b6422d4223844612d426d4a6588e211948fc4a59a88e18c4a364a3ba93a15cc2f18af109fa560c3f6486590ca3fbc7ff8a3b08e23f52432c4411c2e10fc4324a3b8872219421d8e16946b0174a5393f092071b3c481490f82c602ea1bdc2e9121d058e15e8a3b14960d4410e834b146a058c1f085db03b20dea51aca4b06a228ec95f8a35057a4b54371971d161a0f841f181d70f821efc52c8a03016a5b4ca664a5993d60e5c534838d05e22d22525ca3b2d01058e1f18b0d25e61f0c0b14a3b83222dfa51acafb03220d44b404a1f8102286629281469407287c8a0415f82be0e0c059944e835f3b7c7838f21035e3d324e4c0d30c5126e6b3484ad096e302a4d6d1d123ba141c7e949818bfe1be2480c9011fa5069e0d393088ea31d444c046d58f860dcc36a41838102062c0c18a1090ff142443f49a986a205224ccc999205226a412e913c935311144d44999937226b4732939d227a266413390fa938b2dfc00c49b9937226a24d6c99913590b7e104821d043609f416f89e293732664576835a935b099487d49a9933243ec1328e64934f15cca834999933244f44d3843f2259269e89f84712226266421c913c9333065c1348e64830b06144cc439b84760e6cb8b49a5a4221a9c90949179476245a421c77307962db21ebd2fb0756210c43b83d69347018c0118826933b2044a1549878ada134a4b8c83f10e5259634893b092bf1364ad0494dab5a25323d7c7af16b6134a214c42911312516b4795d08c8b1f0c32249218f461e8438587f10c9922fe3d187a11022259240bce910f0f093c85147559fee1d265938fce8e8f3e5c2358f94821f043c49c46858ec6562232ece631caa1e5c73246378cfa19fc62346338baa174451a94fa84430fcc3a441a38a9e088208dd423023502e621f824a803f007c32e8b10803f007c5c98ee3017229345ca40b98d0a05ac00c80b9172e007c5c9863d25aa2e440f8839706422e343ec81a311a2241c84796968347007c5c980b9172e4b545c881f127f24b3425392a11515007e00f8b950e8e007c5ca92d50c6e508c5458b9101722e5c0aa80792cd60e2c8488b8a803f4b5431b942315162e4405c8b97003e2e3c0aa8079072e59aa00fd2d50c6e1fbca118a8b25aa2e4405c8b970fb207c42dd88d11042590c00f8b8b0a9e1d5205cc0b903462e54b4b839725aa2e443ee81f1102e4034ade863d00f218ca33dc16b0031068e2af80b882ef1b0c08481a281735064545867b2832205c3c38b95151601e496a8b9103e2192c2ab8b8f0172208446885b48173055496a8b9103e205dc9dc93a3070a02e240bd2d50c6d1e1e1cb9419151601e496a8b910fba1f9cb21941717161d56b1d93a28e8f155c5c74685970e296417386328cf70bc45c946378c6e2e4232ec65d01023b8a32ec1e7172518de25a84b70c672e4ca118a8a8c53020400c81008b23020400c81028a2b14549ca4489810203cc24489388aff1454a0a42798cae09e2252c6370de510ae0fc8aa5278d0f4e3578755130d0c86373968f24b10ac619695c68533078409041ad894a292c4f9409d97ca15a2036d41900da0e640d6828512be07e426684a707ce1f0404e8911204e029c0409423135218445ab829904d2094499186288533267448b87870f2e09bc601409d92be020402680bd12920ac42a7809c835b01b41cc828503f201bc11d901080df0344342406d899a01b41cc802b25961f043f381f924f60b242c888bf058a033c068821b142600b45c28a6a80db0e1407980f907320a14a0c83e70f861f04219806d068a0af40e6842700dd02762ce8a6a80df0af405880b309861334015831f010201bc2b481610a9624e42bf859d013a06b433582691d1a3ac42848e10835b167459583d3293d02762ce89c480df140405880f3016600ac14881ad00de077c14c8075047a176c309809d16560fb43dc83d3085609a4190442ba27647f491190f51ff60eac4b843d388d60f4c1348e9d1cb2179c72543d3a24247fc2f390e486433a6c7288e151d2a398c75b865d040a0c82037c0f9094e2514595806f079f10ac4ce406f94d6269494e864f00de020448b8797079e0b9c442803f13450f3e61d8c5f18b226e459f41ad8a0203e407983d30f721d1c2018881115e1844490823d128a00740d685db0ad602742a6850f079e3f0c8d4881723390f3e235917d079e4632308cac304d2094471a406f84d209445a6406d816200ac1ae8611058203fc03784d70cf6280c03689cd153a18ca4d1c0812846327c6839679170525a63e18cda92a703f49224629814e0204a118b93172a2e2c588828b172108963148224925f145c9ae409b86e2026c0f244ff8102508ca39406f841603fc16084ff00de135a487c66d167d240e2a28902920306cc798474584ae428a2c0cde91232398a013c543004d13262de8776876f1d7c1db44a998da19b463743b78ed6502a18cc53b12c20cfc331424b94ca26b2111ccbd0952)))) (q (q (ReplayFast.packedGroup 6 0x3e7427ec7970d86179c29a86551f09058635386a902c2179c7cc84351f3d05867c384351f190476026835306a221942028797068a0254288932109fe175c08e81610f5a17c443183bb1fd21aa427e861fa84602da27eccb507563e2a0b0c511023a0584242c5732556025402680b70b2a03540fd862882c30d1427f811d0bae1444990835306a221942028797014e0c7c0b086570bce0eac2428fe708e23f32242c8650bf21214aa186a928a2214a0b0d3211f0211c47c3411d86a60d4443285d70d86081c1a284ff0a224c8422484050f2e17e418f83850ce604742f386f91f0223e41f68851115e28ec7c4954305fe53849df856b27864aac94888c5091e193c4308f83106a187c424411d86a20d4c288834509fe19cc43286f50a06047451d8f88823b0d4c1a888650dea140c1f680950a22175c33986c3040e4c8402682090cae1994a4e85730bc62bc4a5e84fd02c2560c08e81e48ccb0d4c1a88865080a1e5c05385f9084e3f5c21f86650c2e1a9c93646f586a20d4c2028511068a13fc2eb8673264221942fc831f1f02195c1d5842714763f1c7e695490c2e10fc3324673887e11047fa82691c2117c62f38f8a8baf0d441a28f9d06a20d4c1a2851126423e542eb85f12ba613fc7bf8657040a0fb404a8b1d0ce628ec7cd4673868a0d441a98865080a1e5c05385f9063e0824360967f0a6a23e434e86a7106a3e7c309860900ca1d643b584c68be3161c51d8f9c8baf4c847ca84711f3114462808405014e0d4c1a88865068a0c7c27f85110be2179c2eb8f8d0d5210fc7c345f186a20d142888f9f087e3e6421c84711f2914461a284ff0a020d4c1a88865080a1e5c053831f0d4e175c7bf86572e3214d447786c111123e6c0cb85111c0623dc7ca45d78a021e5c2fc86c30bce1be429a88f90c9e22bc948856b29c23e242b98f8a880b0d440cb8405090e3f0229ac5f912d61be227fc2bd0cce283cab5448784d2381a202c35108723ee414ec471087e3ef213bc2691f810856290840484031be49b388f6835f39e41518e48822f38547318eb710e23a42066c26f187102662ee8f77048101260248edf04ee4c82024c2491ea201247a6805393aa145c9ae8013002a045a024c0531d9a10cc7a8824901323d6452f80491bee182c29684d5007a17f4108842304be3c4c3b18f212b123c1c0d780cd075227f477c409980a63b347a885fd042209241a089470a0e15aca83829d040220e413b88f12a0a59fa029c4331ea20924029852f271e27547a68099042906162fe88b7115e20f447c8185043108567838f21019a3be44f99245084651b2066c5fd042902662e985d90226092404c8f512ada03340a3437b8a6a508c4dc409981321a4422f42778a423d42124c24908d60654087846704ee08444d742778882471a0cac10f042209242338433087658620c3c0b716d202ea0c2c6732cfd049ea528240821f0924233846b021e482421991d2821f0924237846708d609dc8278f2f238e013405e8fd1121e043c50f40bd849211ac2378f2f08ce471c8bb80bd125a437c1518127229e0cc40c2860d030e1e340ca910f1096473c28c81bd29210656306834d0da21cba0c3c92d21be01340c383a90756443c1a694cf0a71061e975897107a90616124846b08de3cbc23391c722ee476c3cb80bd024e453c49684411d1e05cc5bf8b0d2e3a2bec544837b1705049e0938e8f030a5aba093c04d2aae049c8bb892d21be0a8c8ed87970452443c1a2917723b60cfc0268487032a061c50844878b7a2d1c4a684d30e7229b2114c33f0212121a093d177024e0cfc19291db1446443a093c031125a013412795572142049ca52812d29a223641a28ac4824f45dc86f82a323b617c43cb9539239e143c1dd822911b2443c09384878d8620ba114c345125502f6235846f1e5e119c8e3804d07e202f415e80b121be02341149557176508a607b8e8f006203cc07c804d041208a48ed90df040a048c8bb8665239e2364085926501fe23e4243802c845316f428784c90fce167205ec0a701ee3a3c02680bd003e024c27f81730bae453c1a9822889ff506427f45d781ee3a3c096817311b2453c1a292e284ef092423384332d82418a124c2491e76283448f424993c647a450691bd23ee04447f086f501765344a5285bd08823a6413b91ff0a461fa42ca87a30f4246342eb905b06760a44739850523e20924367930f2156150435d87af047d175e015804d0c1a01dc367930f0a86175c4c387a884ef278c8f48a0d237a47dc37a80bb052204447f0803f0bf614248c688330f2e416c026892d016e4394042865708062214440883f05ce09da37aca0d237a278c8f491f702223f8407c80f30dea1404284850523fe47c436789030fa51bd64f191e9141a46f48fb811123d203dc74c895f1fc247a407b8e990bf600fc201826522aa221c47889f1063e03dc1a9806d23fe46343a187970de927c62fd803f0806221c478888123ee47a407b8e990b7a0fb450c817102e6455451389f10a46143c8ff91f124ca46324f8d42318d631b45d289f1098616d4351812518ca23340649410944f463419f832523fe4484511c5230c1a1a1250cc0f71d3203844a0805d084e4782088c04b14462864087c111021e5342511c04b030528364f1843323d1278e5e391f70a4210ec9908e9912bf) (ReplayFast.packedGroup 6 0x1824127907d0ed24cea092c345001e04141598105068a01541a9899921fa003ca11869d0b66046c05e82ab0f2e049495890c30cae5c644778809087e442c02e8031221a03b403d8af9025a2a6a082c055068a0d4c4cc800f017a0c7c1c28105040a10b46b88d730a1200c42fc840311021fd431a90ff00ba10349e486830b96187494a94e90239081602a834506a626642848031001e17e42018881115e041427287f5017a0c7c3cb9369023a1d0c2e685cb024a4f2488b84771e0224c4148888508d61a7488a9119026b1d5ca4e4125885a02f2082c537068a0d4c4cc80550a1200c400785f90806221c47881050f2e4994238831f068a0d4c4cc80550a12047435f800f017a10fc89391250a1e52f4235911c820b0d1400780bd08e210fc881400f817a18d41a283531332065c02a831f070a441c7318d7b1afa00c421c842d0ed2444488d85ff0a12100c02e88810fea04142088537001e01342eb8135226d041628485cb0c3a186c94a811d0faa1e44a73400f868a0c7c02a8353133202f40cb8e63006210e4888842d2236017495a8291226e14242ff8403111622043fa883f07da1da430481350bae4ac486282050702003c082810b024a44c44a0850f05ca13e410a4381810a023405b9123284652cc32641358a1200c42ff84031116206c92e88a9026a44c4082816b0a1e4c3c2b4876b0b82501a10ac8c9224502f61a28353032e015418f8215070202f489d8e632d8244444cc85f30a1223dc44088af110e23c41d991310fea00c42de850f0e5e167c082930f0d7e04743c6859c8b3f4ccc0b587770ece15a21d9c10b0b3e59fc2b5878d0b7a166205ec3812d820d141a9899907661e5c1c08215032e01541a8831f0d0e443c39c874300da02f423b8f06817b0134b9780bc8e734da48874687868a0d4c4cc83b30f2e08540cb805506a20c7c1348e570b021a1c036874326d11a1e0268e5708d65cbc72c46158a1e28ea2d9c2a30572430c4968efe87670d140cb910504d239521c0c345032e0e0489a4215868a085489a8345032e08541c0c2691cbd085610a8345032e5b045a0910e842b0d141a9899900aa14243dc83fd032e0c7c223887f1102221c45788f1042a0e042a081d5076644ec1348e6287670ff405e826908e2396a1c0d12f04d2397210ac10b2cfe167c3c6856b29a9075628784f9004622420bec5090d8626043c7915f0faa214443c872b0e02054c43881e90562067410a83ed059e3a040ea817d076620742d994ae859f21c438081e910a20ac40ce88790d8604241038509007e0fb40ea83b30cae20d402c84210c2a0e0202cc05901161fca0eac72b07ba054c0848207007e0fb4436886f10d6218448381d511c25544b0580c90c2a1a7c32882cf0d0d1b2e0ce8c9b181e1c8c48e86cb00b20752397c5370a824fc488d46f584d24cf2339d4db0561199642882b08cc7040c54b80ed161d085628482148be3468c0d98f528baf441c0d98f088b6718546514511a342487c3cb921c89fb28e48d044f18d864e1a21bc97b233d10d621a843705ce2afc1378ab6886f2b641378b06886b295417282f1019910864ee890d2c1510662fc85ff22f1101679481b322e10f660d98f5485c306cc01b81090d860eac9648138850308a48df42158bfe042436194ea82c33a1473c88711ca904763fe80e480ab0d4402a811d1ff6065c1348e1482430af43ad411d8c1201541a9835110ca0d1410481970ed210b421c8fd31c2a3e847e1843f1fda11942398fe31d9e3fdc02692b112623e3c14080ed075604743b58757253a55b4a4e812113d10476a11811b05562b8456e86e715c5015602a847706a2047402a816108e23b1a0b0c351068a047475d805507fa13f41a98865080a058475c85e70a02239476581a98b7a15cc2ca416186a20d1408e8ebb00aa0ff40b084fd06a6219420287972a0e08540d488e4842b15ac43285f9063e1be447c88af29c23b240d4c5731d9501560b084fd023a0d4c1a88865080a1e5c1a2831f00aa3b0475d82e11d7206a42108437248a4c847618de308fe10d4280805d10563b320d4c05506a20474760835310ca10141a28ebb05c206a475c40558a2210cc27e851100aa183c10a8161023a0d4c1a88865080a1e5c05385f9063e106428086f911fe21ec23a87970b660f6220cc4fd0a220154307821525da10e42788351083114461a885111fa2065c1348e088a230d4423a843f1f9513c61a8835310ca10141a28e0305c238040d4c1a909f910661348ff48353199c9908055068a0d44104809f248a541c4f98a1314b21a6420c946d03521cec77084f082c304741a9835110ca0d14361816089fb04741a88663023a0d4427e846708de10cc76344fd86a24c842908fde85c327d42f3416192323aea08ec35306a221942028797014e0d1418f811d0a220b8430796df244e4abc280816109fa3e5c7cd86550d8214d2170c11d06a60d444328405014e0d1418f82e125621d1c2eb865707561e5c005887307a9175e7c2846b1f010b8608e804d06a60d444328405014e0d14124874705c2129615e92c285c31b0c3cb85f9063e175c7e48f81247a0eac00582e111d223e425297188baf0c7c2358f850cae002c47486a72e31002e41f88510d86002a288c353023a0d444328405014e0d1418f87490c1e4c8428092af02c2)) (q (ReplayFast.packedGroup 6 0x11ccb53406180aa00041a9802d00b23d6c0d9806121ee0a84162801e80c30d4c216843900b20d14030853a80eb283c9834059805a000c1a98075087e016203ac353005a484c03a9201011a5b0423291dc811b0d4c016922080eb02540268075085a1da405b808ba8461d5cb37830708bd01d61a9802d000601661349222805b065c1a982090116182421c842d0ed20164a11843f26761d5cb378103124e2ac4183804d01624a7403a802d25aa4b2ca0c87c1170a475c238920c80b3022c21f8003049e022c21c8353032e003c02a800300b21da4046811b0c861824000834506a20824455804d255e0a7c07091cb216a43b423583ab241a47b456e94a5012a14145968573240d038623384712382475c8528095248e529409a8b2c811b10e4304843f2676093c53384712149022e001835301165b04134921e8117022c0268003011a09a4052d72f049102361a98003011602340cb8351014a02c413491db049211c490f9211163a01b4ae98286814b1a4c9d5819706a64ab42e88399047a245a046c003068a13fc1348248811701640008003032e01541a9808b2d8210cc3d683d90d6e040c54d866d0cc5022e0458477166d0166001835301da03a402c8f49087e022e1348f5880b3022c02680e100b2000c0768353087e472c235972f23d9022e070804d00b20d4c08391db08d65cbc8ff4059800603b41a98439086609a4908400180020d4c02c8107234d01661a98001235201648bd8471087e4662030c9f3248a016e21f946c8003000c000805900b611dc046800100b2028421f875080b701640008003001e015418f917910e202848bc875107da1b0c0848207014a258402d878d0241016e25391a3006207042138bad0b3246148ce856b00ba54d42e24059ad82000c21c89c28003000c000805904d210e48d24059800236446c9800f0d860154001803102120c7c8bc841907da142402c91a5040223dc4388701252a1f54440817102da214436582b080b300048bc8f231b26000c0078055063e18d495890d30a120fb436180310212081c438870110fe4a5408e817111021f54428805910f20ac40ce84208003045c21f811700c201540018031001e0424103831f00b63c74026808b02864c8421280010a0245fc070813707de017405b8813010a1fca0a1c00f00aa1c048b8408b842e000c0078055063e04b421c808b22e1016e00180ed063e0154007800300c2045c10b805b025a022c21c81170c12058202dc31f00aa003c001811700021c0478b804d08ce45bc1278095211202dc313805783f206fa000c03102124c842128501026e000440a8857100a21e403d836100ae5c2c02d4117822e5b0408391a0822f01540a18509022d050e007800300aa0c7c08b81258d8600c4092811d01161e346c788db1b1a16f4b304125842e022a046c26922ed022e2fc86c30062047443f92950f261e3c44082cf1105018618f835300aa065c00780030062018432b812502fa069404585f90d860424103842322ee45d40d7850722e615040ea916f0286023484441af80aa000c018800f032e0c7c9c38361122625ca0d2c5f90d860424103844726425b0428081770272144440981a52936460a0bec43902f906961f783f3077e460c029918082fb1824092808b02c3000c78b804d0ed245c41278467211245bc99d80950c3d04d60d2802c824b10fc219808b022f45dc083c269000502361f8808d0c31022e007887100a90186007805510e201540018031001e042418f80610272204c42882b10752022c08380bd2d823c7a083d6c1219d022e78b80bd2191018628093211e2e022c8644003801e065c02a835300063adc7418061020e39441d582b110ae222443f96c11d21041e0cb80031d0601541a2835306a204940838116824b06cc0458df8820f5b04030c1971d5e000e0cb80031cfe5b041a9819700063a142fc800f0d86344c02a834506a20c7c1c28e7902c217a443f8701024222044458887110607a43c98851103623c443c817d0c6a581a001c00f032e015418f800300c21b0c3cb8121020e04946f781b305720f5c7248e8d134e04f2092c7970bf24c84b6f8501020a37d2083c31f00aa018400786c30f2e048400181970116041c99096df0a02179c7264107820e3a32090c03f0a120472083c08b1c9206bc2f382290a023a1c51d848480c3000c0cb835300c2041cb6f8eb0820f01347498eb108e211ac7538e9d012a15cc22e84c3016d022e02684a480c337ec75896df08ee3a4a001c197068a0d4c1a88061024a048475580031bf611dc74996c11d61000e0cb83531a4a349c02a800f02120d1418f8385026a0c0442c88b7277e000c72992af09fe183c74e846b1d25000e084830110a6210442b92e50546195c0018279026e04e4083808b03d20a5a09ac00f032e0d4c1d483ab017a394a090c35106a6065c092800f00aa0c7c2fc8797020a0482092c50126423a2a090c7970bf20d4c0cb834500c2003c02a831f0bce1be447c88fd10a22224158887f075204846f796c11be904860cb80bd1c925b047264105806e06cc0bb40bd82424aba007c19700aa0d141a9831f017a003c082865d0872266472b803f0a1216049b4811d12621d0c2e68061052222142358e5f0d3a04d472c4105817a10e4082400180624b944048000820b04940828345017a) (q (ReplayFast.packedGroup 6 0x3aba030c7612b12398c1928ba480b71404282871f0d9e3aa2007c00113c24cb40088015001e2b1402d8473049e10fc859405b849e3bba007c05b00aa00044f0800f000227849748609087e01841db852308f101862c8800125d208243f786b903ce04bc286847880b700043b4932d00221824030805b2775018600089e1029e015400592e9058a0184509853a80c321c4127908080ab00043758609265a004402a8f7b27761da402dd33b00b310fc226405580024e74375824f1c2900b6304800104121d84016400b8dd6002c02a8f8f00024cb400892e9273a38544f08ecf1fa6197c23992451fda528c1278f7b00b64eea02ac00113c24fec0a7400f887e0162005c001273a278400785f100aa1da499680150022053c3048209058a093c036800b2e164eec5748461267610fc32188c70c8e1bdc22592e10bbd015602a876900022784974860900e24cec21f94230be20164030407180aa00044f0824f00db42dc84a40618dbe046c155812f0aca167202cc0e901da3d1a02ac00113c24e74007402da6ee1f3c3ab88be801f4dbc741400b8be2000c8d481b31eb5000e27786d100e2276429c87a30f421ea429f89548003016421c802d00060154007800100da018400580590c120d4404594230ed24cec3c3406d80c2002c02c806d00f60322036c06d087e0162036c003080e01840058059032e10e48e480ed0ed2205c04680590c1200b402a80030062003c084831f2676508c036885725ca04e43738a9880db01643138061001600b4000800f00aa21e41588361075601b411e80bf21c1023603d80610016023402c8609032e205c1d1933a811b01840058059005a0004001800f00aa0d4c1a8831f2846022c04692b11e6203a405e4105887e3cd2064c42d2365023687083ab0ce60a44150893112cd022e480804d256224c405b90e1052202541404061805a000402a80030062003c18f800d8a1217fca76400b801e00b4361800100aa0c7c3cb807b0242003c0008055005a003447c885105620eb443c83dd11fa4b943fa831f00b21824030869d0016000c0188109040e022c2168769087e193499d8613011a1aa47948405214e46b484d846f0266103c1f7836302e20324452408da5621aa486c408b801a23e418f8055001e000401680590c12018434e800b0bf21b0c103867907e610b4045400d863e01540078001005a016430480610d3a002c00185f90f2e00c431a86c30212081c1c292650df21bcc28085090e861f6c990864d0eae4cec30986250116041c21f808d001a1944350867d214e19dc8d6408d8bf20ebc3298322801b022c2fc86c3040e0234aaf88550b9e1954082800c820f10fc204410580ba081c046955f10ae22543ff840f2792021423f872908be365ca73408d87ba4232045c3ef07e2003604590d480171e5c2fc86c305460eac32b82b10016214c47c88410de609e43a1800d0c9a184c1914061805a0004007831f00c20a8c32b800b0119018618f8055001e00b400087970d8601ec090806080f710e402c406180f60182045d1b12356269c8d7407b80b24ac41a2842d087e3cd405f89f280c30c7c02a800f000200b43cb85f906a643740308ef52a0211bc08290db21ae14042b985950b3616fcad686451345018618f8055001e000c000802d21ba1e5c02c86c30212081c1a9893105220184216876921aa01741f787970c1200c421f90d901da022c03d824f025a41dc99d9423017b0aac54d408b92620a440268803100e1fcc47580852e3202dc045923c80c317e437c853511f2193c91e88af25220254ac7856b0b8a436a02cc00304d20184000802d00b21e5c00786c300aa0c7c0904061800200b402c800f00aa0c7c03082b110a621d43cb80a707a9018608380610002003c1d483ab017a437a083c001005a0164030800f0006183c99092af0a02179c13496c121e1016602c802d001e015408381170562215c444887e822f003c01686c30002015418f8121079621c2083c10723b101b6000800f07520eac05e90e080c3003c01686c30002015400180310212081c1a9831f00c22cbc08b8135036604dc8ec806d05c204e487088130fea050c8d983ef00ba185ca8189bf106a11fc2289245237d050e02a80010366000c018831f001e00b4278836112261d12036c117063e01540cb800f00060004016806106a62cbc09b813502120d4424089ad028646cc070854100da3cd20a1c31f165e04d409b8481135a022428391d91b4a368c0d980310212081c1f7805d146a1ffc3fb87fb0a6e215c447875d00da21e415895030266472424a8157075a120c0b8952c8113266c04489a7237d01b628089ad090216f421391b323b206cc018831f089e050c036856902d6167409993311026134c3fa8b00828716f43b38776826f04d40d981090a1222a209ac6c30062042479885091152100c09081b111021e546078664822f0004016879706a60184597800f00aa0d4418f8107022e06cc15c810507ae11bc37e934f0cd6437c4d391bc822f1e5c36181211e5d03862a081d4811b23a4b8c4061805a000402a80030062003c0cb8351063e4c8428080590bf21e5c0bb96c10dea13f202cc0032d8209a490e402d80020154007810906a60c7c016805900c20234b609220811b3d6c0d991dd165e14ec45485010a0a488490d85730b2a) (ReplayFast.packedGroup 6 0x756b94810b2a6906fe1e481bf0882349a0dfd721087e0f220d8c5a70b4a5c9a0d2c04d14210546a68930e827718143af864c821f043c99241359cea39b423a8dea824f52b427b40d1808a00a43f580d115220bc49b98bc081a30c7ca8c8149003204ec022802927e60344b8e81271ad21cd42f68aee824f04ac0f4812700f20e44702412795ba2b54a2c8af881a3546409d812b063e052400c8743070a0e7c068807915ba2b5412d824f078a0bd41a1885b2c610346095831f1c26015412e8dfd1c2603ac70480d10d4e3852068c9131c16185c2fa802f0076089c6f185d1024d00a60d28045157604d462584b7026a312c01480451576034459d81ef0aae31242da88d1104201e49dc41358ac600a207ed5e700a903462b38029826a00a40f38b3a805304d40148c4b03fa501a014d68d008a2aec06888d1104201e401440d1989e15446258045157612dcae840298aa2312c0688135189e011455d948b186a351c5ce8029185503460b581350fde069462780451576129c2a88c4b290233d42588151186a310439f868d082a03f46ed86d9023e0e0c06893ec834b0e1457d8135989a01141788aba820318d402a4045834a02040a48045020201540408a4d034a04d457783a706de313ca118c4d0c7a30acabd94190e3904060408019008a04d4a118c4d03f210fc0808ad101aa245462084ab049504d60d281b1026a278421f8590836301145268c4f284618f46264135834a0114615808102762934627839528463134a0c871d18a21ba4b5489a5128a1334625404583f206940698045146e04d2022c0810dde011402580fa826b069400b81b1154a2ecc0fc80d301f64a7c04083a7026a135c3f684cd084e5b720d8c1b10102029c3a741b183f22a9494f84cd283207e494f84a701a603ec05094230e3a21940d781b127e616747fb84a90cda329c6738bc5078a4f9a0d8c71d10ca029c60b41af98da551c67441a5835e05d40d241af810204ec14281f9036206bc96a8c4a83630a14a0c8c51284619b462641af83e20e5ca118c4d0c7a0b8c62080d50c52129c46141a5850a313a0bec237162905dea0995b1093a260c0314171849a38ea0b6c34f2aa9058e17986df02c3048c046415f83da23ec953879c82b7004caa24159864a0c9c432414383d2584a09cc7050e26131a09bc727124904d60fc8c87289904ce0ac82be81e308f402a4089acbe384a02ac055003202245bf40af93422f62044c19700ab022402a8477079d0156044901100aa04cc078826704a202bcaf18de70a120134aab891681e304cc04480550a0240447208df7049a0134af180012aae245c07885091c2504ce04480550a02404413292f104d2093caf1804d0002555c48b80f10a123de2044d01101120994134824f2bc603ac8504089a022022413382512bc603ac71b4089a0223a3c72092e9049a0004af14055a02204cc3088089015e39046fb8e13049a4afcaf183cf122e00043a9805515d6393a057d0110412099c12895e31bce37fc00096ff02c6015405880ae811304cc0539011026a099c12895e31bce0004026875307820f3caab8e2f0ba61a9c23589170cae5c6471c8a6b0f2e022404a958f1c7904d609990111c8237dc126804d2bc60f3caab80010492245c3a983c1012a29ac3cb833f1c9e174c64882cd252230cc2c78c2a8267404413292f104d2093caf1804d2126000485e82272aae1d4c2e985d5122e41e42f3907f08e242c4124929d2522124ca8f88a12b060c6a097c6cf124504b60c88514822f044c02583470d79041e287891a81e70004319822681e3243c0408148811b02341ae40ed80024ea2068c68d28da26c2030c0611f7203c4243806108763ee2030c0ed1f82018412e8f6480c303cc703810700ce03440308fa501da099c7e041079ee203b41288fc081e709dc076c29d1f85034604080d10032381a068c0d101e603b47e040f3949a2a94703860928464cec1278f7081e310e47e040ed84d22a9470340eb80024ba2068c25b1ec902f61ef88de80ff076c03f804d017a082426f81e303c222d40008763259e4b9a03fc001009a4cb405e80d101e2035407981e1044e4ba42e885d316de01fc223841f097a033e8e280c98daa482a03fc1db037e034406a9423088e056c20f85410a9e01fc11140bd83b60f840008209009a137c08980f101e6033c0ed96ff044e17440df80af8102293496583a70f86057a046c00106b5022e0438a34811323b447888e90be61b0411086390de101ee10584d10d1e0cdc4cb407182e60ce2036c001029d0186023827280b70004aab80150a710156525808125e500b60cb8e91001609a48ec400f8a461a12005c00125d2003c8ea800f00024ba48bc89e1273a0154005932d002a182402d8003005a444419294231e623a440748a8e80b7003c00092e922f22784798939d1d220154005814f05224cb401780110dd647744ca80e9049e428cb85951106c2444443c84f110ae26b44068089015d003e000939d001e27846fc805500161bac741805b1d6e290c284806100da01c454780eb05ca0bc47528b9917521abc3588cf280e3508c0698ba905ce2e62036c06d24f62a3a036c2e505e22e649268ba880c301540058001265a00bc008939d2e1654441b084f11cc5016e000800f273a015400586090ec2016c74180610a46))))) (q (q (q (ReplayFast.packedGroup 6 0x6a409380e108ee36cc6e88d7d030a22c444781b101ed022e0128365031a06a4070812700760fb42d385a50b4249140e381d1145611dc220843f1b6637446be8d6f1bba348c086808a83a316f40c641c7884e06320d4c18d01c200942d285a124660d3ca9d81ef03520d94aaa8013038e123c25f84c329062bf40548bc8838f15ec22f924527fd06a6012818d246654ec0f7816d00260d3c0d486d109f6147c0fd87bd0b4e071c0e887b30b42155c2ac855119962d74126957f18cd07ee01292330da20634a9d81ef069e05b400981a909f61cfc08984910aae15f43f3871c837f049c07084771bb106a62d185a50b422d440d4848f097e06fa0f7c52b004906fea418cee835300942d385a30b4a16842318cc7197e154c5fb418d81c2049c23b83ea831302a4582412781c2049c13b8189031a35242a885a70b4206fc0d48bbc837f00ac26080250b4616840d48bd117a63694111866d1b3e124422b857917ae1e8c3d4836d1b121834a7c8d5b06762e9a0d4c1b31b11063613b80e10b4a16840c68bc913f6130c0548afc831b169c2d284cd097e2eec0548ae6831310cc13b4183a722100429393210872060614083f6824f009409385330811049e0c081270306110c68a4183824e009412d92bf1ab5060609381811b42060c6ad8261031a35fa0c1c02506ae334a0c0c221024f14cc0124107a94206c469040e1804a038469481070a6634d2083c0e11a5200940c08d0d020e0644698825f257e34aa083c3f5024e00941fa8d3f084e34dc0c08d0d0362224c45985bd01c234a429581071a7a060c2b49483246634bc0c2c6c9021a13a20c1c0250ec609ac698418188820fd2070cd3f01c2148c01240e19a7e0fd407084331a69038607085051a7a041e1fa85bd004a1b3c6a1846b1a7226142b994bd0046164c072c5430f46018a070c3f501c234d40728d0d020e34dc2218d41023307f4acd40e581ca34dc083c42707e903960708d3507ea06c43fa88812b36049a070c43307e9009607084330049023e05b81810312207a012c0251b3e023c08c80e5004a03840d481bf03de376469f890f1ac6041c41b87f5036203e2083d2731b1d023e0128183011e0394083890f1ac6012c0df8dd908d636ecaf582911b1e0cf47394107804a060c08c81bf020e354a0c1c0251b3d05462138d948233009410280e081ef110469140e5804a03dc0128d9f010206a40df80e50a0607bc69f8dcd0096452a072c03501c206fc2138daf036249bc0724107820e03e4070407784d201da083c1b124de21fa07cc4271b5d03de070808f01ee347a047c1a91a7d021604a80930429009608c8107004a010c0268d1504b6356a03bc43f1b41009608c80e1020e04446a48da5037e168c012850f1b3a171445788f91b4d009607085bd0b2a16743bf878d0232041c0df8da50bf2169c2d181511b3219540c1808500360094047845500ee223447480f901760a4433a869d2b5a291207cc5a50b4203e448480b10a8a029c60c418381c216f42ce8737020d054608c80e1020e04446a485bd037e169c2d08095147602dc6ce84c30a0e32ea08cc10701c2044408380e1088203840df815111b604642138182823306fc0a888db01c216f40c281190c2a354208cc50910fe04641008880830b06fc0a881fb0a120612100c7f5036234720fdcd5708d635320c2c0e1037e080421f82491bb9060e07085bd037e352c6d68db30a1204642358da882a300d401f8d0e820f06a469a81071a5206a401f81bf0a1203842138d370402049e21f8d408233168c2d0850f0ae6337a083c1a91a86041c69581271a7a04642358d38824f01040d48d43037e140c6e988ad0309041e0d481071a7a06a469981bf0a06374c45788f91166221c0d48d430bf21e5cb3f831f06660c9c6988d2f0dd6044c6a088f70e123432083c1a90232041c69c4119835234cc28d80e10b4616842b989a716aa37843308d2d077634bc36983ab0b8632aa083c1a908d6350a070c1a9037e0fd41fd80e1020e0f3409384090a1201a40258118824f06fc0d483f507f6038408383cd0a02489cb6f82788233060cb6941078a0609cc20440e187f60fac0df80e10812041c1e68dd3115e23e408c852f050e01a208ccdd3115e23e4360932107ee180410b410787f606a41fa80e10812013c2d385a30b4a16840298517125e17640838cbb19be335c27a8964820f038420483fb03520fd428b85a70b4a041c2a88cb8820f145c9308551024e4c3c0a88577023207ec2d740e187f606fc1f581a907ea0a741fb829f079a038423583e5293a178ca68810681c311ac1f285732556038417e429f8082374c0c2833d042d0a761fd81a907ea0fac0df829d080200d414f88db07990a7e026846b07ca02542b980b725560354946429d83520fd414bc3eb08d60f9413acaa504e90a1e932821684f30fdc30383ff087609e2140c26307fd09e61318400835306a41f5847704ef10241fd8273887210ecb6083ff0802098c1fb424d8b4e16844fd84eb1975088e23784771b3106a60d48433087e1104110d7231b4106a61118427044206fc236803b08ee36fc6d982010a0206a46ec4223887e11dc6ee4221837e00ec46d84771ba108566b68d111b31082629286d30dae15d498f420788823452102c4411a3d080607281fda4de52820f7c5091aa5) (ReplayFast.packedGroup 6 0x510c4bb92d5183e12cc3ee805f282e0e6409584c481a3041ca9f40a9814e301c55395c50d26129c05482db04da4b540b580a7183e28a43ee924b282e309c0958bf501830e64b8e40a9894e2a9c05380c10152307c3ee95bd18c65672054c4a7014e2abc0f580a901de203c41093b90aa2306a047c0a7284657f40539423180e07e42d880d10142023c253862901aa0dea047c0a72846057c04740d1814e508c0688beb01022cc40228c250fba07a4603819d07b600640fc80fb0206030406a84a7036a30342dd805f1836233444f848d080e520c21f805519fe1c945fa85ad025615fc04440d1814e508c60381f90d264eac069826d0aaa023ea0c8c2680bf029c5ff826f184901163f59519003201140d480550416017c0478693212228fc48980d11e720e8c1f381d703b607e4ae2903f1402199c3f2818d098e18cc0d6418d80aa244c3498731077206b2068c7eb03960bda047d09101a217440d486e30fd6017ca8c8019259606f42ab818d0592023c044855f101506360d4805500be4db42af81b1037d034602f81a900aa011451f8241047a282c34c82cb2a321b8c3f5872d003a4b2ca5282c925d206c42af84c90db2218c068405f808a1a343f581a900bd03c60ca8c00808b1fac96587eb038e0e7c07883a3008a54642af87690319074605395c8831b0064a0a818c81e3192c2f0937301e1071e022951900321fac81c92d91e72192c0e384d31395071e3258716808b1fac0e58044831f1b0c0c74045808a06a63f595a2831f0cb494a4045a5d2546400c8055031e06a416581b10e6a0bdc2af8557029206fc2e885d5048200749878469008a03420dfc0550e6a0bdca8c814905964ba400c83c1044e49f4008801504821774987846901a3034450b41b18c1a2eac11393f3002217b46b482410abe1d8cb8e8a08835342449b6418f8fd6178435a9373047e18ac0088cb30e69063640580898f3602220c4c7a10f461ea20c2c4c114a5054e1cb872b19ea054c11694f683074e2430287e3144106062b0801882db00ac26887d0811f012c047968082a311c4830403380665b420a5c6db0d01049e35d823e82470de43178241003a209208cc02b09a1005e165801709b102f612387aa800b001405e4113800a5182088c0051945041e002880081f3001446e40f78e0a1c4c2b640e5a09a1d5419d854c81af40fc06b408b94e207c4045858a8147277c00f408b8e560e3c0a987dd104221844839481145a0daa034c0a700770dec21584b880630dbc4ba40258c0a238a002c025085a0094002843f0749009600280311b6203940128d5c80630394012842703010096002802500620544204402581ca001401280a301ee03e4291803b074a01a404583cd0d9e1504a5e83e508d60faa01dc0250a46001401d84271a96022c6d68a3b1b5211ac6d940f9800a03e41fd40f7a57e0092051c0050145039600280e51a2e109c20040e5800a10bc22083a481c30134aab40a39b62109c1ff408b8a0a5cac47b4077ada602049e94005800a01dc04584411a3a09a421f8dce80ef00c4070808b014601dc68a40e181161104045843f01c2009469080e51b0a04bc12d8d6481cb099469040e18146038407280250a26022c01d82631ac628ec6af846b1acd0396012812f014603840128513011600ec1358d83147636042358d8681c30094289808b0076347c51d8d1908d6348a051c441011700c4002803b08120f3404585d307d611ac1f2949d07f5022e018840901160a5c01d408b804a00141e685130d9e00c420484070076111c3af949107d611ac1f2809507f615cc07294bc810b149c5244005800a00c601284330305001600280250062352429580a2806300c4b9488b1111e00140704031800a102401285a10a02028c045810b1b3e16f46c480f71aea1b4408380850882038468a8897112600c441e88b309d217240888d5b29be0d346bf8173168504460898218810b001428080a301160094204803b1b3e362407b8d750da2041c2de810b0b4e169404081111ab6044c08c803d043220dc3fa888d115e021427496af0b96345402e8412823317f46d241139b120ad46d24111804a1b442d285a10c1a0d3438f855b18e5041e012833b0662356ca6f8d7e81ef00140c288b1111e038607084088147001420484d5080e00ec08880a3030a22c444780e18362081a051c123004a168c2d285a11aea48cc089953b2906028c5a8856519dd028e01d80250116012c0a5834f0a6635d2045c03b004a554c6a44005800a1414280808b01c20612045c0a304d200ec012808b009603dc088816d07f103de0128dd51af21814386408b811601a2051c10701ee00ec0218025031e110405183f8820f00ec2008d0f0222347a07bc44100d1028e1a794c6800b001444087f5014500162d185a501c2138c27080050b92100a070c8b1111e028ea5080a30362041c21f84008147110422283fe8077063401d85bd037d022e21f8d548077168c2d0803b17a2169c663818d01c2130c0c4403b81c200ec09384770116355c0d98d92807706342d385a1177a00ec2618a948077038409385a108ee169c5de899f0b4a2f240df808b031a00ec1fe83ed014603dc20a85731aae37446d985c703aa046402e8ddd0886348a045c08b01ef049c070846d08ee36fa045c1bf004a0634045848f06ca)) (q (ReplayFast.packedGroup 6 0xb0402f413d859206fc4734059800207dc164402583ce10fc005805f05822da4164805900560e9c3f783e711ce075cad081cb08a5002e02c8001013618244f08013087e017c32581e70c8e0b141d387ef07ce239c0eb86892b42046418894c08007017c01587e30c860aac00582c100061a3c13f8024817b083c34b400380be002c164942329a20b045b4802b017a0aac324843f0dee15c4ad080031f25002e015805f0b560aac32187e30f1a0a4434e800100164e7404d80eb13c2004401782c503061abc2608201004a1ea492285010c9e06e409e8885049e122a0c1c09b0026000401587610dee50a40c195a10da23e4a126cdfd0a1238b2123c75f0e3204ea11fc6c3064e1e5c4c040f3800203cc0088ad68077129c01d423d871e050a11ad44510ce16da117c2c300bd088e8308e732389072e18889cd0395088602b8446843f09a412e8e2a842f37d450e8eae842b51fc107d3410b6d082e105886500c20c9c7cf420b8416441419f899884170c943e441fd871e27ba0a5c5190295048e3e181228193299406441c78ba207f2020c789038d00ce0208032840f182499d420594c23ce2101c605117d053e000814e84031ac41e941fd8bba105a0fdc04b091107de0408a0483df065c4e241e5a07e0a34a23406d80da5c72042c4330109075654a8bd305d22e7a0e8c05100be012c16441cb8c86263a0e3c283077900e60e3804100723ca20e3ca2f209104961968124837f1f14b36410f827a09a408741b5ad0a19b44e841b1abce18ac251412d80a204b20d6c4392c310686319933a8337182418f8226832b06442958355029104b6000812c831b2a94993416f8e3a59d4432414f846a0b7a09bc33306622192045c1e1071222d40454017802e0b6a093c2491ff5041e18f83a681ff0104527403d807e00f4ad940f1ac8e052403040d58592017a024c4750091034e0938054810b015c21d810280af10ec02b92d901e20214b6080a2810b10e421986b701e25cc406a843301e2015c02780850872108c3c1860f127a0f041ad820f0e2e034a078c057009e10cc55880f101620baa078c04f03f2252206ac05708723ce202bd2d500ae14842ce941901a9015e21980f1009e035421c842315a203fcb6d85d100ae015207fc5850b061f2c04a8307106103c621992d52a820354075843908460bf49558a5d01e103be124921c81ab03ac05140d39fd245649018ea124121b3490640b986be023407f8371063902a619d833d10c9028e0278186804300845af84ad1509025ea36809681370004996408f92a20bfa045c30d011901b600082c880d301a4036808b1c0901a6034843f1f5901b60368069811e3e9c2538068811f11c47da406d88823eb2034cfb51f5a01a423a8fb11d7a523c43285210dbe4c8491386071f663e94121835f0f2e31bc21982551f5a1a94636406980d214040368fa708e23eb42208e05087e022e1348fb280db219430592271d7a11d404540698dbe01b4034408b88663eb2036c50126423d8c21c843b1f66098c70240698a023e9c101889b08ee11ac2388ebd1f5628ec7d6405f808a017c34e80692b8a0b2c55392d5014e0bc4556808f0c7a0bc4053806d15420e34045816f2616242c55988d5014501b605389430fb603040bc8ab3154656a400f819d13be12641b4847d119a1b8437286a30d5201b4088408f814e017c1788069153e023c538869d154e0e4c96a8aad0c7a007c4c4856103a1023e02f869d00d22a9c1c992d5014e0bc4556863d0fb61a4c0b581f101162a840478ab30fce007c095952f15521cfc3d489830f022aacab48aa2811f01a496a80a700be0bc4556869d154e0e4c31e86e9096a2512034c1f900d20f82036c137249501a6040801903f24b5402f869d0d26029c1c283e728321f0c03482852756034c4e48b6124fa0e9ca26822f0136129c3e380a106ea079400f819b00da30845f9863d01224ddc041406d814e01b45998b3516520f4410f956280db01b44fc82ed185101b631e95d1128a233c51986df254a02445fc87972ac501a6034822b0102017cae19419070a4b5405382e717d22fb45f7863d05162f841cc872517be01b437484a7128901b602f82e72bce020400c81f90d26029c5688307122a2f8c257961880d3020402f801903f24b5434980a705ce01545f4806d08622f8c25780b880bf011405380a9184a4b540348bff00be2dfcb8e8c2701aa007a02fc045014e02a4612806917fe0e3496a805f184e007c04780d5814e307c0f687dd03422cc2047c0a725aa307c1d0969b17e9017e02f8069008a3e4c9fb83a7069230c2034d2d5008a029c02f80a9184a05e45fa839301aa053c077839d011e006421f8069049503be02f817901aa053c02280a7015230945fa839316fe5c7400c8c27003e0f444e040d5808a029c02f80a9184a05e45fa839325aa01540478b7f2e3a0064613801f07a226d2047c0a702f22fd460f836f1f26309cb4d801e80bf029c00f808f0176017c054c7ef0d261c6c35a405f811e029cae28c0700be2cc40fb92d5183e26ec25980a9014e2abc1c283e927fa1f9c61340a983ee029c55781eb008a2a9c60f84b30fba16ec4688861120e02a41f487e7137a309a054c045154e029c1d0839d098a2ffc0b7825106cd017e053808f155e011455395c502d60e5c03c80190152) (q (ReplayFast.packedGroup 6 0x398a006c269006a488c093913b0f4a003205fc24904d21a9c05f814b08d639ec0ac8e5881f726bc0a387850af6092412e826912c5033602f81f9154a03ec488843f00aa49f44c985db16de10cc1648211021d01bea0c8285293205d40dc806f0fbe2a94253808117660aa400084c3019a18dc0da88d311ea06ec33682e718bd06ee10f86ac836b1f7c04094230d8e0e1c0f88b22819b0b9c31e80cd167e2c4c59c866d1315033631e826f036a30ea037c17509860aa45d98001037201bc2538081284603345908b83167a2d7c5a488fb045a06ea066c1b9094e508c0e380cd18b5071e0dc806f08662a942539423038e327c5d78c8b11f60c0c4668449109a0b0413682d10456091412789631631071e0dc806f094e508c137822d1a162f6466788fb0377233442682c104da0b420dcc06f099a0204a1181f90f760a145d9800107320b04261826d03722dec6828c5719323324116884f291106e65d98001050a133455281b90cda10fc0a341b985ce3162037c1f9154a01bc0dc828503f233fc11d41b9887e01520d8c5f706ae2cba0a3c21f180104560a3811514a215a20d7c0eb035b015c164418b805e062c21d80eb087206960d2826504ce3a8a0d2ce6d04d2456a0c5c02f035a00bc21e8197138d05c64ed826502e105dea0087a8805f00bc21691c7005e10bc1348e88817f31845d48c7d02be31da017c02f017e471c134826704ba040474491490736412205fd1c9005e05dc02f80bf0006472c0228757031624dc8b887970f7e5c740368c3100025bb20c5c0bf008a1dac0bb802f13d6000c8e586e90f7e5c7461881b10d6502fe57d802f032e3a2405f930d049e426a05fcafb0ed2021e1cc802480bb0ea41ea402f835e00bc0cb8e88805f00bc13491c6805f46b402e81a5035e00041f78177265a27843758003002200bc7948fcb239603a40d8894b049e426c079970b221a062c08488570ffe021c05f90d88363000c8e586eb1f960cfc8b841afa29207bc1328e88834b41240d28259229106960cb8e8904b641220c5c36106de21e4886417782ee4124040801904b63a220bbcaa502062ecc0b0c07f2519055e001835e82ab3c4423a91648297132c0ac8999067e3e520a1c033043104ee09d814310ca0cf46fe414386760cfc716413b80c206ec1a08e1e81b304a411240cf81be10a2064c7dd217e1d2a01ec03d1ecd031614c89e88007000c0dc80c48007031429192d500061672062c439087e11e406280bb052210e421f80cf0c0a036423c80c50ebe273c96a802b088a10b436f8635267604ec3ab876b048e4ddc2808561063e0324a368829038e4a440f081db03c62d442c281a50eda1f041f483850446519c4fb86030d2e242c48288d511e62c2c63c879903aa19b44f640d9818a111421c843f08f211344738185294a4c045d1896e819f00ac06785ab0f55033e96a80c5087210fc3af86050fce04ec31080d908f2188c067898310f9032638b929d019d0316a118445085a10e421f875f0c0a4cec310875703722d3c5d98479253a032406281f90c5201fc95c40d98fce00ac216843f02761c5c0e380d902ed044e28c8a3a82234914068c4d303cd016621f80d10f5a1914ad68c310c12174c31382c905822da422294b502220d64046805900ee4f4c9638ad12a961dfc2c78589056e254a088c609059256b437b844516d2034432286070222506496a898327a62cb404882a7018a096c0bf4111a8325292068cc312b3e5c72063d36303161eda062ce9706262632001c00315f5030e022807d818601f463681e915ea33a41c980c516ce0804144807904e22c2467140c580be33a403e8c6d17824fdc67580c527e607dc65285b91342338ca168c8e818b07a457a82e50051030e06193f700fa31b40228ce90726030c3f38bc119c2067c0f48af503d62d9c14481b100f20e9c02f80f1078a32943c08c3127e6298c5fb814b00520f7c062811302aa336462a94830d361ea2061cce100fa31b45e08ceb07a2030c67187d9018e07dc3ba95190511031e5e08ceb00fa31b40d781f717a9030e03e85630aca080203ec0c7022233640ab804519d20e3439583dd02c233ac3ea831f03d22bd45e081eb148201f45b38079192e549c06193b90c2e18ec652881d10ba22ec46094450a7a0bccaa4849b0ede338407c865924f101f62b2811119b2011467480c7071a058467587d503d22bd45e081eb19c6034410a8b67046a26f436f82f30742329403e8a02822304445cd8b6682231544068c1e915ea01e40b580c702c233ac0228ce91782338c0a186df03f9031e0b08ceb008a33a45e081e915ea29046478b9b16ce0e640bc8ca5079606743b980c319b2498c17983b110de235415f92d919c5030e0ce83db072e01e43ea81eb0e5205549dc952716c65814068881d0c7218ec37080c3018e21a408886770cb64fba0b0d30b008a2d9c0608c8f03ee33a41378160840306bc38e8149051221920fbc1e915ea12dc0b0d2d519c5050e5b38ce903d22bd467189bd057e329446881791042323c6ac838f02860bcc0b041e9a9322f040408b6725aa338ca0c8ceb05f231b43718bb319d20e640008133191d06c60a4828900d103f607e822082df1e340b7406b847601ac0d841e78e2e033a0e5c60d069a1aaa099c7d503d204ca0dcc5230c0a0edc49082468307) (ReplayFast.packedGroup 6 0x2ea40578bb6818b40fc03f402b80560312006c00d03fd061e0068186822300340884139805604e2051c00d014502ae00680aa81ef00ac07b4021801a0082122c02b12b508fe015845a8477003421a4235801a243a101c02b040508be0068a44845300ac5b54227801a127a112c00d12ad088e0068978844300ac348421f801a0a9a10cc00d08350856015878a841f00ac4c8413f805604fa0f9c00d03e508260158a148403003425d41fd801a285a0fdc00d0e2d07e6006893683ef00343df41eb801a27aa0f4c02b06d9079e006829483c3003427640b5801a02d20eec02b081507560159150839b0034a5241c7805613ca0e2c00d29a102de00680b68177003405d41bb801a29f20dcc00d150906d60068ab8832f0034564418f801a2b1a0c6c00d15a505fe0068acc82eb003453a4173801a2a7a0b8c00d14e105860068ade82ab003453c4151801a2a320a5c00d156d04be0068ab4825b003455f4127801a29ea092c00d1511045e0068afe821f0034583410d801a2b3a085c00d1579040e0068a7281fb003454740fb801a2a0a07ac00d14fd03b60068a7681cf003454340d3801a2a5a068c00d14dd03360068ada817f003456c40b3801a2b02058c00d152501fe00684d280930034565402d801a2a0200bc0d1001b003455281f9278e00b400b800d154a4a840fc8bb3251a078403f8785122a256200bcbb3005a02c400b941925aa16742cc800d154a4a84a11850f0abe1d5c33794b5058207e496a80488163003455292a101fa00b2024c049154a00345588ad1014e16bc1bd40ad807e09ac04c40a182aa456204cc0a11cf210cc04c40a1814237b423b8e8280a301441a59554814302b401f80a11d0602c473d809908d610cc73c40b1809a0264006972e815b10fc04c40a58006023204cc0991cf239f42388e8281333a0c73e80570131028612e8e1e813311d46f6407b8e7e260c0d1407180f6000c038407b855601c63f1937300cf508ca528065ade2034a029c54712650126032805e807f46940249177007e11dc0338f20807f01ec01f88d7208100fe01f91a715e601c201fc0a100c201c404c8f21234a00fc8cd91a100a611bc8c640a18f0601c204cc05700e346948ca847122ed00fe0388e81087645dc04c803f08ee469204cc0711d0201ee8ca843b00f645da038c507021601248bb809900e2450a04cd1a522ee049488280f3148d01268d28057009210cc8ca407b88e24692033c00d234a092404a96af016e3a040269494807f3c848d2800d009a029201ac33f22d5005e026809a80230c7c38e4007800e3b7412c825b0021001e0038f4504ce09a4008cf0f032e37ca003c0071dd6005c30480ed049e37ca003c18b002e1bac76380031e92142404d8011000e03ccb858f0506c21b0c19694d6802f182401a80a10c4e02cc9ce8d09031a4ef403380e7013209ec0a78016806b3c3c2228df3007e4d241a580350a02062c0018f4307fa071430481a9040e0aac03d82090b7e167201ac0031e92062c2228df3006a4d2478e834b1e0a54dc0c5823f1e8d028678784451be600fe1298eea800f062c1fe803f000e149423c4007816202b400080a10e8605ac01f819503160ff409681c5074e0d847a48f470d2a3c1478e8327000d02b605680b1007e01440b5818b07fa4afc8a581c4815b02847878395071e00fc058818b257e3d24056934906963c747828f47000f001c11f403f9d8e00fc0c583fd08f100fe058867b1be605cc78780bf007e3c14079824f1dd500fe0c58f490a1202843a1816b1be605cc78780b100020e9c1b0803f061e21e205fc0b10cf637cc0b98f0f000202843a1818b0a461834aac812f2b1201947a08f1d1e0a1414192874c81633b7433d80b100062c0a058cf491dba062c1fe8f1d2bd20cf473984791e6a07144d3822e814319ec06a818b1be600d41fe80b11e9202cc7a380a11e8a02fc763812d1e8207143608a3d0f2e3c7205fc18b031e3c1412b80f31dd50286059800101623d2437587691d8e02844fc40b39be6099478740b1800637cc1348f4481430cfc78e40858ee61e7a040d71d259e0b140ed82c105b60134aab95ac80ef01dc0ac8587029501de21b806080df091403b8197049e01ba03bd02d00d101be1268e2080cb0034552802d00ca01dc0378e2480ef0204016800d00ca02c4059829100ee021428e802e810b0194552800d010208441898ea1134e0b0203bcaa5001a3a9c02b802f1d4220cc03b8e0c81032a940068065005a0a4474f80850102015c0174081801a3a9c10880810a0620cc7398e0d063e5a2419540858422003455280032c3101be05880b3001a4a3403f82ea80cb2ecc0379423001a0214017802d154a096c05096191ed205fc8328065000605449489067293a15ac43f905f110222bc2e240a1954a00340b0406f801a02140178035005a02c40598aa5010201bc568826904b6028415e92f3257e26a404d85010ff10286006802f284658640bf906500ca000c2fd815125222dbc03b856b022e417c07a81dd20460434273840280df508c552800d139606940b8860903524cea016caa502060036526843f00de10cc2668aa5094e0204a11805509862ecc1d3836f06ea033449c81fb00be0a44a0c80b3014203ec3a982272aae07342e9929d017e00b4a24800d1c2a394475b8e9b0452)))) (q (q (ReplayFast.packedGroup 6 0x5640f38998818b043c06d8235008a4b5497489e1003211a4156800d057a002c96a80c4821f002c15e80011619036e5cd800b057a0f042e885d505b2006c9b0815d0f8a036a07fcb7f01fd037610880dc820b3a2c12d8668806320444ce80c92e0d003608a800d021e00c40824115830a045400680d4822b2bec0009245022a2572018c4390061045600682c480cf0c7c0b4400d80ce10fc57d800d00cd044e41283991045019e14987ef00cd044637681591331043e149800a8217012c11a818680e301c47be4101812a02da07fc1bd07c61f0c08a40f18b7a1fa2069c0f11cda034c2198e6881e3034c73484a700ae04d2077d03f0015034e73a80ef01a602d42358e6a81df0ff44d940d387fa26cc1fe80d3009a11ac735809505d5034e05389b300d2034c73840dd80063ce2069ce1d1cd2034c4198e7681a73874734846b08e239ac73681131cde14145b2809880f7351c03d839912fe034c2a7801901ba111c20a81fb034903761fe9321031607ec20a80dd13fe1cca069c54f12fe155c31386fb01a616743f3877681a725fc2ab82070c4e1bec1cc926300f61d0470c83052b9a11e203dc0f10732110421984270a9e10fc0d18d4700fe01ec07f80d30b3a03bc10d88cb08b202da07fc59d0176232a078c54f08661cfc22086350732498c1828d4700fe155c20a807b08f6034c2ce8b4b01e202ec0e6804d140e088426e82fb08b208ba078c21704d6286a069c59d0e6501ee3f383990a9e10544d580f700f5033e00c8098807700ec0c2837a819302fc3f0855f0ac626aa05fc763037902e605689b4810b0f2c04240b38a0205ba04ec699019d01663028058810f1f34091407d83b202e2035c16b01e1019611887a8807b12d4b07403188661ada014c0b7009a0b0200dd3f305b25534586400b805200c400585490d12017ca0381d70fde011401e8b172de20154032836f003500f60058031005200f402f800105922da41608bfd0fde15246a3868b037e56841a483090616281c0b64029801600c4014804503d64b5403582e705ca015408781b9045601f41cc80bf2b3209a40a9407d80d6011401482e725aa0b94087800b0032010402a81eb00620e140fc83a706de034cb4d83c503ee3e4c0b0406b973607e49fb81f700620e74005802905ce0b9402a80d3195e4db41e88192801700c401480450006002c0f5808703f201ac9fb839d03ee4c3437482e705ca034c05f83d1045a425a035c045010e00c400581f925aa07ac31a838500520b9c172810f01a606e40f989890fba04ac03e952f00d5021e00592d5008a1d5c0f58031000600a402f800107322e6c1608b69051e30c40fb82e705ca043c06981b9026602fa005c031008a002c02f403d80be06bc018c02905ca00a4173803d0c6a011496a8afb16fe00c408781eb03e606e41cb953306421ca4061806b8a9e045a01ec045007a2bec0f5403d80621f5401482e725aa2bec5bf810f01a607cc00c81b9057e579402088d103f20f2c1be816102f202fa018cafb2e3a07da014c029008a017c018805515f6002e0358b170006002c16086430c9210fc09e88e712da00f2018c029008a00c4986806b810e2bea018c02900be5bc43f7940715f6152403281d700621a2400dc01b039a5302014d2d5005229540964029a5aa01140f5809d00520bc459e8079016608ec61c84a70962211c622806b020102ce04e802905e22cf403c804503d60e5c3ee80b303ee030452b81f9025624d2059c09d003200a41788b3d00f2026405981f902f230fc1e58a568167027401482f1167a01140f595e514ad00a602281eb0166027408180e1029607c41cb863d0fba054406481f72e3a0e640fc812b131254bc014854f0215038631e8847049e0a2a064c151013a040c0f8804503d60e5c059863d0fba0afcaf288d1119a07e4111837d10d21ed4394814b02160e640bc9263036a0bcc0ce83cb0761027602281eb16fe4fdc5cd8385073a07dc0fc86e9013a02cc0a8814b0c7a07b41e8872b007e03249bb86a9235102765cd81f927ee07dc5bf8385008a07acb4d8a5681270c5418b801d2a19022e16b84cf03c6022a038c1dd0395010604c8269007d009685a85091ee900363b4800d004900f600086890d1e04640e3830b01aa52d40c1400d800219240068003007a023447386890232060c185868f296900f600080d4801b000c21c803d15f61bac08d800d01a900f60c88afa8013002438a870b25aa1c3a019c0ff006600f2004c09d000202ec00482c0804f44ac902906521d64f8c8cb40098176002404e87150e0a1c4c049820d00821e843d1818903d2199c96a8595259e075c0134041812602ec004809d00064b5c3e094010efe4b54a0980930e261c1410680bb0e2a554c0388167022211840f24009813a1c54aa983490e0a1c4c001807126221e04004849b077a4c4c02081df0452541c09c820f2bce075420e85a90312005a04ec09d01c2013445181cd034d0386001809d01765b1c0e680e126020152070c1c5013a298c26d818906e6276204ec09d0176071429c87e727ee03820b3c2150f5103860708c5516d20b040df8176813b156444e80bb038a14e4038873f16b2059c11b80e10ab24b543f38d69259e02045b480a303b609fc16a82090312260c0888b1b104e027444c41ff80fe111a057cbaf17b6) (ReplayFast.packedGroup 6 0x1f7c06893ad119a03e4027855f01cd013e39480498a9e03d2010c021007500de47d88cf11e64a9446688690ee60f2c2dc8b1f1bbe4bbc0b1800e8043008408182e70229008601081250092055406892d5044e03ec08a85ef009a00dc46781bb001e4a9496d40498356507a01bc021024a1f9c1f1806d001219c2010c021006e03ec024958702a9012606881150cda0f2c0e04021822a0084336869901be04543eb80d1207e4f34136872302a900de08a84b501a223ec46788f3254a233443481f305964fcc0aa815f1086492c6ef8b1f2b22211402485b9006e042440c4049822a1f5c06880850426039c023c6e3001d00f633f81028077029c0b84007800e00ec17880c480770344003c1310a021d0c18f86ed0292219438e81ed01c6233c95288d125b622e428584d50b6200ec31e810d14c6001c494403b8dda07b41c980bc801f4b5400783852e3a00f2007c07900c601940cb806b008e013c3ef803b01fa00f4064804d27ee4b3cb8e89f9007201240ba81d704da4eb446888cd104221a4460800f031e1de49e283b50ade06cc11e8233011d003e0318065032e30c453193110e22003a01ec06b00a601940c6804f008e03f40f6818f0ee60f2c01e4079808e013c3ef803b00ca03f40358063032e024c0c6804d00924eb446688c110d201e44fc81ed27ee5c7401c8175070a09b400593f3031e1de42b783b501c218f4806808e8127011c03280fd00d6013c01d815f031e4fcc173812e80f30194031855f032d01d6395864080b7082402d817c80d7013c05382f102e5018e031804f05e203f2031c063008a27e2032c2f1009d018e031908700c6011c0f6804f0a021f9c4d586df0c7a02f2031c5010b3a013c03182f10319018e3a185010e3a013c01d86e7241a10fc31e921e80b31cac1c682ee809f04d402f8047009e02dc077800b27e6043c9fe811280a74fcc005404f808e03bcb8e80c927ee0e144fc80e502261f74ae888d111a620840b2804f00a64fac0bd81cf03662b92029c07901dd013e08993f701ca03244fc80ef008e01ac02780e9291a013402c404fa7ee033a023c0db05e205fa021c1ef01a500ee96a813480471404011403980860b12018c09307160402015c0e707160332014c2010185009e31e820a8047052c43280b3016e0464031401f802e0b12003c04f0006001ca478275088e1e8c05780070b1e02fc13a8095016a4b543d080d9031220440328547033215a2003c05f0f461e8402792d5015e163c0138007059200a401840078046116404f94f502b614e409682a5058a001c00f80ab136e00ec19440298252002a013c7a30f421c4c38280270176025401587f1265600a2015c7a3015e009c13a81cd012a523c02787a1088e17ac06c81390312115c02940278e0a1c4c3d180af0ae6163c2b592d5009e1e8405f802700724c841a68075025a03dc22b8189040604e43168447008e00aa03ad321005e001c1a68001063e00ec7f689b7240a44ac8ae85050e7a0e345e1403ba642025a01cc0bf0f461e8402792d5015e163c2b987130e0a009c164803910be007c01d89b7000e01d404bc477005d01d61fe818a807300e43624027a8ca0d5c24d8027058e491404b80398bd64caa013c3570a6601d442f803b000e00bc01c8003036211dc01340afa5aa02bc38a8594815f541c0a880af0589054605f815117ee14b429892d5009e02ec053801f0076001c0178477136d054696a81510e2216520a8d2d5009e1e843d185950e0608242f5823e81af541c06b40af812a00a2006c00d015d036600680d881870034061414b801a0a22035c00d00d500860068020827b00341034135801a087a099c00d043104b600681fa825700343b54123801a1d5a08dc00d2cdd04660069546822f003499d4115801a06e2089c00d1751043e0068c60821b00345a94101801a2e02077c00d021903960068b4481b7003463b40cb801a2d22062c00d164102de0068c7c8127003464e408b801a2f2a03fc00d1969018e0068d0a80b3003463a404f809e000c02a404f8f461e8435d804f0e2a04e42de800d144a01fa027c04f0312032c02c402980520b1202cc04f031201641bb971c80b3013c3d187a10d7602fc031899d00b201d416481cd0481016602787a1017e1e8c0c488110d762fdc03180592ada50cca0f805e80b301644f94063817e1e8c4ce818280b30de449f404f801a1244330858d00fd012e00681a080370dbc049401380360054025971d00261c543f395ad011a1e9c3c081128087005c16040138036012c00a80170fce010c00995ad012230c441140138086006c00980170096013406587e700c6013c29180e48087003400d8013002e4b54021804d01961f9c031821f00b2000c29195b10536279c1174059802e006c2b080c92e3a0e9c027808b0fce1e9c3bd95ad0eca0b0411b846100b207d2045c7e70f4e1df461880172dd901363bf858f25ad006e0c3801780ae005c15e801b078227842e8800b207e01342ae8080809b153c0c082ba8037003415e800b207e011400b804d046a006a040c00d00fd006e10e808b15ee0604b39855d03fd005e15e804d016e040400b801b009a002c65985e52b09005e006932125aa167407780168037003406d82bd046a002c0228019021e27841e085d527e6006c0408041018a030c0fe82f1078e)) (q (ReplayFast.packedGroup 6 0xa2005c00100120014001800b25aa024421f870700060e1421c804b00ba007c112400b801200142ae82c9087e10b400187070122004c025813b00a2093c099801c801300140168001001210fc12592d5007a01bc09640098006008408b80532b3d001600081ef00aa0024b8e800500162dfc0de83e107c6019c03281d90f862bbc038837f0dfe0232005c005001202e4005804300d209a401a400b826e02b2002c00907c207640318055008e5c7400292d915de013c2b4800d1226002c01f8020801b018c023800925b2001403d85688017018c02392d900aa2bbc2b4801707c61f0c1f081d91226152c0409486800b0024039800b00c6012403a80170abe003401882f100090036021800f04d245a2005c00900c62bba004c0330012002c01c804503de014c006810700aa01041b7802f00221f9c03c815904162664134833f1c05004600883c7004e0062006c04503de0e749fb81b7001a07bc02a804105e203cc1e3811100d500360068041078a0f4403f40198046030a005c00900a600cc022800b0032041c02a808906de5454042863d0105002e9fb81b700360242004c03d005600b4164801900820224005805714b600243c2400b807a0154489803b005a00ac16082d30032051c16492d500a600cc01088bd010e002c3cb80570ad226bc2a581210d7e01f200dc01b00a900ce02c92cf03b200e402680c927ee024c03080170066014c01b810700b6023c18c40598abe00cc04a80590dbe014c2a7855d0ac2024c030801703de0e1423c84a70082253c1e38a3103e6592404582f1016102562af856100c2005c0f78033020e01541b7820b008209a40ac8580812703ac030c561059200cc00c80130abe041c10280590f0900ce2808291007a00ac01682c90032051c03085f7135e00cc201888b10f6024c29187848127064c01088bd0f2e04741ea86bf0752071418e4061805a06b2007c433001d00262de8008801f02842908f0c80130024007400b80160184007408f81ae002a02dc05b0015008e18f802280370c7c00d407b80f6003a025c31f0095003618f800c811b0c7c6594085863e052a03ec07d001d02067b0800a80f30c7c4ce4075801e053c0054073961a002a037ca0b001501b616e800a80d70c7c0f04065863e32a2031cb9b001d0176a23800a80b30c7c9704051a8da002a027c21d001d007600e9014806f09fc005402f85aa002a012c31f0635007e00e806f1eb9002629180090b3900760008211009e007c00e81ef0422096c12e8025032a042c31f86dd078610e423b88a6803f017c00e8211001e007c052821100be003c00f801d03de051c164808d0012028c4d784712c3203c43c2402b8742003a012c02b0006096c12e801d03de070a00ec01d00ae084406a401d83de084400e800f004a00bc0ca800303260cec044402f803a003c000802b83de02a412d8098804b084401b801d000200aa00ec00b04220074b63805e803b009401780510ed204ac0f78347063e029c1a482110282050c41d8889290e0c74082801d13ae544458c4025805e002c028842d087e51b496a8349068e0c7c053836f004900be0f78051068e0c7c0538349042205040a1883910ee064c0a38059117a1e5c017805d290d00be10881ef00a20d241a38105005d01460f782111e7200040ab402f863e0142012c385004a04b40174025842239cc037812d0049018608f87212b0e521a02cc36f00a9014605381ef042239cc4d74037800600da027c04f000d00ae0f7800f005601a419d821112f9013e0f780dc80570cbc015403fa9b25244114403d8732003a01dc3a3001d00de0008006806300c41cb838d0195000602f8001003f042c1644001803e00dc0008b7e803f00dc00f80010091007e01d80370696000495f81d100be087400f800b04fa09fc0a7891307c603fc8a58969027e08e44e9403b806e000496c4037806e149401e855f0ac24d240f7803b001600fc49d81c8807f0e4c007403b8076034a01ec0370a4a14a411a81d1013607bc10b8269119500de01e92d9006e00fc024c2af001500fe01b8051032201144f283a6806f00dc01ec191135100de01b81d101fd00ee1349162806f4d2411a81ef03a2109c21180730c6211e479a8423084e4d8c0a68c3d092e031a016c001001d00ae19a8060800b00ac1cb800480430234007400784860d7c00740058076002c01092d50072541c00280d1044e045407d85ef119a230401693f3094205549ef8126800b00dc09292d501f6032400380e7007a00140aa805914c5001696a808101a2089c08a80fb0bde233446088d50fbe008401683db0ef24f0c224804f01f2001434f8103013a092201ec037024a032407392d501f6001c0688021005a00f401f800f00b205540e9804880b300dc09292d501f6001c2918c30807f00dc09292d501f6001c009806c807b00dc09280d114c605148d18155078a003a01bc11525aa03ec25a80d100421e3433680a70b32210c0b88dd702aa001c9f9803d00c5001e010802d0376001c0928771022a1f5c068819f0b6207cc2cb882d001e00dc0aa93f302f2040c07683df0cfe1b8c03a80e6806f001c0928021005a1dc4068811503e60f2c01b91a32d7a1a9407381a9007d001e068811525aa032407d80e7000e038c00788d1120e016406080ec80c700840168771022a) (q (ReplayFast.packedGroup 1 0x4f40244009800a11140028769000a000c21c800900161bac304819b023604f4091812b002a01b4029805d004a091408385590ac210fc98787b100ee) (ReplayFast.packedGroup 0 0x17c00280030002001400481a9000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34588 : (runProg 6 (evenMask 217) (s34588,get4 s34588 0) p34588).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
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
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6441 := (m.poolC false [24, 53] [30] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h24 h38 h46 h78 h88 h94 h96 h100 h102 h108 h118
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u20 Z970 20)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s34588 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3327,Z7173,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4440,(R Z7817 u118 118),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1730 38),Z5350,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u49 Z2550 49),Z6733,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u100 Z185 100),Z3632,(R Z7330 u118 118),(R u100 Z185 100)⟩,⟨Z1057,Z4746,Z1057,Z1057⟩,⟨Z1978,Z5594,Z1978,Z1978⟩,⟨(R u63 Z2820 63),(R Z6836 u94 94),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R Z404 u88 88),Z3854,(R Z7580 u94 94),(R Z404 u88 88)⟩,⟨Z1260,Z4892,Z1260,Z1260⟩,⟨Z2136,Z5863,Z2136,Z2136⟩,⟨Z2995,Z6962,Z2995,Z2995⟩⟩,⟨⟨Z594,Z4108,(R Z7699 u94 94),Z594⟩,⟨(R Z1392 u95 95),Z5054,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2342,Z6463,Z2342,Z2342⟩,⟨(R u127 Z3154 127),Z7072,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3434,Z7219,(R u65 Z27 65)⟩,⟨(R Z911 u84 84),Z4508,(R (R Z7851 u46 46) u118 118),(R Z911 u84 84)⟩,⟨(R u100 Z1845 100),Z5413,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u113 Z2621 113),Z6754,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z247,Z3682,Z7359,Z247⟩,⟨Z1084,Z4786,Z1084,Z1084⟩,⟨Z2027,Z5652,Z2027,Z2027⟩,⟨Z2862,(R Z6865 u46 46),Z2862,Z2862⟩⟩,⟨⟨Z455,Z3880,Z7609,Z455⟩,⟨Z1291,(R Z4918 u78 78),Z1291,Z1291⟩,⟨(R u108 Z2173 108),Z6019,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3016,(R Z6989 u94 94),Z3016,Z3016⟩⟩,⟨⟨(R u15 Z634 15),(R Z4174 u78 78),(R (R Z7727 u46 46) u94 94),(R u15 Z634 15)⟩,⟨(R u96 Z1432 96),(R Z5099 u78 78),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6559,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3209,(R Z7105 u118 118),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3521,(R Z7245 u94 94),(R u1 Z45 1)⟩,⟨(R Z967 u84 84),Z4661,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u108 (R u100 Z1862 100) 108),Z5481,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨Z2678,Z6776,Z2678,Z2678⟩⟩,⟨⟨Z300,Z3733,(R Z7397 u118 118),Z300⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),Z4810,(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,⟨(R u100 Z2062 100),Z5824,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u49 Z2920 49),Z6891,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z499,Z3986,(R (R Z7639 u46 46) u94 94),Z499⟩,⟨Z1308,Z4972,Z1308,Z1308⟩,⟨(R u108 Z2217 108),Z6091,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3068,Z7016,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z726 15),Z4304,Z7747,(R u15 Z726 15)⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z5175 u78 78),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u108 Z2493 108),Z6627,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u127 Z3248 127),(R Z7125 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3575,(R Z7274 u46 46),(R u1 Z104 1)⟩,⟨(R u20 Z985 20),Z4712,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R Z1922 u102 102),Z5529,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2739 113),Z6815,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z353,Z3773,(R Z7451 u118 118),Z353⟩,⟨(R u24 Z1185 24),Z4847,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2104,Z5844,Z2104,Z2104⟩,⟨Z2966,(R Z6915 u118 118),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z551 79),Z4044,Z7677,(R u79 Z551 79)⟩,⟨Z1341,Z5034,Z1341,Z1341⟩,⟨(R u108 (R u100 Z2283 100) 108),Z6207,(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨Z3112,Z7040,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z748 79),Z4358,Z7773,(R u79 Z748 79)⟩,⟨(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),Z5314,(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96)⟩,⟨(R u113 Z2533 113),(R Z6711 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3291 127),Z7149,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3357,Z7178,(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4454,(R Z7827 u46 46),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1782,Z5361,Z1782,Z1782⟩,⟨(R u113 Z2571 113),Z6738,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3639,(R Z7343 u94 94),(R u1 Z201 1)⟩,⟨Z1071,Z4750,Z1071,Z1071⟩,⟨Z1996,Z5628,Z1996,Z1996⟩,⟨(R u127 Z2834 127),Z6841,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3861,(R Z7587 u94 94),(R u1 Z414 1)⟩,⟨Z1267,Z4899,Z1267,Z1267⟩,⟨Z2156,Z5871,Z2156,Z2156⟩,⟨Z3002,(R Z6969 u118 118),Z3002,Z3002⟩⟩,⟨⟨Z603,Z4120,(R Z7706 u94 94),Z603⟩,⟨Z1398,(R Z5074 u78 78),Z1398,Z1398⟩,⟨Z2347,(R Z6495 u94 94),Z2347,Z2347⟩,⟨(R u127 Z3165 127),Z7076,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3454,Z7226,(R u65 Z31 65)⟩,⟨Z915,Z4632,Z915,Z915⟩,⟨(R u100 Z1850 100),Z5417,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u113 Z2632 113),Z6761,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u38 Z262 38),Z3690,Z7370,(R u38 Z262 38)⟩,⟨(R u24 Z1088 24),Z4793,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u38 Z2032 38),Z5694,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u24 Z2875 24),(R Z6872 u118 118),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z470,Z3885,Z7615,Z470⟩,⟨Z1296,Z4938,Z1296,Z1296⟩,⟨(R u108 Z2177 108),Z6031,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u63 Z3024 63),Z6994,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4188 u78 78),(R (R Z7732 u94 94) u118 118),(R u79 Z659 79)⟩,⟨Z1447,(R Z5112 u78 78),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6571,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3226 u94 94),Z7109,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3528,Z7250,(R u65 Z65 65)⟩,⟨(R u20 Z973 20),Z4674,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1871,Z5488,Z1871,Z1871⟩,⟨(R u100 Z2685 100),Z6783,(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨(R u15 Z315 15),Z3739,(R Z7434 u94 94),(R u15 Z315 15)⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),Z4819,(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,⟨Z2066,Z5832,Z2066,Z2066⟩,⟨(R u49 Z2932 49),Z6895,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z508 u78 78),Z3992,Z7645,(R Z508 u78 78)⟩,⟨Z1318,Z4988,Z1318,Z1318⟩,⟨Z2229,Z6131,Z2229,Z2229⟩,⟨(R Z3092 u44 44),Z7021,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z731 15),Z4318,(R Z7752 u118 118),(R u15 Z731 15)⟩,⟨Z1508,(R Z5179 u78 78),Z1508,Z1508⟩,⟨(R u49 Z2511 49),(R Z6647 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3253 127),Z7129,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3589,Z7282,(R u65 Z118 65)⟩,⟨(R u24 (R u20 Z989 20) 24),Z4724,(R u24 (R u20 Z989 20) 24),(R u24 (R u20 Z989 20) 24)⟩,⟨(R u38 Z1928 38),Z5563,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R Z2750 u118 118),Z6819,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u24 Z365 24),Z3810,Z7471,(R u24 Z365 24)⟩,⟨(R u24 Z1192 24),Z4879,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2109,Z5850,Z2109,Z2109⟩,⟨Z2978,Z6922,Z2978,Z2978⟩⟩,⟨⟨Z562,Z4062,(R Z7685 u118 118),Z562⟩,⟨Z1364,Z5040,Z1364,Z1364⟩,⟨(R u108 Z2291 108),Z6231,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R u108 Z3117 108),Z7046,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u15 Z759 15),Z4368,Z7800,(R u15 Z759 15)⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),Z5323,(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u113 Z2538 113),Z6718,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3295 127),(R Z7154 u46 46),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3395,Z7185,(R u65 Z19 65)⟩,⟨Z864,Z4468,Z7831,Z864⟩,⟨(R Z1789 u36 36),Z5399,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2593 u118 118),(R Z6744 u46 46),(R Z2593 u118 118),(R Z2593 u118 118)⟩⟩,⟨⟨(R u65 Z225 65),Z3645,(R (R Z7349 u46 46) u94 94),(R u65 Z225 65)⟩,⟨Z1076,(R Z4761 u78 78),Z1076,Z1076⟩,⟨Z2006,Z5638,Z2006,Z2006⟩,⟨(R u127 Z2846 127),(R Z6846 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z437 65),Z3868,(R Z7595 u118 118),(R u65 Z437 65)⟩,⟨Z1274,(R Z4905 u78 78),Z1274,Z1274⟩,⟨(R u108 Z2164 108),Z5963,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3008,(R Z6978 u46 46),Z3008,Z3008⟩⟩,⟨⟨(R u108 Z607 108),(R Z4136 u78 78),(R Z7711 u94 94),(R u108 Z607 108)⟩,⟨(R u20 Z1408 20),(R Z5084 u78 78),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2386,(R (R Z6525 u94 94) u118 118),Z2386,Z2386⟩,⟨Z3184,Z7081,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3463,Z7231,(R u1 Z37 1)⟩,⟨(R u20 Z926 20),Z4640,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u100 Z1854 100),Z5429,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2636 113),Z6766,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z276,Z3699,Z7380,Z276⟩,⟨(R u24 Z1092 24),Z4797,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2039,Z5704,Z2039,Z2039⟩,⟨Z2902,(R Z6880 u46 46),Z2902,Z2902⟩⟩,⟨⟨Z478,Z3915,(R Z7621 u118 118),Z478⟩,⟨Z1300,Z4949,Z1300,Z1300⟩,⟨Z2181,Z6055,Z2181,Z2181⟩,⟨(R u127 Z3049 127),(R Z6999 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z683,Z4268,(R Z7737 u46 46),Z683⟩,⟨Z1470,(R Z5125 u78 78),Z1470,Z1470⟩,⟨Z2454,Z6591,Z2454,Z2454⟩,⟨(R u63 Z3233 63),(R Z7114 u46 46),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3553,(R Z7255 u118 118),(R u65 Z69 65)⟩,⟨(R u24 (R u20 Z977 20) 24),Z4684,(R u24 (R u20 Z977 20) 24),(R u24 (R u20 Z977 20) 24)⟩,⟨Z1887,Z5493,Z1887,Z1887⟩,⟨(R u49 Z2701 49),(R Z6791 u118 118),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3760,(R Z7441 u94 94),(R u79 Z331 79)⟩,⟨Z1155,Z4824,Z1155,Z1155⟩,⟨Z2076,Z5836,Z2076,Z2076⟩,⟨(R u113 Z2947 113),Z6900,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z512,Z4004,(R Z7650 u118 118),Z512⟩,⟨Z1328,Z4998,Z1328,Z1328⟩,⟨(R u108 (R u100 Z2273 100) 108),Z6147,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R Z3096 u44 44),(R Z7031 u46 46),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z737 15),Z4340,(R Z7757 u118 118),(R u15 Z737 15)⟩,⟨Z1519,(R Z5183 u78 78),Z1519,Z1519⟩,⟨(R u113 Z2525 113),(R Z6667 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7134,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3596,Z7291,(R u65 Z129 65)⟩,⟨Z1031,Z4735,Z1031,Z1031⟩,⟨(R u38 Z1936 38),Z5572,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u38 Z2769 38),(R Z6825 u46 46),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨Z380,Z3820,(R Z7483 u46 46),Z380⟩,⟨(R u24 (R u20 Z1201 20) 24),Z4883,(R u24 (R u20 Z1201 20) 24),(R u24 (R u20 Z1201 20) 24)⟩,⟨Z2116,Z5854,Z2116,Z2116⟩,⟨Z2986,Z6931,Z2986,Z2986⟩⟩,⟨⟨Z576,Z4076,(R Z7690 u94 94),Z576⟩,⟨Z1370,Z5044,Z1370,Z1370⟩,⟨(R Z2319 u46 46),(R Z6405 u94 94),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u63 Z3127 63),(R Z7057 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z765 15),Z4393,Z7805,(R u15 Z765 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5333,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2542 49),Z6723,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R Z7159 u46 46),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3418,Z7199,(R u65 Z23 65)⟩,⟨Z889,Z4496,Z7841,Z889⟩,⟨(R u100 Z1798 100),Z5404,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2598 49),Z6748,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3661,Z7354,(R u65 Z233 65)⟩,⟨(R u24 Z1080 24),(R Z4766 u78 78),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2019,Z5647,Z2019,Z2019⟩,⟨(R u127 Z2852 127),Z6860,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z447 65),Z3876,(R Z7601 u46 46),(R u65 Z447 65)⟩,⟨Z1285,(R Z4913 u78 78),Z1285,Z1285⟩,⟨Z2168,Z5999,Z2168,Z2168⟩,⟨Z3012,(R Z6983 u94 94),Z3012,Z3012⟩⟩,⟨⟨Z612,(R Z4164 u78 78),(R Z7717 u94 94),Z612⟩,⟨(R u96 Z1421 96),(R Z5088 u78 78),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R (R Z2398 u78 78) u102 102),Z6539,(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨(R Z3198 u46 46),Z7100,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3493,(R Z7238 u94 94),(R u1 Z41 1)⟩,⟨Z962,Z4652,Z962,Z962⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5440,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u20 Z2656 20),Z6771,(R u20 Z2656 20),(R u20 Z2656 20)⟩⟩,⟨⟨(R Z296 u102 102),Z3710,(R Z7392 u46 46),(R Z296 u102 102)⟩,⟨Z1096,Z4801,Z1096,Z1096⟩,⟨(R u38 Z2046 38),Z5817,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R (R Z2909 u88 88) u118 118),Z6886,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨Z484,Z3958,(R Z7629 u46 46),Z484⟩,⟨Z1304,Z4958,Z1304,Z1304⟩,⟨Z2203,Z6071,Z2203,Z2203⟩,⟨(R u127 Z3057 127),(R Z7012 u46 46),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z694 u46 46),Z4298,Z7742,(R Z694 u46 46)⟩,⟨Z1491,(R Z5136 u78 78),Z1491,Z1491⟩,⟨(R Z2478 u46 46),Z6607,(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨(R u63 Z3239 63),(R Z7118 u94 94),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3561,(R Z7268 u46 46),(R u1 Z89 1)⟩,⟨(R u24 (R u20 Z981 20) 24),Z4700,(R u24 (R u20 Z981 20) 24),(R u24 (R u20 Z981 20) 24)⟩,⟨Z1912,Z5505,Z1912,Z1912⟩,⟨(R u49 Z2712 49),Z6810,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3764,Z7446,(R u79 Z341 79)⟩,⟨(R (R Z1177 u88 88) u95 95),Z4835,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2086,Z5840,Z2086,Z2086⟩,⟨(R u113 Z2956 113),Z6907,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z539 79),Z4032,(R Z7669 u46 46),(R u79 Z539 79)⟩,⟨(R Z1336 u94 94),Z5029,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u108 (R u100 Z2277 100) 108),Z6167,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨Z3106,Z7035,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z743 79),Z4352,(R Z7766 u118 118),(R u79 Z743 79)⟩,⟨(R Z1526 u32 32),(R Z5190 u78 78),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u113 Z2529 113),(R (R Z6695 u46 46) u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3267 63),Z7144,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3603,Z7304,(R u20 Z158 20)⟩,⟨Z1048,Z4739,Z1048,Z1048⟩,⟨(R (R u38 Z1946 38) u46 46),Z5582,(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨(R u63 Z2808 63),(R Z6829 u94 94),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z394,Z3842,(R Z7567 u94 94),Z394⟩,⟨Z1242,Z4888,Z1242,Z1242⟩,⟨Z2131,Z5858,Z2131,Z2131⟩,⟨Z2990,Z6943,Z2990,Z2990⟩⟩,⟨⟨(R Z588 u44 44),Z4098,(R (R Z7695 u94 94) u118 118),(R Z588 u44 44)⟩,⟨Z1382,Z5049,Z1382,Z1382⟩,⟨Z2329,(R Z6435 u46 46),Z2329,Z2329⟩,⟨(R u63 Z3140 63),Z7065,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z4414,(R (R Z7813 u46 46) u118 118),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5339,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2546 49),(R Z6729 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3320,(R Z7169 u46 46),Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3351,Z7175,(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4444,(R Z7819 u46 46),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1736 u36 36),Z5351,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2551 49),Z6735,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3633,(R Z7332 u94 94),(R Z188 u84 84)⟩,⟨Z1058,Z4747,Z1058,Z1058⟩,⟨Z1984,Z5595,Z1984,Z1984⟩,⟨(R u63 Z2823 63),(R (R Z6837 u94 94) u118 118),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R Z405 u88 88),Z3858,(R Z7581 u94 94),(R Z405 u88 88)⟩,⟨Z1262,Z4893,Z1262,Z1262⟩,⟨Z2144,Z5864,Z2144,Z2144⟩,⟨Z2997,Z6963,Z2997,Z2997⟩⟩,⟨⟨(R u108 Z595 108),Z4112,(R (R Z7701 u46 46) u94 94),(R u108 Z595 108)⟩,⟨(R Z1393 u95 95),Z5055,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2343,(R Z6479 u46 46),Z2343,Z2343⟩,⟨(R u127 Z3162 127),Z7073,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3437,Z7220,(R u65 Z28 65)⟩,⟨(R Z912 u84 84),Z4512,(R Z7852 u118 118),(R Z912 u84 84)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5414,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u113 Z2622 113),Z6756,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u38 Z251 38),Z3684,(R Z7360 u118 118),(R u38 Z251 38)⟩,⟨Z1085,Z4787,Z1085,Z1085⟩,⟨Z2028,Z5683,Z2028,Z2028⟩,⟨(R u24 Z2863 24),Z6866,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨Z459,Z3881,(R Z7610 u118 118),Z459⟩,⟨Z1293,(R Z4919 u78 78),Z1293,Z1293⟩,⟨(R u108 Z2174 108),(R Z6023 u118 118),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3017,(R (R Z6990 u94 94) u118 118),Z3017,Z3017⟩⟩,⟨⟨(R u79 Z656 79),(R Z4176 u78 78),(R (R (R Z7728 u46 46) u94 94) u118 118),(R u79 Z656 79)⟩,⟨(R u96 Z1433 96),(R Z5101 u78 78),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6561 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3215,Z7106,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3522,(R (R Z7246 u94 94) u118 118),(R u65 Z62 65)⟩,⟨Z969,Z4664,Z969,Z969⟩,⟨(R u100 Z1863 100),Z5484,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u100 Z2679 100),(R Z6777 u118 118),(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨(R u15 Z305 15),Z3735,Z7413,(R u15 Z305 15)⟩,⟨(R (R Z1125 u88 88) u118 118),Z4811,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R u100 Z2063 100),Z5826,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u49 Z2921 49),Z6892,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z505,Z3987,(R Z7640 u94 94),Z505⟩,⟨Z1309,Z4975,Z1309,Z1309⟩,⟨(R u108 Z2218 108),(R Z6095 u118 118),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3071,(R Z7018 u46 46),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z727 15),Z4312,Z7748,(R u15 Z727 15)⟩,⟨(R Z1499 u95 95),(R Z5176 u78 78),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2494,Z6631,Z2494,Z2494⟩,⟨(R u127 Z3249 127),(R (R Z7126 u94 94) u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3577,Z7275,(R u65 Z115 65)⟩,⟨(R u20 Z986 20),Z4714,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1923,Z5530,Z1923,Z1923⟩,⟨(R u113 Z2743 113),(R Z6816 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z354,Z3774,Z7452,Z354⟩,⟨(R u24 Z1186 24),Z4848,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2105,Z5847,Z2105,Z2105⟩,⟨Z2968,Z6916,Z2968,Z2968⟩⟩,⟨⟨(R u79 Z555 79),Z4048,(R Z7682 u46 46),(R u79 Z555 79)⟩,⟨Z1355,Z5036,Z1355,Z1355⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z6219 u46 46),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u108 Z3113 108),Z7041,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z751 79),Z4360,(R Z7793 u46 46),(R u79 Z751 79)⟩,⟨(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),Z5319,(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96)⟩,⟨(R u113 Z2534 113),Z6713,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3292 127),(R Z7150 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3359,Z7180,(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4456,(R (R Z7828 u46 46) u118 118),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1786 u36 36),Z5393,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2575 113),Z6739,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3641,(R Z7344 u94 94),(R u1 Z206 1)⟩,⟨Z1072,(R Z4752 u78 78),Z1072,Z1072⟩,⟨Z2001,Z5629,Z2001,Z2001⟩,⟨(R u127 Z2837 127),Z6842,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3863,Z7588,(R u1 Z415 1)⟩,⟨Z1268,Z4900,Z1268,Z1268⟩,⟨(R (R Z2159 u44 44) u46 46),Z5872,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3004,(R Z6971 u94 94),Z3004,Z3004⟩⟩,⟨⟨(R u108 Z604 108),(R Z4128 u78 78),(R (R Z7708 u46 46) u94 94),(R u108 Z604 108)⟩,⟨(R u20 Z1402 20),(R Z5075 u78 78),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2375,(R Z6507 u94 94),Z2375,Z2375⟩,⟨(R u127 Z3166 127),(R Z7078 u46 46),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3456,(R Z7227 u94 94),(R u65 Z32 65)⟩,⟨Z917,Z4633,Z917,Z917⟩,⟨(R u100 Z1851 100),Z5424,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2633 113),(R Z6762 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u38 Z263 38),Z3691,Z7374,(R u38 Z263 38)⟩,⟨(R u24 Z1089 24),Z4794,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R u38 Z2033 38),Z5698,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u24 Z2878 24),Z6873,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨Z471,Z3886,(R Z7616 u118 118),Z471⟩,⟨Z1297,Z4944,Z1297,Z1297⟩,⟨(R u108 Z2178 108),Z6035,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u63 Z3025 63),Z6995,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4254,Z7733,(R u79 Z660 79)⟩,⟨Z1452,(R Z5113 u78 78),Z1452,Z1452⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6575,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R (R Z3227 u94 94) u118 118),Z7110,(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3531,Z7251,(R u65 Z66 65)⟩,⟨(R u20 Z974 20),Z4676,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u38 Z1873 38),Z5490,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u100 Z2690 100),Z6785,(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R u15 Z318 15),Z3756,(R Z7436 u94 94),(R u15 Z318 15)⟩,⟨Z1129,Z4821,Z1129,Z1129⟩,⟨(R u100 Z2073 100),Z5833,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u113 Z2940 113),(R Z6897 u46 46),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z509,Z3993,Z7646,Z509⟩,⟨Z1322,Z4989,Z1322,Z1322⟩,⟨Z2241,Z6135,Z2241,Z2241⟩,⟨Z3093,(R Z7023 u46 46),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z732 15),Z4320,Z7753,(R u15 Z732 15)⟩,⟨Z1510,(R Z5180 u78 78),Z1510,Z1510⟩,⟨(R u49 Z2515 49),Z6651,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3254 127),Z7130,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3591,(R Z7287 u46 46),(R u65 Z126 65)⟩,⟨(R u20 Z990 20),Z4728,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u38 Z1930 38),Z5568,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2762,Z6821,Z2762,Z2762⟩⟩,⟨⟨(R u24 Z369 24),Z3813,(R Z7472 u118 118),(R u24 Z369 24)⟩,⟨(R u24 (R u20 Z1194 20) 24),Z4880,(R u24 (R u20 Z1194 20) 24),(R u24 (R u20 Z1194 20) 24)⟩,⟨Z2110,Z5851,Z2110,Z2110⟩,⟨Z2979,Z6925,Z2979,Z2979⟩⟩,⟨⟨Z565,Z4064,Z7686,Z565⟩,⟨Z1366,Z5041,Z1366,Z1366⟩,⟨Z2295,Z6255,Z2295,Z2295⟩,⟨Z3119,Z7047,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z760 15),Z4372,(R Z7801 u118 118),(R u15 Z760 15)⟩,⟨Z1659,Z5324,Z1659,Z1659⟩,⟨(R u113 Z2539 113),Z6719,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 (R u96 Z3297 96) 127),Z7155,(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3412,(R Z7186 u118 118),(R u65 Z20 65)⟩,⟨(R u20 Z875 20),Z4484,(R Z7832 u118 118),(R u20 Z875 20)⟩,⟨Z1791,Z5400,Z1791,Z1791⟩,⟨Z2594,Z6745,Z2594,Z2594⟩⟩,⟨⟨(R u65 Z226 65),Z3647,(R Z7350 u94 94),(R u65 Z226 65)⟩,⟨(R u24 Z1077 24),(R Z4762 u78 78),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2007,Z5639,Z2007,Z2007⟩,⟨(R u127 Z2847 127),Z6847,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3873,Z7596,(R u65 Z440 65)⟩,⟨Z1277,(R Z4906 u78 78),Z1277,Z1277⟩,⟨(R u108 Z2165 108),(R Z5987 u94 94),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3009,Z6979,Z3009,Z3009⟩⟩,⟨⟨Z608,(R Z4140 u78 78),(R (R Z7714 u46 46) u94 94),Z608⟩,⟨(R u20 Z1409 20),(R Z5085 u78 78),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R Z2395 u102 102),(R (R Z6527 u94 94) u118 118),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3188,(R Z7096 u94 94),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3465,(R Z7234 u46 46),(R u1 Z38 1)⟩,⟨Z935,Z4644,Z935,Z935⟩,⟨(R u108 (R u100 Z1855 100) 108),Z5430,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨Z2645,Z6767,Z2645,Z2645⟩⟩,⟨⟨Z285,Z3703,(R Z7381 u118 118),Z285⟩,⟨Z1093,Z4798,Z1093,Z1093⟩,⟨Z2040,Z5705,Z2040,Z2040⟩,⟨(R Z2906 u118 118),(R Z6881 u118 118),(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨Z480,Z3918,Z7622,Z480⟩,⟨Z1301,Z4950,Z1301,Z1301⟩,⟨Z2182,(R Z6059 u94 94),Z2182,Z2182⟩,⟨(R u127 Z3050 127),Z7000,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z688,Z4284,(R Z7739 u118 118),Z688⟩,⟨Z1471,(R Z5126 u78 78),Z1471,Z1471⟩,⟨(R (R Z2475 u44 44) u46 46),(R Z6595 u118 118),(R (R Z2475 u44 44) u46 46),(R (R Z2475 u44 44) u46 46)⟩,⟨(R u63 Z3235 63),Z7115,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3557,Z7256,(R u65 Z70 65)⟩,⟨(R u20 Z978 20),Z4688,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1891,Z5495,Z1891,Z1891⟩,⟨(R u49 Z2705 49),Z6792,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3761,(R (R Z7442 u94 94) u118 118),(R u79 Z334 79)⟩,⟨Z1167,Z4825,Z1167,Z1167⟩,⟨(R Z2080 u102 102),Z5837,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u113 Z2952 113),Z6901,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z518 15),Z4020,Z7651,(R u15 Z518 15)⟩,⟨Z1329,Z4999,Z1329,Z1329⟩,⟨(R u108 Z2274 108),(R Z6155 u46 46),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R Z3097 u44 44),(R (R Z7032 u46 46) u118 118),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z738 15),Z4344,(R Z7763 u46 46),(R u15 Z738 15)⟩,⟨Z1520,(R Z5187 u78 78),Z1520,Z1520⟩,⟨(R u113 Z2526 113),Z6671,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3264,(R Z7135 u118 118),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3598,(R Z7292 u118 118),(R u65 Z130 65)⟩,⟨Z1032,Z4736,Z1032,Z1032⟩,⟨(R u38 Z1937 38),Z5573,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u38 Z2773 38),Z6826,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨Z383,Z3823,(R Z7485 u46 46),Z383⟩,⟨Z1235,Z4885,Z1235,Z1235⟩,⟨Z2121,Z5855,Z2121,Z2121⟩,⟨Z2987,(R Z6935 u94 94),Z2987,Z2987⟩⟩,⟨⟨Z579,Z4092,(R Z7691 u94 94),Z579⟩,⟨Z1371,Z5045,Z1371,Z1371⟩,⟨Z2326,(R Z6407 u94 94),Z2326,Z2326⟩,⟨(R u63 Z3128 63),Z7058,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4400,(R Z7806 u118 118),(R u15 Z767 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5336,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2543 49),Z6724,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3317,Z7160,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3420,(R Z7200 u118 118),(R u65 Z24 65)⟩,⟨Z907,Z4498,(R Z7842 u118 118),Z907⟩,⟨(R u100 Z1799 100),Z5405,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2606 49),Z6751,(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3672,Z7355,(R u65 Z237 65)⟩,⟨Z1081,(R Z4767 u78 78),Z1081,Z1081⟩,⟨Z2022,Z5649,Z2022,Z2022⟩,⟨Z2855,(R Z6861 u118 118),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z449 65),Z3877,(R Z7603 u118 118),(R u65 Z449 65)⟩,⟨Z1286,(R Z4914 u78 78),Z1286,Z1286⟩,⟨Z2169,Z6003,Z2169,Z2169⟩,⟨Z3013,(R Z6984 u94 94),Z3013,Z3013⟩⟩,⟨⟨Z618,(R Z4168 u78 78),(R Z7720 u94 94),Z618⟩,⟨Z1423,(R Z5089 u78 78),Z1423,Z1423⟩,⟨(R (R Z2399 u78 78) u102 102),Z6543,(R (R Z2399 u78 78) u102 102),(R (R Z2399 u78 78) u102 102)⟩,⟨(R Z3200 u46 46),Z7101,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3495,(R Z7240 u94 94),(R u1 Z42 1)⟩,⟨(R Z964 u84 84),Z4656,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5442,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u20 Z2662 20),Z6772,(R u20 Z2662 20),(R u20 Z2662 20)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3716,(R Z7394 u46 46),(R (R Z297 u78 78) u102 102)⟩,⟨Z1101,Z4806,Z1101,Z1101⟩,⟨Z2050,Z5819,Z2050,Z2050⟩,⟨(R Z2910 u88 88),Z6888,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z485,Z3959,(R Z7630 u118 118),Z485⟩,⟨Z1305,Z4959,Z1305,Z1305⟩,⟨Z2204,Z6075,Z2204,Z2204⟩,⟨(R u127 Z3061 127),Z7013,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z695 u46 46),Z4300,(R Z7744 u46 46),(R Z695 u46 46)⟩,⟨(R (R Z1494 u94 94) u95 95),(R Z5166 u78 78),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R Z2479 u44 44),(R Z6615 u46 46),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3241 63),(R Z7120 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3564,Z7269,(R u1 Z91 1)⟩,⟨(R u24 (R u20 Z982 20) 24),Z4704,(R u24 (R u20 Z982 20) 24),(R u24 (R u20 Z982 20) 24)⟩,⟨(R Z1918 u102 102),Z5506,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2713 49),Z6811,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3765,Z7447,(R u79 Z343 79)⟩,⟨(R (R Z1179 u88 88) u95 95),Z4836,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2087,Z5841,Z2087,Z2087⟩,⟨(R u113 Z2958 113),Z6909,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z543 79),Z4034,Z7670,(R u79 Z543 79)⟩,⟨(R Z1337 u94 94),Z5030,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u108 Z2278 108),Z6195,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u108 Z3107 108),(R Z7036 u118 118),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z744 79),Z4353,Z7767,(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5191 u78 78),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2530 113),(R Z6699 u46 46),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3269 63),Z7145,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3604,(R Z7305 u118 118),(R Z163 u36 36)⟩,⟨Z1051,Z4743,Z1051,Z1051⟩,⟨(R (R u38 Z1948 38) u46 46),Z5584,(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,⟨(R u63 Z2811 63),(R Z6831 u94 94),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z400 u88 88),Z3847,Z7577,(R Z400 u88 88)⟩,⟨Z1247,Z4889,Z1247,Z1247⟩,⟨Z2133,Z5859,Z2133,Z2133⟩,⟨Z2991,(R Z6944 u118 118),Z2991,Z2991⟩⟩,⟨⟨(R Z589 u44 44),Z4100,(R Z7696 u94 94),(R Z589 u44 44)⟩,⟨(R Z1388 u95 95),Z5051,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2330,(R Z6441 u118 118),Z2330,Z2330⟩,⟨(R u127 Z3151 127),(R Z7066 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z793 79),Z4416,(R Z7814 u46 46),(R u79 Z793 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5345,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2547 49),Z6730,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3323,(R Z7170 u118 118),Z3323,Z3323⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3352,Z7176,(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4448,(R Z7821 u118 118),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1763 u102 102),Z5359,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2569 113),Z6736,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨Z194,Z3635,Z7336,Z194⟩,⟨Z1063,Z4748,Z1063,Z1063⟩,⟨Z1989,Z5596,Z1989,Z1989⟩,⟨(R u63 Z2826 63),(R Z6838 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z406,Z3859,(R Z7585 u94 94),Z406⟩,⟨Z1264,Z4894,Z1264,Z1264⟩,⟨Z2145,Z5869,Z2145,Z2145⟩,⟨Z2998,Z6964,Z2998,Z2998⟩⟩,⟨⟨Z599,Z4114,(R (R Z7703 u94 94) u118 118),Z599⟩,⟨Z1394,Z5056,Z1394,Z1394⟩,⟨Z2344,Z6483,Z2344,Z2344⟩,⟨(R u127 Z3163 127),Z7074,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3451,Z7224,(R u65 Z29 65)⟩,⟨(R Z913 u84 84),Z4624,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u100 Z1847 100),Z5415,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2623 113),Z6757,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u38 Z256 38),Z3688,Z7361,(R u38 Z256 38)⟩,⟨Z1086,Z4791,Z1086,Z1086⟩,⟨Z2029,Z5690,Z2029,Z2029⟩,⟨Z2871,(R Z6867 u118 118),Z2871,Z2871⟩⟩,⟨⟨Z460,Z3882,Z7612,Z460⟩,⟨Z1294,(R Z4920 u78 78),Z1294,Z1294⟩,⟨(R u108 Z2175 108),Z6025,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3018,(R Z6991 u94 94),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z657 79),(R Z4180 u78 78),(R (R Z7730 u94 94) u118 118),(R u79 Z657 79)⟩,⟨(R u96 Z1439 96),(R Z5108 u78 78),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6563 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3224 u118 118),(R Z7107 u94 94),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3524,(R Z7247 u94 94),(R u65 Z63 65)⟩,⟨(R u24 (R u20 Z971 20) 24),Z4668,(R u24 (R u20 Z971 20) 24),(R u24 (R u20 Z971 20) 24)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z5485,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u100 Z2681 100),Z6778,(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R u15 Z308 15),Z3737,(R Z7421 u118 118),(R u15 Z308 15)⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),Z4812,(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨Z2064,Z5827,Z2064,Z2064⟩,⟨(R u49 Z2926 49),Z6893,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z506 u78 78),Z3988,(R (R Z7641 u94 94) u118 118),(R Z506 u78 78)⟩,⟨Z1316,Z4976,Z1316,Z1316⟩,⟨(R u108 Z2219 108),Z6099,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3073,Z7019,Z3073,Z3073⟩⟩,⟨⟨(R u15 Z728 15),Z4314,(R Z7750 u46 46),(R u15 Z728 15)⟩,⟨Z1506,(R Z5177 u78 78),Z1506,Z1506⟩,⟨Z2504,(R Z6639 u46 46),Z2504,Z2504⟩,⟨(R u127 Z3250 127),(R Z7127 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3578,(R Z7276 u118 118),(R u65 Z116 65)⟩,⟨(R u24 (R u20 Z987 20) 24),Z4716,(R u24 (R u20 Z987 20) 24),(R u24 (R u20 Z987 20) 24)⟩,⟨(R u38 Z1925 38),Z5559,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u113 Z2744 113),Z6817,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u24 Z356 24),Z3793,Z7465,(R u24 Z356 24)⟩,⟨(R u24 (R u20 Z1188 20) 24),Z4876,(R u24 (R u20 Z1188 20) 24),(R u24 (R u20 Z1188 20) 24)⟩,⟨Z2107,Z5848,Z2107,Z2107⟩,⟨Z2976,Z6917,Z2976,Z2976⟩⟩,⟨⟨(R u79 Z556 79),(R Z4052 u78 78),(R (R Z7683 u46 46) u118 118),(R u79 Z556 79)⟩,⟨Z1362,Z5038,Z1362,Z1362⟩,⟨(R u108 (R u100 Z2286 100) 108),Z6223,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨Z3115,(R Z7042 u94 94),Z3115,Z3115⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4362,Z7797,(R (R u79 Z757 79) u95 95)⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),Z5320,(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨(R u113 Z2535 113),Z6714,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3293 127),Z7151,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3378,Z7181,(R u1 Z14 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4460,(R Z7829 u46 46),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1787 u36 36),Z5394,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2576 113),Z6741,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3642,(R Z7345 u94 94),(R u1 Z213 1)⟩,⟨Z1074,(R Z4753 u78 78),Z1074,Z1074⟩,⟨Z2002,Z5634,Z2002,Z2002⟩,⟨(R u127 Z2840 127),(R Z6844 u46 46),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3864,Z7590,(R u1 Z426 1)⟩,⟨Z1271,Z4901,Z1271,Z1271⟩,⟨(R (R Z2162 u44 44) u46 46),Z5955,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3005,Z6972,Z3005,Z3005⟩⟩,⟨⟨Z605,(R Z4130 u78 78),(R Z7709 u94 94),Z605⟩,⟨(R u20 Z1403 20),(R Z5081 u78 78),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2377,(R Z6511 u94 94),Z2377,Z2377⟩,⟨Z3177,Z7079,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3458,Z7228,(R u65 Z34 65)⟩,⟨(R u20 Z922 20),Z4634,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5427,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u113 Z2634 113),Z6763,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u38 Z267 38),Z3696,(R Z7375 u118 118),(R u38 Z267 38)⟩,⟨(R u24 Z1090 24),Z4795,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R u38 Z2034 38),Z5702,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2880,(R Z6878 u46 46),Z2880,Z2880⟩⟩,⟨⟨Z472,Z3894,Z7617,Z472⟩,⟨Z1298,Z4945,Z1298,Z1298⟩,⟨Z2179,Z6043,Z2179,Z2179⟩,⟨(R u63 Z3037 63),(R Z6997 u46 46),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z669 u78 78),Z4256,Z7734,(R Z669 u78 78)⟩,⟨Z1453,(R Z5123 u78 78),Z1453,Z1453⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6579,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R (R Z3228 u94 94) u118 118),Z7111,(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3536,(R Z7253 u46 46),(R u65 Z67 65)⟩,⟨(R u24 (R u20 Z975 20) 24),Z4678,(R u24 (R u20 Z975 20) 24),(R u24 (R u20 Z975 20) 24)⟩,⟨(R u38 Z1874 38),Z5491,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R Z2695 u84 84),(R Z6789 u46 46),(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u15 Z320 15),Z3758,(R Z7437 u94 94),(R u15 Z320 15)⟩,⟨(R u24 Z1130 24),Z4822,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u100 Z2074 100),Z5834,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u113 Z2943 113),Z6898,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z510 u78 78),Z3996,(R Z7648 u46 46),(R Z510 u78 78)⟩,⟨Z1323,Z4990,Z1323,Z1323⟩,⟨(R u108 Z2269 108),Z6139,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z3094 u44 44),Z7024,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z734 15),Z4322,(R Z7755 u46 46),(R u15 Z734 15)⟩,⟨Z1517,(R Z5181 u78 78),Z1517,Z1517⟩,⟨(R u49 Z2518 49),(R Z6659 u46 46),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3257 127),Z7131,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3593,(R (R Z7288 u46 46) u118 118),(R u65 Z127 65)⟩,⟨Z1023,Z4732,Z1023,Z1023⟩,⟨(R u38 Z1931 38),Z5569,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u38 Z2767 38),Z6822,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u24 Z372 24),Z3814,Z7473,(R u24 Z372 24)⟩,⟨(R u24 (R u20 Z1195 20) 24),Z4881,(R u24 (R u20 Z1195 20) 24),(R u24 (R u20 Z1195 20) 24)⟩,⟨Z2112,Z5852,Z2112,Z2112⟩,⟨Z2981,Z6929,Z2981,Z2981⟩⟩,⟨⟨Z567,Z4068,(R Z7688 u94 94),Z567⟩,⟨Z1367,Z5042,Z1367,Z1367⟩,⟨(R Z2317 u46 46),Z6311,(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨Z3124,Z7050,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z762 15),Z4376,Z7802,(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5325,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2540 113),(R Z6720 u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3298 127),(R Z7156 u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3413,Z7187,(R u65 Z21 65)⟩,⟨(R u20 Z876 20),Z4488,(R (R Z7838 u46 46) u118 118),(R u20 Z876 20)⟩,⟨(R u100 Z1796 100),Z5401,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2595 49),(R Z6746 u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3649,(R (R Z7351 u94 94) u118 118),(R u65 Z227 65)⟩,⟨(R u24 Z1078 24),(R Z4764 u78 78),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2015,Z5640,Z2015,Z2015⟩,⟨(R u127 Z2849 127),(R Z6854 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z441 65),Z3874,Z7597,(R u65 Z441 65)⟩,⟨Z1282,(R Z4908 u78 78),Z1282,Z1282⟩,⟨(R u108 Z2166 108),Z5991,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3010,(R Z6980 u118 118),Z3010,Z3010⟩⟩,⟨⟨(R u108 Z610 108),(R Z4144 u78 78),(R Z7715 u94 94),(R u108 Z610 108)⟩,⟨Z1410,(R Z5086 u78 78),Z1410,Z1410⟩,⟨(R (R Z2396 u78 78) u102 102),Z6535,(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨Z3190,Z7097,Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3467,Z7235,(R u1 Z39 1)⟩,⟨Z960,Z4648,Z960,Z960⟩,⟨(R u100 Z1856 100),Z5436,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2647,(R Z6768 u94 94),Z2647,Z2647⟩⟩,⟨⟨(R Z294 u78 78),Z3704,Z7382,(R Z294 u78 78)⟩,⟨Z1094,Z4799,Z1094,Z1094⟩,⟨(R u38 Z2044 38),Z5706,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R (R Z2907 u88 88) u118 118),Z6882,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨Z482,Z3950,(R Z7627 u46 46),Z482⟩,⟨Z1302,Z4951,Z1302,Z1302⟩,⟨Z2187,Z6063,Z2187,Z2187⟩,⟨(R u127 Z3051 127),Z7009,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z692,Z4288,Z7740,Z692⟩,⟨Z1473,(R Z5134 u78 78),Z1473,Z1473⟩,⟨(R (R Z2476 u44 44) u46 46),Z6599,(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,⟨(R u63 Z3237 63),(R Z7116 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3559,(R Z7263 u118 118),(R u65 Z71 65)⟩,⟨(R u20 Z979 20),Z4692,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1897,Z5499,Z1897,Z1897⟩,⟨(R u49 Z2706 49),(R Z6807 u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3762,Z7444,(R u79 Z335 79)⟩,⟨Z1168,Z4831,Z1168,Z1168⟩,⟨Z2083,Z5838,Z2083,Z2083⟩,⟨(R u113 Z2953 113),Z6902,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z519 15),Z4024,Z7664,(R u15 Z519 15)⟩,⟨Z1330,Z5000,Z1330,Z1330⟩,⟨(R u108 Z2275 108),Z6159,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3099,(R Z7033 u46 46),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z741 15),Z4346,(R (R Z7764 u46 46) u118 118),(R u15 Z741 15)⟩,⟨(R Z1522 u32 32),(R Z5188 u78 78),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R u113 Z2527 113),(R Z6691 u46 46),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3265 63),Z7136,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z139,Z3601,(R Z7296 u94 94),Z139⟩,⟨Z1038,Z4737,Z1038,Z1038⟩,⟨(R u38 Z1940 38),Z5578,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2775,(R Z6827 u118 118),Z2775,Z2775⟩⟩,⟨⟨Z390,Z3829,(R Z7486 u118 118),Z390⟩,⟨Z1236,Z4886,Z1236,Z1236⟩,⟨Z2122,Z5856,Z2122,Z2122⟩,⟨Z2988,Z6936,Z2988,Z2988⟩⟩,⟨⟨Z586,Z4094,(R (R Z7693 u46 46) u94 94),Z586⟩,⟨Z1375,Z5046,Z1375,Z1375⟩,⟨Z2327,Z6411,Z2327,Z2327⟩,⟨(R u63 Z3136 63),Z7061,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z789 79),Z4404,Z7807,(R u79 Z789 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5337,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2544 49),(R Z6727 u46 46),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3318,(R Z7167 u46 46),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3432,(R Z7216 u94 94),(R u65 Z25 65)⟩,⟨Z908,Z4500,(R (R Z7849 u46 46) u118 118),Z908⟩,⟨Z1808,Z5410,Z1808,Z1808⟩,⟨(R u49 Z2608 49),Z6752,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3675,Z7356,(R u65 Z238 65)⟩,⟨Z1082,Z4784,Z1082,Z1082⟩,⟨Z2024,Z5650,Z2024,Z2024⟩,⟨Z2859,Z6862,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z450 65),Z3878,Z7605,(R u65 Z450 65)⟩,⟨Z1287,(R Z4915 u78 78),Z1287,Z1287⟩,⟨Z2170,Z6007,Z2170,Z2170⟩,⟨Z3014,(R Z6985 u94 94),Z3014,Z3014⟩⟩,⟨⟨(R u15 Z621 15),(R Z4172 u78 78),(R (R Z7721 u94 94) u118 118),(R u15 Z621 15)⟩,⟨(R u96 Z1426 96),(R Z5095 u78 78),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R (R Z2400 u78 78) u102 102),Z6547,(R (R Z2400 u78 78) u102 102),(R (R Z2400 u78 78) u102 102)⟩,⟨(R Z3201 u46 46),(R Z7103 u46 46),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3496,(R Z7241 u94 94),(R u1 Z43 1)⟩,⟨(R Z965 u84 84),Z4658,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u100 Z1860 100),Z5450,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u20 Z2665 20),Z6773,(R u20 Z2665 20),(R u20 Z2665 20)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3718,(R Z7395 u118 118),(R (R Z298 u78 78) u102 102)⟩,⟨Z1108,Z4807,Z1108,Z1108⟩,⟨(R Z2055 u36 36),Z5820,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R (R Z2911 u88 88) u118 118),Z6889,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨Z488,Z3976,Z7631,Z488⟩,⟨Z1306,Z4963,Z1306,Z1306⟩,⟨(R Z2212 u44 44),Z6079,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3062 127),(R Z7014 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z696 u46 46),Z4302,Z7745,(R Z696 u46 46)⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z5168 u78 78),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u108 Z2491 108),Z6619,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨(R u63 Z3242 63),(R Z7121 u94 94),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3572,(R Z7270 u118 118),(R u1 Z92 1)⟩,⟨(R u24 (R u20 Z983 20) 24),Z4708,(R u24 (R u20 Z983 20) 24),(R u24 (R u20 Z983 20) 24)⟩,⟨(R Z1919 u102 102),Z5507,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2719 49),Z6812,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3767,(R Z7449 u46 46),(R u79 Z344 79)⟩,⟨(R (R Z1180 u88 88) u95 95),Z4842,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2095,Z5842,Z2095,Z2095⟩,⟨Z2961,Z6910,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z544 79),Z4036,(R Z7671 u118 118),(R u79 Z544 79)⟩,⟨(R Z1339 u94 94),Z5032,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u108 (R u100 Z2279 100) 108),Z6199,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨Z3108,Z7037,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z746 79),Z4354,(R Z7768 u118 118),(R u79 Z746 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5192 u78 78),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2531 113),(R Z6703 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3270 63),Z7146,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3613,Z7322,(R u100 Z174 100)⟩,⟨Z1052,Z4744,Z1052,Z1052⟩,⟨(R (R u38 Z1950 38) u46 46),Z5585,(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨(R u63 Z2814 63),(R Z6832 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z401,Z3848,(R Z7578 u94 94),Z401⟩,⟨Z1248,Z4890,Z1248,Z1248⟩,⟨Z2134,Z5861,Z2134,Z2134⟩,⟨Z2992,(R Z6960 u94 94),Z2992,Z2992⟩⟩,⟨⟨(R Z590 u44 44),Z4104,(R Z7697 u94 94),(R Z590 u44 44)⟩,⟨(R Z1389 u95 95),Z5052,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2338,(R Z6443 u118 118),Z2338,Z2338⟩,⟨(R u127 Z3152 127),Z7067,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4420,(R Z7815 u118 118),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1712,Z5348,Z1712,Z1712⟩,⟨(R u49 Z2548 49),Z6731,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3324,Z7171,Z3324,Z3324⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3353,(R Z7177 u94 94),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4452,Z7822,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1765,Z5360,Z1765,Z1765⟩,⟨(R u113 Z2570 113),(R Z6737 u94 94),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3637,Z7340,(R u1 Z200 1)⟩,⟨Z1070,Z4749,Z1070,Z1070⟩,⟨Z1990,Z5597,Z1990,Z1990⟩,⟨Z2829,Z6840,Z2829,Z2829⟩⟩,⟨⟨(R u1 Z411 1),Z3860,(R (R Z7586 u94 94) u118 118),(R u1 Z411 1)⟩,⟨Z1265,Z4898,Z1265,Z1265⟩,⟨Z2146,Z5870,Z2146,Z2146⟩,⟨Z3001,Z6968,Z3001,Z3001⟩⟩,⟨⟨(R u108 Z601 108),Z4116,(R Z7705 u94 94),(R u108 Z601 108)⟩,⟨Z1397,(R Z5073 u78 78),Z1397,Z1397⟩,⟨Z2345,(R Z6487 u118 118),Z2345,Z2345⟩,⟨(R u127 Z3164 127),Z7075,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3452,(R Z7225 u118 118),(R u65 Z30 65)⟩,⟨(R Z914 u84 84),Z4628,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z5416,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u113 Z2624 113),(R Z6760 u46 46),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z261,Z3689,Z7363,Z261⟩,⟨(R u24 Z1087 24),Z4792,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2030,Z5692,Z2030,Z2030⟩,⟨(R u24 Z2872 24),Z6868,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z463,Z3884,(R Z7614 u46 46),Z463⟩,⟨Z1295,Z4937,Z1295,Z1295⟩,⟨(R u108 Z2176 108),Z6027,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u63 Z3023 63),Z6993,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4184 u78 78),(R Z7731 u94 94),(R u79 Z658 79)⟩,⟨(R Z1444 u84 84),(R Z5111 u78 78),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6567,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R (R Z3225 u94 94) u118 118),Z7108,(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3525,Z7249,(R u65 Z64 65)⟩,⟨(R u20 Z972 20),Z4672,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u100 Z1867 100),Z5486,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2684,(R Z6782 u94 94),Z2684,Z2684⟩⟩,⟨⟨(R u15 Z309 15),Z3738,(R Z7423 u94 94),(R u15 Z309 15)⟩,⟨(R (R Z1127 u94 94) u118 118),Z4814,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2065,Z5828,Z2065,Z2065⟩,⟨(R u49 Z2929 49),Z6894,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z507 u78 78),Z3990,(R Z7642 u94 94),(R Z507 u78 78)⟩,⟨Z1317,Z4978,Z1317,Z1317⟩,⟨(R u108 Z2223 108),Z6123,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3086,(R Z7020 u118 118),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z730 15),Z4316,Z7751,(R u15 Z730 15)⟩,⟨Z1507,(R Z5178 u78 78),Z1507,Z1507⟩,⟨(R u49 Z2509 49),Z6643,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3251 127),Z7128,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3579,Z7277,(R u65 Z117 65)⟩,⟨(R u24 (R u20 Z988 20) 24),Z4720,(R u24 (R u20 Z988 20) 24),(R u24 (R u20 Z988 20) 24)⟩,⟨(R u38 Z1927 38),Z5562,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2745 113),(R Z6818 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u24 Z359 24),Z3794,(R Z7466 u118 118),(R u24 Z359 24)⟩,⟨(R u24 (R u20 Z1189 20) 24),Z4877,(R u24 (R u20 Z1189 20) 24),(R u24 (R u20 Z1189 20) 24)⟩,⟨Z2108,Z5849,Z2108,Z2108⟩,⟨Z2977,(R Z6921 u94 94),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z557 79),Z4060,(R Z7684 u46 46),(R u79 Z557 79)⟩,⟨Z1363,Z5039,Z1363,Z1363⟩,⟨(R u108 (R u100 Z2288 100) 108),(R Z6227 u118 118),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u108 Z3116 108),Z7043,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z758,Z4364,(R Z7799 u46 46),Z758⟩,⟨(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),Z5321,(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96)⟩,⟨(R u113 Z2537 113),Z6715,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 (R u96 Z3294 96) 127),Z7152,(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3394,(R Z7184 u46 46),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4464,(R Z7830 u118 118),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1788 u36 36),Z5395,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2577 113),Z6742,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3644,(R Z7346 u94 94),(R u65 Z221 65)⟩,⟨Z1075,(R Z4754 u78 78),Z1075,Z1075⟩,⟨Z2004,Z5635,Z2004,Z2004⟩,⟨(R u127 Z2841 127),Z6845,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z434 65),Z3866,Z7594,(R u65 Z434 65)⟩,⟨Z1273,Z4902,Z1273,Z1273⟩,⟨(R u108 Z2163 108),Z5959,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3006,Z6975,Z3006,Z3006⟩⟩,⟨⟨(R u108 Z606 108),(R Z4132 u78 78),(R (R Z7710 u94 94) u118 118),(R u108 Z606 108)⟩,⟨Z1404,(R Z5082 u78 78),Z1404,Z1404⟩,⟨Z2380,(R (R Z6519 u46 46) u94 94),Z2380,Z2380⟩,⟨Z3182,(R Z7080 u118 118),Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z35,Z3460,Z7230,Z35⟩,⟨(R u20 Z925 20),Z4636,(R u20 Z925 20),(R u20 Z925 20)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5428,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u113 Z2635 113),Z6764,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z268,Z3697,(R Z7379 u46 46),Z268⟩,⟨(R u24 Z1091 24),Z4796,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2038,Z5703,Z2038,Z2038⟩,⟨Z2891,(R (R Z6879 u46 46) u118 118),Z2891,Z2891⟩⟩,⟨⟨Z475,(R Z3902 u78 78),Z7620,Z475⟩,⟨Z1299,Z4948,Z1299,Z1299⟩,⟨Z2180,Z6051,Z2180,Z2180⟩,⟨(R u127 Z3045 127),Z6998,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z677,Z4264,Z7735,Z677⟩,⟨Z1454,(R Z5124 u78 78),Z1454,Z1454⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6587 u46 46),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R (R Z3229 u94 94) u118 118),Z7112,(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3540,Z7254,(R u65 Z68 65)⟩,⟨(R u24 (R u20 Z976 20) 24),Z4680,(R u24 (R u20 Z976 20) 24),(R u24 (R u20 Z976 20) 24)⟩,⟨(R u38 Z1875 38),Z5492,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨Z2700,Z6790,Z2700,Z2700⟩⟩,⟨⟨(R u79 Z328 79),Z3759,(R (R Z7440 u46 46) u94 94),(R u79 Z328 79)⟩,⟨Z1148,Z4823,Z1148,Z1148⟩,⟨(R u100 Z2075 100),Z5835,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u113 Z2946 113),(R Z6899 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z511 u78 78),Z4000,Z7649,(R Z511 u78 78)⟩,⟨Z1324,Z4995,Z1324,Z1324⟩,⟨(R u108 (R u100 Z2270 100) 108),Z6143,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R Z3095 u44 44),Z7026,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z735 15),Z4324,Z7756,(R u15 Z735 15)⟩,⟨Z1518,(R Z5182 u78 78),Z1518,Z1518⟩,⟨(R u49 Z2524 49),Z6663,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3260 127),(R Z7133 u46 46),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3595,(R Z7290 u118 118),(R u65 Z128 65)⟩,⟨Z1025,(R Z4733 u78 78),Z1025,Z1025⟩,⟨(R u38 Z1934 38),Z5571,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2768,Z6823,Z2768,Z2768⟩⟩,⟨⟨Z375,Z3816,Z7478,Z375⟩,⟨(R u24 Z1198 24),Z4882,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2115,Z5853,Z2115,Z2115⟩,⟨Z2984,(R Z6930 u118 118),Z2984,Z2984⟩⟩,⟨⟨Z568,Z4072,(R Z7689 u94 94),Z568⟩,⟨Z1369,Z5043,Z1369,Z1369⟩,⟨(R Z2318 u46 46),(R Z6343 u118 118),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u63 Z3126 63),Z7052,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z763 15),Z4392,(R Z7804 u46 46),(R u15 Z763 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5326,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2541,Z6721,Z2541,Z2541⟩,⟨(R u127 (R u96 Z3299 96) 127),Z7157,(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3417,(R Z7191 u94 94),(R u65 Z22 65)⟩,⟨(R u20 Z877 20),Z4492,(R Z7839 u46 46),(R u20 Z877 20)⟩,⟨(R u100 Z1797 100),Z5402,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2597 49),Z6747,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3651,(R Z7352 u94 94),(R u65 Z232 65)⟩,⟨(R u24 Z1079 24),(R Z4765 u78 78),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2016,Z5643,Z2016,Z2016⟩,⟨(R u127 Z2850 127),Z6856,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3875,Z7599,(R u65 Z446 65)⟩,⟨Z1283,(R Z4909 u78 78),Z1283,Z1283⟩,⟨Z2167,Z5995,Z2167,Z2167⟩,⟨Z3011,(R Z6982 u94 94),Z3011,Z3011⟩⟩,⟨⟨(R u108 Z611 108),(R Z4160 u78 78),(R (R Z7716 u94 94) u118 118),(R u108 Z611 108)⟩,⟨(R u20 Z1414 20),(R Z5087 u78 78),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R Z2397 u78 78),Z6537,(R Z2397 u78 78),(R Z2397 u78 78)⟩,⟨Z3195,Z7099,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3488,Z7237,(R u1 Z40 1)⟩,⟨Z961,Z4650,Z961,Z961⟩,⟨(R u100 Z1857 100),Z5439,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2652,Z6769,Z2652,Z2652⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3706,Z7387,(R (R Z295 u78 78) u102 102)⟩,⟨Z1095,Z4800,Z1095,Z1095⟩,⟨(R u38 Z2045 38),Z5707,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R (R Z2908 u88 88) u118 118),(R Z6883 u118 118),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨Z483,Z3954,(R (R Z7628 u46 46) u118 118),Z483⟩,⟨Z1303,Z4952,Z1303,Z1303⟩,⟨Z2189,Z6067,Z2189,Z2189⟩,⟨(R u127 Z3056 127),Z7010,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z693 u46 46),Z4296,Z7741,(R Z693 u46 46)⟩,⟨Z1490,(R Z5135 u78 78),Z1490,Z1490⟩,⟨(R (R Z2477 u44 44) u46 46),Z6603,(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨(R u63 Z3238 63),Z7117,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨Z88,Z3560,Z7265,Z88⟩,⟨(R u20 Z980 20),Z4696,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1911,Z5503,Z1911,Z1911⟩,⟨(R u49 Z2707 49),Z6808,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3763,Z7445,(R u79 Z340 79)⟩,⟨(R (R Z1176 u88 88) u95 95),Z4834,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2084,Z5839,Z2084,Z2084⟩,⟨(R u113 Z2955 113),(R Z6906 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z531 15),Z4028,Z7667,(R u15 Z531 15)⟩,⟨Z1334,Z5001,Z1334,Z1334⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z6163 u118 118),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3101,(R Z7034 u118 118),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z742 79),Z4348,(R Z7765 u46 46),(R u79 Z742 79)⟩,⟨Z1525,(R Z5189 u78 78),Z1525,Z1525⟩,⟨(R u113 Z2528 113),(R (R Z6693 u46 46) u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3266 63),Z7139,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z141,Z3602,Z7297,Z141⟩,⟨Z1046,Z4738,Z1046,Z1046⟩,⟨(R u38 Z1943 38),Z5581,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2806,Z6828,Z2806,Z2806⟩⟩,⟨⟨Z392,Z3830,(R Z7488 u118 118),Z392⟩,⟨Z1241,Z4887,Z1241,Z1241⟩,⟨Z2130,Z5857,Z2130,Z2130⟩,⟨Z2989,Z6939,Z2989,Z2989⟩⟩,⟨⟨(R Z587 u44 44),Z4096,(R Z7694 u94 94),(R Z587 u44 44)⟩,⟨Z1376,Z5047,Z1376,Z1376⟩,⟨Z2328,Z6423,Z2328,Z2328⟩,⟨(R u63 Z3138 63),Z7062,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z4408,(R Z7812 u46 46),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5338,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2545 49),Z6728,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3319,(R (R Z7168 u46 46) u118 118),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3433,Z7217,(R u65 Z26 65)⟩,⟨Z910,Z4504,(R Z7850 u46 46),Z910⟩,⟨Z1817,Z5412,Z1817,Z1817⟩,⟨(R u49 Z2610 49),(R Z6753 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3680,(R Z7358 u46 46),(R u65 Z239 65)⟩,⟨Z1083,Z4785,Z1083,Z1083⟩,⟨Z2025,Z5651,Z2025,Z2025⟩,⟨Z2860,Z6863,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z452 65),Z3879,(R Z7608 u46 46),(R u65 Z452 65)⟩,⟨Z1288,(R Z4917 u78 78),Z1288,Z1288⟩,⟨Z2172,(R Z6015 u46 46),Z2172,Z2172⟩,⟨Z3015,(R (R Z6988 u46 46) u94 94),Z3015,Z3015⟩⟩,⟨⟨(R u15 Z622 15),(R Z4173 u78 78),(R Z7722 u94 94),(R u15 Z622 15)⟩,⟨(R u96 Z1427 96),(R Z5098 u78 78),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2401,(R Z6555 u46 46),Z2401,Z2401⟩,⟨(R Z3203 u46 46),Z7104,(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3517,(R (R Z7244 u46 46) u94 94),(R u1 Z44 1)⟩,⟨(R Z966 u84 84),Z4660,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u108 (R u100 Z1861 100) 108),Z5451,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R Z2668 u36 36),(R Z6775 u46 46),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z3719,Z7396,(R (R Z299 u78 78) u102 102)⟩,⟨(R (R Z1123 u88 88) u94 94),Z4809,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u100 Z2061 100),Z5823,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2912,(R Z6890 u94 94),Z2912,Z2912⟩⟩,⟨⟨Z495,(R Z3980 u78 78),(R Z7632 u118 118),Z495⟩,⟨Z1307,Z4965,Z1307,Z1307⟩,⟨(R Z2214 u44 44),(R Z6087 u46 46),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3063 127),Z7015,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z697 u46 46),Z4303,(R Z7746 u118 118),(R Z697 u46 46)⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z5169 u78 78),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u108 Z2492 108),(R Z6623 u118 118),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u63 Z3247 63),(R (R Z7124 u46 46) u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3574,Z7272,(R u1 Z101 1)⟩,⟨(R u20 Z984 20),Z4710,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R Z1920 u102 102),Z5508,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2738 113),(R Z6814 u46 46),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3771,Z7450,(R u79 Z346 79)⟩,⟨(R u24 (R u20 Z1183 20) 24),Z4846,(R u24 (R u20 Z1183 20) 24),(R u24 (R u20 Z1183 20) 24)⟩,⟨Z2096,Z5843,Z2096,Z2096⟩,⟨Z2965,Z6914,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z550 79),Z4040,Z7672,(R u79 Z550 79)⟩,⟨(R Z1340 u94 94),Z5033,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u108 (R u100 Z2282 100) 108),Z6203,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R u108 Z3111 108),Z7038,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z747 79),Z4356,Z7769,(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5313,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2532 113),Z6707,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3272 63),(R Z7148 u46 46),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3620,Z7329,(R u100 Z180 100)⟩,⟨Z1053,Z4745,Z1053,Z1053⟩,⟨Z1977,Z5586,Z1977,Z1977⟩,⟨(R u63 Z2815 63),(R (R Z6835 u46 46) u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z403 u88 88),Z3849,(R Z7579 u94 94),(R Z403 u88 88)⟩,⟨Z1259,Z4891,Z1259,Z1259⟩,⟨Z2135,Z5862,Z2135,Z2135⟩,⟨Z2994,Z6961,Z2994,Z2994⟩⟩,⟨⟨(R Z591 u44 44),Z4106,(R Z7698 u94 94),(R Z591 u44 44)⟩,⟨(R Z1390 u95 95),Z5053,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2339,Z6455,Z2339,Z2339⟩,⟨(R u127 Z3153 127),Z7069,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z811,Z4424,Z7816,Z811⟩,⟨(R u38 Z1729 38),Z5349,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u49 Z2549 49),Z6732,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3325,(R Z7172 u118 118),Z3325,Z3325⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34588 ok34588)
