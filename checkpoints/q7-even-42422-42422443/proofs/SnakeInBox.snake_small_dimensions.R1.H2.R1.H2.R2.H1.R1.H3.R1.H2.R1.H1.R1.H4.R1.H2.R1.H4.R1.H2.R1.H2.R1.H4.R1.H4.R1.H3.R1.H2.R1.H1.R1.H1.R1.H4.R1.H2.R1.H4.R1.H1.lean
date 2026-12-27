import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1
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
private def s35233 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8658067569) (lf 1004418177570586674) (lf 57349)) (node (lf 12416524455) (lf 927833893154439208) (lf 8117504231320823922724) (lf 12416524455)) (node (lf 129207314768011) (lf 6420223628153316507676) (lf 129207314768011) (lf 129207314768011)) (node (lf 1892547) (lf 954873077803057204) (lf 1892547) (lf 1892547))) (node (node (lf 13624270987) (lf 3162419) (lf 1044957722653294666) (lf 13624270987)) (node (lf 7583670313) (lf 138549404860468) (lf 9003056040948131495986) (lf 7583670313)) (node (lf 1080987069898670280) (lf 8043744272225569259548) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 9150666052578913616040) (lf 1117002666804346952) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 954848892909928580) (lf 3408215) (lf 7674674273965792755724) (lf 954848892909928580)) (node (lf 12416639145) (lf 1008923977362178134) (lf 945870276863344720) (lf 12416639145)) (node (lf 48934106488855) (lf 954855485617045544) (lf 48934106488855) (lf 48934106488855)) (node (lf 16846315699) (lf 9298239990318203011150) (lf 16846315699) (lf 16846315699))) (node (node (lf 778267) (lf 95668450910254) (lf 936830092259754004) (lf 778267)) (node (lf 1630403) (lf 963865983540641808) (lf 1630403) (lf 1630403)) (node (lf 53332555767837) (lf 7600959372857044434988) (lf 53332555767837) (lf 53332555767837)) (node (lf 1153058410315284712) (lf 1004413777510744084) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 1204363) (lf 3187075) (lf 107764756766780) (lf 1204363)) (node (lf 129204361732267) (lf 878301994438541356) (lf 8560136018197622521894) (lf 129204361732267)) (node (lf 100949364644900102929432590) (lf 7379472334386467536924) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15638241445) (lf 981897974504865844) (lf 15638241445) (lf 15638241445))) (node (node (lf 774704907278172292) (lf 3391803) (lf 1004423677276291154) (lf 774704907278172292)) (node (lf 8929061901273685835922) (lf 954870335869190202) (lf 990893079266000952) (lf 8929061901273685835922)) (node (lf 133605092925651) (lf 8264916056523206393896) (lf 133605092925651) (lf 133605092925651)) (node (lf 16175112365) (lf 8855419050058031251528) (lf 16175112365) (lf 16175112365))) (node (node (lf 12349259924) (lf 3318163) (lf 909804096448970764) (lf 12349259924)) (node (lf 103916399648923) (lf 1135039060579942512) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332287348809) (lf 9150539916047970631720) (lf 53332287348809) (lf 53332287348809)) (node (lf 112434676557187076642734132) (lf 9298167937122211463254) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1351843) (lf 109964249595920) (lf 7748380198661611896868) (lf 1351843)) (node (lf 98531217821735768226848834) (lf 954863182198259728) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 139103053766813) (lf 8265069181109560524844) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846315739) (lf 1004406082002976804) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 13221601413) (lf 3490065) (lf 122609506746448) (lf 13221601413)) (node (lf 4094009357) (lf 1135014320024813612) (lf 8560280133385698639910) (lf 4094009357)) (node (lf 1712209) (lf 1008892084880834588) (lf 1712209) (lf 1712209)) (node (lf 16040911015) (lf 1135043453861691444) (lf 16040911015) (lf 16040911015))) (node (node (lf 927837190347636870) (lf 3490121) (lf 1099005867393450088) (lf 927837190347636870)) (node (lf 64325255864341) (lf 1117002671837872200) (lf 936857587298205766) (lf 64325255864341)) (node (lf 48933972369429) (lf 819747494782468136) (lf 48933972369429) (lf 48933972369429)) (node (lf 16175194319) (lf 963886874261880908) (lf 16175194319) (lf 16175194319))) (node (node (lf 18143888187405) (lf 3309929) (lf 7674584206371291693076) (lf 18143888187405)) (node (lf 68723570860077) (lf 837761893560287248) (lf 68723570860077) (lf 68723570860077)) (node (lf 67626206978123) (lf 9298275998224501112872) (lf 67626206978123) (lf 67626206978123)) (node (lf 8121147447) (lf 1004400582834143244) (lf 8121147447) (lf 8121147447))) (node (node (lf 1026915284114751620) (lf 138551552344080) (lf 7748434241857140441124) (lf 1026915284114751620)) (node (lf 1646665) (lf 116553870311440) (lf 1646665) (lf 1646665)) (node (lf 1843423) (lf 9298239971626505338924) (lf 1843423) (lf 1843423)) (node (lf 16980598973) (lf 1004406082137194534) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 13355901063) (lf 3195173) (lf 945864779774967878) (lf 13355901063)) (node (lf 96218744414351) (lf 1116988376039227438) (lf 8560136024794692288562) (lf 96218744414351)) (node (lf 62127843418129) (lf 954848888547278876) (lf 62127843418129) (lf 62127843418129)) (node (lf 108807751488355205487591464) (lf 8265042167208377647162) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 7748434236364146507923) (lf 3178833) (lf 6272640659568023879692) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 981897981551394894) (lf 115461874974802) (lf 101717107957911)) (node (lf 134704470319253) (lf 9150404808059149271080) (lf 134704470319253) (lf 134704470319253)) (node (lf 16175145169) (lf 1117024657037197388) (lf 16175145169) (lf 16175145169))) (node (node (lf 103914386137229) (lf 3506553) (lf 7674674278363839266836) (lf 103914386137229)) (node (lf 139100905906333) (lf 94563100622864) (lf 139100905906333) (lf 139100905906333)) (node (lf 9224371956933029675162) (lf 927836086473228332) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 66528306077753) (lf 1004423672578670604) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 8486285992611741450374) (lf 1008913529384468508) (lf 8117414159328276348964) (lf 8486285992611741450374)) (node (lf 15638077641) (lf 1080980466318344208) (lf 15638077641) (lf 15638077641)) (node (lf 1153045214564942032) (lf 1080959575597350958) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 1007679) (lf 1004411579963850794) (lf 1007679) (lf 1007679))))) (node (node (node (node (lf 155659) (lf 8657969249) (lf 1098976173398679602) (lf 155659)) (node (lf 128105521160357) (lf 981891932425502760) (lf 990882084149723172) (lf 128105521160357)) (node (lf 1053962173196812426) (lf 7379454319987958022172) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1925283) (lf 1080973869248479284) (lf 1925283) (lf 1925283))) (node (node (lf 7453250302387237781643) (lf 3375413) (lf 1004418179583852624) (lf 7453250302387237781643)) (node (lf 1369155862459154472) (lf 107214598144054) (lf 891820490707484728) (lf 1369155862459154472)) (node (lf 63227757764691) (lf 9150593952646429409308) (lf 63227757764691) (lf 63227757764691)) (node (lf 2056427) (lf 8265069196502723313736) (lf 2056427) (lf 2056427))) (node (node (lf 1237127) (lf 3211609) (lf 909834886264209420) (lf 1237127)) (node (lf 16711622839) (lf 1008926174237950042) (lf 1098992666073038928) (lf 16711622839)) (node (lf 103367511432038939215052822) (lf 1080956277062467624) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528306159669) (lf 9298122900026426048596) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1826971) (lf 107213658325008) (lf 1044916484390453268) (lf 1826971)) (node (lf 1026937276696404162) (lf 1116988373152940048) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 68725718556749) (lf 8855337969871575646252) (lf 68725718556749) (lf 68725718556749)) (node (lf 1153058410315186360) (lf 1004418175557320724) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 1597587) (lf 3318163) (lf 1004418178241675324) (lf 1597587)) (node (lf 8633859947400709554314) (lf 107213927055404) (lf 936856485773312038) (lf 8633859947400709554314)) (node (lf 131405666967751) (lf 8043555121041219354652) (lf 131405666967751) (lf 131405666967751)) (node (lf 16443547845) (lf 963886874261880884) (lf 16443547845) (lf 16443547845))) (node (node (lf 774704907278172292) (lf 3277117) (lf 1099000918718709842) (lf 774704907278172292)) (node (lf 64325255864371) (lf 1080966176089964602) (lf 891820490975920188) (lf 64325255864371)) (node (lf 133605361377491) (lf 783718697629237288) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135039063198040236) (lf 9150593976835685220424) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 6107389979) (lf 3473761) (lf 936825694213242892) (lf 6107389979)) (node (lf 138001394393243) (lf 774704900767711248) (lf 138001394393243) (lf 138001394393243)) (node (lf 66526963769429) (lf 8855401018067335692328) (lf 66526963769429) (lf 66526963769429)) (node (lf 139104933028069) (lf 9150593986731289870426) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1351717) (lf 113262784528400) (lf 9002758795676143108132) (lf 1351717)) (node (lf 98531217821735768159698950) (lf 954865381221548048) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139103053717661) (lf 9150539918246993887276) (lf 139103053717661) (lf 139103053717661)) (node (lf 16846119099) (lf 1004413778584485924) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1105927) (lf 3375389) (lf 13154115672) (lf 1105927)) (node (lf 103915460059277) (lf 837765199141748782) (lf 107763548749866) (lf 103915460059277)) (node (lf 44535523155985) (lf 7379535384781250838556) (lf 44535523155985) (lf 44535523155985)) (node (lf 9076870068535266164902) (lf 7822320307239519846454) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3422724115) (lf 3260747) (lf 7674512144379207122956) (lf 3422724115)) (node (lf 64324987297813) (lf 116561319460940) (lf 1098987173883838534) (lf 64324987297813)) (node (lf 64327672078421) (lf 927833887449972776) (lf 64327672078421) (lf 64327672078421)) (node (lf 16040911055) (lf 1135023662652096588) (lf 16040911055) (lf 16040911055))) (node (node (lf 51131384569877) (lf 3482023) (lf 882796796362145812) (lf 51131384569877)) (node (lf 68723570810909) (lf 954855485616750608) (lf 68723570810909) (lf 68723570810909)) (node (lf 104576584825608357357961242) (lf 7379481350381815316524) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712130775) (lf 122608700981260) (lf 16712130775) (lf 16712130775))) (node (node (lf 56628540153895) (lf 878297595318222876) (lf 9002812838871671652388) (lf 56628540153895)) (node (lf 57730333810761) (lf 131948912148496) (lf 57730333810761) (lf 57730333810761)) (node (lf 1843297) (lf 1080959575597154350) (lf 1843297) (lf 1843297)) (node (lf 17249050813) (lf 1004413778718703654) (lf 17249050813) (lf 17249050813)))) (node (node (node (lf 1384581) (lf 3326245) (lf 990900776048754758) (lf 1384581)) (node (lf 96218677297294) (lf 107214597963828) (lf 945863685833375794) (lf 96218677297294)) (node (lf 62128917192721) (lf 1080949679992700956) (lf 62128917192721) (lf 62128917192721)) (node (lf 136904835915945) (lf 981886979388571706) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 46732801187861) (lf 3293521) (lf 8117315066942334484492) (lf 46732801187861)) (node (lf 135801968418983) (lf 1080977173353726030) (lf 127556503011416) (lf 135801968418983)) (node (lf 134704470204565) (lf 8264979106917989695528) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852679251) (lf 8265096221399022469198) (lf 7852679251) (lf 7852679251))) (node (node (lf 846763051944411276) (lf 3391869) (lf 8560136008302017871892) (lf 846763051944411276)) (node (lf 516143) (lf 981879282806915088) (lf 516143) (lf 516143)) (node (lf 53332555817045) (lf 1116987273641361452) (lf 53332555817045) (lf 53332555817045)) (node (lf 113643749955258445950943288) (lf 1099000914021089292) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 2751782949) (lf 1135014318951071772) (lf 909834887874822180) (lf 2751782949)) (node (lf 58829979623499) (lf 1008923970718318608) (lf 58829979623499) (lf 58829979623499)) (node (lf 942181) (lf 8265123225404600696878) (lf 942181) (lf 942181)) (node (lf 2105591) (lf 1004418177033715754) (lf 2105591) (lf 2105591))))) (node (node (node (node (lf 1138821) (lf 2105597) (lf 122608701341752) (lf 1138821)) (node (lf 1400875) (lf 1080971124227833896) (lf 9003001990056021557284) (lf 1400875)) (node (lf 51132458688525) (lf 8264898035527627112476) (lf 51132458688525) (lf 51132458688525)) (node (lf 8929278100447367282850) (lf 116553870311476) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 24740957921293) (lf 3359031) (lf 1004423677142073424) (lf 24740957921293)) (node (lf 63225878454323) (lf 1080963977066709046) (lf 990899682509815864) (lf 63225878454323)) (node (lf 63227623530515) (lf 6715389554328785485864) (lf 63227623530515) (lf 63227623530515)) (node (lf 16040943787) (lf 8043735289215570313288) (lf 16040943787) (lf 16040943787))) (node (node (lf 14429642899) (lf 3359067) (lf 990899679557025804) (lf 14429642899)) (node (lf 16711622825) (lf 1135026965952036954) (lf 1044950569250914386) (lf 16711622825)) (node (lf 1108007568553951430) (lf 8265069178910537269288) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528306044981) (lf 9298167936022699835476) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 122056126677134) (lf 107214061027344) (lf 6272640672762163413028) (lf 122056126677134)) (node (lf 1026937276495052932) (lf 113254932578320) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 105181121531399715726983244) (lf 954857684640301100) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 8389615723) (lf 1004423673115541524) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 2483134469) (lf 3178765) (lf 1044957721713770556) (lf 2483134469)) (node (lf 3020251173) (lf 981891932693938220) (lf 1098986072358944806) (lf 3020251173)) (node (lf 113813078204559) (lf 9297933718055750565916) (lf 113813078204559) (lf 113813078204559)) (node (lf 7047274567) (lf 1008923970718318644) (lf 7047274567) (lf 7047274567))) (node (node (lf 3154255887) (lf 3211591) (lf 127550328922200) (lf 3154255887)) (node (lf 29140480991253) (lf 109964249628744) (lf 1098986073835339836) (lf 29140480991253)) (node (lf 8929206034056162730178) (lf 783718699239850024) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 138554573095084) (lf 9298276015816687157320) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 14698127515) (lf 3162467) (lf 945832893468000268) (lf 14698127515)) (node (lf 1126003273486450842) (lf 927827290380009488) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 12691792317210438565960) (lf 8855419032465845207080) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 9298276040563618513108) (lf 9298276029010826690656) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 88255274378863047984037892) (lf 119859854393360) (lf 765702102512386084) (lf 88255274378863047984037892)) (node (lf 127008023060679) (lf 954873077803057168) (lf 127008023060679) (lf 127008023060679)) (node (lf 1135030266232520860) (lf 9150548925446248644652) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 14020102025499227619420) (lf 1004418176631062564) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 9666409167489918418951) (lf 3490077) (lf 127556503011423) (lf 9666409167489918418951)) (node (lf 12684992677) (lf 954870335063883822) (lf 6936804531906789441586) (lf 12684992677)) (node (lf 62128917192783) (lf 7822320292945868685340) (lf 62128917192783) (lf 62128917192783)) (node (lf 66528037642313) (lf 927841584031563830) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10403094675) (lf 3457357) (lf 6567779557548658819084) (lf 10403094675)) (node (lf 1499191) (lf 123158389325900) (lf 990902981850005578) (lf 1499191)) (node (lf 12544200349672429731860) (lf 1008898681950601256) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1974385) (lf 1135024762163740748) (lf 1974385) (lf 1974385))) (node (node (lf 85837127663781805736280084) (lf 3309941) (lf 6936777493816350752788) (lf 85837127663781805736280084)) (node (lf 12685107357) (lf 1080956277062172688) (lf 12685107357) (lf 12685107357)) (node (lf 121510733439131) (lf 7895990184446622285868) (lf 121510733439131) (lf 121510733439131)) (node (lf 16577781975) (lf 909804096918732812) (lf 16577781975) (lf 16577781975))) (node (node (lf 96218610196615) (lf 900809546141335580) (lf 8560118002699601379364) (lf 96218610196615)) (node (lf 114912455614661) (lf 963883575726948368) (lf 114912455614661) (lf 114912455614661)) (node (lf 106390194929471084095537232) (lf 7379535394676855488558) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 16980353213) (lf 122606687289382) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 2885787659) (lf 3162411) (lf 1098987168514957382) (lf 2885787659)) (node (lf 1071952929991475342) (lf 113262784528436) (lf 9002902918560800620594) (lf 1071952929991475342)) (node (lf 123709085573321) (lf 8265069172313467502620) (lf 123709085573321) (lf 123709085573321)) (node (lf 136905372803241) (lf 8265069188806141919290) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 83418980840616371454885892) (lf 3227987) (lf 882798994848563212) (lf 83418980840616371454885892)) (node (lf 1107986125593821334) (lf 981901280086278228) (lf 1099005865581510760) (lf 1107986125593821334)) (node (lf 1098995421161226388) (lf 900812289551695912) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7718199347) (lf 8855401038958056620110) (lf 7718199347) (lf 7718199347))) (node (node (lf 990895282651824268) (lf 3506557) (lf 945863683820109844) (lf 990895282651824268)) (node (lf 17181409464) (lf 1135001672419213328) (lf 17181409464) (lf 17181409464)) (node (lf 51133398294605) (lf 8264961094718503436332) (lf 51133398294605) (lf 51133398294605)) (node (lf 113643749955257345633878072) (lf 1004400583371014164) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 7046766631) (lf 92362466721827) (lf 1044942876696182820) (lf 7046766631)) (node (lf 99740291233317385855918146) (lf 1008926169741606928) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 106994141370981130044981282) (lf 9298239972726016966702) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056431) (lf 846774592856358962) (lf 2056431) (lf 2056431))))) (node (node (node (node (lf 1138823) (lf 17248952545) (lf 122607895248952) (lf 1138823)) (node (lf 90068884478223274941366282) (lf 1135014319756378152) (lf 9002812839971183280166) (lf 90068884478223274941366282)) (node (lf 44535523139655) (lf 6420241642551826022428) (lf 44535523139655) (lf 44535523139655)) (node (lf 7852564517) (lf 136347495530548) (lf 7852564517) (lf 7852564517))) (node (node (lf 80999653353768227677749252) (lf 3211577) (lf 1099000918584492112) (lf 80999653353768227677749252)) (node (lf 837769598262853778) (lf 1135014320695902262) (lf 8117504242315940200504) (lf 837769598262853778)) (node (lf 102158438002440724053245970) (lf 7600833269868454576168) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16980517099) (lf 8043744296414825070664) (lf 16980517099) (lf 16980517099))) (node (node (lf 1237141) (lf 3539291) (lf 7674737324360576057356) (lf 1237141)) (node (lf 94905178124558541550665770) (lf 1135030264486920288) (lf 1098999263142838360) (lf 94905178124558541550665770)) (node (lf 9076798001593970114710) (lf 7896161319033439420456) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 112434676557187077582389332) (lf 9150566962934502342742) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 303139) (lf 107214597963792) (lf 882796797435887652) (lf 303139)) (node (lf 43435608825863) (lf 131948911951888) (lf 43435608825863) (lf 43435608825863)) (node (lf 139103322218715) (lf 1116987273641558060) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980599027) (lf 1099000914557960212) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1351813) (lf 3326221) (lf 111063828521034) (lf 1351813)) (node (lf 24741897609229) (lf 1080958479508570156) (lf 8560226090190170095654) (lf 24741897609229)) (node (lf 8191291231262545068174) (lf 8855220867485170778140) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577798375) (lf 1080983764853276724) (lf 16577798375) (lf 16577798375))) (node (node (lf 13892706443) (lf 3342663) (lf 1044957723861254236) (lf 13892706443)) (node (lf 33538930286613) (lf 963880284506996808) (lf 1098981670956761148) (lf 33538930286613)) (node (lf 8929206034056095482002) (lf 8264925063722461151272) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7584210991) (lf 1008919572671742028) (lf 7584210991) (lf 7584210991))) (node (node (lf 14698111115) (lf 3342691) (lf 6567779561946705330196) (lf 14698111115)) (node (lf 33539064504365) (lf 774711497837576208) (lf 33539064504365) (lf 33539064504365)) (node (lf 12691900407449987481672) (lf 9150593959243499175976) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 1135041812513980628) (lf 1004384090159480844) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 774711505958748292) (lf 131954482479120) (lf 6936777502612443775012) (lf 774711505958748292)) (node (lf 7896134315035445444742) (lf 1080973869248479248) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 794719) (lf 8855446056262632734764) (lf 794719) (lf 794719)) (node (lf 14020088513050675216444) (lf 1098968476817285156) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1630343) (lf 3473695) (lf 909835982755938374) (lf 1630343)) (node (lf 1433647) (lf 981891932828155950) (lf 7748461271151486107698) (lf 1433647)) (node (lf 62127843418185) (lf 8855337961075482624028) (lf 62127843418185) (lf 62127843418185)) (node (lf 108807751488355205487820872) (lf 8265105215404137693238) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 14161207443) (lf 3440975) (lf 738667310608580620) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 138549404860492) (lf 114362363347024) (lf 93696104730989123407855638)) (node (lf 134705007206611) (lf 7379517376979811090472) (lf 134705007206611) (lf 134705007206611)) (node (lf 16175194345) (lf 1135026961187029068) (lf 16175194345) (lf 16175194345))) (node (node (lf 86322065875085) (lf 3408249) (lf 7748434233061047418900) (lf 86322065875085)) (node (lf 139100906021021) (lf 94561490010128) (lf 139100906021021) (lf 139100906021021)) (node (lf 138003407855819) (lf 9150368781461153497132) (lf 138003407855819) (lf 138003407855819)) (node (lf 2039929) (lf 945832893937762316) (lf 2039929) (lf 2039929))) (node (node (lf 100617059360903) (lf 954870333855924252) (lf 7453331372673524531236) (lf 100617059360903)) (node (lf 15638012103) (lf 1117005965339246608) (lf 15638012103) (lf 15638012103)) (node (lf 106390194929471083827036192) (lf 8855337970971087274030) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 1056863) (lf 1099000915765919782) (lf 1056863) (lf 1056863)))) (node (node (node (lf 10403029131) (lf 3359023) (lf 1004418179181199434) (lf 10403029131)) (node (lf 3154452497) (lf 123158389325876) (lf 9002956961756329164850) (lf 3154452497)) (node (lf 1080987069898670280) (lf 8265096193911231774748) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 9150666052579048063144) (lf 963880277192048712) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 117108525670547) (lf 3391829) (lf 9002776796880513089548) (lf 117108525670547)) (node (lf 66524279136297) (lf 1117009268907638868) (lf 936859779073704010) (lf 66524279136297)) (node (lf 48934106587207) (lf 8855337967672552390696) (lf 48934106587207) (lf 48934106587207)) (node (lf 16443662515) (lf 8855446074954330406990) (lf 16443662515) (lf 16443662515))) (node (node (lf 516129) (lf 3408255) (lf 1098986071150985236) (lf 516129)) (node (lf 581699) (lf 900815587817930768) (lf 581699) (lf 581699)) (node (lf 51133398229021) (lf 837764093791649836) (lf 51133398229021) (lf 51133398229021)) (node (lf 141303956283625) (lf 107762072412180) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 7046897705) (lf 837761900606865448) (lf 9002902910864219226148) (lf 7046897705)) (node (lf 99740291233317385788735498) (lf 1135030259721961488) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1876163) (lf 102259682132020) (lf 1876163) (lf 1876163)) (node (lf 1958111) (lf 891810589130145842) (lf 1958111) (lf 1958111)))))) (node (node (node (node (node (lf 155653) (lf 8658067553) (lf 122607492595762) (lf 155653)) (node (lf 128105521160359) (lf 927848736896958504) (lf 8560226089090658467876) (lf 128105521160359)) (node (lf 1053962173398212802) (lf 756690502795198492) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1892515) (lf 963880277192015924) (lf 1892515) (lf 1892515))) (node (node (lf 11476885643) (lf 3277107) (lf 1098989367538212938) (lf 11476885643)) (node (lf 7583670289) (lf 138551552344116) (lf 7674692312553558081592) (lf 7583670289)) (node (lf 131956429430984) (lf 8265105201110486532124) (lf 131956429430984) (lf 131956429430984)) (node (lf 1925227) (lf 1135017065582264392) (lf 1925227) (lf 1925227))) (node (node (lf 1237015) (lf 3424599) (lf 828739303156154380) (lf 1237015)) (node (lf 1515703) (lf 1080981571400237142) (lf 8117513262709334491216) (lf 1515703)) (node (lf 65426781003847) (lf 963862685006004264) (lf 65426781003847) (lf 65426781003847)) (node (lf 16309182643) (lf 8265105231896812109908) (lf 16309182643) (lf 16309182643))) (node (node (lf 86441664369572614215221262) (lf 89620666875920) (lf 8117504222524730900500) (lf 86441664369572614215221262)) (node (lf 1663171) (lf 981880382318559248) (lf 1663171) (lf 1663171)) (node (lf 68725987057741) (lf 7896107278036934131756) (lf 68725987057741) (lf 68725987057741)) (node (lf 9445854497302812360888) (lf 936830092729516052) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1335435) (lf 3219847) (lf 122608701374524) (lf 1335435)) (node (lf 102815948431499) (lf 878304193461829676) (lf 9002857875967457067046) (lf 102815948431499)) (node (lf 114912858300615) (lf 774704902915325980) (lf 114912858300615) (lf 114912858300615)) (node (lf 2007269) (lf 1008919572671742004) (lf 2007269) (lf 2007269))) (node (node (lf 85771370446980) (lf 3440955) (lf 1044950569250971730) (lf 85771370446980)) (node (lf 33538930286643) (lf 963877535123947578) (lf 1044936275599753272) (lf 33538930286643)) (node (lf 118211795902611) (lf 8855211866882985787432) (lf 118211795902611) (lf 118211795902611)) (node (lf 16980517037) (lf 9150566955237920948296) (lf 16980517037) (lf 16980517037))) (node (node (lf 1269787) (lf 3375457) (lf 8117477196528920117260) (lf 1269787)) (node (lf 138001394393267) (lf 1135043456478969976) (lf 138001394393267) (lf 138001394393267)) (node (lf 66526963769431) (lf 9298113868637915480104) (lf 66526963769431) (lf 66526963769431)) (node (lf 139104933028083) (lf 9150666042126304673878) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1368227) (lf 10939367440) (lf 747687704002871332) (lf 1368227)) (node (lf 98530627489893313900199942) (lf 1080963973643681808) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 139103322218709) (lf 8855364991469339918380) (lf 139103322218709) (lf 139103322218709)) (node (lf 16846315707) (lf 107763146154020) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 11074183301) (lf 3178773) (lf 115461875032146) (lf 11074183301)) (node (lf 33538124849165) (lf 95668450787374) (lf 9003001991155533185062) (lf 33538124849165)) (node (lf 44535523156041) (lf 1116978477548339228) (lf 44535523156041) (lf 44535523156041)) (node (lf 16577781959) (lf 7379535399074901999670) (lf 16577781959) (lf 16577781959))) (node (node (lf 5435957261) (lf 3162443) (lf 6051198665889813790732) (lf 5435957261)) (node (lf 33538661720085) (lf 1135017070347386952) (lf 945864786552963142) (lf 33538661720085)) (node (lf 64327672045651) (lf 837761893560385576) (lf 64327672045651) (lf 64327672045651)) (node (lf 16175194287) (lf 981901273039798348) (lf 16175194287) (lf 16175194287))) (node (node (lf 51129505521685) (lf 3342697) (lf 738671708655091732) (lf 51129505521685)) (node (lf 68723570860061) (lf 900812289282998288) (lf 68723570860061) (lf 68723570860061)) (node (lf 51133398212635) (lf 783720896652492844) (lf 51133398212635) (lf 51133398212635)) (node (lf 7986667575) (lf 1004403881369075724) (lf 7986667575) (lf 7986667575))) (node (node (lf 1368103) (lf 756694358065217564) (lf 801730899531415588) (lf 1368103)) (node (lf 48933703852103) (lf 117653516156944) (lf 48933703852103) (lf 48933703852103)) (node (lf 1827035) (lf 900815587817979950) (lf 1827035) (lf 1827035)) (node (lf 17249050869) (lf 107763280371750) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 13356032135) (lf 3227941) (lf 1004418178912763974) (lf 13356032135)) (node (lf 131403384971431) (lf 1116999921649516590) (lf 9002857882564526833714) (lf 131403384971431)) (node (lf 62128917192777) (lf 963856087936237596) (lf 62128917192777) (lf 62128917192777)) (node (lf 108807751488355205353373736) (lf 8855337977568157040698) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1220629) (lf 3211601) (lf 6567788564747913576460) (lf 1220629)) (node (lf 135802102669491) (lf 1008919577168183374) (lf 990907379896516690) (lf 135802102669491)) (node (lf 134705007206597) (lf 9297978760649094119464) (lf 134705007206597) (lf 134705007206597)) (node (lf 17248952529) (lf 1135039055815114828) (lf 17248952529) (lf 17248952529))) (node (node (lf 121506572181645) (lf 3187075) (lf 828743701202665492) (lf 121506572181645)) (node (lf 1135011022429847708) (lf 927836086473162768) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 9224371956933029609626) (lf 954857684640104492) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 66528305946681) (lf 1044912086343999500) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 8486322021408760414342) (lf 1080953531236483100) (lf 8560136017098110894116) (lf 8486322021408760414342)) (node (lf 1044949476249747652) (lf 1117009263874179088) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 140752589668560) (lf 1116988373153185838) (lf 140752589668560) (lf 140752589668560)) (node (lf 974959) (lf 1004413778987139114) (lf 974959) (lf 974959))))) (node (node (node (node (lf 286739) (lf 17249050873) (lf 1099000916571226162) (lf 286739)) (node (lf 15637749925) (lf 1008898686447255592) (lf 1044925280483475492) (lf 15637749925)) (node (lf 8634058124478159274122) (lf 756690504405811228) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1990851) (lf 1117002666804314164) (lf 1990851) (lf 1990851))) (node (node (lf 1155085) (lf 3391797) (lf 114355585351760) (lf 1155085)) (node (lf 1369155862324903952) (lf 954870335600754742) (lf 936856486981271608) (lf 1369155862324903952)) (node (lf 47834460741651) (lf 9298167905236374257692) (lf 47834460741651) (lf 47834460741651)) (node (lf 1925323) (lf 9150512912042392404040) (lf 1925323) (lf 1925323))) (node (node (lf 1499287) (lf 3277145) (lf 936856484028481548) (lf 1499287)) (node (lf 1515689) (lf 1008926176385433690) (lf 8560280156475442823248) (lf 1515689)) (node (lf 135804116164807) (lf 1116985074618302504) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727597867109) (lf 8265123246295321624660) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1237135) (lf 94568939094032) (lf 1098959680724205588) (lf 1237135)) (node (lf 954873085387358340) (lf 1135002771930857488) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 51132995575837) (lf 9150485875051465343020) (lf 51132995575837) (lf 51132995575837)) (node (lf 1153058410180968632) (lf 81370236518420) (lf 1153058410180968632) (lf 1153058410180968632)))) (node (node (node (lf 7158066364012550996100) (lf 3326211) (lf 122608163684412) (lf 7158066364012550996100)) (node (lf 8633913990596238000266) (lf 927848737165393964) (lf 945863685028069414) (lf 8633913990596238000266)) (node (lf 114912858267791) (lf 8264916049926136627228) (lf 114912858267791) (lf 114912858267791)) (node (lf 16443547813) (lf 1008922871206674484) (lf 16443547813) (lf 16443547813))) (node (node (lf 94568470126724) (lf 3350935) (lf 120952655151192) (lf 94568470126724)) (node (lf 33538661834789) (lf 1080971125435793466) (lf 936856487249707068) (lf 33538661834789)) (node (lf 120410953375891) (lf 6715398561528040243240) (lf 120410953375891) (lf 120410953375891)) (node (lf 131957100675244) (lf 9298167929425630068808) (lf 131957100675244) (lf 131957100675244))) (node (node (lf 10537361555) (lf 3490145) (lf 8117504218126684389388) (lf 10537361555)) (node (lf 102816351084699) (lf 783712100156669968) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526426865737) (lf 9150548923247225389096) (lf 66526426865737) (lf 66526426865737)) (node (lf 139104933028053) (lf 9298167939321234718810) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 29140078370853) (lf 116561319460880) (lf 6567806592340562624548) (lf 29140078370853)) (node (lf 118211393167559) (lf 1080966172666970128) (lf 118211393167559) (lf 118211393167559)) (node (lf 1135030266232520916) (lf 9298113870836938735660) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 9298289549712696230074) (lf 936838888822538276) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 4764852231) (lf 3391773) (lf 14966882392) (lf 4764852231)) (node (lf 12684992683) (lf 95668450983982) (lf 1044942877098836010) (lf 12684992683)) (node (lf 53331750412361) (lf 837755297698627612) (lf 53331750412361) (lf 53331750412361)) (node (lf 1908841) (lf 8265042165009354391606) (lf 1908841) (lf 1908841))) (node (node (lf 5570207763) (lf 3293515) (lf 9002677717688710758412) (lf 5570207763)) (node (lf 93091568025198314593337380) (lf 117660831105100) (lf 936859786321461322) (lf 93091568025198314593337380)) (node (lf 51133264076821) (lf 954855485616848936) (lf 51133264076821) (lf 51133264076821)) (node (lf 16040911023) (lf 981902372551442508) (lf 16040911023) (lf 16040911023))) (node (node (lf 51131384569869) (lf 3178869) (lf 8117315071340380995604) (lf 51131384569869)) (node (lf 68723570745373) (lf 963862685005709328) (lf 68723570745373) (lf 68723570745373)) (node (lf 104576584825608357357895706) (lf 783720898263105580) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712130743) (lf 891789696731439116) (lf 16712130743) (lf 16712130743))) (node (node (lf 88859811084653856798556166) (lf 107212853116956) (lf 6936804524210208047140) (lf 88859811084653856798556166)) (node (lf 1477229061658452038) (lf 136347495530512) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 53332555800657) (lf 1116988373152989230) (lf 53332555800657) (lf 53332555800657)) (node (lf 16980549853) (lf 1004417077253636134) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 1646725) (lf 3162407) (lf 1004423676470984774) (lf 1646725)) (node (lf 130853629149350) (lf 107214866432052) (lf 107764085620786) (lf 130853629149350)) (node (lf 101553901350691461298487368) (lf 1116978477548535836) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 136905372803301) (lf 1008908577555447866) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10182981046450943836164) (lf 3342673) (lf 8560036924712169029644) (lf 10182981046450943836164)) (node (lf 828762948696850582) (lf 1117005970372755534) (lf 134153572876376) (lf 828762948696850582)) (node (lf 1098999269653364932) (lf 8855274917277769089064) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7852679219) (lf 8855392031758801862734) (lf 7852679219) (lf 7852679219))) (node (node (lf 990878240020267148) (lf 3416479) (lf 9002857866071852417044) (lf 990878240020267148)) (node (lf 17248526521) (lf 1008900880973791248) (lf 17248526521) (lf 17248526521)) (node (lf 53332555817037) (lf 1135001672419278892) (lf 53332555817037) (lf 53332555817037)) (node (lf 113643749955258445950812216) (lf 1004392886789505044) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 31338833174565) (lf 774711505823563816) (lf 936856485639094308) (lf 31338833174565)) (node (lf 58829979639883) (lf 1080981565829988368) (lf 58829979639883) (lf 58829979639883)) (node (lf 876647) (lf 9298140893534214635566) (lf 876647) (lf 876647)) (node (lf 2105583) (lf 93464864423978) (lf 2105583) (lf 2105583))))) (node (node (node (node (lf 1204357) (lf 17249018097) (lf 1004411580903374904) (lf 1204357)) (node (lf 32438747504683) (lf 1116985077504344104) (lf 9003056033251550101540) (lf 32438747504683)) (node (lf 51132727140365) (lf 8855193845887406506012) (lf 51132727140365) (lf 51132727140365)) (node (lf 1876069) (lf 119852807847988) (lf 1876069) (lf 1876069))) (node (node (lf 42333143965709) (lf 3424567) (lf 1044949469739343952) (lf 42333143965709)) (node (lf 92487031301390908245950482) (lf 1080971125167358006) (lf 7674737348549831868472) (lf 92487031301390908245950482)) (node (lf 63228026216531) (lf 6862963506918730334248) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846250187) (lf 8265096218100487585864) (lf 16846250187) (lf 16846250187))) (node (node (lf 12282159239) (lf 3391835) (lf 1044942875085570060) (lf 12282159239)) (node (lf 1531963) (lf 1080987066810892384) (lf 9003002015344788996178) (lf 1531963)) (node (lf 999917328870719638) (lf 8855364989270316662824) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 66528305913909) (lf 9298276022413756923988) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 2214830097) (lf 10939170832) (lf 6567788577942053109796) (lf 2214830097)) (node (lf 1630279) (lf 116553870114832) (lf 1630279) (lf 1630279)) (node (lf 105180088500219139439820828) (lf 981879282807177260) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 8389615707) (lf 1044916484390510612) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 2483200005) (lf 3195149) (lf 1099000917242314812) (lf 2483200005)) (node (lf 4094009387) (lf 1008900880973791267) (lf 8560181054193896308774) (lf 4094009387)) (node (lf 131405532717199) (lf 7379481341585722294300) (lf 131405532717199) (lf 131405532717199)) (node (lf 7047274535) (lf 1080981565829988404) (lf 7047274535) (lf 7047274535))) (node (node (lf 5301739535) (lf 3227975) (lf 127558314950744) (lf 5301739535)) (node (lf 64324987412517) (lf 927851485340483656) (lf 9002947960054632546364) (lf 64324987412517)) (node (lf 8043744303020015894674) (lf 7600842277067709333544) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1957999) (lf 954876376337989708) (lf 1957999) (lf 1957999))) (node (node (lf 12550627475) (lf 3195235) (lf 9003001976861882023948) (lf 12550627475)) (node (lf 1126003273486385306) (lf 1008892084880637968) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 12691900407449987498068) (lf 9150566937645734903848) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 1135043461982863588) (lf 122606687084582) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 88255274414891845003001860) (lf 123156241842192) (lf 8560054952304818077732) (lf 88255274414891845003001860)) (node (lf 118210990497927) (lf 963880277192015888) (lf 118210990497927) (lf 118210990497927)) (node (lf 1135028616763703452) (lf 8265123224305089069100) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 14020102025499227619388) (lf 122606553071652) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 1171591) (lf 3522845) (lf 127558315704424) (lf 1171591)) (node (lf 11611185293) (lf 963865988708352046) (lf 882806693980209202) (lf 11611185293)) (node (lf 53331750412305) (lf 7896107269240841109532) (lf 53331750412305) (lf 53331750412305)) (node (lf 66528037642281) (lf 1008906378532192310) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 12013707411) (lf 3490125) (lf 6936714439023520940044) (lf 12013707411)) (node (lf 31339772796967) (lf 131952334995532) (lf 1044946177378549834) (lf 31339772796967)) (node (lf 102762974726248130400632852) (lf 1080956277062271016) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584211049) (lf 1008926169741606988) (lf 7584211049) (lf 7584211049))) (node (node (lf 85837127663781805736280076) (lf 3342709) (lf 882803393432010772) (lf 85837127663781805736280076)) (node (lf 16980091067) (lf 1116985074618007568) (lf 16980091067) (lf 16980091067)) (node (lf 138003542139083) (lf 8043564137036567134252) (lf 138003542139083) (lf 138003542139083)) (node (lf 16577781943) (lf 1004413776973873164) (lf 16577781943) (lf 16577781943))) (node (node (lf 127005338443943) (lf 900827138327379996) (lf 9002839860469435924516) (lf 127005338443943)) (node (lf 128106595147973) (lf 981897974504865808) (lf 128106595147973) (lf 128106595147973)) (node (lf 106389051217826615441096736) (lf 837765193303277614) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 9445872513900345000124) (lf 1004423674323501094) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 5033271307) (lf 3244331) (lf 1099000917913403462) (lf 5033271307)) (node (lf 3154485289) (lf 116561319460916) (lf 8117477217419641045042) (lf 3154485289)) (node (lf 132505178595529) (lf 9150512887853136592924) (lf 132505178595529) (lf 132505178595529)) (node (lf 132506789159081) (lf 8265105217603160948794) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10182981059645553156100) (lf 3277139) (lf 7674611223571009454092) (lf 10182981059645553156100)) (node (lf 1515577) (lf 1008922875703066708) (lf 8117504250012521594950) (lf 1515577)) (node (lf 9003002017000365523092) (lf 7822320299542938452008) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577896691) (lf 9150548944137946316878) (lf 16577896691) (lf 16577896691))) (node (node (lf 270363) (lf 3539325) (lf 107762072354836) (lf 270363)) (node (lf 2097340) (lf 95661001654288) (lf 2097340) (lf 2097340)) (node (lf 68725718605909) (lf 8855256905078282829868) (lf 68725718605909) (lf 68725718605909)) (node (lf 136905775554793) (lf 1004403881905946644) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3825541157) (lf 92369915904040) (lf 1098986072224727076) (lf 3825541157)) (node (lf 99739700883462732043010058) (lf 1080983764853276688) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1892581) (lf 900819985864507444) (lf 1892581) (lf 1892581)) (node (lf 2056415) (lf 1004406082942500914) (lf 2056415) (lf 2056415))))) (node (node (node (node (lf 1204359) (lf 2105585) (lf 1044936275599810616) (lf 1204359)) (node (lf 90068884532266470469812234) (lf 783720904101576748) (lf 7305739406784581795878) (lf 90068884532266470469812234)) (node (lf 61028197556295) (lf 774704901304713244) (lf 61028197556295) (lf 61028197556295)) (node (lf 1908965) (lf 138546787221556) (lf 1908965) (lf 1908965))) (node (node (lf 81000834017446539126980612) (lf 3277113) (lf 115455096979538) (lf 81000834017446539126980612)) (node (lf 1089973376620322978) (lf 900827140340645946) (lf 8560226100085774745656) (lf 1089973376620322978)) (node (lf 102158438020455122562727954) (lf 7822194198753371848744) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16175161517) (lf 8265105225299742343240) (lf 16175161517) (lf 16175161517))) (node (node (lf 12416376981) (lf 3178845) (lf 7748524300655548481548) (lf 12416376981)) (node (lf 94905178124558541550665754) (lf 1117024659922944112) (lf 9003056064037875679324) (lf 94905178124558541550665754)) (node (lf 53332287348821) (lf 8043735271623384268840) (lf 53332287348821) (lf 53332287348821)) (node (lf 112434676557187077582389300) (lf 9298140915524447191126) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 319523) (lf 102265520603152) (lf 7305658340891777351716) (lf 319523)) (node (lf 56630687899719) (lf 136347495333904) (lf 56630687899719) (lf 56630687899719)) (node (lf 123709890977949) (lf 1135001672419475500) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980599019) (lf 1004393987374891044) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1613957) (lf 3375377) (lf 122609104093258) (lf 1613957)) (node (lf 33538124898317) (lf 1080971124496269356) (lf 8560235097389424853030) (lf 33538124898317)) (node (lf 8781650092566125297806) (lf 900805692213329948) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15638257863) (lf 1080987063388209204) (lf 15638257863) (lf 15638257863))) (node (node (lf 11745222791) (lf 3375433) (lf 1098999263142862940) (lf 11745222791)) (node (lf 64325524332597) (lf 981894683016511560) (lf 8560280145480326545468) (lf 64325524332597)) (node (lf 1744981) (lf 8855220874082240544808) (lf 1744981) (lf 1744981)) (node (lf 7449731119) (lf 1080977167783411788) (lf 7449731119) (lf 7449731119))) (node (node (lf 14698373275) (lf 3178857) (lf 6936714443421567451156) (lf 14698373275)) (node (lf 33539064504349) (lf 783718697226534928) (lf 33539064504349) (lf 33539064504349)) (node (lf 1794139) (lf 9298167911833444024360) (lf 1794139) (lf 1794139)) (node (lf 1135043461982748884) (lf 1004392886252634124) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 1026915284316102818) (lf 136350381572112) (lf 882803394505752612) (lf 1026915284316102818)) (node (lf 8486430125394151096454) (lf 1117002666804314128) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 778331) (lf 9150593961442522431532) (lf 778331) (lf 778331)) (node (lf 14020102025498824769596) (lf 1099000915631702052) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 11208351879) (lf 3490079) (lf 1004413780866187334) (lf 11208351879)) (node (lf 3154468903) (lf 1008901984982138926) (lf 9002839868166017318962) (lf 3154468903)) (node (lf 44535388905489) (lf 9150485866255372320796) (lf 44535388905489) (lf 44535388905489)) (node (lf 108807751488355205487820840) (lf 9150566945342316298294) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 12013756563) (lf 3457359) (lf 8117306059743079727116) (lf 12013756563)) (node (lf 93696104730989123407757334) (lf 138551552344140) (lf 990906280384888912) (lf 93696104730989123407757334)) (node (lf 121510330785941) (lf 819747496258879528) (lf 121510330785941) (lf 121510330785941)) (node (lf 16175194321) (lf 1080987063388209228) (lf 16175194321) (lf 16175194321))) (node (node (lf 121506572230805) (lf 3424633) (lf 801722103438393364) (lf 121506572230805)) (node (lf 12684992669) (lf 819749693805658128) (lf 12684992669) (lf 12684992669)) (node (lf 120410684874907) (lf 9297942734051098345516) (lf 120410684874907) (lf 120410684874907)) (node (lf 66528440164409) (lf 1004418175020449804) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 127005875364007) (lf 963877533110681628) (lf 7674692301558441803812) (lf 127005875364007)) (node (lf 128107132035269) (lf 1135020364117164048) (lf 128107132035269) (lf 128107132035269)) (node (lf 141302345474257) (lf 9298059828740921819182) (lf 141302345474257) (lf 141302345474257)) (node (lf 1007735) (lf 1004406082405629994) (lf 1007735) (lf 1007735)))) (node (node (node (lf 11476770955) (lf 3211569) (lf 111057050468426) (lf 11476770955)) (node (lf 7583686697) (lf 131952334995508) (lf 1044932977064869938) (lf 7583686697)) (node (lf 123159329751240) (lf 8855392004271011168284) (lf 123159329751240) (lf 123159329751240)) (node (lf 8855486620552901755048) (lf 981894675969966152) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10537312389) (lf 3424597) (lf 7674647252368028483596) (lf 10537312389)) (node (lf 66524279119913) (lf 1135023667417153620) (lf 8117504252211544850506) (lf 66524279119913)) (node (lf 65426915254355) (lf 9150485872852442087464) (lf 65426915254355) (lf 65426915254355)) (node (lf 16577880275) (lf 9150593980134220103758) (lf 16577880275) (lf 16577880275))) (node (node (lf 778273) (lf 3441023) (lf 7453376399873705295892) (lf 778273)) (node (lf 614467) (lf 95662612267024) (lf 614467) (lf 614467)) (node (lf 68725718605853) (lf 8264979109117012951084) (lf 68725718605853) (lf 68725718605853)) (node (lf 141303956283577) (lf 122608701046804) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 101716168335525) (lf 878304193193394216) (lf 7748542328248197529636) (lf 101716168335525)) (node (lf 129207314800843) (lf 1117024657037197328) (lf 129207314800843) (lf 129207314800843)) (node (lf 1876131) (lf 1116994970222805044) (lf 1876131) (lf 1876131)) (node (lf 1153058960071049438) (lf 1004411580500721714) (lf 1153058960071049438) (lf 1153058960071049438)))))) (node (node (node (node (node (lf 548869) (lf 8658034801) (lf 990889780932476978) (lf 548869)) (node (lf 15637749927) (lf 954870334661230632) (lf 9002947946860493013028) (lf 15637749927)) (node (lf 981897982089117834) (lf 6715371533333206204444) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1990891) (lf 981894675969933364) (lf 1990891) (lf 1990891))) (node (node (lf 13624369291) (lf 3309875) (lf 1099000918181838922) (lf 13624369291)) (node (lf 7583637521) (lf 878304194132918326) (lf 846777890921480248) (lf 7583637521)) (node (lf 1728595) (lf 8265123215508996046876) (lf 1728595) (lf 1728595)) (node (lf 7181262891) (lf 7896134315027861192776) (lf 7181262891) (lf 7181262891))) (node (node (lf 5838921751) (lf 3490135) (lf 882808890453360652) (lf 5838921751)) (node (lf 16711622839) (lf 1117010368419266646) (lf 990906273405534288) (lf 16711622839)) (node (lf 47834326425623) (lf 981877083783921704) (lf 47834326425623) (lf 47834326425623)) (node (lf 9224480056519836713138) (lf 8855401042256591503444) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1269911) (lf 107212852920336) (lf 9002947938064399990804) (lf 1269911)) (node (lf 1728707) (lf 1008901980485435408) (lf 1728707) (lf 1728707)) (node (lf 53332555702301) (lf 8043681230626878980140) (lf 53332555702301) (lf 53332555702301)) (node (lf 1153058410315284664) (lf 1004417076045676564) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 1597579) (lf 3285391) (lf 1004411581171810364) (lf 1597579)) (node (lf 102816082649227) (lf 900814494413422636) (lf 891820489499525158) (lf 102816082649227)) (node (lf 131405666967755) (lf 7822194192156302082076) (lf 131405666967755) (lf 131405666967755)) (node (lf 1876165) (lf 1080977167783411764) (lf 1876165) (lf 1876165))) (node (node (lf 94567463469188) (lf 3506491) (lf 1044957723190165586) (lf 94567463469188)) (node (lf 31339638579237) (lf 981891933633462330) (lf 1098979471933505592) (lf 31339638579237)) (node (lf 133605361361107) (lf 9150359772062875484200) (lf 133605361361107) (lf 133605361361107)) (node (lf 16980418733) (lf 9298140907827865796680) (lf 16980418733) (lf 16980418733))) (node (node (lf 3959660571) (lf 3408225) (lf 9002920912068589207564) (lf 3959660571)) (node (lf 103916399583387) (lf 1135043458626453624) (lf 103916399583387) (lf 103916399583387)) (node (lf 66526426882121) (lf 8043744278822639026216) (lf 66526426882121) (lf 66526426882121)) (node (lf 136905641320661) (lf 9298239994716249522262) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1400995) (lf 13086851088) (lf 8117315080136474017828) (lf 1400995)) (node (lf 98531217785703672605851654) (lf 900822184887795728) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123709890928797) (lf 9150512896649229615148) (lf 123709890928797) (lf 123709890928797)) (node (lf 16846250203) (lf 122608701177892) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 13221666949) (lf 3277077) (lf 122609640964178) (lf 13221666949)) (node (lf 103915460059301) (lf 107214061076526) (lf 9003056034351061729318) (lf 103915460059301)) (node (lf 53331750412365) (lf 7379517370382741323804) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577781927) (lf 837769591349788726) (lf 16577781927) (lf 16577781927))) (node (node (lf 10035389081661512728588) (lf 3195211) (lf 6272559594774731063308) (lf 10035389081661512728588)) (node (lf 64325524299813) (lf 113260637044812) (lf 108864805208134) (lf 64325524299813)) (node (lf 51132995624981) (lf 900812289283096616) (lf 51132995624981) (lf 51132995624981)) (node (lf 16040943823) (lf 1008922871206674508) (lf 16040943823) (lf 16040943823))) (node (node (lf 33537050976269) (lf 3285391) (lf 8560027921910960783380) (lf 33537050976269)) (node (lf 33538661785629) (lf 92364077334544) (lf 33538661785629) (lf 33538661785629)) (node (lf 50033349713947) (lf 6715398563727063498796) (lf 50033349713947) (lf 50033349713947)) (node (lf 16712130803) (lf 1004406080392364044) (lf 16712130803) (lf 16712130803))) (node (node (lf 30239724216359) (lf 878294296783290396) (lf 8117369123332002562084) (lf 30239724216359)) (node (lf 57729796874311) (lf 119852807847952) (lf 57729796874311) (lf 57729796874311)) (node (lf 1827031) (lf 95662612316206) (lf 1827031) (lf 1827031)) (node (lf 141304224719069) (lf 122608701194278) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1384583) (lf 3260709) (lf 108858027212870) (lf 1384583)) (node (lf 131403384971407) (lf 1135002774548742190) (lf 891820490304831538) (lf 131403384971407)) (node (lf 53331750363153) (lf 981870486714155036) (lf 53331750363153) (lf 53331750363153)) (node (lf 136905372803303) (lf 9150485882748046737466) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 29139004465171) (lf 3244369) (lf 882796795825274892) (lf 29139004465171)) (node (lf 101717107859607) (lf 1008919579315667022) (lf 1098993770953605202) (lf 101717107859607)) (node (lf 121510330671253) (lf 7379535391378320605224) (lf 121510330671253) (lf 121510330671253)) (node (lf 1153054011731804368) (lf 1135043453861691468) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 121508719730837) (lf 3219847) (lf 7674692292762348781588) (lf 121508719730837)) (node (lf 516155) (lf 954857684640038928) (lf 516155) (lf 516155)) (node (lf 9224371956382669815962) (lf 1008900880973856812) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 66527500640313) (lf 1044957718492545036) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 8486322024707295297670) (lf 1080971123422527516) (lf 9002857874867945439268) (lf 8486322024707295297670)) (node (lf 50033081294923) (lf 1135023662652096528) (lf 50033081294923) (lf 50033081294923)) (node (lf 843877) (lf 1135002771931103278) (lf 843877) (lf 843877)) (node (lf 115457138689183988937637950) (lf 936842187357421610) (lf 115457138689183988937637950) (lf 115457138689183988937637950))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17249050865) (lf 1004406083345154104) (lf 77978150488493595035746308)) (node (lf 15637881001) (lf 1008913530189774888) (lf 1098968476817227812) (lf 15637881001)) (node (lf 51132727140427) (lf 7822176177757792567324) (lf 51132727140427) (lf 51132727140427)) (node (lf 1990819) (lf 1135017065582231604) (lf 1990819) (lf 1990819))) (node (node (lf 42332338626571) (lf 3424565) (lf 122609505861712) (lf 42332338626571)) (node (lf 1466419) (lf 963877534855512118) (lf 945863686236028984) (lf 1466419)) (node (lf 63228026200147) (lf 6420241649148895789096) (lf 63228026200147) (lf 63228026200147)) (node (lf 1925291) (lf 9298086864632337252424) (lf 1925291) (lf 1925291))) (node (node (lf 1761431) (lf 3293529) (lf 945863683283238924) (lf 1761431)) (node (lf 16711622825) (lf 1080983770423492698) (lf 9003002014245277368400) (lf 16711622825)) (node (lf 118211661586583) (lf 1134999473396219944) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727597867093) (lf 9150566961834990714964) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1826967) (lf 107213926793232) (lf 9003001981259928535060) (lf 1826967)) (node (lf 1026930679425286276) (lf 109955995041808) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 68725718556701) (lf 9298059827641410191404) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056315) (lf 122605479329812) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1089541) (lf 3350935) (lf 990895278490615868) (lf 1089541)) (node (lf 8633913991695749628042) (lf 954870334929666092) (lf 107763280314406) (lf 8633913991695749628042)) (node (lf 131405666967695) (lf 8855211860285916020764) (lf 131405666967695) (lf 131405666967695)) (node (lf 15369543845) (lf 1135023662652096564) (lf 15369543845) (lf 15369543845))) (node (node (lf 1171471) (lf 3547567) (lf 122610311200856) (lf 1171471)) (node (lf 33538661834773) (lf 1135014320964337722) (lf 945863686504464444) (lf 33538661834773)) (node (lf 133605092909203) (lf 6862972514117985091624) (lf 133605092909203) (lf 133605092909203)) (node (lf 138554573144236) (lf 9150666034429723279432) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 10537361547) (lf 3514795) (lf 8560226075896518934540) (lf 10537361547)) (node (lf 846779546229620890) (lf 900805692213133328) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 66526963769417) (lf 9298122875837170237480) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905641205973) (lf 9298276025712291807322) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 88253503491431971867082756) (lf 117660831105040) (lf 6936741473815424745508) (lf 88253503491431971867082756)) (node (lf 127007486189767) (lf 109956263641104) (lf 127007486189767) (lf 127007486189767)) (node (lf 1008927827197329564) (lf 8265105209906579554348) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2072701) (lf 1004417077119418404) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4764917767) (lf 3440925) (lf 120959433171036) (lf 4764917767)) (node (lf 11611234445) (lf 107214061273134) (lf 936842186887659562) (lf 11611234445)) (node (lf 62127843434569) (lf 900805692481929244) (lf 62127843434569) (lf 62127843434569)) (node (lf 66527500755017) (lf 8855337975369133785142) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5570453523) (lf 3342667) (lf 6125057699778824273932) (lf 5570453523)) (node (lf 93091568025198314593337364) (lf 119859854393420) (lf 945866985576218698) (lf 93091568025198314593337364)) (node (lf 64327403610133) (lf 963862685005807656) (lf 64327403610133) (lf 64327403610133)) (node (lf 16040714415) (lf 1008923970718318668) (lf 16040714415) (lf 16040714415))) (node (node (lf 85835946946058649289785356) (lf 3195253) (lf 8560036929110215540756) (lf 85835946946058649289785356)) (node (lf 11658900734476825231388) (lf 981877083783626768) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 121510733439179) (lf 7600842279266732589100) (lf 121510733439179) (lf 121510733439179)) (node (lf 16577880279) (lf 891789698409218060) (lf 16577880279) (lf 16577880279))) (node (node (lf 88859811120682653817520134) (lf 878301993364799516) (lf 7674674287159932289060) (lf 88859811120682653817520134)) (node (lf 12101532535098593321030) (lf 138546787221520) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 70925010313305) (lf 819750794793762862) (lf 70925010313305) (lf 70925010313305)) (node (lf 16980549821) (lf 945847187588923430) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 1646761) (lf 3260711) (lf 1044943972181205062) (lf 1646761)) (node (lf 130853629149326) (lf 109964249595956) (lf 1098986073164251186) (lf 130853629149326)) (node (lf 101553310987325458780586000) (lf 1134992876326453276) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132506789388489) (lf 1080966172667117626) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10182981059645553156114) (lf 3162451) (lf 6567806579146423091212) (lf 10182981059645553156114)) (node (lf 1107986675685277846) (lf 1135020368882270286) (lf 1044956072983199836) (lf 1107986675685277846)) (node (lf 990909030104334484) (lf 9150422822457658785832) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7986896979) (lf 8043744299713359953998) (lf 7986896979) (lf 7986896979))) (node (node (lf 990895282651873428) (lf 3441021) (lf 891820488291565588) (lf 990895282651873428)) (node (lf 1540280) (lf 1080958476085461008) (lf 1540280) (lf 1540280)) (node (lf 68725987057755) (lf 7379517379178834346028) (lf 68725987057755) (lf 68725987057755)) (node (lf 113643491687329514818043960) (lf 1004393986301149204) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 57727112241189) (lf 878296496611885096) (lf 945863684893851684) (lf 57727112241189)) (node (lf 50033081278475) (lf 1117010363385823248) (lf 50033081278475) (lf 50033081278475)) (node (lf 942183) (lf 8855446057362144362542) (lf 942183) (lf 942183)) (node (lf 2105567) (lf 1004423674591936554) (lf 2105567) (lf 2105567))))) (node (node (node (node (lf 1335429) (lf 17249018081) (lf 1004417078461595704) (lf 1335429)) (node (lf 32438613270539) (lf 1116999921246863400) (lf 6936741474914936373286) (lf 32438613270539)) (node (lf 1495245659191222346) (lf 9150341751067296202780) (lf 1495245659191222346) (lf 1495245659191222346)) (node (lf 7852597349) (lf 123151745384500) (lf 7852597349) (lf 7852597349))) (node (node (lf 42334217707533) (lf 3506487) (lf 1044957723055947856) (lf 42334217707533)) (node (lf 92487031319405306755432466) (lf 1116992774085738550) (lf 7748569360841078079544) (lf 92487031319405306755432466)) (node (lf 102158438020456222141603906) (lf 7379472340983537303592) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846250155) (lf 9150539933640156676168) (lf 16846250155) (lf 16846250155))) (node (node (lf 14429642887) (lf 3473755) (lf 1098986070614114316) (lf 14429642887)) (node (lf 33539064487979) (lf 1080987068958376032) (lf 9003056058540317540434) (lf 33539064487979)) (node (lf 1108007568553951382) (lf 9150512894450206359592) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727329300565) (lf 8265123247394833252438) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 6509830173) (lf 13086654480) (lf 6789149506826970382372) (lf 6509830173)) (node (lf 47834058006599) (lf 117653515960336) (lf 47834058006599) (lf 47834058006599)) (node (lf 105181121531399715726917660) (lf 1008900880974053420) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 8389615675) (lf 1044957719029415956) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1155205) (lf 3260685) (lf 108864805265478) (lf 1155205)) (node (lf 3020251149) (lf 1008900885470511148) (lf 8560199068592405823526) (lf 3020251149)) (node (lf 131405532684431) (lf 783712102170083356) (lf 131405532684431) (lf 131405532684431)) (node (lf 6912794663) (lf 1117010363385823284) (lf 6912794663) (lf 6912794663))) (node (node (lf 5301985295) (lf 3260743) (lf 134148203995224) (lf 5301985295)) (node (lf 64324987412501) (lf 927851487487967304) (lf 9002956967253887303740) (lf 64324987412501)) (node (lf 8929188018558074372242) (lf 7822203205952626606120) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7584211051) (lf 963883575726948428) (lf 7584211051) (lf 7584211051))) (node (node (lf 14698111123) (lf 3228003) (lf 6125057704176870785044) (lf 14698111123)) (node (lf 1126002723126591642) (lf 1080949679992307728) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 12691900403601495457864) (lf 9298140890235679752232) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 1135043461982863572) (lf 14966882367) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 88255274414894044026257412) (lf 123158389325840) (lf 9002776810074652622884) (lf 88255274414894044026257412)) (node (lf 127008023109831) (lf 981894675969933328) (lf 127008023109831) (lf 127008023109831)) (node (lf 1135030266232471708) (lf 8855419034664868462636) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 114852675792889672658288700) (lf 1004423674189283364) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1237127) (lf 3359007) (lf 134153572876383) (lf 1237127)) (node (lf 12684992653) (lf 963877534318641198) (lf 7305739413381651562546) (lf 12684992653)) (node (lf 62127843434513) (lf 8043681221830785957916) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129453998121) (lf 1080963973643862070) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 14161191059) (lf 3359055) (lf 882795696313630732) (lf 14161191059)) (node (lf 31339772796951) (lf 131954482479180) (lf 1098989372907094090) (lf 31339772796951)) (node (lf 12544308438262711230484) (lf 1116985074618105896) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 7584161873) (lf 1080983764853276748) (lf 7584161873) (lf 7584161873))) (node (node (lf 85837127663780156267462668) (lf 3252619) (lf 7305712375291212873748) (lf 85837127663780156267462668)) (node (lf 103916399599773) (lf 1134999473395925008) (lf 103916399599773) (lf 103916399599773)) (node (lf 121510733373595) (lf 8264925065921484406828) (lf 121510733373595) (lf 121510733373595)) (node (lf 16577650871) (lf 936825694683004940) (lf 16577650871) (lf 16577650871))) (node (node (lf 100616656707719) (lf 107212853313564) (lf 882808892063973412) (lf 100616656707719)) (node (lf 13490512069) (lf 1008919572671741968) (lf 13490512069) (lf 13490512069)) (node (lf 106390194929471084095537184) (lf 8855274920576303972398) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1056891) (lf 1044926379995160614) (lf 1056891) (lf 1056891)))) (node (node (node (lf 5033517067) (lf 3309867) (lf 936859779543466058) (lf 5033517067)) (node (lf 3154485265) (lf 117660831105076) (lf 8117504239017405317170) (lf 3154485265)) (node (lf 132506252353743) (lf 7896161312436369653788) (lf 132506252353743) (lf 132506252353743)) (node (lf 136904835670185) (lf 927851479636213832) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10537312403) (lf 3293523) (lf 765688908372852748) (lf 10537312403)) (node (lf 31339772813353) (lf 1008922877850550356) (lf 8560226107782356140102) (lf 31339772813353)) (node (lf 1098999269653250196) (lf 7896107275837910876200) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16846332147) (lf 8265123242996786741326) (lf 16846332147) (lf 16846332147))) (node (node (lf 270359) (lf 3359103) (lf 990899680093896724) (lf 270359)) (node (lf 2097336) (lf 819750793317302288) (lf 2097336) (lf 2097336)) (node (lf 51133398294557) (lf 9297978762848117375020) (lf 51133398294557) (lf 51133398294557)) (node (lf 136905775554745) (lf 846758100181942292) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 7046766629) (lf 92363473453096) (lf 7453376408669798318116) (lf 7046766629)) (node (lf 99740291179273090748661770) (lf 1080987063388209168) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1925349) (lf 1116992771199516724) (lf 1925349) (lf 1925349)) (node (lf 2023663) (lf 107764085678130) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 1335431) (lf 2105569) (lf 1098979471933562936) (lf 1335431)) (node (lf 102816082665643) (lf 878297596391964716) (lf 8560118003799113007142) (lf 102816082665643)) (node (lf 43435743043599) (lf 6715389547731715719196) (lf 43435743043599) (lf 43435743043599)) (node (lf 16443580645) (lf 954876376337989684) (lf 16443580645) (lf 16443580645))) (node (node (lf 81000834017453136196747268) (lf 3326265) (lf 122609640079442) (lf 81000834017453136196747268)) (node (lf 1089971177395601554) (lf 107214866579514) (lf 9002947957855609290808) (lf 1089971177395601554)) (node (lf 102158438020456222074355730) (lf 7895981175048344272936) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16980467885) (lf 9150548940839411433544) (lf 16980467885) (lf 16980467885))) (node (node (lf 1515671) (lf 3244381) (lf 891789697939456012) (lf 1515671)) (node (lf 94905178124558541550600218) (lf 1117024662070427760) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 48934106603593) (lf 8265096200508301541416) (lf 48934106603593) (lf 48934106603593)) (node (lf 112434676557187077582258228) (lf 8855446079352376918102) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 352291) (lf 107214866432016) (lf 7453232293481722200100) (lf 352291)) (node (lf 47833655336967) (lf 900819985864507408) (lf 47833655336967) (lf 47833655336967)) (node (lf 139103053766869) (lf 7896134299634698403884) (lf 139103053766869) (lf 139103053766869)) (node (lf 16980599003) (lf 1004400584444756004) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 10000375941) (lf 3408145) (lf 114362363281471) (lf 10000375941)) (node (lf 4094009381) (lf 1116987276527599660) (lf 1044926379995103270) (lf 4094009381)) (node (lf 8781650092566125265038) (lf 85767007666204) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15638257831) (lf 1117015860944044084) (lf 15638257831) (lf 15638257831))) (node (node (lf 13892706439) (lf 3424585) (lf 1099000919389798492) (lf 13892706439)) (node (lf 31339638464533) (lf 1008916278633300040) (lf 9003056046445689634876) (lf 31339638464533)) (node (lf 51133264076883) (lf 9150368779262130241576) (lf 51133264076883) (lf 51133264076883)) (node (lf 16175194347) (lf 1117005965339246668) (lf 16175194347) (lf 16175194347))) (node (node (lf 8043618171440365453450) (lf 3211625) (lf 882795696850501652) (lf 8043618171440365453450)) (node (lf 68723570860085) (lf 92362466721808) (lf 68723570860085) (lf 68723570860085)) (node (lf 51133398278219) (lf 9150666016837537234984) (lf 51133398278219) (lf 51133398278219)) (node (lf 2023543) (lf 1004393985764278284) (lf 2023543) (lf 2023543))) (node (node (lf 8412490009117514285188) (lf 136352529055760) (lf 7305712384087305895972) (lf 8412490009117514285188)) (node (lf 8486466154191170060422) (lf 1135017065582231568) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 778327) (lf 9298167914032467279916) (lf 778327) (lf 778327)) (node (lf 16980599029) (lf 1004400584578973734) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 13355835527) (lf 3522847) (lf 936857580520210502) (lf 13355835527)) (node (lf 7449468971) (lf 1008913530592428078) (lf 7674692309255023198258) (lf 7449468971)) (node (lf 62128917192781) (lf 9298059818845317169180) (lf 62128917192781) (lf 62128917192781)) (node (lf 108807456308923179341512744) (lf 900822185156345914) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14161240211) (lf 3490127) (lf 8560027917512914272268) (lf 14161240211)) (node (lf 93696104730988573316399126) (lf 954876383787122766) (lf 1044949475913433168) (lf 93696104730988573316399126)) (node (lf 134704470319301) (lf 8264961092519480180776) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507192074449) (lf 1117015860944044108) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 103914386186381) (lf 3449251) (lf 8560090972305744085012) (lf 103914386186381)) (node (lf 16980091053) (lf 837764092583575568) (lf 16980091053) (lf 16980091053)) (node (lf 9224371956933029675210) (lf 900814488306352172) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 70926621122649) (lf 76972190007308) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 6715398561535624495238) (lf 981891931620196380) (lf 7748479277853414228004) (lf 6715398561535624495238)) (node (lf 14027399365) (lf 963886874261880848) (lf 14027399365) (lf 14027399365)) (node (lf 123709958095056) (lf 981880382318805038) (lf 123709958095056) (lf 123709958095056)) (node (lf 1007727) (lf 107763548807210) (lf 1007727) (lf 1007727)))) (node (node (node (lf 13624254603) (lf 3244337) (lf 122609103208522) (lf 13624254603)) (node (lf 7583686673) (lf 131954482479156) (lf 1098976173398622258) (lf 7583686673)) (node (lf 131955422773448) (lf 9150539909450900865052) (lf 131955422773448) (lf 131955422773448)) (node (lf 9150634525732254580904) (lf 1008916274136842312) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 14295474325) (lf 3490133) (lf 8117369110137863028748) (lf 14295474325)) (node (lf 11511308765289750364200) (lf 981902379597906006) (lf 8117513259410799607882) (lf 11511308765289750364200)) (node (lf 48934106587159) (lf 9298059825442386935848) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577880243) (lf 9298167932724164952142) (lf 16577880243) (lf 16577880243))) (node (node (lf 221207) (lf 3506559) (lf 9002902902068126203924) (lf 221207)) (node (lf 680003) (lf 927837185984806928) (lf 680003) (lf 680003)) (node (lf 53332555767885) (lf 8855274919476792344620) (lf 53332555767885) (lf 53332555767885)) (node (lf 136905641238713) (lf 891794096455729172) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 11342766245) (lf 92369916100648) (lf 8560199067492894195748) (lf 11342766245)) (node (lf 120410416439435) (lf 1135039055815114768) (lf 120410416439435) (lf 120410416439435)) (node (lf 1925351) (lf 109956263641140) (lf 1925351) (lf 1925351)) (node (lf 2105473) (lf 1004413779524010034) (lf 2105473) (lf 2105473)))))) (node (node (node (node (node (lf 155655) (lf 8658034785) (lf 1004423675128807474) (lf 155655)) (node (lf 12416524453) (lf 963877533915988008) (lf 8560235096289913225252) (lf 12416524453)) (node (lf 1053955576127045770) (lf 6862945485923151052828) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1925315) (lf 1008916274136809524) (lf 1925315) (lf 1925315))) (node (node (lf 13624500363) (lf 3326259) (lf 945870277333106768) (lf 13624500363)) (node (lf 1369119578441187344) (lf 900827140072210486) (lf 9002857885863061717048) (lf 1369119578441187344)) (node (lf 50033618231379) (lf 9298140883638609985564) (lf 50033618231379) (lf 50033618231379)) (node (lf 1958123) (lf 8043708267617806041160) (lf 1958123) (lf 1958123))) (node (node (lf 1237139) (lf 3178841) (lf 891820487754694668) (lf 1237139)) (node (lf 12416639145) (lf 1135024766928781398) (lf 1044949469739286608) (lf 12416639145)) (node (lf 103367511432038939215151126) (lf 1008898681950797864) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007157) (lf 9150548947436481200212) (lf 2007157) (lf 2007157))) (node (node (lf 1269903) (lf 92369915805712) (lf 990873288056700948) (lf 1269903)) (node (lf 117111478853765) (lf 1080959575597105168) (lf 117111478853765) (lf 117111478853765)) (node (lf 68725987057693) (lf 8265042159511796252716) (lf 68725987057693) (lf 68725987057693)) (node (lf 1121531563521933496) (lf 945837291984273428) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1335443) (lf 3293443) (lf 1004413780195098684) (lf 1335443)) (node (lf 8633913991695816810658) (lf 900827139401121836) (lf 909834888009039910) (lf 8633913991695816810658)) (node (lf 114912858300559) (lf 7895981168451274506268) (lf 114912858300559) (lf 114912858300559)) (node (lf 1876133) (lf 1117005965339246644) (lf 1876133) (lf 1876133))) (node (node (lf 94568470126730) (lf 3522875) (lf 1098993765584724050) (lf 94568470126730)) (node (lf 31339638579221) (lf 1008913531397734458) (lf 9003056044246666379320) (lf 31339638579221)) (node (lf 120410819158163) (lf 9297933724652820332584) (lf 120410819158163) (lf 120410819158163)) (node (lf 138554573144292) (lf 8855446071655795523656) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 6107144219) (lf 3440993) (lf 7748569336651822268428) (lf 6107144219)) (node (lf 138001394393259) (lf 756690501989793808) (lf 138001394393259) (lf 138001394393259)) (node (lf 53332287332425) (lf 8265105207707556298792) (lf 53332287332425) (lf 53332287332425)) (node (lf 139104664576213) (lf 8855446081551400173658) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1466531) (lf 113260637044752) (lf 8560036937906308562980) (lf 1466531)) (node (lf 98531217821732469624815622) (lf 102259682131984) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139103322218653) (lf 8855392013067104190508) (lf 139103322218653) (lf 139103322218653)) (node (lf 16846250171) (lf 1004411579561197604) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 13221798021) (lf 3293461) (lf 13154058303) (lf 13221798021)) (node (lf 11611234469) (lf 819750800632234030) (lf 936856486041747498) (lf 11611234469)) (node (lf 62127843434573) (lf 819740899189112860) (lf 62127843434573) (lf 62127843434573)) (node (lf 15503777959) (lf 900819986133090358) (lf 15503777959) (lf 15503777959))) (node (node (lf 1204243) (lf 3244363) (lf 882786900220477452) (lf 1204243)) (node (lf 64325524299797) (lf 113262784528460) (lf 1044943978355294278) (lf 64325524299797)) (node (lf 64327135158293) (lf 92364077432872) (lf 64327135158293) (lf 64327135158293)) (node (lf 16040943791) (lf 1117009263874179148) (lf 16040943791) (lf 16040943791))) (node (node (lf 51129237020685) (lf 3457393) (lf 9002749779680795328532) (lf 51129237020685)) (node (lf 68723570810925) (lf 927833887449874448) (lf 68723570810925) (lf 68723570810925)) (node (lf 104575551798932480008470554) (lf 6862972516317008347180) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16712130791) (lf 107761535541260) (lf 16712130791) (lf 16712130791))) (node (node (lf 30239321546759) (lf 783715955829489692) (lf 8560090981101837107236) (lf 30239321546759)) (node (lf 57730333745223) (lf 123151745384464) (lf 57730333745223) (lf 57730333745223)) (node (lf 1827023) (lf 954858784151732270) (lf 1827023) (lf 1827023)) (node (lf 17249050845) (lf 1004411579695415334) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 1646727) (lf 3309861) (lf 122608834773062) (lf 1646727)) (node (lf 131403384938639) (lf 1135014320159031342) (lf 936856486578618418) (lf 131403384938639)) (node (lf 62127843385361) (lf 1008892084881031196) (lf 62127843385361) (lf 62127843385361)) (node (lf 132506789404873) (lf 9298059835337991585850) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 29139004465157) (lf 3260753) (lf 7674593209172499939340) (lf 29139004465157)) (node (lf 135802102669479) (lf 1080977171206242382) (lf 120959433146456) (lf 135802102669479)) (node (lf 134705007206549) (lf 837761894768394280) (lf 134705007206549) (lf 134705007206549)) (node (lf 1990771) (lf 7896161339924160348238) (lf 1990771) (lf 1990771))) (node (node (lf 121508719730829) (lf 3375485) (lf 846758099712180244) (lf 121508719730829)) (node (lf 516151) (lf 963864884028997648) (lf 516151) (lf 516151)) (node (lf 1810525) (lf 1080958476085526572) (lf 1810525) (lf 1810525)) (node (lf 113643749955258445950943320) (lf 1098955282677751820) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1384489) (lf 1116999920441557020) (lf 891820489365307428) (lf 1384489)) (node (lf 58829174317131) (lf 981902372551442448) (lf 58829174317131) (lf 58829174317131)) (node (lf 876645) (lf 8855401021365870575662) (lf 876645) (lf 876645)) (node (lf 2105595) (lf 945849386612178986) (lf 2105595) (lf 2105595))))) (node (node (node (node (lf 1106053) (lf 17249050849) (lf 107764488331320) (lf 1106053)) (node (lf 1044936279962468516) (lf 1080956280485314600) (lf 8560280132286187012132) (lf 1044936279962468516)) (node (lf 44535388921869) (lf 8043537106642709839900) (lf 44535388921869) (lf 44535388921869)) (node (lf 1597603) (lf 113254932774964) (lf 1597603) (lf 1597603))) (node (node (lf 42332338626565) (lf 3506485) (lf 990906273606893648) (lf 42332338626565)) (node (lf 32439284441139) (lf 1008913531129298998) (lf 107764488273976) (lf 32439284441139)) (node (lf 50033483997203) (lf 774711498374479912) (lf 50033483997203) (lf 50033483997203)) (node (lf 16040943819) (lf 7896161336625625464904) (lf 16040943819) (lf 16040943819))) (node (node (lf 12282159251) (lf 3342681) (lf 107761535483916) (lf 12282159251)) (node (lf 2039993) (lf 1117012567442522202) (lf 9003056057440805912656) (lf 2039993)) (node (lf 135804116164759) (lf 7822347321140702724136) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727597867061) (lf 9150593983432754987092) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1826959) (lf 95668450738192) (lf 9003056024455457079316) (lf 1826959)) (node (lf 8412670170696942895236) (lf 5100699664) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 68725718491165) (lf 927836086473424940) (lf 68725718491165) (lf 68725718491165)) (node (lf 8389615731) (lf 990873288258060308) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 1409392645) (lf 3457287) (lf 1004423675799896124) (lf 1409392645)) (node (lf 1417261) (lf 963877534184423468) (lf 1044942876830400550) (lf 1417261)) (node (lf 131405532717255) (lf 9150359765465805717532) (lf 131405532717255) (lf 131405532717255)) (node (lf 1892455) (lf 981902372551442484) (lf 1892455) (lf 1892455))) (node (node (lf 1140973575) (lf 3162439) (lf 127550328864831) (lf 1140973575)) (node (lf 64325524299827) (lf 109962102145096) (lf 107764756709436) (lf 64325524299827)) (node (lf 133605361344659) (lf 7379481348182792060968) (lf 133605361344659) (lf 133605361344659)) (node (lf 138554170441900) (lf 9298239987019668127816) (lf 138554170441900) (lf 138554170441900))) (node (node (lf 12550643867) (lf 3539297) (lf 9002947933666353479692) (lf 12550643867)) (node (lf 1126003273486450858) (lf 85767007469584) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 103972048137830297584173128) (lf 8265123222106065813544) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 139104664461525) (lf 9150666047623862812768) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 88255274414894044227608610) (lf 119857706909712) (lf 882798996459175972) (lf 88255274414894044227608610)) (node (lf 113812943986823) (lf 927851479636181008) (lf 113812943986823) (lf 113812943986823)) (node (lf 9298167940976811344028) (lf 8855401020266358947884) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 68727329235005) (lf 945846088077295652) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 4765048839) (lf 3473693) (lf 122610312052828) (lf 4765048839)) (node (lf 103915460010125) (lf 927848737299611694) (lf 1098971775352111146) (lf 103915460010125)) (node (lf 44535523123217) (lf 7600959364060951412764) (lf 44535523123217) (lf 44535523123217)) (node (lf 66527500738633) (lf 9298059833138968330294) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10134659219) (lf 3391821) (lf 6272631652368769122316) (lf 10134659219)) (node (lf 93091568025198314593222676) (lf 123156241842252) (lf 111063828463690) (lf 93091568025198314593222676)) (node (lf 64327672045589) (lf 981877083783725096) (lf 64327672045589) (lf 64327672045589)) (node (lf 8855513644349823500462) (lf 1117010363385823308) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 85837127537679366701088780) (lf 3277173) (lf 6789203541226405904404) (lf 85837127537679366701088780)) (node (lf 12685107373) (lf 1008898681950502928) (lf 12685107373) (lf 12685107373)) (node (lf 138003542139091) (lf 7822203208151649861676) (lf 138003542139091) (lf 138003542139091)) (node (lf 16577880247) (lf 1004411577950584844) (lf 16577880247) (lf 16577880247))) (node (node (lf 100617059377319) (lf 878304192388087836) (lf 8117396144929766834212) (lf 100617059377319)) (node (lf 1477237858288402505) (lf 954876376337989648) (lf 1477237858288402505) (lf 1477237858288402505)) (node (lf 53332555800609) (lf 8855256906177794457646) (lf 53332555800609) (lf 53332555800609)) (node (lf 139104664395965) (lf 1004418176765280294) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 109962438164612) (lf 3309863) (lf 1044957722384859206) (lf 109962438164612)) (node (lf 130853629116558) (lf 13086851124) (lf 8117459203021131530290) (lf 130853629116558)) (node (lf 101553901350691461298454544) (lf 7896134290838605381660) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 136905372803273) (lf 1116994970222952506) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10182981059645083369476) (lf 3195219) (lf 6936741460621285212172) (lf 10182981059645083369476)) (node (lf 1107986675685179542) (lf 963886881576763476) (lf 1098999268511744092) (lf 1107986675685179542)) (node (lf 1098999269653364884) (lf 9297996775047603634216) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8255332435) (lf 8265105228598277226574) (lf 8255332435) (lf 8255332435))) (node (node (lf 990895282651873420) (lf 3473789) (lf 936856484565352468) (lf 990895282651873420)) (node (lf 17181409464) (lf 1116987273641295888) (lf 17181409464) (lf 17181409464)) (node (lf 53332555816989) (lf 819749695282135084) (lf 53332555816989) (lf 53332555816989)) (node (lf 113643749955258445145505848) (lf 1004396185324437524) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 3825541159) (lf 783718705078321192) (lf 107763146096676) (lf 3825541159)) (node (lf 58829979607051) (lf 1135024762163740688) (lf 58829979607051) (lf 58829979607051)) (node (lf 942187) (lf 9150666020136072118318) (lf 942187) (lf 942187)) (node (lf 2056439) (lf 1004403883919212594) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 1597573) (lf 2105593) (lf 1004418177973239864) (lf 1597573)) (node (lf 58827831877675) (lf 1134999476013858856) (lf 8560090982201348735014) (lf 58827831877675)) (node (lf 1495245659191222284) (lf 9297915703657241051164) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 7047258149) (lf 131948912148532) (lf 7047258149) (lf 7047258149))) (node (node (lf 42334217805837) (lf 3522871) (lf 1098992666073096272) (lf 42334217805837)) (node (lf 133603213598867) (lf 1116999922186387510) (lf 936849883469054008) (lf 133603213598867)) (node (lf 102157552558725185994768402) (lf 774711499985092648) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 15772246187) (lf 9298113886230101524552) (lf 15772246187) (lf 15772246187))) (node (node (lf 14429905047) (lf 3490139) (lf 7453376395475658784780) (lf 14429905047)) (node (lf 94902964506261946789871642) (lf 1117015865977405536) (lf 1044956066809086040) (lf 94902964506261946789871642)) (node (lf 1108007568553853078) (lf 9298086847040151207976) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68727329169461) (lf 8855419057754612645974) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 6509830161) (lf 100066497314832) (lf 6936723459416915230756) (lf 6509830161)) (node (lf 56630151028807) (lf 123151745187856) (lf 56630151028807) (lf 56630151028807)) (node (lf 123709890978005) (lf 1080958476085723180) (lf 123709890978005) (lf 123709890978005)) (node (lf 8255135803) (lf 1098959680724262932) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 1220741) (lf 3293453) (lf 122608835657798) (lf 1220741)) (node (lf 33538124898341) (lf 1008913530458210348) (lf 8117504232420335550502) (lf 33538124898341)) (node (lf 8781650092566125297862) (lf 7822203199355556839452) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040927463) (lf 1008926169741606964) (lf 16040927463) (lf 16040927463))) (node (node (lf 11745222795) (lf 3293511) (lf 134155384815704) (lf 11745222795)) (node (lf 33538930286629) (lf 954873085252239432) (lf 990895278289256508) (lf 33538930286629)) (node (lf 8929206032956583854226) (lf 7895990182247599030312) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7584211023) (lf 981897974504865868) (lf 7584211023) (lf 7584211023))) (node (node (lf 12550627467) (lf 3309923) (lf 6272631656766815633428) (lf 12550627467)) (node (lf 1548349) (lf 1116978477548142608) (lf 1548349) (lf 1548349)) (node (lf 12691900407449987498056) (lf 8855446054063609479208) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1117027414004498644) (lf 122608834625599) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 125905692598437) (lf 131952334995472) (lf 6789203550022498926628) (lf 125905692598437)) (node (lf 8486466157489772093634) (lf 1008916274136809488) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1826911) (lf 9298140892434703007788) (lf 1826911) (lf 1826911)) (node (lf 14020102025499227422780) (lf 1044957720103157796) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 1368199) (lf 3408159) (lf 134155385471092) (lf 1368199)) (node (lf 846771849111306380) (lf 981880387217866798) (lf 7674674294856513683506) (lf 846771849111306380)) (node (lf 53331750395977) (lf 8265042150715703230492) (lf 53331750395977) (lf 53331750395977)) (node (lf 66527500509225) (lf 1135007169977614390) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 12013723795) (lf 3408207) (lf 7674584201973245181964) (lf 12013723795)) (node (lf 93696104730989123407855654) (lf 136352529055820) (lf 945870284111102032) (lf 93696104730989123407855654)) (node (lf 121510330785989) (lf 1134999473396023336) (lf 121510330785989) (lf 121510330785989)) (node (lf 13577380161132323209296) (lf 1117012562409111628) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 85837127663781805736230924) (lf 3375481) (lf 7674647256766074994708) (lf 85837127663781805736230924)) (node (lf 139100906021037) (lf 783720896249823248) (lf 139100906021037) (lf 139100906021037)) (node (lf 138003542139035) (lf 8855220876281263800364) (lf 138003542139035) (lf 138003542139035)) (node (lf 9150697582724241866934) (lf 1004417075508805644) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 127005875314855) (lf 927848736091652124) (lf 7305757420083579682852) (lf 127005875314855)) (node (lf 14027399367) (lf 1080977167783411728) (lf 14027399367) (lf 14027399367)) (node (lf 106390194929471084095471648) (lf 8265042160611307880494) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1056887) (lf 1044957720237375526) (lf 1056887) (lf 1056887)))) (node (node (node (lf 9597722763) (lf 3326251) (lf 1004417079669555274) (lf 9597722763)) (node (lf 7583686701) (lf 119859854393396) (lf 9002947954557074407474) (lf 7583686701)) (node (lf 132506252353737) (lf 8043735265026314502172) (lf 132506252353737) (lf 132506252353737)) (node (lf 9150666052579048063176) (lf 954873077803089992) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 14295408787) (lf 3342675) (lf 8560054939110678544396) (lf 14295408787)) (node (lf 66524279136309) (lf 1080980471888609364) (lf 945864779305205830) (lf 66524279136309)) (node (lf 1761367) (lf 8265042157312772997160) (lf 1761367) (lf 1761367)) (node (lf 16443662547) (lf 9150566958536455831630) (lf 16443662547) (lf 16443662547))) (node (node (lf 270351) (lf 3383707) (lf 1044942875622440980) (lf 270351)) (node (lf 1597507) (lf 837765192095219728) (lf 1597507) (lf 1597507)) (node (lf 68725718605901) (lf 7379535393577343860780) (lf 68725718605901) (lf 68725718605901)) (node (lf 136905775456441) (lf 1004406080929234964) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 57728185999397) (lf 878301994170105896) (lf 8560181053094384680996) (lf 57728185999397)) (node (lf 99740291233316286277107722) (lf 1117015860944044048) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1990885) (lf 900822184887795764) (lf 1990885) (lf 1990885)) (node (lf 2023647) (lf 122608701292594) (lf 2023647) (lf 2023647))))) (node (node (node (node (lf 1597575) (lf 3162371) (lf 1099000916973879352) (lf 1597575)) (node (lf 96218878664843) (lf 107213926858796) (lf 8117414160427787976742) (lf 96218878664843)) (node (lf 100949364644900102929465358) (lf 6862963500321660567580) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15638241477) (lf 963883575726948404) (lf 15638241477) (lf 15638241477))) (node (node (lf 95118293049477) (lf 3359035) (lf 990907373118521426) (lf 95118293049477)) (node (lf 1089973376418857106) (lf 927848738104918074) (lf 8117513249515194957880) (lf 1089973376418857106)) (node (lf 120410953392339) (lf 8043555127638289121320) (lf 120410953392339) (lf 120410953392339)) (node (lf 16980517093) (lf 8265123239698251857992) (lf 16980517093) (lf 16980517093))) (node (node (lf 1515669) (lf 3277149) (lf 7748542315054057996300) (lf 1515669)) (node (lf 103916399648939) (lf 1135039058432458864) (lf 103916399648939) (lf 103916399648939)) (node (lf 66526426882133) (lf 8855392010868080934952) (lf 66526426882133) (lf 66526426882133)) (node (lf 112434528969722038816768052) (lf 9150593984532266614870) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 417827) (lf 109962102112272) (lf 7674593222366639472676) (lf 417827)) (node (lf 56629748359175) (lf 100060658843664) (lf 56629748359175) (lf 56629748359175)) (node (lf 121510733455517) (lf 8043708252224643252268) (lf 121510733455517) (lf 121510733455517)) (node (lf 16980598971) (lf 1004403882979688484) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 11074117765) (lf 3457297) (lf 114362363404368) (lf 11074117765)) (node (lf 3020201997) (lf 1116999921515298860) (lf 1098969576328855590) (lf 3020201997)) (node (lf 8781650092016033906830) (lf 954848888547082268) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911047) (lf 1117024657037197364) (lf 16040911047) (lf 16040911047))) (node (node (lf 13892968591) (lf 3457353) (lf 1099005860212703327) (lf 13892968591)) (node (lf 64325255864357) (lf 1008916280780783688) (lf 909835989533933638) (lf 64325255864357)) (node (lf 64327403610195) (lf 9297942731852075089960) (lf 64327403610195) (lf 64327403610195)) (node (lf 16175194343) (lf 1135020364117164108) (lf 16175194343) (lf 16175194343))) (node (node (lf 1286173) (lf 3260777) (lf 7305649324896429572116) (lf 1286173)) (node (lf 33539064438813) (lf 819747494782369808) (lf 33539064438813) (lf 33539064438813)) (node (lf 67626206978131) (lf 9298239969427482083368) (lf 67626206978131) (lf 67626206978131)) (node (lf 8121147479) (lf 765688908842614796) (lf 8121147479) (lf 8121147479))) (node (node (lf 1026913085091496068) (lf 138549404860432) (lf 7674647265562168016932) (lf 1026913085091496068)) (node (lf 8486466157489704943750) (lf 113254932774928) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 778319) (lf 9150666019036560490540) (lf 778319) (lf 778319)) (node (lf 16980599005) (lf 1004403883113906214) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 11208417415) (lf 3178789) (lf 1004417079401119814) (lf 11208417415)) (node (lf 91277957943849737030778894) (lf 1080959579020197934) (lf 846774592386596914) (lf 91277957943849737030778894)) (node (lf 53331750395921) (lf 927827290380402716) (lf 53331750395921) (lf 53331750395921)) (node (lf 108807751456828358694338600) (lf 7822320309438543102010) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 14161436819) (lf 3539279) (lf 9002749775282748817420) (lf 14161436819)) (node (lf 101717107957927) (lf 963883583041880142) (lf 1098992671441977424) (lf 101717107957927)) (node (lf 117112149942421) (lf 8855256902879259574312) (lf 117112149942421) (lf 117112149942421)) (node (lf 17248952553) (lf 1135030259721961548) (lf 17248952553) (lf 17248952553))) (node (node (lf 121508719730843) (lf 3473785) (lf 9002812830075578630164) (lf 121508719730843)) (node (lf 16980091037) (lf 900814488306286608) (lf 16980091037) (lf 16980091037)) (node (lf 8191345281055680184474) (lf 94563100688428) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 66528306077785) (lf 122604942458892) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 8486322024707362447522) (lf 1008895937198424092) (lf 846766895805202468) (lf 8486322024707362447522)) (node (lf 15638012101) (lf 1008922871206674448) (lf 15638012101) (lf 15638012101)) (node (lf 140752589668572) (lf 1008901980485681198) (lf 140752589668572) (lf 140752589668572)) (node (lf 1007711) (lf 122608701227050) (lf 1007711) (lf 1007711)))) (node (node (node (lf 11476787339) (lf 3326257) (lf 1004423676739420234) (lf 11476787339)) (node (lf 3020234769) (lf 136350381572148) (lf 9003001997752602951730) (lf 3020234769)) (node (lf 131956429430990) (lf 9298113862040845713436) (lf 131956429430990) (lf 131956429430990)) (node (lf 9150666052579047833768) (lf 1080973869248512072) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 14295408773) (lf 3359063) (lf 9002812825677532119052) (lf 14295408773)) (node (lf 1405189058262892584) (lf 1008923975214694486) (lf 1044946171204403274) (lf 1405189058262892584)) (node (lf 65426915254343) (lf 927833887450169384) (lf 65426915254343) (lf 65426915254343)) (node (lf 16846315731) (lf 9150666037728258162766) (lf 16846315731) (lf 16846315731))) (node (node (lf 221199) (lf 3539327) (lf 9002920916466635718676) (lf 221199)) (node (lf 1614019) (lf 954858784151683088) (lf 1614019) (lf 1614019)) (node (lf 68725987057749) (lf 900814488574951468) (lf 68725987057749) (lf 68725987057749)) (node (lf 141303956185273) (lf 1004411578487455764) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 128104447402149) (lf 107213658619944) (lf 936838888352776228) (lf 128104447402149)) (node (lf 129206509461643) (lf 6346436651858344083484) (lf 129206509461643) (lf 129206509461643)) (node (lf 1990887) (lf 927851479636181044) (lf 1990887) (lf 1990887)) (node (lf 8658067577) (lf 1004417078058942514) (lf 8658067577) (lf 8658067577)))))))
set_option maxRecDepth 524288 in
private def p35233 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d42465c045119551961ad945ea8c7187439954618d861b92449c37519aa224ca2fcd691c6b09fc5cd489386060dcc7058e41069e0d6c6fd8c430f2a049419b8cd500ce2e6c0c9889304f20a146e58e3f0d8629fe125826a912737d41b38a7f28aa38d42de8743020a0b6c44a8893125a257442d88a303060c74056821128bb07740f1864104d9516e06a810090af215c0c15459823e0dd2067c0d5019e4fac9da48479242211c07754578bfe1ccaa2ac10d243d24164968904a8a725744495451825e05a28a4d1492461513e14282791c7e4d6c6e5544d8c4a0e42a25c6990d3e18429abc13926ad099e3fd8267032151260318647077d511e05d80b7005502ae00b85f901555116300801f03c1510e3a5944182160bb2a1fc5a30bbd4eb622e93ac844704dc111522ba45612fc2669170a4574b842639172896b0e1425a5149a456131c8a4541f821a507aa1ec12502a1240640385bd286a121c488891312ee25ac491890127a605d4283543b8c3619f2a1cc8070a521604a139437832a24bc0a88853915a214aa1ac1290f2e121c2a454338f3e0cba2ecc5b90bb150c6294851f1a4d50be31e867ca85b1afc35e8610a857042c1755429924e256e4ae895aa84f16e40ca85810ba9509631e8678a84745e497584c125c912d638184b4a8430e141bf84f0a83f17143a883b10a2d487e2e2933d282a1d4428b44b581be12d28a5c3830d2e184201fc03f04a602aa874d14b21d2051490f541d8c02007c0f1541b8b82203c2ef4877915621daa0cc0d5096d505ea09941580ae078a258c5c30b8a12c2a09c6450c821feaa08c21d065d0a4e0cf8292a81f0e1406a84b4a81b1e7c198539d901a4e72a05c81106e150261c284b4a80f042c17754058f3e0ccaa01c12f02dd500634b808704554ffe3ff870f0f6907060d0862b03814ff613593fb8d961b1c30853f989f214d29fbc19d00e2086a2f1c4771032178a9facbad189a02446bf53f3903a0dd29f8c413081e4b429f7c7ef0fce1e229f6c8010f694fae086851487eb0dec34283f527d3067403a821aa7cf1cd437b84ec837f18b402381bea7cb18ac39953e3819600cc16484c7104a4da29f0c921108d4f7e01f81b8a7bb00fc0e053db8c461f3439953d98bfa17fc3d5533d8c8e4cf29ebc0e902a14f5630d863d03794f4e29485d4a7a320741b853cf903a0dca9e6c35f279720441b953c98b72202423485d6a78f21c442f53c59102210a9e1c1bd10161fea9e0c3810b8e17141df477f903a4d4a3bbc7770efe1fea9dfc271010202fc20353bd80ea0862440c96311014eee0d08043037d4ee606f84b885b30d9c16c53b78c4202aa9dac38100ba02fc1df53b385be4cf29d8c07d08094ebe2e286b1005604ac0c853ad88d211445df487992ee21e20a7c5b90bae053c9d5c925275325ac42541bd8f361e6430840ab834206f2053c0a7002202aa0f0c1a303c14e9e03e8406a67b068c99e53a5902e0c141ba443b8b8e02fc21d53a380fa10229d0c61b0d161aaa495c92d12554e7e3cb812906354e7635e87faa73717042d285dea733170c3d487faa72f01141c653958e06037c14e53938de618443a38736a723185c0d9538f8c6a013c1d3538d87c201ba9c5c03501451e2e3cf87fa8f0f1e2c3f48786a713045c0c853878fa21ab29c2c1f5046206c29c1c625251d4e0625d80eea6ff0664162823703694df60b080a0a6f70c940c8537982ba02829bbc1f503614dd601e80a2a6e71d5408b82eca6e301e49b848c39186258c42f537180ee4dbe08c8190a6db1b7c36c87faa6d71c043d4829ea6d3186416481b4a6cf1d5408b8514a6cb0df437480cb093520f64b4896b107903c6078936390ca21164a28844904b2194412884501dd4d86461896310614d7e3b987790ff54d76020838ca6b71b0c1375359912225dc4ab53578f3a15829aac62103754d4e2e085e281a30e0c06853518c7a080c172805f03c5034634b8087080d033e06880cf032110ee366843aa69f171c366843ea397069c8e5534d8b8e10ea9a5c86f116f248445b48af92c6230a410c821115d24f60d081be91a3252446848cb86fe232a438c96310e123ce45888c4913b04340c8482d905a22721d2c82511e5001600280010c620e92411c82312794d1e30f93469107209444148b1904622c29a4c62d268921d6463895511e10fd61fa8829905221d29a3c37f07b60e32465c62909d20e42414c829119521ae4b1886a90e725544395345834207029a1c929107f252441f46b18222045401546ad8d6217d435641138226043c01541098212041c01553418f3a04c42b0533f8c361b9299ec06303c54cee1a88372a673227c4bb8966a66f034c14e53358fd61cee10f826c8e6b1cec2fb8734a65b2f8c5ef852317b94a1e94784bd2519472e06986f9053906c60cc81b085470a8c8e5932d23ca0a9493142238fce088c19942a3a50e0aec15182b723914cce566848715954cc63f3812f06614cb615482bf2371472e94391caa657034c015860b053d4a1e94382af058a46da943d1d30556496a8e5d1cb24a20acc9435325a6564c94996932f9cfa11a45d6532d88c6113475c532ba6563b6c5e484651cfd4cae99393299d4e117c5dc532788ae116c2218bd4a64b116422e84471d114c8e3f6932180b6017c0c8531f80820e4298ec03d0201) (ReplayFast.packedGroup 6 0x49c3c983e50f6e521c2a5549f912652761858374a9374ea442b54998f6e389e42989729c17116c2248e0b1c4e19cc9c85435841a1b92449d4351036224aa4bc05703c137ee6fd87951c32525640185832927513c2eb54918c7a0782a47c625071152362d385e0a91704c42b154898c8e0ef2a43c8c112e1521607e816aa90704ec3d48562a9030c74108826ca86b38fca1a8cd4a8ff169c2ef547da756054aa3dc10b024151e60928152a8ef054c9d585d69127224c66a8b9b04fe51daa0bc039282d51de1ae8d68a8eb0e541e64df580aa01ba449cdf5112520ee46a883aa8e71b0c136545d8d9a09b2449cc431c82224c2b385870bbe38f2449cc4328ba224c71e546f8076517e02c806e912739044498cd528de517aa38c63d282951be0ca880328de175c22b8e18a8df24944a78337069e37eca36c7950f6d51766218cd528ba4d4aa32c61f0711517619b84411736064c142827f1c7e35a423a834f1c32389c6fd8093016604940628153109f20fc42754558f261522a27c7b7287f253c4925435850a2e6aa11c87710b5505e310893ca7c703dc090537da6fa2e6a9eac93312450156029805503214f4e4138858a77f186c33c489391260dd29dec183126d4e761d58516a7231b0437248939bea224a71ac039037137d6a328cd49b97200c2c385d49127335444983031bea07146e58c430386382c7208e3517354e1605b8268a6fb117c70c4e3583260cdc71a8285289e35a471f80bf069e1b0c2f18e271bf609ac71e8453024a1e549be537f8d8609aa9bec2111006161c2eb831d114f229c497536981be1c0c14f489385e6224a995c0391279487e01e937c92ff068ca2e497d83465152480c73f120125ee0d19416829f06540a7497987064efa4bbc1a3243d25d6915942292d7201c9e94969834e4caa4b2c5c1287d258e2dd94348f371e6c9ce43f580ea0fd24aec1a327a925560cc93e292931a149de492d80664da2490c61926fd245e0cc9390915b185c9c241ad833206b210dc19d043508660ce821887f30dec1fc45d78b72175a1d0c37907410e9e1bc83a685b70d9c16d41cd833607320e5c19b03950b761b382dc85af0d9c16b431986ca0c6212fc36904bd06ce0cc81b2835f06640d741b5833206d214ac19f052912661be849887470de41d143a986f20ea224ac37d092912761be849c892f0df424b45478b76151a2a5c5bb0a95107e2df841e905f22b441748a7915a229a44bc8ad112d060e496818291fb24b447e4851925a2142469c92d11a5237649688dc918324b448b4841925a2102455c92d11810036455800c90ff22ac43f4869915621a241cc8ab1071221e4558886904f2484413490d92422432474c92111d120de490883691eb248447a4051929201424a3c949128d236e4a488da917f252445f48fb92ba23ea446c95d1119240e4ae8902917b257445e494f92d625a2489c96b122523e64b588f8919f25ac46748a192d62282445c96b111524ce4bb8932905725dc415491192ee244247fc97711fd23564bb88d4913f25dc44f489192ee22424a2c945129d247e4a2891e9217251448548a9928a22a244dc945113524764aa891c91cb255447248c792aa231a43ec95510f924264b2890891c72594471489992ca226243dc96510f521764b1885c903f258c40f48ed92c623b23f2c97f0fc924e64bc87e4926f25f43f2493592f61f92499c9750fc917c649a85f0926324cc2f8485d926217c242dc9390be1216649b85f08307216c0c1485590b2060a417c85d030520ae42a818280a320bc028400d90560032413c8270019207e40f800c909706542dc85d7124a25ac425812502a225a43ca87b5124625dc44f82b5063551ae02284e507210c5e1b2831686370d9418d431d86ca0c722a4c5bb0a91141e2de85068a1316f428444218b7e10821f9c37b07e50fde1bd83f687e30dec1f8449b86fa126a2eac5b90ba917462dc85d08ba716e42e9544d86fe51329abc5c326ad178e2e085e2a82b068ca0a531f86fe4c7a9f5c5c527d5452e0d2914aa8330e14a0c53b38c8e4eca9eec1a127b94f7e0d093dea793065c9e453e98d0a4fa29d8c38327614ee638193b8a7470e0c9d1536b834e4daa9cfc365273d4d560d09354a74f0e0c9d3538f86f24e3a9cbc37f272d4d761bf935ca68316849a041b9834206e20ddc1a1037510fe2e3843e845306941144227834a089aa34c383263d0e3e1bf838e871b0dfc1c6455d8b8615721c5c37f07150e461bf839087130dfc1c4440b8706102a202c3830809100e1c18402a66f069c99b44398b8e10e221bc5c7086d10f62e3843c83c7068c0f141df8346077a0f2c1a303c908ae0d2822a8533069c14c429d834e0a7225cc385097112ce1c284b283bb068c0ee43bd87020ef228cc5c50a31145e2e285168a2b171428a5335816e4cd2150c1a705410a6e0d3829a853f069c14f422d834a08b21dfc381077d0eee1c083ba876f0e041db43b987020ee2203c383080d10261c18408896f0e1425b45118b8a1442289c5c50a25177e2e085de8acb170c2b245618b8615822afc5c30abd158e2e185628bbb17042ee45e18b821782a24c381289150761849442807f189c01f44b1870a12c2a00c1a52801183e307941ca8cf18ac9dd41bf834206fa9b3c5c526cd4e560d39394a68f01049a353518346)) (q (ReplayFast.packedGroup 6 0x1ce2b02c0090529580e34586aeab47188cad156018a7a126aaffc0190149508e30d9422abfb008414c55fb8ec21c7aafcc0130042028aafbc53d07ed57d631883c52be71b5432e55f18dee1842af7c163014557b612b868d0459508e3708676a7d31a14a1193e8abd717f435755e98bfa1a9aaf3c6230e62579630286a6abc71a2c9d355e18c461f2c39855df8f0657763b08892abb7181439955d98dee03542709408abaf1a5c043822cabab52fc32e54bba9762252ae9c53d18c9573630a82b52b9957461d288b4ab9f185ca608916ab2f03241589596ab9b1bacada55cb91ea219aa99d533264e3a242248bb6ab93191c03181e4ab8f19bc3c055c582c21f4a9d1c68b2745570e00c80a2ab83219c41b809cab7f18c41d055bd8a9a4e8aaddc059077956e603a868507ed56de039809cab6b1d7c266871eab6718a4ad9471b90ca251438d546587be5192ad9c4e3263d56c634586a687b7187c1ed95af80760e32ac4c61b2b1156b63d686a6ab571be414d55a98c4e094c9ee55a78c5656961289344a63b058c98e55a38dee1f2c39c55a180da566aacfc6252b0d56763af8892ab3700ecaccc6250719565e0779363122d56563148388ab2700cc41255918de2033424c4825904a06caac7c1b50e3e56364a28864ab1700ecac4c3df0719561e01d8390ab0b00e4315893cab07015c0ee558188ea2e6aabfc3650f2a24caabecc3b1c1a0d0c6fb557b834a068c13552fd890e0f942b892fc8dfb1c0437e42d78e820a3c17b82d6aaf3458494e82c923991cee01594470e7555de01981acaaeb024c0c98152aae718a49ae55718e7e14943b3556f908603baab6c1850ac9531e05a94c6aad704ec3d48560aad3202c3958784aa13200ca845567902a1e12ab2c5a52ac720542ef5405824a1e5418d435786ae5012ab0c8030ada175a97dc56b07ca111497d555f86b60dca991c7eb264609baaaec19708ca1762aadc743020a0b6aaacc30d2aa522864508938aaaf21a442d5555a87e1eeaaa9c81706e952661a194988fc7249c494895b128e1dbc3f186d6aaa31ac428b554f832a049c2b7947da8fa1752482c73f0256258449589050bb205d4283554d8ada161c614554b86ca1e5435b8932aa93045c28c55478686524aaa2c793292504ae39f876a81bb04ac0b440d981ba03640c84c878b0616142b58c86aa87127c2884c7f8b0616142be8c7eaa83003c00c80a8aa7f16942ee553daa7a2fdc2228bd8aa7b117c2248efaa9b302f436094d8aa6304bc19947a38fce1e8c3d3933f0c213cbea9e95311e5d54f6a9e846908aa3beaa9ecbf708a22f62a9dc6cd017e10f2a7fc10529fd54e62348ea8aa6f01eca9ac68d0451533e1ac94ceaa67111422f8457175d54c677084451dfd54b6a968bf717f611745e5552f825e5032a96d52d08be11a4770552d9e5e118476e552b8df21cda340c5a7280519fe33f85f30d0154a608287430306225416c41d981760764137552781ee03fc01540a1806a0282a92c49f0a295456a8a81350531548e03e8e3eaa43188c39955038d9a540aa8ad3952a2a0a6aa8fc81d0bbd1a5634a822aaa3b03f40b6551b903a4e6aa8cc7930f6d545ea7881509913545c644858f1db9545e2c3858318d554563808560aa271fbc9b582ecaa23236c494550f851e4e7aa86c1170a2d542e1428283194954262ea8897a87e1ed23f2c8970fc9524e4019492aa0f511c1375505870a0e0c2af5503817e09baa80c6f927b553fe3a182d8a7c70194034810927c600aaa7ec34f19d953ee41788dea9f31f9c3f594f78ac653d60c3934ca9cf0c041ba87e90fd6539aa79ce2702a553c642888a4a93304943ca949902a5212e2c3884aa9df04349ce54ed86ca227c415831b02060a3417654eb830e158aa74c1cf04d609a43fa94e4a9cf073c13794e583160bbaa71c49f26cd382e1a78e0aa8bb02fca2e54e180825132a6fc03700aa00aaa6ed43f0ba9536e01c8627268953661d7843ca9af244c492548d80f638fe01a80a499ab203ca464b9b90324d4a449cb9b1126529471f836d050a3352705ce0b06e551fe407947e863b049418e54d5825604b401554d3821a145a18ec3430639534648988d6a99f04bca0254cd81fa0482a65c74d0ff553261f294c78d76107aa62c7a306621bf637e87faa987010c9a24cd586163352a60c65f297f208c43054bd8fd609baa5dc92b0bb152e640f885f036952de3798736a94b206c1b954a3832638f49bec343294938f62c388030bad382e10e87e70fd60ccc0c394a09ad3161c3ca944e863b1e5418e4c438d1a089a44ec5c51139224e6b488931736310c220937d1c7a2064705537da6fa310a720c81b0dc9310ea518b9b188638f245fc8bf125137ee07d80f50055310e0cb8c43066e0d7c1a88dfb1c8135a65cd8e3f18860a0c1ad8d68a96b2074a4e54af815a05fca40549f893e4faaa27c809289e4f2270cc26904de1b1c1154e0b9c163862621cc43173652bc71f880d293d52bea5782831ad152ce3cb83e50a9552c605a8420a95f0d7462154ad90365272a55c7a90ac952a63508610a94f15942b1849f0b69310e6218e41294638f42c38803032a0cdc5cd8e1908be024c2eb892512524ea441f815302fe0312a52c7950b0e200ca2742978f4604cc14b8334a9472074a4f54a1843a09b2a43c8010b1e) (q (ReplayFast.packedGroup 6 0x512482d4543a9f6107a27fc5c50b8e18cc3188fc5289240da0cdd69b0432002c3f685c50fee171c3c0903b20ae412c264875f09fe3f142a1853d033641141e083c72ce240dc2ff83b68a873f140c685c50fee170c7868b0f09d64ee47fb82f1023e396c1699010833718cc0cd875f0c2a0dec29e90452cd659c4b5286e70bee24c4411865f03ce07b42a044ffa0ae412c3af84c90c2a0dec79a85c50b86171ca2490370c620f1c20e84ff0a7a41141c293b92cd659c47fb96a50dce17dc0cf893110ba208c4a5865f0e3e079c1598541a6563e9227fc18d0b8a1fdc2e18f0d161e13ac9dc96710bfe047c03682ed282910762e085c50b6e170c2e38e8b1d523a8c74e841d0836173c2e685430a82140427f93bcad5717142e38fd12892419ab54c11f203d5a9e2e285c71fb2512483956a58b82171c1f58efb0ade03f463956718b8a170cb38569b843241fc827800b217a1fb43fb968b21421e04856875f2d365a8e2e285c30b8e5a5678c8ef307ca3b3ab14c045289955362e285c70c6618c47e9944920d5086610c954d1196413cb14903a9b6f17042e185751b6d58a620884b101161fcc2e081890b86411429e96291da615fc2c08ed92d2a3192b4ec68d0d515a6e27c905320d55a563e6816eaa9b12c404581890b863e447c0816b1f1214f4aa68c77097a3e32aa6cf811f2212c47c4853d08221fccb1485c10b8636de2c08ed28433002cb4a8f812d3a5a6c7c8808b031205ac20885c31f1214f46db96a31ed6185c10c8f770296319210cc031049608647b74db78b82170c6148db3029655347bb87cd1b6d5a8e3f6825106e55a8601881b4ad3b5a54311969cad3f08d47b7569d845e5a749a280471ef55a7611f8f6aad3713747bd569589d2413c25d84e909c25a547ef903b0fe6062434290450a7a57dc46688c910ee0e94b058ff72d320c4c19993f72cba08e47d256998df25a5e069829e8383091c0e056958c4659b43f68372ad230b7c8e5566d8f9a589aaf5c20726554f762e185c7276143063b3893592b624d285cc82111da126424b85ed07ca0e82859d5b30b8206242e188cb2cd942963e785aaa12b50a43b7424f849e4f72840c059278141be26e84b0a0a717142e396909ecb472c08f82ee8017002c85c8f6520a53e562f995ea9ecb3e5426b90c12149002e0058f652cb242042e085c720a618949ae90b307ba0f5484a906f2d2710342e584191d7159ee70a8c3d0ade384a7cac00b1eca5384829400b8016414cb3d85c50b8e3e5426e90a5216613e4837969180b20f541dc4f95ad22188cb2c90812172104404585c50312170c1c888cb00263e540b584b3028e574c85256918f9617042e185ab20621f2c311967b031a136485290b3024213e48378059278217fcb47c30f0e6540c63e585c10b86139c2d5400b801642e481890532d1b1894a355031a0625a3426b9052ad1b40c485284f1218359ec31290b309f256bc1ea906ea063022c7dbc5c10312170c2d6965502d120d631280eb87ba56ba005d0c12cb2420403984112d1e3edcb468f95028e133c04e8835106e211443380eb001640c2b47c02f1f2a5a36829965921021044b3d968b214a14f43f685c10fee170c85987811da6170c2918ed6ad17137cb354fb7845e414c312968b047e3edab45c047268940c60178147099e03cc4969053058e3edc3129031008e5692b44c4e50b595a1e08f87ed0fee1e22b42c5c30b8e021c34b840aad071f3c2d7568183125974ad4816aa7bb18ac9ee567f8b8a170cb3456758fda0dd20e0c043038159ce2e285c72ce659d4778845317d559f62298bdcacf7171c2e09679212a11ec1ee9052acf317042e285c72cf22fa45e1844517a159e62e285c72cf2114c22f8eb4acf317042e285c71dde112476656778f2e2284a8756758b8a171c228846917a159ce2e085c50b8e3bbc78e845517d159c606a84b8acdf079cb33566b8b8a170cb3544b18dee12c2b36c1690b5959ae06a84b2acd30e149dc56678c4e4caab32c2511c69598e16481b2acc3189c10381baacbf3d3ca248f3cacbb0944b2dc627298559662e185c72caf1a2c20156558b82170c3e885aaaca701641dc565190061eeab27c7a902760ccab26c255014d592e1878374ac93068c0d0820ea913018ca44564788e610f2b22c5b90afe1c344b59643a8521daab20c4dd071158fe40987888f1720343c5563d860e0bba9e2c0c90dd60ad407793c5052958ee30a95b4ac730c4c11541cb809e072aad6c6d12b5958de31e9616abef01cc20895f6ac6b1b8435385fd0d121a1c3bb942290ab18ec1dd40f1848603c2028c05110a9575600383a687ef07d4aea42198d0a01c411c83f7119a21dc41c88690432026c13c81b0ac5312142b39628ac670b1412181b4ac631f44b1355c18c320b1412195c1036958be2f186acac5b1d7c297562b8f3a1572b14c55d0a7a104476156278d1a092c35756258d1a1aaa078c2c3028a03c40da56238d16101ab10c5fd03c1587e34b8408ac3b52fc0d8561b8b5604c42da561982621592b0bc2df03c55856ae88496ac270b7c14e5611821a144aaa4c7552a91583e00c8406ac1b01641df468186b21a029e9c5e90369085e01080a8842b008405241c98c321bac0d982931102217a0e3c217042a066c0e381c927a5582e06686f1093558263e596078c46) (ReplayFast.packedGroup 6 0x5ac60fe9584a02713fc32582a5054e404ab44c7f9031e3f1c81282df053a0a6c00d831f04da07927dec5c50b8e3ef2b43c4ff0c960afc160901289ff18c431984ff2d55597e16882df1ff603241494f378b8a171c79b94491e65404e2f88ea492a73f1c2e6c20100ae585a27fc6330c6213fc80996a689ff18c431985cd2baa12c426e84fe8b9b13fc4a985cd0c6218cc2f6862f0c96414c7e390b90402015cb0b82d1037e3fec75280cd052622149f096b12a9b00cc077550182c616b24a9c6310c665404b53895309fd540631886330c9612fc26484cd2baa5534b4d8f3492a712ec31886330c9612c4aea84c1097a0224aa695b329f5173631886330c965aacb06808929f6597caea85cd097a12fcaa684ff2b665a9a2e6c6330c62597caea8fbf0c9658342f88ea503ee3cd404494fb007a5aac3b287f70fda1e242f285ed0b82170c27f93dd0b9a5a1cb5395011296254c47688690366000c24d853d2a9a058cb4456878c5213a41c7806d1a41597e325960d1e6a5a2c27f560d831a038c0904fbd9ff651247de55d58b8a171c7e7944920c554062f285ed2bf5404e38386310c661fb43fb864b2a013efe2e285c7202651247df55018f025674b5554fb8b8a171cb2f50b98402505280bc11f1e693fbe30285f70d5d3a962e285c729f5173e79a85f10b9e232c7d24e2f80f608a2439c7ed0fee38ba2e7cf350b9e21ca717c78927b521ce4659031209d173e7178f350112170cb588f49274621cc2e7903a90e759ac3f687f7023e1e2480b82a5056e4004a8090288b9f5ac42e7853d0016185c2e085c72d0e21cc1eb847f0da207d4b43853d00163a9427f904b206e197427c893b21722084aea4ea58b8601b468248738b8217142e18e911d3e3a6473d858320963a94291872b1d45173e29e80892d623d24717800b1e6a17042e285c310e63a7c74c8f650a7a173c27c85cb20bd173e84685cf20cd3d962e285c72ca521ce2e285c707c65124b068f6510e6047c7f748738bfa188c3fc87ed0f9a09544394f65831a1fdc7b24fef9fde0a9415b8ff29fdf40341558feead0f12f48254e2f9c5e5a1c79a4f1989f23c62717cf350112224cb588f490b864e8cb3585c10b8a40ec8229031209e14f471b8e2f0a46412ab35c4e12cd55ac64658f349f1b07d40054f3581123ce4b588f8d1e69570616f829a9f1b3dec31185c327463e0402095b31f223e34ae080eb1f095ac61e08f7b1edf18949ae4f359e6a3dea710c5c30b8e0fa41f38e209e6b20d47cc96b10b86022479c93a31f020dec00585f11ed6185c0cc8f351f0a3dec3128f6f1262208caf9c61703ea57ca7b7c5c301123ce49d18f810ff21fb434186851ede093437286aa9f1b0e4426e8f8d1f115ade2e185c700fa102a7c6c53d0b8217142e1838d1d963b4c7c685cb09f23e141e88f7ead6317142e186e90dd63e24b348f708be356a42f84f2d878e412a2f8c5f101123ce4b468f488f5f0a7419a45f1811217c4ad48f388be317c4ad48f608be31ebc46585f08f5f5ac4b2e800b0fe61fb43fb85c30fa656a47a48f451ed25a2c3d78f5b1ebe1e0429e875f1e595ac6b2c95a91ea559562b58f2cab833e442068f8090e71b9435445f1ab523d2210cc1e7037d066e26c84b0811359640cd8219011221cc2f8800b10e65a34b4d85c10b8640c4b2a85ad0b5604fc351896910be08fc01886170332170c2e3903b208a13fc82b902306f601cc374885d2b820fa41f38d9e90e75a34005861709ce21cc36881f512d22184411904b09fe415c3af865a90e75a34439537790d225a60188617047e4dda439c0310c2e17042e384ff20ae412c11f81f50ebe06c443088230cbe0f041e48479208117c6b4d968d208a002c2e085c708fe410436a80c30b8a170cb584089833608642e085c3011217c41208fa102ca1f442d845f1845e596a044c19b04325a3400596b70c2a5a6c04587f3031e062481d90451f4a13fc1bd86e90086597431390232cb6091c04483331fbe067434293e90be20c544398ff71292034c4b4829904b624f40ea8fc4ad6f066c10c968d2062415ab5ad0531f4d5ace2e085c708fd5ac65f08bf3090e2faab57c61703615a0e0b285c10b86139cb4156ad8d1a08aab52c2d31f895a6e26d966aa9f718cc3188f9b9f3651247d34f6d8df2139cb04421983363e0410c8f7b1eda42ce1ee93bca14b17042e184e3214a42ca9dec5c10b8e11ea7b6cf85081e10642e085c50b8e3ad475c8f8d09f23e2428d84d71d65086610c8f7e9e1b1f3c39c4219a0a63dea0cdc08b031208640cd8f911f0205ac7864f358b8a171c31986311eda51247bf4f0d88223e6400587ed0b821fdc7c687810ebe4ef4635856f1db93a2e62d856f1d51173e2e185c7078a1064743419b84325a6c0cd85cf1d161044b4587ed0fee170c3c08f3529f65a9429e84bd1e195a9685484c91d8d53ee2e093bd1dba03f42b78c6aa77b170c76b4f358822170c84e853d1dad3a2e10c800b023e396e72d87610ebe406272dd0b70eca407a2e7c00b210a396c2e7875f20f9396e3f687f70f01173e842968b20f2130c005907d2d1641e42e78e5b1d160f1c829905a9d1717042e18ea31d523a542b780fd18b5396e2e085c50b860f4482d84f91e323c7c2b58ece8b9f41f42e090770826172c76e45cd8b8a171c31986311f92)))) (q (q (ReplayFast.packedGroup 6 0x12e420596b11f49102e06383eb0c2e00cc20588249f6f3e6c1f5841d2d623e942058617019600cc412c1f510493e6e82580510c9617c479a8fa52cd6411427c80511e5a412c3f685c50fee192c08f878920221d940fb8d2b00da3a7279ec6f90e653cde15e81b29e67201caa74e399c723e741618ff29c730ac41568fa09a4b07f4037441d883a3f424a9c40d1d6d1076028864b078e254c7e2841d0b8a170c2e380891e6a3cf4b4593dd1f9e3f2427c8e851d320f9473c49539f8a59647e480510fda1fdc3258f331e7a34947e995b30f02254c71c94e09a4b59647e48d2500a13cceb2c8fc900a23ccc6928fd29e67192c04480e3011659647e480510fda1fdc8528fb70f02254c71cc4d71c725a8a710c5cb0826319a20ec051078e00ec1f580e30fda17042e281890fee170c3258e211fa610747e493dd1e7a05ac0a38c5118a6315c62a85230ada3a2c62e872b0f01388602883c70fda17143fb864b1c421e044a98e951d3a135c71cc4f91f9d388631484e3071d107602883c71e66038c2e281891fa610747ec86291c42590479e816b1f9e051c27c8c52883b0f1c3f687f70c961c1c3af8781083938869ee8fc90b8a170cad986291fa63494b208fcf09f214f474c4d258b82171c1ee96931f9525fe0cc892d278e25224a9cfd90ebe3f42205c18f05920b0c15e82b108163f64819901f2016015c10085cd85be585c2ff85cc88170ac415e82c31c42102c7e2902320223fdc10086f912a5102e071818d024200eca268051078e0ac416185c50b86171c26e84e31c721be44bf8fc1205e40a402b820105be585c27c829d0bfa0084205902703ea14f469249538ff2063c02b895292ff1be44bf831127b538e607185c10b8a0624803900109f238e47fe93dd02d63d040a38c5319060f742e58ffe9c7317142e185c70a7a3bb474c841907ba3ffa4bfc6f912fe0c249ed497f8df2170c2e3829d0042101427184dd00a20f1c2e285c30b8e25fc7e78fd31f9213e429e8eed1d3210641ee8fca92ff1be414d831f053a006c0c7897e9c430ac415e82c30ff2063c80c8fd12056400c10080570df2254e16f81dd05360c7c1364873888e34421f5c3eb10e6415c266904a90e721cc1f584bb096312c4822487387d6130482543eb8976567a16ac5c50b8e3e6a124c0d302010726314931e82834d8caa640518392014482f814107ba40da0a0c1c900a24ef482f4051839221cc81286d50fda110432587f90dca3f1c0a080510bfa13fcb588fa70c2e09240fa823d29f65adc82d83eb1e6a00cc16182d487d70dec0cc85c50b86171cb3595d512a638947198e39035e0fac249955692a70aac15b8fbd2d223efa439c1c90daa1fb4220864b0ff21b947e3814100a217f42e196b11f4e07d443980891e6a53ecb3596832d6e5754835905b0a7a34c471c81d70402472c7df82a51f7921ce0e481411f8e5ac47d387ed0882192c3fc86e500ae01442ff818f00660b5415882bd1f7a3efc16f82010b9b0a6c18f897e85ab1b5427f85c10b8e389471d844b1d4909260a080510bfe192c30b8089049200cc07884bb0962575426096aa849317142e180c7019612e4aea41c98b8e1714124414180a218042e285c72d4e07240a08249a892414c7e241c98b8a170c37486eb2baa4ee47de414182823e9c0cc8fc700ae5a9c30a80510c0618042ff85fd09fe192c16a85cd01123cd40fa94fb006e59c40e496b72baa416c1be885d0d0a3f8403d802b018e034c1248fbc8b9b05047d396a7059200cc30a81f5036621944a2901685ab18544a582d50592405a16ac94b12763f1c30a80510bfe17cc27f864b1e6a07d401b81c9206e047c7df87610e3e197c25d83c1071d072615982bf1f7a3efc16f933682833f1c02885f303fa4caa028c7ed0fee192c8408fc700a23ef44a98fbf02823e9c2f896b12d4e1e0c0b0c2c12bb905060288fbd12a63efc840864b02820afc439414180a23ef44a98fbf21021fb43fb864b206e050479a81612bbe5a9a0b0c7ed0fee18a427487892a5505060288fbd2cfe57544a98fbf006607dc30b81b310ce4f84b5580af819613040774051a1023f1c02b8f3709fe1fe40c7818d0b6e1fdc0cf828d03923efc17681e303ca079c0fe8fa704da185c152968520b60dec2e696a702c2032401981b310be219c44093e1106e404caea86f110ba0a4c14a824905aa53ec11f8073103e388404e809b024a0504057805084935a1482d837b051a067c03d95b5049222040cf885d052a1a0cb1c41619f8e07f47d3861703ce0a340cf84ff0c96022479a94fb2cd601ecaea86f12b6a058412480a0ab6b01ecb42905b06f61fcc0c49025066208f40d7885f10ba1a0c9c0c24d045517367df87ed0fee192c38395de839342047e390b90b9a07247d396b12d4e0ad47e396b12d4e18547e386eb2cbe22044a59017ab6a5aaa0e4c5cd01920b447e38617056200cc0fa81b30392217c43396a711024f84b2f86f12baa404e9c084b09d4b185c0fa95f3297e06ca2e6c64b202d13fe325862f0c6618c484085cd1e6a13fc7de9013023e3efa27fc64b0c5e18cc31890810b9a17c475284ff12a63efcb438873856e5a9c81286f910e5254e84089528b9b18cc31884ff0c5e3f1c2e68ea503fa4cacb5885f72d4e0b0416382b51f7e5a247de45cd85620af47de85cd1f7d) (ReplayFast.packedGroup 6 0x484aa0bd417240a450415a91beae8334f413f8bfaae0b5c14b84573f846a4352b9ec2b50592471ab9dcd650e1e36f2b9cd739050609f46aa5739970a09dc5b557378d5a1f44a8f486f90de072ab9ac79312695cce9e686ac9143228418c5731822212dab97c58b22215cb6328972b8a5a4c1aa3cc195067e51e2b94c5630aba04d4a045727901217629e3d3b9228944fe9e3913eae4b38640c857238c62573ab90c809128e1762b8fc63507515c7609d8133096d5c6e08b82eeae331faca4e48bb820a22ea9a1d3430189072e31a81caae2f04bc14e8330adcf224416d551981b65b9a43dc87b10c206c20b9c12729e654620abccbb0ac505560aa817302ad5c56387880110a225c43dd5713806606c2b88c44126a51f963f282d6ae1f03a4a1c570d890a134ab85c093192d5c26b818cd2ae0f0c0c14d56b792ce1ecaa1fc5871c7a50fcb5b53ab8b0e38f49d58156ae0b359c13f8b98ae07323c1418b3cad8b5c0c14096c4ae072c9c1418bfea6f32e1c9bc8ca316da09e46ab484b9006212a9dad449276a09a2b80c3bb017609a2712ce251732114c71d41ef83f207bc8d356ff96a60a0c69e56fd85060a045a456f39a265bcc69b56fb80be078a8fcc11d032144de15a9136a27f47e489f82b523795be62cb951eadef4da41784b87970e0a0c13b828116755bd640396c8ade7111468456f180c60782172c05f05c95bbe69e8cd30e1e34fa5f0cd1f04fe2f82b76cbd717ea5bae2228bc8add31c3cb2185d89c33061c70c8268997704ec0988362970f32ec5a88273170d32ee13a827f19755b9e190829eadcb2234426520b851e54428d1d20b03e2468a9a8d35103215b8e14791c8adc3481415491beadbf46a489a82b523255b7664d96db850a2d929bcd37904f60a145ab56d986160c3c33f486f90de22dc9c7547584b63232172c2e503c54de659c827d191923fe03c937891770e54a3a850911fe22ea45fc8bf0bb15b5e41083a69c330c940418e18adab0c9411556d38ff20a7414d832101ae0642b68c353053d542ea858b6e92bf1d043b546d78dae257ab67c27d1ab136ae3288d5c9b53358c6d5870f1b515b360b380a6ad971fac3fa8780ad9314b4b63d0950bb158f60e7963cad8b0a14594476f8e821dba6bac7411ae921561ec805910a95b0e2298da2ad8350a42ec494792521b5e4a386d6ad7f01ec05256bd80b20eeab5dd3cf19415ae613d8d88a7d30dec9f4473baaf61ceaa94c5bd2a51241629189048f471fc43d155fb8c2a57ea078c03101e158063ff9600aa8b15b4aa255978066565ab5bc8010f752406291890090970cf44255691ad265a42ab0c6372ac14c7e0ca931e9f9715bc7e54f3780663cda7dbc4c51f6d4c8e05d9322a99302d4a6454b3825252ca4b5c5b912d5568e26c95a2ad57206c1ba44b1897612c26dbc58b1b6d58f6085963cac8318a4b2056478d82591ab53c0412b1150161a194049c7b065471e56a3901e25924a4c19d129124b60cc892ca62300e49885537849a54daa6cc0e30be14d0623994d89faf170c9a0441d883a3f5ab49c27904ea27aab48c98704e6262ab44ccff08a6341ab43c54d081159ae021965f82ca0402b25c0b9087154363aa950cac8b18dc31c87faab17187cac556398b0e513ab00c5292c8954463a082d8a76f01ec03b826ca62f175ca888420a623082c9db52ffa5fe4c5c29e9310abbf04c42b055d58c0217e433b55b5830a05aaab0c6870c361842a7dc63f07754c9e02e8190977f4c9c5df8bc7089e3ae25dfc46508962efaa40d48108ca118c22b8bc8a90352045fa8459178d5206233845b1db5505ea0b82b1059249daa0bd1850566455a9e3d3c705660ac48be53c7a2aa0b2493853b9a7724a04164915ca7730acc158918ea6c7082ca0b533799a233142938ccaa657504c99081e2a63f15bc2ea49538a46254a84ec5b90b7a3c7a840c28f059940668c1920105924c3280bc6c50c21404e3f8934c9ffb02cc22a86b708411556042855508113f8603d822a9fb3202c3c04fd1902e592a7e7c123030e5202258c4c1099a12c482b4fcb824e38827e4cbd108a22faa7e0c19502a13ef60cb84532ac138860ca815292a7201c09541fb83f65992205c2c9056a3e72028c1890b86192c205906f12a601447af909d0112038c852816b215a051c710965920f9388629e841118c90146205906f1c42014485290a080a33884028840b09f218a485280eb2cf24242710c05112a6102c2e085c50312170c2b38e2109f2232c0b58c6319023b342bc8f14990317142e185850ade3b2a631c5c10b8a170c6318c810ad6320a710c56712a6102c83786290312192c7ad808901c605ac0a385c101d638848444953881641bc31480510b82171c32593dd2b66254c7de8fc120f203acb4990889f8318a483795b311963ef49ee85c10b8a06242e184f901d63f0483b853d1e2a3b2c2c2858319023c6c7e3c7cd02d93f063fc87ed0b8217142e385cb1d9a3bbc22386e51e393ef69ee90a120fe13e407587f90fda17042e285c7212210647778eb508ba1b947784953881618a402895b3215a41bc84e93dd20fa14f47de85c30b8e10644a94fbf849a02927dec0eb21193ede06596009f3713e4ac847e18a921f844154d1d8606048268ccd190a463472412c6f70971102e7cd841d0b8a170c7db90450dee)) (q (ReplayFast.packedGroup 6 0x25b412f86c3295a5d1c12f896d10f220f413a86c31a9a52b43f58373066e1b04387975d0ffe09d4a568b47164e2d14221858f012e1eec4b888d3082d20f63618d4d0fd60dcc19b8375060652b436086b3196632ac65f85bf0e821ffc387883d18024cecbaa8cac907b52b46578cb3167652b465f870f0ffe02cc0c98091089e20f46584d4da95a178cbab4a338e2e03a426948dd8e821dbc14796c912ae05d4455c8912a2121e612f8fd112da52b43618879111f223c13f82731711223e65e827516a521e64b6825f295a1b0c43c974f04e609fc40385c90b721fac1ba83030d821b0c3598b8b16f65dac5ba97630e823f244b38b2b2afe4cec5bb487992da097c3f58375060652b4361974f0d865d1c40385b90d821fac359887904ea2d145a38b3f2ec611143a089671f9255fc593933b168121e640385b90d821b0c3f586b3196632c46558cbf088a5d8c3a089671f9255fc600933b195920ee389870f1a45097e4b6869f04bd10866a58d4f1a8a352460c84211a8d1e3ea568ca1191e324464a8bff1926259464d8c9708431c4c29580e90b16420426a88fd111d097e4b686c3295a3f44b81896d295a097c2108c8e84bf1acc4b686c30d8252b43f5837505e60c0c41d85f303be5e544558d430bea184c13c825f2a3e1dfc2cb86dd16be2d845ad8b6316d2100c32b81c507ca48d212fc3691b7a361c6d08a331ae25cec6c787ff0cae16fc05a8741038a1da44b0895711ba21e4abf8933298e52c412f878f072e4fa2210c6b312da1b0c36094ad0fd60dd4179830310765e544558d43194e32646508c9719223254bb8874127365bac2108b389a8732346aa8d4d1a8a350c6ad8d490b7e0d9c3a087ff0e1e195ca8f87690b2e354a455c96d0d8652b47e887eb06ea0c0c41d979505e61b0439a88ab2f2e35746b28d6b191e358cbc7579792da1b0c36094ad1fa21fac1ba82f3060617cc0ef883b2f2a22ac39a8373066e5cd4bcb978b04f22d7cbc7c27912da1b0c2f994ad0fd60dd418181df0cae2d6c0e292450dba1dfabc5c7eb0d66329c64c8c97193632543ff85bf0b1214acbc7978b267625845ff88fd01d21352bcbcd87194235c432b81c52462187c92248ab991a352c6a68d4f1a8a356c6a486570a561ffc221876f12c222ac1e757358e2636a26a9d7351aa55e562f19733ae663282bc9cc99192e532464f5791821a5af428b578f9922324c3a087952afe259c9ff578d84f22d82bc5c7710ed61d046b68657192135d6493895b0e261dacbb48d74af135da42e85439ae065c145b296eb01d250e40928b5d2f0f09e464956ebadd62ffabb4c927124a256c4a7876b0fb64ffa5b2cb6504f2326ab71d6e3194d35662dc87eb0d66353c6ac8d451a8614a4389880706ce1d043b5896112ae24ac499942718324cec9e68d470f2a356a41dc7eb06ea047c4b686db0c4e188c2e487eb06ea0c0c1b994ad0d821b0c2fb97052da6505c41d9768aa9f025caa757318a2e5cc4288578580fe08a2bc1ceb11d2e1c4c70657819dca1c4c70d54d1a9665344a64577f8aca061428c577d8f26049cbbdc7b52ef3389c0a857778e2e224abbac79506315376a6e946caee71d849834d8faee6363c6d084431b29363e22b8d8eaee7361c6c084451afd590eb2185d0aee3326464b8443192948e6bb892389ac71c3c3868d629b1f112c6c75239a40607a491c577183ea07c48cf576f8b12105abb6c5a129155dae5be844517095da65b18b61088a2daabb3c5bb2ced20f62c787bb107a0312bb2d3430bad5d8e40383470e1e160c3dd5761900e1762bafc093184120ee229845f1b1d1086049819301621ffc387975f0ed61da41e3842110760312bafc093032602c44b0884101895b4e14e96d30042006c060575d96f209cc5a15759822e0bc2babcb4f2ea709d465c574fae9e09fc1398b72ae9f2cf413a8ca8ae8f32fc13a8b54ad13172422f9688ae8b09e42298d4cae672dac13c8d54aca35374b28570596b2323c13c8d42ae0732945b782791ab15bae594827918315b8e5b882791ab53f26403870f2aa925b63f583732e6e5c0c3f5949d1f920dd4b8293792e661b3418183730c4e188c2fb896d2eb60d4c23f829b023e5baca0b4fc9ae9634da4b6c7eb293a0dd4b828fd12e821c3c9bc86cd06e60cdc18186b30b7225b4ba6933b05363f2413f81ab17565b8c5d14fc98ffe337c67587412ea925b638787ff05e6161caaa96512eae25b45a88ba312b606ac3a0876912a607c47e4897d23515cce3f583732e6e1fac36683730d5a36e4ba78b6d279a1f446168d97014e11fc2c2809322555c260828506ae075c64b81543f868a50faaaac5871c7a0d24aaa5703aeb25c0cb9996c4ae074de436687eb2e120a0414197032e8a5d1c1a284511fa25d0c1ba83732ea62d54a1fc70f287d5c269bc86cd0fd60dd41b997090d5a5d4e18186270c36188c2fb835308fe0a6c08f93c6ae135d4cb84574dae9a304abadcd3f04fe2ff2bacd737279d5baeb75975784fe114c68957558f2a55fcb5b567786ce59daa1bd4370bad5d262349748aea70a145ac5751860a1e0ab75d6eb17ad46d68da823521bd5d3eb618b6cae9b30b413f8b34ae972fd413f8db8ae9311445b15747968e0a0c64c5745969e0a0c6505743aa160a04b7f573d900e34f29e3d4170daa4ee69dc93c72e7a) (q (ReplayFast.packedGroup 6 0x45ca644cc891e6159566448ee519125952b71d27705564812b62d1db24ba0acc95956898c7e0efab21c5650ac6129c2da5551a38655429d5d64327565a242918ab8ac87590c58b56898a5a4eaab21cb050a422b029d5cb010a4a2afa926c70d25dd48f60ca93aa9ae3186cbae4d638b1e15ec7694d538fe21fe43f58d709aa31a3c203498fa47a263a5bfc07900ee06424c7d719059a2e1c3f58375023e5984181888f02ae1fc43fc87f526da1b6c9a98d512386358c139827f1aa62e144c78529285a1f5c5bf4d6382ae0b345c386bd0d7e1fd49f58a3d23861fac36d93532e9e1b04bab8d63285a1bdca8594169ac75a444f74d51ae320b344478b870d7a1fac1ba96610db64d4c3f887f90fea4db418186c11aa209cc13f8d531ac62e126a8c88f2eae49342918d512a175a24a858b46aab71fe413182652e494dee9e680a696cb1fe45b2978526f5542e2228b44a873003c00880c0a7ab036c1908298a67301741dd524d969609d465b523f851e53fa8d1cd390a4234aa717d3cd0d5d35ee3fa94d31aeb18fcb5e4d71a82607926b2c5290595358e2918b809ab314b4b9a4d5589da13d437b87329aa347fc11f8231225238bc9264d4d8e1e1c3461f4d47929e215a6a2d33928d9350e3c9857b024e5dea5f0d3d50bb12dfe5bf827f19692d96348822696af049438980e921025b940a64317832a0494b9388a7062d28462c2814e92cb167ca85495993120a0c50848fdad8a5d3246cd7432e81234ebad828105062d52445d6fd17c10b367e882cc8fcb0714aad478f8f9a1ce23b6c583262d0b6e31b867a859b1e3c166923d02ae1fac3598375293a0bcc18181bb05b617244b285df26a6165c22087e50d82178c3b686dd1a8635444698d452dc61ffc445852516be09e464a488b9aa6353446c979285b71faca4e96dd05b60b3491e87f52e66234c29187d71aa10b6e91e87eb293a0dd418196dd02ae06ec17982cd0fea5ccc4698d45100e1f5c6a881051a9a249c360880711fa48f46a287410d7e077c4458b830c961dbc4ab889105b607140f48b572e8a47fa47ecc991aaa2ce2445c4410dba17646a9819716711f9691e9378859b0b343c7d73b1b7e48f4a569702859b1f94b6e82cd0bc648f4a568b650a56147c6c1876d8bc61afc36091a288431f2c35742cda47a1f94b6e94ad27e6178c35f81570cfa0c0c0ef81bb16ca4f3c19b82f30d825c1438982cd279a2e0cbc542cda47a5b74a5687e527e60c0c6a287410bc62d94b82871311a64f3c19b82f30b921facb7582cd0eda590cb7183530f1e108413c865716bd0b3691e87e527e65c1407483031a8a4f3c19b82f30fe21fd44b0895911fa222c84082cd1a8e0a341a987352dc61c142c6970c9a8b3514648827916b535560cb84530bb11f96b6e923d295a5c0c3f5837506065b74a5686c1247a1accbb48d59279a4cec6b185291aaa36846508d711aca36f46bd83690b7e1d040e287ff0fc9358e6ac96dd0fd60dd491e86bd2676089c9e687351ac652b435f830303be055c0dd923e9ab35b74bb487eb06e60cdc1ba830305e652b491e97332dd65c144038d590a521604a1c942706a635d23f2c7950fc95da691e94ad16c95a4ebc68d4a8d9f17fc30286ce927316fca5987971271234e0ab86bd0d7e234c91e97692d25351e5ae97871a8d35465b38c9d04f23542bbdc1511c4f389c9ff56938d7e1af491e815711a65a4ca165475870a0e04aa48a2ea49f04dc114523fa49e483491f81e928e912862508514aed3287413c89ecad275a4c50d4d4f8b1a5dea5b2cb651a9d5cd63ff97348daf201438786d6ae6b0654bb44d6b824a0cec9eb4d639ac65cd46b557898d0e1aa2bb8d4290ee15da61a49768aed74da49b357698b0e1c3cbb485d4aec755fc3ca834312ce1ed249cc9131271545ea028343024a545abaec6370ced5d5634386aaae771b44b6ed23d0fd652749bc56d3875622aa80bc6c9202d590e3ff870d0ed5542e25295dea98f1c4c0748093219535364ad8d4d0e0e04aa9cdd1c30c2148f636186c702ae1aaa08ac5150a2204541dd51c3870a0e042884a3d834e0e143818610946f28f451f8610946b28d451b8610a3471fd4bc84d4d8e8604143f887f51206514c6a6514d856a470a6d8d14d1b7614846d8514d8a5a14946d6511da29a07a48a24d5b8ca2195c6514d538fe21fe43f5897b1707468c0fa8b829a9b141ca7f848519670a343824b8383d248f25bec6f70e6d1b5e36b87688faf12849f547718ee21f5c3b6496d8f9e1cd2469c98d13161842455c4a10a212286a858dbe91135b746d348798a4a0e54049911c907b03040c842cf8e1e201cbc442cb900e1c4c2be964284bf0a3c3a082cb04be22240be88aa84bf0b2c444888b113e256418d87d50ed1055e0ab869f12d9055e12f896d0d8652b47e8888f04be25b4a5686c32e9e25b4361887904be20f413f827311421fac1ba83030d8217dc2fa81ab0fd60dcc19b837505e61fc435996d3170a2de45c58b7516fa195c3ff870f06ce1d042df876912ae2564abf893311162ddc3c982cf26762e0c5958cbb01d20cd45bf8229010e165c0ab48a18bc62e1241ec25f12da1b0ca56974f12da1b0c12f88790fd60dd41818373295a1b04359883d11a64cecba38275066e1ffc1b48b47167e2d042df874104261e5414788a091a7) (ReplayFast.packedGroup 6 0xeea016d3f30606206cc0186c30dca3e5423a93f3279e07ec23b98072b3209642e086d1302660749ad826b1c324ce4b1396ad0d2a184c2fb862506260d4418f87fb2c9a4fcc08f93f3061e547c2e0875709ee37d4016875d170653c4702913d2772443c14491eea27b159c4498b3d1806335c66587ff0b2e5f1c6674e0589765ddc41d8cd68ebb1d7474a913f2fb6224c295913c8ebb159c2e484bb0b2e608c702913d227e224c59e8c03199e1d7466b513fa7720f1c89f4e059c0a14c49dc913f12161d7c318893f0cb1608e89e94f0b04336346ae870f1b1544f689e981f83d207d4917581d83c60b9405d819104da0c94b5653c58ea2145a8ddc3850946511a34ac3270d2938164498e0d18762e34702875d8eba5f1a89ed13d278a46eac0dd13d056a46eabedd7db107614ac665580d8d864d6cc06826aaf0717f42fa867ca9e3329c652870f191d387637e829a863b049418e94f12ae9353608f922a90f31c3c6a68e29172621e470e4e95af065ddc700870f1d29563e30c958eb033606457d8b250e262a0ac0cd77715f21c3c5395351a6a24d6ac0bc26b04da605605d81e2b027006405b81e326b55dde38697768df71bfc37d87fab01f1d343fd86ff0a313b1e7648e110e1e3b1ac03c81b0b821b0cc0293cf27e61f3431193db0e721dd4a8f87fb0b2e1a24c0387aaab334f3c361881b30061b9423b951f2d9a5664acd9114ab33206c12c98030d861b9423b93f3279e07ecacc86d10512566c97856cd84aa5b32accd80f2b3247cac08c0b704d9603e01d91f2851308fc4b481f510c621f414441fb8d8607ec313935b04d61a34b138353048e603605b822ab01739dc75983951d8121ee43d8288b0131b0c9dbd3b71c7d601e70586aeb00b1bd437987fab0071b843bf58018efa25b2bffc62b0e71225e401857f0e2e1e5444b85d0affb186c33b46a58e8e1d14308469d8d3a1a92a74c1cf29d2091c10757fb9cda0a145d356f78eaa5bdabfcc309280d5fde2d185e0afeb1d243c057f38e925fc61d5939d031610f2bf7c66f2c7d5fb623a86c110321b927ecc72b1fb1434640490d0afd7022c0b451ab87ae517a868c19708d21762861d0c3056a434289bd1372355008e0118408afd313741c857318e92145a257c4af0ac904562f985f7022a5cc425b801b07755f9e32187faafcb591433b57e3903a557a41dc83b2fb55f8610381be81eb03ec07a9447032204b46fd57df8ca64ee2beed57b0056511c02b826eafb7224c69087171a815f663288cd2afaf07a40f9921cafab068c13857d3802a0074037482589ea209427653138ae6121c989405d80ba10dababd7570a56462c93e82b12419289e28e8af8944b2894513802aafa317fc99c57cf8be617f435457cd80de014c02c843caf972d646b38285191d5f262b9924c80bb0ef402e934caf8f064c1a5809102e55f16022838aaf871a4c20157c186ba4f2abdfc6670cda06f2bb5d76b26e55bde08b950d26ce58d4b7b405180a2002abdec81526a55eee33888130dc903ce02b83df01db00ec037400381e6000c07657b9861e1cdabdac63b07b219eabd8c61b0bfa1a243bb8678af531894353576d87025ed2480c569120112863a684a091571d3445554b18d7652c24b2c7a112c95c6e3ce976c8faf1d343eb56f18eaa5c6ab1ac6472de154be1ac952e8a8716fc2a148478196211a74ec61b2c69349ebd897a91d52146c74e4cf59a4e33d2bdbc42929f55eae36c97aa83d748b40f591eeaf6b18fc30857b3900e1752bd4d7b10a525ea231bc6370c3e19eabd8ce931d2a148c74757af96062c342438af6ade71a3c201531b99f233dc22e8cf0a57b4b041e392dca487186c3555223830a15828c8c5790b0a3c2a11dd0cd04764642870d2bd244607b48f24cffa63648440f6924290e75bcc121c24308ba21ca419c8e31065190632081de928f20244a385d68487341c2288cfe846f090c11b90e0a6af4d5cb1155cf83da573a10bc013042d5eb6292852b15dd5eae31b861b0cf55ea628f8e9aa347468c22b846315a5468e5678459162533d667d8cf70a4633d2693d1a30a4a14b4693577b8e065deabd3c21321e150362b78ec29f83049c2b78fc0a49f50cc927940caf4b037c2785779aef21eda453ce3d114e0c72bd1d5250b61590e09a9642ae831fac3fa9740af4312942da50818c463cf2446c88d21014e6e3eb939aadd3201cb74579f8afe5d6a5f0c5230e7e2f82bcec8070a465b044a955118d1e1094201431baa2205f418d5477832e51dabcdc70d0a5215fca8457998b36177abcbc9a9088a2692a3bc0930b0a51daa4cc09329315e560d281a104ad5e4e9b49548af23013c0e64d459a8a0c72a45c59b29155e3e3ff94989df3112477c578d85864612bc5d29b0ebe4a72bb9d2972ee64c22bc3c6870d4d1a963528610aeff253c3d8484f909e0312b63c8070e7e148cb63577b81be12da9a1d3430ba535c636c8d70aed354cc5df8bacae3f013cb8f575b90064c5ababc70f0e262f92ba6c197100e1194b645745802e0094051574388e24d4aba0d4d308524d4ab9dd41711255b4e3fa96d3202d5cce06a84eaae4b005401180a2ae1b0cf462455c3801e570ab81c7f10fea5dfab7ed4bf035d53762c394dc917f188c35343cd917e0f32b2ac28f1ca53226b2a8c88adcb19449dc4f318066))))) (q (q (q (ReplayFast.packedGroup 6 0x247641088ed0c6e41c483048eba0d223ac855490f8b7616e42208567082613bcbaf88e38b7a16e424f85dd1d9921fe236803b072212ecad783d500121104a3584df10fe104cbb488e3123a41c4830909b11d718dcadf88e491c71a24345855c90ff42ac84f88e5210641c2419cf8f099a42aa29bc4c9099e3e2a237c68b0c210a2e31b95d120e10266484894c8087402402180991e8e0024824875f0b7e16f42dc86d5018614dc23740998012185404c822f04a609547d19021058a1b540fa90be8133192c236844101320a2c35586af101a029c9c885bf0b7616e49d3971b1de911ae2df85bb00ea1a141fc428b8b7e16ec34186890d161a3481c8fdd00ea0fe446288b111c618dc81a80a7068240e4b8d828a868316fc2dd85bd0b723c541d58ef4851716fc2dc86ad0da211ac206904d2d9a4084a98828b0756368477e83411ce10a2e2de85b91ce636b41a08f20813311040538cd52c5d010e804890f008656a47a3404388da16ec2dc80431ef2026414588331d3e39f42078097082640e462b904d0d16168435748338b7620cc344868b2072103c73d948b27e920ce14584410d5e33549fa844119aa16ec04b841318aa1664826428b8b7616e46bf8d851b0e103c2099039209a1a2c2cc86ae813300bc2df85b9045e091c1288fdd20421b540618071028a11bc4198098808711b42df85b90086530c11786d5018611bc475887f127a079c145490f801240247d190490ebe192c2dc8441121e1e1c3bf8ea8921f243c7b3c11f1ef1243e30a84cd00660b244728907121e24244108869129a18dc79b81b32b9a40d480781e703da3d9a85ac5fd0d55402623683c1079256bc824446d8c4a11b2473c8152fe914de473890b0a6d23962de85b92c5911b600490b508da402430d90510c4e3e8c4728f470b7e16e436a896901865662472c8e52d9a4082472c6271f46186c82890090c260b149d985bf0b721b540fa823d11ca11ba9d9c6271f460b1430d90512012184c23081f5047a42fe0d788611046198c474c75f209111b685a80092012189c7d1846d20420b143138fa30c36184c11e90510b7e16e436a81f508d6239647281ae88db189c7d1861b20a2402423696cd1e8d11b62df85b912d2219c47480c308d942d685a861b20a142d6824904d0012189c7d190090c2616f42dc875f099214bc485893f0daa07d433143f38b7e16ec1f950a789b65062838c5bb0b7a1ba424a50098c363e5e82883c920913d9e7fa93b31f850fc625f90488013402482a958b00123e5c1f890b52176429c312935d20e23d9a1f8c0091f2e0fc485390b5217716f42dc84c10a6220c4841c8ed120d0fc631290bf06fe0fc436a90711ece01041c884d721761034841868b27464e9c03e84a7093e4072838c3f1081e104c84190bb0d16135cb438011072140762de85b90882177478e8aff2b810fc680e83f1217d4076ac5905487e30fc480e9055201216f42dc95ad07aa42d483887650c6e14dcadfc90b116956b6acd9054ab1318b41c648e180ee01f49a643f1a0aa00ec1f89589217d0fc680483f111c22084473890b20aa16f42dc863720e20f5485a85310976523a31bc5bf0b7a56fa1f8d055007640242df85bd0b72110423586d107e242fc30f83df041a19ec33f86372f6a0474bde93c52f9a3bba79bc1f71e6d0fce03983f2a013415485a83c92b593ee60a38592906316ec2de80cb092d03e61f988af1235002682a804501f24024841800910625f6c85f861f216a600c1e083c31ede0e3c8388f6709be587c039820b1f7208fc06180310135600e82a97db217e03e48049083001223842df85b908da5a9c0618f66afb7415407c90092106002447083f18b7e16e485a83c90daa11aa004c5bf0b7616f445788ed07e20fcc2f7800900e612747b390a709be5382804d0552d1a402206ac0d500555da62dd85b92ebf1774769561f8c7656ec33e960b8e924faaad6d58b217d402685d80f920aa01141bf85bb0b7a1894345939707220f0425d84df214e247424a960b0dce40240d386112c3e55acad6561f8b7616f42018ecb076a1d4428855ad8976587c853491d8b7e16ec2dc88ef11e2238c48e846b2b5a1642b0fc5bb0b7a125c24a960b018e1b9c14f9008ab834d0401540f9ab8203e484155c1a0aa1034ae040f9ac3e3d9c82a80f907aa3dbab0fd05508265706b4690ba81f34154022837f0b7a16e4220807d2b82058c0ac86252c524e8c3458f6f2c4603e426f8fd70ac254fc35387ef2682144457f802aab83415402280a2ab3311bc472c8e510c554ce129931085271bc41495349808e4d22a78c46908aa388a692c03900ae3492a54d7692a6639f42298e74a6431c8c3949016a36b1a6ca545153810e587a3aec0630eb943f633586650c21436e8da823f046243e210ac01304293a5699081e4805b206ca4e802c9c5b606c16482b322a5381604980951835353604a975e83f707ec9e74879a1b60acc87e402d90364f3c01681fb8fa2177a016c6c31036600c372847527e64f3c0fd8477300e56642e0802d1c16557c12a824b04d609b40c380bb0eba381418783032656078c3f793d929a65be4a478e95107653c4449951f0a9e353470888791c5953c608f913f277207d48f7483b9076331c59e8cd71986300c4498093227b163c0c9978e9c0b1bf4ae0475d8c8e) (ReplayFast.packedGroup 6 0x530a021c46d075a206440795b1088211b40218341075e1fac1d688151032177421b859707560ed41c4867720a10ebe1d685bd075e0ff440a88191e463b3c2308bec87fb11049a983ac87a719bc37243af875a11049a9800907a61c341d685bd1032203c1d78ed087a711041d683410b7e16f41e98ee70b2e178440c8ef117a2118475a43d3875a0d04236844107a6165c9d385e129f22064ad843d3875a11042de8ec126a620645ee43af8eb21c345f784611e490eb63cd83ad00860f4c77d43ad888223ac004834107a60eb4782879b086e10e43fa86c103164e7484143ad87a623ac3cd834108da16f42dc8441094a129c1c083ab075e0eb457f8f030f4213ac2788bf30ace16742cf80e31e42320c29b83fd0b7216f457f95268a6f16f42dc8aff02f63fe49a68e730fea405c6599516894f129447583410b7a16e422094ab1e06129c1fe964a894f11043cd88eb07a616e42de94ab09e23b3425396471eb1131e2308be8894f16f42dc8aff160202f4a9344a587a623ac1a0846d0b6e16f42dc8441070a131c29b8aff1e06129c2529017086e0ff42ad854d29be13d2263c3d30f36010c77d43d391d61e6c1a0846d0b7a16e4220837f07a6131c41983ab075e2bfc78184a7094a0e1c015901707fa02e49a6483386fe16f42dc853715fe3c0c25384a5070e135c80b901d087a0ff46c245378952127c57994c2898f0f4c475879b0086002422083c10b7e16f42dc83d507be54ec858906d214641c447788b112120e849c7852f0c5e3f543b194970402406a1e9c4c7001211b41a088eb0a6e0dfc3cd804308823e2c84d83d3086e10e43fa883303164e7447586c10b7a16e48348f1ca13742c42668f929f1712ecaa14f87875653bc3fa8436906716f42dc89b317d20eac25494c2898f0024236834111d614dc22084c728d6402229bc4bb0722011429b88330a9a131e7c384cd098e426a7c3cf8b097e3e1aaa1c045072153d609a802aa9d716f42dc85bf283e3bba782d049099212fc826854d20853ba63eb861091d716fc2dc8ae515c616f4777879b0682010c23688eb1dd2127c278803711563bee1ec90509dd311b402183410f3623ac82888550b7e16e477485bd1dde043400485bd0b7216fc77797311df61c4c71148eb8b7e16e45728ae30b7a3bbc1ea803b072222ae24f88ab2a86144c3f78751030a1ac430884010ac91e6e23685bf0b721e6c74488eb1d4356bc80948eb91d611b478248ebad7a1e6e1a0846d001216dc2dc844111d60e1477e849f09523a8455e8e93202e530c28583b50f4218443fd8bb70f363a9c2308e7c8f3716dc2dc879b10263aac3868ea8a987405c21b843d07f6062c9e286109d4323ac1a08efd093e11b47508389202741241e1903485170a2c8244ea19dfa23ac1a0849f08da0e247508efd076a23ac2858341070a11b42db9013298653ac33e820d2d5553ae40986710ff65f4c3d054c38cee556433d50138fd61b0416d975d041a1e12475c8eb1df93c1631d95af1d413b2e0c2818b20261592475c341088252ac47587f50fe210bcab6851491d7043422094ab076a0e041a0846d0b7214543f7874d17e64d341fd8611002a0e3455e8ea1088252ac236851506820fec1c085b91e0a23aa5f9c187086215921a0c5bf0b7616f42dc844117e63b2c78a8ef529560d049d1d3a31d3d52ae289851103161fd421e4f178b7616e42de8f150fea4faa765d4c317cf3c5c2dd85bd29562f9c74c845b1d95530e5f993eb08821fa49a940238046184278bc5bd0b76206478b8ecb08c22f9aa55c5bd0b7616fcba18eeca917203c9a953a7901e5fda750c04320a12fce9d384410efd2f1640c85bb17e62f1473d846117692f162dd845908ce2f125f9c5bb1d423b5422d8bf2a74f16e42dd93a71d3e50662dc85bb27454e9e2dc85bb161216fc77a85bd1e2a0e14236844106824e9c78596d3086e10f404093b38d1610229d3c5b90b7611040048ed3274e3c9c2308bf0a74f16fc2dd85b91dea16f478a86c12fe63ca43898e36a7472fc49c8c45b1da5468e21b84390fea42fe0c58518a10716f42dc8f1d20f716f42dc8be920d3118476650598f3a159280ec43708721fc4a7550098aba157c3f894f49ff304eca554feb957a3c164d9845b159d2f765ee84611e091e96b8184368f431e843d286109eb32fa42308f1c9e9b01141c74efd8b7a16e47668e9b08b62fa25f7cbef0e1a2fb2779c5b72fcd3afe76984591e4d39c60428408923b1fd42178518921f468c55e48eb8c721d3430848e59d7e1c3475e48e3878256ba43fc9691f450a2e264904c808711b4804804310fe561c004846d0976238c26b828b121e239448388ed20e223ac7ac490f89760a2c7ae88eb87aa4d72471c4bb06fe11b40048441007656bc1ea88eb121e3d748328637116a22cc1d288c720e2426c471953b2a6e3fac235907b274601f4253849f0daa4072471c44111c61034af1907a91c716fc2dd88e31d6d243e00484bb08da56bc1ea88eb00760dfc2df85bb08821d7c47289071212208448e894d0c6e137c7a68f7d2b9a3fe40d380df0e0639c4487849f27463adc20690589ce3405c21b843d00fa361605e802a921f16fc2de85b91de63bbc40a85e090ff4024021846d001200ecad7839107aa12ec43f890f11d6135c145c91d120e2394832828b2135)) (q (ReplayFast.packedGroup 6 0x2f9c220802307fa2f120bdc023103a16e40bd85bb0882008c3f487eb00121bdc2de8f1508660d020bdc0090dee008c3f587e70fd216f42dc8441075e05ecab585612bbe06140c0842f086214544198f031906162c84f84c11f1e232c8264431885e008c3f380090dee05ec2b081850fd216f42dc85151d9910be220817b0bb9060622085dd00121c9c37c87e90b7a16e42508f211d9a320c7188e730b1e0d24802902d051e39641b582ec82f7008c00486f90ace1f14217859709c6167c39287d70fbe06040bd85bd0b723c847668c831c623c7c1a493ff12e221440a98151012e3fd48108dad056209447d1442f804600243e2838f10261cd21d7c43717e64d321c7c5f72bc90d0685f843c8047002422097110862008c37b86f306820e3c7658514871f002437b85b71e2e60121a0c00900461bdc21885b70882601421794aa80470024311844108620d041d79711004616dc2dc838f15e6127ca5583ab1fd50ebe1c2838307021e921c7d017075e530c3d0861107f64d342ad87fa86830d042189711004600242dd85b908823c2c26c843329550d062189711001216ec2db85b9071e2c242378341076a10bcc0283ac868310c4004844106821bdca554341888216ecb8885b9071e2c2c58484310682405c21e818b08de00249e283ac868300242dd85b9088218a430e834107c63a7a237d7110b7216ec1c78b09161610c4004844108da11bc8d184370dee405a237c5b9071e5c442dd843108670eac9d1438f88625c4401180090b7211042199009203a0e1437b849f0a160eac1da8af31d260e3c2ac934c871f0024362976d071e18747cb443388625c4401180090b6e16e42378187086660142ac87ef0ea2158424f8af311c911be2189711001216e4220846f0e5e1fc437a843d07563fac472472f8b6e0024218891d088211bcb8880230b720eb43978af2923b1bdc2b08185123a6012397c431001216dc24f8561030a2474c0286230862110421e83ab08de0fec1c197110b723fac3084431ae22008c00485bb0b7a16e42208f1516022bfc7818d8512ca3c84393879d0e5e405ca7b83fb0c2210c4779843c886316e42de971116022bfc0118f0300122594790872f0e4e16ec78a84411b0a1e7480b94f707f618442db818708621584b228efd09ba0f8a4b2d7110b7a16e45f78d8500465c442dc85bd1e0616ec78a8009088232cc6418b0115fe1b04311896502623b043d687330cca1b92760c7a10c220fec2b14cb38882002436086230f5a3614b8885b90b7a2bfc580813f19663b047678ed10e660d8c372866523693b462de85b9205a163c7664ecf8b7216f400497110b763c543d686c11966188c6c28aff1602520c9cc83fb0d4a1cca6c2c0232e2216e42de8f030b763c542ce859f1e42320c6c28ec1869238c26c2c0092e22008c2dc85bd1e0616ec78a859d0b3e320c7668f210ace1c1c3ef81810fb21ed44b888512aea2fa2659c5b730092fbe7ac8ecc886b16642f0402388824d4c01184350eb212ec263c7350011008e01184350eb2002426387cb0b7616e42de8f150c463b345f78c830b1640b4659956b1ce60cec7184cb389762df25f7c1311fae57640b644c78f9a002221ac0230976002438387df0b7616dc0c0817b0fb216f42dc97111e2a2c0457f909d086a320c71880e9098e0cdc6a78f210f3a4c8439187290f9e5ca41fd93930ff52f762da956a898f5c442de80230b7210d46418e3101d242742dd8f15097600242db84c71eea57645ee85bb0b7216f478a8e5923963fc41478e7302761ea41984bdd8e96507408586f92d2e04ec7fc9399086606425edc30f06dd131e1a48f210e461ca4bdc836e886b16e42de97110046002425d85b70b763c5421a846d0e723b342638f1d0d826012263c5bd0b72131a475c6f72c0d10d60988fd70b4257647e340238882008c0c5843511d64d4c2dd85b917e23ca448793911d3d243e3a4939c91d710d4011818b097600242dd85b908821d64b8888eb1d3e0eac48794b727392f66ac383e291d710d4b889418886b11049a98023086a1564220855b086e1d443a485b700126014475490f8c5218741f148eb8976002447285fb0e6d23961d6800890670024855841320923d7431494688f3739f45db84611d4d156e3f7850b17e515660c585b708821fec2ac8381076a0eac00485b91fd6188c3d045598a32156421b44358046062c3fa84350a2d14de5a784611a6d0e3e314838f002a1842237c6c9076a10f21a0d051078a40d2011c0090682008c3fa846f094f1bdc9f5446f8fea470c004846f0c46405a011c341001216dc220934d087a60141da802288df16ec2dc844126a62c22011c3830012188c3458022875b0e0c311846e868312ec00485b70b7211041a0934d087a0e0c1fd83ab076a11b41c498050c22452c0d182711fba3f0c1d6825b14b50eb62f097bd2bc10d060048623001211041d686f70fea470c36286c906821842236c62300110eb63fa94ab0a2a10bc76543418d8211041a085e10b325e1a1a0c6c10fea16e4a77890e808712a428a4009875a11049a9844106820eb42368043103216fc0048eeb1d6611845e740098b7e00241d68815101e010c47288190a6e118425345379e021c3477f44a797b61c345ec44a590aa404a236c5970bb90ff63f587e92fe10ebe2ff8603076a) (q (ReplayFast.packedGroup 6 0x13c2855ccd31a7e33ac69e896519bd32de65b827d1695428e65e827d16a534ae294851b1a5532d665a827d169142868bc84c922e9427e3e797fea13b096c8794f239e4657ca84dc2072b09038618f80e0a0d7079cb33906aa1231d7c918508390260eca83fd6430b6141ee137935b20db055cbc442278d1a089a835c3d907aa413a834d145055a471a827d81f233207c48f8502fa05e07d40f49234a05f47f40f8919c9f1b18147c6502d83e24372774c38107623ba2688c4491a214076804919503e2474280dc98f0d5e404e40686e4a01307d4beb50078dee0eb2802c7e90fea1b92423c4c1108d0c5618a96050435089eb56822700fe09ba1ffc3ff26993fc63e588be9fdb206ca304feba5ba4b643af92de9fc31b04b444fd5902a1d243c44fd38e9214527e3c68d049a3f827dac1972ec13e5e08596fa9f231d54bac4833906647ca7c7c337069e0d74603831b182d237632888dc9f1b08849fe45118a2251226a6cd4d16bd3e2ea6089689eeb102420296208cd719ac3524405a2a651742024f618102109c2024f598bfe17dc33b4f298aa65f0a792c11f040a51c4a21867c9e474ddc4a14f218bea03aa78bc2b3058a0b248a84f059e0a0ac416192629e0b45ac155915e9e03073c1374efd8e965fe277dc30b06d93bd6092834302a505ce2bd81729de7205c5ed4ef1af264dca1d7c5f5075d3bae0368b3c92db138c4b64ed184a24d22767c0730296104404e4ecb8c361b843534ec78bfe17dc33e491586ba0dca46dc5c52995152e1ae94a485431bf4150441f8c461aaa0bbc3e50f2e04a4a59854b122a05dc46d841e9d83212c449431984220c6275fc4e31d4318a41c84e858c3258ca739c36306e536163e693e727b5035601b80d499670f54b2048dd8a5a202423188dc91f323e44924bf38ad60f942a5c5d729ae152a5f7c34f279d2f9e2298e3c978b117ca3b4b0986ba502a57fd7cf277d2bce1a9837292cb0cf418d491d9d8e5ddcbc04293819a0a4a472d1eb081e47a2455c6090bf61aba446c7ef0a3120ce0d48e2d24da0ac48bc48278c361a9c33cc5fd0bea19e23e2c6010bf219e23d2c6030bf619e23cdc6090bf61a9a397c6070bf21a9a396c5fd0bea19da2adc39525ed15660d297d48a234d9c99e43eba9aa05a21d3c52d100e195c17c81c50ede5b244ab81752dcd094e6308ec90b0e3b12079c7ed04a603cc7da80390372081c1ba425381e63ed41f594d90be2002c1d384410ff21fb40c486e50daa094c1288f6102d640bc06181451669011e0239588874f42441d3904e87d703cc9b18fb487b71b8435643a781e63ed431680ea81e70f6c00586171f1a03cc1e083a707d61b5484843eb87ba413a079c0f31ede413a1d3d04f0ab213fc32e893b1286208443481b1000200cc7c890532d1641ac85083a709f242b21edd04f2d4e03ce82780f32b163e32079c55b209e414c83585c50b8e03cc30c8617217a002c1ed906f07be424485090ad08320f0c27c8e8481e73d84039904f006215640cc81b10e5a0fac079851121791cb6ac580888a231444164959281e7219c829906b06f21cb42888827009e01447e9820501e51cb67c8808909d251922add65920fd15662ad85590c4608f4b36902e8ab315642adc2311fd915662ac823f1ec1156685e872d059214442ad8559045e01ec827872f200e1e6c440829506265ab23cdc2c90066186442f81b303ea5a9c005472f80f608bc18f96ac8e5b156c1178f91047e3d8403d921e8ab708f481745118196032428845598dd61ba4288d0072cfe4282263c8032ca112ae31295b0894f11ec016847c86370bdc14787950ffe1c3cb5b8891113e0c6a252c28f280a03a444688a288df58d405f875c88db161c0ca9508886b1cb4392861088031b2c3fd43b3a85a1b921c3c19528f90d0631d83b6801311043bf80088047203c21a4009804616fc2dd85b91dea16f4777846f0e92527c2de85b90b7e008c777846f0e92002425385bd0b7216fc0118eef0b763bd41a0846f0e924fac2558ae3070e0ec42368ae50c221e841d984a500d600ac20085632c120022252c06b086111be2de85b90b7e008c777846d001211bc25281850e6e1bdc3798514894b11bc236800916fa0d041c385bd0b7216fc0118eef08da16ec77a8ae515c60ec43d080090ac24fac37995e088df11b401185bf0b7616e477a8ae515c616f4777838706820ec43d083b30012127c3eb806b08620eb42b24431827253d21a0c5b90b7e008c744834108da56ba1c3c46d0b7e16e401183871d423a221c3c5b9004616fc2de8eef00120e1c37b86f30a210e1e2dc80230b7e11b45728ae30b7a3bbc2dd8ef5001210c41c3810d2e621cda1c3c387115510ce3a488170f1110c62dc80230b7e11b45728ae30b7a3bbc2dd8ef5001211041f194eb021a01ac0369731115619e4a258730885f0d6ca5243af8c0a1ce21a0c023094a3e5a0c0c13102d505eea7987b4804711b401183af08820ff41a085b902f652043cd417b80461fa41d7818102f60024a4f8813101a1cc21d7c5bd0b720d04011907b1e3a203401183410b7a16e4236817b20f63c74409873300110d060c08023101e206400484410682165ca7c83fb117d0d06011880f102a131a0c0c0230b7616f42dc844103023c541a083fd1d3d0d060c080230b7616e440d8ebe8303) (ReplayFast.packedGroup 6 0x384b1a82ef2f820164037801300223d944198c7719e20d3c6028cb9032634ec65f8cef19c6335c40e836904fa02c4092828f05ee34fca94951f076256042ab8d2c99e352949e78243848634da65cc0e1106631dc02c806f002600447b28cb919d232b440e93f304fa4744a8f83b12b02594c2abc3bb28722274321813d0aae1fea65cc0e1106631dcb1a82ef00b201bc01a8011007257b46028193066e1ffc65c831b19a2547c2b39499198d0bbe08583030eaa0bba65cc05901c201bc01a8011007257b43ff883318ee337460281932a3e159ca4c8cda98ef5f045aa8b4f167a4f3c9f9834f06062d044b28b3e9067038465b97c1072631dc5a1883308c611045a883b11c8131de0708cb72f820e4c0cb8c77196a11941e68d3f18263f246694c7780b201bc7b283b11c8231dc2159438996f18eca1d4cb599f209f46574c77900e5f0440d94a506ea0cdc1a7811d060606440918c05178a31dc2968cf0980b300c7c78c0498ef065c5e28d0d29ba339a419cb4316aa2cf4593884b10662d045a8834f2949280609795ec8eab190c3aa95ba9117484c0f4924490770c0ca1543a78e820e9a1c3c1250b0a0cfc04b8386906706541e6c8090ca214b41e647b19812212c67247ab980e305c4b28c048edb33944b28cfc8e9b15ac2c2857d18ed1ace2c3819529251a7632187492b7507be80481ef203912a62a787aa894312840f4902c894343ac0fa90cc87631b046ba43ab9c5a20ca070cfd101c1090e5a7827d1971088e1c083b12be23f4a089c6870d121fea07bd2d90826443a070c06b0446044c83583d7095203843bf8d3681c30f5c1ea824325b2044c83582230952090c6848d3d100e2d440cb8a0f07260e0429185291a52347c1d883ab021a128468980b301c21a7469f85830bae5d6c49287dd129e5bbc3d840e1821a263c9bc86ad04de541c13591bb2796061c05b80f701c25ab2121c11320d6088c2548b511a7a090c1ea84530186344c1d58d290a46443a254c11320d60f5c1ea83d90726178c359883b0e9a2d3c254950b0d823902254c5e3169e261c2548b4b0a464b623a6c059022641ac1eb83d911163fb4089906b07ae0f541ec80590e9a3f84720474d900e065c35183930756542c2548a0113fa27bc50b80b30d761db2254c3ab07621a6c35086a30bc60e0477491b50e9a4fac25496570b5632d46808d0f25f6346a65ac52925b1234e69195451a35222e35086a30bc60e0469d8a0b1a0e1ffc720881b085e1fd47f0942d06e630449f584a9066e024c0c981731a5d1ace69c8d0b1fda2d4c22f8197111e32f465280b10d46350472088030b061acc36093171a29090e12183d707b2222c720483d96fe20f2445c88b04aa1fac1b9488b848620ee1eb83d90eb7263c7204243806a088c089906b0702283c121898f26f20854a834243822641ac1118059006a283c1c08255049a0db41b9811d23a21f9c3f68b7f06660cbc06d802a84470f5c3bf86d1022641ac1ec824321464de4402883b04460cdc1a7835b11162cec5aa8b4f167a2d0459386b90b721c3c3ca831b0b0e3f246a2846d167e5d8c36a825b0eb60c0c90e488b84fa32fc65c8cad1ad23002111c83b0da2090c9bc811320d6428c1eb877f00b20dcc1b682f300d60c0c445827d13de32fc65c8cab1952065c234870f12ca5e747e48cad196e300411191c691171b441219379022641ac851837306da047c181806b0fce20ec1ea80590702261c5aa8b3f1dd625945a08223005604cc19880df210213c44ba8cb490771b4412197c126f1090e089824310225f044c7826b15e6089a121c1130da241ac02c883b1a82234c65382430606456a41dc1132a060f5c3bf86d120d60e4c41d8b531e5e345469c86b70166065cbad85831a1520ee368811325ee20ec8d193671f221c0c14f8e0b0d5920ee97b81132a060f5c3bf86d120d60f5402c83930702090c4c7907b04d655ec05680b70d1a1aa4311806b2a0e20ec7f5828311162d1c5a785290e1a11449844feb9672328464c8c9b032e11a435b979e9077549c8564243a5ee044c83583d707aa0f6402c838100d60434121811f06da0dd412587eb04d5090eb3395030486092c13587f50a2a4e547f586f72a41090e70595030efe0dcc3f487eb0a2a09acabd873b095a128c12683eb2a4220ec12192dea5ef044ca8186d100b20efc918c5f32bd13fae9e38cc9167a11547f5515baa065bc4b4483bf04de190ca7250138d86404a8a1c33d2a89236637b87388a23462c8a182b322b5044e99e83030c8e3e5c99e811305d348c417641138a2201ac99e82e90225228646c88a0a4631fa41ba45118c8e01647cb9635016e4f0428892f704d914461c081a32c6a4cf432383d90fea1a1c36692310a22382c9b4830328814c86668852919954bde0418190a4c74fec308868d04d948d63a59568a4631fac361898f02ae5e2439487809a8b200c2c38d44a43f2db4b618db8a2d7540c6a8916aa3a30c0c8e851fd8bea576a8f4c69506d61fea8e8d7c12155471e1c083ab01824eba8d1cf91233b037c9b3516b81a209aa8a9c6f7096d0ffe05c83fe8e531c8c3948610a2a30d6c1b6514b9c76117c5cc514588d2212a089c0590c8e4f0499e963503460e040158113019e0482879c0c302f542fe07a8120a17b540c06850b1816e02140c850ad8946)))) (q (q (ReplayFast.packedGroup 6 0xe0c1c283371fd63fe4705933b13623cbc4c28995053a1ccc9a281950e1e350c860d211056249fa7f5c3371332267418d89949f233f447f58f91215701b43e24f91937a3fac4dc8f910ca601b44c44f91937a3e44855951f136942ae4d5837f21564bb2857c37f25d13e464dc88051ad226a435b85bf06fe0e14a8f89b509d61c1c7c890ad9a2a26b27c8c383070a148c39f92ff215e43047c889b09fd735a47f589bd2baa547c4dc89a10ca226a422689b509025caa855c5810ad2261463b89b09fd7007c00b955900dd099e7f58266a0f741ec58b8809163941ee4028807162941ae1c18aed16222c6497d8adaa05b0db4b5585f90c0e0d6c354501d86be502a7f5cfeb279a3fb62fc86070d5d3fae9e6842f0e5d099e01280170146099a7c8c78d0ab935161a18d449ecb48448e282a9239d27fe43c913292b309fc4ac42679fd635a42fc860706fe27fc7b28fcf04ce1aac1ae93cf08fe40247c880932215099e40886a31fda2bcc014801f004a181c300980d045604f40f19473031e062c1ba82e704cd3fb63e094a49f9f0e0c1c2962a9ecb35a42fc86070d5e1cbc70586c3005a4024a52833704963f3ca3989e9030e54147b24fcf9ad240247e78fed154d402622f844915c93f3e6b48fcf15ca2bb4359c7950d653f3e049819307063fb458c858f1dd21e54891884907ca227c5858fcf2a093fb6049837f0b0a44424ffcd690bf2181c56389d513fe1abc3978adb1c1600b454e8ad10f2a0d0c22986b293ff3fac4ff97c104fe28a27f5cfeb0bf2181c35586af15e6603410096aa9c0b29bc4e58a7914ee224c7028f329fd75f04a56872e9fb3114c4534fd3a6fa38f27c7cf8f0da25f043974f918706275c4ea89e125f627727c7c6d10bf2181c3554af390222bca7bac81129393d964f089cb139e27740cb91429e5f3cbc2bd858716153cbe4f0856d13b93bae775858d0b0e2bd2775c9d90afe2782774c0931de9353e07487171a9d38b604997649b0b166c63b4d75868651b26b4c6cd07020e0c05f843e9a5b0dfc9734d238e92470a68dc38107061b0421f4d1587020e14b084d0f86fe0e1424392e299e30e14293852b0a3a2c5cb058b0099c31b0421b4c77826254125a6c5890ae22c42200c9d9076352941d88187279e2bd40988af107020e0c200843915ba4bec564440195ee0ec40c389ab279e0e041c1847f04fa1002475c56b15911e2e05f934e88df4cc41b943b1876229ca200d34f14a10ec61d883cda94a1cba1d8c60b0bf2181c779873707621e7ca9894030fa6093440686aa876317e43058ef30e6e00a414f816d02de56a408f82a2844304940ca88070a464c7c4938923124a256c44f93a9273e054415382b50255057e184947a822f0434179812081c3206ca5291e906e9010e02180e102be0f341d88f65022e17f43218647301a1e2c7ca411782be0384b5e8ce12a05010e1e680e102be23ac23794730c8e0ec4abd8381236a2d34110933d0eaa100408b94a10eba016463b934d00863dd263bc05900de00dc009824d08ea1b8c63b4cbb903632e6181837498ef1d547b286a10d46092c65c939b0b564e240b8813c96934a7490282b7256523ae1e680e11eca057c1d88b4d11d6540c02c83bb1692062c9bf821d1036190c63b87fb0d4611ec9ec85df0a9e14525a6d4892a06594a475c05900de004c1d88f650d3a204c3fd960b021a1bec5a6846f017e4dfc42a83bb043a1e0467888eb2a4a4f625a6d35b294232ec99e43cd81c20f342abcfd10cfd1006008945e879b03840af8b4d0aae3d9402c839319c2540c5a49653077653ec0c385ff04d637d400980370802087414f8f91079933c63ce8fd9096d0f3610e85ff0be63f44be090ab0e6633c440e8481264a4f1c1e64cf184960dca200c0e11eca01640af8b492a0653ec13583bb0c8602dc67884010d2a0dca678c8112f9d0f361e68cd099c30164070806f006e522499e81171a3932eeb059369283932dea40931a879b2cf46698cc51126065c1e64b7996f20b147824b7996f2451c157913896f30ab416391c8969b00e4a2f4b49aa0653ec1374a018f8e1efc3fd48d3af4616d22abc0e10aae522499e811700b201bc01b8d1c8aaf057c0708f6500b2540ca7d826f030e37d4194c03b209d0bbe8f181f1232d057e07080592c6a01bc01d803902be3f4465b904e859709ec5bc42a1a79e120a0afcfd100b203840378035002658d47b2815f197a428c5a9888f1a7a32941d8842f10360bbc60a8373112633841a7824b19da0a84685828f0126438c12d90ec82bf0164070806f007600dc7b28557131e4de440d837506e631dc17983370882057c1a883531f2a56ecb5e8a010856227465d83290b621fec6c284f50e7a0b2c5aa8b4d2f922d220afc0e10aae4de440d8373131e5f4c7b2838102be1f043fd86432b76236ca25415f8aae4de440d80e11eca263cb1a82ef00b201bc00982a118ee11041b9833706ea04741798039007600dc7ca83632b765af4500842b113a32ec0af8d8509ea33bc28a873d05962d0c59e975716910b2e165975319410b2e0cb88d32c0214a466b82cb1a1933be37d84b699c732ec19493d899731a841d883812b7646d43d088da98ef32dc3724c059032177a500d5812d7920ce1aa94508aaf0164070806f007200dc01a80110aae0d6c50081688aaf) (ReplayFast.packedGroup 6 0xe149704a9994d629bc1bf82b7058a0b0c8b9860b0bf20e0c07e811f1a2a2b249528acb0e72121cb8d8acc95270adc16192a1023e461a542c11f06d929fe01480172cbd29ae1bf91ee94d3009400b95ee86df0cdc40b836e94831b843554a3b8bf2005c49e4a198d721adc504ca4d1ad22b1a501c37f07064b3a4fdc35b1de527de31a9790939b0dfc1c2922b25d527162b594d09373024c062454987060e1482c44fb89f615224b9c381070633821a5c38107061b0423a8436868f0c0c174831f06d90c6e5028af70ca62be2133c5991f9d05de3058029053a54ba0a9c26702a60c6c1a3834b02ed11be1a8846e92b33c5c782434ba79a1cba0bbc177068e27941a58285138924be1f08480912b047c9dc434b861605dc1a389e51ad2275c22a89cb0ace0d2c4f4860f8fa2502a1a5d3f313c20e141ba955906da1fa44f3833705ee0b3c29193eb13b50d1e1688347069652b44e2434b8bf2181c9e6842f0d5d0d1e40d801f0c0e18040f381e31f22007c30081e703c64d6c01681771ad2275c4e589e108a600b44f094a5066e5aac179818b0ace3f444f38347059e183c4f4434787020e14291851313b50c6e0a9826702ee159c2fc860706360d2c81683470f1b0d6c357451985ce078a1a3c5f9002e1e349a285190606182c2fc8a9914d20d1c779830b0e662a5c4fb870f035647923c6c60b0052382c1b9829f0f1a205cbf1842f114a22541818a92914b0c0c5474895a79224944a7830315322a1454b8795067a4ffa3c6c2e914d114661818a208697182c01489cd06065aac1a58e0b053e0ba21a5c5f90c0e1aa218dc811279a32e44e6415384ce1e340a98e0b02ee35a418d80b315da2a7c7e8834b14e22594575431b82a6382c0bb856706360d2e0c985670c1600a47e8829f06960ba454b8a9914d22a143ff870f0f2a0d0c0bd809315110ba6181810b05d10d2e0148383070a048c0938125154a2a142b283030216544a18dcd690696382c00f860107060e14168831b0246049c0928aa50aca1f9c3f8949d06e6078c53f434b87020e142de85bf2c222b7a18dce0b032635a41a5892f1fa222540818105114a25647e88519068625cc18d8a7117ce29e24b9cb1717ce2baa452c381070a144c55148958c1617e439983671056060c4248895114a25cc5568a6b06924f5c0a88aa101c650824b9c97315062c9417b920a92e725cca02828f11261ffc6ba434b86ce382c0c9882f020604144ac8fd1069629d455189651609256668a8b068a333f440828103279e0cdc1a58a7515460c6c582434b87020e14289415382ee064c6b4860b0bf2181c3008381070a054c5158a410b7e02cc1a594e714420d9ca5a8a3508a638f449189591056040c082949d145e1fa428c495987060e14093812514623fe4511434b82ee054c2b3834b012628a21a5c9ed1ad228ac0598a410326182c2fc86070c020a1451d802d146a114c401976482a705dc6b48153005a25641a5827f14190d2e2b3834b04fe280a1a5c0910326114c13f8383070a28641a58e3d124a4ea477a8fcb13f63fe45044959a95a054a252c383070a2a6c7fc8aba82a705dc2b38d6912b20a0c048813f07060e145748b2113720d2c0a98b0d1ff2129455586b31629054e0c9812702a64ea44928fbd296a2c524acc95902ed26e62248ad4933304fc2d8478d84ce183e40887d106e516beaa48a8888970d749e7417782ee26d4016844b279e16bc3e889c08b5f17e430387ad0d51129640e8e72889705dc4da93cf066e4fcc179802d137220746b489a92abe382c1ae8985133a26544e0844b13561c5c25283031331112e2cb89a5290e26c20bbc56702ee261430789b90896382c4ce8f2f0b5e06543519547138116be6b497968897183c4dc881b02ee112c1b987d106c5112e4c6860f137205dc4c28e210f1a2494a528177130a0e141c18ff91362049c30789b90d8606542e48d691352159c30585f906fe0d4c4e085af10061e4c71e8441089639044d0866f2ef21ccc07184f08f1b05dc4c2898d1c420e141c18ff91362049c2b393a90f19183e3078fd1137938861a289948c1f20242b38177130a06546b489a908a2175c49586b70b7e0e041c28e21133a0d94307898d1e5e24dc3a0873f1fd72664aa489ac9e5f1e54be089c08c1f38844ce88090ace05dc4c281951ad226a422885d7124a4ea430794789c4305dc4c28d6913521144705898d070a0e0c7fc89b1024e20242b381950bae24949d489950ace0d143c6ce210c1f025c4d241779ad226a42df85670c1600a4797899906ce05dc4de88070e82183c4dc86b708a2425449189330f1a3fac4ce83512e2d425640385d10a4642b27f5c383070a1e343cb96191361183e40d93cd26760dcc7f589c082ef159c7978607102e556430781771f2310bc99d980c82ef159c797860b00520a7440b8d6913520e0c4dc86b7101211447c8952f2e3626944ce817713613e462fc86072abe1aa2797cf2f274a26f2797c99507020e14aa489ad0e7e148c40394e7131235a44d482fb197626e42288653212a1742133c2671f2232ec4cc8f2f1fa226f43a08f91005a26d44038d69135216fc305802907020e0c9e68fcf130a26c42b794a5066e5b441a98995133a0a3cb3b926f083649ca797cf9110360dcc4e08fd1137a3e4401689b51036182c01485f9002e)) (q (ReplayFast.packedGroup 6 0x7341bf91ef01e207ac1c292e107064b3c1c092c5073229a488780310152179c2f585ef036a217c41088ed093a001c1d483e706af345456540a986fe47bc0e680f1052a29a48878031015207ac0cc838525c20e0c9678381258a0ec41bb8357019a12449358f6d25d618640da885f115e21741cb83f88733073414a80a906fe47bc07881eb09760e149708383259e0e0496283b100520ddc1ce848b07320d5c018931d221d02a61bf8383259e009400b807500e602a21ccc37f07064b3c0128377002e179c342836f015349248878163049a02a21abc19906ae0e641ca800d103e23dc42f83cc86af06641fc8357119a23241ce8869074a0f369e9849c86af003446683f8852b073407889cd0976182cb0441eb89760dfc0f59173139a2f9c16187cf255d07ae1bf8a7f023e4abc15b928e81e30dfc8f780f103d60a941588b0c83d70dfc0f592eb01e247bc0e683b1052a139c5394295870a0dfc97080cd03323cc48b9956f070a0dfc97080cd0de20e0c9678381258a00943038377110223b414a849906260e7440f807500e649249c0910e83d70e141bf92e101e20a348f78383259e0e0496283b1078217e41bb86010c320acc1ab9173023e4a3c1e681af03ee07ac79292e8879b0e141bf92e10de20a342fc860110be21944408945052657ec16992e91e4a48b21b7c199079903c61bf91ef070a4b841c192cf07024b141d8837724d603c4975835706de0afc590436f86fe0ddc1d88381258a0e0c967838525c247bc93580f125d60d5c37486190332182c014829d053e55241898a7507364fa41b79248879b00c403994b886df0dfc305926b00520a7c18f8a8522e50d5e3748619033200cc49680cb10be21a4476849909360e6c1ce885b07de207a078c37f039a3db48b991ef0762182c01485f907020e1414e829f2a920d5c79e80f1057a0c2494740f1870a0e0c7fc831306fe4b841c092c5143e29dc53a8493073603c41a792ae81e30e141bf92e101960e0c96780f10c2e4ba43be836e81e3066407893e91506443a1abc7cb039b0ec4305837f07020e0c1c28d2d258a4b3c97091ef0a7a07341e684eb09da03f408c811f0a264a3c3c682b7054a4abc93595192d325414189831f13ba28c457e924906ae0e541fa858f16211e361c08383070a29dc53a95050aba0e540c387f1087e29c20e6c38506fe4b841c092c5002e0f0400f806f03ce12ec26184c525d645cc08f928714d649ac152878d0c2e4ba4102922d039a0b4c436888305251e361c2837f25c20f0400f801700de12ec26192eb098a45cc535926b019a047c9438383259e14f40f3878d0062443c0cc838506fe4b841c192cf0a7a0e04962801f06ee180415286f1035e217c434886b110223b40e68293093a48b4168839b072a079442d8d690d0a28ac541c24d24911e361e0801f002e12ec1c2837f25c20e04962806f03ce06c442f886b11da07349168205215e18c4535926b0de203343c6839d093929ae2fc95592a551e364408199070a0dfc9708383259e0ddc15286f1019a217414a881f0d0a0c4c039878c839b013c31a81cd05a20b4c8e5926a8f1b49247e3910e879b0e0c1c28af11f9e31dc2ae8afb0fce177c77543b1804a29ac54c83cd0f1a2bdc54183b11c7e095454992b6876331dc1bf8385076215ac2be8f9115e10ec663b83b12a3e2c642bb8b0a8763005c01280a518ee0dfc1c2947f06c22c2c2b883b11f2303f42764a8398ee29dc69685770ad62a0ca3f8a7895ef1e3404583cd1532159c0b18af7132a2ba46ba8a7928fe16945f38a729aeb117c0cb934295d302cc5748a711ad2291257bc78d079a058c535837f15ee0b0c8b94af78f1a0f340b1816714d6182c01485f922ce0b2415e82b125724a1492f87cb15ee1cca5f3c60b0bf212ec39c89cc8f1b0f3454c85f90c0e0dfc1c18cb91aea2f9c3e8878c9aeb2a647c883cd14d617e430383371aea1a9c7dec6e306e535d619b837f070632e42d487cb0f8e351c1628a73139a047c1b84d4786fe4baa1e6ca9906fe0e146a38d7509e2047cba28f911f7a502c1e64fbd870a0dfc278811f09d617e430387d10d4e1b8c1ba4f9186fe0e0c96c92cf081e443a6bacd47153229ac0148025002e04044e68a73156e3cbc051837f070632e45f387d11ae93cbe16282c3231535d62fc86070b6a178c3534d479532182c1bf83831a8e5d14b048cb89a8f2a641bf83851a8e13b46ba860b0f963bcca904d75870a0dfc54c8d471aea13b2710c5e30e5d35d630585f90f9e3f443994d47804a0dfc00b838309ce028c65cd2e7259e10448874a9994d62a6419b8e2113aa32e43838d4715a235d43e68ada9a8f32e471089d514de0cdc014837f002e351c564810101d245ca6a3c70713aa2ac430585f906fe0e1479784ed0ace168c2cb8adb0e662b342dd8793024e26940c989a51a462b2c40a85e32e86057c56a8ac715124fb40598367020a351a797c60b0bf2139ca0d95630e6532e67108a6f06fe0e1465c8f2f023e13c2797c029002e2b2477ac101139939ce30585f90e66559439c4e2186b628a26bac1950b0e131a65cc37f19720afc9754cb986fe4a3a54cca9917cf0dfc9574ae98162265254cca6f15322ba2590c37f161b4a3c08f917295ef0c2414e4ae9945227541a48adb02a629344d286a304fa2b5254cca9906fe) (q (ReplayFast.packedGroup 6 0xfd4580829513b63614a3f8afd159623dc1a58adf07ca4b3425f8e7325a923dea3f872e852b0fd4580814f15de140455c852b160a073614a89ad1596024c0e6484f94fe25d20e6c37f070a151c882910d039a130486345018bc62c0c41589ac87eb053c57783978a520fd214ac3371de5053e30585f9029e0cdc3e88fd1160a0a541cb89db02ca1f821cbcb01160e1ffc1c1838513323fe45518acb024a2f144d64295960e1ffc19b85670b4a165c4ed8acb15fa1e4c09389ad0326024c0bd870f14e9053e7798b05052a2c1c2d1814f100e2c0214acef3052a276c3d68b050c1617e41bf8a750e660d2438792b0829f0a544ed85a31602053c5654295872e3bcc30585f9109d02d630585f9052a345405a850113b60e5c47b8ef3109d23de1cb8ef315de2c14bd685291572388458043978b5251fc5778b010a520e5a46bcb190a362bea280c295016a1274280851b0a3e0c6a280c501052a02d424e85451102150c14a80b5093a1514280860b0bf2213c14a8ef29103182c2fc87590a462bd4427c0fd0fc1140614a80b5093a15142d485010a3e148c57a4501852a02d424e85450b5214022a2c9e10a46213a24ec49d0a8a51fc4ec851f109f3bcc4f34545893a151457d851d1c422b0a2a2c49d0a8a147c2928e21156d151624e860b0bf23bcc57c87310f1a5ddc3e244fb95e2147455d449d8b4a168c77989e70a4a38844e940b58a8a13ec28f8525109e02d455b85a3093a2b0c1a48a6c816b02d424e4857a1560f8a24ec4fb052a0ec205ac84f0a8a13ec3ac8295016a12745378093132902d609f834902a64f443bf844108e2215c2d180b515b5215e30580290bf2005c080873706060a745bc40b58ace168c2cb8a6713822bb45888193024e02d2427c54509f6148c28f813f052a2bd41f7853b279616c241bc09313691f86399942089f7151468a82950fc22c04294880715de2b2c5808195027e159c1c18385029e2c1c2d88ff91546545c1a194050f2a13ea0a7c9ad0b3a2bf409385670126117c0a780e30f9650823f0c37f07061f84583880f04ce168c5658afd2f5a2ae4ba189ad15be024c1f291088fc31f844d6482b84fa054c52a47e18fc22b2c049837f22091f861a48a748f8b0dfc1c292e48f1b0dfc1c084bf09f24b222a3c37f070a443425f91148a8b0a540a98ef314c6529458e827d1379140628085439de62be2280c51b063513ee44f80e312ce508438387b4893b0dfc1c2849d09f2443224ec37f0702441a248d2cd09f24afa247c38107060e148fa84f923f51236181829c87630dfc1c0838507610fbe1bf838107060e145858ff90b3a2a9c58c834307634ab427c92a8873326d40498ad0872f3bcc58243779de626f21b4c5bb0306215c49b891309f50c6e7798b16816b0f941b494c90d7602d446b8543122613f42a342959a2a0a541bb860b005217e41d88a7f15de0c6c57c87d10e720e641cb839f059212321e6cff915410c6e1bb83b115de1d64bd68523156e2bd418d87d130310c6e2f185f90c161cdc1c2806d0f8a0c6c24e84f926290ec630585f907621d641e694210f9e1cca1e6c3b102ca0f344ed85230a4a27844e985a31c410f3614a84e707620f3408f860b00520a741bf83ef0ec6494a1f7c60b00520a7492d848d05ee2a321e6c02901c60cdc3058383070a0c0c174829f2da20f345838ff915fa350c0c989ac87630ec408f83b128421f3c30585f92d1d0ec614a860b00520e0c1c283ef07620a7414f8ff9079a2c1491a874b02be139cab385b0879b123c0e683cd09220dfc1c09289057a45b21e6c37f070a13e41e691ed06fe0e1415e9170891f0dfc1c2848f093a13e4972449d86fe0e04964448f86fe0e042478491057e4a22248c37f0702479a247c37f070a13e41e682bf23d90f361bf838525190ec614a8381070a0fd41e6839f09ce123415f83b0891b0e041c2927909f249c21facfd116090fbe14a83370ace182c2fc81650b4a167c2d494210e661c1c1f783cd160e2c0457e880302be1e4c54687b512ce227ca87835115450fbe305802907310f361c08385072e0e7c15e83b1a4aa13e492c439f87020e148e084f923790e5e1c0838522b213e48aa42958ace0a540b283971a2a29d21cbc3370c1600a41c18385072e272c14f8ff914ee0ec409385bd01c60dfc1c08385132a064c574815110920e7c41584fd25850ec61b483a582a629121cfc9110b7a13e428087e0872f0dfc1c0838524d213e49324295872e0ddc14a43978c1600a42fc87cf039a1ccc1cb839982be0a721cbc60b0bf20dfc1c287331a4629d41cb84f924d10e5e1bf838124c90dde25d802906fe005c1c283772cbe25d21bbc4bb0c1617e4786432d846208fc87a4295a84229ca0f5c04b045e3fb20e6c4e714fd06d60a9944481e31e1c449404b86fe012c078820b040e4ba494781b525d61e1c3b08a3f11260aec12892ae836b012c00b909b2b4e0db2078ca3b009502a6097832c813b16f42dd849c809b05540c9884e809707342b383b106ee0dfc1c08383070a412482392c5259e4b848f780f1097607ac14a80e301521514246848f072e443c0188073073e047c1b781b507320134025886707d220dc04e809b032620ac4248151066e0db21cfc60b06fe1864b0492ea873300c40cc836f036a0e7caab4397852a29a40e640a9852a) (ReplayFast.packedGroup 6 0x15a40da8a8d140e29d417a811f016a0dfc94841b580da06d21cfc0b52ac60ec463b813f0c1600a42fc8607079a127457a8401073e1484a0e83090e962adc14f97ef06b20d54354449d8a3614745858a79157e121c036849d036b06d477e449d941a02d41c28a8f05ea127408f929e893b0dfc1c2811f250d0f3605a956318ee0dfc1c2815f073e146c585848722e2132c971439f816a558c1d8813f0c1600a42fc801715ea10045458521156e01b450283cd06b20d84550829f14e624f4516828f03560e7a1e6c3b1016a558c57a8521156e04fc200833718ee2bc446b872f06fe0e0433783e3135611040cb9544839b0ec41e681cc86370c6c05a860b0bf20dfc1c2851f12ea2c5ca0d8730879b0ec418d83ef016a31dc30585f9070a1cdc1b4851f162e2c3ca0d8b2530324c4a1b4c36915e90ec605a837786fe0e147c841cd960a02d40e697ad16022ae41b4d41b1c4102d61e68369016a34541d88fd1162e147c57a8025002e0ddc051449186fe0e0442b4369892234541d8852306d23f4458e43699a2a0ec429183691fa20f3468a83b1136a148c4de43cd879a124605a8025002e028c0b394a487df0fbc560851f156d0fbe2928a26879b02d4012801711ee028a1d8c3b12e8a02d21d8c3b1016a059c58083cd1de60dda1e6cef303990ec605a8167279d0dde30585f902c616a43f04367935a114c56f4185830a048205ac3771de602d218dc51b0a462be20e6caef0a522c120a7caef19e22ae205ac0b50bf2005c49e814f0b92345403693aa829f0d9c0a781cd1a2a2c0425d80b50bf2181c357825107622784440831a8763053c0e68d15160202d430385f906ce1abc128813f07de14ec2d84367816a17e400b97c12689073605a85f9002e569405a85f9002e20741b8830b1279053e0a781cd06ce12441bb8ac907620f34407826715e212744d5974301262b741f28946893b2adc2928542879b04fc1c1838515f616cc1a183cc86ef02d42fc86070fa20dda248c367039a02d42fc8607093a2764a3f837784a21aba1b3c1cd016a0d9c24e81cd0a3e182c1bb89bd15ae024caf0854686ef02d477983678c1600a41bf83852cd6427c4ba41cd816a34545778367157214ac5828377039a276a1bbcab9003e0dfc00b83810706361447b8afd15960d2c56f83e5257e0f1c969820b00dd0d9e68a8500829f053c14acd151601053e05a860b0bf2053c39c8af50a3e2c5c014837f070a25d4b358ef2829f2bd428f84fb162d02d605a814f052a0ddc1b38af50a3e2c5c24887cb0fa21e341d887c5055e29e2248c28d283a2a3c1c183850b563fe4553828f14f10d9e1bb8295016a0dfc1c18385092213c407e8a7906ce1f4439785b11ff22a9c40d8375051e22921b3c29506ee0e141bf849109e2053c53c80fd13c20d9c05a83b105560abc41b90de89231f2c3058fd12a410dde0a7829509ee02d428d852106ee4eac55b8491094a13ee3e887c717b51296146941d150e16c429d84a5051e29b2248c28d283a2a1c2fc86070b5203f43578a6d10660a3c54d4377829e148c28d82950bf2181c24886a70fa20ddc2a285a90a850dde1b3814f0bf2181c24886a70fa2148c27e83768923053c291851b06ce159c1bf838109220f8c220847309f606547e88af915d626f405980932eca251c40183e5164a167458744fb829e146c291837f070212441f186e31fa217e43038af913ce16a4aaf86ae8923053c2918367052a182c2fc86070c0219bc37086df12e626f4a9e8491012602544f3955f146d12461c08385224e13e488c448f87924b1a1b4c27d02a63f445314367852a053c56885231fa22b5a14ac2950bc60d9c39740b1816602c45044367829e0a5405a828d0ace51fc40782670b465d0c1b38369091e26c44d483e509210da61b484fb15b9123e2d1947f06fe0e14049849d13b21f3c4274369829e251c1f284fb15e10d9e2de89a5159a27545648ac70326049c28f80b315ae50745448367020a20bc48c8963153a0d4c7794295829e02d414a8ab10a3a0da42d18ac886d30a3455885250ace123c2d2859713aa2b5c5668adb283a5ef45448441134a04141b38793024e064c4288ac71ad20d2c5268ad50d7202c4400836890a3064c0828367024e16f40598395105e237ca5881531499123e558851d15910a56247814f052a26ac28e89a0891f053c14a848f0b461cba248c37f07020e0c1c28490891f0dfc1c08383069626844d4851d072a26ac2cb89b107ca4afa14ac14f052a21444b3851d12e20d2c397947f0b46123a4b8cadd0b4a275a4b3c9d3156a51fc1a5872e90a3053c27ec37f0702024c27e84f9220d13f61bf8385221913ee3e58546852b053c2b38383070a0a5429d8ff90b2e099c6c2848f0326024c27d84a5156e2b0c1a187951dd2151c428870712e21ee227dc093032602cc2de8381070a14741ca8aa115f6446c7a581251dd213f4a4d448f93a614744ec4295829e02d430585f906fe0e144b3849d09f60f94247829513322adc4e9947f02ca1ce44ba499987020e0c28e839513b205948bd82b114e50a561bf8381070612ec14a8395257d13ee4ee85a509f5259e1bf83810126251c1f28abb072a441a4a3c38107060e1488b84f9223d053e68a814e9227114435b894687eb054c52c4295956e16944e9414f86fe0e0c1c2814f15de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x182c2fc8237100e174449288cf01562a7c17585ad0b561cdc1ac86a306aa1c4c538435594560dfc20b824125610bae0a981eb0442182c2fc837f0e6e29c438992ee81570f940f58807016a1744494883f136202ac51880b3032e007c552810305d626e44ee42eb86aa529211dc0b506d2012a11bcb0b07ca2b92081c3850706007c7c78aab1ff2088468a97af016a0dfc97040298052162408189e8845b15f42b88b0a82a708840a98a5113560d9c13a8a2c830702d46a341038ace31dc5a640b186ca201411b40298052163c2c58afa80532b6c2c68ac8803f06d400f83851fae02c411089d9002e02d430580290bf21cdc77a40b1803e3f3c2b3826703d602d4058810315a2201c0ca9427124a4ea46b58a6e824740244da84451351040e00f83851fae099c18981eb0442182c01485f906fe005c081880720f6152c9a2873702020a7c1d58a78820702c4012801f002e0e147eb80a30a92048c13381eb0442182c01485f90e6e040408189b5132a0cecb87410382a602d4a638a79148a0e1c13e8a1f0a9629f2058c01f0a92048c13381eb04422bd456489ab100e2f1419d8a72803f007c11682eb074a0fd420081290f2e16ec1b281eb04420e041c28ac9134a15d40c980b1092211dc56a823b1182060c4b181030a262b2a248cac9016a0e041c28ab11a2a2b2c243855a88030e9400f947f13a90fd61d2801f158e35a41a58a4d15aa09f44d243a5874a0fd4116857905d61104094801f069600b42a584012966534448c8991143a214c19f9574880326a4527827514550fd6116822107ea159c2b8840106be27621fac2eb088208b400f8153279a2724a6889d70696261413e89e487db0dfc1c1838525a24b8c1f2848715bd0bae00f880f0bc2007c3e893ce847720141c08385143224dc39f87410b5e2b2a11bc6b7127108b618980250c0e0dfc00b8367146208ac4d880a5159a0254878821307e9007e05a801f009626c4055c27507e9007e24881eb04420e9440384a502a613b448080250d4604a43cb8017014a08dca5680ab045a007a11bc1eb044202d430585f906fe0cdc1af85ad0e6e4bbc3898e051329007e4038029003e009400b8a29143a2634a3a89ed08be065c5108bf3074e28ac1f68a24845b511401283130c0e08b411b8d1514a908de109827513120bac0e29215046e08ea276c6a3016a2b245168387279a2762252c56911d512461d2815314ba00941898607045a2b4430585f906fe180400b89b50a9628d405280952f4d0ec622289c483d726f40f5827502a6298a1bbc383070a4bf21b4c0951ae9088611089bd036a20441108369295a245458e8283147d0da6110815314c609e450a4221816a088468a8369009626b4036827f140d0da668a8221036a0da44d6815314aa0c0c5848275145d0da6110837706d2345455c81b5151a0ec42528741157226b42488a0710562c0c406971908f61b92252c4a508ca26b2252cd6914aa0e9c7ba8a068923195c17c974c891b062c21f43ef85e60dd21d2c0b50bf2181c025822f0d550ddeb5181b486d30a54110c1b507de02d41c196a304422c2c4da836906ee0e944b98ad115ca0f9497c43a5836a0ddc11096a307de2c2c1d2801f002e52b403743a5936a02d40128017070611cc0258ae515a208bc1f28095014a44821bbc1b52d46088405a8b1506ee2afc025806d050228321bbc377036a5a8c1e0848286ef06d4b518221162a26d41b4801f002e0e041c18491157e575432892f500de0e545729719086d0da60da96a308820da458a846709222afa1b4c36915a10886403822103d608bc0da83ef0c16009400b80a506ee12341d280fd094a4f6c0b8448d84ea054c05a8a4d148a0f3452c43a5844212340f54377844207ac0da83ef0b520ddc1d2848d82a609d44e443a5816a02441a2827502a63ccc52c437784ea0e92110c1eb100e06d41f780b5136208842d48985134a0f344ca4221836a0fbc4d881eb045e26541bb8985044226740a9848c894b0dfc1c280fd093b16a42794221867615bc110448d8c1600a43038353249e1234a0543ef8b3a3f3a1f6c47312e50f361a2954e81530d4405443b18bf218041cfc67d295a19da1cbd6ab0d510da6220897320110d9e05a822f00950c6e1a1943c85d70e041c28fea83d702d402541cd87da207a0dac0b503d5053ebbf8924816b34547e8814f016a0dfc1c281b509d613b430585f90e662044a2c41b5836a147c17580b506d20fba0a7c2eb036a053c0148017162e073457c810106350bae0da814f016a182c2fc837f070a146c2918fd115f2279c27584ed01c6224c3998fcf161e0bac19b93ca85d73f044269453102252740a98a630c1600a450a944505ea2a5c085830305d65b44a0542f585ea1f920dac14f016a0dfc1c1838513b606d457784eb09da1c1c0718a75039a2c040ca83670e562c1c2c3880306925df457e8ff915465a64a8b941d051e2a321b3c14f13b606d457781cd160206541c280b506fe13b453a80e309d6182c2fc8b050e664eac4038fcf15fa049c2b78367286e0d14be08a2e86cf1104248897306cd07361c280b506fe13ac30585f92ac65a8c39941b5816a0e5ca8f8b00829f02d41bf838518ee0ec40e69563073e2bf45778b010ad2053c8ba84c125c5053e0e683b1016a558c1cf814f00da2c0463b8afd15de) (ReplayFast.packedGroup 6 0x2c8cbef8b1e803b03940d381a103460a8c08f8b7921c21c3c78b801d15290da6072827b14f50d5eb4880e481cf069c0d1883a803b07148cb4015803a005407340a9834e069419e834913f202a44e141779036557c0bb432f9416039413c89b284bf0434b9840e5865e03941ab825f06fe11fa197c0e507060cbc1b4838508a60dfc4db432f86ee0394197957b2e32261a197c38306ee03940d381a3034a55ec9bf82690fd61fc40c383350702283c4fc837313e60cbcaaf835d1386212c50b4381870203921c2c357034606949bf8ae68707097c072837714160e06b8c957a86ff068c0d2937e86ef03940d181a526fe03941ab837706fe0da44db845315cd0dfe0d181e7034248e47e887a486ef097c589828513650da612f80e506ae0ddc1b489b286ef097c072835708d2115457142a7a37e4734153914086d311444d34367888e11844d34357817e1b342ac432f85060b3212fc1a503460394abd87eb26fe177c12f85a30f35097e07281a3034a4dfcabd87eb0bbe097c2cc879a84bf03940d181a526fe55ec3f5825f0bbe5c942d981a10bf618240d286ab0fa2095a12fc7eb0bbe169c3cd4183a1a608d48d64151846208fc87740e78bc601ba072c1a70346039441d8a4681cb3f4407380e50306292430681a714c20544521828f05ee496c9ed9250838f1e940f7415194c2039c07281831492069c0d081a305e60c2c52189ef051e2594532815114be152c50d81ab04be07c48c9415183062924530896514ca0a3c4f780e701ca069c36886530f4a097c93081ab06ba286a072c0e501cf060c5248a4306760cf40738a6481cb290c0a88a650e1e29841878a4302a203944e38707034e06842fd860905460d6c1cb415181ca039e9e689c681cb0cbc532881106ea03941978a651486060c52481a706060c2c52389ef051e039c0d58a1b06ba047c78b40e7834e068408f913881cb0544530832f14ca290c3888709030629244c081a70342068c0d280e301ca0b2407382b5058246e489b9193236e0d74181830b1436291c0e389ee82a3069c0d08a4302a20b2415a82c1061e46da0a8ca43027e060c52481a7004e06840d1801502a204041878efd148e0a3c89c82bf229d05461978a652d46296c0a88585149505461978a652d46296c0ca87071486060c5248125034e06840d18151109a2124a29889f061e3bf4ab48a470e92543c5298a57247e167415f8f64865f3f44530870f1485060e0d381a50152271c30685fb1486060ca19832f14ca1f9c1a4837106ae047cb478359834e068478291e486af290c387830f14c1060e1a9834f115504ee09d818286ab1eec3ea87b88697201c3b743178d9a3542175cb531696148c5a742958c7a0814a0a42678db61b8cc02423ba862346211bc1ed2b2d08b6234845d16c10886159958e83d712fc97141b5899212f49724183834e06943d4833482fb06542c2845f1c5905deb92979482a7186c3534123861e407205ac30d0ce2083a056c8132b8d02ae1478316809716046b540179fa2005a014c89910c1009640185d4803f0c0c408835306e1005e00b8029003e07ac110837f07060e1454e8ac915a2048c7fc84a51a2a2b2c01289a5032e25ac493804b0b5a4b8a025c029003e2a74056835903d61cfc110801715a2048c2528807159202d430585f9070a23ec4ad873714de1c4c95a876b0572134a00bcd15002e0096014822101562b2200bc0ad0052007c0128017153a012c4ea86811f7e533a025c029134a02d40128017070a04fc051804b012244c2091c029003e0e0c1c28a9d1ff22b32081c50702fa5152055c0ab266502b60148221159202ac30585f904421cc401481eb15b62b3438687c5090e0d5a055c029003e0e0c1c28ff9153900a608180ab00522064b8840298442054c05680290c1617e43988103015611044b9801f03d60dfc1c1838502ee3fe42d5924d20d502b608180ab088225cc056812282ef2a9c2228a9e815b0e0c1bf80ad016a4b3a056c0ab0882099c056810312e6054c1bf8381070a103c11b9107221a10640c18ae0815b02b40558441004a0dfc00b838327e205dc66a80a3222105de7e780ab015a040c220897302a605dc2228ae11a2a0fb20c1c4871a2a2b7a0bbc103015611044b98fcf02a62c2c5728377052902b60a985670afa15c40568fcf161502ae05580b5140502ae055817704ce06d20bbc1b5020602ac05a837f02ee169c11b822d0d460f944ee8183146108de2d39744845b040c1a585a713ae02d41bf86a31456060e04b910e82ef301408140ad8206159c60240ab82a608840558567045a3f3c01440ab803e0e0c1c280ab1ff22a9c0568385003e3f5c0f58807016a174449288cf02ee1a8c0814177870a0e0c7fc89cf1446025c20b40ad83d6007c1c2838301563fe40a982210c1617e43988aad0e1a060a055c15303d6088430585f906fe02ac0bb8b0b015a1cc42d5924d162105de08180ab1ad2054c00f8221004a181c11b8aa7047605dc2d694cf0d4608a20bbc381004a0dfc00b83851a1e2c04aa4817713c2028c1cc972e8477054c0f582210c1617e41bf87310b56493458c42378156088405a80ad0b5634b2056c0b5020635a411080250c0e0dfc00b8383015a1a8c11480a5299e16b465c40ad8206346c056801f04762672055c10302a6007c0f58221016a)) (q (ReplayFast.packedGroup 6 0x6640fa8fdf0cba1a14118893b1286217443486e9125a4114b388f3480eb18242088075106a3d2203ac6090dc2002c27f801507820dec36895a907ba00d47d2882f0332185c0fa8fdf0cba1a1403a82311276250c411893110e221a4373821b035e1c241898291042a0a7c7fb4609881a1fe43f68609208106763fc87ed033a1884206841120823d5c3048f6e8e8b17142e19679042a12e483c84f920f91886345819d20ee104c7a9903b1ede1fe43f6860987be1b920cec68b033a17d4075903a833b1b8400585fd0c12181430085670b8206243fb85c30b8e10440ce8f4908f60f447a78f5f0c423d6c837968b1ed202b40b5875f191118862e085c50b8618820cecf210339188629e84f91e36160c78a46118c2a185c7dd419da77a00d40ce45fb8dd21bac822967f1fed06763468fdf033a063ca3986e10bfa181430487090c021b442e085c50b860f0410a80a509720064822853d0bf6415c028825b1bd2160c6f545fb86f6002c27f85fd0d061854374885d10b224ec47a865d1f6e079c0fa81f10be207848cc44458b82170c2228c7918ce15c464244458b82170c6db83691d89110e6408c6287a71d1c3a2870886cf14a4a1343578c221ea2197c7432e1109d604191f88413206c37d41a18c420822073c61d0efa3cf200ac0151326039c13c80e481cf039c07281a104fa0054a568a7a834300544c940e793e6005613a97d30342005413a801d01ca178c1ab86a306b60d3c073832f06ce09e45098443142e3f244e14367932e26fc222899a802b00540d086c110260d9c23983d286cf5f4c13ad4ad0341071e3a4878483430d9c13a89b71fa226ec0e381a1130e1e9442841a1838e09d44db8fd113760d9c0d381a10bf601b408f96e5133d17ee10681c784ea3f442fd8603038e59240368676838f06840d181c7130d21460d381a10ca6225213ac27501ca09f40738a9084eb3f4400e80e504fa09d458d8a3906ba0d3c58f896515510d9e7e8836688930bdc46e44439416261c22f89fc86cf007430693da802b110c1b3801510a2110c00a8853088600542248ac508b6178c55944498892113c2f18aae90a7214c5628453159d214e224845f15c52146573844915a511164b28fd11375110e4d38367136e00544d18445088626cc2f1899e86cf00541b389a308aa2b1209dc49f0a25005600a813b10a6266c42b8851137e03944c980e7132e25944dd955904f6261a428c8511315215e13b80e490a7039413e80148277005407288a504fa039413b898a802b214c44c801510ae039400e834f295a09e44fc40159132220400a801d066e260c4d9899b032a04ec4d783532a8a26fa452c34f003922664408853002a039444c827911562294a568a0a915752b44e148a581ca226413c885710a6007419b81a10346049435188a51096285c05a8b23100e2f1456c48a5a9462a0244cc8571102214c00a898313661a8c4c9884b137d215e42b88529103214c00e835b10af206ca4e835690a7007407289b710a6278c13a835b1471214e00a8b13136e0074072827514720d741a78b1f14f6212c554401581ca00544db8857163e09e49f98853141e0c341808aa916362a444b28a7a90a70074072834f10a5215e00a89b701ca2144429c275147121461ae801c802b52b400a484f857e224a3c7c6230f1d21367018e070a363802030c061264d21262bd97c684531cec0b54087810e1a5c114483f8386504c31e80509077479415a91b8906f02f40154833832e5e6a054c795015105de2cf8176905f01ec7df420984124eea0fbc619057e07dcafd958d035d20ae02080a48fe3032c24d47e58fea1fac3c147e1856e06ba3eac4db281d1f162cb85de8f770d840b846638dee1374a0446618c7a08141f0867a8bcb198c2f286608c7f18fcbf346358c6a013c12d83a92696072a00bc01721051ee600b90be8f6b005c9314729802e1ca23d4c0172a0d19ae00b866a8f47005c7c640d5802e035221ac01708691e8600b87a08863005c21843eb802e0faa1d9c01707651e3600b97dc8e77005ca6a46a5802e1a9207ac01701e91cbe00b97be8e23005c87e4709802e46d2362c017202d1ae600b95608d63005c39d4681802e37ea338c0172a4d184600b93fa8c17005c3d14607802e4f8a300c017289517e600b942c8bab005c9fe45d1802e25722d9c017278506f600b81bc8213005c08445af802e1ac2015c0170055169e00b861087fb11c41fe9742880b034420296f33021168e86282c921f1156e86190de8ab31bfc2a784b884431bac11045498e2e15fc3da45478fe21b921c2c1950709012e0ca804a83d713240f54545866e2de22a1cbbf29510e06aad83808a771b0c780450780623a12257c6171e6d04d609a84ae87ff1b141ff450180123e0a27ec009207d13ee004909289e7002484744ed80123f92252c0091f5512460048f548803002483a43f58012421a1f6c009212d0e96004905c873300248454397802e09640729446870f0bdc5ab4385900653721c1d7411af50e063488b6486ff200caaa4377900e24121b4c58b23210d66a2e93b485471df4399401da79600720bbc1312a39007677d801c815304946a7401d86ae05dc30681a7034217ec77980e70f4a1ccc00e8a17142627cc38780a90546047c1ac401d8bf6183439981a703420da4151801d023e) (q (ReplayFast.packedGroup 6 0x302c35d8c35042e0dcc202966504de06ac0e18fa908360b5210ad4ad024505e6091827106ee16dc2e1807502f209c42b38445042a3e940c4935527be53640b5421584e2159c310414d8ace05342b786210b8601d42b781790dce111410a93551f49111622285691b2606ac68244459b2206ac68043ef831a1df409042158ace053410a818902d63d240718088842b0854373856c842b1b9c2e180750ade06242b3814d07de05e42e285c70782173c0b5816d1e6a4ec49ef821509663e9416487cd08a2111484246e7829a0ddc2db81228b9f1fcc3f680e30112173cae28f488c430624a70962902d515be0a68377024615bc2dbc06d0ff21fb42e085c70a8611eca1a90148adf05342b3818908875214221856d806a57fc03744438ace0624a4280fd0b86048c3fc87ed0b8a0854412958b07ba1b921bdcd0d0ada34121bbc18d05e64074a6681488373006403741799c2615a4708414d8286048c03a82710c220534635817900ea52b410b82fb181505e60a18c6300ea048c1388611029a31ac39f88070b86319461194ad042e302c0d58179066e0d4c6259767188e0c0c71a8f9e82f3184414f80750ace1fcc3f687d3165e114c0bc414d8fee0dda0a1c5c300ea15bc6c9813f04e232042628123031a1fdc1bb94ad042e3b5c6828523035603fc7d99661024103fe07f81b91f65048e03a87f70b86050c0718123027e0a7c1388611042e16dc1bd84430ade065476a8d93068a0ddc0a68ed70112192c14896c6829b06543fb85c306ee3b5c2919727124a4ea40a681251cd20d4c81545b78fda17043fb8edb06ee3b742db800b0ca6527468345b78b823b6c3fb8d95068a1adc1bb8edd100a1714766873f0b863b4cb3a830b060606846838e5303565d9c7d083531cd515ce0488bc68a7f0acc7cf414980ea17042e183ef1da63b7c2b98ec4824705240a180750ace1fcc3f685c10b8614fc76980fd1d8a15cc0918ede8a7f050c03a85670fe61fb42e180fd07de048e1af8123033e1f4c311873687df0fbc2bf85691db10fbe764856d1d85052603a87ed184631a4140949d1815050e03a85670312170c0a1816b053e18841bd814918d21fcc30887ed0ace0a7c35b880902f21f4c2e1807518ca110c13885b70fee0fbc1a98c4b06ca1e5c1bb8be118d50fbe03a8197165d0dde187956882f3170c03a8c650886184413885b70e0e1cac63585230e7e0a441bb979d025614fc0bc893485231fb41f741498ace06240a1816b0c42110c2e180750c220a44138856f028e05243958ed70a463d7a0a4c5670312050c0b58291028e05247a286111ed2067c1a98217056a0b047a097071e8518862b38189028605ac308829100ea17042e185c71da6319c0a481471e8a595c3e68f531ed214f47ad967f1e820ad470a461180ea17042e186091dbe3b4c2bd8c668c131314636856d18c90a4679a85670312050c0b5829f00ea17042e185c70c120dec148460982863ce479a80750b82365430d86ab0d1a5a7a262c56f0b0e3b6223cd00305623eca10bc0750b82170cb3d41438ace1fcc3f686ad02861f4c1af821688a342a41648fb0888b14f42628ec288170f9c7cc8f6b05663dc21f3c40b20160ac47dd4217833e050c2b385c50b86085c25c84ef04e10dee2288c690ade3b52138c0750b861114109c2130b025032109cc650ad231820cfc6050bee1aaa0a1c6ad0b86171c9d880750ace1fe43f9818f0b8a062431187cd0d5605b42fe86050d1a085caa0833309724f040a18f3500a2070c138819f204e3f8c0a48212833f067c3f98189066601d410d853d0ade3fa4109cc4b1846084c61a419f8fe6062419980750b8631946c98e691bba05241098fda8287159c0c4816d0b86171c9d88075033e050c7bf902520c60524ae941438ace06240b6829f0832050a14fc0750b82170c2e38eb71d7215bc62f41438b82171c0a18291925e3e120a1c567031205b410d81430885086e03a85c10b863b4c633853d029240a20a1c64b0b82171c0a1892f2111050e03a85c30b8e14f427c8ed518ca3adc35b81432e41067e0c4856702da01d47c090271fc605241198c2280eb596403a903b2b16067a03ac0750b82171c2068411052211e410d4291881a067cac583e12081067eb2c8075052210340cf96b32081067eb2c8291081a01d40cf829f20a6417a14fc5c10b8e0a7a0cfd659052201d42e085c7033e0a7e1ee8478833f1044206837b001613fc3f687f70b86171c7ab8f6f29c20f0425d908d0c1242643c086150ebe0a7c844968b2cfe3cd47ff819f0dd657344a5885d07ce0fa477b429f8b8a170c14f460980a2173c83790890a7a032c27c9615271d0a7e29e8f18852340ec03a85c10b8e0a4423c90771ede104c7a942918fda0a4430283dd20ee104c7a9829f04aa0dca14fc3d50e8a416a148c00b05220f7436a9076852301d42b387f30fda17042e283dd07aa00ec83b905b20fa189420985cb07221aac3538f531e3a095427c87d309ba41e20cec6250d5501d614887f90fda1b9403a85c70b860674201883520750a4603a85c70b860674201958b2075086e10d904080eb01d4208840d0b82171c10d847b2081086e2e085c71ede11ec7ab4075878210441bd86d10ff21fcc3f687f70c121b8400584ff00ea17fc1ee83d71e921924ad48035107e3e94417861120ae) (ReplayFast.packedGroup 6 0x22603a80f30336110c82280e7031a17042e287f70b8e412c0828f7b0112215430e903709f20524a95811f05260bb47fb9011110a0a5445b88f51f8a3e6c10d82d30a4e39620a4c443209601d4079819b208a171c42a903709f2039c2e085c50efa38c40a48e290a4e21320a4c7f72fde0f84b399040820b039c221904b0962171403a80f3033641142e3810510aa40dc27c8e28820b038c221904b031a17042e2800b00a2059c0828d27024201b484d814903da3e92082c4430016059c27f805101ce1fb43fb87590f12041484d8fa480e301cc038816e84e7170c2e3840f2cae41f2101c5290a3e38c20d0ce2b0a4638a20c7d057096201d407984bf1ef65a6c822417981ce17042e285c71c460e5471840e78522039a0a6cff704063f12073c0e705463decac58f3481cf05e407385c701c611440d0814d10aa562c278818f09f241cc1648fa6831f039c0bc8451098217042e285c71dce3c0c1398e8f07c259f40c742738b8a170478196750a5a0c3c783418f81ce063a0a6c0e70342038c0bc814d2b421fb43fb8781001617042e284f102ce01b4693414d829a068607390b705923eca0a6c14d0fda039c3fb878101c605e43fc85c10b8a171c0a48cf509e20f747208873031f42641648fac829b039c1f383bf2cea063c0f3814d083a015c2e640e781ce110c7d2909b2ce9059e1e0827281cf188c0d0827f1fee059c7a483bf00ea03cc073800b080a01440f6861709fe1f3c79e87591f1509fe1df807501e6039c005840500a207b430b84ff0f9e5a0c0cd81a112da138c31490530eb21ce432f86f912764004801827f1042086a202c07501e60f04139829f89c6565210bc623042d039e1df807501e61f3cb4196750efa039c4b6829e82cf059c1dfc40508160efc148807501e61f2c20d8e3905861be4b0384e32045106e03a80f320623cd2202c3bf052201d4079840505220efc0d08f9d0df201d4b0480f288170efc03a80f32cea0a442058e390f96039a205c3bf00ea03cc20584e309ce3dea205c3bf0c3a59d43be8291034254ac71c811f1ee10fbe03a80f309c6412a1dfc291077e3eec81982c305463e621dfc3ef05223e8416483be87df0a4416282c71ed60a8e08f96748407080cb1b417980ea03cc242819b2d3605e2148d67502cb081cb33410181a6059408041a185220a8c15782ad055606841f78f9f26c617c20d0cf991f760684a6c43efa136047c7b542a3851a0a441f782b50546403471c909b20650a8e1f7960d07de0ac4071828d00ea03cc20d800b088a102c0cd805108f23ec426082a32d6a3e92151c3c7054511161f782b5040e426c0df9056888701d485280f288374d8c15880e3051a01d4079840b300210162718fa482cf01d407987cf0b82170c0b385b087df0a34148807501e60efc1f78f731e6a1014205980109c63dea202d3631e690fbe14883ef080a047c9b18f9e8343407c0d08fba880b0acc03a80f32d060a44b5443ef80ea03ccb41829129b2047c29f901e877f3ddc148811f201905262e085c5029208ec1bbcd2b1a7104062728100852740440c687f705da3fdc14a96a505250d7e3d6871885bb0b4c152829285ab17142e3863b077d0a8e27c821b2ba2564214fcff705623dea13fcf7f05623fea139cf2d0b8a171cb29903684e33a2c751421b89f24e3a10bc68d0f9a092c35442158062563a0ddc27f04e62e2a0d5cbf91a7609fc6de41898b82171c71241798b861714205966908a23e220b7d03b2d0a3f7a0a6c1f1001505262e085c5047634820a1c0331d49048e63c8c750a4631f2082c0332b9d03fe2928f02816b148c789407580ea1fb41b9955f06ba184203ac0750b82050c70a85c100ea050c6ca81230ace062407f8623029205340bc816f1cd60ce405a86050d5e1f34393816d2c52408a05ac5c1159e041405a8e5282df1fcc0c4952f0662589c19a41058c461fcc0c687ed0fee0bb417881c3107e014430082a2816b17046ca8e6b0672170c76985c51d9a1d0c082950f051e228c7ce8ff328a606ac9ed82dd1a0e070c05a414d829203fc2e0807502862b3c6ca81230fe606343f681890fee09c43088c670e4e1f3430083451fe60cc441f8e6b05e259520a4c0ff0b86171cb2b85c100ea050c7698d9502461fcc0c785c5031259a437c81bb2cb65a648e582150356341c29d81490c22319c3e68345029a0ccca9b8f448293048c0c7853b01fa159c0c481490f1e533ca9b816e8377170c2e29669037603fc2e185c72cae170403a81431b2a184463387cd068a3ddc10d9026837703fc37c8567031205b40dd93da842b3ea429e8fb083771fb43fb83ef061e1e2207fc5c30ace171407f8611029205e40dd966901fa13ba0ddc0fd081505e60c495a92cb605aa07fc12301fe0bccb5540ff8b8201d40a181230d3e365407f8c67029a05e4a568d0682f3170403a81431b2a079c0d581bb014e3cea07fc5c100ea050c3f987ed0ace1f4c07f817902463654b4085b71a0e06ac7dd8f6b099203f476240ff8fe61fb42b387d302461a7c0bc85c100ea050c6ca8123295a0d7c68381bb04e206ac07f8f6a82f3050c2e0807502461a7c2e185c72cae3b4c6ca85c5295a341c0dd81ab07ce3ea4b34853d08a105362e085728287159c0c48179042a110c10a814d028601d43fc818f0fda170c2e3829f1846)))) (q (q (ReplayFast.packedGroup 6 0xcd40c8875685430c9404196ac85031f043e4814284eb1f24356415182a208bca6d4263812e0254596426182260e5435742418c8a1462119c10901e5063e00d878c82a3054431f822f3012054431f822f2dba4eda0c1c5b7228105460a881830d1a08bc140861b1482063c0a882330482435c14081830c7e08bc3a1801d04c6540c39b418f82a20a0430d81830d1a18fc00e822f05421b0c36f86730cce063c22285a7282a098411581910e9e09d4a2042a182a21c9c140c2810e763ef4150473b85020544119824107ba4352140c151046609040c1868d0c7e08bc3a590d484671ddc119863f2a060a0437083e10e750a063bb863f0466540c0a891db05021cdc3a1c6df06e50a060a887770c36060c346822f0c7e08cc355818f8c360074361935b0dbe60343338187031d098e30d868d0e8508ce3bb861b04661b8433042338eee0814021829502a2060c346861b003a18f42d3863f04c6054486991db018618fca9d91d70306477ca8680d104662d1c1408bd717a213e400591dc8eef05440c1868d0c7e08bc8ea862501d61d2e31286ab20261aba210c62308410546a5281508e8f034c2b747458c4a1aba3a1c6a904c618f43a145738ae64aca3a1c67702df1a940b7473ba79e120211ec7c305450546117823d291a054211ec1510d1a08fc11e822f033a441239bd3cf2649054611e81510c7e08bcc04823d02a208bc35d47278c3608bcb1281828dfb0104b5f40178be617f42ff8017203508ce8ec841923ad060e0c182330482433a37dc11d05d91b9e08e80f28d774dec356463f9df652945c34621aa6a01fc13a46118c365892304d0b50ced029617680a48bf708bc35645f1ac7e1e1c31186a4831f063c2d345cf8e7603ca0bdc0d30055049e093879302f5173631484dd11b105060a095768b8f021407945c5886215822e1c7c103351706a69836e8b6f0af416092048b67186401996628a7b14f42f385e92bee21d424a4105820a224a139c085010209ca2b9c2c922c915be0c8829c827b1e7409e4569ae9e5c12082c1050a5a149471845519036066a272c51105920ac493e437986f20af4152915686f34584158925686df36c46c58d830a46361a027c379009e0dba01ec03d02320bb427280a30a83056402a453fa57a4b6229dc10b01e504e6010813926d6159227fc959107644ea272c01505da00f434080a28967142c2a7855102860184bdb44b1821a048202fc05f00b603ca23cc6292fd11146273931c888b18f414a86df0c16169c3a781428887020c079441d8e965d4220dc795068611b2104c12f06a205a2005c00b0411018600580608817002c31f4275801609d2133c00b04cd10160058e1c87df002c85843e7801620f2089c00b02250efe0058cee872b002c50040e1801603821bec00b0f710dde005980e8623002cbf240f5801603d2184c00b26a10bb60058b7e85ab002c37d42a380166012149c00b1d290a460058df484ff002cbd8427380164dba0e6c00b2655066e00596448333002c74e419180161bf206cc00b01b1063e00594c480ab002c02a40cf8016033a0c6c00b28250626005897a82f3002c3bb416f801616ca0b3c00b26bd0536005936c8293002c9b8414380161fea079c00b032102661bb8d2080eb04943ca817a80e30c2c80e4051990e182201fc057040a5242005c07501e61fb42e287f70b86171c028807120a600ec8599657289a562c26b800b0f0200fc84c905f20ee4234844875f09f25a5201fc03f0fda01443fb80712b161e0400585c10b8e59e404c875f01cf54f475e8bcb08a63b7204cc07501e601c401d944d09ae414c028809920e500fe3f680510fee01c4ac587810016171c2e196572166414c3fc906720fa10640a480e71f6600fc37282070daa396c77f40e780ea03cc038803b2b16002c27f8625071a0f04b468f3501ce050a0a4c07120a6419c2e385c32cae41f420c8f5f04e601c42e085c71d72562c85987f90fda4eb43728eba813313e48544071a096014407387ed0b8a1fdc2e380710782059cb29800b206e05e49b185210a5a3e94449878506220c24666829503d23f12038c07101ce17042e28099020b381c2918e028133014407387ed0fee02643c288928133039c187889280e301440c790570bf6039c082806700e240dc16a800b0c2a1d7c38f80990a7101c60a4806d020a01440c790570bf6039c03885391212253438f86130c321502038c05120ae1d7c00583e100e241020a4c10501ce17042e38e22820b01443f687f70b8e04143c080ad10aa0f8481b904101ce17042e38071031253c45c841058b82171c082885507c240dc82080712cf2148ca9e8ebc820b014482b80e72b3a002a044c5211e0d01c620c96592075014603a80f3031a17042e1844300e23d24028812109ce5402028c07501e6066c221904501ce426c08f8fa520963dec06584b100665534422886500a2110c825811f1ef612c484d8fa501ce01d4079819b208a032caa6884311da00cc0cc80711e924f7481d837d0b8a171c42a861d0efa40dc27c8f9b092e3fdca958e1f020a0732038c07501e6066c22190450112139c7bd80cb005e12ec038837d01ce063409080ef2136210c4228fa511da21940cc881f020a0146005805103da245a082c04907de12ec03a80f30336110c82285c710aa40dc7cd804f0299) (ReplayFast.packedGroup 6 0x92c15048598d3e1a6400a85a68447088cb9847e3900a1f8a42bc0b710f50e1e19d838690a70cf444b431d86860c7213fc68704fd0b3605b82cc907b542c683474fa452489c20790e48c9302dcb4945f98d42005438485f90c9115fe2bf883d18f1076e9b981db1479133e267874f2141133e97392eb099e45ca428cdc704f22e4a426c0130521060e0c19578837300440dc47f99bfa1fe473e43c5878a14fa424c4d7096921160fa929a8f5f18a4075440d881a03ca07fc0ff1e1d04de01081370f5d06f608681bc907f37f47408e5d1d06259472347fb8ff630ea41ec58b0b1e3c4241dccdd1a76334469c896519d11fee3fd8c5a905f44fc27240f781ee4b9a3b4c7ff0e1e1da2149c2931d551c163d08704904b16bc28a47fb989231744b28c448ff33a0c72e884b18991fb66358ee5109639ba3f2ceb118b63b04732457f8b9231fc2bf40898a4e14b404441ab835613d23d3c5b50a9e13c23a6c0d9077d15fe129857f0b0231b2398c85504bd1a967f783b28c43536c10746118fca050a0a8c80d02a10e161a183848c031b0c320436f86de17043f787e48b6f1a9420e87bd02850c8e191829a8aeb562c27a4367900e1c4cbb883668ab306340ef453fa5b64fc488844a3901a05440ef416f82de50ea184c5830611123e25a8974826b00acb11813488273afc1f1440d886239c21f3c8e521a90f16209840d22110f0e1098ed31d8a15d463342138e9a084a1d8c4f51a4d0dde15187308613163c6084275998e330c6648cd119520ec466742358a7e08d496283c525d108d61e1848e837b0ddc9e285a683771d4432441118222128a0d5c55909e1054634c869f037a0d1a05bc22f02a202dc30d81bb04ea2e1c289823506120c14baa81aa861309d40dd822f02a202dcaa985128307060c2db82bf230908d605b822f0c2206ee05b822f0dbe1b641f38309262252b47e88cbb0c420dd414a8667023e4dfcba781bb03220a8c11a41bbae9e223c18483e7002a054430093db0376436a184c0b70c36054411796ab0fda0a84184807f0f4e5ab23f6c22f02a202dc30d8c430f4f0d4cb134797864a51023c0c18b02410f9e05b86d9045e4edca56822f02a202dc30d87810db21b7c370862106ea010c01a8067023a10dc1f34621a95a02dc36f8151045e3f4431047818d1638bcb2641bb8e1e06ecba3475b806a01ba041c0832da91b1e7298e511cae39146238fd9173d170e28581428a272bfc3e485c28947128c28945c38b862bfa31fd7a10b61170e2e193be8c43186cbc1867d0b861aba304c61d05461cca2fdc2a305aa13c22d1c1130d55156e30d8608846346749b9418f8c764f1205bc151045e08c413a80b7006a23fc14840b784ea02dc117937910360dd471a8621031d151e945876125bd10763528780831f08c4acd818e847f044c3544235a1b6168c2ad8235226d08c600a80b702a208bc11887cd00da4de434f8699015a08bc05b8151046201b41a98c43279a029c71a87cd047d02b635280ac84633f442fd841d0dc60dd42fd841d08e61b8c117898f016e0544b3082e500da223c033806b023a0f9c11882a10d1a5e1407943e791fe0f9a20ec5fb045e1d6a196c62323fa1aa2172c2a32a4108fe447823185ca436c3af832c831f063c118823f21e10f9616a940885cb18fc118823f21ed0a4e7308e4b0f4e381a11dc7e70a8d026611d80988313017c0ee4157831a0a4a05bc275016e0544117815726fe06247ca8cbb2829062640683e50f8206220abc22f0bf610744c78157060a0b9220ec275016e06ac40880b702a208bc3e087cd083a263c135814305ce0dd21f2c6c304b2039434c880d0d3e1f041a3c325028506ae0a8822f035620443e0822485cb02dc1178275102e05440d587c10f9a5b2c112c26b04da016c3f941abaf9e41b4c0b419f80b6078a007c019001d055e36586c6816f09d40a8822f0d1a02dc3e487c106a65ab400c80210fda067cb1296d102ae089c17487f281c30964072814304de0c9432281e2816f08bc0a882a10d1a09d435686af1f2a1e5c361802d103639042fb86270c46110405b8363063e089419383471fa203843ab81cd2a0645aca53904f045e029c0a8833703560b943fc87fb1a72209460a42e5967a33446018ccf100621220d5c5b1045e029c60b8cd71a1a06ac5aa8d171a6a02442c283e510f2449205bc6c305420d44b5596ad044e0b9405b4825812248f41bf80e30592156a05bc0b701e51fee3ff87fb1822212469747fb9f92065caa28c0e8ff32d3c5938fc916a51fb612c80e50d861a7c3f6980c8fef010c1f147f3831a078a3f6c143031a0c940f14275a95a09d20c7d73f235d003e007818e8fcb236c3a885a68fa705fc0be45118e820bdcb7444e58a2213948a6920c8f9f479c1e391f08f73065c41987db2c011e9e4b28ea88f4b2f945c98be3174225945d447978c4a589a363c25901ca263c36387290fc90a5e14b83350f4e169a3c2c0d928111d4e7878f130b0e31f23a7c4cd09964bba1ddc40b07750c963a9874f0b4d08ce12c80e5044a0c9411945638862158a3bbd3ad0eed1a4e34981428eef117cb76427582a208bc13a949c8e974e54b084743806a20ba39dd3870bbd1cde113826a8e4f1a342d3463fa36608d486e432d865a436411a91b08b4708c411f85a28a334eb45cb44458286)) (q (ReplayFast.packedGroup 6 0xabea2e82ae9333517423e42af855e1d742f99700831f063cb9897fc8af33b7c2bc8f2a9323133c4c8499783424b9a188c7bd0f860c423d8d73309e90b0e85e95d68427505c80c951504250ac615882c30556455a3d5c093070d1ace3d58c148aff33f43d88cf68787300c6688cd70d66330a1cbcb2716a63f2459e42b58afe0f0a134c39704d10ab6156916525660ad492e4993850a264a2a7c54f2652118422e8bb6932b2e3c70b827d1b8922964528cde932730e413c8c1293030a1413c8dec92ff1f2ca0d4777982a024c5a941eb85aa07aa2ead231130110d63cd84348b1f38346fe858f187515c68b991ef25d649244bf92ce81a303449c24453871e48c431183ad2f0e10fa21ac38f246210d448b4369a9124d9cae44213842615c41b442afa8ba1d742ea97d104d10ab61569157058e49da156c2ad055e4612223c4530eee111a3ddc5a90f7526462da825325cd263e840939509e126361cb826c906f0204b1142f1920a0bc221ac4352a411e7eabe879f2e1a31723cfc3490676399a3a9c2ad2281016eb1a81dd0c82016c21f47218a8a1a3c08293068a7f02e421f44478a7e2f5422396ec817302e441b454fa9024cbc73f45458a8a5a5c2a746ffa6ae595a31cc52b0a3a3c7a0ddc3b5037515562aa87208a2b1d4c28a45c3971a11a4703454f8f3e5b120adc15b01e512a63df86ff09510e5631c839483d7429c2a785c303d5262e848922e92f34b4c20791128e031c04a9846cf8c32185c978442d8532101414d80d7085a1b3a213c01b2c2d07ae16a940e836b06d40f543c39c5630fc2c28e10836b06d421381b525d50da61098369078524d608685150b171fa43a941eba5ce07ac977457f8afe15f42c08c3c8aff31042c58e148ae30f0c2b8858b1909094e2bf8252876f0edcbbd492981fe349a1dbd64f26d109fe0c983b682a709fc0a947f589e24e5427f479f92525b8a3a9c7ef0fea18422d6c68b1ce103fe04480fe898711fc206878a884f130c970440d8d16109c2064321891e13fa05ac4ff091e1e7c2d68099016a0d2487083210e1e1d4a3cfcc7b186e09ec60643ef8d1625e41f783168ef71e7c3bd40b59e1202d478845ada55e3cbc86c814b241115ce9d985ad078915162b985448f3f24d48a545738ae648141639140827b077c0c6879f03be07740c4818d0032006c09e49898f4215924c3c0b719351d9e5b580931855110e40396c1100e1d9a192c325280d0ee603f844284c7098c9fa43b781265e3a1a0c3b7077217f4b07426384c6353205ec341077a006405e93b326991c8621380f2829f200c0a7802481231c846058091168926166838d0d18160e146734983810203ca41ec23d0f7a102c42c47858f0a20f24c0d5c303c11c76278850d0e390bb617680a28a374cb428d8be90a3e2fda4bdccc719ce302c686884b1a0d146e294851b17d925ce5a28d071a1620f468181972d8d080e449820303411e16a858d11169d195632a8dbe80530bfc01481b28a1f143c3c2497181ae0a724aec4770d5922564ae92568a6f14dc44a41a18342224a469c19b0b4d1c8604b8095164d1c7627884f50a16234a2f4c7210bd21c724b3c45f192d258e162928292bb4a7415991cc926b118422e8b96828b43340a291349157181445542b1a4ba0ac48b24573858a5e322a2c57323b514fe2308ef8878b0f1449a853e852f0a5c8f8436986d231e2190d1e121d207b495d42e185c20c8407944ff8a8a13fa4acc85723c50a5e97892d3249625fc8bb40e5816e0392099c133052d05760ae80f2929717cca2b40e581ca27ac13d8a388b47168c356476d99b21db467d47cf8f9e47ba4a3d3b903ea07c4b6f4939998624e466848a79c1a37dc4538c3a928707a491948dd992a362c3298d888f0702dcbe540db8c2e53040d840d781b6035c079468f9126195c66286531c11195e32b97d888131a3c204469390161e0a347c68f0d25114e22988dc927b47f445f493999ae0e146014935a21610449654453a75a2f242298eba8a6f14dc22f845d16a124c691894148a333894a788518925f07e40f9920292530abc16291be9233185cb0e4917875e22fa48ac72b0f0d211642291cc920b034cbd248ff91fe24066698b3d04fa32a247fc8ff04f20a146e448ff973209ec5b948f789ea18fc27848c1816e230233cc67924851dee70b8b8f08d2385221ac77b086923d62c2930491d719ec0a942ef85de07d40f4922091cb5174a00878a8cf717f42fa867a91bf00c401990c691bb2f1c75c84551db5236e6cb822d1b29235e14a933d07c523065b08c97050a365a45bd58b0f0d16de40585b6915717dc3544899816e3524b5c8c94912f226444b48a584fa32aa451c8a304f60a145c548a397fa09e46f84899913209ec1428b88913337bc13c8bfa912f428c69e48959a122d142348d06911f09e41428de08b47188c3e185a2910b13d4278859709710d66b1a864706b1123e25d848e90af215c16182ab22b9215e93082b122d10b7e16f81910bf120a64a488292b711dd630b81f510ad10d63ba81130869180e1668e40802f180c00b48818b1a28ca054c33d0151152640185488f6b00543da43eb803a0faa1e2c441078913162c284c48f5355ec3d447a38bea1e8a18ec58f0639175600a85d4850f02dc14343238e020c8a43dc1951b9521e61ea946e8543) (q (ReplayFast.packedGroup 6 0x5a5c8df413580da02b2079c5b90b7a16fc77740ad898a0d747e880f3015a5aac41340f3898a0d747e880f3015a4fca079c1db01e604d405684c5066e24f429b854f1a822d4c69e8d0b1a72160ca27879529f9076e07984c5026a02b41258251002a07bc0f093530fd21fac10185f30bfa5ea40ed420380d6019ca4b81e31f2e2634a2080d3024107862628251015a03cc0bf81ef026a092c0f041db87c6235cb1a835903b624d20f0d231088e5174a4b417f925e21120a9d1d303ea4a9a079c4c500ce04d4056824b04a20cdc1ad834f27e60dd43fe87e902fe11041e180f312f611fc0a9945d280e090c359818d8fa62f120bfd3f303de054e918847f28ba078209ac0ad2d5503ce5aa8397169d02b6262835b015a13141ae8153015a13141ae817f002a02b433387090db21b7c370869b0c3613141ae825504a2047c33785e3002a03cc2da834f0606002c0c8893507be25d412987a5132e084c06189fe81e7178c1ef88f6815b13141ae835b015a10d405680f282472e0c4a3820281e70fbc262836b06060c3c1a780b50c4a12ac1288015071e48c4353811f085a0a6c08987570efe3e1c223941711fd02b600a86a10d3602b4079811d00ce048c409822307661b943928fe117b1048e05684c527b61bdc39a87d709761a8479e80150d3603cc08f806b00ce08ec2f1825504a20d3c40d83031c821fcc3608fe1082615ec0c680512de6048c3c280e7094240bc061840f178e148c5e14123a3064c2c9009237046e49d2079c0ad061e0c22056c11f0606131400a80ad0246390436186410d7e1b04350881b07660d3c128823b200a178c08e806700d604d40c6840d00a210c40798562881b103444980e720311036206878519fe1d7c0d0d20f03d249020c6cb83107624e44c2878511ea1aca09ac5b10a3257f409a4123823e20d426286e30db60d3c18184050bc61a6c350825504a20cdc00a83d7037a06342da8123132103ce41b80f2824716d426781a10a36094c09191110876024c48e418d8dc61b6c20284410d4200546aa85fb09e21c24132818d209e0eac1e144c5af820db4a52843509890c26133952082ff1df436f86d90c1104ce1848571182d0146099805118ce322c2bb8c8482fb05f40bf8a108b570634384457b8ac217142ae80852682101a262d4a5098915e62a78321112515c62c28d3a8a3316c431f8704898b3bcc05140ad8d421a6c05644a98c2e5bf432f4133898a1462013c027026506ee36481ba84cb1a2425441a78d2209920bdc1a702f506960d287268acb1e743d3416faf5605ba251c1a3094504d63068134824f15ec09341db83b65bc21b3c52906cd115690f974916d611546d045459c16225a29fc33b192508b611688da867f300c647833f19850996132978489ff16b44c193b288c3047403580a4845b1184116845f16d911865b584611b71028e0518333a7961ab2051c0a306660db405a811f06160c0c0df86250d4e1a343449531071e0a6c27f8015085a23fa199d3cd01450c862b28b4905760afc8ed40a39df6599c77d97c1104e0e3c29f836d016a189425586a72f0e1a2434682572bf2570c02080a30d620c8403c80770baa4d3419984470a8a48e4480454faee6153cbc545659692258c8e6454f8ec61d949874515904a16bc28a45478a8e4b720f5c4db03d514fe9e8877f07ba02d206bc0d7053114666b18578898718949cb87ba862f0c5c2e18e0888cf566c05a443ba1824632216c6a724620e3c3d198150f6903b602b80ec881b4c343af930a80b74cf43c5805a87df20d405a402f87de00bc01990d687df450401890c887cf52042a74321802a0f4429f847e852f074435841e58eba10ec1b441dd8d62079205ac04f041a5f040a9404faf8210d4027830b060607741a782970496599c08f899d016a08d41d5899911fd02d6027830b060607741a7824b04aa599c187811d023e2674be0822f064202d214bd3d5109a0a6205ac0b5071e20fc14d840d04b251741f7847d209e0a5a190c30312610776be08435061626741b987e929a61f9c9e7966706060c3c08f804f03ba0c84241823486430c84662810517050c8619087f512522e0c67941ddacce015c1f3941503ba120c27f94110bfe54ec28c872087cf015c03780132c2617fcb0b40d1971a382413e8dc2816b1b3c8f9861523e1013ebe080b50d0e22fc05a87eb133a013c036811f06e60c0c1f19667069e10b4206404f816a1fac4ce97c10d9601b408f806700d60c3c1b983032cce095412581e304d2031c705822f0d9a09641c7978701a20a6c309804e852f0a5c1f394172772237c36a8774809f15c41d5804f11250a5e1f388df035e217c43582970e9e25e43198ea4852f1d3c0e592c0809f262c14b875f23e64b5488a804f259102d618780b4887b02e421e40b582ca5f041c79231023e019c03680b504965484181836b069e078c202826b081b0eac47f40b580d601b4033811d023e26741f197c1246200549e7830306e611fc26181e30fd21f9ca77840d087e061c47f838f2a421fd427f84b50536159419985ab049a05c405a4317862e2e642328e3a862f119c2318b96843f087c13440d181a20c5a4cfc05907ae5eda28ac7e90a292676185804293370abcae448a38b7e552a3d8c8a3197e34fc13e8b5489d72cfc5a0896516a912e627587b10971) (ReplayFast.packedGroup 6 0x17e65d86ac803302dc356881b2676070c59c8ca7059a5aac1878c8f194a0b9438780191942259c1bf4019816e206c64796ab023e32ec71a82cd0efe11dc3708c95003615bc1584017816e4f340e1801915e6005a00cc2cd00322bcc1134019859a09ac9bc805f15e6006202fc0b716724f340e182cd04d6325c04980a7191a522c650845f213a439a00cc0b7279a070c408851703f6328200bc0b7059a017c173801904da128c31e8645002e0a0428b96ba80331a7c34c8811059a02dc621822b0542006465080e10a2e174411d405f9022061c1b9805f05010b9e05b8ca3059a4de459c8737054232844048c93279a070c0928237178a325a150c811279e4fcc3e0828100be0b9c15082248a2f0b342208c931fa6329c09f86e10d321a7c59c8c97046e3f4c653812513d62f1440385b7194913feb7896351de1130e09a948f1ede130a262cbc108ca3b12250cd4b1b2e09f45b0448f806a0a420d9c619057e1c6c0d941b5821e1ab431281b5039e043c9e588110e76120a0dad3f3036a043c2414427806e04820a8c4bb02a106d608786ad0c36188c087878701461f241ba4151a81206d208cc11901e9043eb55861b0c46189c31286db0dc6073ca5685f7021e054400d8cbb0539054608f85f302a2251c65d90b882a315a40078cbb094e078ca81410f823e043c05b83ab191d043e08f8427016e010c101848f1936043c0a844278bee17cc213961288c702dc6bf4461a2c6462c8c4845d8f0e577222cc80d0c3a1ef434c86d9047a234a1c4c0390416517a19acbd907110bd63709242822b239c3a4960b022a23620e2c52b079d070e0e294b5038630aa0e2c1c3185623f401696ea83873f446178c2308c630b440d81c3186211841b941c388c630b440d8b2908ba11640e285670afa15ac6128c290f3a0cd417a86c3279608940e1835328023ed42ae8523093e309a19ac1c50ad630a42be8c2508c630b45948197100e1164a718303184e502c29181c30bb10bd660c8c1b1652065c5ff88070eb211642e48c1d066a1284613852329760bd2250c7d7283e2162231cb2908ba0a145ff445da95a5274616881108ba30c20e2c811293a201c22c8b29032e175c47e94a50387248c44f892728a6306c1a98c1f066e1164a5696ab19762ffc1798c1d247e543c3a082d7184e30a46b281c3038a1e746128c190b3a127c70c856088c3201c594819708b2160c2eb8925129e0cdc231835488bb160c40184591652065c2eb8925129e118419b845d06aa118c61744618da21182231c70f1835118677d88fc88bb1b4440b949d11f9116622f8b28883f1a2c20f445788ae2024b9e44579a6e201469c443f816a1ab221dc4872c163332044c9291a4e022431c4435806206c200dc013003601ba218c6a3016910b62fd888488270ed428b4265a8fe2572087c2e3021d055e3c5843f030e062c4468156837706ec3d042418bf616ac27a826509e1017e02f8240881b201c206440f9ade357c6cc8d9b12ca35e21d9c045080d0e9e1d383b31afd10364048dbe880f187c1c643b39b1211746c343a787660e9a1f7c62501690ece22b84591b710e9e6ca84631b2d0e5e6ae8d8d1ada25946bb438188160ef219fc1a300c600aa11bc33f046e14fc5ff43798c523d32042c085080d0cae6dc86511b75035e19580d683c307846474359808608d2153c379054d0cce19988dd1ab619521a2ce5512ca39b219cc85720d2256219acc1917fe30846158c2f074e3072178c61505e10cce6528d5b19290bc63af8718859f155421f41a1834207d40f891a48563010c4174275856246fc3a991da84ab33ac656827d1681084e4559606840754343a541cf80da002a09dc7cb0275043e0a181ab021e0bc20cfc1cf2a0504de09b8b6e82a324142b74137816e5b3c6df4099a1ae44bc16490c880170c3c0054027a8e6067c135400b801604d433c81368017002c09a80270f9a4f2a013c6231fde1cca005c135059a04d4013869f0d32203404c82f3002a1b949e5864b0cce1cbc1ec87d10bc60474035846110b20544a0a861106a6002cc06857b09fe10dc1e2864912e504de04c87f6804f0264a528303023a047c46b806b00ce1dfc40d81351c6a009c1a88043026a3fbc14d83e30db21cdc1d58568804f04d47f78f95002a0d8c3058027272a4f544c7831f12e216d49bf81372ad603049d986c11f0e1112013cf9506c6182c7f780270cda4cfc1f1900507023f849f583350e3a5c72013d627004e04dc015413b8fa2028a04cc13504aa02643e6952104ce0cb204cc25506d60c0c04c813b06a61f0409a8212827704d404c86ac82475b6c6d34099860604d412a82cf06d6599400a86db0dc204ec34c869f06a61f443e08611080a080cac1811f09ea048c04c84e5045302dc647413b823e04ea0f0cc93194e32444b28ca482771b8418181351f2a505436d847304aa0b3c1b5966508820bcc00a811d00ce01ac1eb8461027613d411481e1099e261a0f0c4f5099e094c67f80b71b5104ee7ca8fef066e159c09d933b05361cdc827827503c20eac990889283c302dc0f042758b3e0eac13a413b86c616d42d8813b0eae4e62184c1350d590b3e23b973684ab529409a8332846f0d1419c8c068447188c1bb4213859a4de4101c2250e6e0a840e641e1991e328465282cf194d076e0c182bf0552))))) (q (q (q (ReplayFast.packedGroup 6 0x4b82081c08d0c0a17dc16a841d0dba0b6a046c01b096d0036a3f95630e6a5ddc98c4003998e2cf422d8115032e054400685d301fa249c4818003011a335c081810f0961040e07e8ccd065e3304085810f024102361e08cc7022a2cf422d800d01fa065c0a885d3124e240c001808d1126248c4888117199a1cfc0818ccf0262167c2478180822f0f046638115167a116c00680fd032e05442e989271206000c046880312b612c405b8c8f022e053e021950c822f0bcc4498cc10ede10bc347408d82be330419781aa800704fc00684bb038a000c9f089511086331c59e8115032e054407e83c1090a032c0bb81171126582c6668493029e335c04687070e3e13c430995ae829f1cac2d484ee822f04546638b3d08b6054400681c502ee032c09f84bb0006210c47681970ba6249c4ad80fd100e053c24c86e9022d053e08a8cc7167a05440b7814e82ef121409f84bb0006210c4768b3d032e333c9b287f102ee3f5c37783372a12335a0b7c45b032e14142e98927117a0f2a0a7c00d090a03f40a781b9093a130c114414f827e003425d81c50006210c476816f26ca053a0b7ccd7198e2cf422d8115032e05442e9892712061cfc284839b001a071409f84bb0006210c49288cf13ea27c4249814f0e1605ba0e2ccc7022a546c668815101fa0f048c381ed053e135c0e241ed81fa04548b941c5801a03f46638b3d08b604542e483c113e6460427884ef090611ec36081c5003621e4ad7803b023a17d405c82ce838b562c23041b9801a03f4663811502a206e48c384e322e506e63838485001a03f425d8cc7167a116c08a819702a2174c49288cf124e256c09f89f513e2000c065884311da053c3958fd71126333c4038117093255c4326864f02df21741f48414822f1bb4249876b022e33320a7c13f001a12ec00188430196331c08a8b3d02a2065c66b808d0dde053a046c8ed09361e4c0a7400d998e2cf422d8115032e05442e98925129e233c49388fb117a332c0b78893011a1214b058ccd090e122466781311fae335c0dc800d079506e638a84d506aa5dbc07183372fd502360b78893198e2cf422d8115032e05442e98927120602340d584f7065e12d4a0e8cc0811b331c6658b3d08b604540cb81510ba6249c47d84d101c605bc44989032c163334197815f19810036665816f11261214b058ccd09160f04a478cd71006331c59e845b022a065c0a885d3124a233c49388bd125617242dc89f513e20e741cd850303720234047881f001a0f3c49d885b0cb61e4436886b5090640f449b41b9998e2cf422d841682df331c6658b3d08b604540cb81510ba6249c45e81c50cae02dc2178c8e82a3160c2b5857d19ae333c665817706c208a208ac11502a2224a08ac16f03da06e440983c119964cdc28e95812f32333408a960b04be0e0c33293390e9907b61e081b919964cdc28e88152f7a5e64666960b04be0e0c23e842b0e9906e6ab28cd10a4206ae66681918086097a0b7c3c128fe202c66893370a421cac2d48ccd01fa15d4bfa41518a5614b4665951b19a1053659e80950126323c2178c02821f0c3c449830319821d041798b3d08ca065cb7a86570a9608a207bc18b084d0386b5e8234817b52b4044d6ab01120f7c0e740898dc21b7c36c861b002a043c34d80e10fde022431d87090f420b549f580bc81130534087869b01c21a8cac586e10dbe1b6430d8015003606e45cd81bd02a210bc7e88cbb294a4e2ca1d8ec728c60d3c9ec81ab0aca20fc04480f6829b05340a8c11f2d550536021810f0d360384351958b0dc21b7c36c861b002a006c0dc8b9b037a05341f2816f271616d40c88ec706ee02240a880f704a6131498241918b6a1b849c587ef0dbe1b6430d80150cca1c443d082a3081215cc028897519c2602c26292f282df043c36f955e829b1b7c00a861b0db2043c34d958b037a006c07086a30bf606ac38882e481132e6c044410f8dc2186c08786af01c21efc36c801502de18ec3cc87ef0f3a1164ac586df002a006c0dc856d037a10241e280b7097205446c8410f9fa25e0a070c6df0c3600540a6819b0cd619f2027c0e12502043c93b8191009e07ec8e4803121fe00cc11d404f809e486407092810c6607ec8e481ed021e49dc100c0b7123257ca073c1351ede120c05a93f2809f013c93640ad849a0aba027c835015a038494081fb239249dc06190ff29c23dbc027813524b649f43c382cd1056029c3b288e12a7e039a056c0ad2b3649b2056c1fb2392038494081f5016e08040568b388403038494080b7040249f43c3925b026a1d945b7423b807a457a115c205044f015c3ad41fb83f60944a6d41fb86da05948e4804f25020386ac5926c809f185c08f915f016e07d402794bf2e25013e0fa86170c9602dc0fd92190402010c93895f50c6249f493b80e1078e20d432e8c950da2013a0fdc633021e49dcaf98191879249f2087c83524d903861e081cf2be620d493b405f8c220e02013c6ad059a206c02f8043294a3f440138191080a54641918203063e3e5422240278d5a206c1668fd105ca047c021805f1c6a02dc00a80e11c8220d408781cf1f2a42e45c189470ad200b4013836e81c33f44a52811f0086206c71a80b7002a0b34370861b2b160a545cd81cf037219f4bc1836f0aa2139434a826b0ad1009e2fe868d004d) (ReplayFast.packedGroup 6 0x222c26680ef010e010c00a8203023a0b1c177870326d24e5406f81172cd20d5ca8c82e109ae520c02a808101720302043c1e9111613340f38043010e481c06586e909f2126447788b111c6086a08ec1e70116010c1018053023e043cbf0806711162e0c26680ef03d2021c08e920709f206740058e3281df02dc8d38955125a00cc164923b10ce4f8407780c9242e04761819394821f079c8bb81bf2239037600588fe814b079c05240678116426c033904e814b09b414282ca80cf18a403395ae81434c942409238810f250c8fb40678116029484d83dd2472079c033803b008600540058fd10efe25b40d0808706b65f0406e4087816e0284043845481bb18a418a87330dea171402840a58116426c1ee92390c52047c02993cb279e002c7e88f3d06721dea029c053011759bc0f7405380a607c404581f52cde433436886d5247220d405a86ba81430b34135825280a759bc0fa81f10116433401a811d014a04d405081e703e2022c0fa966f219a1bec01a804303f2043c06e801b025a079c0f8808b03ea59bc866803500de014c08f9135023a0bb437e957302ba0c448d482c705dd02860f381f1011607d4b3790cd0df600d402181f9021e03740e7801b052204b47e3824d025e0282096c015005609a4033800b04d9043eb378b8281bb0f1c8cd921b2fc24892045d66f065259bc04581f503e2043c17781e703f2465408f81450086466c5c183c7016e08fc16681c302d203741f5812d0f1a019c0058898847f59bc18f904e821f079cb3281f103ea079c0218b83233608fc8d487cd209e20d401d8ebf0b9a467c8d285dd2342584406185cb021d08fe82781e717061d7c0fa81f103f2465408f9135099a1854021919b0c620f1c41a919f0daa19644a0893f121a251429c93f90a6a57342e591a109ee464c42481a08227186c3bc87730cd2044c394823e8557187405e87cb1fe25e1c34481671279023615596a0810f54ec043808c864b02dc6c742ed80820bb2191c231067d0c7e09a959a862b13745be4311885e23fca5e955e85cf148cbd942e38dd60c52007c00f00dd000631882df01b624ec00096d685bf18c41e3865e82c7058cafc845085b70c4c9b442b590ce00cc1648846854b02f42f840898ce60222100c3d704010a8e3a8841284ff0f641c442418d420fba0dec2e305bd063e3cd8452829b02f40c7411583ce264a016c80d1079009e0c5850e8033229c1494017808a137ca2d400b817a0064b5594ad0016009cb558cbb294a52b400c800b002e206c37296651fa20b9408f8115003615bc0a6834f085e00b20a6d665128e009c0de9582803352b47e894a519765aac12086e10016053408a8225069e00620a6c14d1fa20904370800b295a32ec00c414d829a3f4400b881b04821b8400582e52d565294a56966519760d3c2028229023e0eaa114c3c12b35006605b801903c105367e882410dc2002ca5694a5112608a41a7842f029909061528017859a04d4acd8cbb1fa252b436c801700165294166834f026a089436086db0d7e0382112c76d1989005e65d94ad0c021b6c00596ab294a599491c8b9b0d821af42a181cf026a1d12005c6a3059a1a8ca5696ab0016005a07fc09103865c2c59c400b90361a7ca5287c1002a1a6430886e5295a4f3465d86a306a6089409e87cd0fa25aacb328fd1023e03aca8f8b8309ea002c26780ff07610896a56881b294a32ec3618225301a020c0e641bd826a092ca2e84a6829b331c59e8cd71986300c0a6913c805b32ec7e894a506c600b444981350ff60a8c5c68df71c1a163c13f402da94a0d8c09a959b295a5aac08f8fd1103632ec1ac86db056a010ca5694a506c604d4acd83590db6006cb55811f0d361a847e8881b197600540de87cf03d20904016842d2b0621441f29148848304d400a85b5020a09045c142b587820d8c19b84412a3e11ec37082e50496566c27a83ab28ba0ad41e1958303410b3e0da9624854b02f472042a38546529415242b1817a1b92152c2a306da02d41f78f6f008e0a8c12b868d2f821a9a151c33708c60d741ad834f1d0639743ca8c4d175a0a8c73f96391cfa119c9f942a39fa232ec41f42a18c4a580a14ad1eb0c2e4b72136cbb91bb209e467c42538c064de206cd5bd0a9a18147b080d9096d080621196bc83db1ab4241947f04c500160f68135000907b6acd9178800b0a840f38295127620840f6918f22f20f548be863107ba46141e08253228e3c8c10090cb000a106413642a183da463c8bc83dd230a094c8a380b703ea0b3436a8e4119450a560f6918f22f20f548be863107ba46141e082532be6451a140c0b7194909b6a91917e84a7536cb33823b84a23bea0fdc1352b5d07b6ac59178809f0a9402741d78d161534b439511004212dc1df85f70f8e1b8cad841bb837618420e2c61b1ae219dc1ca9230837302f4b8c8e40835709441b641a7914a2cfa0cecccd050a2e520bbc06d02df13a41bc415f83ae0c920a8c62308b20c4208bc203096904561ee81ce821f13e45f44103820634ec2bb8d06820715ac1bd400380063312046c437034e10e2006c68b0339000e08a83c100063344a8d8cc728fe335c6658589001a166c66781032b2a1cd408792e10dee0232087c4850875040e081948f25d5040e6678ccb13e65ddcbde88150206582c6668487291e)) (q (ReplayFast.packedGroup 6 0x5e6acd815720710596acd81572072060c045800902ae566c0bc81651e8e01cc27e85bf0b76067443288c907e611ac1fc84111fba1a0c0d4904c833b13f47a3816500e616fc2dd8945123e0664826819d119a11ac1fc8fdd0bde06ec81081b52c6106ee163963b2091067648f8199209a21a40ce868d035306a481085071f46189c07841a9ac62189c43f419d90d221dc7ee80b712d225247d1825b1a4a3f0a0ccc5bb0b7210447dc416589fa16f42dc817902ca3d447b1861b0dc20bd4b12872d1e7e1d642358f5d1192242c299416582f2059481c4179899a41220b2c07320a21b8430d85bf0b760f6c17a97550f5a1a0c344872d07f21d640bc88c9201e251416085e882af055cacd84fc82af1a2c00481b501e30b3405b85bf0b7a16e435586af0dc60054067879d0c22367423a8dac819f16fc2dd85b91b3e11d46d94009863e13f40788157019e0024117818320a2403c3b0816504a2092c7d18fdd006206740fb822110be17bc3748ff510e24fdc16d904282cb060c067900f20420aec078845d20a103c6370861b019e03c409a86e102ae033c11781830d161a3433d900f20723f7423588cd10ee21a44a4819d04b63e8c0ff8fc282af022c7a340f196121a9a067c009045e022c0c18241016a1a6c27e86db0dc21b8c7a380150da2414430a95eb1f4600c40fa96af10be2184476882320e2410c16a85a70c5e033a060c0150b7e16f42dc80c101e22f7c5f48bd5093e18440dd85530f42191c0ab40f1afda165c5e740c18b7e16ec2dc8bf12fda2f4a004c08b030613f47a381bd001202d4370801520a203c4128824b1f463f7401888ad10be22bc235903902ca0b241598f7901823fd2078c1830116002412081bd204203c4af58fa281e313f405a86e120a218543688f470b7e16ec0cc81f5058a217c4308165115e208c81c807307f217ac067c8e90cb500260de84bb001204fc30793f30b6900260c1808b201e3d1c0de80cf1f4600241f890428013091c7ee84bb0012408415d84fd045e075c81c846b0d0a233443b888705c60edc7fa40cf8306022c80784bb1e8e06f40049021057613f411781a9033a095c432868d11520d343d6870d1d9603c2004c4fd00a2159c11780090fbe1f6419b825104961f447d18fdd006207cc0ce885f115e11ac81c84150d16075c4688ecb208625bc82886e90f6e033a0dec28b0305067630c81f30869039e01880e68333141c7a341658d1604d400a85bf0b7a16e412080b50862066436d86e302ca184471884751c3d05962dd85b91e52154cbf68e3681831b8c36d82410d16034c3a381bd0182108c79440e79fba40e4810819d1241022e0b2800b0116039c27e41d38b7616e4a3f971b1e15059600586ad014e51fc0b295232e35074616682b0836711ec79485db0775068631b88f308d50676461846a83070fb441a905482d316fc2dc847708e604d46d041658b7616e46d98bf105063c9a0aec5bf0b7a07a431a4157aa92055a0a9c3e10905054635685a30d25045e08b85e3028b51fc1844117822e51fc096c00b0d59045e9f98117023b002c05a4117aa36523a087c015085601642e740ef8326049a06fc7cd003a0542067c761036503061a3856e8143549424f9222811704d47b7408783260e1a002c2bf0009019e05b8d4916be09f46c440218d1a04d435740118022008403340818022021a028c08106160204a568050810f008410f4067852e1ea2028c081293a204477d94b51fa2019c05b80511c160d446cc822d1b2a366c6af8fc903850146040949d10223f4403394e7016e103c040949d102252d47e8915100a23b74a9687ed112501468a88081293a2044a5a80511c361dec70a8df91fa630f2028c0870102019ca4e933522a220443f587e7296a539c00a826f04d6540c16180bb0422111c23f86c700d21e3483f856305ee014494c408780ce0204043949d266a454440887eb0fd252d4a73801503a2074c0368069040a1e341f384830ff2022c33897c5019e08d2045c1832b560a9a043d49d0fd63bec12281fd04d5020603380810eb2002c04380df118245447058b0906ea1fa407797fb0182028417d89650e1e022ca20810b280e06ac08785f72d2e0482087d4251e7a054a077c53712f5037e9f98087810e002c04080670606230470597c10116028406089652ff503065e682851dc5028670b8285171d022e72a8285173d021e0408067016e325cbe083031c16343466d8ce712ca331a040cfd11a162f2c142800b1dc1019e0058067010e2f244478d0901163b8c4ca80c11db602840408c68818355649f993cf1dc20c041a78344814302847e88ee08143161c401834903261c3c77d834f1cda1e5409290f31095022ebe08066810f019c043808b2f823792045c08716f60a146588067132a022c0408c348117022c6e9834f1df5022e8a28ddf2ab24fcc6f1830112ca3732043c06704fa09ec5a28087165e022c1a7835d174e26545e680a1061a0c045e58965173d02869f98bc7109601b41f3408b84fa09ec77d8b44810f019c040c35b1df5019e05b84a080ab108c1a040538116014c0b2904e80a700ec312839103ce022cbf0805300ce047c02a93b901ba540c0878b830c4a222c26680ef010e135c04597e10016547c22380a107ba48e202ac05303ce022c08f8067021e5f845c186250076) (q (ReplayFast.packedGroup 6 0x14405b86e120a2005437186db0012099c1e085b9028641241e3903500b2102c34e83bb0e12578423a80cf0b3e1d9a009c0090f9613f431183c12b621b848288013206a0f1c8244013884601640d9400d8012004c0b2800d08e600843e58308804303340798165001a00540ab802101e23de4004904d2b6a41249ce82a309961bcc04583ad2071003607c815700260594006847e81f3055c0108013019a0594079814501e33de42df85bb01f20ff40ad8c5f1d6e051c82685971d6603a4078415b8b7e05ac0ad8b3082d716fc04b8093026a2d8a07cc0510b7203e4599815b812a04d40e140f98b72025c09a876681e7059400981570b7a16e407980f90b7e16f42388c6f1d6a024c5e840f382ca004c2df85bb0b7a056c07984710b363bb2079c5bb0b7a16e478a80f30b4211cc184415b82ca03340098021209a056c0a2c4770289059601081570b7616f42dc81651d323a6c73c8bb30126314c2cd818082cb00840668f790026055c00485bf0b7616f42dc816502d641340a38c4f18ae31544e88c4d08ea104481c83fb0c4656c43e1879d02f105ae0b28021019a3de4009815702d6176c824818f030639dc7bc8c4d01d237f20c1c5bf0b7600540cc8093189e31540c18c50833300542df85bb176a2ec45d781838982060c2599042831f16ec2cb8c551cf6024c5da416b82ca055c2dc8c571cfa024c5db4165804203347bc80130b7e16ec2dc816502d6045c74f8e89157a167c74990490307002426090430dee153431195e10d8a1234b98416b8b7e16ec824816b0bb6166c2d28e871d2210a421584c10e9a410a0b5c5bf0b7616e474f8e89026210ac44e416582ca033482680130042055c2df85bb02d604c474384231cf605c6208903882cb004c01080090b7e16ec0b2947f02d6061c0988e8708ea063a0b2c0210b7616e40c08e9e82b7159c2dd85bd0b72060478a40cd82ca004a04dc3f326c256da024d0bb20c1008e20883f2802700840ab85b909fa1404024801309e6051c01185dd18ad008e0ab84f30bba051c00486290b7e16f42dc8c6718e2277c641841108021a2c2c594ee8027002427185011d7e004c1cc90bb07ea454c04d80230b99026e00487cb0b6901261cc85010012012427990bb2b460fd2024c50102ae159c26581712b1613ec0248ed109490126024885f12d10126004882111da18dc41883a519660fd2010c0090092055c0c1809b004216fc2dd85b91d0e3a242cd8e75189e024c5d740218012139c01085bb0b7a16e4211842b0c461f2c0668e9f157a3a6c2da961b076a056c2868988819b002427387cb08ea245a04dc1570306002401080cd01363e8ca33965d1df5026e0cc80090c460084066803101361b4437082670d36005482885a70c2e18bc1fb8968813706640048021019a413404d9039084611f204dc0b5045e00242dd85b900e610441f988cd10723b3c04d9021042e3f74414827d27e63a9a0ccc5bf0b7202dc6c38d8108ea07b20c1c15707ae0082078c5bf1722383c04a81351ac103361e8816e80430024010808d919640d2010c0090042012646584fc8043002406680210c3a012404686e120721a2cad88ff10f7a1f343e1801d0336401c1d686ff084a08f2024c5bf0b7a039c1d18fc30092081401b938c8043008406690510c6e22e4434808d01e240e2046c0090c4622cc46388b910d216fc2dd807307e611ac1fc84111fba179c341904d038258c47b684211f4640847fa822f011903c6004862320a21a2c0c18267002a25a40788fa30d465ac49f283d30bf1060e34580090c4616f4ad88ff10f7a1f343e1904d003a40840a58179890611f4a3f84250c22314a010c0cd20a218dc45988c70012008481c8135001a107a010c00907e611ac2088fdd209a188c3e58020819b232c004409d8de2033404e41698d16037c765415782ae3d1a0b2c7af0011055e004862901d612420a6c68902cd01ee03e807b029903e67668c8301262fa2073c5bf0b7a5c7a045c0730b7e16ec20880f90331009e2de85b90a61002600480e6801b16fc2dc816908e611dc75c809517a9002641a8399011612443128027030600242008073001a055c3af83df09f5055e1e085bf0b7616f42dc852f120e2424457894d08d60fe427685e70bde0d7c010400d89761334b148500801320d4312802700121a2c00682a10112203400a841d0d16189400680892035039e01384fd07c2039a0a6cfdd08d640e2073d04901163d1c27e80270012060c2df90510ebe039c2388265039e1e1c6d28c73012e3af2073c027001216e40e787871b762fdc04a8edc804f05e40b2959b0012022c0c1802709fa06d42dd85b91e8e3de4824904d082213241f988cd119221a448f85930b22052c3d690212cba3e8c30c80e712d24142073c6e12d3a1aa47ee867b0472079c21a40278012060c045959b02f213f40da816502ae06a40dd819d04c240d47a38f792092039c0de84bb097e410c16a87d5004e1d440a681a520a206847ee40e7a0920f1c82886e126224e1c16780e71f4506f62df85bd0b7206f47ee846b1192231448588b10a5e18dc1d0875920a218bca1141bd8d1a098c35785a903a506ee00481a9036a06740bc81652b36022c0c185bf0b763de40f58f472092410c03984bf20e223c446383f90d0603c20d4c6e30f8e1ab20cec6db2ea9) (ReplayFast.packedGroup 6 0xd440e18b6d03260dac6df83531b821ffc6b3870f066e4d4cba185df0882368c2b380510166024c0938db50f8a369c074804c811702dc03c800b1fa201f45b693791b7e359c17d835103860d4c6e08337059a3564b9a87b91b12148c6d3806b1b5d020e7e880b700f2002c6df807d1ace0bec1a881c306a6370416693f31b723564b9a8d890a4614a46d78da7010a4de203ecfd1016e01e40058dbf00fa35cc17c82cd01063704045846f03860dcc04693790fce4cf4198818704dd023605b93cf1b720dcc6b387e92e6a534c2918dae81170a3405b800b010637047e88dbf00fa35cc17c93cf1b720dcc6b393950fd21c3c9f58daf29fe4d644a9408395e601e203ec30306d901e600580b700f2070c9e68fd11b7e35f46e0807d1ace25941818d7280fb02dc6be807903864f346e08fd11b7e359c4b28d73002a0b349bc807b83b20464a3d407980163f4416680b726f222846be807b1b7201f422a808300f214a4291852d1b4e36bc6c48085829e01aa041c0b716da0bcc1ba94a310223702035c10d008625dc03581110f5101f602188e480f702dc5b681931afa04fc9f993cf06061e0c1b18d732d4601443d5806080f302dc5b681931fa222846dc8455100e1764493945312b601e41ba8811070a370203ccfd1114202dc18187831ae60d2c0f882d680b701e499e805b11c901e603d93cd0279016e02d835300f2517403dc1df0312338c2ac40798d2e020c19381cc80ef02dc09140739032005423b86a480df0434187890f0e6210ca030c00b016e2044be0949d1111017e0858d1c80b307cc15e957680ab4de41a781a7112e1ec44b28254809301241ba881106da0cdc7e893f322a20d4405b8ca1194e32940f08c9302161e5441994cd193501261ba88110fd63f449f9836d002a2d4c5a78b55167a01242758b410216212c5939151167209dc59d81d906f901261a78351167250fc59340418b0634ba002c2bd000900b608d80f4800f001cabf4027800e53b2011c0071265004e05e855a80130244004400d8d460742004c0930385001e0098009209218a40098007001a41941cc80232091004e0098007001a002401390350c5201049ae8ea107821374024402780260034004802709fa00b401a91ab03ce02dc02a88cd105a21a402c8fa3049e09fc84d902120a2403c15c876505fd01660f380332d5e06b482882bd041a403a02ac4fd001a005401a807b02124e2c08b810f08f500b601383d709f9009e009800d001218a40208023004e0f0485d97e907e9004e003800d0012004c2808f791efa18a4011c3d126b9004e011800d002a004c016815900c21a02016c00d26ea004e006800900ee01f403c853b113a472caec802d2b6601ec82180131fe900b62dd85bd0b72157ca8f8f148047001c0468008800f00b40118007001a002482184fd20a241241e386371166231c02a84d901b240e423587431fb90156011904d004641240169051078e18dc45988c7001a01ec0039043002a4e2c02a8f790a82035202ac023209200b482883c70c6e22d448585bd0b72132c298402d801a002401686f7017a007409a937b0611007602a87cd00b2007435c40558f3648c402a405981be1ef40b340558d721874bfe814d0b4d00b605e800707ea002430e800d0e8654cc3308fe71f5e05747e640238046009e004862926ba0032011c00d0082002400383dd08f20fd2003c009000e008c31480eb0731008e8248007801a002400384bb097a130401188cb02c64132003c5bd0b72001c47788b11212039c0168fc3004e14c2016c0090c5203ac0048629000e23bc458800d26ba562c1e0863709f5009e00683c1078e08ac8284007801a16fc2dd85bd1062125c24a80070bda0ea445a890b004e0f1c01e800d1ef214049a38f928047003400481c91ef100860498050802721d404e400d8026002431488e30019004e004802120a2187427e800d0782004c37081692b621f343de8723003a1ae40b3401382ae004c826903908220142010c013209a13f400683c102ae008402a8865116a2324011903912d23e8c6928fc301ce00b481a4055923e412425d904d09fa0f0400485bb0b7a16e41e3903500b200b481c841107e6022c2c988cd1ef2052c43484e1006e4084821806f2b4e14f40f38fa3016e10d2016c68b0846080402a847b0806190c3e287e701410086009904d09fa00340ab800920920f1c81a802121363e8c01880b7005a40e4208809b028e3d9a016c68b0846021441b86e68043003482483c7206a192c009815700e6246c45784fd133e016482683c10012188c01087cd0f861ef4016801d08fa0e040a1805f0846142c34190392bee410a010c4fd133e0f04004808f0dc60082039c4fd001a41241e39035133e192c1e0800900e600b4371808e80e7003482483c7206a192c009807302ad023e111869d0f1101ce82684fd078200242dd85b900421eb43e6902108fa052c21181710b29008600484fd078248c4af395bb1faa120a009c00d02ae00242df85bb0c461f2c009903900e600841c78ff1087e1a0c80783f91192412448582ab20a21d9439c85bd0b7212ec2994021801a055c27e800904ce188c010868900a202dc37090510dc61b6c3e59049078e40d402181e72b46582417290430976139c9f780c11ef2081c04788311f46572cb57402189fa)))) (q (q (ReplayFast.packedGroup 6 0x4f346e088030b9200246b3806d013e01c45b68d89074e12c40cb955d1b5e248c44f955906da52746df833706a21fa4288873f1afa35cc00382e92c7a0a346ab825d2ee902365b680091fa20c2c1b6840d066e023204fc0091fa236fc296806d1b1102360c68d9680c3225404696e0808301849e685672a3e01842b38041026201c40b6835b0011018603081330ace547a030d7c10011016e18193f280a70d74004401b8a4604aca1482e6800745441ad94a513f601c408b830b06065b6424183e70036033c0308003020a25f4029401b80360d6c02d82990182082404f8290819f0ab4ac28274819b0d6ca52813508ce4542038c0fb01fa01c41ad94a5026a0e2c048407180e20022062c4c9097e4c0a038c11f00e24544a5686ac8127117c0494059816e0162060c18701ad0096183802481731e1c2bc4093812605f205ac3c101c102c60d185ff03c6181437c8796812f01cc5b78097166d02a600480b51a8202c469c811700162d4c60a8d3d032620044498349017234840548bef19d902e640080b11a72045c60a8b53032620743e28d0b1a661ddc0b940b58162112c69c40b1850202c460a80c119da049405c8d410686200c05a8b528183382c65e8b5304fa002c69e40b98172030406285451949031605c96fe818333b468585c901722d4c0588c15024a115c5e2833b112502e63518280816b2f1468540b1801210bc44b889301624f346a08e0b19da1e5419e8b53032e525468540b196a6117c68540a192965af204ed22913ee4b0204dd5b10789013eb4b804e812b3abc5de827d1bb5024605a9150811f02dc09b408d809e2252018d1eb0062442a015c0b90056171c9a6400d8d161abc35587c90019022e1a7835d0ff5021eb7883232aa10216185800881071e54713831a80fb3d64a314061862e0182000c4f9000101e603c804680f718c406d407980da06fa03bc787109d01ce0498095038500ee30d839e805b54e4756400f801204d4016800f0d86119a007c02d001204d4007803b023900b60048135005a1fac1ba404da7060134075928e809b4a3c03b8023252e01345cd807300ee0c92039c04d0d8201cc94b80770186440c470882a809b4e0cad780b700ee0134116929680e701cc951929700ee02dc16686d51c822db203bd38303f64a3a039d58b251d01ae00481350aad007600e8f590e460e3a030c68f0cfe4c1a020c1031a0a010469a405b85321c0414e404f857e013a026c04d039e20d409a804d039e178c030404d8bc6016c03587870612203c026406b8c4604d402d897f00e625fc1844061ab3e4e9c356405b80b601841f085e080c304d405e80490cea002202dc0bd101e0c22026c5df009304ec184402d801e03dc1374025802a17cc2fe815e804701b4004cfd1009a1b4416680b700124de445080251942008c29185290a5a327464d80851929008e01280b70046324c0168025016e2ce40048ca1032e013436888a10f0611a42888c910e1e016c181836d00920cdc23681c280b702dc01280231926013436887830012328459c8469032e22843ed8af3194e5ba47e482f30092070a016caf3194d008e02680b7004a2ce40048ca10da22284402802d00461e5465393cd03860494013cbc500a1008e013802d06ca013405b80251672002465090d11246227c368878308d2065c450880526f2008c36986b708861f8c64c82a906325172013c02d009a02dc0128b39001232848688923113e1b443c1846911424de416687db0e7e1d0464e8c91295e009c09281290386327c9e68ca710a6538c64d402d862601343688783004a02dc11b833d00b5009e01280b7009a1b44450874119221f6c39e8b39001232848688925129e1e0c4028027279a329c387833d0f65009e1898923032e08dc1818026804b002405b804d050a2dac36888a10ca64de407282cd16b20bec0308b710e1e01dc0e1806b0ee225844ab892b112200945ad830300f5009605b874112ca2d7499d835108de04bc1b6828d26460b64016817502da159c012406b816e0134142800916d61b444509379059a148c294852d00d501de05b804d050a01845b88b590da2228417d800916d6194c9bc82cd2e6a35641b3852300d72d7c03b808516cd018605b804d050a2d6436888a105f600245b5865326f20b349e6881115e6070c1ba8b5d06ce0c0c03b8b5b080a11245af80610a4601ac5b34061809a1b444508653016e0a145798b5d10220dd41818b5b051e4f2c289927a80b74f34653400980b60134004828527e60bcc9e7881d0da202dc450865306064d4cba185df16b22d6c2208b630ace01443a086b70dae2dc41a9859916ba02c45b4405b809a002414293cf27e6207436880b70cfe0ccc02988a116be0c0c5ad805b16c61134030897d16cd01863a085251175002605b8061194e01346528805279e0cdc08b8b39191e070c38780792df2327c028800901dd01e605b8061194e3294647811703864f3c19b804d193603a42c6971501fe0552030c0b7194a4f3c9f993cd06a6070c0288c93191e0c0cb518b39001232440438060809b02dc026800b19450136041830300fa020c1b58fd1016e01e40058dbf1ace0bec1a881c306a637046b9874116da064c026867f06663624029876900b625846d188410166113c01080c4809b02dc03c800b01063f4403e808b2e96) (ReplayFast.packedGroup 6 0x19c6ae8d8716be36346c5982129ce065c6b682f70a224a7405085c0803b232c09a804b116e028c044965b0171000600b8001000a05bc08f801d076601e4010401d809605bc022803102de011c19080331125005e0008005005200740b7811f2f8a12ec26f80331ede005c98493010dd2013489480b72cba47fc15f821480671d64019401d823e00040028029002e01e48ff8017009a0f7c0d1801d261200dc03b4017802e00d4274958b006d00d60388045049200d4aa14037823e153a01ac62d0c3e18a408f8060806700cc2a740178452005a019c61f0c7a0e7a018c4070f0d0076025816f09d21f3409a80530e69005e00b968d00ae047c03c81a3003a0814018817700c200d498640318f0e002c0b784e90f1e1f3409a88aa803b189402b811f2b1602a43c380b109d21e3a00bc11f00f21c1cac58017003a480a00bc11f2b16015c03c81a3006e00cc383801700c200c40624037816e1c1cac58787015217b4374803709520afc00b92948067047c383958b0f0e02a402b81a3006600de03c968d2402562c3c38061006b01c4022817b01a6092403685dd04e6010413840338c2a047c05b81f7002e00cc21a803d220100ce30a886510c2251441182f105be17943d692930da212ac1ea81e48053001400088cb2b1601e40144031808a0402014c11f00431e1c2a7820f01510076987929b0f0e153c427400580020864000958b009605fa000c00d00164b740008033016e007412c803522160014025813525160abc0fc824b048e4aac8f5829500620adc3f0886510c622a443e828700521eb4010834c8053087409a82b7005202443cf402983f219440144005803a4b7401a910b000a00cc01b823b23d500de12c8288806b00740008033026a02b200ec005003a08ec019401d809600cc09a80050002083cae494891df60d3cbb540058086000600080bd000200cc09a804b000a2c24475400180964a2c0198135000a000496e8235001607e465a8b42800b06e4002830b2515001617993f30066454458481e7000202dc036836d293a3f441a787e9006a47ac01b803f009e3d6400e9229280e001414d81af24ce217c169886b013900de96e823500fe01ba01ac251006500060258001035600ca000d53b04b24b0400a80b723d6016403581e700ca00d496e8295046a012c945803722de052406a92d925ae1d940004037a5ba00cc05b84af10be21c403d403580d600d4106928a806b01ac032805905e600540198035040a0204084803680f70934af1924712924b2a035c059006604d4113800e80b3012c7e891eb251607cc02c80a9006601ac09a861b285e003a035c07f25b901668f5928b03e600c496080b700d64b7403f805880d707cc12c80b7003a06c442f886b03960814914401d8c32007202cd2c125ba08d403d4033801201640fe808d00463f4401980e300d6012c05b807d03864a2c96e92d90eca362c04293f3065502360358602810b02dc5b7840d0126014203fc76525b100ce0358009009601b496e928b23d645bc257886511360af401980b7000e01ac025928b25ba36ac00481e705fd00ce035800900964a2c8f5916f057a0b3437297bb006601fc2a3889280ff2034a904033a5ba4a2c8f5916f095e219c9f08033057a01fc96b80af25b101fe37b87030a8e5cea03ed3cd00d6012c94592dd00125aac1b6955911560cb41a8854725be224c0b0807d03b501ae004820500b1007600e92de80b30024166808d04160214135826f031602ec03f820d006f540c12c801523d648a40f3928b10aa4b040e5886d10d6220c42f805922de00dc03580d524ce0b7496b40858012023405b80bd000e02149f9973925b23f44047852d00da019a046c0090096188203ed65b22dd01be3f28ea880d7034c0bd83b904d101863c3854f00c2224a029c3af054a084a027c817102201f2002c04f0009005e038801680970c2c0058009026a119a016c02d1775012699280b5016e153c6c5400d817a003200ec0bd00da0072006c00d00d608349f9400d801a01ac024964d1df50126035820d279a4544356400d9fa2054c035820d00a2562c30d800d00920712006c09b078a2c24006940a808305ec9b5856309b604e200fc0530082347c5a881931fa202a400f8ceb011a34dc2c0896b124a4ea40258cd2803f02347e880a90082347c669871301d201bc694851f16a2064c09f8d3708ae16044b5801b124e0bdc47d8cdf09a6007c242848717ba34c2037c08d16a2064c0208d1f1a6e160404f8d3f19a601bc0c880a908ae25ac3898927124a256c9d488111ad633ac1a9801f06e2337c179895e80df34dc0208d1f0a4e14a467c806f0151027e6698d371006010468f8581021a2d440c98349013e02a4b05825f090a0e4c060852719f2243c689887301664c5c71e87dd124a253c2a440c190f623e4440409f8082347c38b83490b022d440c98529098d01060208d3f00a6027c1a48cd2813f027c69b80411a7e014c40180c116a1014e00480cd182501060298ef3008103060c68d088083002409a8d0919a6027c2418041015234dc67c852d196e115c9e68c13260a167469883cd2f82328a04fc1171826023600493cf103a2d440c9833706ba0d3c69f8cd319d63f44054896519be0c0c08585df0242159c0718082800f021400393f31b71001e042808d0386)) (q (ReplayFast.packedGroup 5 0x161c00d401f801200ac005801f06b600a2015c00b1fa200241ae834f00aa1ec41818fd101521c3c12a801f27e613fc121914505d6106a014cc0104fa2c9a00ac015010d009e00a802a80430054089401d802a145200bc04b06d900167e8804b007200143c0936300164fcc0c28291113a048408383750fd6005c0d59344802f00542f9862b0c5a06dcadd8483087a0122002d65d1509000600090c92252005c8978005005a435c2d982b5224e219c9f08099099a553406490fb0e06031c432889b009644043b182fd05a20a7200bd10b00f2003486b801700024324894910b00960a7c880912b057a132c0138028802f435c896910b000243240109129000a0f0402591010eca0af4b9183d5223100068858001002e0072016c0792215009e88580cb0192009c89390fb221632cc1014029800a02dc0a04027818e032c33191268043038c03c802e803308d41f180038016008400c800900522d0c13e8caf005a00c4054805b100a002413e8caf1c16000c6628cf719ca3024092833b004d00c670589fb060a33149f98b09196e15fa016cfd1003200240148021168609f46578e0b2f820892014c019001200847e880a5050a00a470597c1006900a61818021050a006400480a51c162e949f98b0922a22edc5de8b2d005208446a24029a2a22cb45848bbd27e62edc7058ba528ba4c944258b8c804302dc003801919f23f440528e0b1cc60084a2e97c11d5e00a49f991511d4e4c947e98c5880533ab4704896506063932010c0b7000e0084be08eae80432ee405b8007003233e40528e0b1cc608440018c59063a014200cd4ad004252744088efb1fa202dc00c80671b1602fc0cf945d072e01a411940198042527440887fd1df60cdca5a830b1fa200548a8834f006200cc0cf933528ba022c1088035003200b47578eb11c9e399c23480290155006618b8018805b00d40ca8015005a398c7328e4308d200a4288402d802a212c1c28029005900d65ce8bbb171a2e944b28bbc80673f4404a80d1006600d442581950b0e00b4041870f12ca038c03a80c300be2e72018cea7176e0a4c13e819f1bad0086a4e8811296a0c2c77d8fd1264a00848a8834f006202540688033006a212c7538bb704fa375a01acb2d18b209f461940339cc62e9413e8dd080634c94185915110220d3c03787fd002a079c12c94e7266a022c149819500521764493892328a623540188bbd1d5e393c7468e0d1cce3ff417b82d7247e21ba018c195006239346f98e43228a2e72018c5d912461d042888dff1c12228c6fb40298a52181c7248e5f1c02259474b4021a96a4c94240949d10221fa41858fd1016e) (q (ReplayFast.packedGroup 4 0x34096800d00164f3400283e70906004c0538051016e000c00080070ece5cb404b4005809600240078005001a002c24181510e92522400c8625122a0cd2007c80b00124f34006800b0096192c010861b0cd20f9c24197552742029c02880b7000e00040e381c30ece01cc02e81950b0a244c5b14009801200367e881350016003433f800b0906003c001400d802a04d4005804b001a186c31280050906000c11a899b04963bea006c1350096006c00a81350016120c001800d00d20e3411a875d2912018c32395c91336005c0ee80110d1a0694256801c802f1b346a94015826a000c014813500160054241800f86b2005c076800e802b04d40058483004e012c09a8029000a0754012806929d20e3409a804b046a0ef43aa9373003e0052013c04b026a00a400281d5004a01a4085800b0c4a120cb8c8235016a0ef41188026805304d4005803b004a19fa00fc13500161d741b48a3d09060ffa00dc00d000b00141074017802e0374005801f00120d6c1ae834f0f62006c0148b2b04f62cd2014cfd1112e1c3c015827b175625945d1830317564fcc27f8bf500522faa015c70f16ee25945ba830327e613fc5c28b810053148c20d401b9fa2225c38782fb050a09e408a8dd512ca373c0c98279050a3f4444b87ff06065bdc9f98de71302) (ReplayFast.packedGroup 0 0x12c9f9800d0046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35233 : (runProg 6 (evenMask 217) (s35233,get4 s35233 0) p35233).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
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
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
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
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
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
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [30] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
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
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h34 h68 h72 h76 h88 h90 h96 h102 h108 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u96 (R u79 (R u76 Z790 76) 79) 96)
  have u32 := (R u96 Z1606 96)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s35233 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u63 Z3266 63),Z6428,(R u1 Z3 1)⟩,⟨(R u68 Z1004 68),Z4222,Z7274,(R u68 Z1004 68)⟩,⟨Z1917,Z5058,Z1917,Z1917⟩,⟨(R u113 Z2532 113),(R Z5544 u90 90),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3553,Z6620,(R u65 Z233 65)⟩,⟨(R u24 Z1195 24),(R Z4418 u90 90),Z7631,(R u24 Z1195 24)⟩,⟨(R Z2081 u72 72),Z5178,(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨Z2699,(R Z5759 u102 102),Z2699,Z2699⟩⟩,⟨⟨(R Z510 u90 90),Z3718,Z6975,(R Z510 u90 90)⟩,⟨(R u96 Z1425 96),Z4680,(R Z7818 u108 108),(R u96 Z1425 96)⟩,⟨Z2198,(R Z5278 u102 102),Z2198,Z2198⟩,⟨(R u113 Z2956 113),Z5836,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z734 15),Z3915,(R Z7153 u108 108),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z4807 u72 72),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2361,Z5374,Z2361,Z2361⟩,⟨(R Z3118 u108 108),Z6140,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3318,(R Z6495 u34 34),(R u65 Z28 65)⟩,⟨Z1053,Z4264,Z7350,Z1053⟩,⟨Z2002,Z5078,Z2002,Z2002⟩,⟨(R u113 Z2571 113),(R Z5561 u90 90),(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3591,Z6660,(R Z294 u72 72)⟩,⟨Z1287,Z4488,(R Z7678 u108 108),Z1287⟩,⟨Z2112,Z5204,Z2112,Z2112⟩,⟨(R u118 Z2792 118),Z5780,(R u118 Z2792 118),(R u118 Z2792 118)⟩⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u108 108),Z3756,(R Z7011 u108 108),(R (R (R u76 Z614 76) u80 80) u108 108)⟩,⟨Z1479,Z4728,Z1479,Z1479⟩,⟨Z2247,Z5296,Z2247,Z2247⟩,⟨Z2991,Z5859,Z2991,Z2991⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4012 u72 72),Z7182,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1786,(R Z4831 u72 72),Z1786,Z1786⟩,⟨Z2384,Z5393,Z2384,Z2384⟩,⟨(R u127 Z3162 127),Z6192,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3397,(R Z6544 u34 34),(R u65 Z68 65)⟩,⟨(R u24 Z1090 24),Z4312,Z7392,(R u24 Z1090 24)⟩,⟨Z2030,(R Z5111 u90 90),Z2030,Z2030⟩,⟨(R u113 Z2633 113),(R Z5586 u90 90),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R Z349 u72 72),Z3658,Z6708,(R Z349 u72 72)⟩,⟨Z1304,Z4584,(R Z7734 u34 34),Z1304⟩,⟨Z2140,(R Z5222 u90 90),Z2140,Z2140⟩,⟨(R u127 Z2840 127),(R Z5796 u102 102),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z682,Z3799,Z7046,Z682⟩,⟨Z1509,(R Z4772 u72 72),Z1509,Z1509⟩,⟨Z2303,Z5312,Z2303,Z2303⟩,⟨(R u63 Z3025 63),Z6052,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z915 u90 90),(R Z4048 u72 72),Z7221,(R Z915 u90 90)⟩,⟨Z1818,(R (R Z4869 u72 72) u102 102),Z1818,Z1818⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5416,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u118 Z3212 118),Z6252,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3489,Z6579,(R u65 Z129 65)⟩,⟨Z1167,Z4362,Z7585,Z1167⟩,⟨Z2046,(R Z5158 u102 102),Z2046,Z2046⟩,⟨Z2672,Z5668,Z2672,Z2672⟩⟩,⟨⟨Z455,Z3689,Z6917,Z455⟩,⟨Z1370,Z4632,(R (R Z7754 u34 34) u108 108),Z1370⟩,⟨Z2172,Z5245,Z2172,Z2172⟩,⟨(R u118 Z2897 118),(R Z5814 u102 102),(R u118 Z2897 118),(R u118 Z2897 118)⟩⟩,⟨⟨Z714,Z3863,Z7111,Z714⟩,⟨Z1546,(R (R Z4790 u72 72) u102 102),Z1546,Z1546⟩,⟨Z2344,(R Z5332 u90 90),Z2344,Z2344⟩,⟨Z3086,Z6088,Z3086,Z3086⟩⟩,⟨⟨Z966,Z4176,Z7244,Z966⟩,⟨(R u68 Z1863 68),(R Z4886 u72 72),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2504 u80 80),(R Z5478 u102 102),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨(R u63 Z3240 63),Z6316,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u63 Z3272 63),Z6447,(R u1 Z12 1)⟩,⟨Z1011,Z4236,(R Z7283 u108 108),Z1011⟩,⟨(R Z1922 u102 102),Z5063,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2536 113),(R Z5548 u90 90),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z244,Z3563,Z6632,Z244⟩,⟨(R (R u24 Z1204 24) u32 32),(R Z4436 u102 102),(R Z7643 u34 34),(R (R u24 Z1204 24) u32 32)⟩,⟨Z2086,Z5188,Z2086,Z2086⟩,⟨(R u118 (R u113 Z2731 113) 118),Z5764,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3726,(R Z6993 u34 34),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u76 Z1430 76),Z4694,(R Z7826 u108 108),(R u76 Z1430 76)⟩,⟨Z2214,(R Z5282 u102 102),Z2214,Z2214⟩,⟨Z2969,Z5842,Z2969,Z2969⟩⟩,⟨⟨(R u79 Z750 79),(R Z3984 u72 72),(R Z7164 u108 108),(R u79 Z750 79)⟩,⟨(R Z1759 u102 102),(R Z4811 u72 72),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2365,Z5379,Z2365,Z2365⟩,⟨(R Z3122 u108 108),Z6148,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3326,Z6512,(R u65 Z32 65)⟩,⟨Z1072,(R Z4280 u102 102),(R Z7355 u34 34),Z1072⟩,⟨Z2009,Z5083,Z2009,Z2009⟩,⟨(R u113 Z2575 113),(R Z5566 u90 90),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R Z298 u102 102),Z3602,Z6672,(R Z298 u102 102)⟩,⟨Z1292,Z4502,(R Z7688 u34 34),Z1292⟩,⟨Z2121,(R Z5208 u90 90),Z2121,Z2121⟩,⟨(R u118 Z2801 118),Z5784,(R u118 Z2801 118),(R u118 Z2801 118)⟩⟩,⟨⟨(R u15 Z634 15),Z3761,(R Z7017 u108 108),(R u15 Z634 15)⟩,⟨Z1483,(R Z4752 u72 72),Z1483,Z1483⟩,⟨Z2254,Z5300,Z2254,Z2254⟩,⟨Z3002,Z5864,Z3002,Z3002⟩⟩,⟨⟨Z864,(R Z4020 u72 72),Z7187,Z864⟩,⟨Z1791,(R Z4842 u72 72),Z1791,Z1791⟩,⟨Z2393,Z5401,Z2393,Z2393⟩,⟨(R u127 Z3166 127),Z6204,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨Z88,Z3451,(R (R Z6551 u34 34) u108 108),Z88⟩,⟨Z1110,Z4322,(R (R Z7448 u34 34) u108 108),Z1110⟩,⟨Z2034,Z5128,Z2034,Z2034⟩,⟨Z2645,Z5610,Z2645,Z2645⟩⟩,⟨⟨(R u1 Z414 1),Z3666,Z6894,(R u1 Z414 1)⟩,⟨Z1308,(R Z4596 u102 102),(R Z7740 u34 34),Z1308⟩,⟨Z2148,(R Z5227 u90 90),Z2148,Z2148⟩,⟨(R u127 Z2849 127),(R Z5801 u102 102),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z690,Z3830,(R Z7058 u34 34),Z690⟩,⟨Z1519,(R Z4777 u72 72),Z1519,Z1519⟩,⟨Z2318,Z5317,Z2318,Z2318⟩,⟨(R u127 Z3050 127),(R Z6064 u34 34),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z926,Z4132,Z7226,Z926⟩,⟨Z1835,(R (R Z4873 u72 72) u102 102),Z1835,Z1835⟩,⟨Z2454,(R Z5428 u90 90),Z2454,Z2454⟩,⟨(R u118 Z3218 118),Z6264,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),Z3496,Z6587,(R u76 (R u68 Z181 68) 76)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z4372 u90 90),(R Z7591 u34 34),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2050,(R Z5162 u102 102),Z2050,Z2050⟩,⟨Z2682,(R Z5675 u102 102),Z2682,Z2682⟩⟩,⟨⟨Z478,Z3694,Z6928,Z478⟩,⟨Z1382,Z4640,(R (R Z7760 u34 34) u108 108),Z1382⟩,⟨Z2182,Z5254,Z2182,Z2182⟩,⟨(R u49 Z2920 49),Z5819,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z718 u80 80),Z3874,Z7125,(R Z718 u80 80)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z4794 u72 72),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2349,(R Z5338 u90 90),Z2349,Z2349⟩,⟨Z3093,Z6100,Z3093,Z3093⟩⟩,⟨⟨(R u24 Z971 24),Z4188,(R Z7249 u34 34),(R u24 Z971 24)⟩,⟨Z1879,(R Z4890 u72 72),Z1879,Z1879⟩,⟨(R u49 Z2511 49),Z5499,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3249 127),Z6328,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 (R u96 Z3294 96) 127),(R Z6456 u34 34),(R u65 Z20 65)⟩,⟨Z1023,Z4244,Z7289,Z1023⟩,⟨Z1933,Z5069,Z1933,Z1933⟩,⟨(R u113 Z2540 113),(R (R Z5552 u90 90) u102 102),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z261,Z3572,Z6640,Z261⟩,⟨Z1242,Z4458,(R Z7648 u34 34),Z1242⟩,⟨Z2093,Z5195,Z2093,Z2093⟩,⟨(R u113 Z2739 113),Z5769,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z551 79),Z3733,(R Z6997 u34 34),(R u79 Z551 79)⟩,⟨(R u76 Z1440 76),Z4708,(R Z7834 u108 108),(R u76 Z1440 76)⟩,⟨(R Z2236 u108 108),Z5288,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2980,Z5849,Z2980,Z2980⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),(R Z3992 u72 72),Z7173,(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨(R Z1763 u102 102),(R (R Z4818 u72 72) u90 90),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2369,(R Z5383 u102 102),Z2369,Z2369⟩,⟨(R u63 Z3126 63),Z6156,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3372,Z6524,(R u1 Z41 1)⟩,⟨(R u24 Z1077 24),Z4296,(R Z7361 u34 34),(R u24 Z1077 24)⟩,⟨Z2016,Z5087,Z2016,Z2016⟩,⟨(R u49 Z2597 49),(R Z5573 u90 90),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3644,(R Z6679 u108 108),(R u15 Z308 15)⟩,⟨Z1296,(R Z4556 u102 102),(R Z7696 u34 34),Z1296⟩,⟨Z2130,(R Z5213 u102 102),Z2130,Z2130⟩,⟨(R u118 (R Z2805 u102 102) 118),Z5788,(R u118 (R Z2805 u102 102) 118),(R u118 (R Z2805 u102 102) 118)⟩⟩,⟨⟨(R u79 Z648 79),Z3765,(R Z7022 u108 108),(R u79 Z648 79)⟩,⟨(R Z1496 u95 95),(R Z4760 u72 72),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R Z2264 u12 12),Z5304,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3012,Z5871,Z3012,Z3012⟩⟩,⟨⟨Z887,(R Z4032 u72 72),(R Z7197 u108 108),Z887⟩,⟨Z1799,(R Z4861 u72 72),Z1799,Z1799⟩,⟨(R Z2398 u102 102),Z5406,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R Z3198 u54 54),Z6212,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),Z3456,(R Z6559 u34 34),(R Z113 u4 4)⟩,⟨(R u118 Z1120 118),Z4344,Z7567,(R u118 Z1120 118)⟩,⟨Z2038,Z5150,Z2038,Z2038⟩,⟨Z2664,(R Z5617 u102 102),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z437 65),Z3675,Z6904,(R u65 Z437 65)⟩,⟨Z1341,(R Z4608 u102 102),(R Z7744 u34 34),Z1341⟩,⟨(R Z2158 u34 34),(R Z5231 u90 90),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z2859,(R Z5806 u102 102),Z2859,Z2859⟩⟩,⟨⟨Z694,Z3848,Z7096,Z694⟩,⟨(R u96 Z1529 96),(R Z4781 u72 72),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨Z2328,Z5321,Z2328,Z2328⟩,⟨(R u127 Z3061 127),Z6071,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z949,Z4150,Z7235,Z949⟩,⟨Z1845,(R Z4877 u72 72),Z1845,Z1845⟩,⟨Z2475,Z5444,Z2475,Z2475⟩,⟨(R u118 Z3223 118),(R Z6276 u108 108),(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3517,Z6599,(R u1 Z200 1)⟩,⟨(R Z1181 u95 95),(R Z4392 u90 90),Z7604,(R Z1181 u95 95)⟩,⟨Z2061,Z5168,Z2061,Z2061⟩,⟨Z2691,Z5683,Z2691,Z2691⟩⟩,⟨⟨Z484,Z3701,(R Z6936 u34 34),Z484⟩,⟨(R Z1393 u95 95),Z4656,(R Z7767 u34 34),(R Z1393 u95 95)⟩,⟨(R Z2186 u108 108),(R Z5268 u102 102),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u49 Z2932 49),Z5825,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z723 u80 80),Z3878,(R Z7131 u34 34),(R Z723 u80 80)⟩,⟨(R u96 (R (R Z1655 u80 80) u95 95) 96),(R Z4798 u72 72),(R u96 (R (R Z1655 u80 80) u95 95) 96),(R u96 (R (R Z1655 u80 80) u95 95) 96)⟩,⟨Z2353,Z5348,Z2353,Z2353⟩,⟨Z3097,Z6120,Z3097,Z3097⟩⟩,⟨⟨(R u24 Z977 24),(R Z4197 u90 90),(R Z7254 u34 34),(R u24 Z977 24)⟩,⟨Z1892,(R Z4894 u72 72),Z1892,Z1892⟩,⟨(R u49 Z2524 49),Z5507,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3254 127),Z6407,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3298 127),(R Z6476 u108 108),(R u65 Z24 65)⟩,⟨Z1046,Z4252,Z7331,Z1046⟩,⟨Z1978,Z5073,Z1978,Z1978⟩,⟨(R u49 Z2550 49),(R (R Z5557 u90 90) u102 102),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z268,Z3582,Z6652,Z268⟩,⟨(R Z1282 u90 90),Z4468,Z7669,(R Z1282 u90 90)⟩,⟨Z2107,Z5200,Z2107,Z2107⟩,⟨(R u118 Z2781 118),Z5774,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),Z3741,Z7002,(R u76 (R u68 Z593 68) 76)⟩,⟨Z1469,Z4720,(R Z7845 u108 108),Z1469⟩,⟨Z2241,Z5292,Z2241,Z2241⟩,⟨Z2986,Z5855,Z2986,Z2986⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4000 u72 72),(R Z7178 u34 34),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1772,(R (R Z4823 u72 72) u90 90),Z1772,Z1772⟩,⟨Z2377,(R Z5388 u102 102),Z2377,Z2377⟩,⟨(R u127 Z3151 127),Z6168,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3380,(R Z6539 u34 34),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1082,Z4302,Z7380,Z1082⟩,⟨Z2025,Z5099,Z2025,Z2025⟩,⟨(R u113 Z2622 113),(R Z5578 u90 90),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3651,Z6692,(R u79 Z341 79)⟩,⟨Z1300,Z4568,(R Z7726 u108 108),Z1300⟩,⟨Z2135,Z5218,Z2135,Z2135⟩,⟨(R u63 Z2815 63),(R Z5792 u102 102),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z659 79),Z3774,Z7040,(R u79 Z659 79)⟩,⟨Z1505,(R Z4768 u72 72),Z1505,Z1505⟩,⟨(R Z2268 u12 12),Z5308,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R Z3016 u90 90),Z6032,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R Z911 u90 90),(R Z4040 u72 72),Z7216,(R Z911 u90 90)⟩,⟨Z1813,(R Z4865 u72 72),Z1813,Z1813⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5412,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3202 u54 54),Z6231,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3464,Z6571,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1129,Z4352,Z7572,Z1129⟩,⟨Z2042,Z5154,Z2042,Z2042⟩,⟨Z2668,Z5639,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z447 65),Z3683,(R Z6912 u108 108),(R u65 Z447 65)⟩,⟨Z1364,(R Z4618 u102 102),(R (R Z7749 u34 34) u108 108),Z1364⟩,⟨Z2168,Z5237,Z2168,Z2168⟩,⟨(R u118 Z2886 118),(R Z5810 u102 102),(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨Z702,Z3859,Z7101,Z702⟩,⟨Z1536,(R (R Z4785 u72 72) u90 90),Z1536,Z1536⟩,⟨Z2338,Z5325,Z2338,Z2338⟩,⟨Z3071,Z6079,Z3071,Z3071⟩⟩,⟨⟨Z960,Z4164,Z7240,Z960⟩,⟨(R u68 Z1854 68),(R Z4881 u72 72),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2479,Z5470,Z2479,Z2479⟩,⟨(R u63 Z3235 63),Z6292,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3536,Z6608,(R u65 Z225 65)⟩,⟨(R u24 Z1188 24),(R Z4408 u90 90),Z7622,(R u24 Z1188 24)⟩,⟨(R Z2077 u102 102),Z5174,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨Z2695,(R Z5755 u102 102),Z2695,Z2695⟩⟩,⟨⟨Z492,Z3708,Z6945,Z492⟩,⟨Z1403,Z4668,(R Z7798 u108 108),Z1403⟩,⟨Z2191,Z5274,Z2191,Z2191⟩,⟨(R u113 Z2947 113),Z5832,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z729 15),Z3882,(R Z7136 u34 34),(R u15 Z729 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4803 u72 72),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2357,(R Z5354 u102 102),Z2357,Z2357⟩,⟨Z3108,(R Z6131 u34 34),Z3108,Z3108⟩⟩,⟨⟨(R u24 Z988 24),Z4206,Z7264,(R u24 Z988 24)⟩,⟨Z1897,(R Z4900 u72 72),Z1897,Z1897⟩,⟨(R u113 Z2528 113),(R (R Z5523 u90 90) u102 102),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3260 127),Z6415,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u63 Z3267 63),(R Z6432 u108 108),(R u1 Z5 1)⟩,⟨Z1005,Z4224,Z7275,Z1005⟩,⟨(R Z1918 u102 102),(R Z5059 u90 90),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2533 113),(R Z5545 u90 90),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3559,Z6627,(R u65 Z237 65)⟩,⟨(R u24 Z1198 24),(R Z4420 u90 90),Z7636,(R u24 Z1198 24)⟩,⟨(R (R Z2082 u72 72) u102 102),Z5179,(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨Z2700,(R Z5760 u102 102),Z2700,Z2700⟩⟩,⟨⟨Z512,Z3719,(R Z6977 u108 108),Z512⟩,⟨(R u96 (R u76 Z1426 76) 96),Z4684,Z7819,(R u96 (R u76 Z1426 76) 96)⟩,⟨Z2203,(R Z5279 u102 102),Z2203,Z2203⟩,⟨(R u113 Z2958 113),Z5839,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z741 15),(R Z3978 u72 72),Z7154,(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z4808 u72 72),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2362,Z5376,Z2362,Z2362⟩,⟨Z3119,Z6143,Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3320,(R Z6496 u34 34),(R u65 Z29 65)⟩,⟨Z1057,Z4268,Z7352,Z1057⟩,⟨Z2004,(R Z5079 u102 102),Z2004,Z2004⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z5562 u90 90),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3593,Z6663,(R (R Z295 u72 72) u102 102)⟩,⟨Z1289,Z4492,(R Z7679 u108 108),Z1289⟩,⟨Z2113,Z5205,Z2113,Z2113⟩,⟨(R u118 Z2794 118),Z5781,(R u118 Z2794 118),(R u118 Z2794 118)⟩⟩,⟨⟨Z618,Z3758,Z7012,Z618⟩,⟨Z1480,Z4730,Z1480,Z1480⟩,⟨Z2248,Z5297,Z2248,Z2248⟩,⟨Z2992,Z5860,Z2992,Z2992⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4014 u72 72) u102 102),(R Z7183 u108 108),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1787,(R Z4835 u72 72),Z1787,Z1787⟩,⟨Z2386,Z5394,Z2386,Z2386⟩,⟨(R u127 Z3163 127),(R Z6195 u34 34),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3412,(R Z6547 u34 34),(R u65 Z69 65)⟩,⟨Z1093,(R Z4314 u90 90),Z7394,Z1093⟩,⟨Z2031,(R Z5113 u90 90),Z2031,Z2031⟩,⟨(R u113 Z2634 113),Z5588,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u24 Z369 24),Z3661,Z6884,(R u24 Z369 24)⟩,⟨Z1305,Z4588,(R Z7735 u34 34),Z1305⟩,⟨Z2142,(R Z5223 u90 90),Z2142,Z2142⟩,⟨(R u127 Z2841 127),(R Z5797 u102 102),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z684,Z3800,(R Z7048 u108 108),Z684⟩,⟨Z1510,(R Z4774 u72 72),Z1510,Z1510⟩,⟨Z2304,(R Z5313 u90 90),Z2304,Z2304⟩,⟨(R u63 Z3037 63),Z6056,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z917,Z4122,(R Z7222 u108 108),Z917⟩,⟨Z1823,(R (R Z4870 u72 72) u102 102),Z1823,Z1823⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5421 u90 90),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u118 Z3214 118),(R Z6255 u34 34),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3491,Z6580,(R u65 Z130 65)⟩,⟨Z1168,Z4364,Z7587,Z1168⟩,⟨Z2047,(R Z5159 u102 102),Z2047,Z2047⟩,⟨Z2673,Z5669,Z2673,Z2673⟩⟩,⟨⟨Z459,Z3690,Z6919,Z459⟩,⟨Z1371,Z4634,(R Z7755 u34 34),Z1371⟩,⟨Z2179,Z5246,Z2179,Z2179⟩,⟨(R u118 Z2899 118),(R Z5815 u102 102),(R u118 Z2899 118),(R u118 Z2899 118)⟩⟩,⟨⟨Z715,Z3866,(R Z7113 u108 108),Z715⟩,⟨(R Z1551 u90 90),(R Z4791 u72 72),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨Z2345,(R Z5333 u90 90),Z2345,Z2345⟩,⟨Z3087,Z6091,Z3087,Z3087⟩⟩,⟨⟨Z967,Z4178,Z7245,Z967⟩,⟨(R Z1865 u108 108),(R Z4887 u72 72),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R Z2505 u80 80) u108 108),(R Z5479 u102 102),(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨(R u63 Z3241 63),Z6320,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u127 Z3291 127),Z6448,(R u1 Z15 1)⟩,⟨(R u68 Z1012 68),Z4238,(R Z7284 u108 108),(R u68 Z1012 68)⟩,⟨Z1923,(R Z5064 u102 102),Z1923,Z1923⟩,⟨(R u113 Z2537 113),(R Z5549 u90 90),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z247,Z3564,(R Z6635 u108 108),Z247⟩,⟨(R (R u24 Z1208 24) u32 32),Z4444,(R Z7645 u34 34),(R (R u24 Z1208 24) u32 32)⟩,⟨Z2087,Z5189,Z2087,Z2087⟩,⟨(R u118 (R u113 Z2732 113) 118),Z5766,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3729,(R Z6994 u34 34),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u96 (R u76 Z1437 76) 96),Z4696,Z7827,(R u96 (R u76 Z1437 76) 96)⟩,⟨Z2229,(R Z5283 u102 102),Z2229,Z2229⟩,⟨Z2976,Z5843,Z2976,Z2976⟩⟩,⟨⟨(R u79 Z751 79),(R Z3986 u72 72),(R Z7166 u108 108),(R u79 Z751 79)⟩,⟨(R Z1760 u102 102),(R Z4812 u72 72),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2366,Z5380,Z2366,Z2366⟩,⟨(R Z3123 u108 108),(R Z6151 u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3327,(R Z6516 u108 108),(R u65 Z34 65)⟩,⟨Z1074,Z4284,(R Z7356 u34 34),Z1074⟩,⟨Z2010,Z5084,Z2010,Z2010⟩,⟨(R u113 Z2576 113),(R Z5568 u90 90),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z3613,(R Z6675 u108 108),(R (R Z299 u72 72) u102 102)⟩,⟨Z1293,Z4504,(R Z7690 u34 34),Z1293⟩,⟨Z2122,Z5209,Z2122,Z2122⟩,⟨(R u118 (R Z2802 u102 102) 118),Z5785,(R u118 (R Z2802 u102 102) 118),(R u118 (R Z2802 u102 102) 118)⟩⟩,⟨⟨(R u79 Z645 79),Z3762,Z7018,(R u79 Z645 79)⟩,⟨Z1490,(R Z4753 u72 72),Z1490,Z1490⟩,⟨Z2256,Z5301,Z2256,Z2256⟩,⟨Z3003,Z5865,Z3003,Z3003⟩⟩,⟨⟨Z875,(R Z4024 u72 72),Z7189,Z875⟩,⟨Z1796,(R Z4846 u72 72),Z1796,Z1796⟩,⟨(R Z2395 u102 102),Z5402,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3175,Z6207,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3452,(R (R Z6552 u34 34) u108 108),(R u1 Z101 1)⟩,⟨(R u118 Z1111 118),(R Z4334 u102 102),(R Z7450 u34 34),(R u118 Z1111 118)⟩,⟨Z2035,(R Z5129 u102 102),Z2035,Z2035⟩,⟨Z2647,Z5613,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z415 1),Z3668,Z6900,(R u1 Z415 1)⟩,⟨Z1310,(R Z4600 u102 102),(R Z7741 u34 34),Z1310⟩,⟨Z2149,(R Z5228 u90 90),Z2149,Z2149⟩,⟨(R u127 Z2850 127),(R Z5802 u102 102),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z691,Z3842,Z7064,Z691⟩,⟨Z1520,(R Z4778 u72 72),Z1520,Z1520⟩,⟨Z2319,(R Z5318 u102 102),Z2319,Z2319⟩,⟨(R u127 Z3051 127),Z6065,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z940,(R Z4136 u90 90),Z7227,Z940⟩,⟨(R (R Z1840 u4 4) u34 34),(R (R Z4874 u72 72) u102 102),(R (R Z1840 u4 4) u34 34),(R (R Z1840 u4 4) u34 34)⟩,⟨Z2465,(R Z5429 u90 90),Z2465,Z2465⟩,⟨(R u118 Z3220 118),Z6268,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),Z3498,Z6588,(R u76 (R u68 Z182 68) 76)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z4376 u90 90),(R (R Z7592 u34 34) u108 108),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2051,(R Z5163 u102 102),Z2051,Z2051⟩,⟨Z2684,(R Z5676 u102 102),Z2684,Z2684⟩⟩,⟨⟨(R Z481 u12 12),Z3696,Z6929,(R Z481 u12 12)⟩,⟨(R Z1388 u95 95),Z4644,(R (R Z7762 u34 34) u108 108),(R Z1388 u95 95)⟩,⟨(R Z2183 u108 108),Z5255,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u49 Z2921 49),Z5820,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z719 u80 80),Z3875,Z7127,(R Z719 u80 80)⟩,⟨(R u96 Z1645 96),(R Z4795 u72 72),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2350,(R Z5339 u90 90),Z2350,Z2350⟩,⟨Z3094,Z6104,Z3094,Z3094⟩⟩,⟨⟨Z972,Z4190,(R Z7250 u34 34),Z972⟩,⟨Z1885,(R Z4891 u72 72),Z1885,Z1885⟩,⟨(R u49 Z2514 49),Z5502,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3250 127),(R Z6331 u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3295 127),Z6460,(R u65 Z21 65)⟩,⟨Z1025,Z4246,Z7291,Z1025⟩,⟨Z1939,Z5070,Z1939,Z1939⟩,⟨Z2541,(R (R Z5554 u90 90) u102 102),Z2541,Z2541⟩⟩,⟨⟨Z262,Z3575,Z6643,Z262⟩,⟨Z1259,Z4460,Z7653,Z1259⟩,⟨Z2095,Z5196,Z2095,Z2095⟩,⟨(R u113 Z2743 113),Z5770,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z555 79),Z3735,(R Z6998 u34 34),(R u79 Z555 79)⟩,⟨Z1447,Z4710,Z7839,Z1447⟩,⟨(R Z2237 u108 108),Z5289,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2981,Z5852,Z2981,Z2981⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z3994 u72 72) u90 90),Z7175,(R u15 Z760 15)⟩,⟨Z1765,(R (R Z4819 u72 72) u90 90),Z1765,Z1765⟩,⟨Z2370,(R Z5385 u102 102),Z2370,Z2370⟩,⟨(R u63 Z3127 63),Z6159,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3373,Z6532,(R u1 Z43 1)⟩,⟨(R u24 Z1078 24),Z4297,Z7367,(R u24 Z1078 24)⟩,⟨Z2019,Z5092,Z2019,Z2019⟩,⟨(R u49 Z2598 49),(R Z5574 u90 90),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3645,(R Z6680 u108 108),(R u15 Z309 15)⟩,⟨Z1297,Z4558,Z7717,Z1297⟩,⟨Z2131,Z5214,Z2131,Z2131⟩,⟨Z2806,(R Z5789 u102 102),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z656 79),Z3767,Z7033,(R u79 Z656 79)⟩,⟨(R Z1497 u95 95),(R Z4764 u72 72),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R Z2265 u12 12),Z5305,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R Z3013 u90 90),Z5890,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z888,(R Z4034 u72 72),Z7199,Z888⟩,⟨Z1800,(R Z4862 u72 72),Z1800,Z1800⟩,⟨(R Z2399 u102 102),Z5408,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R Z3199 u54 54),(R Z6216 u108 108),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3458,(R Z6560 u34 34),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u118 Z1121 118),Z4346,(R Z7568 u34 34),(R u118 Z1121 118)⟩,⟨Z2039,Z5151,Z2039,Z2039⟩,⟨Z2665,(R Z5621 u102 102),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z440 65),Z3677,Z6906,(R u65 Z440 65)⟩,⟨Z1343,(R Z4610 u102 102),(R Z7745 u34 34),Z1343⟩,⟨Z2159,(R Z5232 u90 90),Z2159,Z2159⟩,⟨(R u24 Z2866 24),(R Z5807 u102 102),(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨Z695,Z3849,(R Z7097 u34 34),Z695⟩,⟨(R u96 Z1530 96),(R Z4782 u72 72),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2329,Z5322,Z2329,Z2329⟩,⟨(R u127 Z3062 127),Z6072,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z950,Z4152,Z7237,Z950⟩,⟨Z1847,(R Z4878 u72 72),Z1847,Z1847⟩,⟨Z2476,(R Z5445 u102 102),Z2476,Z2476⟩,⟨Z3226,Z6280,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3521,Z6600,(R u1 Z201 1)⟩,⟨(R u24 Z1183 24),(R Z4396 u90 90),Z7608,(R u24 Z1183 24)⟩,⟨Z2062,Z5170,Z2062,Z2062⟩,⟨Z2692,Z5694,Z2692,Z2692⟩⟩,⟨⟨(R Z485 u12 12),Z3703,Z6939,(R Z485 u12 12)⟩,⟨Z1394,Z4658,Z7778,Z1394⟩,⟨Z2187,Z5270,Z2187,Z2187⟩,⟨(R u113 Z2940 113),Z5826,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z726 15),Z3879,(R (R Z7132 u34 34) u108 108),(R u15 Z726 15)⟩,⟨(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96),(R (R Z4799 u72 72) u90 90),(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96)⟩,⟨Z2354,Z5349,Z2354,Z2354⟩,⟨Z3099,Z6124,Z3099,Z3099⟩⟩,⟨⟨(R u24 Z981 24),(R Z4198 u90 90),(R Z7256 u34 34),(R u24 Z981 24)⟩,⟨Z1893,(R Z4895 u72 72),Z1893,Z1893⟩,⟨(R u113 Z2525 113),(R Z5511 u90 90),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3255 127),Z6408,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 (R u96 Z3299 96) 127),Z6483,(R u65 Z25 65)⟩,⟨Z1048,Z4254,Z7334,Z1048⟩,⟨Z1989,(R Z5074 u90 90),Z1989,Z1989⟩,⟨(R u118 (R u113 Z2568 113) 118),(R (R Z5558 u90 90) u102 102),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩⟩,⟨⟨Z270,Z3585,(R Z6655 u108 108),Z270⟩,⟨(R Z1283 u90 90),Z4476,Z7670,(R Z1283 u90 90)⟩,⟨Z2108,Z5201,Z2108,Z2108⟩,⟨(R u118 Z2783 118),Z5775,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨(R u76 Z594 76),Z3742,Z7003,(R u76 Z594 76)⟩,⟨Z1470,Z4722,Z7850,Z1470⟩,⟨Z2243,Z5293,Z2243,Z2243⟩,⟨Z2987,Z5856,Z2987,Z2987⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4002 u72 72),Z7179,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1773,(R (R Z4824 u72 72) u90 90),Z1773,Z1773⟩,⟨Z2378,(R Z5389 u102 102),Z2378,Z2378⟩,⟨(R u127 Z3152 127),Z6172,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3392,(R Z6540 u34 34),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1084,Z4304,Z7385,Z1084⟩,⟨Z2027,(R Z5105 u90 90),Z2027,Z2027⟩,⟨(R u113 Z2623 113),(R Z5581 u90 90),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3652,Z6699,(R u79 Z343 79)⟩,⟨Z1301,Z4572,Z7727,Z1301⟩,⟨Z2136,Z5219,Z2136,Z2136⟩,⟨(R u63 Z2826 63),(R Z5793 u102 102),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z660 79),Z3793,Z7042,(R u79 Z660 79)⟩,⟨Z1506,(R Z4769 u72 72),Z1506,Z1506⟩,⟨Z2295,Z5309,Z2295,Z2295⟩,⟨(R Z3017 u90 90),Z6036,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R Z912 u90 90),(R Z4042 u72 72),(R Z7217 u34 34),(R Z912 u90 90)⟩,⟨Z1814,(R Z4866 u72 72),Z1814,Z1814⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5413,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3203 u54 54),Z6232,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3465,Z6572,(R u65 Z126 65)⟩,⟨(R u24 Z1130 24),Z4354,Z7577,(R u24 Z1130 24)⟩,⟨Z2043,Z5155,Z2043,Z2043⟩,⟨Z2669,Z5645,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z449 65),Z3684,Z6913,(R u65 Z449 65)⟩,⟨Z1366,(R Z4620 u102 102),(R Z7750 u34 34),Z1366⟩,⟨Z2169,(R Z5238 u102 102),Z2169,Z2169⟩,⟨(R u118 Z2888 118),(R Z5811 u102 102),(R u118 Z2888 118),(R u118 Z2888 118)⟩⟩,⟨⟨Z704,Z3860,(R Z7102 u108 108),Z704⟩,⟨(R u96 Z1540 96),(R Z4786 u72 72),(R u96 Z1540 96),(R u96 Z1540 96)⟩,⟨Z2339,Z5326,Z2339,Z2339⟩,⟨Z3081,Z6080,Z3081,Z3081⟩⟩,⟨⟨Z961,Z4168,Z7241,Z961⟩,⟨Z1856,(R Z4882 u72 72),Z1856,Z1856⟩,⟨Z2494,Z5472,Z2494,Z2494⟩,⟨(R u63 Z3237 63),Z6308,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3546,(R Z6611 u108 108),(R u65 Z226 65)⟩,⟨(R u24 Z1189 24),(R Z4410 u90 90),(R Z7624 u108 108),(R u24 Z1189 24)⟩,⟨(R (R Z2078 u72 72) u102 102),Z5175,(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨Z2696,(R Z5756 u102 102),Z2696,Z2696⟩⟩,⟨⟨(R u76 Z496 76),Z3710,Z6964,(R u76 Z496 76)⟩,⟨Z1409,Z4672,Z7799,Z1409⟩,⟨Z2192,Z5275,Z2192,Z2192⟩,⟨(R u113 Z2952 113),Z5833,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z730 15),Z3883,Z7137,(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z4804 u72 72) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2358,Z5359,Z2358,Z2358⟩,⟨Z3110,(R Z6132 u34 34),Z3110,Z3110⟩⟩,⟨⟨Z998,Z4208,Z7266,Z998⟩,⟨Z1911,(R Z4901 u72 72),Z1911,Z1911⟩,⟨(R u113 Z2529 113),(R Z5530 u90 90),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 (R Z3263 u95 95) 127),Z6416,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u63 Z3269 63),Z6435,(R u1 Z7 1)⟩,⟨(R u68 Z1006 68),Z4228,Z7277,(R u68 Z1006 68)⟩,⟨(R Z1919 u102 102),Z5060,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2534 113),(R Z5546 u90 90),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3560,Z6628,(R u65 Z238 65)⟩,⟨(R u24 Z1201 24),Z4424,(R Z7638 u108 108),(R u24 Z1201 24)⟩,⟨Z2083,Z5183,Z2083,Z2083⟩,⟨(R u49 Z2719 49),Z5762,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z531 15),Z3722,(R Z6982 u34 34),(R u15 Z531 15)⟩,⟨(R u96 Z1427 96),Z4688,(R Z7823 u108 108),(R u96 Z1427 96)⟩,⟨Z2204,(R Z5280 u102 102),Z2204,Z2204⟩,⟨Z2961,Z5840,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z747 79),(R Z3980 u72 72),Z7157,(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z4809 u72 72),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2363,Z5377,Z2363,Z2363⟩,⟨(R Z3120 u108 108),Z6144,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3324,Z6500,(R u65 Z30 65)⟩,⟨Z1063,Z4274,(R Z7353 u34 34),Z1063⟩,⟨Z2006,Z5081,Z2006,Z2006⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z5563 u90 90),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3595,Z6664,(R (R Z296 u72 72) u102 102)⟩,⟨Z1290,Z4496,(R Z7681 u108 108),Z1290⟩,⟨Z2115,Z5206,Z2115,Z2115⟩,⟨(R u118 Z2797 118),Z5782,(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨(R u15 Z621 15),Z3759,Z7015,(R u15 Z621 15)⟩,⟨Z1481,Z4732,Z1481,Z1481⟩,⟨Z2250,Z5298,Z2250,Z2250⟩,⟨Z2994,Z5861,Z2994,Z2994⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4016 u72 72) u102 102),Z7184,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1788,(R Z4839 u72 72),Z1788,Z1788⟩,⟨Z2387,Z5395,Z2387,Z2387⟩,⟨(R u127 Z3164 127),(R Z6196 u34 34),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3417,(R Z6548 u34 34),(R u65 Z70 65)⟩,⟨Z1107,(R Z4316 u90 90),Z7396,Z1107⟩,⟨Z2032,Z5117,Z2032,Z2032⟩,⟨(R u113 Z2635 113),(R Z5589 u102 102),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z375 u4 4),Z3663,Z6886,(R Z375 u4 4)⟩,⟨Z1306,(R Z4590 u102 102),(R (R Z7736 u34 34) u108 108),Z1306⟩,⟨Z2143,(R Z5225 u90 90),Z2143,Z2143⟩,⟨(R u127 Z2846 127),(R Z5798 u102 102),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z688,Z3823,Z7050,Z688⟩,⟨Z1517,(R (R Z4775 u72 72) u102 102),Z1517,Z1517⟩,⟨Z2313,Z5314,Z2313,Z2313⟩,⟨(R u127 Z3045 127),Z6060,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z922,Z4124,Z7223,Z922⟩,⟨Z1824,(R (R Z4871 u72 72) u102 102),Z1824,Z1824⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5422 u90 90) u102 102),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3215,(R Z6256 u34 34),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),Z3493,(R Z6583 u108 108),(R u76 (R u68 Z175 68) 76)⟩,⟨Z1171,Z4366,(R Z7588 u34 34),Z1171⟩,⟨Z2048,(R Z5160 u102 102),Z2048,Z2048⟩,⟨Z2678,Z5670,Z2678,Z2678⟩⟩,⟨⟨Z465,Z3691,(R Z6922 u34 34),Z465⟩,⟨Z1375,Z4636,(R Z7758 u34 34),Z1375⟩,⟨Z2180,Z5248,Z2180,Z2180⟩,⟨(R Z2910 u88 88),(R Z5816 u102 102),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z716,Z3868,Z7121,Z716⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z4792 u72 72),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2347,(R Z5336 u90 90),Z2347,Z2347⟩,⟨Z3091,Z6092,Z3091,Z3091⟩⟩,⟨⟨Z969,Z4180,Z7247,Z969⟩,⟨Z1873,(R Z4888 u72 72),Z1873,Z1873⟩,⟨(R u49 Z2509 49),(R Z5480 u102 102),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3247 63),Z6323,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3292 127),Z6452,(R u1 Z18 1)⟩,⟨(R u68 Z1016 68),Z4240,(R Z7286 u108 108),(R u68 Z1016 68)⟩,⟨Z1926,Z5066,Z1926,Z1926⟩,⟨(R u113 Z2538 113),(R Z5550 u90 90),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z251,Z3566,(R Z6636 u108 108),Z251⟩,⟨Z1235,Z4448,(R Z7646 u34 34),Z1235⟩,⟨Z2089,Z5193,Z2089,Z2089⟩,⟨(R u118 (R u113 Z2733 113) 118),Z5767,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3730,(R Z6995 u34 34),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u96 Z1438 96),Z4700,Z7829,(R u96 Z1438 96)⟩,⟨Z2230,(R Z5284 u102 102),Z2230,Z2230⟩,⟨Z2977,Z5845,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z753 79),(R Z3988 u72 72),Z7169,(R u79 Z753 79)⟩,⟨(R Z1761 u102 102),(R (R Z4816 u72 72) u90 90),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2367,Z5381,Z2367,Z2367⟩,⟨Z3124,(R Z6152 u108 108),Z3124,Z3124⟩⟩⟩,⟨⟨⟨Z35,Z3328,Z6519,Z35⟩,⟨Z1075,Z4288,(R (R Z7357 u34 34) u108 108),Z1075⟩,⟨Z2013,Z5085,Z2013,Z2013⟩,⟨(R u113 Z2577 113),(R Z5571 u90 90),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z300,Z3620,(R Z6676 u108 108),Z300⟩,⟨Z1294,Z4512,(R Z7691 u34 34),Z1294⟩,⟨Z2125,Z5210,Z2125,Z2125⟩,⟨(R u118 (R Z2803 u102 102) 118),Z5786,(R u118 (R Z2803 u102 102) 118),(R u118 (R Z2803 u102 102) 118)⟩⟩,⟨⟨(R u79 Z646 79),Z3763,Z7019,(R u79 Z646 79)⟩,⟨(R Z1494 u95 95),(R Z4758 u72 72),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2259,Z5302,Z2259,Z2259⟩,⟨Z3005,Z5868,Z3005,Z3005⟩⟩,⟨⟨Z885,(R Z4028 u72 72),Z7191,Z885⟩,⟨Z1797,(R (R Z4859 u72 72) u102 102),Z1797,Z1797⟩,⟨(R Z2396 u102 102),Z5404,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3177,Z6208,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3454,(R Z6555 u34 34),(R u1 Z103 1)⟩,⟨(R u118 Z1112 118),(R Z4336 u102 102),(R Z7469 u108 108),(R u118 Z1112 118)⟩,⟨Z2036,(R Z5148 u102 102),Z2036,Z2036⟩,⟨Z2655,Z5614,Z2655,Z2655⟩⟩,⟨⟨(R u1 Z426 1),Z3670,Z6901,(R u1 Z426 1)⟩,⟨Z1311,(R Z4604 u102 102),(R Z7742 u34 34),Z1311⟩,⟨Z2152,(R Z5229 u90 90),Z2152,Z2152⟩,⟨(R u127 Z2852 127),(R Z5803 u102 102),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z692,Z3843,Z7065,Z692⟩,⟨(R Z1526 u32 32),(R Z4779 u72 72),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨Z2326,Z5319,Z2326,Z2326⟩,⟨(R u127 Z3056 127),Z6067,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z941,Z4140,Z7231,Z941⟩,⟨(R Z1843 u4 4),(R (R Z4875 u72 72) u102 102),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2466,(R Z5434 u102 102),Z2466,Z2466⟩,⟨(R u118 Z3221 118),Z6271,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z187 68) 76),Z3503,Z6591,(R u76 (R u68 Z187 68) 76)⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z4384 u90 90),(R Z7596 u34 34),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2052,(R Z5164 u102 102),Z2052,Z2052⟩,⟨Z2685,(R Z5677 u102 102),Z2685,Z2685⟩⟩,⟨⟨(R Z482 u12 12),Z3697,Z6933,(R Z482 u12 12)⟩,⟨(R Z1390 u95 95),Z4648,(R Z7763 u34 34),(R Z1390 u95 95)⟩,⟨(R Z2184 u108 108),Z5256,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u49 Z2926 49),Z5823,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z720 u80 80),Z3876,(R Z7128 u34 34),(R Z720 u80 80)⟩,⟨(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96),(R Z4796 u72 72),(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96)⟩,⟨Z2351,Z5342,Z2351,Z2351⟩,⟨Z3095,Z6108,Z3095,Z3095⟩⟩,⟨⟨Z974,Z4192,(R Z7251 u34 34),Z974⟩,⟨Z1886,(R Z4892 u72 72),Z1886,Z1886⟩,⟨(R u49 Z2515 49),Z5503,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3251 127),Z6336,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3296 127),Z6468,(R u65 Z22 65)⟩,⟨Z1031,Z4248,Z7296,Z1031⟩,⟨(R (R Z1945 u34 34) u54 54),Z5071,(R (R Z1945 u34 34) u54 54),(R (R Z1945 u34 34) u54 54)⟩,⟨(R u49 Z2543 49),(R (R Z5555 u90 90) u102 102),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z263,Z3578,Z6644,Z263⟩,⟨Z1260,Z4462,Z7667,Z1260⟩,⟨Z2104,Z5198,Z2104,Z2104⟩,⟨(R u113 Z2744 113),Z5772,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z556 79),Z3738,(R Z7000 u34 34),(R u79 Z556 79)⟩,⟨Z1452,Z4712,Z7841,Z1452⟩,⟨(R Z2238 u108 108),Z5290,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2982,Z5853,Z2982,Z2982⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z3996 u72 72) u90 90),Z7176,(R u15 Z762 15)⟩,⟨Z1770,(R (R Z4820 u72 72) u90 90),Z1770,Z1770⟩,⟨Z2372,(R Z5386 u102 102),Z2372,Z2372⟩,⟨(R u63 Z3128 63),Z6160,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3376,(R Z6535 u34 34),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u24 Z1079 24),Z4298,Z7374,(R u24 Z1079 24)⟩,⟨Z2022,(R Z5093 u102 102),Z2022,Z2022⟩,⟨(R u49 Z2610 49),(R Z5575 u90 90),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3647,(R Z6687 u108 108),(R u15 Z320 15)⟩,⟨Z1298,Z4560,Z7722,Z1298⟩,⟨Z2133,Z5215,Z2133,Z2133⟩,⟨(R u63 Z2808 63),(R Z5790 u102 102),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z657 79),Z3769,Z7037,(R u79 Z657 79)⟩,⟨(R Z1499 u95 95),(R Z4765 u72 72),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2266 u12 12),Z5306,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R Z3014 u90 90),(R Z5914 u34 34),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z889,(R Z4036 u72 72),Z7201,Z889⟩,⟨Z1808,(R Z4863 u72 72),Z1808,Z1808⟩,⟨(R Z2400 u102 102),Z5409,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3200,Z6220,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3460,(R Z6567 u34 34),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u118 Z1122 118),Z4348,Z7569,(R u118 Z1122 118)⟩,⟨Z2040,Z5152,Z2040,Z2040⟩,⟨Z2666,(R Z5622 u102 102),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z441 65),Z3680,(R Z6907 u34 34),(R u65 Z441 65)⟩,⟨Z1344,(R Z4612 u102 102),(R Z7747 u34 34),Z1344⟩,⟨(R Z2162 u34 34),(R Z5233 u90 90),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u24 Z2878 24),(R Z5808 u102 102),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨Z696,Z3854,Z7098,Z696⟩,⟨Z1534,(R Z4783 u72 72),Z1534,Z1534⟩,⟨Z2330,Z5323,Z2330,Z2330⟩,⟨(R u127 Z3063 127),Z6075,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z951,(R Z4156 u102 102),(R Z7238 u34 34),Z951⟩,⟨(R u68 Z1848 68),(R Z4879 u72 72),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2477,Z5451,Z2477,Z2477⟩,⟨(R u63 Z3232 63),Z6283,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3524,Z6603,(R u1 Z213 1)⟩,⟨(R u24 Z1185 24),(R Z4400 u90 90),Z7614,(R u24 Z1185 24)⟩,⟨Z2064,Z5172,Z2064,Z2064⟩,⟨Z2693,(R Z5753 u102 102),Z2693,Z2693⟩⟩,⟨⟨(R u76 Z486 76),Z3704,(R Z6941 u108 108),(R u76 Z486 76)⟩,⟨Z1396,Z4660,Z7779,Z1396⟩,⟨(R Z2188 u108 108),Z5271,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u113 Z2943 113),Z5828,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z727 15),Z3880,(R Z7133 u34 34),(R u15 Z727 15)⟩,⟨(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96),(R Z4800 u72 72),(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96)⟩,⟨Z2355,Z5351,Z2355,Z2355⟩,⟨Z3101,Z6127,Z3101,Z3101⟩⟩,⟨⟨(R u24 Z983 24),(R Z4199 u90 90),Z7257,(R u24 Z983 24)⟩,⟨Z1894,(R Z4898 u72 72),Z1894,Z1894⟩,⟨(R u113 Z2526 113),(R Z5519 u90 90),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3257 127),(R Z6411 u34 34),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u127 (R u96 Z3300 96) 127),Z6491,(R u65 Z26 65)⟩,⟨Z1051,Z4256,Z7340,Z1051⟩,⟨Z1990,Z5075,Z1990,Z1990⟩,⟨(R u113 Z2569 113),(R Z5559 u90 90),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨Z272,Z3587,(R Z6656 u108 108),Z272⟩,⟨(R Z1285 u90 90),(R Z4480 u102 102),Z7672,(R Z1285 u90 90)⟩,⟨Z2109,Z5202,Z2109,Z2109⟩,⟨(R u118 Z2788 118),Z5777,(R u118 Z2788 118),(R u118 Z2788 118)⟩⟩,⟨⟨(R u76 (R u68 Z599 68) 76),Z3745,(R Z7004 u108 108),(R u76 (R u68 Z599 68) 76)⟩,⟨Z1471,Z4724,Z1471,Z1471⟩,⟨Z2244,Z5294,Z2244,Z2244⟩,⟨Z2988,Z5857,Z2988,Z2988⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4004 u72 72),Z7180,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1774,(R Z4828 u72 72),Z1774,Z1774⟩,⟨Z2380,Z5391,Z2380,Z2380⟩,⟨(R u127 Z3153 127),Z6184,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3393,(R Z6541 u34 34),(R u65 Z66 65)⟩,⟨(R u24 Z1087 24),Z4306,(R Z7389 u108 108),(R u24 Z1087 24)⟩,⟨Z2028,(R (R Z5106 u90 90) u102 102),Z2028,Z2028⟩,⟨(R u113 Z2624 113),(R Z5582 u90 90),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3654,Z6700,(R u79 Z344 79)⟩,⟨Z1302,Z4574,Z7731,Z1302⟩,⟨Z2137,Z5220,Z2137,Z2137⟩,⟨(R u127 Z2834 127),(R Z5794 u102 102),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z669,Z3794,(R Z7043 u34 34),Z669⟩,⟨Z1507,(R (R Z4770 u72 72) u90 90),Z1507,Z1507⟩,⟨Z2300,Z5310,Z2300,Z2300⟩,⟨Z3018,Z6040,Z3018,Z3018⟩⟩,⟨⟨Z913,(R Z4044 u72 72),Z7218,Z913⟩,⟨Z1815,(R Z4867 u72 72),Z1815,Z1815⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5414,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u118 Z3208 118),Z6244,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3467,Z6575,(R u65 Z127 65)⟩,⟨(R u24 Z1133 24),Z4356,Z7581,(R u24 Z1133 24)⟩,⟨Z2044,Z5156,Z2044,Z2044⟩,⟨Z2670,(R Z5663 u102 102),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z450 65),Z3686,Z6914,(R u65 Z450 65)⟩,⟨Z1367,Z4624,(R Z7751 u34 34),Z1367⟩,⟨Z2170,Z5243,Z2170,Z2170⟩,⟨Z2891,(R Z5812 u102 102),Z2891,Z2891⟩⟩,⟨⟨Z705,Z3861,Z7104,Z705⟩,⟨(R u96 Z1541 96),(R Z4787 u72 72),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2342,(R Z5330 u90 90),Z2342,Z2342⟩,⟨Z3083,(R Z6083 u108 108),Z3083,Z3083⟩⟩,⟨⟨Z964,Z4172,Z7242,Z964⟩,⟨(R u68 Z1857 68),(R Z4883 u72 72),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R (R Z2502 u80 80) u108 108),(R Z5476 u102 102),(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨(R u63 Z3238 63),(R Z6311 u34 34),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3547,(R Z6612 u108 108),(R u65 Z227 65)⟩,⟨(R u24 Z1192 24),(R Z4412 u90 90),(R Z7626 u108 108),(R u24 Z1192 24)⟩,⟨(R (R Z2079 u72 72) u102 102),Z5176,(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨Z2697,(R Z5757 u102 102),Z2697,Z2697⟩⟩,⟨⟨(R u76 Z498 76),Z3713,Z6967,(R u76 Z498 76)⟩,⟨(R Z1418 u12 12),Z4676,Z7804,(R Z1418 u12 12)⟩,⟨Z2193,Z5276,Z2193,Z2193⟩,⟨(R u113 Z2953 113),Z5834,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z731 15),Z3885,Z7144,(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z4805 u72 72),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2359,Z5360,Z2359,Z2359⟩,⟨Z3112,Z6135,Z3112,Z3112⟩⟩,⟨⟨(R u68 Z999 68),(R Z4218 u102 102),Z7269,(R u68 Z999 68)⟩,⟨Z1912,(R Z4902 u72 72),Z1912,Z1912⟩,⟨(R u113 Z2530 113),(R (R Z5542 u90 90) u102 102),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3264,Z6420,Z3264,Z3264⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u63 Z3270 63),Z6436,(R u1 Z9 1)⟩,⟨(R u68 Z1010 68),Z4232,Z7280,(R u68 Z1010 68)⟩,⟨(R Z1920 u102 102),Z5061,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2535 113),(R Z5547 u90 90),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3561,Z6631,(R u65 Z239 65)⟩,⟨(R (R u24 Z1203 24) u32 32),Z4432,Z7642,(R (R u24 Z1203 24) u32 32)⟩,⟨Z2084,Z5186,Z2084,Z2084⟩,⟨(R u118 (R u113 Z2727 113) 118),Z5763,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3725,(R Z6992 u34 34),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u76 Z1428 76),Z4692,(R Z7824 u108 108),(R u76 Z1428 76)⟩,⟨Z2212,(R Z5281 u102 102),Z2212,Z2212⟩,⟨Z2965,Z5841,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z748 79),(R Z3982 u72 72),(R Z7163 u108 108),(R u79 Z748 79)⟩,⟨Z1753,(R Z4810 u72 72),Z1753,Z1753⟩,⟨Z2364,Z5378,Z2364,Z2364⟩,⟨(R Z3121 u108 108),Z6147,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3325,Z6504,(R u65 Z31 65)⟩,⟨Z1071,Z4276,(R Z7354 u34 34),Z1071⟩,⟨Z2007,Z5082,Z2007,Z2007⟩,⟨(R u118 (R u113 Z2574 113) 118),(R Z5564 u90 90),(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3596,Z6671,(R (R Z297 u72 72) u102 102)⟩,⟨Z1291,Z4500,Z7686,Z1291⟩,⟨Z2116,Z5207,Z2116,Z2116⟩,⟨(R u118 (R Z2800 u102 102) 118),Z5783,(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩⟩,⟨⟨(R u15 Z622 15),Z3760,Z7016,(R u15 Z622 15)⟩,⟨Z1482,(R Z4751 u72 72),Z1482,Z1482⟩,⟨Z2253,Z5299,Z2253,Z2253⟩,⟨Z2997,Z5863,Z2997,Z2997⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4018 u72 72),Z7185,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1789,(R (R Z4840 u72 72) u102 102),Z1789,Z1789⟩,⟨Z2390,Z5400,Z2390,Z2390⟩,⟨(R u127 Z3165 127),Z6200,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3418,(R (R Z6549 u34 34) u108 108),(R u65 Z71 65)⟩,⟨(R u118 Z1109 118),Z4318,(R Z7446 u34 34),(R u118 Z1109 118)⟩,⟨Z2033,(R Z5118 u102 102),Z2033,Z2033⟩,⟨(R u113 Z2636 113),(R Z5608 u102 102),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z406,Z3665,(R Z6891 u34 34),Z406⟩,⟨Z1307,(R Z4592 u102 102),(R Z7738 u34 34),Z1307⟩,⟨Z2146,(R (R Z5226 u90 90) u102 102),Z2146,Z2146⟩,⟨(R u127 Z2847 127),(R Z5800 u102 102),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z689,Z3829,Z7052,Z689⟩,⟨Z1518,(R Z4776 u72 72),Z1518,Z1518⟩,⟨Z2317,Z5315,Z2317,Z2317⟩,⟨(R u127 Z3049 127),(R Z6063 u34 34),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z925,Z4130,Z7224,Z925⟩,⟨Z1826,(R (R Z4872 u72 72) u102 102),Z1826,Z1826⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5424 u90 90),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u118 Z3217 118),Z6260,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z176 68) 76),Z3495,(R Z6584 u108 108),(R u76 (R u68 Z176 68) 76)⟩,⟨Z1174,Z4368,(R Z7590 u34 34),Z1174⟩,⟨Z2049,(R Z5161 u102 102),Z2049,Z2049⟩,⟨Z2679,Z5671,Z2679,Z2679⟩⟩,⟨⟨Z476,Z3692,Z6925,Z476⟩,⟨Z1376,Z4638,(R (R Z7759 u34 34) u108 108),Z1376⟩,⟨Z2181,(R Z5249 u102 102),Z2181,Z2181⟩,⟨Z2912,Z5817,Z2912,Z2912⟩⟩,⟨⟨Z717,Z3873,(R Z7123 u108 108),Z717⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z4793 u72 72),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2348,(R Z5337 u90 90),Z2348,Z2348⟩,⟨Z3092,Z6099,Z3092,Z3092⟩⟩,⟨⟨Z970,Z4184,(R Z7248 u34 34),Z970⟩,⟨Z1874,(R Z4889 u72 72),Z1874,Z1874⟩,⟨(R u49 Z2510 49),Z5496,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3248 127),Z6327,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3293 127),(R Z6455 u34 34),(R u65 Z19 65)⟩,⟨(R Z1018 u88 88),Z4242,Z7287,(R Z1018 u88 88)⟩,⟨Z1928,Z5068,Z1928,Z1928⟩,⟨(R u113 Z2539 113),(R (R Z5551 u90 90) u102 102),(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨Z260,Z3569,Z6639,Z260⟩,⟨Z1236,Z4456,(R (R Z7647 u34 34) u108 108),Z1236⟩,⟨Z2090,(R Z5194 u90 90),Z2090,Z2090⟩,⟨(R u113 Z2738 113),Z5768,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z550 79),Z3732,(R (R Z6996 u34 34) u108 108),(R u79 Z550 79)⟩,⟨(R u96 (R u76 Z1439 76) 96),Z4704,Z7831,(R u96 (R u76 Z1439 76) 96)⟩,⟨Z2231,Z5285,Z2231,Z2231⟩,⟨Z2978,Z5848,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z755 79),(R Z3990 u72 72),Z7171,(R u79 Z755 79)⟩,⟨Z1762,(R (R (R Z4817 u72 72) u90 90) u102 102),Z1762,Z1762⟩,⟨Z2368,(R Z5382 u102 102),Z2368,Z2368⟩,⟨(R u63 Z3125 63),Z6155,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3345,Z6520,(R u1 Z40 1)⟩,⟨Z1076,Z4292,(R Z7359 u34 34),Z1076⟩,⟨Z2015,Z5086,Z2015,Z2015⟩,⟨Z2594,(R Z5572 u90 90),Z2594,Z2594⟩⟩,⟨⟨(R u15 Z305 15),Z3642,(R Z6677 u108 108),(R u15 Z305 15)⟩,⟨Z1295,(R Z4554 u102 102),(R (R Z7692 u34 34) u108 108),Z1295⟩,⟨Z2128,Z5212,Z2128,Z2128⟩,⟨(R u118 (R Z2804 u102 102) 118),Z5787,(R u118 (R Z2804 u102 102) 118),(R u118 (R Z2804 u102 102) 118)⟩⟩,⟨⟨(R u79 Z647 79),Z3764,Z7021,(R u79 Z647 79)⟩,⟨(R Z1495 u95 95),(R (R Z4759 u72 72) u102 102),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2263,Z5303,Z2263,Z2263⟩,⟨Z3008,Z5869,Z3008,Z3008⟩⟩,⟨⟨Z886,(R Z4030 u72 72),(R Z7192 u34 34),Z886⟩,⟨Z1798,(R Z4860 u72 72),Z1798,Z1798⟩,⟨Z2397,Z5405,Z2397,Z2397⟩,⟨Z3196,Z6211,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3455,(R Z6556 u34 34),(R u1 Z104 1)⟩,⟨Z1119,Z4340,(R Z7482 u108 108),Z1119⟩,⟨Z2037,Z5149,Z2037,Z2037⟩,⟨Z2661,Z5616,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z434 65),Z3672,Z6902,(R u65 Z434 65)⟩,⟨Z1314,(R Z4606 u102 102),(R (R Z7743 u34 34) u108 108),Z1314⟩,⟨Z2155,(R Z5230 u90 90),Z2155,Z2155⟩,⟨Z2855,(R Z5805 u102 102),Z2855,Z2855⟩⟩,⟨⟨Z693,Z3847,Z7095,Z693⟩,⟨(R u96 Z1528 96),(R Z4780 u72 72),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2327,Z5320,Z2327,Z2327⟩,⟨(R u127 Z3057 127),Z6068,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z948,Z4144,Z7234,Z948⟩,⟨(R (R Z1844 u4 4) u34 34),(R Z4876 u72 72),(R (R Z1844 u4 4) u34 34),(R (R Z1844 u4 4) u34 34)⟩,⟨Z2467,Z5440,Z2467,Z2467⟩,⟨Z3222,Z6272,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),Z3505,Z6592,(R (R u68 Z190 68) u72 72)⟩,⟨(R (R Z1180 u88 88) u95 95),(R (R Z4388 u90 90) u102 102),Z7601,(R (R Z1180 u88 88) u95 95)⟩,⟨Z2055,Z5166,Z2055,Z2055⟩,⟨Z2690,(R Z5678 u102 102),Z2690,Z2690⟩⟩,⟨⟨(R Z483 u12 12),Z3699,Z6935,(R Z483 u12 12)⟩,⟨(R Z1392 u95 95),Z4652,(R Z7765 u34 34),(R Z1392 u95 95)⟩,⟨(R Z2185 u108 108),Z5257,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u49 Z2929 49),Z5824,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z721 u80 80),Z3877,(R Z7130 u34 34),(R Z721 u80 80)⟩,⟨(R u96 (R (R Z1654 u88 88) u95 95) 96),(R Z4797 u72 72),(R u96 (R (R Z1654 u88 88) u95 95) 96),(R u96 (R (R Z1654 u88 88) u95 95) 96)⟩,⟨Z2352,(R Z5343 u102 102),Z2352,Z2352⟩,⟨Z3096,Z6112,Z3096,Z3096⟩⟩,⟨⟨(R u24 Z975 24),Z4194,(R (R Z7252 u34 34) u108 108),(R u24 Z975 24)⟩,⟨Z1891,(R Z4893 u72 72),Z1891,Z1891⟩,⟨(R u49 Z2518 49),Z5506,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3253 127),Z6404,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 (R u96 Z3297 96) 127),Z6472,(R u65 Z23 65)⟩,⟨Z1032,Z4250,Z7329,Z1032⟩,⟨(R (R Z1950 u34 34) u54 54),Z5072,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨(R u49 Z2545 49),(R (R Z5556 u90 90) u102 102),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z267,Z3579,Z6651,Z267⟩,⟨Z1280,Z4464,(R Z7668 u108 108),Z1280⟩,⟨Z2105,(R Z5199 u102 102),Z2105,Z2105⟩,⟨(R u113 Z2745 113),Z5773,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z557 79),Z3739,Z7001,(R u79 Z557 79)⟩,⟨Z1468,Z4716,(R Z7843 u108 108),Z1468⟩,⟨(R Z2240 u108 108),Z5291,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2984,Z5854,Z2984,Z2984⟩⟩,⟨⟨(R u15 Z767 15),(R Z3998 u72 72),Z7177,(R u15 Z767 15)⟩,⟨Z1771,(R (R Z4822 u72 72) u90 90),Z1771,Z1771⟩,⟨Z2375,(R Z5387 u102 102),Z2375,Z2375⟩,⟨(R u63 Z3140 63),Z6167,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3378,(R Z6536 u34 34),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1081,Z4300,Z7379,Z1081⟩,⟨Z2024,Z5095,Z2024,Z2024⟩,⟨(R u113 Z2621 113),(R Z5577 u90 90),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3649,(R Z6688 u108 108),(R u79 Z340 79)⟩,⟨Z1299,Z4564,(R Z7723 u108 108),Z1299⟩,⟨Z2134,Z5216,Z2134,Z2134⟩,⟨(R u63 Z2814 63),(R Z5791 u102 102),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z658 79),Z3773,Z7038,(R u79 Z658 79)⟩,⟨Z1500,(R Z4766 u72 72),Z1500,Z1500⟩,⟨(R Z2267 u12 12),Z5307,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R Z3015 u90 90),Z5918,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z903,(R Z4038 u72 72),Z7215,Z903⟩,⟨Z1812,(R Z4864 u72 72),Z1812,Z1812⟩,⟨Z2401,Z5411,Z2401,Z2401⟩,⟨(R Z3201 u54 54),Z6224,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3462,(R Z6568 u34 34),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1123 u88 88),Z4350,Z7571,(R Z1123 u88 88)⟩,⟨Z2041,Z5153,Z2041,Z2041⟩,⟨Z2667,(R Z5624 u102 102),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z446 65),Z3682,Z6910,(R u65 Z446 65)⟩,⟨Z1363,(R Z4616 u102 102),(R Z7748 u34 34),Z1363⟩,⟨Z2167,(R Z5234 u90 90),Z2167,Z2167⟩,⟨(R Z2880 u54 54),(R Z5809 u102 102),(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨Z697,Z3858,Z7100,Z697⟩,⟨Z1535,(R Z4784 u72 72),Z1535,Z1535⟩,⟨Z2331,Z5324,Z2331,Z2331⟩,⟨Z3068,Z6076,Z3068,Z3068⟩⟩,⟨⟨Z952,Z4160,Z7239,Z952⟩,⟨(R u68 Z1851 68),(R Z4880 u72 72),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2478,Z5469,Z2478,Z2478⟩,⟨(R u63 Z3233 63),Z6284,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3525,Z6604,(R u65 Z221 65)⟩,⟨(R u24 Z1186 24),(R Z4404 u90 90),Z7617,(R u24 Z1186 24)⟩,⟨Z2073,Z5173,Z2073,Z2073⟩,⟨Z2694,(R Z5754 u102 102),Z2694,Z2694⟩⟩,⟨⟨(R u76 Z489 76),Z3706,Z6943,(R u76 Z489 76)⟩,⟨Z1398,Z4664,(R Z7782 u108 108),Z1398⟩,⟨Z2189,Z5273,Z2189,Z2189⟩,⟨(R u113 Z2946 113),Z5830,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z728 15),Z3881,(R Z7134 u34 34),(R u15 Z728 15)⟩,⟨Z1659,(R Z4801 u72 72),Z1659,Z1659⟩,⟨Z2356,Z5353,Z2356,Z2356⟩,⟨Z3106,Z6128,Z3106,Z3106⟩⟩,⟨⟨Z985,Z4204,Z7262,Z985⟩,⟨Z1896,(R Z4899 u72 72),Z1896,Z1896⟩,⟨(R u113 Z2527 113),(R Z5522 u90 90),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3258 127),(R Z6412 u34 34),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3317,Z6492,(R u65 Z27 65)⟩,⟨Z1052,(R Z4260 u90 90),Z7349,Z1052⟩,⟨Z2001,Z5076,Z2001,Z2001⟩,⟨(R u113 Z2570 113),(R Z5560 u90 90),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨Z290,Z3589,Z6659,Z290⟩,⟨(R Z1286 u90 90),Z4484,Z7674,(R Z1286 u90 90)⟩,⟨Z2110,Z5203,Z2110,Z2110⟩,⟨(R u118 Z2790 118),Z5779,(R u118 Z2790 118),(R u118 Z2790 118)⟩⟩,⟨⟨(R u76 (R u68 Z605 68) 76),Z3746,Z7010,(R u76 (R u68 Z605 68) 76)⟩,⟨Z1478,Z4726,Z1478,Z1478⟩,⟨Z2245,Z5295,Z2245,Z2245⟩,⟨Z2989,Z5858,Z2989,Z2989⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4010 u72 72),Z7181,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1775,(R (R Z4829 u72 72) u102 102),Z1775,Z1775⟩,⟨Z2381,Z5392,Z2381,Z2381⟩,⟨(R u127 Z3154 127),Z6188,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3395,(R Z6543 u34 34),(R u65 Z67 65)⟩,⟨(R u24 Z1088 24),Z4308,(R Z7391 u108 108),(R u24 Z1088 24)⟩,⟨Z2029,(R Z5108 u90 90),Z2029,Z2029⟩,⟨(R u113 Z2632 113),(R Z5584 u90 90),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3656,Z6707,(R u79 Z346 79)⟩,⟨Z1303,Z4576,(R Z7733 u34 34),Z1303⟩,⟨Z2139,Z5221,Z2139,Z2139⟩,⟨(R u127 Z2837 127),(R Z5795 u102 102),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z671,Z3797,Z7044,Z671⟩,⟨Z1508,(R Z4771 u72 72),Z1508,Z1508⟩,⟨Z2301,Z5311,Z2301,Z2301⟩,⟨(R u63 Z3024 63),Z6043,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z914 u90 90),(R Z4046 u72 72),Z7220,(R Z914 u90 90)⟩,⟨Z1817,(R (R Z4868 u72 72) u102 102),Z1817,Z1817⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5415,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u118 Z3211 118),Z6248,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3488,Z6576,(R u65 Z128 65)⟩,⟨Z1155,Z4358,(R Z7583 u108 108),Z1155⟩,⟨Z2045,(R Z5157 u102 102),Z2045,Z2045⟩,⟨Z2671,Z5665,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z452 65),Z3688,Z6916,(R u65 Z452 65)⟩,⟨Z1369,Z4628,(R Z7753 u34 34),Z1369⟩,⟨Z2171,Z5244,Z2171,Z2171⟩,⟨(R u118 Z2896 118),(R Z5813 u102 102),(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨Z707,Z3862,Z7106,Z707⟩,⟨(R u96 Z1542 96),(R Z4789 u72 72),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨Z2343,(R (R Z5331 u90 90) u102 102),Z2343,Z2343⟩,⟨Z3085,(R Z6084 u108 108),Z3085,Z3085⟩⟩,⟨⟨Z965,Z4174,(R Z7243 u108 108),Z965⟩,⟨(R u68 Z1860 68),(R Z4885 u72 72),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R (R Z2503 u80 80) u108 108),(R Z5477 u102 102),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨(R u63 Z3239 63),(R Z6312 u34 34),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3551,Z6616,(R u65 Z232 65)⟩,⟨(R u24 Z1194 24),(R Z4414 u90 90),Z7629,(R u24 Z1194 24)⟩,⟨(R (R Z2080 u72 72) u102 102),Z5177,(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨Z2698,(R Z5758 u102 102),Z2698,Z2698⟩⟩,⟨⟨(R u76 Z500 76),Z3716,Z6970,(R u76 Z500 76)⟩,⟨(R (R Z1420 u12 12) u32 32),Z4678,(R Z7809 u108 108),(R (R Z1420 u12 12) u32 32)⟩,⟨Z2197,(R Z5277 u102 102),Z2197,Z2197⟩,⟨(R u113 Z2955 113),Z5835,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z732 15),Z3886,Z7151,(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z4806 u72 72),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2360,(R Z5373 u102 102),Z2360,Z2360⟩,⟨Z3115,Z6136,Z3115,Z3115⟩⟩,⟨⟨Z1000,(R Z4220 u102 102),(R Z7273 u108 108),Z1000⟩,⟨Z1913,Z5057,Z1913,Z1913⟩,⟨(R u113 Z2531 113),(R Z5543 u90 90),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3265 63),Z6424,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35233 ok35233)
