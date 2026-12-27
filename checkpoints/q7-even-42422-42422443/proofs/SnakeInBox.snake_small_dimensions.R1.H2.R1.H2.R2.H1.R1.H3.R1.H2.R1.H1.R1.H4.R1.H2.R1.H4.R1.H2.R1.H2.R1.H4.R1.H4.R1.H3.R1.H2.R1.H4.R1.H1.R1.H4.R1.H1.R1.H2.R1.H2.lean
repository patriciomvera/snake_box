import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s24615 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3383707) (lf 57349) (lf 57349)) (node (lf 352291) (lf 95667980976156) (lf 352291) (lf 352291)) (node (lf 14832672917) (lf 882782499154460684) (lf 14832672917) (lf 14832672917)) (node (lf 8389615675) (lf 8117333081340843999244) (lf 8389615675) (lf 8389615675))) (node (node (lf 13624270987) (lf 1080963977066709046) (lf 13624270987) (lf 13624270987)) (node (lf 16308953267) (lf 13422362668) (lf 16308953267) (lf 16308953267)) (node (lf 139103322218653) (lf 129755190755366) (lf 139103322218653) (lf 139103322218653)) (node (lf 1958079) (lf 1098959680724205588) (lf 1958079) (lf 1958079))) (node (node (lf 10537345173) (lf 7600743184681767469072) (lf 10537345173) (lf 10537345173)) (node (lf 16980123837) (lf 9298059835337991585850) (lf 16980123837) (lf 16980123837)) (node (lf 16712081639) (lf 1098993765584724050) (lf 16712081639) (lf 16712081639)) (node (lf 3195173) (lf 1062957271447273510) (lf 3195173) (lf 3195173))) (node (node (lf 85837127663781805736280076) (lf 837753097467297816) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 5973286981) (lf 131956428636256) (lf 5973286981) (lf 5973286981)) (node (lf 7852679251) (lf 1062947375842476040) (lf 7852679251) (lf 7852679251)) (node (lf 3162451) (lf 9003074065242245660740) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1204363) (lf 1134996725959720976) (lf 1204363) (lf 1204363)) (node (lf 58827026571307) (lf 9298023790048298139676) (lf 58827026571307) (lf 58827026571307)) (node (lf 118211661586583) (lf 882786897200971796) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329366077) (lf 7305793435686459179020) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85771370446980) (lf 13422362659) (lf 85771370446980) (lf 85771370446980)) (node (lf 16376103060) (lf 1008926169741606956) (lf 16376103060) (lf 16376103060)) (node (lf 140752589668572) (lf 122608834625592) (lf 140752589668572) (lf 140752589668572)) (node (lf 17249050817) (lf 990885382684229668) (lf 17249050817) (lf 17249050817))) (node (node (lf 14429642899) (lf 1080943082922672144) (lf 14429642899) (lf 14429642899)) (node (lf 11806492703664705568800) (lf 113262583201856) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7315742795) (lf 765688905285599240) (lf 7315742795) (lf 7315742795)) (node (lf 3440943) (lf 882798991359115306) (lf 3440943) (lf 3440943))) (node (node (lf 8117414157133615939724) (lf 100065759117336) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 981897982089117834) (lf 9298167939321234718810) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 68727597867123) (lf 990895278289027080) (lf 68727597867123) (lf 68727597867123)) (lf 3539291))) (node (node (node (lf 4630814725) (lf 1134996726496591896) (lf 4630814725) (lf 4630814725)) (node (lf 33538124898317) (lf 8265105201110486532124) (lf 33538124898317) (lf 33538124898317)) (node (lf 66526963769369) (lf 14965735460) (lf 66526963769369) (lf 66526963769369)) (node (lf 139104664527037) (lf 81369766330388) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 13892968591) (lf 16644333688) (lf 13892968591) (lf 13892968591)) (node (lf 33539064487979) (lf 131953073193006) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876131) (lf 990896933999181884) (lf 1876131) (lf 1876131)) (node (lf 3326211) (lf 909830483788398628) (lf 3326211) (lf 3326211))) (node (node (lf 87971199107220) (lf 9298023783451228373008) (lf 87971199107220) (lf 87971199107220)) (node (lf 11953940559313576148996) (lf 113263120072776) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 110016824881924623630630956) (lf 81369766199304) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3522875) (lf 882808885621522488) (lf 3522875) (lf 3522875))) (node (node (lf 1269903) (lf 109961363914776) (lf 1269903) (lf 1269903)) (node (lf 8781650092016033906830) (lf 12818251784) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007269) (lf 134148203937800) (lf 2007269) (lf 2007269)) (lf 3244397))) (node (node (node (lf 79791760533807327459983364) (lf 1135014318951071772) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 131403384971407) (lf 1116992771199516716) (lf 131403384971407) (lf 131403384971407)) (node (lf 9224371956382669815962) (lf 129749620613156) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 974943) (lf 945837291111645204) (lf 974943) (lf 974943))) (node (node (lf 14161191059) (lf 1135026965952036954) (lf 14161191059) (lf 14161191059)) (node (lf 35738222026781) (lf 131953610063926) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852564517) (lf 1098986074036666436) (lf 7852564517) (lf 7852564517)) (node (lf 3178773) (lf 1062970465587003428) (lf 3178773) (lf 3178773))) (node (node (lf 12550627475) (lf 9150593946049359642640) (lf 12550627475) (lf 12550627475)) (node (lf 113812943986823) (lf 9298276015816687157320) (lf 113812943986823) (lf 113812943986823)) (node (lf 16175194319) (lf 134148203528200) (lf 16175194319) (lf 16175194319)) (node (lf 3211591) (lf 1062964968028782648) (lf 3211591) (lf 3211591))) (node (node (lf 6509830169) (lf 8855364980474223640600) (lf 6509830169) (lf 6509830169)) (node (lf 12470512451469747699730) (lf 129755190755336) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577650871) (lf 76971719819276) (lf 16577650871) (lf 16577650871)) (lf 3408249)))) (node (node (node (node (lf 548871) (lf 3506559) (lf 548871) (lf 548871)) (node (lf 1315075282931302404) (lf 7084387479601361141788) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 120960373522580) (lf 105012756414476) (lf 120960373522580) (lf 120960373522580)) (node (lf 16980599003) (lf 7231925394598193938444) (lf 16980599003) (lf 16980599003))) (node (node (lf 7453250302387237781643) (lf 864793393975787578) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133603213631667) (lf 1135017065582231596) (lf 133603213631667) (lf 133603213631667)) (node (lf 794719) (lf 882810541734133802) (lf 794719) (lf 794719)) (node (lf 8658067569) (lf 3758407716) (lf 8658067569) (lf 8658067569))) (node (node (lf 1220741) (lf 9150269686876188377104) (lf 1220741) (lf 1220741)) (node (lf 516155) (lf 138550948364346) (lf 516155) (lf 516155)) (node (lf 1892553) (lf 129749620613208) (lf 1892553) (lf 1892553)) (node (lf 3326245) (lf 6936777505910978658346) (lf 3326245) (lf 3326245))) (node (node (lf 121506572230797) (lf 963853888912719896) (lf 121506572230797) (lf 121506572230797)) (node (lf 13490512069) (lf 138554572243056) (lf 13490512069) (lf 13490512069)) (node (lf 7718199347) (lf 108856349229064) (lf 7718199347) (lf 7718199347)) (node (lf 3293523) (lf 1099008059235991640) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1597587) (lf 864780748853870616) (lf 1597587) (lf 1597587)) (node (lf 102816082649227) (lf 8265042150715703230492) (lf 102816082649227) (lf 102816082649227)) (node (lf 999917328870719638) (lf 105013293285396) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 114852675792889672658288700) (lf 891789697939456012) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5301739535) (lf 1008916278633300040) (lf 5301739535) (lf 5301739535)) (node (lf 93696104730989123407757334) (lf 1117024657037197356) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 140752589668512) (lf 6376063032) (lf 140752589668512) (lf 140752589668512)) (node (lf 17248952545) (lf 909824986230177828) (lf 17248952545) (lf 17248952545))) (node (node (lf 7896026202252887867526) (lf 7084369458605781860368) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1153027620231151776) (lf 131954281152576) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16846266603) (lf 76971719622664) (lf 16846266603) (lf 16846266603)) (node (lf 3162419) (lf 1062942977796276266) (lf 3162419) (lf 3162419))) (node (node (lf 270351) (lf 7084387477402337886232) (lf 270351) (lf 270351)) (node (lf 1695823) (lf 9298276037806919712880) (lf 1695823) (lf 1695823)) (node (lf 1675407238955417700) (lf 909834881834975240) (lf 1675407238955417700) (lf 1675407238955417700)) (lf 3277149))) (node (node (node (lf 107762072780933) (lf 837759151358033948) (lf 107762072780933) (lf 107762072780933)) (node (lf 59927477723173) (lf 9298167905236374257692) (lf 59927477723173) (lf 59927477723173)) (node (lf 51133398278219) (lf 122608700391460) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445872513900345131196) (lf 846758097832951828) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 9731956877) (lf 1008919577168183374) (lf 9731956877) (lf 9731956877)) (node (lf 103916399648939) (lf 7379562420672666271798) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892515) (lf 909834883244310596) (lf 1892515) (lf 1892515)) (node (lf 3178761) (lf 1062952873400696868) (lf 3178761) (lf 3178761))) (node (node (lf 10738671766) (lf 9150485859658302554128) (lf 10738671766) (lf 10738671766)) (node (lf 15369543813) (lf 131954818023496) (lf 15369543813) (lf 15369543813)) (node (lf 1135039063399416036) (lf 2550431752) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3440961) (lf 990895278289027128) (lf 3440961) (lf 3440961))) (node (node (lf 1564823) (lf 8265042148516679974936) (lf 1564823) (lf 1564823)) (node (lf 7584096335) (lf 107758515421192) (lf 7584096335) (lf 7584096335)) (node (lf 8121147447) (lf 6272559594774731063308) (lf 8121147447) (lf 8121147447)) (lf 3408241))) (node (node (node (lf 9740205143287027277828) (lf 548908) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1974447) (lf 12482723884) (lf 1974447) (lf 1974447)) (node (lf 68725718605853) (lf 105014769303590) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105591) (lf 1098959680723943444) (lf 2105591) (lf 2105591))) (node (node (lf 14161240211) (lf 1135030262339436640) (lf 14161240211) (lf 14161240211)) (node (lf 68723570860061) (lf 8265123229802647207990) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876165) (lf 122608834773062) (lf 1876165) (lf 1876165)) (node (lf 3326229) (lf 846770192460890150) (lf 3326229) (lf 3326229))) (node (node (lf 14698373275) (lf 702645107706527768) (lf 14698373275) (lf 14698373275)) (node (lf 8486466157489772093634) (lf 131955220676686) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040911055) (lf 882798990016725000) (lf 16040911055) (lf 16040911055)) (node (lf 3342663) (lf 1062970465587003448) (lf 3342663) (lf 3342663))) (node (node (lf 10805813401) (lf 8265123213309972791320) (lf 10805813401) (lf 10805813401)) (node (lf 16309215443) (lf 134148203995144) (lf 16309215443) (lf 16309215443)) (node (lf 66528305946681) (lf 765688905285812236) (lf 66528305946681) (lf 66528305946681)) (lf 3506553)))) (node (node (node (node (lf 1138821) (lf 864780748316999696) (lf 1138821) (lf 1138821)) (node (lf 10773348923200854310916) (lf 8855274910680699322396) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1761367) (lf 1098983321835044876) (lf 1761367) (lf 1761367)) (node (lf 16846250203) (lf 882782497342423052) (lf 16846250203) (lf 16846250203))) (node (node (lf 9887652990688889487364) (lf 1135009371618508858) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16443220147) (lf 15033172012) (lf 16443220147) (lf 16443220147)) (node (lf 1843423) (lf 122607492333618) (lf 1843423) (lf 1843423)) (node (lf 8658034785) (lf 129749620146212) (lf 8658034785) (lf 8658034785))) (node (node (lf 5838675991) (lf 783705503087034384) (lf 5838675991) (lf 5838675991)) (node (lf 1564859) (lf 9298276008120105762874) (lf 1564859) (lf 1564859)) (node (lf 2040037) (lf 1062970465587028060) (lf 2040037) (lf 2040037)) (node (lf 3162411) (lf 891806189405798442) (lf 3162411) (lf 3162411))) (node (node (lf 121506840682637) (lf 1116976278525018136) (lf 121506840682637) (lf 121506840682637)) (node (lf 12175256455500754599946) (lf 9150593980134220103758) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16443662515) (lf 120952453529608) (lf 16443662515) (lf 16443662515)) (lf 3490135))) (node (node (node (lf 1409359877) (lf 13087473688) (lf 1409359877) (lf 1409359877)) (node (lf 837765199679471754) (lf 117658213859356) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 53332287348809) (lf 1062972117538930708) (lf 53332287348809) (lf 53332287348809)) (node (lf 139105067245789) (lf 1062926485121859596) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 9731956875) (lf 14362632278) (lf 9731956875) (lf 9731956875)) (node (lf 135252682399894) (lf 8043600166933097791534) (lf 135252682399894) (lf 135252682399894)) (node (lf 876647) (lf 134153237332024) (lf 876647) (lf 876647)) (node (lf 3162371) (lf 108856349229092) (lf 3162371) (lf 3162371))) (node (node (lf 31337759301641) (lf 7084387473004291375120) (lf 31337759301641) (lf 31337759301641)) (node (lf 680003) (lf 8855365002464456196160) (lf 680003) (lf 680003)) (node (lf 16040943787) (lf 81366276538376) (lf 16040943787) (lf 16040943787)) (node (lf 3424567) (lf 1098976173398360114) (lf 3424567) (lf 3424567))) (node (node (lf 778255) (lf 7379562404179991855128) (lf 778255) (lf 778255)) (node (lf 61028197556239) (lf 81368088477704) (lf 61028197556239) (lf 61028197556239)) (node (lf 16980549875) (lf 909835981346619400) (lf 16980549875) (lf 16980549875)) (lf 3490145))) (node (node (node (lf 2617368583) (lf 963877533110681628) (lf 2617368583) (lf 2617368583)) (node (lf 11068532865973856059404) (lf 864786790262095916) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 121510733439179) (lf 115455096930340) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056891) (lf 8707628896098669903892) (lf 1056891) (lf 1056891))) (node (node (lf 3422724115) (lf 1008923977362178134) (lf 3422724115) (lf 3422724115)) (node (lf 138001260109995) (lf 8855301946572114755638) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990851) (lf 107764958036036) (lf 1990851) (lf 1990851)) (node (lf 3293449) (lf 107758045659172) (lf 3293449) (lf 3293449))) (node (node (lf 6107144219) (lf 123154966773776) (lf 6107144219) (lf 6107144219)) (node (lf 56630687948871) (lf 9150512912042392404040) (lf 56630687948871) (lf 56630687948871)) (node (lf 138554371817700) (lf 103358119837704) (lf 138554371817700) (lf 138554371817700)) (node (lf 3547567) (lf 909834881834975288) (lf 3547567) (lf 3547567))) (node (node (lf 8191210140627507527822) (lf 113259898847256) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 6510157841) (lf 111057050353672) (lf 6510157841) (lf 6510157841)) (node (lf 16712130803) (lf 8707529812508821061644) (lf 16712130803) (lf 16712130803)) (lf 3539313))) (node (node (node (lf 5033271307) (lf 11678277678) (lf 5033271307) (lf 5033271307)) (node (lf 1974417) (lf 1135009369000722476) (lf 1974417) (lf 1974417)) (node (lf 12839492374438441861148) (lf 105015977410598) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2056439) (lf 846758099712180244) (lf 2056439) (lf 2056439))) (node (node (lf 15944596496403) (lf 1135043456478969976) (lf 15944596496403) (lf 15944596496403)) (node (lf 68723570745373) (lf 9150666024534118629430) (lf 68723570745373) (lf 68723570745373)) (node (lf 1892455) (lf 1004423676739420234) (lf 1892455) (lf 1892455)) (node (lf 3391773) (lf 107756703383590) (lf 3391773) (lf 3391773))) (node (node (lf 18143888187405) (lf 7379400274593406222360) (lf 18143888187405) (lf 18143888187405)) (node (lf 8486466157489704943750) (lf 123159664394326) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1974385) (lf 990885382684229640) (lf 1974385) (lf 1974385)) (node (lf 3260747) (lf 891816086218522684) (lf 3260747) (lf 3260747))) (node (node (lf 12953329817) (lf 9150666008041444212760) (lf 12953329817) (lf 12953329817)) (node (lf 8929206034056095482002) (lf 105012755988492) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872496543863466033208) (lf 76971719835660) (lf 13872496543863466033208) (lf 13872496543863466033208)) (lf 3375485)))) (node (node (node (node (lf 1138823) (lf 13087408144) (lf 1138823) (lf 1138823)) (node (lf 10847144907794593103878) (lf 105563585773596) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 103366625961301253300994070) (lf 105013292875796) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2072701) (lf 7231970430594467725324) (lf 2072701) (lf 2072701))) (node (node (lf 702640716170477700) (lf 1008911880586788928) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16376103090) (lf 1008919572671741996) (lf 16376103090) (lf 16376103090)) (node (lf 1843297) (lf 1098983324385181746) (lf 1843297) (lf 1843297)) (node (lf 8657838145) (lf 846770192460890148) (lf 8657838145) (lf 8657838145))) (node (node (lf 10268893319) (lf 900799095143497744) (lf 10268893319) (lf 10268893319)) (node (lf 11806208975238779568160) (lf 8265042170506912530496) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1974473) (lf 1099008064269221996) (lf 1974473) (lf 1974473)) (node (lf 3391789) (lf 7231970447087142141994) (lf 3391789) (lf 3391789))) (node (node (lf 121508719730829) (lf 7379481339386699038744) (lf 121508719730829) (lf 121508719730829)) (node (lf 120410416439435) (lf 8265123247394833252438) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846315699) (lf 891816085010481160) (lf 16846315699) (lf 16846315699)) (lf 3342681))) (node (node (node (lf 2483134469) (lf 1008913529116033048) (lf 2483134469) (lf 2483134469)) (node (lf 8633913991695749628042) (lf 136349911810076) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 48934106505241) (lf 105014769303588) (lf 48934106505241) (lf 48934106505241)) (node (lf 141304224719069) (lf 765693303332306964) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 11745222795) (lf 15033720928) (lf 11745222795) (lf 11745222795)) (node (lf 66524816023577) (lf 9150449847353957941294) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892581) (lf 882808887433527356) (lf 1892581) (lf 1892581)) (node (lf 3260675) (lf 129749620293668) (lf 3260675) (lf 3260675))) (node (node (lf 48930482233353) (lf 7600923328666862616592) (lf 48930482233353) (lf 48930482233353)) (node (lf 1728707) (lf 9150593972437638709312) (lf 1728707) (lf 1728707)) (node (lf 9224444023324234301610) (lf 846758097832804360) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359035) (lf 9002920932959310135346) (lf 3359035) (lf 3359035))) (node (node (lf 1319055) (lf 8265006119719660945432) (lf 1319055) (lf 1319055)) (node (lf 1071978770998051014) (lf 6375637000) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16980582645) (lf 111056580591624) (lf 16980582645) (lf 16980582645)) (lf 3260771))) (node (node (node (lf 13355901063) (lf 1008913529384468508) (lf 13355901063) (lf 13355901063)) (node (lf 11142328850567594819598) (lf 864791188308672556) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9224371956933029675210) (lf 120959097602084) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007735) (lf 846758097833099284) (lf 1007735) (lf 1007735))) (node (node (lf 5570453523) (lf 1008926174237950042) (lf 5570453523) (lf 5570453523)) (node (lf 9224227824150619963546) (lf 9150485880549023481910) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852630117) (lf 990899676537126980) (lf 7852630117) (lf 7852630117)) (node (lf 3260685) (lf 1062958370958917668) (lf 3260685) (lf 3260685))) (node (node (lf 10537361555) (lf 9150512881256066826256) (lf 10537361555) (lf 10537361555)) (node (lf 98531217785703672605851654) (lf 8265123239698251857992) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584211023) (lf 5905874952) (lf 7584211023) (lf 7584211023)) (node (lf 3260741) (lf 1098986069003108408) (lf 3260741) (lf 3260741))) (node (node (lf 4362346525) (lf 131951596797976) (lf 4362346525) (lf 4362346525)) (node (lf 1513262256589701136) (lf 12818513928) (lf 1513262256589701136) (lf 1513262256589701136)) (node (lf 16577880279) (lf 76969572335628) (lf 16577880279) (lf 16577880279)) (lf 3309941))) (node (node (node (lf 10403029131) (lf 878307492667850806) (lf 10403029131) (lf 10403029131)) (node (lf 11289920813158002606098) (lf 1008911876090232876) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 14832853149) (lf 115461539381286) (lf 14832853149) (lf 14832853149)) (node (lf 2023663) (lf 9002902902068126203924) (lf 2023663) (lf 2023663))) (node (node (lf 10537312403) (lf 6715299469142098378768) (lf 10537312403) (lf 10537312403)) (node (lf 12685107357) (lf 8855301948771138011194) (lf 12685107357) (lf 12685107357)) (node (lf 2023655) (lf 1004423677276291154) (lf 2023655) (lf 2023655)) (node (lf 3408159) (lf 882808885621522470) (lf 3408159) (lf 3408159))) (node (node (lf 51131384569877) (lf 8855139800492854706200) (lf 51131384569877) (lf 51131384569877)) (node (lf 40136939708425) (lf 123159932829786) (lf 40136939708425) (lf 40136939708425)) (node (lf 17248952557) (lf 846774590507466760) (lf 17248952557) (lf 17248952557)) (node (lf 3211601) (lf 9003074060844199149628) (lf 3211601) (lf 3211601))) (node (node (lf 15101075617) (lf 1008892084880769052) (lf 15101075617) (lf 15101075617)) (node (lf 16443400389) (lf 765688908842614796) (lf 16443400389) (lf 16443400389)) (node (lf 17249018101) (lf 6936741460621285212172) (lf 17249018101) (lf 17249018101)) (lf 3473789))))) (node (node (node (node (node (lf 155653) (lf 3408255) (lf 155653) (lf 155653)) (node (lf 417827) (lf 7084369465202851627036) (lf 417827) (lf 417827)) (node (lf 16443482261) (lf 891817738975625228) (lf 16443482261) (lf 16443482261)) (node (lf 8255135803) (lf 8707628891700623392780) (lf 8255135803) (lf 8255135803))) (node (node (lf 11476885643) (lf 1116992774085738550) (lf 11476885643) (lf 11476885643)) (node (lf 12550824083) (lf 963880277192015916) (lf 12550824083) (lf 12550824083)) (node (lf 16980353181) (lf 129749620613158) (lf 16980353181) (lf 16980353181)) (node (lf 9445859000902036996286) (lf 9003074038853966594068) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1253525) (lf 7895891089861657165840) (lf 1253525) (lf 1253525)) (node (lf 16980091037) (lf 123157785346106) (lf 16980091037) (lf 16980091037)) (node (lf 1974503) (lf 120959097602136) (lf 1974503) (lf 1974503)) (node (lf 3227941) (lf 120952453791782) (lf 3227941) (lf 3227941))) (node (node (lf 86322065875085) (lf 864774695634173976) (lf 86322065875085) (lf 86322065875085)) (node (lf 4899512329) (lf 136354475212896) (lf 4899512329) (lf 4899512329)) (node (lf 7852679219) (lf 1098976173398310920) (lf 7852679219) (lf 7852679219)) (node (lf 3195219) (lf 990900775847395398) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1335435) (lf 734172511369134104) (lf 1335435) (lf 1335435)) (node (lf 58827831894059) (lf 109961632350236) (lf 58827831894059) (lf 58827831894059)) (node (lf 135804116164759) (lf 1004410478975811604) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727329235005) (lf 882782498684698636) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85771571798148) (lf 13423108168) (lf 85771571798148) (lf 85771571798148)) (node (lf 31339772796967) (lf 1080987063388209196) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709958095008) (lf 122609103093816) (lf 123709958095008) (lf 123709958095008)) (node (lf 17249018097) (lf 1062942977795899428) (lf 17249018097) (lf 17249018097))) (node (node (lf 12282159239) (lf 1116971880478507024) (lf 12282159239) (lf 12282159239)) (node (lf 12953559201) (lf 117660629778496) (lf 12953559201) (lf 12953559201)) (node (lf 7315742763) (lf 76969572139016) (lf 7315742763) (lf 7315742763)) (node (lf 3457327) (lf 8707746001783609655338) (lf 3457327) (lf 3457327))) (node (node (lf 8117414155484147122316) (lf 7600878297068635340824) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1053955576127045770) (lf 9150666047623862812768) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 68727597867109) (lf 1062952873400696840) (lf 68727597867109) (lf 68727597867109)) (lf 3178845))) (node (node (node (lf 10000375941) (lf 1135014318682636312) (lf 10000375941) (lf 10000375941)) (node (lf 59927477723179) (lf 8265123215508996046876) (lf 59927477723179) (lf 59927477723179)) (node (lf 66526426767385) (lf 105015977410596) (lf 66526426767385) (lf 66526426767385)) (node (lf 139104664395965) (lf 1062930883167944724) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1187857) (lf 16644595832) (lf 1187857) (lf 1187857)) (node (lf 67623924883483) (lf 136351119769646) (lf 67623924883483) (lf 67623924883483)) (node (lf 1925351) (lf 1004423675799896124) (lf 1925351) (lf 1925351)) (node (lf 3350935) (lf 945859281344233508) (lf 3350935) (lf 3350935))) (node (node (lf 87971199107220) (lf 109960827043856) (lf 87971199107220) (lf 87971199107220)) (node (lf 11953940559313576148996) (lf 117661166649416) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13429734148749317144620) (lf 990873288056143880) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3350935) (lf 909830483788398648) (lf 3350935) (lf 3350935))) (node (node (lf 1564827) (lf 7600959361861928157208) (lf 1564827) (lf 1564827)) (node (lf 6510207049) (lf 14965735432) (lf 6510207049) (lf 6510207049)) (node (lf 2023543) (lf 1098999263142838280) (lf 2023543) (lf 2023543)) (lf 3342701))) (node (node (node (lf 9740205138888510980100) (lf 100066497314860) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1071961176664260750) (lf 1135007169977434156) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1810525) (lf 134153237332004) (lf 1810525) (lf 1810525)) (node (lf 909407) (lf 81369766494228) (lf 909407) (lf 909407))) (node (node (lf 12013723795) (lf 1080987066810892384) (lf 12013723795) (lf 12013723795)) (node (lf 68723839311931) (lf 136351656640566) (lf 68723839311931) (lf 68723839311931)) (node (lf 6778560549) (lf 1098986069003329604) (lf 6778560549) (lf 6778560549)) (node (lf 3195157) (lf 1098999263142838308) (lf 3195157) (lf 3195157))) (node (node (lf 14698111123) (lf 9298167898639304491024) (lf 14698111123) (lf 14698111123)) (node (lf 127008023060679) (lf 117661569302606) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175194287) (lf 801734195516096520) (lf 16175194287) (lf 16175194287)) (node (lf 3227975) (lf 120952453791800) (lf 3227975) (lf 3227975))) (node (node (lf 4362346513) (lf 9150512885654113337368) (lf 4362346513) (lf 4362346513)) (node (lf 12470512453668770955282) (lf 129749620613128) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 9150697582724241866934) (lf 990868890009763852) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 3424633)))) (node (node (node (node (lf 155659) (lf 3539327) (lf 155659) (lf 155659)) (node (lf 1315106069726666786) (lf 7379535384781250838556) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 134155184259220) (lf 1004423672578670604) (lf 134155184259220) (lf 134155184259220)) (node (lf 16980598971) (lf 801717705391882252) (lf 16980598971) (lf 16980598971))) (node (node (lf 1155085) (lf 12483584058) (lf 1155085) (lf 1155085)) (node (lf 133603213598867) (lf 13825065004) (lf 133603213598867) (lf 133603213598867)) (node (lf 778331) (lf 105014769680426) (lf 778331) (lf 778331)) (node (lf 8658067553) (lf 103358119854116) (lf 8658067553) (lf 8658067553))) (node (node (lf 1237015) (lf 9297843639466133225488) (lf 1237015) (lf 1237015)) (node (lf 516151) (lf 8265069188806141919290) (lf 516151) (lf 516151)) (node (lf 16712081637) (lf 134153237332056) (lf 16712081637) (lf 16712081637)) (node (lf 3162407) (lf 9002812842170206535722) (lf 3162407) (lf 3162407))) (node (node (lf 88521223348365) (lf 981868287690637336) (lf 88521223348365) (lf 88521223348365)) (node (lf 13490503876) (lf 138555109113976) (lf 13490503876) (lf 13490503876)) (node (lf 16577896691) (lf 111055640920072) (lf 16577896691) (lf 16577896691)) (lf 3342675))) (node (node (node (lf 7158066364012550996100) (lf 878307490654584856) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129205167055019) (lf 8855337961075482624028) (lf 129205167055019) (lf 129205167055019)) (node (lf 1108007568553951382) (lf 122605479329812) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 114852675792889672121417788) (lf 8707754992490189996044) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3154239495) (lf 13825761358) (lf 3154239495) (lf 3154239495)) (node (lf 104465887019158) (lf 1135039055815114796) (lf 104465887019158) (lf 104465887019158)) (node (lf 876645) (lf 14965997624) (lf 876645) (lf 876645)) (node (lf 17248952513) (lf 1098976173398310948) (lf 17248952513) (lf 17248952513))) (node (node (lf 1253401) (lf 100065222246416) (lf 1253401) (lf 1253401)) (node (lf 565315) (lf 136352327729216) (lf 565315) (lf 565315)) (node (lf 15906726091) (lf 990868890009567240) (lf 15906726091) (lf 15906726091)) (node (lf 3309875) (lf 8707854088174666743850) (lf 3309875) (lf 3309875))) (node (node (lf 778273) (lf 7379535382582227583000) (lf 778273) (lf 778273)) (node (lf 5302214727) (lf 14965792776) (lf 5302214727) (lf 5302214727)) (node (lf 139104933028083) (lf 107758045659144) (lf 139104933028083) (lf 139104933028083)) (lf 3318163))) (node (node (node (lf 1105927) (lf 864780749122306076) (lf 1105927) (lf 1105927)) (node (lf 59926403915789) (lf 9150666010240467468316) (lf 59926403915789) (lf 59926403915789)) (node (lf 104576584825608357357961242) (lf 111063492804644) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445872513900345000124) (lf 1098959680723795988) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10805715085) (lf 1008919579315667022) (lf 10805715085) (lf 10805715085)) (node (lf 103916399648923) (lf 105565330604086) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990891) (lf 945863686705791044) (lf 1990891) (lf 1990891)) (node (lf 3211529) (lf 1098981670956531748) (lf 3211529) (lf 3211529))) (node (node (lf 10738671764) (lf 113259361976336) (lf 10738671764) (lf 10738671764)) (node (lf 1026930679425286276) (lf 136352864600136) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1135039063399416036) (lf 93461307228168) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3473729) (lf 1062952873400696888) (lf 3473729) (lf 3473729))) (node (node (lf 1826967) (lf 8855337958876459368472) (lf 1826967) (lf 1826967)) (node (lf 6510206993) (lf 122608700391432) (lf 6510206993) (lf 6510206993)) (node (lf 7986798679) (lf 666609714423037964) (lf 7986798679) (lf 7986798679)) (lf 3441009))) (node (node (node (lf 1138699) (lf 119857706909740) (lf 1138699) (lf 1138699)) (node (lf 16174817455) (lf 1008908577555300396) (lf 16174817455) (lf 16174817455)) (node (lf 68725987057693) (lf 105015306240038) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105583) (lf 7231970434992514236436) (lf 2105583) (lf 2105583))) (node (node (lf 14161436819) (lf 1135030264486920288) (lf 14161436819) (lf 14161436819)) (node (lf 35738221912093) (lf 8855446061760190873654) (lf 35738221912093) (lf 35738221912093)) (node (lf 16443613413) (lf 1004423676470984774) (lf 16443613413) (lf 16443613413)) (node (lf 3375385) (lf 1062942977795899430) (lf 3375385) (lf 3375385))) (node (node (lf 1286173) (lf 6715317487938654404632) (lf 1286173) (lf 1286173)) (node (lf 7896134315035445444742) (lf 136353267253326) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040911023) (lf 891806189405683720) (lf 16040911023) (lf 16040911023)) (node (lf 3162443) (lf 7305793462074738245692) (lf 3162443) (lf 3162443))) (node (node (lf 10805813393) (lf 8855446045267516456984) (lf 10805813393) (lf 10805813393)) (node (lf 14430134419) (lf 134155384815624) (lf 14430134419) (lf 14430134419)) (node (lf 13872528070710259515480) (lf 76969572352012) (lf 13872528070710259515480) (lf 13872528070710259515480)) (lf 3539321)))) (node (node (node (node (lf 1204357) (lf 900799095143424016) (lf 1204357) (lf 1204357)) (node (lf 56628540203047) (lf 9150422815860589019164) (lf 56628540203047) (lf 56628540203047)) (node (lf 48934106587207) (lf 1098955282677751820) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846250171) (lf 76971719983116) (lf 16846250171) (lf 16846250171))) (node (node (lf 9887652997285959254020) (lf 12886237248) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 16443138197) (lf 16107044908) (lf 16443138197) (lf 16443138197)) (node (lf 1827035) (lf 882810542271004722) (lf 1827035) (lf 1827035)) (node (lf 8658034753) (lf 134148203528228) (lf 8658034753) (lf 8658034753))) (node (node (lf 5838659591) (lf 819734300642869264) (lf 5838659591) (lf 5838659591)) (node (lf 1564855) (lf 109964048269376) (lf 1564855) (lf 1564855)) (node (lf 1876169) (lf 1062972122370768988) (lf 1876169) (lf 1876169)) (node (lf 3244331) (lf 945849385739550762) (lf 3244331) (lf 3244331))) (node (node (lf 103914386137229) (lf 1134990677302935576) (lf 103914386137229) (lf 103914386137229)) (node (lf 12175328513094792527882) (lf 9298167932724164952142) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16577880275) (lf 129749620293640) (lf 16577880275) (lf 16577880275)) (lf 3539287))) (node (node (node (lf 2483101701) (lf 963859940656201752) (lf 2483101701) (lf 2483101701)) (node (lf 1053944579064422562) (lf 119857237147676) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 66526963769431) (lf 1098959680724262932) (lf 66526963769431) (lf 66526963769431)) (node (lf 139105067180253) (lf 1098955282677694476) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 9731956871) (lf 14362894422) (lf 9731956871) (lf 9731956871)) (node (lf 35737953558553) (lf 8264961095818015064110) (lf 35737953558553) (lf 35737953558553)) (node (lf 942183) (lf 134148203995192) (lf 942183) (lf 942183)) (node (lf 3187075) (lf 111055640920100) (lf 3187075) (lf 3187075))) (node (node (lf 31337759285257) (lf 9297996761853464100880) (lf 31337759285257) (lf 31337759285257)) (node (lf 1614019) (lf 9150512907644345892928) (lf 1614019) (lf 1614019)) (node (lf 16846250187) (lf 765693303332175880) (lf 16846250187) (lf 16846250187)) (node (lf 3506487) (lf 8707746006181656166450) (lf 3506487) (lf 3506487))) (node (node (lf 86441664369572614215221262) (lf 105563317338136) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 131405532717255) (lf 81370235961352) (lf 131405532717255) (lf 131405532717255)) (node (lf 2007283) (lf 108857557303304) (lf 2007283) (lf 2007283)) (lf 3514795))) (node (node (node (lf 4765048839) (lf 981874339434151964) (lf 4765048839) (lf 4765048839)) (node (lf 1433647) (lf 900815587817930796) (lf 1433647) (lf 1433647)) (node (lf 138003542139083) (lf 122609640030244) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056887) (lf 9002776801278559600660) (lf 1056887) (lf 1056887))) (node (node (lf 5570207763) (lf 1117010366271782998) (lf 5570207763) (lf 5570207763)) (node (lf 7010609527555859234970) (lf 9298023804341949300790) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990819) (lf 107758515585092) (lf 1990819) (lf 1990819)) (node (lf 3326217) (lf 1062957271447273508) (lf 3326217) (lf 3326217))) (node (node (lf 3959644179) (lf 131951059927056) (lf 3959644179) (lf 3959644179)) (node (lf 56630151012359) (lf 9298086864632337252424) (lf 56630151012359) (lf 56630151012359)) (node (lf 138554573168868) (lf 107756703219720) (lf 138554573168868) (lf 138554573168868)) (node (lf 3178821) (lf 107758045659192) (lf 3178821) (lf 3178821))) (node (node (lf 1318945) (lf 117657945423896) (lf 1318945) (lf 1318945)) (node (lf 7583899665) (lf 115461539381256) (lf 7583899665) (lf 7583899665)) (node (lf 16712130791) (lf 9002677717688710758412) (lf 16712130791) (lf 16712130791)) (lf 3178869))) (node (node (node (lf 2885804043) (lf 13087653934) (lf 2885804043) (lf 2885804043)) (node (lf 131954281660560) (lf 900825483422728236) (lf 131954281660560) (lf 131954281660560)) (node (lf 15101305051) (lf 107764957872166) (lf 15101305051) (lf 15101305051)) (node (lf 2056431) (lf 8707709960891962720276) (lf 2056431) (lf 2056431))) (node (node (lf 10182728842672787832836) (lf 1135043458626453624) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12953559227) (lf 7379562422871689527354) (lf 12953559227) (lf 12953559227)) (node (lf 7449927719) (lf 1062960569982378058) (lf 7449927719) (lf 7449927719)) (node (lf 3490077) (lf 5906038822) (lf 3490077) (lf 3490077))) (node (node (lf 51129505521685) (lf 85772107743256) (lf 51129505521685) (lf 51129505521685)) (node (lf 1646665) (lf 131955757547606) (lf 1646665) (lf 1646665)) (node (lf 1657395039200723052) (lf 1062942977795899400) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3293515) (lf 990895278289256508) (lf 3293515) (lf 3293515))) (node (node (lf 15100813465) (lf 819740897712635932) (lf 15100813465) (lf 15100813465)) (node (lf 14832787653) (lf 76972189581324) (lf 14832787653) (lf 14832787653)) (node (lf 13872528070710259286072) (lf 1062926485121449996) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 3391869)))) (node (node (node (node (lf 1204359) (lf 927831143100301328) (lf 1204359) (lf 1204359)) (node (lf 10847144912192639614982) (lf 8265006121918684200988) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 103367511432038939215151126) (lf 1004396185324437524) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727732084845) (lf 846753701665669132) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 702640716170477700) (lf 1116998271643877440) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 134153036513428) (lf 1080977167783411756) (lf 134153036513428) (lf 134153036513428)) (node (lf 6510321753) (lf 1098976173398679602) (lf 6510321753) (lf 6510321753)) (node (lf 17249050873) (lf 882798990016725028) (lf 17249050873) (lf 17249050873))) (node (node (lf 12282175639) (lf 9664036880) (lf 12282175639) (lf 12282175639)) (node (lf 11806492703664705601592) (lf 8855337980866691924032) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 2040009) (lf 1099008059235991647) (lf 2040009) (lf 2040009)) (node (lf 3457325) (lf 846770194340085802) (lf 3457325) (lf 3457325))) (node (node (lf 6936696433977169445004) (lf 95667712540696) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 129206509461643) (lf 9150593984532266614870) (lf 129206509461643) (lf 129206509461643)) (node (lf 16309182643) (lf 909830483788398600) (lf 16309182643) (lf 16309182643)) (lf 3391835))) (node (node (node (lf 4630618117) (lf 1080953530968047640) (lf 4630618117) (lf 4630618117)) (node (lf 33538124898341) (lf 138548935098396) (lf 33538124898341) (lf 33538124898341)) (node (lf 66526426882073) (lf 105015306240036) (lf 66526426882073) (lf 66526426882073)) (node (lf 141304224653533) (lf 81367618846740) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 13892706443) (lf 15033983072) (lf 13892706443) (lf 13892706443)) (node (lf 1405189058262908952) (lf 109962840309806) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1925349) (lf 1004411581171810364) (lf 1925349) (lf 1925349)) (node (lf 3285391) (lf 134148203675684) (lf 3285391) (lf 3285391))) (node (node (lf 48932092846089) (lf 8265006115321614434320) (lf 48932092846089) (lf 48932092846089)) (node (lf 1613893) (lf 9298167925027583557696) (lf 1613893) (lf 1613893)) (node (lf 1941613) (lf 882786895388639240) (lf 1941613) (lf 1941613)) (node (lf 3391803) (lf 9002956961756329164850) (lf 3391803) (lf 3391803))) (node (node (lf 1564833) (lf 8855301930079440338968) (lf 1564833) (lf 1564833)) (node (lf 999912930287337614) (lf 14965571592) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16712114405) (lf 1062960569982205960) (lf 16712114405) (lf 16712114405)) (lf 3309923))) (node (node (node (lf 108861718642823) (lf 1080953531236483100) (lf 108861718642823) (lf 108861718642823)) (node (lf 11745452175) (lf 900819985864507436) (lf 11745452175) (lf 11745452175)) (node (lf 8191345281055680184474) (lf 120952655151140) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007727) (lf 882786895388934164) (lf 1007727) (lf 1007727))) (node (node (lf 10134659219) (lf 1008926176385433690) (lf 10134659219) (lf 10134659219)) (node (lf 9224227823600260169882) (lf 9298059833138968330294) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315693637) (lf 1004423676336767044) (lf 7315693637) (lf 7315693637)) (node (lf 3293453) (lf 120952453791780) (lf 3293453) (lf 3293453))) (node (node (lf 10537361547) (lf 8265105194513416765456) (lf 10537361547) (lf 10537361547)) (node (lf 98531217821732469624815622) (lf 9150593976835685220424) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584210991) (lf 120952453365768) (lf 7584210991) (lf 7584210991)) (node (lf 3293509) (lf 108857557303352) (lf 3293509) (lf 3293509))) (node (node (lf 6509830173) (lf 136349643374616) (lf 6509830173) (lf 6509830173)) (node (lf 1728595) (lf 6376062984) (lf 1728595) (lf 1728595)) (node (lf 16577880247) (lf 846753699786424332) (lf 16577880247) (lf 16577880247)) (lf 3342709))) (node (node (node (lf 11476770955) (lf 13087719478) (lf 11476770955) (lf 11476770955)) (node (lf 11289920815357025861650) (lf 1080969471201902636) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 139103053766813) (lf 12818513958) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023647) (lf 9002920916466635718676) (lf 2023647) (lf 2023647))) (node (node (lf 10537312403) (lf 7084234350616960499728) (lf 10537312403) (lf 10537312403)) (node (lf 16980091067) (lf 9150449853951027707962) (lf 16980091067) (lf 16980091067)) (node (lf 1892551) (lf 1062964973599031378) (lf 1892551) (lf 1892551)) (node (lf 3490079) (lf 891816085010481190) (lf 3490079) (lf 3490079))) (node (node (lf 51131384569869) (lf 9150287705672744402968) (lf 51131384569869) (lf 51131384569869)) (node (lf 5973286983) (lf 131956025983066) (lf 5973286983) (lf 5973286983)) (node (lf 1974509) (lf 882803388063301640) (lf 1974509) (lf 1974509)) (node (lf 3244369) (lf 891820484265033796) (lf 3244369) (lf 3244369))) (node (node (lf 1335331) (lf 1080949679992438812) (lf 1335331) (lf 1335331)) (node (lf 14161584277) (lf 105012756152332) (lf 14161584277) (lf 14161584277)) (node (lf 140754200477940) (lf 7231889365801174908940) (lf 140754200477940) (lf 140754200477940)) (lf 3506557))))) (node (node (node (node (node (lf 90119) (lf 3441023) (lf 90119) (lf 90119)) (node (lf 1400995) (lf 100066027552796) (lf 1400995) (lf 1400995)) (node (lf 16443285653) (lf 909832137485139980) (lf 16443285653) (lf 16443285653)) (node (lf 16980599027) (lf 9002776796880513089548) (lf 16980599027) (lf 16980599027))) (node (node (lf 13624369291) (lf 1116999922186387510) (lf 13624369291) (lf 13624369291)) (node (lf 16308986035) (lf 1008916274136809516) (lf 16308986035) (lf 16308986035)) (node (lf 1135030266232520860) (lf 134153237332006) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105473) (lf 93461307244580) (lf 2105473) (lf 2105473))) (node (node (lf 10537312389) (lf 8264825971336519286800) (lf 10537312389) (lf 10537312389)) (node (lf 1135012671898730652) (lf 131953878499386) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16711999689) (lf 122610311200856) (lf 16711999689) (lf 16711999689)) (node (lf 3260709) (lf 129749620555814) (lf 3260709) (lf 3260709))) (node (node (lf 121506572230805) (lf 900803493190008856) (lf 121506572230805) (lf 121506572230805)) (node (lf 48933166948361) (lf 138553498501216) (lf 48933166948361) (lf 48933166948361)) (node (lf 8255332435) (lf 103358120001544) (lf 8255332435) (lf 8255332435)) (node (lf 3227987) (lf 1062958370959065158) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1597579) (lf 819744752580083736) (lf 1597579) (lf 1597579)) (node (lf 90068884478223274941366282) (lf 7600959364060951412764) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 135804116066455) (lf 1004411578487455764) (lf 135804116066455) (lf 135804116066455)) (node (lf 68726792364093) (lf 8707745985290935238668) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1171471) (lf 13423370312) (lf 1171471) (lf 1171471)) (node (lf 30239992635415) (lf 1117015860944044076) (lf 30239992635415) (lf 30239992635415)) (node (lf 1153045214564941984) (lf 122609640030264) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249018081) (lf 1098971775351734308) (lf 17249018081) (lf 17249018081))) (node (node (lf 14429642887) (lf 1134986279256424464) (lf 14429642887) (lf 14429642887)) (node (lf 17248559293) (lf 119859653066816) (lf 17248559293) (lf 17248559293)) (node (lf 7181262891) (lf 846753699786227720) (lf 7181262891) (lf 7181262891)) (node (lf 3506479) (lf 8707755008982864412714) (lf 3506479) (lf 3506479))) (node (node (lf 8117414157133615890572) (lf 8264961083723387158552) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1053962173196812426) (lf 9298240000213807661152) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13724936103172250681444) (lf 1098981670956531720) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3195229))) (node (node (node (lf 13221601413) (lf 89620667007004) (lf 13221601413) (lf 13221601413)) (node (lf 59926403964941) (lf 8855446047466539712540) (lf 59926403964941) (lf 59926403964941)) (node (lf 12691792317210438467608) (lf 107764957872164) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 139104127525053) (lf 1098959680723779604) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1140957193) (lf 16912769148) (lf 1140957193) (lf 1140957193)) (node (lf 94905178124558541550665754) (lf 7084387493895012302902) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990887) (lf 1098981670956818492) (lf 1990887) (lf 1990887)) (node (lf 3408135) (lf 103359999082532) (lf 3408135) (lf 3408135))) (node (node (lf 87971199107220) (lf 8043681215233716191248) (lf 87971199107220) (lf 87971199107220)) (node (lf 1459221259480481796) (lf 119860189937736) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13429788191944845590572) (lf 1062930883167813640) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3375425) (lf 945859281344233528) (lf 3375425) (lf 3375425))) (node (node (lf 1826971) (lf 7896107267041817853976) (lf 1826971) (lf 1826971)) (node (lf 7583948873) (lf 105015977410568) (lf 7583948873) (lf 7583948873)) (node (lf 8121147495) (lf 1099008059235991560) (lf 8121147495) (lf 8121147495)) (lf 3285391))) (node (node (node (lf 9740205143286557491204) (lf 105564055535660) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1581231) (lf 864793387331960876) (lf 1581231) (lf 1581231)) (node (lf 68725987057755) (lf 134148203995172) (lf 68725987057755) (lf 68725987057755)) (node (lf 115457138689183988937637950) (lf 990873288056438804) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14161207443) (lf 1117015863829921888) (lf 14161207443) (lf 14161207443)) (node (lf 33539064438813) (lf 8265069186607118663734) (lf 33539064438813) (lf 33539064438813)) (node (lf 1941733) (lf 1004418178912763974) (lf 1941733) (lf 1941733)) (node (lf 3277077) (lf 1099008059235991588) (lf 3277077) (lf 3277077))) (node (node (lf 12550627467) (lf 9150666003643397701648) (lf 12550627467) (lf 12550627467)) (node (lf 118210990497927) (lf 119860592590926) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040943823) (lf 93462246801416) (lf 16040943823) (lf 16040943823)) (node (lf 3260743) (lf 129749620555832) (lf 3260743) (lf 3260743))) (node (node (lf 6509830161) (lf 8265105198911463276568) (lf 6509830161) (lf 6509830161)) (node (lf 102158438020456222074355730) (lf 134148203733000) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2039929) (lf 1062926485121433612) (lf 2039929) (lf 2039929)) (lf 3449251)))) (node (node (node (node (lf 77978150488493595035746308) (lf 734172510832263184) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773348923200854310916) (lf 102265050841116) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 134154513055892) (lf 1062954524816015372) (lf 134154513055892) (lf 134154513055892)) (node (lf 16846315739) (lf 9002812825677532119052) (lf 16846315739) (lf 16846315739))) (node (node (lf 24740957921293) (lf 1008908582051905594) (lf 24740957921293) (lf 24740957921293)) (node (lf 8929061901273685835922) (lf 14362001452) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 778327) (lf 1004423674591936554) (lf 778327) (lf 778327)) (node (lf 8658067521) (lf 111055640772644) (lf 8658067521) (lf 8658067521))) (node (node (lf 1677910023) (lf 85771570872336) (lf 1677910023) (lf 1677910023)) (node (lf 516143) (lf 8265123232001670463546) (lf 516143) (lf 516143)) (node (lf 1974501) (lf 134148203995224) (lf 1974501) (lf 1974501)) (node (lf 3309863) (lf 846770192461004842) (lf 3309863) (lf 3309863))) (node (node (lf 121506840682645) (lf 1008889885857513496) (lf 121506840682645) (lf 121506840682645)) (node (lf 1663051) (lf 8265105228598277226574) (lf 1663051) (lf 1663051)) (node (lf 16846332147) (lf 115454224302088) (lf 16846332147) (lf 16846332147)) (lf 3359063))) (node (node (node (lf 1089541) (lf 900827138058944536) (lf 1089541) (lf 1089541)) (node (lf 129204361715851) (lf 9298059818845317169180) (lf 129204361715851) (lf 129204361715851)) (node (lf 1108007568553853078) (lf 1004423673115541524) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 114852675792886373586534460) (lf 945832893468000268) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 5301723143) (lf 13826023502) (lf 5301723143) (lf 5301723143)) (node (lf 135252682399922) (lf 1135043453861691436) (lf 135252682399922) (lf 135252682399922)) (node (lf 942181) (lf 122610311200824) (lf 942181) (lf 942181)) (node (lf 17248821441) (lf 103358120001572) (lf 17248821441) (lf 17248821441))) (node (node (lf 13745439023113) (lf 8264961079325340647440) (lf 13745439023113) (lf 13745439023113)) (node (lf 581699) (lf 138551351017536) (lf 581699) (lf 581699)) (node (lf 15906726059) (lf 1062926485121237000) (lf 15906726059) (lf 15906726059)) (node (lf 3326259) (lf 9003074050948594499626) (lf 3326259) (lf 3326259))) (node (node (lf 221199) (lf 102264782405656) (lf 221199) (lf 221199)) (node (lf 5302214671) (lf 105012755791880) (lf 5302214671) (lf 5302214671)) (node (lf 16712114419) (lf 1062957271447273480) (lf 16712114419) (lf 16712114419)) (lf 3375457))) (node (node (node (lf 2617319431) (lf 10940022812) (lf 2617319431) (lf 2617319431)) (node (lf 59927477723149) (lf 9298239962830412316700) (lf 59927477723149) (lf 59927477723149)) (node (lf 104576584825608357357895706) (lf 111057050353700) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9335178535360133824700) (lf 765693304271880212) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 87970662170764) (lf 1080977171206242382) (lf 87970662170764) (lf 87970662170764)) (node (lf 103916399583387) (lf 7600923349557583544374) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925315) (lf 945863680263340100) (lf 1925315) (lf 1925315)) (node (lf 3227913) (lf 891820483057057828) (lf 3227913) (lf 3227913))) (node (node (lf 1269787) (lf 117657408552976) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 138551887888456) (lf 1630279) (lf 1630279)) (node (lf 131957302051044) (lf 97859890610184) (lf 131957302051044) (lf 131957302051044)) (node (lf 3506497) (lf 1098981670956531768) (lf 3506497) (lf 3506497))) (node (node (lf 1564815) (lf 9150485864056349065240) (lf 1564815) (lf 1564815)) (node (lf 7583948817) (lf 108858027065352) (lf 7583948817) (lf 7583948817)) (node (lf 7986798647) (lf 6936642381429482881036) (lf 7986798647) (lf 7986798647)) (lf 3457393))) (node (node (node (lf 1006739467) (lf 123156241842220) (lf 1006739467) (lf 1006739467)) (node (lf 1581201) (lf 1080966172666970156) (lf 1581201) (lf 1581201)) (node (lf 1567320846489067610) (lf 12818251814) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 2105567) (lf 7305757411287486660628) (lf 2105567) (lf 2105567))) (node (node (lf 7748434236364146507923) (lf 1117024659922944112) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723839311917) (lf 9150593966940080570422) (lf 68723839311917) (lf 68723839311917)) (node (lf 15906676933) (lf 1098987168514957382) (lf 15906676933) (lf 15906676933)) (node (lf 3424537) (lf 1098976173398310950) (lf 3424537) (lf 3424537))) (node (node (lf 15944730714125) (lf 6862891440528599253016) (lf 15944730714125) (lf 15944730714125)) (node (lf 8486430125394151096454) (lf 138552290541646) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040714415) (lf 909820588183601160) (lf 16040714415) (lf 16040714415)) (node (lf 3195211) (lf 882808886963765308) (lf 3195211) (lf 3195211))) (node (node (lf 12953329821) (lf 9150593950447406153752) (lf 12953329821) (lf 12953329821)) (node (lf 16309248211) (lf 860268902083624972) (lf 16309248211) (lf 16309248211)) (node (lf 13872528070710259515448) (lf 846753699786440716) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 900799095143686160) (lf 1335429) (lf 1335429)) (node (lf 56628003266567) (lf 9297996768450533867548) (lf 56628003266567) (lf 56628003266567)) (node (lf 48934106587159) (lf 105013292859412) (lf 48934106587159) (lf 48934106587159)) (node (lf 16846119099) (lf 990868890009927692) (lf 16846119099) (lf 16846119099))) (node (node (lf 86321394720907) (lf 13087801408) (lf 86321394720907) (lf 86321394720907)) (node (lf 16443220117) (lf 16643981356) (lf 16443220117) (lf 16443220117)) (node (lf 1827031) (lf 105015306551346) (lf 1827031) (lf 1827031)) (node (lf 8657969249) (lf 801734195516096548) (lf 8657969249) (lf 8657969249))) (node (node (lf 5838921751) (lf 837748699420786704) (lf 5838921751) (lf 5838921751)) (node (lf 1564847) (lf 7600959383852160712768) (lf 1564847) (lf 1564847)) (node (lf 16712081609) (lf 1098999263142862940) (lf 16712081609) (lf 16712081609)) (node (lf 3309867) (lf 93464394399786) (lf 3309867) (lf 3309867))) (node (node (lf 121506572181645) (lf 6715398552731947221016) (lf 121506572181645) (lf 121506572181645)) (node (lf 12175328519691862294538) (lf 9150666037728258162766) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16577880243) (lf 134148203675656) (lf 16577880243) (lf 16577880243)) (lf 3178841))) (node (node (node (lf 4630585349) (lf 963877532842246168) (lf 4630585349) (lf 4630585349)) (node (lf 1053937981793255562) (lf 123155772080156) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 53332287348761) (lf 12818104356) (lf 53332287348761) (lf 53332287348761)) (node (lf 139105067180221) (lf 8707854071681992327180) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 11745239183) (lf 14631067738) (lf 11745239183) (lf 11745239183)) (node (lf 66524816023607) (lf 9150404811357684154414) (lf 66524816023607) (lf 66524816023607)) (node (lf 942187) (lf 134155384815672) (lf 942187) (lf 942187)) (node (lf 3219847) (lf 5906038820) (lf 3219847) (lf 3219847))) (node (node (lf 48929945329673) (lf 7379562399781945344016) (lf 48929945329673) (lf 48929945329673)) (node (lf 1630403) (lf 8265123235300205346880) (lf 1630403) (lf 1630403)) (node (lf 16846250155) (lf 801722100888010760) (lf 16846250155) (lf 16846250155)) (node (lf 3211577) (lf 9002893911361545863218) (lf 3211577) (lf 3211577))) (node (node (lf 1319067) (lf 7600923333064909127704) (lf 1319067) (lf 1319067)) (node (lf 113813078204559) (lf 122605478772744) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104933028069) (lf 1062958370958917640) (lf 139104933028069) (lf 139104933028069)) (lf 3162467))) (node (node (node (lf 79187223900077411688054791) (lf 981891931620196380) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 25841409253391) (lf 1008901980485435436) (lf 25841409253391) (lf 25841409253391)) (node (lf 138003407855819) (lf 12818513956) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056879) (lf 801722101290909716) (lf 1056879) (lf 1056879))) (node (node (lf 3422740499) (lf 1117010368419266646) (lf 3422740499) (lf 3422740499)) (node (lf 9224227824150620029098) (lf 109963377180726) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8929278100447367282850) (lf 122608700555332) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195149) (lf 1098986069003108388) (lf 3195149) (lf 3195149))) (node (node (lf 3959644171) (lf 136349106503696) (lf 3959644171) (lf 3959644171)) (node (lf 56630687883271) (lf 8265105225299742343240) (lf 56630687883271) (lf 56630687883271)) (node (lf 7584211051) (lf 108856349065224) (lf 7584211051) (lf 7584211051)) (node (lf 3195205) (lf 990899676335603768) (lf 3195205) (lf 3195205))) (node (node (lf 2214830105) (lf 119856968712216) (lf 2214830105) (lf 2214830105)) (node (lf 7584096273) (lf 115455096930312) (lf 7584096273) (lf 7584096273)) (node (lf 16712130775) (lf 76968364376076) (lf 16712130775) (lf 16712130775)) (lf 3228021))) (node (node (node (lf 5033517067) (lf 837769597188259894) (lf 5033517067) (lf 5033517067)) (node (lf 1466419) (lf 12885426220) (lf 1466419) (lf 1466419)) (node (lf 123709890977949) (lf 122608700391462) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056415) (lf 882786896731209748) (lf 2056415) (lf 2056415))) (node (node (lf 1243006692703223812) (lf 5756068777307456864272) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 106115557187741) (lf 105565599039546) (lf 106115557187741) (lf 106115557187741)) (node (lf 6912794663) (lf 1098989367538212938) (lf 6912794663) (lf 6912794663)) (node (lf 3522845) (lf 120952453529638) (lf 3522845) (lf 3522845))) (node (node (lf 33537050976269) (lf 7895909108658213191704) (lf 33537050976269) (lf 33537050976269)) (node (lf 4899528773) (lf 136353804124246) (lf 4899528773) (lf 4899528773)) (node (lf 16175194349) (lf 1098971775351734280) (lf 16175194349) (lf 16175194349)) (node (lf 3342667) (lf 1062952873400926268) (lf 3342667) (lf 3342667))) (node (node (lf 12953329809) (lf 900805692213264412) (lf 12953329809) (lf 12953329809)) (node (lf 16443482323) (lf 105012756004876) (lf 16443482323) (lf 16443482323)) (node (lf 13872528070710125068344) (lf 6567806579146423091212) (lf 13872528070710125068344) (lf 13872528070710125068344)) (lf 3416479)))) (node (node (node (node (lf 1335431) (lf 1008895936393117712) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 8855301932278463594524) (lf 1400875) (lf 1400875)) (node (lf 103367511432038939215052822) (lf 122605479067668) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 70926889558125) (lf 8707709956493916209164) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 79174300680324) (lf 1116999922857476160) (lf 79174300680324) (lf 79174300680324)) (node (lf 16376021140) (lf 1008923970718318636) (lf 16376021140) (lf 16376021140)) (node (lf 8657838173) (lf 107764957872184) (lf 8657838173) (lf 8657838173)) (node (lf 17249050865) (lf 891806189405683748) (lf 17249050865) (lf 17249050865))) (node (node (lf 14429659287) (lf 927820693310373904) (lf 14429659287) (lf 14429659287)) (node (lf 96718788228421268288241696) (lf 9150485886046581620800) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1117024664420122824) (lf 666609712007053320) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3359023) (lf 8117414162626811232298) (lf 3359023) (lf 3359023))) (node (node (lf 8117288054694580748428) (lf 9150368770466037219352) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 129207314768011) (lf 8855446081551400173658) (lf 129207314768011) (lf 129207314768011)) (node (lf 9224480056519836713138) (lf 945859281344233480) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3440987))) (node (node (node (lf 2483200005) (lf 1116982327987077144) (lf 2483200005) (lf 2483200005)) (node (lf 24741897609229) (lf 8265069172313467502620) (lf 24741897609229) (lf 24741897609229)) (node (lf 66526963769417) (lf 122607492284452) (lf 66526963769417) (lf 66526963769417)) (node (lf 141304224653501) (lf 846758097832935444) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 11745222791) (lf 16107462768) (lf 11745222791) (lf 11745222791)) (node (lf 1405189058732695576) (lf 7600959373956556062766) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 1990885) (lf 1004413780195098684) (lf 1990885) (lf 1990885)) (node (lf 3293443) (lf 882808885621522468) (lf 3293443) (lf 3293443))) (node (node (lf 84628054252200188107210772) (lf 8855301925681393827856) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1459221259681833026) (lf 9150666030031676768320) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 68727060930605) (lf 891794094777597960) (lf 68727060930605) (lf 68727060930605)) (node (lf 3473723) (lf 1098976173398622258) (lf 3473723) (lf 3473723))) (node (node (lf 1826977) (lf 9150449835259330035736) (lf 1826977) (lf 1826977)) (node (lf 1071978770998050958) (lf 12818104328) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2040053) (lf 1098989367538040840) (lf 2040053) (lf 2040053)) (lf 3342691))) (node (node (node (lf 40133852274697) (lf 1116982328255512604) (lf 40133852274697) (lf 40133852274697)) (node (lf 16040452267) (lf 12214255660) (lf 16040452267) (lf 16040452267)) (node (lf 9224371956933029675162) (lf 122610311200804) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007711) (lf 891794094777892884) (lf 1007711) (lf 1007711))) (node (node (lf 10403094675) (lf 1080983768276009050) (lf 10403094675) (lf 10403094675)) (node (lf 1548349) (lf 119858981978166) (lf 1548349) (lf 1548349)) (node (lf 7315693605) (lf 1062957277017636932) (lf 7315693605) (lf 7315693605)) (node (lf 3326221) (lf 129749620555812) (lf 3326221) (lf 3326221))) (node (node (lf 12550643867) (lf 9150548910053085855760) (lf 12550643867) (lf 12550643867)) (node (lf 118211393167559) (lf 9298167929425630068808) (lf 118211393167559) (lf 118211393167559)) (node (lf 7449927727) (lf 129749620129800) (lf 7449927727) (lf 7449927727)) (node (lf 3342661) (lf 111056580591672) (lf 3342661) (lf 3342661))) (node (node (lf 2214797329) (lf 138548666662936) (lf 2214797329) (lf 2214797329)) (node (lf 12470512453668972421186) (lf 14965997576) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577781975) (lf 882782497342259212) (lf 16577781975) (lf 16577781975)) (lf 3252619))) (node (node (node (lf 13624254603) (lf 981884785264377910) (lf 13624254603) (lf 13624254603)) (node (lf 12550856883) (lf 1116998268757737516) (lf 12550856883) (lf 12550856883)) (node (lf 16980386013) (lf 120959097602086) (lf 16980386013) (lf 16980386013)) (node (lf 2023615) (lf 990873288056700948) (lf 2023615) (lf 2023615))) (node (node (lf 1220755) (lf 7379382255796850196496) (lf 1220755) (lf 1220755)) (node (lf 139100906021021) (lf 9298023806540972556346) (lf 139100906021021) (lf 139100906021021)) (node (lf 16040911047) (lf 1062964968028889170) (lf 16040911047) (lf 16040911047)) (node (lf 3522847) (lf 103359999082534) (lf 3522847) (lf 3522847))) (node (node (lf 85835946946058649289785356) (lf 9297861658262689251352) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4899528713) (lf 136354072559706) (lf 4899528713) (lf 4899528713)) (node (lf 2105585) (lf 909824986230177800) (lf 2105585) (lf 2105585)) (node (lf 3260753) (lf 8707755023276515573828) (lf 3260753) (lf 3260753))) (node (node (lf 303139) (lf 1116978477548273692) (lf 303139) (lf 303139)) (node (lf 16443400341) (lf 1004406080392364044) (lf 16443400341) (lf 16443400341)) (node (lf 2056315) (lf 7305676342096147333132) (lf 2056315) (lf 2056315)) (lf 3539325))))) (node (node (node (node (node (lf 155655) (lf 3473791) (lf 155655) (lf 155655)) (node (lf 1466531) (lf 9150404801462079504412) (lf 1466531) (lf 1466531)) (node (lf 134155184259268) (lf 945860934504169484) (lf 134155184259268) (lf 134155184259268)) (node (lf 16980599019) (lf 6936777489418304241676) (lf 16980599019) (lf 16980599019))) (node (node (lf 13624500363) (lf 1135007172595253302) (lf 13624500363) (lf 13624500363)) (node (lf 16308920467) (lf 1117002666804314156) (lf 16308920467) (lf 16308920467)) (node (lf 1826911) (lf 134148203995174) (lf 1826911) (lf 1826911)) (node (lf 8658067577) (lf 97859890626596) (lf 8658067577) (lf 8658067577))) (node (node (lf 1286293) (lf 8855121781696298680336) (lf 1286293) (lf 1286293)) (node (lf 532543) (lf 136351925076026) (lf 532543) (lf 532543)) (node (lf 2040039) (lf 129755190755416) (lf 2040039) (lf 2040039)) (node (lf 3309861) (lf 801734195918815274) (lf 3309861) (lf 3309861))) (node (node (lf 103914386186381) (lf 10200907800) (lf 103914386186381) (lf 103914386186381)) (node (lf 5973286921) (lf 136355548954736) (lf 5973286921) (lf 5973286921)) (node (lf 8255332403) (lf 107756703383560) (lf 8255332403) (lf 8255332403)) (node (lf 3277139) (lf 990902974870650954) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1335443) (lf 878301993096364056) (lf 1335443) (lf 1335443)) (node (lf 90068884532266470469812234) (lf 7896107269240841109532) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1108007568553951430) (lf 1004413777510744084) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 114852675792889672658419772) (lf 9002893890470824935436) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 3154255887) (lf 963880284506996808) (lf 3154255887) (lf 3154255887)) (node (lf 93696104730989123407855638) (lf 1135030259721961516) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1153045214564941984) (lf 12818513976) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249018049) (lf 882803388063301668) (lf 17249018049) (lf 17249018049))) (node (node (lf 14429905047) (lf 95667175669776) (lf 14429905047) (lf 14429905047)) (node (lf 17248559265) (lf 123158187999296) (lf 17248559265) (lf 17248559265)) (node (lf 16040960235) (lf 882782497342062600) (lf 16040960235) (lf 16040960235)) (node (lf 3522863) (lf 990885382684606506) (lf 3522863) (lf 3522863))) (node (node (lf 270363) (lf 8855256894083166552088) (lf 270363) (lf 270363)) (node (lf 8634058124478159274122) (lf 9298276029010826690656) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1675405039932162148) (lf 891820483057057800) (lf 1675405039932162148) (lf 1675405039932162148)) (lf 3244381))) (node (node (node (lf 13221666949) (lf 819744752848519196) (lf 13221666949) (lf 13221666949)) (node (lf 33538124849165) (lf 9150593952646429409308) (lf 33538124849165) (lf 33538124849165)) (node (lf 1794139) (lf 107758515421220) (lf 1794139) (lf 1794139)) (node (lf 9445872513900345131228) (lf 81367618863124) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10035172900632860393480) (lf 16913031292) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 94905178124558541550600218) (lf 9150422830154240180278) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892547) (lf 909834889686761540) (lf 1892547) (lf 1892547)) (node (lf 3457287) (lf 990895278289027108) (lf 3457287) (lf 3457287))) (node (node (lf 10268885140) (lf 8265042144118633463824) (lf 10268885140) (lf 10268885140)) (node (lf 13490495621) (lf 123158724870216) (lf 13490495621) (lf 13490495621)) (node (lf 139104396091627) (lf 1098959680723648520) (lf 139104396091627) (lf 139104396091627)) (node (lf 3408193) (lf 103359999082552) (lf 3408193) (lf 3408193))) (node (node (lf 1237135) (lf 8043681219631762702360) (lf 1237135) (lf 1237135)) (node (lf 5302198289) (lf 107764957872136) (lf 5302198289) (lf 5302198289)) (node (lf 8121147479) (lf 666609713080860684) (lf 8121147479) (lf 8121147479)) (lf 3375473))) (node (node (node (lf 9740205143287027277830) (lf 1335340) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1433745) (lf 900822184887795756) (lf 1433745) (lf 1433745)) (node (lf 53332555816989) (lf 134155384815652) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105595) (lf 1062930883168108564) (lf 2105595) (lf 2105595))) (node (node (lf 12013756563) (lf 1117015865977405536) (lf 12013756563) (lf 12013756563)) (node (lf 68723570860077) (lf 9150512902146787754038) (lf 68723570860077) (lf 68723570860077)) (node (lf 2007269) (lf 108858027212870) (lf 2007269) (lf 2007269)) (node (lf 3293461) (lf 93462246801446) (lf 3293461) (lf 3293461))) (node (node (lf 14698111115) (lf 9298275985030361579536) (lf 14698111115) (lf 14698111115)) (node (lf 127008023109831) (lf 123159127523406) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943791) (lf 846770192460890120) (lf 16040943791) (lf 16040943791)) (node (lf 3293511) (lf 134148203937848) (lf 3293511) (lf 3293511))) (node (node (lf 6510092321) (lf 9150548914451132366872) (lf 6510092321) (lf 6510092321)) (node (lf 14698602707) (lf 134153237331976) (lf 14698602707) (lf 14698602707)) (node (lf 66528440393817) (lf 1098955282677268492) (lf 66528440393817) (lf 66528440393817)) (lf 3473785)))) (node (node (node (node (lf 1106053) (lf 89619861700624) (lf 1106053) (lf 1106053)) (node (lf 1315106069256880132) (lf 8264979100320919928860) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 134155184144532) (lf 1062926485121916940) (lf 134155184144532) (lf 134155184144532)) (node (lf 16846315707) (lf 846753699786588172) (lf 16846315707) (lf 16846315707))) (node (node (lf 9887580933094851559428) (lf 1008913531397734458) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12685041813) (lf 14630469676) (lf 12685041813) (lf 12685041813)) (node (lf 778319) (lf 1062954526829281322) (lf 778319) (lf 778319)) (node (lf 8658034801) (lf 5905891364) (lf 8658034801) (lf 8658034801))) (node (node (lf 3691192343) (lf 9297861653864642740240) (lf 3691192343) (lf 3691192343)) (node (lf 1581247) (lf 9298167921729048674362) (lf 1581247) (lf 1581247)) (node (lf 16711983305) (lf 134155384815704) (lf 16711983305) (lf 16711983305)) (node (lf 3326247) (lf 882798990016839722) (lf 3326247) (lf 3326247))) (node (node (lf 103914654638221) (lf 1080947480969183256) (lf 103914654638221) (lf 103914654638221)) (node (lf 12175328519692063694914) (lf 8265123242996786741326) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16443662547) (lf 5906038792) (lf 16443662547) (lf 16443662547)) (lf 3424599))) (node (node (node (lf 872488965) (lf 10939990040) (lf 872488965) (lf 872488965)) (node (lf 129205167022219) (lf 113260167282716) (lf 129205167022219) (lf 129205167022219)) (node (lf 9076798001593970114710) (lf 1062954525352886292) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067245805) (lf 990868890010189836) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 5301985295) (lf 14362001443) (lf 5301985295) (lf 5301985295)) (node (lf 1107989974220161174) (lf 7084369475098456277038) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 827459) (lf 129749620613176) (lf 827459) (lf 827459)) (node (lf 9482761497348356702400) (lf 107756703383588) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 48929945346069) (lf 9150404794865009737744) (lf 48929945346069) (lf 48929945346069)) (node (lf 614467) (lf 8265069192104676802624) (lf 614467) (lf 614467)) (node (lf 16040943819) (lf 1098955282677071880) (lf 16040943819) (lf 16040943819)) (node (lf 3359031) (lf 846774590507515954) (lf 3359031) (lf 3359031))) (node (node (lf 778263) (lf 9297996766251510611992) (lf 778263) (lf 778263)) (node (lf 43435743043599) (lf 76972189384712) (lf 43435743043599) (lf 43435743043599)) (node (lf 16712114419) (lf 1098986069003108360) (lf 16712114419) (lf 16712114419)) (lf 3440993))) (node (node (node (lf 4764803079) (lf 13087506460) (lf 4764803079) (lf 4764803079)) (node (lf 11068532865973856059428) (lf 9298275991627431346204) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 104576584825607806998102042) (lf 115461539381284) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 9445872510601273245884) (lf 6936741465019331723284) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1204243) (lf 1008923975214694486) (lf 1204243) (lf 1204243)) (node (lf 138001394393259) (lf 8265006136212335362102) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925283) (lf 1004418178778546244) (lf 1925283) (lf 1925283)) (node (lf 3260681) (lf 909834881834975268) (lf 3260681) (lf 3260681))) (node (node (lf 3959660571) (lf 119856431841296) (lf 3959660571) (lf 3959660571)) (node (lf 56630687899719) (lf 8265069196502723313736) (lf 56630687899719) (lf 56630687899719)) (node (lf 138554573168874) (lf 3758391304) (lf 138554573168874) (lf 138554573168874)) (node (lf 3522881) (lf 891820483057057848) (lf 3522881) (lf 3522881))) (node (node (lf 1826959) (lf 9298059816646293913624) (lf 1826959) (lf 1826959)) (node (lf 7584096329) (lf 122608834625544) (lf 7584096329) (lf 7584096329)) (node (lf 7986667575) (lf 666609716570521612) (lf 7986667575) (lf 7986667575)) (lf 3482023))) (node (node (node (lf 2885787659) (lf 138549404860460) (lf 2885787659) (lf 2885787659)) (node (lf 1974465) (lf 1116994970222805036) (lf 1974465) (lf 1974465)) (node (lf 1567305453124927516) (lf 14965735462) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 2105535) (lf 7453331363877431509012) (lf 2105535) (lf 2105535))) (node (node (lf 1220629) (lf 1135039058432458864) (lf 1220629) (lf 1220629)) (node (lf 68723839311901) (lf 9298167919530025418806) (lf 68723839311901) (lf 68723839311901)) (node (lf 16443547845) (lf 111063492919370) (lf 16443547845) (lf 16443547845)) (node (lf 3490073) (lf 103358120001574) (lf 3490073) (lf 3490073))) (node (node (lf 51129237069845) (lf 7084252369413516525592) (lf 51129237069845) (lf 51129237069845)) (node (lf 8486466154191170060422) (lf 119861129461846) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8855513644349823500462) (lf 93464394285064) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3244363) (lf 8707746011679214305340) (lf 3244363) (lf 3244363))) (node (node (lf 15100813469) (lf 9298167903037351002136) (lf 15100813469) (lf 15100813469)) (node (lf 14698569875) (lf 1004384090159480844) (lf 14698569875) (lf 14698569875)) (node (lf 113643749955258445950812216) (lf 882782497342275596) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 3219847)))) (node (node (node (node (lf 1597573) (lf 10939924496) (lf 1597573) (lf 1597573)) (node (lf 10846928735012479320070) (lf 7379562406379015110684) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 103367511432038939215151174) (lf 122605478903828) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9298289549712696230074) (lf 1062926485121597452) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 86321394720901) (lf 981890282822516800) (lf 86321394720901) (lf 86321394720901)) (node (lf 12617924756) (lf 16912449580) (lf 12617924756) (lf 12617924756)) (node (lf 1827023) (lf 1004423675128807474) (lf 1827023) (lf 1827023)) (node (lf 8657969217) (lf 93462246801444) (lf 8657969217) (lf 8657969217))) (node (node (lf 10268893331) (lf 864770297587662864) (lf 10268893331) (lf 10268893331)) (node (lf 1581121) (lf 8043681241621995257920) (lf 1581121) (lf 1581121)) (node (lf 2040049) (lf 1099000919389798492) (lf 2040049) (lf 2040049)) (node (lf 3375405) (lf 1062942977796014122) (lf 3375405) (lf 3375405))) (node (node (lf 121508719730837) (lf 7084333434206809341976) (lf 121508719730837) (lf 121508719730837)) (node (lf 129207314800843) (lf 9298239990318203011150) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846315731) (lf 882808885621522440) (lf 16846315731) (lf 16846315731)) (lf 3211609))) (node (node (node (lf 1409392645) (lf 1008895936929988632) (lf 1409392645) (lf 1409392645)) (node (lf 1053944578863022218) (lf 131951865233436) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 66526426882121) (lf 14965588004) (lf 66526426882121) (lf 66526426882121)) (node (lf 141304224719085) (lf 9003074034455920082956) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 13892722831) (lf 14631329882) (lf 13892722831) (lf 13892722831)) (node (lf 66524279136281) (lf 105564793733166) (lf 66524279136281) (lf 66524279136281)) (node (lf 106994141370981130044981282) (lf 882810542942093372) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227907) (lf 120952453529636) (lf 3227907) (lf 3227907))) (node (node (lf 48932092846101) (lf 105562780467216) (lf 48932092846101) (lf 48932092846101)) (node (lf 1663171) (lf 8855446067257749012544) (lf 1663171) (lf 1663171)) (node (lf 15772246187) (lf 81367618715656) (lf 15772246187) (lf 15772246187)) (node (lf 3277113) (lf 9002902918560800620594) (lf 3277113) (lf 3277113))) (node (node (lf 1319063) (lf 8043645190834743672856) (lf 1319063) (lf 1319063)) (node (lf 131405532717199) (lf 12818087944) (lf 131405532717199) (lf 131405532717199)) (node (lf 16980582645) (lf 1098987168514752520) (lf 16980582645) (lf 16980582645)) (lf 3228003))) (node (node (node (lf 13355835527) (lf 1008895937198424092) (lf 13355835527) (lf 13355835527)) (node (lf 11142328850567594852366) (lf 837769590141796396) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 120410684874907) (lf 14965997604) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056863) (lf 9002812830075578630164) (lf 1056863) (lf 1056863))) (node (node (lf 5570256915) (lf 1135024766928781398) (lf 5570256915) (lf 5570256915)) (node (lf 9224227824150620029082) (lf 8855337975369133785142) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876069) (lf 990899682979577924) (lf 1876069) (lf 1876069)) (node (lf 3244301) (lf 108857557303332) (lf 3244301) (lf 3244301))) (node (node (lf 6107389979) (lf 138548129792016) (lf 6107389979) (lf 6107389979)) (node (lf 98530627489893313900199942) (lf 9150548940839411433544) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584211047) (lf 111055640756232) (lf 7584211047) (lf 7584211047)) (node (lf 3227973) (lf 1062957271447273528) (lf 3227973) (lf 3227973))) (node (node (lf 2214830097) (lf 123155503644696) (lf 2214830097) (lf 2214830097)) (node (lf 1513271053890732104) (lf 122609640030216) (lf 1513271053890732104) (lf 1513271053890732104)) (node (lf 16712130743) (lf 765688905285795852) (lf 16712130743) (lf 16712130743)) (lf 3277173))) (node (node (node (lf 9597722763) (lf 864791194952532022) (lf 9597722763) (lf 9597722763)) (node (lf 11289920815357227327522) (lf 981890277923356716) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 16980353243) (lf 108864469516326) (lf 16980353243) (lf 16980353243)) (node (lf 2056383) (lf 9002893894868871446548) (lf 2056383) (lf 2056383))) (node (node (lf 1243008891726479364) (lf 684626311150501904) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 139101174472891) (lf 8265006138411358617658) (lf 139101174472891) (lf 139101174472891)) (node (lf 1958119) (lf 115461539430482) (lf 1958119) (lf 1958119)) (node (lf 3359007) (lf 129749620293670) (lf 3359007) (lf 3359007))) (node (node (lf 51129237020685) (lf 8264843990133075312664) (lf 51129237020685) (lf 51129237020685)) (node (lf 48933166964805) (lf 138552827412566) (lf 48933166964805) (lf 48933166964805)) (node (lf 1974511) (lf 97860293378056) (lf 1974511) (lf 1974511)) (node (lf 3178833) (lf 8707854098070271393852) (lf 3178833) (lf 3178833))) (node (node (lf 15100813457) (lf 10469343260) (lf 15100813457) (lf 15100813457)) (node (lf 14832787605) (lf 860280996711710732) (lf 14832787605) (lf 14832787605)) (node (lf 16712130805) (lf 765688906225369100) (lf 16712130805) (lf 16712130805)) (lf 3441021)))) (node (node (node (node (lf 1597575) (lf 1080953530431176720) (lf 1597575) (lf 1597575)) (node (lf 32438747504683) (lf 9150449837458353291292) (lf 32438747504683) (lf 32438747504683)) (node (lf 135804116164807) (lf 882810540257738772) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329366109) (lf 9002857861673805905932) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85771571798154) (lf 1135012670153392192) (lf 85771571798154) (lf 85771571798154)) (node (lf 134153036513428) (lf 1117010363385823276) (lf 134153036513428) (lf 134153036513428)) (node (lf 106390194929471084095537184) (lf 122608700391480) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 17249050849) (lf 93464394285092) (lf 17249050849) (lf 17249050849))) (node (node (lf 12282159251) (lf 1008885487811002384) (lf 12282159251) (lf 12282159251)) (node (lf 11806492703664705601568) (lf 9298059838636526469184) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1925227) (lf 76968229961736) (lf 1925227) (lf 1925227)) (node (lf 3408175) (lf 8707709972986590625834) (lf 3408175) (lf 3408175))) (node (node (lf 8117414157133615939732) (lf 7379517368183718068248) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1053962173398212802) (lf 9150593986731289870426) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 2007157) (lf 103359999082504) (lf 2007157) (lf 2007157)) (lf 3490139))) (node (node (node (lf 4630683653) (lf 1116999920173121560) (lf 4630683653) (lf 4630683653)) (node (lf 59926403964965) (lf 8855364982673246896156) (lf 59926403964965) (lf 59926403964965)) (node (lf 53332287234073) (lf 12818251812) (lf 53332287234073) (lf 53332287234073)) (node (lf 139104664527069) (lf 882786895388770324) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 13892706439) (lf 16107724912) (lf 13892706439) (lf 13892706439)) (node (lf 1531963) (lf 123156980039726) (lf 1531963) (lf 1531963)) (node (lf 1876163) (lf 105015977639996) (lf 1876163) (lf 1876163)) (node (lf 3318163) (lf 891816085010481188) (lf 3318163) (lf 3318163))) (node (node (lf 84628054252200188107210760) (lf 9150449830861283524624) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1459205866317692932) (lf 9298276011418640646208) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 13429788193594314408036) (lf 909808493555515400) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3506491) (lf 9003074055346641010738) (lf 3506491) (lf 3506491))) (node (node (lf 1269911) (lf 9298023787849274884120) (lf 1269911) (lf 1269911)) (node (lf 1071978770998018190) (lf 122607492284424) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2072821) (lf 129749620555784) (lf 2072821) (lf 2072821)) (lf 3178861))) (node (node (node (lf 9739988966106397196292) (lf 1134996726765027356) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 16040452239) (lf 1008906378532012076) (lf 16040452239) (lf 16040452239)) (node (lf 9224371956933029609626) (lf 129755190755364) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 974959) (lf 909808493555810324) (lf 974959) (lf 974959))) (node (node (lf 12013707411) (lf 1135026963804553306) (lf 12013707411) (lf 12013707411)) (node (lf 35738222026797) (lf 123157516910646) (lf 35738222026797) (lf 35738222026797)) (node (lf 7852564549) (lf 1062957271447494724) (lf 7852564549) (lf 7852564549)) (node (lf 3490065) (lf 134148203937828) (lf 3490065) (lf 3490065))) (node (node (lf 14698127515) (lf 8855446040869469945872) (lf 14698127515) (lf 14698127515)) (node (lf 127007486189767) (lf 9298239987019668127816) (lf 127007486189767) (lf 127007486189767)) (node (lf 7449731119) (lf 134148203511816) (lf 7449731119) (lf 7449731119)) (node (lf 3162439) (lf 990907372917112888) (lf 3162439) (lf 3162439))) (node (node (lf 4362346521) (lf 8265069170114444247064) (lf 4362346521) (lf 4362346521)) (node (lf 12470404365078690807826) (lf 122610311200776) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577781943) (lf 891789696731217932) (lf 16577781943) (lf 16577781943)) (lf 3375481))) (node (node (node (lf 11476787339) (lf 1008906383028650038) (lf 11476787339) (lf 11476787339)) (node (lf 12282388627) (lf 1135012667535654956) (lf 12282388627) (lf 12282388627)) (node (lf 15101304989) (lf 122610311200806) (lf 15101304989) (lf 15101304989)) (node (lf 1958111) (lf 1062930883168370708) (lf 1958111) (lf 1958111))) (node (node (lf 10537345173) (lf 83572547584016) (lf 10537345173) (lf 10537345173)) (node (lf 12953559197) (lf 109963645616186) (lf 12953559197) (lf 12953559197)) (node (lf 16577781959) (lf 1098993770618060882) (lf 16577781959) (lf 16577781959)) (node (lf 3178789) (lf 1062952873400696870) (lf 3178789) (lf 3178789))) (node (node (lf 85837127663781805736280084) (lf 819738698689380376) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 48933166964745) (lf 138553095848026) (lf 48933166964745) (lf 48933166964745)) (node (lf 1990771) (lf 97862440861704) (lf 1990771) (lf 1990771)) (node (lf 3342673) (lf 1062957271447437380) (lf 3342673) (lf 3342673))) (node (node (lf 319523) (lf 6715398554930970476572) (lf 319523) (lf 319523)) (node (lf 16443482309) (lf 882810539720867852) (lf 16443482309) (lf 16443482309)) (node (lf 8389615707) (lf 765688908372852748) (lf 8389615707) (lf 8389615707)) (lf 3359103))))))
set_option maxRecDepth 524288 in
private def p24615 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x199225bc7b9096d1ed63db84b68dfb1ed425b46fb8f7a12da37bc7bb096d06ce37d81b28d8f1bf40d946c58dee06ca02ac6c500a91b063638054801b1b0400646bd8d7a003235cc6b900191ade35b800c8d631ac400642c586120b12163c309058d113e245844e8897122c2254417891a105a20dc48d083510662468418883b123420e4391865e0e421cac32f07290e3e197838e87c70cc41f1449f8912127a822c1e72095350e1888d42895312442545041861e4102818c4952061410e1029044a05f0c448214fe98d323fa2803c525205d3ffe19b8ffea0030cdc8004ff58b36401a7f9c3371fe53efe1958fbe842313741084fe583de3f927f3c3091fcd3fc619b8ff49fc30cb47f041a5866606927d6c3331f593e662498ff081bb0c4406e447b88f63e62131c31504c50f0624b83c0846308141184235840a08d2119c20504650d2e199834a88b3124c22c43a7866e0e9a1d0c33707410e7e19b839e8777125c1dd43b9892e0ee21dfc497077d0ab618982ac85630c4c15842db86220b6a16ac31105a90b4e18882d2846f081411b43f186720fc21b7c33506dd10be24a842e885b1254216442b892a10aa155c31305550abe18982ae851b081c1464239840a08e21b8c33506e10db619a836c86d30cd41b4436b866a0daa1d1c33707450e9619b83a4884f12542134429892a10a2194c30f06511186249846088bb124c22e445b8926116a22fc49308bd128e24884a28943124425044a78922129a81dc20520753ede24a8fb69f870c4c7e1505984f2405c07b46ed8fca1bb282bc10102851be637c81b2a0ab034c53750538fa6169a3c8c7b30f211cc63f28730a0a3169c1a1875b0fb1413e0688a6ea09b1b9c3ec40bd817a02e4015434386560d0a825c4890d32127a252c47d09491bd63a886f4a08f079c8234d438c160b5208dc31302360aaa3d7c7af0fc71f943f14d2ba09634ac0bc817b1a3934ae6a181751a55412e69c8d2502ee3682824c7290ea529be195803f01ea409c1a149fd94de287c50982df13f9411e2448699093e3fac7cb5045866e14dc26a4a6fa08a29f41708a6e9f4b010c7d242d786220b5a0a0c1bd0396050213cc20304f1411617282eb15f5410e30582d6a0831a8419446d18f561b4216cc31105b140fe188860b05b140f60ae81a0a07714dc04382368ad715ac2b384d4844f0804037822689531aa425450399286288c0468a8096ab110c5aa4b5b887610d421c8b5aa06f40dc09d81351b9540de70981331b9d40d66b28e4d026a3c52819cb7b171211945c05031823a10aa817c20100ea089a1a2c4db06891d6e3d5875aa05b06d40df8148a057034c01e8fb920533ecc07a46e78f561b9a813c75d0dd31d0c37450258986131430b43bd892202dc1de5023861e1ab40fc8328a0431ab425347c98ab60c3405382568d171fcc3fa87c8863f1a2c18381e705da0c7a80fc68d06390d0619584db068140760378fd6a03713643108544a0331374291820100de084411287110dfd405e39486e0a02b3fdc34d8682a0270cd424b849506e1402e356900aa02304ec09a8e5a8103098c04080c10745403e03a82248e531fb4394500d952214f45c2500b892207e42545009816e03320a5c14b09c213747c0414b9da6136476a4147828e06dc0a5500781d60fc2153c30b054d401636587549fd30c1c7f45003806a0d02800c07d07413ffe0af815b07413ff624a8553005605640e84ffb87aa0f244a5471d90021c727fcc1bb039a0332378c7f50de13fde303860509a9028e297856e813f027c00880a29feb01f41d14f9d892e03047ce4ff380fa0e927f8c60d07da11727f7c53309a93fb6272852b0a993fae3a687b18f661ec27f4c1e70641036e02180db00553f9e301815705893f96248847f09490696023834a8347068c0da81a49fc7034407b4fe189ea014c1ad4fdf841a3f260318fc18e021b2e3f786ca8d7f3f2438386bf0eb613a47a9832b1d6a01047e04fc989d23d4c7e48eb49fbb0664050420f83fa083a7edc7c10e053f6630f85449faf00bc7eac0c501210cf6195833c9fa7187c2d4421183fa00e412582109fa314842a14fcf86560d127e6c3410a8a1d5c3e0c7dd0f813f2e31085a89f9301040fe84d7041d3f1e3ad86bf1f8b1c1c10646bb8d761f5c2d44fc38bc2049c1574fc189ae0d123b5c76b0fda1d4a7dfc4df007e0d127dec5790aea1a0a7ddc0d301ed3ee627082109f6f1784093842a9f6b03dc7d9c7050dcb1f143724fb181220f342a14faf8bee17e43414fad808a0d2a7d5c1110b8e04fc7d4c5f31f4f1bbc3d987e89f4b01ec04c4fa3892212a27cfc3371f3d3e8629085449f3f14dc04383a281bb184c16a40db81ba036c0e84f9d8ada0ef2327c2431d41193632686670c9d3e6e02c802a8e1f125c1de46c38d861c3a3b3c7ab0ecd1d7e3f6876a8d671acc3af47118fda1c423c3c6b50ed91d8635d87868d6b1ad43b047738d7e1dca385c7ed0e151c4e3ee87128aa70484092802a8a9f154c25d854e8233048c08f802a822f046408b802a9f3318240af845c9f2f0c1c18f40c7811a031a7cac9db170610d45ba420d83fa08327c9c66f0cce057416b4f91968e0f544a14f8f879e0f145b3433f86560cfa7c6cf8d1f1e00bc0198dc69f1f3e3469880391a393e360188037007a347a7c5c1e70639) (q (ReplayFast.packedGroup 6 0x30d289bc0f70b52186489b513985d22992557c313062a0c3c4cbcaaf056e265a888cc3522524224888513782d60c441878179060a31c2897c0f518da04dc63d4c6b8b0644bc635513581a6034463c8c6b22670c4418980eb81d6166c14651318a561522897c311062615fc2c0828d01d631e2896c20f0d761c12895c209224b449404851278c32152259ecc35049208ec8934ad1967a0adc568512986220c548904a6194fa0acc5305127990231a4844c311062a4222826c0f5209a169a892c6d70e05448e1c28342a24301ec1184fb3807a03d47d9820ea23f0104873511d89f60dba88dc58901b20f8288cc13701e9445e337867d0bf544563e285a6a22708342d387c50e094446640824b17e9443e0818144a21b0c2430087b6a21701047e3833c8b2b16642ca5109807a0822883c4ef1f594416334842ca20706e43875101837e118287fc03309c243f603290fb9f82083a87cc04d006a0194802833e9f3707440728f9aa1ef05a430a845ca1eb1a6c879c5b70bf543c635285faa1df02c4059802aa01f11fc352900e8fdf053c30082c483f307e43f750ed8d4a3e8a154c5cf022a0aa2875c2f1043e422a874c2750b3e0a7a873c4e3068540362328b7c81b701ec10280da947f0f3c1e18a3e94570f245154b9b8e72422a5adc2b7021e17241544b55a01a2e024f2cb5513da272421b89e496ab2d6c5aa8b9a96af2a9454284431319279e4f38b56a1cb05e40bd8dce93cf10fc4f3462d8a7a18b2871c127085d2d5e8718b5708822712871c433086a27324f3c43d0862279a074c4411f29039607480e503a141be0a8906ea1c30f9c21350df81fa00aa84bc0bf0ac2425a86ec15d05b1436e02e90948d2b1a5429e85ff08ca18aa84fc1ed20812e5611a8565213d2e461e48b6a92b325645d1896507962e524acc95907aa0f345c8495992c20f244ac50d98ada03041df50d785be41c610f9070a1ab0b1c8688f96a1a7079c810c21f05be180c0ab9021058e434639d8746a1972e1c8658b828e2f156c16f821f04a21c5c38d871d0e96095c0d4904aa1270bf484950cf83ce4082866c21f05be094438b871b0e3a1d2c12b86551f2d432e1e78b4aa1931d1419050c787ce10aa862c535046d1cce2ff862a8ddf1bbc39950b3a16605fa861c11f05554306093842ca17f0f9c338845ca163087c3e490b1058d42f60ae819ea177199c33590b988be42de0e0870ea16b1bd40c050b38de61cfa858c73b0e3d42be0e0845ea15b0f9c7db50ab812242a636e875ca14f07ac80450a583de128a851c1f70945428637687490641427e29b870ea13b13fc1b7509b8d52128220ac74302a217fc0d98415089512960fb84a4a13309c42a7509786c20efa83ccf9703021bcc3a64ffda0f20d0a0adc0971ff905660ac815b00554256087813ea127057481f50918a8a1b743e1508f8bb21a0a2cac5950d05157e2af8256a11b184c16c44a58d3e1292835c2ef20d5422e0a78601058d42262968232a10f1aa47f250858d1a420e7cb862b21031f5c3a3507f843e0b1a240c69f090104060808146a0fb1914250507b841e41e6384875ca0ef046415850758b9e045420e50738086026a145c60f02c20a2c16d46f18de21be237ac6f50ff941c60ab906f8c060b1a836cdff04963ca2835c68d1f2d41a60af845ea0cf0704066506582a211a4831c5ff089941860f7847f0945417e320840ea0bb137482dc24b04223f6c2a24fe38f8e1c7439c8fe304ad415e0b4861508bd414e1ae83bf0cf210b2828c1d920971a5c7cb502b83ee3e8a240c481201d408634c8f96a03f006411b501d80fa02823e8c74f0fa140660fb84a6a01f07bc25350038dde1d327f1c1ad058d3f7e3b087589fb31e048294fd38bfe112a7e6c1c702913ee60d987ba9f5715841df4f8b89be41420f4c1e920ad202e1ae842c901318a426c862a900f0cac7e64081866e0202402c0331fbd200e21d8faa900313647e947f589c23f2a3f9c4d91fb1031e0eb80c6894b124425247ef892240823f6c307203d1f960fe902a868b0cac1a247dd849640623e7c32b20051ece292900e8f57091480e479f807a3ee21adc03f1fc508260fe820886430c1c1904257861a095a112c20104490cb6196835a85530c2c154421b83fe086a10cc1ff0431085e0ff821684b30c3412c4393865e0e4a105c1fd041509ee101827a84ef080c13b4751860e3e2a18ec30706390c6e183831a86330c1c18c43e186620f821abc32d06ad0d66196835887bb0cc41ee43e586620f921efc33107bd1136245844c8d8f1d44363474f8ea21d3a3a0c7510e811c9e3a8872683671ecc0d946f38f661bca3a1c7b30f3d1b7e3d986de8ddf1ecc377400d8e860032384c7430e111b763a186dc8da71d0c369472d8e861cb235ec7ab0d791b6e3d586da8f131eac3c446c18f9e1b023e6c7cf0f991c8e3e787228e371f3c38d478f8fca1e3a3ebc7f50fe51e6e3fa879a8e771fd439d47198fea1c623dbc8010f6d1b1640086c48f1b20043c6473990021ce2397c8010e5d1f163e287d68f531f143d447378f8a1cda3d3c7dd0f4d1dee3ee877a8edf1f743b746d78fba1b5a3cbc7ef0f2d1de63f787788e6b1fbc39a46fd8fda1bf2358c7ed0d611e063f687808ccb201c33247ff901619923dec8030cc91eee40486648f73201433247b78ffe) (ReplayFast.packedGroup 6 0x91411350798c16192282cc36f1b6d40a68148210a09317848715017807200cc6934fcf9fbe3f3a627cc4f041d3f1e2718041041d2b160398fb115893efe188830f226d2b160398239167a324c5ff8c1f158a33fe1518c9c958b034401e8c6d19c2334467f8cb71f7e2b141044fbf81a21bfc38387290dce09e407b858902f2332c1fa8cd699ff00f40688c6d19c233fc10787070dce03d409b8c9c99ff137489f8cdc98db13842c1820f04f2313e39486fe989741ac36287449887076483c4a718c8229c2563c0d9158d30ee7e38fce958f16241f14ac5847644a464442bb85460aea557c13500c929c6275852b0aa129be3a787ea8e5b09ec39686fa8a831a4c19044af85de29c2039c239188a12bc61f405183fe01cc028800c895f30ec59e82a317e219dc0e184af095a136c26f8c5f18c615045378aaf182a0ff4627840301b2316422e827917ea1cac625878908920f8a557c0d1007e03d480b827894df45cc61c8b3d05460c44189830f02560ae45578ac5043e29622a0d17318720c4418785410582310c3208305052a05ac60a80d1007e41622a0c311062616f456344af987612bc60a8b3d054629bc631854118da313a2a0c583167a0a8c06c854094df2cf415183fd189e03645374c6d98c619bc0dd83130cfa0fdc62c84a718aa17ec2f4849b15d9150613c87290fa61502537c3fd189e31542c4838104f2412419e45418b4e17a462a44af987603448a28a6f0702315211cc311062615042578c4517e208e463182930b2230541468cff002600846368099167a030c7ed8bb6990b01348af4c6d982a00fc0b580f70dca1d647e742398a8212bc5f88c450472454c60a831106260a3400980cf0042321401f86e501ee05ac05042398472317c26584bd0fab15ec2a64239899608e461c85232266313c2c08c6d182a0a3c6218621048616a43ea87c1203531b68998c4f0b023efc3ec85a90c320c4418786210c3e310c6368c589f7f1d6c7df4c858eb23efa257c541095e137c62244af8a8244cc1888313188a318c2c8828d0526033c6278c15007e136c25684af167a07fc5f88c5f187e45cc61c8c850dc21e041f1844717ea312c03a86b1009a2eda642d14501e915062a084e309c213745ff8ce119ba0a441499173193a32dc60f8c89007a33fc11d91090e0e1b9c07a813719a115066428540a2fb004c010809ca2f7004c010809a990b01046424cff819e33fa8bcc013004202828bbc6450aa13f6e026838322bd15062a08bff183e3f6c061803d167a327410787070da22f1c026813300bd3f6e7e58cdd062a0c3c8948273191215c411f85231fb53f2e18a830f0af609ca5e2c5811f951506899829322a615fc265828f178a2ffc6658ce1193a32dc11c8331191208ec10586ff0e0e1c1438186d10f8a1f045e3803322ee32dc11d8ce1062a0c3c13985710af6150466e5177967a013438583110626030c02f917722f20acc15c8a5705c616928bccb3d03fe0c44189830f14b22994111c21304461bf28bbcb3d062a0c3c10b82b314a1150631085230a812f160208bc517cf2ef43ed4995856a0ae44ca423986220c5411c4bc5a2a615fc1498bc50082083c383875b0686169c1c18be6978b010410787070eb617941479153097a15fc262829306860dcc1c18be7178a14743fa857b17c145d60268064a2e70c4418a852d04711fce29187f2a2e308fc5fb4fdb8416150e7ed8542a2df150c8a0d1410f8545b618a830f04e545ae5ff823d191145a6019820c980b1b6c7eb4bf797ee44ec60247878f0e0e4a8b3c0d301e9459609d90fea2c718947d049138566244a8b0c19301412b2656482b7163933fe0698311062644cc146859119fd331e0378071191244ec663515f806a0d0c8028062a2bb0adc15c8a58a2b7130c2a451598972130c2a651578542454c14c515580662f1a8a9c3110626454606f828ca29f3e9c09e514d8a563fc28a5c04f00c9452601e813321f93ff60208ffd041d451e027813300c945160998bb6847301ec11c514380de02428a0c709041944ee1888315226b14dc0438238a25f3e545b880e913a544462928392a193276c63ecc7d15c53e562088f95086610ec4eb50078e5e43227e0c449146531f615982b7165531ee2208b98865b0cb425983e098f31d843b249619f8201924adc43b0882256a4aec95d121210d44b04c779f820832639c2c5200d23e647c82b511f530d635e8706983319dc0e183f907fe11725fac52b1fe52cf65fa8c19186a31cc33781bb167a129c63e81c90cfa44440d283fb18f631e4215849b16e2104c1c48c76a22330d42748c729f4313741068fdb1f4141ee00c809a986b30d47d8c04109c6321683d8fce977b1c241074b3d986a2cf46428c7309c6010410687070eb62ef2642cbf508023062640c6ff0e0e1c0c3af86db0f823ec41c94bbd86860e0c5de4c7182760192635c4511fe531a60388fd697eb30d401e913518d631f45fa87070dce44ba5facb3d186a07f43cf913b19092cf661a8311061e2cf48888c7118d208fc11e8c8117ea44de3228c6d83320c12635cc35007a31b464284e1041e31b46428c6b186a138489a803d0e0e1c1437387c5226d31b689a8c35007a2ef489d87070dce03d40998c6ca27730d401e913b221230d426e8c81167a31c489fc641227b15ec2a7513b841e))) (q (ReplayFast.packedGroup 6 0x8f411282a90816169c12a87d30fb21ca43c086e704f60f8c1f08fbb01ea0afc2238411082605ac21c8435046e0e946b59039168e0dbc27e83bd06d50aa627091810b020f6c20582270e0e1cac3ec85a90c3209542a8827b0d7a0afc11b42559af236048c38d62844f1b9c3c480f508760f82112cd7f1ade08dc15f827b0e521f4c2d486190aa236fa0b8c02d09c246040fe85810f3e1f9437f87070e0a1c2c39487810dce1f141f183e11f7616a42d3848b022205c40b685ff0d0e171c21d8d7f04f609e418482b7027e1bac39787390f1a1b143db82a92116107412a84f30407014c10c40ad80aa0434270800d0b020d1c1a48047005a004400780ad041a1bfc3c083e108223504209911d1a7902b6125823d1a8a34cc2a68269046902ae2b8912680ab00340868011008e034c06c8d35015613842c0802d00aa0832055c247047a34e48c58d3280ab1384055400d821a1604023802d001a034c69884e100aa02ae38287c51a82169c2f48d3680ab1384055400d821a00342c08347008e00b400780551a6234fc0fe84e100e202b437f80aa815b130c28f83310f021bf435883e108220d548c940ab842208346a2823d0a5a34ca02ac10d001a130c28f8581068e003c02a8d5700e208543c2876f232e0e4a02ac10d00aa080c28f8581005a0cc42709181015608448cd90290dfe1c140b887290f021bf43e2827b04f20f8c1f085a90b4e180c08a82b70916187421d813f0b962e6c37540ab821a138402a82030b0200b4055879f0fca1bfc38387050e521e0437387c504f20f847dd85a90b4e0adc0b88687100502ae016810d09c246042c08349002208f40558dbb1b4636fc5f385a70bd20892055c10d001a00b42968d6d1ace0e546b886452279015611380ab09c20154056800d0986147c2c08347001e0cc43c587db0df60f842d3841106de0b141a8834f168215941dc42c5868e003c261841106de36d42968d6b047a36cc21d87e4844f00b405584e1177908966c88d65230e364a055c4c30b0200b410a878b0dd202aa10ac347001e0f842568d58815b07f41008d5d0a5a352a02ac4cb09860d1c0168013001e0f6c26c913700aa02b40fe8d4b1a9a3544164828d1ab23edc25688ae815b136428f85810662085405686fc842b00b437086ff01ae02ae07a80ab1a9d035e125879e815b015401684d9226e00342618581068e003c198878107c60f84208836f015a035c35883551aaa36c4089c24b09b232043cf40d780e235f46cd8d6d1b620b241a78afe815b122c3af83091fce180c0ab873f0e8602b435880711aae11340bb919a815b044c1aa8d551b62466c8a28171015a06ca02ac02d09b244dc28f85810662080412280d700aa1bf206bc24504021bfc3cf82151a9d015603782010e22089c02a8224801b147c2c08347008e00b400783310a5614dc006827501ae34c46ae8d4b01a61364122820100de44dc2c28227044a353c10a80550df908560238d31005a1b8407a80ab826e356202ac3310f021ac41f183e1022602ac10a83551fce1cec02a40d7801a09d401680470a6e14ac28f8581066207f427086650d7a034c06b86ff0e0a2ecc5d88d451a661c4437e87c504961fd43ee82270b52169c2ae86010d0e17143de873b05890036023800d0cca03640698d348ccb1384007802d068e160429585370d7a1c143e285a70b521a1c0fe851f06621bfc37e878109860f8c1f0848b082217fc1b787150b9635ac2098d6e8b97172c0fe806f0fba1ac4186855d022602ac10a83550d82199238acd731b6a01bc1aa86b08d7b084410684b7847a35ca006c00f005a011c1a385370a56130c28f8581066234c46ae8d4b01a61364122820100de16141128d59095a0f843c58761001a12dc10a8d48895b104420984ac8b0b130c28f83310e2a1c4c3c486bd0f6a0f842088355095b0dbc6aa410d805a011c6a380d31abe04346e290291b8204dc6ca410d821a36f46af81fd008e351c0698349005a0054008833306620f6c29583a5088e16143c083e3095a15fc8c084d51b4a46346ba806f1ac21ac22c2cd5f008e351c0698349005a1bfc37080f702ee370c8bf8208821b011c6a38d5f068e0d24016800f234637141ca8dc322fe370408686ff0411043603881fd01a60cc43c086b11ac204342569058821b0cc403880d303fa1ac438883951b8646948bf8be517d246041068da50e0e461c3738d7501ee03d411387b302e205b408680ab03661cfc2c28db6a34b12ac29291811aea461c6d2439580e2034c0bb844901ee1b843af8781072a12d41f145858b0a1624162505987c2104420990589b6f0cc43af87810d620e4c1f08d610752104c1b68db6a347357c016824b09ba320412591a189ba08326b0c4fb1ac2014c6db4fc58db63f12640c0710a4232028cfc4fb06d9460612391808db31b9436c519d859240ea8cdcfb5042146661b58d54a32f0ea41d5919586da35528c9c36f1a7946463c4872aa31f091c106518d8a5a461c87b8236a3170b2411b51878c8a461a8c4c1751f75461e2968550a30b15ec8c1c52d0a9945fe11e917f0a5a35d28c0c1751f6a08328bfc2470aa219146d24dbb83fa160406981771f761b8437287810e0a0f8c3cf8447089208f46dd8d730a6e0e928b9c071012145160388521072544de5e281750fb21b9c7dd50e38a46) (q (ReplayFast.packedGroup 6 0x46a614282d6a34f16bc8784fa79f4e28aa8d2c2810559468e53982b314b5466e19c8335084d29868ae8a60a3330624050519785020aba329c2b51b6d17d62a9842c8be317d432985f0a32b0fa4213519383e612a28c6c07f046946265a384431705461e23081bf085d1bd62ff81510c521bd40bf46f98e761be28c0c2ef13f145fe8a785ee9f870f1c545441b84fa3f0a08ac115083545de55282b714bd24761ea83c912391c363868202a28f06d422e4af185720acc5784a3f83d628fa89bc3c51515449e0df82aea233043c15350fd821e04f287dc3030c95017e87d805e85070a741418304a1bb0f1459750db887e110458e50c18b920adc2f950b586ba15ba54fc439153d427e09382b0840713d4101508b836e10b2841c1b71f453b367668766a103076417787ec8f371e6c3a34fc580723f148a1507b82a242d43994f7da0f63df41bf8f7ea0f70de41c28f84a0d70b2414e506793822c4c15c8b4aa0b30b241824ad796362b5c15989caa08b0be4050502f8a7a2cb2814c53d1699409e81383870702354a813cd5907063b4280bc16905b5401622089069f5317247d48d709feb2cc41e58b3684ab095418e4feb8d92018a7dcc5c9021e3ee27f3c00f20f53e564c6843313113b36220843b15391d9e4c88aa5086a2a7a386c70d0ece3f821bbcf951d9a354c1bb8d549d9b0dfc1c28ecc9f6b01e40c380a09f2b356476883791dad3dee54382b914e5370e15a897e9b8300c46a94dbd887a26126ddc199013d1d468228feb0ea1039607283f09b73040c1504db78b9217ca54dc3cb153536ce80287ce9b63057416b4d9b80f602726c0ca9714d20b8c53a4d7f85b243740b280a09afb07ac0cd427b8b06034413d4d7981ee002c0494d75810608d206cc33101b103a624c80e8900f136c40342c5886e0b12316c6890c5935c60ee90da81030c540404bb189ee2ec241ac1db10691ee627587b881af07f406b4d6d806e46226b5c1230561358e17590509ac3010480b47ef85d21fba6adc2ff213d35260ec906a8ea31a643a8447b892611ea424c2e305de212269fc0452039157e271855e9a7b137c891445188a20e9269ac5e1218134ce27b84f90d05328e2748fac98f711e463d42a78b920a9a63dc3e718e7057c22e4c3b80b20daa5f3cbe707060df47bd4be79b660dd46d54be5837e06dc0ce4bb18a4e139426a4b9b80ae07425adcb5b12a20f1c5b34b5b87a20f0c4a54aff95fe0f441e7895295ff25441e98b80947f125c05b81d09457077c09e483588ce127a419c833106a1352512c5e51f2a2dc422089d291a7234c21a88e493db159426a49a98ce61c3a4aec07b046d256e33586730c8d22be0f6832891430ad415989ec9007125451847fb8826446a3f9c58f07e11fc601e8fb5041d1f7627587d98a5a1ee23dec031228d1ee6320854a8f6b0c0c04f47b3807a083a3d7c0d3223114fe3e0853e8f430064050479f80f608d23cec2a315b91e36019804d21f91e262768fac8ee7124c24b90008e831124651472d80f602822c4c107013d036606c85890e591cae138854a8b4f16042d34715809a201237dc75d0dba450a37bc0d904f509e61d582788dc305ac30c84848d83013436046c79472119c5c146c1818a457a35ec52d0a951ae601c820c8ccb1124563435b8bd61f8c3dc427980a613d41ac410d83c21a4424f87af0be501462c186e909be0cac1ad80d10b52169c0ea8151021a09ec13c846908960ba4087879d0f421cc43a086c716b60144845461d89221254249843b18f5172e35d87588b8b09143f943a78926125c0438537074d161e1e489d88b0b125424983508abf010461d455d8b7e192a279c303089912b623289dc889b041c0cf441d815e157a1dec49509262dbc2328b7681e7409c07943958dae1b321aac69706350d4e840862886a30ce47fa434f8926125c1a4c52b073d0b162e3869305720aa619082558e921f8c2f942158c2a05a416c417185de0ba44d441138d1a17fc841410d8b0e180413d40ad85f640ba02aca3f14562892016c1b520cd003602a810d001a011c69880d30b020d1c008800f015a357401687890ee60f8c1f0844708220e946ab8d59228a104c1d49198805b02b46ae84d9008e34c40698581068e00b4008800f06621f6440085a71ab635640b88d5702261484038878b0f0a1d84374876f01ea451422183a911421ae437b84f106a646520b8c0d30b020e94223847307c61e2c37480f50882110c5a340ad808e34c40698581069200b400880ad1aae0e9422383e30f161ba47dd81771ab611dc2a8416d92b62572056c0471a62034c2c0802d072a356c6ac80ad1aa24624370878102270f8410a841309f63552056c34922ed0156006810d0b0200b40fe84e100aa02b48c0817104ea044c12a823d0f3e1bfc38387050e221e0437387c507c63eec2d485a702da05dc34385ff0c561fec3f887430e7231cc226411389c21604016801104221bfc38387050f021f141f185a7088e089c1d281fd022636e212ac171005a015408684e1015a46040068581068e0d2400882a904aa35bc11b82c91b3d0aa627087070fb216a430c85510d7a462c6d142558b021b9c3c482271f7603d41f0816b087210d481c8b4b168e08960fb90ec82e300b402a810d09c202b48c0800d0b020d1c1a480470022003c1ed81710496) (ReplayFast.packedGroup 6 0x1fce81d826286d7103c3f9840880af015c1b550d583c63e5a83dc4b922b51cee1b780570e1d1c7e0eb82f1011a41ea0d6c5290a9506a623e81f8834f0b7c10f86970ab6069c12b81a9035a43520d3c71f0e3a1cec3a282c7034e412a8eec1f321d930d60fe804d186a0822587cb0f23b9448e0189122978b13645e24b118a762c4244ec60b11390fa62ec83e8a32f176c8cb51a58bb6469288cc2b7223146562ec91949a7b00d469e48798c1e21e27cdc5e1213d3e5619a8f9a882b122c20a422781a6089a766c5bf05411d9e3b38ecd1f2948b61258e968df71bec1a150d78072435a363c6c716f9234e91688d3107948b691688370876233a916c441086620ca70ecdf91c3937ee6fd824b048a3a6a6fdcdfb047e3772801ca8b15220f245494df9a00637e28fdca7523f627da801c24d048609246eb4df99d32376c11f8df89d33092c74c4f8fa0063e3c1e18b68a457077c90d50039f1e2e0209fc13f20060c62914c6730cf210bc913c1bf08b93ff62718ffca4470e041c38d86a43f488c90f522583ee402290dd21b23f1488675c8e17047a3c5a74cc245049a3a62900d2212401488e8368e9f048a3782910c2450496352a90fcf291c6208f476e521d82221062505c04d23ad27e64fc8a0aa4371f448f652199392272a162c1df05892cc65988b48a22301d4888521789c247fa90ac9fb14f5484e70d8ec5047a3c6a690c23b1a4148461208d4aa41f13b48d5520d86021572905c0351f1548262c085a8a40f228c902c8b9079e22f2901c5651fe62bc28ecd1d916954806690823f1a3d268e15a89a2896f34b425b8d5ca3ff01347e4506d847e41b28fec04d23ef13747e451d19c8204cc75a4fc980663f2410751b98766028a73ace7502663d4a895ced31e4608ec7b74117822e0522879c23b1ee9435e037823d225541be01e8d3aa04313741074643852e190c14e4dc38a460914037909101212c4626d814a9417282c50d4af79aca08fc6a749fd93fa285c53982e515e5076e58881da959b0ae44eb4ac394c2260a391c66b0cf243cc3914a0b95ee0b9453c49fd93fa0bac1708a6693fb27d416f8a0a8e4746dc39149a5856e2b324bdca611b86264244ec2fb05b11eb644e897a8e4746e439185bf06060bec16e827104ce09b48fb86730cd6191c23189a508ee2c9c3d689b308822caa3d6c2dd05f60c0c0ed8b2716562ca4347849f0f5a1ce453a8ab714322bd4592821f20dd2696335867323ee191c231826704e209b423b8679134a1d1458890d713fa2b0c583ca950882261a561d1d108822df45839021158547464ea89ad2042266a4fec73913f9435e33c89a50e8a1ce482389fd95222de458190d7157d1c8e8fb89fc883b1cf4391841c83b7076c8e84e1d9c3a3c7c11e8ec8a3f70b841758a68a37319ac8154a6d85ca2bd24fdca6d13f60b7c508489d857222727bdc01500460282576c5bf0c8d27f6339866b2371269658889fd0d263e5a450c8a115da0ae44d248859ef62612413c827110947e634b8320a1bb138c8854b3187922d024d0c42d13c920ae15a82b91341209e41382b910552c6e57582b313d52c5686e8b1b079e0f2458a4b1b96360f0c59850dd966e437458c51f784e247d629391f389ca15328f8c107054147be5938b29079e2c4a8f2c44108862c62412c2b9056a2092507c7cd0ae527e68f28a0f05be27e28f6c6970ae547ae09a8e58a3d3264421f8a86a3cf1a5c2b987d1209529b617582e114d9479617582e114d53f1611e8fc4955306dc0e380cc93fb2c4455491e5015a27f4867904b174547964bd8aed219e0bac530899095530c6419086971551476622089c0882f171c20b4dbd96ae11046de4aa994960bac5544b91866a0ccc1c54b1183b6077c0ec8976961f2c3c17182ef141d2c3e58782e11491281e2ff815108d2112a4bdca07056625ea576c8a115d9058e0b191d8949f2e445c34885910a20fa509ca4f05c60bbc5094a4f949e0b8458850b589fa42d28f1c4431ae146ee8dd8b2ca3c32d6c4a1508b84fa449c16b493fa1163e8a497c5c9056a0952494c3d5165123e649788f905720adc494492f927e2424159892e98ef31dc0324ed79ab20df476b416d825605b2070c0e1080d461e1b0805a9b6306dc15846f78b061bda4b5c6730cf2461a44ec96f056a25aa413c82b056a209a442c89d056622124e4d1e11b6227228f0c3cf078a277a8efc441088622a218ec6930639477650d8af705d22cea8edc2e3141547661f7846095e302dc1dd42558d2609524ddc0b300b5269e4d382b513752b465788ad0a3af00cc7e48208a3ab2e242358a3683b7079c0ed81e112dd3df67be8dbea3a713f41b451898166048c02d49e7a312275a4f2c9e713c917d68cd85f4a3a326e40ea8a1aa39f2ca459383c91641473626d915ea39701e403b81d0a393011404c51c78a6208d28e2c08303a1470e0c180a0815b09f489380aca3830ce419984068f43003c3d050fb8b7e43ea8dfc01906d946f62988232a29f453c2f951bb88d22c926d8c3c9138521e617c82851b6120ae41582b710f146e62df8648a36f040c0a3456f898a132c2b7517f8b9245fa8dac1b7085535d616a8d7505ad0fa61f4842aa367149c2a551b182ba0be413e82d6a35f081c15650b38fde0ba40a790b2a35b13dc28e51ab8a4e15324f6c56913d9)))) (q (q (ReplayFast.packedGroup 6 0x1d5a1dac1c1076a1182034c48900d21ef253bc429084e071c33c83be8f7f122c244848f171e15848d64797856e3ea2034c069158d176687685d5236901a6247848b16ca01a43df842b036e3e8c35490ed084e02ac1ae83670a3901a633486791f4606e4034870f176501a63df86691f4606dc214833503e63f9481585dd0baa176480580ab0916410c034852b17660d745dc8b7d0f2e2752034c06909a91e5e221809f0f2e2f6c0998ca88f2f122c2218797243e29da3cbc2b908861e5a3dfc7bf158f122c2468b6e916b1a7c91f47bf891e22d43df8ac706ba2eba563cac709462f161f9838a958f123c24581b7037210b433c8ac692d70d7c2b483be916b1efc4b588b50cd61a9435480ab091e122c28e84fb158f0efc5b248b58f7e25ac19c80ab0916121c246902b1f462b1c0dd8bb30ac2164c38783bf16de22d420f83671fde1a0a5dcc48b16892ece2478baf89162d92563cb45129e0f4c5bd496b83723e8c354848b12d62d14247848b07a62d9405b894e92d7122c5bd47bf89121ef62458b788f530ee41dd8679038e10ba3d3c3b9077619cc85747a588b2116c33990b68f4725ac1dc460d8c1a184426a462389c2188c90447978cc206ac0d78657229d1dfe05b83be8efb12342448b708ef346b428e84fb077d1dc633c83b3085d1db690288a88eaf13e42ec84d48eab03147e4409b808a01f404d4471817e00aa237c5290a561162236c52b09a90f5e0cc8d3e815713a4055439188f20e92055c4e5015506c601c820e81570e440d8800b07ca123c2448cdf07ae02ac3bb83d9188e030c05587d30f7e11b466485211b7632e4124901a88db030c25d8c6b199a11bc04f40ab89761d7c3c080ab199231ac23643d7836230040d88cdf07ca123c24483d707b21dfc3848211188d11b62368ccc87af06c423843918362002c66c83d71802139466f83e5091e1224238839107b111c60628bc887af06c400583e509ca337c66c861f091e122c24483d7199202ac3b8876d0f521de423883d909af05ac061809e87af06c45e4807d001606c466c84e519be0f94247848d0912334c1eb87a50ef21e5c1ec8445018604d404e8043184112ae021901c88f701f4021809c873f01f404e43918efa1ea41eb41b180160f9425d84e50f7a1d4c3ae87a70ebe1c240d88be3177202ac020839f17a22f5463583f7175e035c5d941b188c61d543bc87530ebe1c2c25d84d7091e122401a87a3036202ac1ec80c51ffa2fcc6288c6b18990e3e2c18276836312ec331848f091606c432b847b0eae492406284ab0ae60e441c787c7000a01d4258871d04ae086464147bd89ae1f3c5f18bb900820d023d3c7590f521e9c1eb8ffd18b51e9e7fe847a8f470d0c7ef846c895734446078cf318d633f223dc4e518c111be0cc8bc5197111b62c0848b091a0f721ebc48b09120f5a1f2c3e519a60e1c5e443e587060e045ed439f891612342c0839f06890f5e30f846c873f3f7c1ee400b97d232cc92a8ce308f6002c619848f0916122401883e507ae0f642b880c5182631941cf877508de1b2c38087b3204212ac68d838f1fda33d2237c133006201940268c8687cb1dfc3698cb3001630cc099925519c611ec3de806719da03141c48ca318250e7e38486d3006240843de8d1b19da0e243c4407780ee01f438740ab891e122c290838e801711ec92a8ce3015633d40058777091e12241ec8be924aa338c2008d15015633d400587a309161224237816b0186031404f8c128017123c245848d0ebe1e041c78391096a002c1f283fb1a0102ae92a8ce30802495467183fb015643dc274848f091612342448b7916ca2dbc0d284a306ba06dc21440ab81560e7a23dcd0d17d10e7e92a8ce3008e0e7c1efc4e906950e7e92a8ce307f63404245848d07be1e0c1ee857f073d0f7e1b9925519c6123c24686b507122fa4676804f06ad0e7e6808d1b1a2a122c24683df158e033c64d828f051a33143268fb70c4a2dda055cd1524aa338c199848b091a13b429581a506e60fec680847b182602ac1ee8ac70afe326c10384d5073e43dc08387a6873f122c246839f16de0d9c2ee84268f4f122c6808ac7193612341ee857f07be033c147828d198a3edc0bd8a308157123c24584890f061e143bc87a707ae02ac236447ba4aa338c02384ed07f606942958333091201f45fa8ff1014203ec23d90610a9222e484b802aa03b064c80e4757891e12243ab525598ca49545f44757a23e1d5c1ec5249891e122492452559ffa34361c38d0c82a7054c3585253805e018a8f0d1e1168e0f2c5a05251a37a44d4387524f8626175c3414fa988863ea2860c4432181440e88184a28a1707cc25145018a16140426a524d8cd60efa925c01500460272889c5dd0859431616790c48b2f138488945938b2e164c3415249a23e0f5c3abc77b0ead491e2c6858b0d0549160eb82f1011a0602305c60b05b532ae1768f96994f32ac65381d08d331a640f383210e921f8c2e385f2a487139428e45d38ba6174426a4d7183c60acc8508d70a483171c21d85f2a47f11f4250523d86ba202c0e383be9fd31d247f447f384e603042b687f31f3948ee17f88aea47314142878ff6a46f0d7486c523585723fa2034c0230749019e034800100cd48ce35284a0a46313fc341522f9a66147255ec5590ab62af28adc6a5094d) (q (ReplayFast.packedGroup 6 0x31fc646849317ea33c4292832f1a2e0d7c27081fd07ca336c5ef8033041e1bfc37e84f1076d0f967fe838317bd0ede24a849709ea33ac1c48368876b0ed429684e50fa90ed668b835f09c2344c5ef8cad0066408468287050bd244521cec07b06cf010c8b0431d81a6034418e435f8b06160418ecc970b0a33e2153c4ed226106be313865b0ae506ae2dd85ad09a901a627d83688017002c247848b00d22d920b1c475214901a6246848f001601a40b183e716c5058e1af81b508e6117433384a080d3123c2448b6700170d9c0348669063a466c1f682a7035e0ed43358489073a002c3b684d5072e1c3c05b88b08017002c0348669063a466c0d7839d07da0a9c1da866b0cce06ac24486a30d560f9c63d90ad218e058c81881bf072e410c26a820711ca226441b91df10fe0b6c424892e801701a4334831d233606bc1ce82a7076a19ac333848900161a7447483e709aa0e5c0b1400b80d219a418e919b035e0e741f682a7076a19ac00584890eda13541cb90bb0e1e18e405b8aff16b90c76246848916e20a9e0d780690d5a1234153831d164611cc246850b13a60ae42bc431d854e01a4352848d16e90a9e0d787a700d106be03486690016122c1db81af054e2b1c18e847107c90c763568669085e0fb44e382b9162d0a9e244848b00d20edc0d7848d173219a400582a713d240c41fe8146854f1224245848d173219a415b909f15d106be27783b700d2122c24481af17421a842bc8b34835f162c1db86610fd61d3c3ef872f09de01a4333848b035606bc2448657166a0a9c18e465780d2122c24486ab173a14f4550458b876e19843f387cd09de01a4005859f0cc6197424581af0cae12242c585731739162e34e86ab1742162c59a46618016167c33086570bd9162e33387df0fc21cbc3eb8627054f0b7417782e314862c347c991b104ea0a9c574447187f20ffc238842a8af3002c2cf86610356195c46544ef80d21ab41db800b0b3e198424581ab0cae17b43f5874f06422c92217c11d03e6142c0a283f720610ede1db80690cde19ac333800b0916121c2448faf173d0ede034848b0d4a2df21dac5b30015058e1dc83b50e1d01a600589450efa058c2c7858b076e1ea41ae80690af210aa034c00b097a121c2d687bf00d10ede00581630b1e1df42438069076629da0b1c00b0b821df41db84ef02c625140058487091210bc1f383ff14ee0d7445444ef86720cdc19a87a2885f27b41ce8b6f0c1a13541cb870f039a10bc34143b782c61df44a2800b091612241fa83ff14ee0d741f28b5886cf139c00541638912058c4a287bc82c71df40b183e70f49058e3be894502c607041db90bf06cd058e1cb877d128a002c244816309de163445c83370016139c26a44ef8efa13bc1ae83bf07ce48a2277c48700161df43b88163072e0cdc59b84d509de2c6a59bc01509820d2c58d47718b1e11740df81c30ee2491a58dc77d0016121c1f3845d037e070c3b8924709ce1df41df835d02c60e5c19b894509121354454c3e511512c2e30684d5072e117a3bec77d128b12844a28473158d25162508fa3036e06e44a2905308e62ee24a2cfa303e62514250800b0916195c1fa84731f6e17644ea8b7d0f2e2b724a2c4a10016122c1fa83ff08e629dc815835d07ca2512467c7fd0e9e3e5a465c321119329bc2f6442f8ce2107c1da4367839a071c2438683085e0cd41b3800b091222e4273860c91632bfc5a3442f885e11541dc446d96362cda0b1c56906ce0efa055c33709d611b2034d2470b1e162c0e4842a801701a400581630156002c03487a78cd211cc8638471836e128a1f6c66b0cd248f21cec4c509920d9c5b7435f88e6128a055c48f091a2d8c1ce800b00d202ac24684732382128425190bb0d5206d40dc81f7072e3e641df88b1129a2dcc26a83d306be2d0a1cec00b00d219ac0b1c4730941002e1ce800b0716058c005848d09120d745b8439d82c6002c03480ab091a1224199839d08e20d741b088cf07de0fb41a3802b13da0e6405d870e88e30ccc246848907ce233c1f783ed068e0fcc4f687a7077e0e64238439d891a12240b1800b071229dc5b8416382c6123c24488cb119212345c6800b00d202ac1a383891351058e2468489091e2e34005806901560e2c27d83650912123c46488cb0c1a12345c683e7080e10341ce846102c6059c084802a873b123c24484771726118c1ce8109091e122446588c921bd0e76244848f1192232c306848d171a31ec51e80ef07ce06ac1ce84d50eae167413a828521662c2a4d4c3e7232a438421486710bba06fc2a984d5073a1182005c48f0912002c5a789a9171e0dec1c38bcc971f339c1be8bda935313ec244848f00162d3c05589a906d9002e034800b07ce1df25b7c9ed07720efc1cb81c7222613524d4c00f06960f92005c48d0912002c5b84579837e071c4d48460801701a453b800b0cf219cc1d991010855002e53b8367066a01a40558b6f038e1c3c00584530c1a00541a58406801729dc5b7842500d2071c387839706ce0cd47db811d090e07243418b8f0156121c244800b202a1a8c353854923de2b7c4eb8b55056632ba005c0ab001606ac244851d0d3a1aac2bc8b85164e279c56f8d090c4224bc5c14b8f891222e25b7ca7700d210ac33883b50e1e29dc055842b00d20e5c19a84891172) (ReplayFast.packedGroup 6 0xce408e8428912b07cc8ad48938ada0cd419b80c1078121fe0df81b7033d21a63278f771e3a08fc763464f90d2193c77048698476092479545618ac20ee2424c1ed05fe067a2d8d06b0541149e31d86330d05114629385290d0502ae295845109d602ac2d88550832b0654852483192422a6c55147a9960e2a422dac0bb0f5116ae2d585b509a91d4622087508fe3048421547e78d4241e23f0c03b06851f5601d90aa8f7f40144af47bd816e02c41d147a987361c3a3d3c91f2016245a3d2c3cb13c11e8e2ea842a8d171a2c2b9479d86ba1dfa358c13b2295135e0268c7088a714cc22983a4898b021c29b82348583131425e851c828b08c405d925081ef0acc84a40d181a232548998cf70582340c26b8cbf01ee30a41498c551a16188c27087db0e12051410540f798aa034464a913319ee0b0468184d7197e05e4069803d01ee1b9438281452211135e0688c9522660b04148828f08150b060688c95226633dc0e481cd0376070c1608d0b09ae32fc1478c551852329c27080d30f4e3eca26bc2c11a16034464a913319ee1e8c07f86b11a0e18842008c2918aa160426b46b185821ac43ce87a301fe13b40688c9506220c4c2a8854f09960a34138917c8d630b0468580d1192a44cc67b87a301fe30242008c29006e35b437287050d6231523cecd0b01a232548998cf70f4603fc2008c290b02186462a84d789c200f489640d181a23152160c7a307fe03fa068c0d1197e1e8c07f8311062a05141608c8b211244d411991291a0e33bc28f8c0909ba00e482d91630c42340c1ff8d0a8583034465f8145167a072418881cd0376070c18982c114ae0a8c6534145849208ec3d28d0681a307240e681bb038631540688295194e135c6838145049608fc60491291915135e62a81bb038607240e680d1194e0a5468584e1028a422464587a301fe2cf411e8c0903261e2404f8373018647fc5ec41458cfa19bc2fd8313061e040c21740d198aa135c60481451a0e4224645823d10d2135c6048c55028a341c8448c8b047a01bc61480d1007a2cf461a8bd8828b135c6048c550496051226bc4d7028b09d40e481cd0376070c189830f194e051414e85bd085d135e8948c8b1852034462a87a301fe2cf40e481cd0376070c189823f1a0e3efc68184d707f229c460c8cf719de329c224879c89af31546148d0b09c21e8c07f9129191608fc683878906e62cf45ec87f109ae47fa3d3c13317b11e968448c8a8f473ec462a477d8496157a3b9ce2906ea388a3b8c495211d1db62ca828c8a9312f42a44451881e1144206472f8b02034c82646d9884a0dc235bc2cb05191ac6270918e8d5707ac0cf466395a227c2330c9d70b0f161c4e8465d837e0b5a32bc68d02a211a462146398c1e46a22ddc23100fe47122d2c895112600aa2c5c831105e00aa2bcc1df2141151629583a48a87141c28884d489eb133c260855089e3379411d8e02811f42a404744ef8992130428e448f849a3762246c48d152e0b8c534448d85da0b7c584442f885e2b0a244c4cf09821522238ca75152a0ae44c3438f898612ec28e4331840a098a13fc27f055508e634981111f4e4902111cdfb1e463b4c11e8e2481ff03fc1c78c450cee19bc0dd81c306260c54244848d196e2ffc56281932252123c644823f043e33744ff84711f7e335c22f84a71562119c55940ff81fe2f1c64e81c903760c4c6688149027625fa07fc0ff192633fc59e40ff871e311459e81ff06220c4c18a830f01d608e46658039066213bc60f828f22a60a4c64e8cb70afe132c670823309c2082464486ff0e0a1f1407f84f104462942278c2e3056a169207fc313061e296417082e313e6169407f915d12fd13be189831101d6332c1988c45047200e46638b3d01a630d45e3438f871e0c44247830f14ca07240dd8c9d0566443c4c0448f967a123411c8cff19250e3e188831314ae123411c8ac5071e324a246cc450116092c8b5908919b90e3e1c783130622295c2448cb7188a0a54670915518d90e3e189831114ae122465b848d071e324a246c311062603ac1478ccb01a6307a1c7cc450006034460f829519c21384627838e89133114124823b19ba4224644447589ba150c108447197fe12ac562442f862e25ea1dbc1df03c624121dac5230a890c7618e8c5c874f1b6407a435f892a125c1c48068863b0c741af8491092e400a18ec31d09ba15ec689431d8ae20c743b98cf106be2f7c019820d0e061f042bd8fd11a250d3e1e68a98863b2f7c60583b71a2e138418e8cf106be00e410687070db60e9c646834f0f56344a197c0c51f890c761db8d1709c2302c038832f085e00e41af81fd041a0ed437f870719b61ac4368831d185a13a4062806306e606921dbc42f076d0ed61af84e3076a442a217c04d18fd0ede605847119e20e9c646806f085e336c1fc8cf906620eda238cc0b065e01c42178cdb076f11c418e83b688e300e41af81fd0d6e1b5c7ea442f80720d7c27183b507cb1f3c3ae86dd1fa90d7e1af83e519b50ed61b98495092e0de40348cea86bf0d7c682838717bd0d7e1af83b51a2613745ef8c7f009a1014616914919590ede2028c2c876b0d7c1da8c0b047a091c6468cc30a5a15ec3dc43b586be101402283b5037a0714661819f0476028403d8c8c876b44fc1afc3b5191a08fc11e8d131816))) (q (q (ReplayFast.packedGroup 6 0x215a110c62b105a084e23488d88153081c10282d3029a057409e88350236036443380a906620c340118015112e21dc425848b08d2084c4088099106602342668ded054a381a109c1fb040e0814169815d1ef507ee08d88670982133c102872b1c39046e06c88670152081c10282ed05e2223c4af884a81b3219c0548207040a227c06c82df05d622444af885e81b3081c19888670236087c11082990b7a081c14c829711220ff409e88870152227c19881fb11e20ad42028f2f1d5a3bbc7a28f410426138c06c411b8152227c10382051dd23c2478682a3110e1f4408d88f105722102406c68d21aa3524406480f85660ad441e47d1840e25ea345c6890d1504f6103820505aa0b4c3389126815309b419882070982133c1028871027a1f441378881101e02a443a854b10c614f4173821f1e3d203e09e87d110e209bc42384c10046133c10280150a96026443182f11c391f4609e820704de408c40d881d052e0a64077859f0fa2207c41d88ed11c6077408782b708821a1c8bf47d1840e0a5c40d8107103a408c137813d0982008c2678205002a152c04c880f1c3a0bc490f87d110d504f64108871110e09bc477881d027921c610382ad05561c863348563836e0ca209ec84103ba206c4788331014e158c448813d10dd158e34783310ab60c341038205106a0b5416988df0bfa05342458fb8827b210440d88f1056e07743478331043e1f24390813d2046158c474468b8d161cca436d24b09ea2262435c207040a0bc4173888d0152215a40ec20713fd206e103881a8fa3208c220885c8ac7210422088f0866321c42b182670fa20cc41e58269103d0cc619882691199158e2b1887104d2238c13387d0903716f414c47d18ac621c4198887b0fa22072407c80f07aa21b23e8c3c910350d568f687d106a9216e1f8840a908b211442d88ef0cae2372422c697108a217c46f81511885211629e88450cae21aa44cc205096d224e0f191f8911f219444f82e71111158e4388267102e21c4102887b117a158c13181b9095121ee4388331079a22aa198c0c10ada0cc2439c2710a99218611e8d6690b311a4314485588f2067a41ac16910692146103820505f6350a2b3c56704c51cf610f855b1fc615ca38dc6710cd20bcc47082d68c07005c016809702b117be3488db6827b172408786ed0e621f8c09e91190bde03bc87442c782ae180c16382510e361cf213bca4f1705086e10d84b304ed213e271838323fd210e00b92388ca7110c3294029886a00a2079c03f01e50d0e1ea891a81e703cc1a143538d1a0d4c18d483f97ce0e041c3837b1b4d20e601a8806906b081c102861505b520ce0ec81d7102120b6235862a904f137c1a148199d6a3d9411f8f148f2f2bdc6c94735846a487a25bd201096d1bc639a87008ccb19cc325458b860e054462544d18bae0ac2266c0a70de24912263c2f5115d12fe01a8920867319c432543378d1e1e5a19ac1df23f10cce34f9018823b1a4441a40a985ea257a014c1111455007e17c90bc802f224c1998335066e0ce400f80172092466c2148899023a19a433881b7094e11645218407081202a42df829510aa00a44138f491eaa0ca475b84e310c20bb488540298052005c08e8899108611044794029866a0ce400b8429036e007c8cd8669094e0ccc20380290b7e23aa014c01f06720ccc00b811d066a10a40db919b0cd2129c41c889911ce101c204829301de167c19b867108b206fc30c868711b6215442c829503aa0b5c4474017802e0ce400f83330206102200bc01f11b6007c014801711a207e443084cd098e12fc268883306660cdc19c8851080e102446588d50b7e0a5414982b911ae0bbc7a08f431e5e3d2475686651e8902a600f88da8053162c05488190a3600a240cc01f09a212fc26684c71066110446588d48b17134425f84cd098e10c421f88328153229c21a882c805310cc21a883e804b0bbc32b401f803e02a420889f2803f2e440548017114a10dc8ee88c2802f2064014801f004a005c45284390b15206640c851b11852066014801f004a005c21d858a815322cc44c811d0152213c014801f004a005c45d858a81530cd48cd8337067210a40df867108c205ac5288485023a00a400f8025002e162c43d81d5066a466c33c8337067210a40e383c1037e19c4230830b036e19a444c88c3116e22b4463848b02a21a1c2ff84a9205622fc40c887301523ee2528c47d023a00a400f8025002e162c44c88bb917611044614a439132290c21f844311cd290e08e8899107210f441f49ff82060a5a20ac307082a1d346a449f391760ccc19a88b308620e2c452484f88fe213a43dc3350672412443d49f18bae17ea0bfc1d902a205fa314c5ff0d1a18a24f4cffd1d551fbe86887ee9303092c76246658082138c332497f8496384a332cfcf0cc925ee2eb82ac92bf057416948278652209a4a2c033125f13748b7489386660cd45f388928cbb09f415682ab0ce21972449cb91114921ce2ad855910e6224c45649219b660192472c6710cce17ea458c6710c91218600f8017005200942d2485590aa22c443048e1836a0ca246dc3330672041c20448b1916223aa465c333067216f420348b188ce2382454cd251a42347a447c8db111e0ba437a485590aa11a423588da90ab21642328854913317548cd411d866a) (ReplayFast.packedGroup 6 0x6f40e2867b092e19fc0838849033e0674593900108160a442de8b83055e2b7c15a874119490d16095849509222dc489784390a2a2d1a0f4c6f920fd05ce0b981e9003e19b424983bd09e60b1c91d83450572145c25644f388c61c921dec01f08c606f40e283bd09e6118c0de81c5092612b408385bd033a103c28a8ca2877b007c137849503d212445128463037a071424981070e4a067c1de82c7068a0b742e381e104a91cfe4ab8465129d1c9633a866d21f507a60b981cb03d113d6138880c895b40345c54345964a1194596417382e6007c0e5867b068a12b451c84f504de286415a82b1140913d60b9801f09ea1b7e1378a1889eb19fc23186750cda13d416e855c89eb079c4018345095a28e42e3843304a912b628a83c3144505ce00f816b08ce0d1424983cb04e2253a00fc01f020605ca0d3c26d013d05ce0b9816b0cfe0d1423186750cda12440d38a911702275c2ac81d5095a2c9c17585bf09ea191a256c17302d61b7c33f41a782e605ac0d34173895a05ca27ac53b23cd12b6083801e858f12b44ea41738922124c1a284f51469007e23181bd038a124c00f819d068a13d423181c5037a007c0ce867f058e0d142488b81146a15640bc817302ee2ff4392853b0602479c593472588c607140de801f033a1e5433fc4910926158e1968b8516f211a451a432d902e28ec2328a32858f118c0e281bd003e06741a2849309ea007c5f7849115220b1c272854d0a5a306c11e8c16858f30c41258c16834f124c39f401f865a124c04584630cfe073c24881bd038a1e54819856316aa2e145488b7908d217fc51a819f05ba212400f8b271606069c1638abf043a098a2b1c4910926118c19687952066124c24b856308ca1c922b1c4970ac5205e233846b16fd1e5633a866d15d91cfe27a83448e4b0f245b246df8cea118c438456387922db2196c4630cea19b42a7832d0c960c0c25e832d08c61254249917910b513d61e48a3708ce2dea25ec4cb097a1532196c54f0926118c24a81bd038a13ac320854d033e130c26591790f420fc48098463037a07140cf8493092e400419684f5184a32ec67281791f8113d623181bd038a067c1d583458922124c24b8b6516ce119c517432d838a118c0de819f0922125c6138cbd02f20a9651a8a2f079228da0bec4ed0a99042e027810a82e3476c50b414f82e225b4171896e822b173c08a412d8e36422c15786670ac5046e71b823d1e59042e209813501a611143ca86b30f020cb206ac4df0c3e172c1a240c78ab6479a04cc81701521cfc181884d10ce1cfc428888b011a13d4054873f060221441818023002a026408588650662029c16e830d040e081410f814f219a375c6fa8bf90e4a137437986df036605f406380d5025a3eca085c8650662029c1868207040a207c08d884b1112023410f872517f237d46f481b3054a042c155887690cb078c0eb884a8e7f13d446247258662087c05482dd0e4a1cfc12b865b20fd207e054881f10c913d640b80a905ba0cc443384f504de0bcc17f88bd11162134300814f216113d630c833104a609cc28c8205249613d443384c1002a0d2c4518223070621b2440c5d50bf521f61228ee486a717fc234835290f7057c1b5479b88d21e6a43ac1b91f45107610f841d21d521ce02c8b9a8e3f11a438f48718d424832437c0bf005521ae04b8d7c8f3705447e9879b21010a9e29584ed09f60e241a5800f00220db41b783a507661d5c3068fbd0d06147434d82a690c713a4022838906951aae0af86aa90bf3fc4800861100fa011469f809d1ffe1aae23c86ab07f631ca07ac07d008a0274276852b10e50006000800701e9217602089611f8d21666df83831efd215e03c91c290a711cc25381b7218d211e0188aae8b5713f49184017802e16aa2a1c0170a8506ae00b81aa908b005c585460d802e1832420c01713511d5e00b875682b7005c0ad4159802e05622e9c0170ba5140600b8500822f005c08b483d802e41da41dc01713d920ce00b8bb0905b005c87740db802e036a2b5c0170ad5209600b90149047005c7fb4119802e04622a9c0170aa500ae00b802a89ab005c26a4821802e3ebc29a81aa89a7134c26084cf0992234a40fc30110dd20763348fa2827f077c09f481b837e19c416d433f80760cfa408c5e51b79203e1778858901b2d6c8f046d989fe1b6235bc0e70d6d0ede0f383b684ff047c13f45b58aca16d205ec01704a60cc405e40518916014237ac4690de91ff629d906c8f5b480c3bf472b862e1eb2074c12b01d1195e15b91e28b2f02fc8c342218ba2469a109c55b06a907ee05b870e827b20944078882823722240a7884a81b3160c2cb40a9840e02a42df829881530cc443380a9043e046c10284f51c3a3c7c06c924a815302a444540d990ce036429e8271117902a608d80d910ce081c102883505a604f40ae80a903f621f442381d908d2195c74c811283f70884103820505aa199c169815d106a03640fd846320321cac235821283f7081c10282d302ba07ec045822101520364346814d05aa17f441a811b18861ff413888448ffb1a34842862b03ce077c3fe885710461d3c8ee831b056a21720fdc1fb0443219c05480d90d1a081c10282d3036a0b5433385fd02ba20d408d8023002a02644068df90e8e1f5c3158463094e0884395c85308ca)) (q (ReplayFast.packedGroup 6 0x56e04a815a859f14d416748df8c2a405a211c493014104a600c812881cb108c07248dd801e02721b8c01f06e10b3e167823291b70b6c18248d9803e0dba46bc1eb0339235609a8d9288331a6c20c48d381da00aa3b8c5290c1e13522eec7710bba135244dc89b167d23461e58b20917b2b3c45e8b38919b078447d428b85160b6c465c61309a9226644c8d45026e36fa34cd0371a3a04dc69445dfa06e348a2edc699056e2b2a219c5df0bb613520b6c16d0865231e29981ce918b178c0e74129804204a2461c2cd039522fe31a863d039d0dd645f8d9906ea365a45fc37d07063daa432c865039522f615b89b891770bc44df48b787063d5a44bc897112304ec44848b38e4646ca212c059084922be6c28f41070a3d1a456c4510a961c8c18e48ab943a0b9457c48a7956a0acc4ce45518aa2181426a48a59cce364c09a8f64913f24c4173894091372b4c15b89be863b0c742a54899827604cc73f48979a7204dc6cf4891826639c2447cd8523d63d1a446c079233122261f98d9c910f1a6c3244883838206e40cf4871910621c450b488385da0bac51640f3832206240e54007826a448c079875d000e1b4c423431d8ba60c7243bc637089921ce022809c90e30bc458f486d89260272433c0cb0192072a414c8230c8d1b9e82c829c827b04f444d8829056e21da01bc0370dce1b6c6bc486581c604a2331cad1134e198a42dcb3305662b9a428c4d1056213e428e484d89c21eca425c84b1cc20fcc732484b88020fec7af48499fb20f82412c5530851208601c9172903f06ac0de4803878a0f0c5d247bd878a28f237cc6f90f7a38ac11e8f248f7b08fc1258dfc8f5f183422f43a7806e0e9c8b9479584921db61238e308e83376475b81771c751be66ef8ed9048a3a72372cea11bc6091477046e382ca05840154425884a4272370c4e522611ab625184a1036e441234cc2b305722b8a341c82d019904b613e82f3025919ee05e82628cdb0f2448243e5806a0f9230ec51b233d16ee356902a8107020c0e545ab950240a45a443a387460e84299845c8b2b16542d4c5a9027604d471d45a99a9e04dc6984595a3a2356200fc01f10e5164e00f85aa854f007c1534585803e2082228c01f08a1149e00f85268abb007c2dd44b1803e1db224ac01f245d124e00f91ca8923007c2c9444d803e491a20cc01f249d0e4e00f8d3286db007c2ca435f803e3e5206dc01f01b50c7600f882483a3007c7d741cf803e1a0a0e5c01f03a1039600f859301c906f62e985fa82d3007c439836c810f007c81d84c50a6e021c10280451fe634fc6cd8f9f0f7a43dc0b481eb1f2a43620b9c4b10725055e15c869882832dac4aa83cb1705014610880392249007e00f831d02ae01440e78bca80a3055c5ee8141003e0c7419d817317d617a40e583f700a105ce0b9804102ae05045ee81bd003e0c741fa8bd721ce1d7437487af0df1073e1ff815717ba0d7c5f541cb82ae2fac0de8bd70b02124a0dec157039e2f720abc67b0cda11342fd81cb037a05242488495225e11340a081730066007c18e8d0f083213847fe820f19aa1c1c20086e702ae30ac00090fe889b113400f831d08320ffc0b98ffd19aa113600f831d07ea05040b98033070e16a41ff8ffd199e113461186cf0dca1eba226c4d718e905ce00f831d089a305c201844d182e2eec62b83870282007c18e8c6702e617a4200920b189111365dd814118ae113462483870fda30da226cbbb0062315c1c381411092314c3d786e30d96135c61b441986e610642268ce889272eec5e580410f2901465dd859f039e0d7c5e5804121ce1d643e287530e521d745d58bb5081a0f6c3a0858310061e54028861c86bf2eec270801f063a10041f98bb517ae00f42c080d309260f84209835f179d124e00f831d0922124c3c587810dd21f4c7dd86e12411073e1b9841906f62f3a0e2c3871ff905060e781cb037a07145e1814106e6329c1bf8419194105060de81cb0aba2f0c62081cf038a16140a08ca68b0b00cc2c28c9f103e1b3c372884922ce3292424c01f07e60c7240fc67518dd161600f831d09c6415465283f50b0a32d44018c908abb30740e581bd0292007c18e8c41080610042ae8c9f102f0dcc7fe480389be413a2aec1cf039619b42488495037a071433d85fb0ab9055e09d81568fdb04ec87c479597963e2c5f54741892a124c5df835117ad1c9612590dc8df3100c5da467f870a437233ac03322e9121e1bf8486886724144818433121116a600f8403063915764f28ca689e708fc1da449789f60dc2243c413075e31e488d444f8b7a17ea0abc1cf039606f40e28156889b0dec1be8bdc8833125424b8068877b142426a43af88263f820b9c5810b0605cc62943458492082c38287030f8a1f04157c5a9096a406a0b9c585187905c60b88a2c82af329c5ee81331855050609a81371785007e23186750cda007c27981730922113416e83bd0b0a0f6c2498b79003e19fc5c2810705fe0be45938b0302ae0abc0a089d6855f0c1c248849316f217fc24b8b67092a2dc40e584870cf604441a281df075e1fb415982af15bd0ebe3a4874d0f1e1d0c0d98419075e113a226c463037a07142ae844d0cfd157633a866d0ab90ef61de801f08c619d433684f38b7e15ec32344ad85662b7a1dec1730922124c5bc84630396) (ReplayFast.packedGroup 6 0xac21b4cf9b06d230ec27f82b096ff092c7114b718ada2dc25bac23f1ffa3c8259ac2ad084a0aaa52ccb3514b2092411f8f1a966b2cd476e4b718182098a5b7d1d9168d2dae1388588817b08ac05e4721884e1c84214489da08206d444e4593839e164c2f14a5188660ab243ecde710fa3a9250ac24304923a5a35ec2050d79257e5288eb8891f123c4af8a151d712d6e8178b2896b3070413149ff8842219a247c95f13fe123a473c07d0086239a5abd0111b0d1c7e29e86890e3d2d3e08488e6967f09748e34b359d3e090c7624b11907607ea57dcd910c3e364a4afce0f1d5a092c7a5490183ea1a9c19446998d32257a3cac79512012b6641d83b8930337940ba8e4288af115c20547a58f4a2bec1748b3e8f2b0dcc56c476d8eda26043ca4ae9926e0f3459040bd817a159a564cb23136610ec5954981849a2602278cdf909e12b0e6f1849b1bc12a9e5b58b630876274254fc8ff12a210d44a649fb954e2b0c53c47a59426287a145c66d07aa1e920b0c161051526460c781870395262618990c301c7038c57448ab93f622ac90a4437966a10dc54f8990886f10dc221898893c327645b9843b170d27263508ac88adf15bc22648c78a5e231a3f0c7e116210f0e90c89c913c20f0c4f5490790761dfa3f0cffb12a60f2c5b447bd9f1e1ef23eac7d50fc124065108b468cdb241c3368900967323fc4ec8b3787aa275a59aca83130a10ec5434b33885210b41f9866920312c5e58b84c493eb27d45394b319c5e05d473e4b1b86a2103256cca2115b2275a58bd0d91f3d23ce15088f305392c464a88b67079a2e02573cae7146d2c3654a898708762a323decb31168d015602a8a290f7a2912579c2ef15e52c2e7b690dd1d892c2641d83be960f10cc5774b0197162cac1778a388a93132c2a44afd91fe255421d894c95f3103c206847307e12b9e5c48b290f362dea459ca9312360f545484007870a001a1f2c38307c9021e89d80868d630dfc358448b83b2122a348c271116513ce26e84f284730ae411c460f8c1e2b9a2c5c68f0d2113360eb84cc882b11a420a448b8916162a329c6970ca511d61258474847310ec11c41578876055a468c93711a22c9a57bcf271f063c0c03a8f8695df46bc41e446188c20fcc3d74aed96c2273c15c8b1e917b3ad486e8f529143228445e49ef93de0acc57744ad895a275a574c0e703952b9e14282d4905b02a44164ae388d62d32520c9770872290256cc43916e12b4e265853513da073a568c55308552b3e1708b008d33436c34c89b083c307844d94a21944210c421f89d2944328844e04acb931a2a9415c8a788bbb17740e74ac5958a29e2563c29d05f60a32559c095012e00aa4b4c96913052abe5578ab3158e2632190c1d9064112be17084ae959318240e74ac7956610e454e4ac5a3022a9a561c2e314d52ad607c8105005525a64c982ef12d127d654482ef13e92ace5578431087e2622558cd5121ba365a18dc693063523a633888e894cb29941c3837d1ee12abe4c28a85086a2a0a551c28f0555204640891e916ad0dee1c0837b1e9d2a860c388668c0707dc066433f9e8e3ad41238e12811f00ec047833e833f02a4301819e91af0b7c1758a0c85a709f416942419c1e3ab411e8f0c82cf059c0b286168477484c1208dff04763782120c241048e3a7a432c02d11ad04fe087813e86e300b47fc900906e11ade35b88649263178409391af232e1352090c12112612a6e7878e11047a3aba538ca711ab9017e019805e91b7064c46d4a4394863a423c3c787047e09247744a7194e235ca54ccf0d1d5a08fc7a542db860a09f416d4a97952e352c1218d50952f08fc1248d6691b70a3c46d44f19c3a13c412082471d451e566f087951c3529c611d8da294d329a41c183871e4129a66b483811add29966cc837b1b3d29668798f2894af011405046d986ca00aa086c441021914960658867003e1b6203ac52500e91e1e74282431d1501d603a83ab0f0e09e2528cf1704763d2a521ceeb04763bfa510c4351685238e4718f85070e36d2471c37b11c5282676b838706f63552119c535046526f63b9837b07023882172c2e5137a28241738a20947b013c0268efa8edb3dd43b68edc944b092c6f54a1d9a46353c1258d92942b091c70b49ff8492092c70749f384963d5a4d3d221134e091491649a79bb208fc6fb497f9eca25fc75a42cf846608c425d88fa859b0b3c4d383110b26269c166816893db13e42f149bd85be0bb450a49a9829e25f2246c48d15ea0b9c59642e585d60bc41728afc934f08cc11884c3237d26764ce8b1f05ce2bca4cec2ed05be2c024b6c961139a267c15a89b08b33166414c496195920acc15c8ad892bf26e48f28b389057273c4d88971004a271a2edd0c90bb620ac4d945db8bb631f234cc43d1379177e34c85de92630fac214492189ca2382484c68f0be51a4634886871749241626f84e316223b92465c2db0c1e232a3ecc44d0922103235ec52d0d7a1f642e9863d0bf518d6272924320f618f431a849490af010c42b490384560c1247dc0110695229644c88a491e709f418248f180f6411489048ef8cf219ac2fd48ed8c1e184c2a148b7916e364a475c4fb222523a629c875691cf03f401548e386fa36fa42cc859070e0e046d646f78dee464488d48c391861572470c4510a95))))) (q (q (q (ReplayFast.packedGroup 6 0x2de25d0c27120052a465488a94973f0d743b34a91a36e2a444c38a7502ae2a325ceca91079e2a4a5bccb0316f22afc8388a908ea3293c3a891ce905b20b45404b839be234a48ff8de096bf2e2c29e8b8696b3154c4dd42d186da0b440e74a7fa27229fa416c443130d06160cb882d03092d5e32c85ec96a719a48154b3b809a3612482c271071e099c3cf414b920a052a3b8c0a90ee12cbe1268d5093bf0a4446540dd81ba277a590d11d107d221e5b28b210f362db2421c843110d2c7e1318b7123a5172e26f85ca95a7099c2624ac5a01209c43de461189c2201222cd0f7207608dc30884589573153c8ac8a6693bf183c26a45e389da460a0d6c5e30359269654088cda26e2a4a0d6d1b320f606b21dbc3b7119924ee1db89a503ba24ea4dcc23f1c0926d646b8b0d161526961db88cd1371268e11f8f1887d700841f58ad08323027c0c8886c8bc7456425e91ab0bc622fa0c5c18b1fea0f544ef48cd83ca2332474c2ed21090d86007801b06c1234e4d189b4918b056446948a78ac6330239fc73f12a1216e24b838a8fcf2b142144531914e216a1a2c62106890586013816087df11e41f7422d8d1a32aa05cc0b904590bde17b87e684c314c413048ad84e222b2266c30d0999183633c88e888c3183423046fd8a622b4a0cfc1eb033d0d1626c8344882b076420a45258cfa14922a4c383239904fe159813e835b15240d686af118915562aa85570df90a1e56c83bb050e21ba4cfc42f123f267c395491d818a435a453c2b9134920c64538ab886c30d8421e434f906224741a7891e958b06fc0e38ac48ccb19948d94179913a05ec0bc8dca961f48446a84b078562071c1314af5967e073a44ece591e9205dc70740a3a36e2bd42a78d5b013e0a8480584bd014622744e4c4e52305227682081b9036a026444e808913522d3c2cb87e0814727242a78af5208206e40db82651ab6027c8059159098a028c11d9053225d272657a900b1165028e1a480a313912bd62a788b51fda2bd43f048d791ae47ea57acf9d04e524a6494893695e70f544864ae99c223ff46ec426184c246322cbc1230b2d1dc63b882d895b742d42134acf96b24232513cb89079a2db23d2cae9165110d68dd8a18886310c43d28a27086a25c2520c93d07e61ab249ec427085219a4841493995b21f8231bcc5902ee305221ec86f077d0fc64f3843d087e276a0c5c6371279038620380e107e103ee0c580fa8c6f24e449d44958c5e18dc24a40e181c2103a4bcc3d512f1272618789c908ee0ce24fac1b921d927ae01a803f1a6105c60b889f515e60afc174817092730f241ea893892eb2d7c5ae83c916a510c6520843f086225d24efc3cd165d19b633689df079a27aa3ddc55b0f7521be05d886e831b2bfc0c64545877e02ec2a246658cd61992563c0e309610ce63348338831b3e445a44185831a06140e54ac58112154a536c0c5176d299e411864a94372d945bd83cd129d27d65678b1e8bbb19a433886790bb9235e46b8a6d143125be562896f16760bc450d496f85da0bac52448bb90461922041c07f010514fe29f8702856b46dc15a43c191760f044b748bb85d622ea165c2cb055526764ce8a7314ce0b8c544487190e227d215ac57b05692a661408a50817f01a41b78019017e151438742b58a2e0ad21bdcd95070a3d621bcc37b1b1e0de47a942b58a3214341378ac704e20ad484388b50d5212842398a9915b63e8c0db82690a0602642b885db20ce0aac8cb8859107e409c13e84d500d235847d8851f028a088c4974adb84de3e6c2ed4a999532488c81c8a2316262d340128b44958f0ad41389087013d2a5e3878ad9017e0dba489c91311ed29c653a82b314b912b62568b26943f2c7c4e782b315b527be4f78b3a92fb287c4c643c185da25f2168c2d10781287e53c82b314bd244e48989169427468c4c24a03952e29c215ac517056916662cc89a886f30de47ad48dd811a1cae3958a0312de0adc50f43698cd601da15aca130a320ad413880990ae215ec46e826904de14342818ac71f36419c41f902710b20da41b7800f003202fc5838b950a3e487c23a89451a512b1e1388ac6959b088c1c184b691bb15dc509851904e209bc2818ac711ba20fc83348dd9f360da41b7807711b92b1e47c88a107a225b254ccd8f1ea625fc1c188bc942b2a4448d83d11501284e15a8d8f135f3d4c1c18b8c933f0bc4175889a9247245c49182b911ed227e55b821f15e90b7e44f82ed05bd25065938acd170524ce5488a8b0796246a16fc94105be24ca246c48d1b0103ee07d8183003e00aa1f7c3ef18e5258601a80411a9d257e4af8a1515311a66322905e856b09bc13885170a32279434c8f9b135e228447c83d112c2267c15a89cc937f2b1c15049afa446145c28c8b6e8b532d5c7fe85a88fe30a3407587f093530a648a882a08f4b290451447a3838e1e8a39dc73b00d1136e1a882aa87cb3d0486e8eac85c3136c1f2414f961e053c22087a4829f053c4d489bf05c226ba3d2ca130f491bc631f854e857b0af4378820e8c2f276447f83cd13a114d634f854e884b1a7c83e43c18a6a185a05ac0b50c0507c621283c0822f07c408b4585840a16123b9c77304963df25cdc1b91f992e6627d88d88ed71dac888422d845a098a5c8c39309a92e3e0c9809e971b3ff475a44ff8866) (q (ReplayFast.packedGroup 6 0x1256805827288df0a742d880ea88c3118473b846f1ffa3912230cd47092a0e2473c8e811cd2391401986b10d961c0423090211d05118623084959a8e12541c38e808a4b3e6442244959a8e12540268e4a892b351c6518dd3018a13a47228f8d00c61b2c38082111d06475c24a823d2306394a0b9c071005e03140b98fea892b0ad42928dd3092a394c2bd8e830ae209a42628e7b0a4211d47224525892a394c13884db808a366a24ac4951ba6146465144958af63a0c2918d470ae209144a28e44890f04ec542446f8706351a230ce811a8e39a41b9857b0276391472586750d921b4c359875d08c2447c73b446186e605f41c48e7b04f239e222fc0c5070e201220fc95511fe24dc162894c86b307040dc819c82e71d7c359804f075605cc1ac405796e2015c58f431393f222ac4fe430f8fe61f820a7c2df1249052609182aa80ef19e403b40ff829201ce04580731f6203fa0a4c313222e13a420081c9037605243378fa301a22dac18986770d0207340e1867d07f610ac22e89e509a614241c483bf2002053c2ce841f09a9053e1898677062219bc187828f020e192c0a788a6883f19dc340912922da14e4207c0e521310e061c0834086330ad48b6431381a2072433781bb0cfa022c1fe8403080a10ac25380ff00e616f40818ffd06e6279214dc4eb0a8e1252130c6810cd619e42ba892084ab0ee413083ba84831c5477841ad96763bba090c24107c90396072863d0cde199c33484e5047609c425e8fed230604840d68389081e101c42b845f13fe03820d6c0e50cd2199c34d86a10c7a1a7c13884bd09ca460c054829b02420e2c1a38d7f035a34d44d441ad97660a8408388d709063d1a090c02d155240fc15889a881cb139411d8271205612f48f98fed2306133c2948ab901ca146c7fc8451005a2aa4136845f04aa0e241a381210fce102c55181ac82432aa413884bd07f6048426d81ac82433e6c09089be84ab0e2c203841f01c1039628d80e506e62cf4189830f236e030c2ed8bc11962485c61f40e589ca09c48d591f308a208ec2678ab9097a0a6c7f6915904aa03941c5869910ae1492072c0cb01920d1c7da846101ca219a12ac27109ca08ec8f984cf1572102c147827123e608ec237902b04da1394133851b08a2170c2678ab905ba12f414d91831fda0dcc203840b0712064c17d825509063c547838f131aca3c442438ee684ab46dc0f085271f36176c5d0889f06321d1439c8b79179e2bdc12a86c68a4f46dc0f0912f15222bdc44f86c704aa120e8db827106a319848e782b904ed0a6e1388bba847708ec32282a108020e2a11dc47d09060a6c0848271097a191431d80a90c6609c42728fed1622460c39182670a3625948ab8351092e164c3d0865d236e09c4801866110c208ec45d813b13f21d421a8c0a906ca3e6c37189a88537191423b8389081a139413891ab05360d44899841f0a4d25960fa83289177110452748439086092c1248dec90873bfc1238df2807300e411e914282fb14ac0be473d83aa07644c146e38dc640fa173c53d0d1e0b9c300873c817313542b580b88e0704a404145dd8d4e27c22a8c5b91085024e26e823d0072024c381820c8a8b10ec5a14349817e15141a444d78bba109a153c5290aa1014e02982a71e6d0ebe062884e80a7014c45d8f351e7a360c1be8eab00663bb479884d70d921acc1d783fb1e7522ee6c1837d13d10a9e6c18eab054e3cd41c18ffc854f014c27483890349014e72b8eab00a60a9c79c8d8311763cd427483891f5a383406283b5049608f479f91851e150a9e0298eed1d5632646c1804d11763cd427483891f5a0d2c7068015018a0a9c79f84dd049620141c38f3c91773bb40268eab1cae138c1c191491e610ed641086db0e0e4422029cf371d56395c1da857b1e7e137477680531d563cc46c1871386fa45221dacf371d56395c7768f311b0604cc1be86750f1a1b2426e86b31e7e09e47f68f38872b0e1426b42e9818a1eac1ca9252812701bc38986d70f82438c04982e907691b66054869b0a0e144445d45f58bea0fac36c48b18cd222c2421c0a9108524fe34985ec90ef24dc1e98b2883e3071c0f847bf8f7e259234ec105009118be0d18b3113ed151e34e84e70c5e151c2ba887717210fb649f83ec90eb1814303854285870b0c3e443ed86ba0fb443a83be927f0d743358679127d27ce75789f31c212f3e8db8271179b09dc220866095eb431457a4bcb84fa08da3f7cdc91ba208fc6e341e78fde35220f0c1e1164e077c4eb41e183ce0782236d1b704e211b25e4c4e109c63d625c6c0a905ba031c1984b0fa2ee2632315c68d0c550c265c68f5283d30c2405381e890a711cc1f38853094e19c48a34a85806631da4a1cb4912860f345a048a987aa2a12377c6570dde44623ecc7d915f121864548b0f048e2182531c33714c52f1e1a38048905b20b454a4bc3947a457a0d0c04707bd06160f581a101f204140c24bbf92e20bbc4d84b31977e43945984bbf9ce2386c0bb8f72977715342958b10977328dc5dac3cf14692b160f58ac497572eac75e4b9580f62e525d9d1b7225d2ec65ce8a80975f0bac8e74b5986ca2d62455c3cf11552eae77c91ff1b2d066e0f5819a974b0fcc215419b805a066a27ec4fd23711d468db81db08c609c433091cf0ea20c643a2873908ee) (ReplayFast.packedGroup 6 0x1eda3dcc30305410e3e2bd838f23e51ba68db898c889b139c22684d480031ba43698001108d14a641984e7248614a426a445190a619a422847898f72133c00b838e88a3199c22845298a5207423afc6a511010a8e072878884370a8c10d415b816e056c85347259b0e43746a7471fa1b209ca389c01f233d0a7e0f58ab510d60a7c071802a8e07210c6ea46fd8d26232439d429b8c8202a414d4179891e05e44fb46dd885e237447c42458fde09141258e388d6f39fc6e7824b1c811a0626e84d91d75060e5838272801b00340c14191801a06420f8c00d03e119fe0068a3e8cfb0034381429b801a0a6a26bc00d09ad19be0068af4830b00340c24651801a1f62168c00d05a118de0068ac681e700340794635801a21b2315c00d17311616006858481c70034071415b801a056a313c00d132117e600688c68adf00342b745c5801a22fa2d3c00d0df915e600688c28abb003435b44f5801a2a82271c00d11b1108e0068422897f003431a431d801a0c72258c00d115912be006886682d300340b4401f801a007a253c00d0ab9124e00684b089230034249445f801a1242226c00d08990e4e006839286db00341b6435f801a0d7a0e8c00d03a1073e00681ce839700340e54451a18e0f9c91340fb801a03ea225c1f703ea1aba218cf411e8e3ab433f8d8485cb0b9421840f783be03da218c9f7095e29fa20fc4f50f79106e0ea90fc87e323fc4ec81a9166d0e9e0ec91b713650e7e1e983c512950c5634d85b711010c461f88b6e859f0b3c1ff83f9080a426c28c851704de051c4f28b6f13ce3edc1c3849b0bb63642167c51907fe426c20285170af609c4188921f04de09a4167814712fe25042ed906708360f4420f4311a13609c428c8a14802f003427285f90bee141c228801711c109564c6898f07aa23da106c9df0609073686c84c504a907260e48e6b06220114106839f1c9207247358d391c7a00cc0e68e7309ba39bc18a8373071239b413c8bbd0ed10c560e48e6b19460c466e68d39039a39cc71e82110e0e1b6c0e68e731c7a092c7eb800509ba117c73842cb808a0e7a113c3f50945083669c8e71070e030c0e68e731c9201348fb8e3c839b073473581c99a720e0c0e48e48839b07341c48d390af613b40548e59028e12f42a788b502fa224456c8660839b15ec69c8e49009a1e246e681cd1c7a00cc06280630d9a1b5c01c85e31c9d073669c83871ce1072671e84e31a72013425f88911cb1070e2de91f0837706ec0e18ecb04963de20e1c247049a3b920ddcde71c6e092470f4083801a020a0c0c4690bfe05440ec874d0e8e1bcc3a187d702fe0604831844b0c56034c29e83a6833b27544ec897311fe1c7c4ee41438ca2189a07fc1bf059503467b68f750e4a3b12039c30d0f7501a62bc8a2a801b1f9c7fc87e700d22eb40dd807309d203fc1a583ff07e600345e9406983761f9c0a1819d1f1a01cc0e184dd06222fb4034838d07e62fdc603823f07fe03441068227182101a618881bb0fce01cc07f81c90d02073433e870f062a300c5d28068862b0c443f3819d17da050c0e184dd167a01343898bfa8623050c0e184dd167a0134125845f01a1070e0a18fcb037606740398c2f07fe0fcc0688d1919f613842d341bb828602643f3807309d203fc1888681039a19bc0dd81c3062a129c1a5818d101a00442b8857b077e1c3c27d838d226a14941d2851f08621714606891d191d17164a2847522e110c607f807309d20d2c00881cd0d0206ec33784a7101a1c3c04c81c3077e13ec29283a50a3e067418a8311226a06342bd85710fce050c7c684b7125e2f820cec07309d203fc0d2414382863f2c62f41438ebe073434088270e1e1f9c18a8311226a01cc0e481bb0cfa2fc45368bb718721eac36e87c3033a10041f980d1028610ac54f419d97e203fc03981c90376070c33e8c590b8a318c20283f9033a18dc0688143085610c2413c0ff10191f9e03980ff194514c629888d313c503fe03981bb0fce03fc0e481430ebe034433e8389085a146c8974803a36e176a3c6c4dd0f191f9e0398389039a1a041df85191ff21f843afc66f03763e8a18cc04d01861522039c0731ff20c62190c697064101b603682568487090c895475790de0eea3a8c75715a11cee0ec8540855f188426c82ae8b97172c4134191911a219c0c84739818a00bc36986dd00c200147eb4243848609244d142439d36090c75e441d930a26644e189cf12e210744d542339a3e2cbc6ae41f1898a157411991bd03e2073a380c8110baa2aba0c1c0950306046443346e390ea1062328c65116ad18460d282a0835b361475681ad0c223d320b9c04f02e51b2626c822701ad1b1e80182711265000e001820c8b4f089c42643eb80f63f72113c7050f8a1c1c01e8581044e169a05cc023017108ee31f823a872b00d41ca437f80260faa085c37f0215036e07f80da83e319e40f843b7927612641db46b39b361ac613889c8817f13ec05f469990762a5a143c207050d03ee02180fa82b707ac0ad467789f61cea33ac3c112d116c66ec90dd1c21020e0418234877b144c1de459d8d1e1a245b0459392da23e41e9866282f305e444e8e1502ea3992232cb4d08ca2d122bac663079e22822b4c97510062e5c1e78b928a8f15a427d83b88a4f149c34b868d1711149e59486891659))) (q (ReplayFast.packedGroup 6 0x166c38f419180be09ca0b1cca30712011486c81630132064416585610eae09cc17f917a8323058c2748ca307120114150829908f60a1a0b1cca307122bc43bf86730f5a058c3558d3e82c7328c1c4877f09ee13a457887ad00fa01141eb83671f6a0a741038524819f198c4b683c50a61026e2a782a30f6900e619b8e5b0072372c4318ca31cba0dcc69b804f06da026c1028331013220d47268e3b0186222c10f91d681370cdc72d80391b96064472f8ca3019e0db404d816310c6051c73184e9008a210489783970a0a09ac0d5845686db058c01c8dcb0322397c03e83371cb6218c02287ad0139033e0b183a90072372c19b8e5b0322397c4318e5d194634dc0278e6306e6011423183ff10961184209858106ae1d943b087fb07ba0f8472a8447019e081c7f9852f0879058e01c8dcb066e396c0c88e5f00fa0e840b184791a7d058e19b8e5b0072372c0c88e5f00fa0e847cf8e4d229a399c71d823f0d8e026e85181630135064619b8e5b0072372c65181911cca0cdc72d8e63093600e46e5804506e60e2472e83ab071a1d8c3bd876f07b244441b6438d866e396c1c48e5d06e609e47234191871a0cdc72d80391b96011465183ff07e60dcc1c484611cc6398469b8e5d0b02013c1d5841306ae1d943b187610ede1fec1f091111caa033c72682070eae01ec5b18553032100e669b80391cce38ec12583e3000900e61f180c5066e396c2bd8e3b09d2391c02692530d9a1b5c01c83a687c70e1c73143a7a306393219bce3b1a6e0cec19b436d8186366c7264337866e0e0c72d43379ffa396a19ac5f70bf21132196c03b006a010468f422fa0161f82002c0c509ba1ae44028707000a30120b2c2e502ca18e426a822f21190c2e0f181dd130506260c48097012a046425742e78b7e041c3dc42a9906226544cb426b9f32143c2828844835315c44c3853d022626cc6a487470e320bc40d488ff011a0f3412889d104e608745b841a9930e14f408983a713660bc40d490850cb6479a0d4c46308d6428c4eb415788e6426a089c1571432101c19686930352044c51885c703be10ec154415793ee09ac0ab832d022628c42e3868f06da408c13282f3140228342ad80a7043e095c3938301061a1eec3008a3a83530cb41858a19066e281419a8a3704ca04b45008a0d13ee0b9c51d826d03520f8a19bc32d056e101a19ac6df06170cb415c840684df28d41e88bb904e22432089c1131f3628120abc26f146d044e089840714460cb415b8157146e110c2e489090fd61d3c19a8a19066e09ae136890c82af0cb4087830b04e2243432b81dd0dde1bac13a871d02ae19543498687143228ec1358a0113ee029c12b86c5043a087c0a6860b1419055e1968271121a110c6b886de82270cb40ab890d022628d42248a19236e25cc15c8441246a0f543a483cb146e1f8c517844f0bde2812227c35d1f56071c227444984de1122227c5e11015112651b8113146a055c5794113916a044a0abc27102ae19ac3ce82a5094a044e51d811313ed055e1968271146e1a3c8db897320560a943ce826d14321c8c0ab4407a36e25ca196ca390892101c24c8bb9065911262038271121a11241e88a228893145451c440780be28e451a8225147228dc48683d3065b146c51141af8a7a23a2089c11300be28da089c3ed145e06bc50c91b7022625ca0d7c3ed145e16ec1e6890c822714f40ef82ed079a2434851846308e6044c519415783be0ae48fc874d0f6228d45da84410792127c1968157144628bc518835d07ce29da0a1c689035e1f8c0a185ed0ff2197c50741af8d121f2c3fb81ae87c724341b6c3d514690b3e5a68b450f36288a001c4e10b02188c22487d30fb61e04384800307c50ad63358679089d0386203845f01c1086e6968d1f0492349202fc05f0a1a1464433405f90d6145c02f851906221aa47f288610af60ad413782cf116a0a8437388f30bb6269c416405f90d6143428c857b0a2e09c415a826f00be35047318fad1b9e1adc29f405f8afa15dc13782b504d221ac28685030a3215ec28b82710ae2017c65183f307fe0db428f888d08ea1ecc90f84c511f6086a3d9c7e50a7f031449144759d6a3d944bf894486db026426a836d0539086e1388571111a11d410d8e311eca031409988fd11f221b447144759bc23ad42ca80c511fa23e44368a088437137423a89451be2384c3fe876d009a1ecc11886ff057e0b2438587290436382a02fc57d0aee21ac28685030af609c404c857110c21f64414840b08be135428f888d00be21347b1405f826614fc76e8f051c623e2402680c509c2017a29fc2710ae214fc6f08edb1dbe031430f890a8a7f11d4719853f1c5d22366948d5908ea36fa436cf9b0ced21367b38eb51eca14fe26e884d0c3e14fa435c2b50a1a1464435464788021014323486b834a051a433c1a50569218628685191f5a0ad23f2ce331bc238b42ef87e51b9d1fc67db87f090a704dc46a46bb8e0a12d435d4827806641ba0b9c37d02e520361e884648f0f1e1c52147ff805a0b62317c76d0c5d1f9e257921e8fb30b3c15a425b84b608c23e1c83f12d91c7e13980b9013915ae3bf871e84bb094c198856a80e709748de400b801601ca0f4c00b03d1133600584cc86b7002c1ad47bd801644320d9c00b03651b1600586c48f77002c3ff47b78016) (q (ReplayFast.packedGroup 6 0x1a8c20f818d003a2aa43bf83e9223900760a3841f031a00b45548b110efe13ec8218bb1096e269c12287e7026e0e1c4e0401387be0054274801307f216b420f83951076007429983350a0213ec097c77f0319007641d85470039004e0d0814707be004c65184e901ca17ec44085d10bae1e5402f829d0c220a3416482be81cb15ec27680e5235605f40b7812f097a13b4072833102fa02641c4893882df153c0728206825f0d8c881818c81cb13b40be91ab03f64264133826d236e178c25281e1017e03948e786610d8e0c1c1198075007240d409781351b16364424d8b6717022afc1d691f9043e1d3458181b3212605bc0894233883e146c1c940e5880a13b407281a48437086c119824b048e368a1d8c02100f619ea199c0bf06650e967cb904b07490ebe71a823d1e550e7e25c84c314a10746492899315122aac5318aac837b1a9428881d103790e062c0841307c10cb61968d611aa600bc6ee408590de00ac042870e857f487c5d840f580ea16545ba889881570c4403a407d8af614ac2a684c122b203d4255807d015509ee3cb827b09b6072a13dcd930f2e09246c2839f1a6e00f481087070eb61bfc394814700f62cfc10280750192032c133879f0af244841c084c3057e0b246c38d77008a0fac13d8553214636542c2912e873f1e5c6c98249073a36120e5cfb11b0d021604281ca872b16b441d81d0872746dc138866104ee0ae413691ce86c7250c1cf8b69078e254a1a9c8a10a620f2433143498b721b6219fc6930d1e29ea197c68d119e18a2184c1b924990b5e58b84f0859f34f43ae86d307290a2e27d8162803b1c3c3d186988037003c00e801b0f421a0a13cc1a31a56044a11dc4e502c502fe2bd80bf0476081e05f82070a3602fe31d8633072613940b1863f08fa11dc4778881017e0d241dc841e844f46dc4e04203814204a421140759b1e01d41138ca3135d01d61138eb5059e3d9426e83731de601d47ae828b10c60b2c0618b1710321c5203ac37306123bcc02682271d6a0b3c7b284dd06e600cc1c48f5b04f201d43b48f150d861b4c384807b0406018c8b4825301860924890819123920bd47a342cf86e6089c2bd8ef31fda3d741458389008a1acc7ad80751e290a2e1b98308844f3bcc02f82271d6a384c06283af1ea60a2c0be8f6509ba0cbc78a84c504ce246a145ce131d6a0ebc7a980c5044e3d7441083b50db600e4383916909c210147b342279d6a384c35f897f047a0cfc2bd8f150d7a1f7425f8f671de60dcc270804d0ea906be145866c833b22f401c8595026a43746c340d7a1da035a078c04113d500fe01f803d1b81035e1138099035e0d8c254900b1f46128c334866707ea100c21581bf01ae03c416b82d90b2217040ce84d481e316cc3f8829681af0b7425183f51f4619a48188fb70d0a402c83082270b3e12a445a840707da104408985db01e2109c3d280d717122db41e68956844f089c2cf88b5080e0dcc8db85bb20c2128c1fa84031f6e0b3c16e81130bb603c42d48308859f089c25183f5080e3edc20190610b7646dc2cf88b506620dcc08985db061200e416786750b2a214c09a82490e490b3e44780f0844f0ffc25141af844e24f20cec22b04e5049e0ce898681e326cc4ee835313a9035e15c873b0e8e1f5c2f282ef01e211a406b880e81e3101c0938b4507da286c2038b7b05de0ae439d87470fae428c23180f10c5a2a3a078c5e501e1049e15c873b0e921f8c2f284430be203c62038411201622d4293842716f60ae439d87490fc61cc43a281d502d603c41ed83b1024e178421d888710160b3c22183d3129e17cc851865908c606bc547443b880e104480588b5084e0ae40ea843b0a7a2a3a21dc55924350ec65bd82b9060e10ec56e8b450b920fb45b285590f6e186c90d40f1880e2dec15c8307201622d429384111f6e10ec56e8b45223217241f6833116ca15643db87bd0c361bdc7b040d78822402c45a8527080e109c2d082b90e761d1c3eb874d0e861bcc3a28307140e05fc83280250bfe1ccc07883e10f161e14384876f01ae4514223812f0bce122c1d887b6888f0ae475a443b96f6194c56e442782d62cac5c58b011a921d343a386f30e861f5c5be846902fe281c40785ff01e216044048848880f11cc22843e3898612ec0b143dda04a0e4a1ebc39302c50e96349868d1751091612287ef1c8608f47284081874a114c22a845901010f160be920f07710e8e22e845b0ce601f43bf83a2874f2e241ea8b84831f13d40c78634871b00f4124916286db092c00243378ace09ca198c33109420cc4815857b0a360a8a198c57b0a690a8e2a782078de21914051416380be147204dc09b020e058c15041ab826a19820b1c09b020e06ac04a80c9008a189c0cc82f908160a74103811901d5026e0d580c90196328c8db827102c60e241b9804509d21cb4151809b04da3ed452b84231a7e3dec3d0851b0a120cc441187230a720ef48ca8a9902510cc68db84e9060a232c142827d0aba183421383f31482030c82b856309060a1a151c1ab04e20cc4151854e866306ac19b90a306610cde20082a08663328c52b8079008a058c42f872d09d2193405485090f5e158c43486c6850f3bd47b48eb723fa3642135c9e1154e0f3457e41ab8b120a8404f805f008a0bfc6dd8ca3032613a4284829d0816) (ReplayFast.packedGroup 6 0x9f403981dd08e607bc0e7863105a107be2de91b7085e09f427381dd052219c41eb83731f4607bc1ff89b483bb16f48db81f9085e06ce25084a30cd236c20c1c05f0b7a46dc273812d0366099c805842f234a09741318183037220720d9c12d00be125409685bd236e09b42178b0d04da030c81590a3094a19a415882ad07fe11fc0df829105a60baa096d1b70b7a017c549812d04ce099456583d5124504b68db85bd00be167c05385bd236e09b423840a78ece2a4c12a8273062e0fc4186855b06862a9458787a7153a1a3c0ee80a70b8e04441ad85eb025a1fa43ef8a6b03661c7416143f192220f5452a43ef934e0fae586807487cf0f9c25b43e9896e487c1f3c13b134d0f264bc88f4878f1594387417d860e05f403a43b9870e01d21dac0c10e1d0ec651e878d10ba3dba1d7c5c9073d0eb64af83e4873f24fc5378540872f29643cf876c872b2964890876c8727242c4b1844112cd0dfe7568fb11e8100fe01f8e3e86c31eb4800434da4660a2c3564307830a0c1c03a8361080a004c1a681470f5210dc14583ff0d590d866a7855f1b0d0d360c283070a360dcc03a8725051610140a38b0d14821ea2183cd4f04f62872177cd930e2a3bda028c05d00a108ce1ae823285370e0c3604055962a01541778568851713a41c4828a847740b4271418580be0c1a00bc05f002e061483d823b0b5e14a20c2c1850151005e02f829b0c8202a400b4339879a2a2a19ac6e705410c8647c8663079a14c218fc87d049626e218ac897111d0b4e16982e4860f16fc2a742a58d8e2ebc1524303a13216fc20742fd8152299a175cefd1eda3b144278d9e857f13ec11d429f867202fc4584169a05619a40169225155205a4216425b86ba1b1a122c32304e508ce1dc8099097a20ca0a8c151099908b6438867508862c0210fc6e5075e08fc1258e0083c3132c4f685f881a3034470d41a99526246c1e98a80830b15ec3c4418180220ec20afc4c9073d01fe03f825a80830104413415b84e2112a013c02706fd047e2b784d4822b003c5ac40f7830a35f206ec0a901b902061b98b20805309f4155400b893206040f08271236e020430480f7044e09b48f7800b0566419c08a8ad480170784138849908c6060404080f70016288c13691ef1692089c20f849b06421d243c787230b7e1dfc1a6802901de102c1ed83e7243a2d0a014c1810932078424d800b01ee089c1388a2304da47bc5a483210e921bb4014841b168642b456a40f78932078413881a903c246dc13883cf13b202040c0811f15c20acc7f481e104e20f3c0c08081023e2b848db89d9093a126c376878f0fc603dc8db827113b20df48609075170e0c545b9411f879e1824138811f215a2dca08fd1b704e20f3c4ec82c5170e045639184188103002c0f0827101020f3c8ea408180162b8c511400b83c209c40408499083e060424d846302be19fc005877f0ce631cc63d83ef07b6087c0918bb102b60f3c5b98ae1022a1e4c3a782e7023e2e220adc499083e0784005877f08c606040af867307de09c40408bb10cfe087c0918c7307b631ec24d8ad5168604543c9874f05ce2d3408fc31f0351020624c92068017126420f818103c207ac0af801f04e2002c902815b0c55002e2318499083e06040f080b70102127424d88a300150206387867320d1002e1388b4903d6057c00f834d083e19fc1cc83970766056c10f8b4307de047c2fe8ad5010241d42e78abb0f22002a10fcab3214d081e07a811c830312641038181101a09c439f420783c209b40f08271040e0f3c5bd8467022607ac24c841f016e118c8f7826717622b048698b0521260bf45ca903c83c312640f04207968a119c173811283c3017c0c641a984da47ba0c0c49908ca0f3c819416f96be2a52093c53d0285047602f89d9023a27740c081a9024e275c02f89d9079204744ee805f13b205bc093805f13a22ce409389d703c208740c089b303d6081c05b90cf0e8e1c64066808b04a2261a0f0c21f03d6078409389d700be27641e4900913a1078602f89d9023a27740b7808b024e06040f089b313ae04744ee805f13b208cc4cd898705da1c5c11689ad0e8e1f5c34a89d505f20852119c267043f017c0938b388303049c02f826d1671049e83081130302047402f854f11fe087c4ec89dd130e049c04f853d011a11cc71a421f823a2774830846303f2017c0d489d883034184089811d13ba402c4d982ef1a92017c4ec80c32146060423989d4840f047410389dc823b017c4ec811d1382087c1e984a511fd087e08e89c102b3017c4ec83cf13ad047645a805f1672146c2df805f023a44bc1198660823b146c4ed81590226275c4c3821f1366017c4ec8d630e9a1ec4175811d208e275423182450b0d08ce11991f50f3909163048987043e26cc02f89d902b2044c6b187490f1e146c4ed85bf105e1c8c85c879d06c21dfc1cc89d3069a2d3c20b83db081508ce3ce923706ba19e44ad8565178a2b6a10fc05f04da0fc20acc5bf090220bc1818723043e07ac05b900906c2025c04a8159053d087e02f8660840f0bb44c3417d826a00e20b7c53d130d04be2a28b4a8027146c009401d896e269c0998244802b04bc20f401387be003c0099233044a43b41f983ff03721764477911d077e017c1b1401387be00540078ca3034213a407280130cd6)))) (q (q (ReplayFast.packedGroup 6 0x37683080a9071603ec2ca88b30492229206bc4fb06ba058a068d1b70239029e03d906100be1f82048c07b020e0c5203dc015034e0124048818500f616f48db80a707c60dcc06b80d1085d035e2de80a707c60dcc03d8049012206147cd812d01a3296450187870fda090a053c4e7236e16f4054807b009202442d9818500be0ef426a91ad09f213ec2b5883f12da2214583865d072e280c09d841c8123005403d80910a1201241c5802309ce02a42de91b70b66135482180a704ce448432e85da814f2cfc839917b1fce064414b822b076a0a347cd8496812300540118b3f0092017c2de91b709ce0f8c0b1890509f213ec41f815e80f701242de91b700ea01ec048838b045a0dfa048c0492016024403a85bd236e06144af838b1021024601185bd04ca0e2c1f1823480f700540d3807a81132e7c1a7407b8b7a0c1c0248015236e01ec1bf80750cea2c0409a8441007225bc20190a31f4901ee2de84fb09ce058c0c28373009246dc4af83e505ca0374149819d0ce90126011801514ae1014011801510e60ffc43f85bd051626ec0cf4015802a10142de828b030a01241ff807b034605e203dc62f00be16f48db807b085e3e6c096407b89e2086c0e6813b0cc2428c30b401580f63e6c00a8185009216f48db859f023a022403a848f060e297453a8a9502720eba044d1b7023a01242de85db03661974830840311ae0c5203dc5bd236e061403d812d0eda086c09d811c80f7123c1f540158092017c2de91b70d5e01ec0c28089002a0f8c2d383730cba123489780d0802b01242de805f0d5e008c03d8089167e02a400a844c811306142de91b707de13c40c1401580be13ec27b838b002901ee02485bd236e06147cd880300ea123c3d4404980be16f48db859f201609b40c2826500f6017c04480910806012427385bd07ea09b480580a900461c843a883e306ba1f82048c08904ca061402f826d201616f48db859f023a01ec04883fd0c5e09e42ca81c52021024605480230b7a139c204872109f6058c1b28b4e80f744bc03d4089830a402c2de91b705160fe4202872107fe44bc317407b80ea1db4053406b879225da011c09104da017c01185b5045d008e048826d011201ac1c583f900f6008c27384d705a10246044802305a602448db807b00be16f42da8350812301ac8db808907160ffc03d85bd201607e2044c07b00d6008c2de83e30112402c04880d7107e0ffc85182ea81af16f4044900b00f602ee8db9066811301ac01080230022139c2de805f235a10f42df80890d5e09b43f0408980be16f42df806b0042008c00884e7235a10f40c282c102c60f8c03d91b707ae059c044809113ca0d4c27f8a5104fa06dc148829307ba23ec41f80bb10aa05c205dcd9f062a3b141d88efc812301ec8db806b004616f469a80910f8502262de84e702c613e41f18023236e02240db832905220bcc52883dd21c204a2044c5bd00be09b4132818509ce058c27c83e3004646dc47589a1011101ee03d91b7060e01ac01180210022017c06b80bb0715035e03d9061116a01ac03a91b7060e0e1c805805f0b7a139c2cf816309f2035c0be89711362273409781d9073e43842e389c481af0ff406b412f92e2272c4e389b1139e0764097859d177e1bd2097c82b138e26c44e7817502ee0cba06bc06b00f624f48db830700ea008c010801100be16f41dc80bb071604bc08e40bb80ea0ffc20284a1214600e43358135087a185a048c4e707c60fe426b407b80f601ac02f85bd09ce02441c591ad0029024602f830700ea46dc2028085835600e203dc07500d6008c01080110b7a46dc273843d0b6a20ec2c784d7225d01ae27384fb00d6008c2da825480f302ec81583690c0501ae04285bd00be13ec2738163003246dc2cf84971f3601ac03d835300f201d203dc1f701ad01e65e68023004200448e780790d06074c56f83af04ed01e6011802100322acc089827715be172437e406b8b7a017c27d8019092e3e6c042818509ce058c14591b70b3e0c8403a830700d625640d7818b076e11041cf85c903d901ae03a806b007204d430b406b86e601ac1498079065a0a5424785b1018a024436a86cb00c6013477882e11ded01e61b9802300f601e40ca88cb052a235c1d642b792b206bc15b844103db2bac57283cd1259021602f826d045e16f402f84fb04da0994805818509ce058c01191b70b6a0d7426a859114a204a4042867d092244bc1f78089858604b2042c5bd00be13ec13285b509ce058c1ae91b7004613542c88a510252021427e858d017609b40da832303da35d4039809f01110216011802100320044226832701090bae0e7801109ce0d2c169c5b307790b460c2812d00be16f48db84e72016099489782c3872e0a441228a510cfa04a4248921e839f139c0e782558b6613520f7d12f243d073e0e785bd030a04b402f91b70a1213dc88383ff03de15ac3f081f98366176a0f7d00b04ca279439a41cf80be16f48db84e7107e0e2c0b191ad09f2057c805801482bf09cc4b6815f17962c1a096c1cf0259077602f85bd236e167c13680a6839f0774805840303ba060c102805f0b7a46dc273842f039e294415682970c8619a48158fe5120609ca0e7d1b70b7a10bc0ee818304fa01cc03f903b039e19a46b5870f07fe020442d8884839f060c2de91b7085e) (q (ReplayFast.packedGroup 6 0x3ca094ca6910b208fc813410b8bae35ac7cd808081a746dc1388575017501868db827115260f3c565404f8f420202018cd511d8a00c4764857b1d5a04ec1c381290606089a018cec51aa20e1c00a8ecb09b2013c76180311d8a35440308ca30802058c7c681c9051604d42f2872e80c33b2c018853b1d8a3b1c326861f09362d7480592330a162bb4756404f809e0fec0e4404f80623b146a880ef07f23b2c1f98ec7009e376c1c3853b08c6187c0bb864d034628b2027cca300630dcc7628d5107123afc02781611d8e10041ff83f303923b2c7618031026a042c2c080d308260f843c587830da61ad403083cb06ad058e75f853b1d8a35446ed816307e60b5c2008ec30392034c00a81351d961ce43c5838082c73afc0b98ec082c33b1424d8463071214ec00a8ecb0c9a187c5c2834d2136428c919850b00b609aa0afc57b0251056e16e82e50cea422c48f8a60829b041c7d2413f823e2d1a09ec317017504e647e89cb079a270a097c4eb0af619043ee907b041904b60eb81e3142d045608a8d888253153c45a818d0a9e22d43f083890789049e6918d65047a353a08ac3ab1b15014e08a81271a9a3a1c00a80530186137c7ed41278af6153c00a81270af63fb2093c57b024e3aa402984e501ca460c3f08aff1d4e353474a83a909be1dac3e74127824e109434f84e5017e0bf2093c4f909ee171414c411581ca3a9a052c51b07be011c0a340598802051a01dc03b0df5002e1388aa9022a2c4c8db811d03be2d24825874d0de601640528b47083e002c08f8a21214e04d418885d5022605fc8638b44814b09c48db811d03be2d2482587450e3a030c30180b5244a029455d8abd04b2095c8f3804d043a47346fd8a8080b309c408a8b13236e04740ef8b49024e04a40fb80b5244a43b42528abd00b2479a094c015236e107c18880b711de1c3a093c115162646dc08e813f15aa2a0455491b709a2419c50e411f8016411a08ac02d01e607dc91280ff8e2620fa079c271155203cc5d880fb943a0e0c4f940f384e247bc8db811d05660ae486584d1095a0f3c57040ed84e22332075c2ef1d71038e114866e81bb204438090f481af1f4437140cf843a0942065d1b7019625f2066d1b704e22b5c29e8a1e819746dc236853d13dd02be34b833f14f9029e13883330a9d024600a814a810b175c00a90f080f72aec5a08b1316862d345a280af082901ae05f909880b7128418484a2800304d422280010f31016613885ab02de110c068404985420a7417980ea8057017c48090230a360632011c5370acd00562df8049002a16f414891b700b601ec0118205027a46bc155881b0609008e01585bd09ce0054148805b00f601648db805f0b660ef414a80850a12061402482dd00460c140c1806b11be05840a681b5038203fc2b38337019a198c39582a90116295c2ad836b08c602443428c4311362d6c44c868b136d024681581e1078e0d4a015c5bd09ce005402d805900be16cc1de80850a1201240119043060a08ac1398b110122169c13f8029024600ac554804510b50246357815b21460ffc044c01b10b5021602d807b0b7a3e6c401407b802a46dc03a8307052a00e409a811c80d7139c284820c80b701640c28049002a16f4148802300be46dc805826d064a1424132805b00d601d4044807b010a0244337871b0289024604f89a6810b026427385bd00be125c08f8fe70292169c4d3407ba36e16f402f801500b609b4805806b00ea0c1c27380d7052a00e409a81ae80d709b4024809f002a008c13285bd09ce46dc02f826d00d63e6c0c2805b01ae0bcc118900b069e0adc90f406b8b7a016c145801504ca016480581850092008c02f91b703ba09b48058373052a0bcc118809f243e088c00e84b702da071487c806b011a375202dc26d0132402c02c81850092008c2de91b707160fe402d807b2392402c00a80230b7a46dc13282f3025a08c40f7405b868e209202cc0150046017c2de91b709ce13bc1f1816309f213ec02c900b04da0c9417983dd21c227940e7807480b3005402f85bd052a139c0b184fb09de0a441f18a51235a0b748db859f0ad6033c03a817d060e0e1c4e589cd139e049c4c24049802a16f4273829100be46dc02484ef07c6058c8d68a5109f213ec83082ff05f21abc2b583dd21c227941a98074809316f400a82910046012402c828b07f20d1c1ff840517ca0d64432805b0132231203dd12f00e90166024840507fe0d1c2de84e707f20a2c830818506e6005401191b7030e063c43983a30a12030c13687ad00b2133c03d8931027a01d41838039050e04d4163883680f716f402f91b709a60d4403a40598b7a017c1368023236e04641a9805f236e01d4042830680930124830801500be0bfc17c830e809314241c59061002a16f414891b704da07ac0248aa9005a0dc406682ab020e1a741ac846307ea03b421586830b86230445c811d0bb60432024c1eb04ce0e2c830818506e6005401185bd236e13d40cc8193030e032404b840911e210841af84d300ea081c0964015804602a400a804900f6418404880c90196029c1c580fb00b2038c14b405981f62acc08a8059003e03cc43d40a78192017c2de84e70ef2107a048c04900f6061400a80a90046017c2de84e7014e034404880dd07c6058c160877909f62b6408383911105) (ReplayFast.packedGroup 6 0x3abc6c38f0f179200cc133807d1ea201e41d49111177a1dd203cc27100022d2458a8abd06a901be00b80c31ffa353c75d84df190a3a22035c05306fd005e0028303002d014e00282dd004a09c41818001169201ac29d91b7030a13947f6866504ce07ec58a83c3157a48aa022c04505ba002a022c005060600040298ac50089014e13386b100a62a6c1c1812680a714ec000827115260f3c53c821314a901168db800103b6099c00283030a7609c45a4804514e6031c5294045800a1ac40908a9b1ffa376400286b115360114093802d04e20bec244812f1d76137c08c4045865a001435880c3060a186432080bf1ffa3aec6ec8e9700de023c2e587410b060a3c0294005818600940028f571d5e361c8fe8ef0800b00140228025012203cc03c83191ffa3a2203cc27b1a9d01160128725008a437475c83191d1101160618eaf01220902002c0150296024c0228025000901164f98a1d06322894744402784e204fc8f74025a44601d200fc5bf053d001639285b1000a046200dc6f906fa12da000c225000209b4401801b15522d4c158401b9f3609b400a81f70036026c00780bb20c2022200dc01b008a418403c80a08037003c05d902b214601e43358473003e07ea000c001002a0b74054826d044a12940fb91b700ea4184116801b0a2614241508165169d00060138001002a3e6c13684a5214640ac83084730cd20ab4012804500862c6a012d02b0cd20ac40df81f70036199c00a80a71f36030c577872d00f20b6c24b895f14ca06b2000c027044a07dc8db8001008a0a2c8308a41040500061368015014e052c013808b044a12940fb8499236e09c40418411080e01d481590610cce032400d80b3000201ec012816f0886067405883e48167036c373837e80031e5c4af8387000200e4058c85711b5020e00a802703ee46dc851906108e6080c0218b1b053901ee06188b701d5009e85191b70c064894041811d08fe044c0ea8473016202cc55480b5094a07dc13880752056402c334807b004e23ac215816907b60fdc5e385f515ce03745c685a480f7216c040807a81bb01d401c85df0b2a04d43be8d868107180c0588aa9244a08948db828b00ea428c2008b3308e600e41d08082812722dc0854083954e047409a811480e300543af406d8132130c265836f161101a602f8b4880cf35440338fb11b2d019e03180671b46002c0af406780c600546d2853b00ce068420083891b4219346cf83fb1b32187c24d8d9d08262e143568b7680cf349400a8da5039209e46cf86c91111018e00a809a80c321f418f811a809f07940969061163100ee0fe8201049d002e554802d00161ac4181827109ca005442886910076139416083e3135240fc2a5403b89ca02a4283831d0ee2132c4d4400b801600be00a82a08017002c017803b091e086c554802d01ee46dc00a840104da1db4326813b078100ee10d8091009e0e0c028803b1da5014612482471c49013e10d80c3009e47fc421404f8436030c01d804f1d2100ee10d824d0e060c646ee402f80162aa401680f701860144030802f002a0a84031809100ce354c68f87d5007601c46a58ad31aad019e03390dd1b59019e19691a10e0e1d6c1a084dd1a4e32040498da904ce13146b44063802a46dc200826d0c9a0584438402f80c2002c02880c3005e00cc10491d70e0e0134368806702763c140028df0805f002c0288aa9005a03dc4fb80c3005e3a444c08de502f63b842008091009f3214769402f80c2002c02880c3005e375400a82a11bce0c6426c8ddd0802428c5c18ac302761ba2017c00b00a22aa401680f713ee030c0bd802f009e013418c806305d2099c36786cd0f8a1b5c3e08c6900d200541508401055e3b8a027c0c3002a3a4c26c8621009e370c7468ad31d0901a676784c51d3501860058051155200b407b89f7018601840bd8175050e00e4041802f00d23ae400a86811d7618840278dc300d9020e6a790dd0802361a036ce9715a63aca034c00514163bda030cd231bb237ac8fe8e1680a32aa401680f704e22a4c1e780ed244a40240fa896f00d20184028406981de3b32028c27115260f3c1b98aa9236e489480486e903ea0c4c4b78a790052037434b8a5f021e01a2005caa9005a03dc8db82710186002c54989f704da099c00a808305420a6406f812902c60f3c3748a5514f2156c82891e70e8a1c740308d851c1e3ab486b806d00a101861388a93079e46dc03084d112f9058e0d681611426134405d41618a3611c2094c26d005a46dc06180a903ee489430186830166011c04881290e26125c30e83731f3610bc1f2412986ea2ac45e18baa801713c41368267002a131415081290a22146c0d2800a825313c41368aa902c2129c0a281f702510586136848f155246dc01485da8253120c24786c682333a243608eae804b27dc4c58983004a264a066c0cd1425042e7ab80f38186364c6428ef681071cf44fb404fa2e61484848400d8086003408c8422803f0d84800835d1fe6132c267818922f20284021801515f1003e1b9810b07c60e3c07981f704da099c00f800f1552020c566401fa36e047454a8a751f360b14546400f86e6042c13880f303ee13bc06480151f36262400791891566013a007d11d003e003c42b8fb5054103ce138837302160e3c5ce8f8f016e099c0948b9504da))) (q (q (ReplayFast.packedGroup 6 0x23e02f8a44810f017c570407780be2e8a037c05f149901ae02f8a4a80bb017c560405b80be2e1a020c125008100f6063809700de0b8c03b401380a23772006cd2f1b8a092c6af40059f86003a001cd4f00ba361c072806b060e365457d8d9300060454691400380ba361c072806b060e365457d8d93000a000c1ce80870072362c01e827b1f4100160068d23000600140798038800b0c1c6a7803d00ba361c0728d9309ba35940358d9515f60012006cd4f00ba361c0728d931aca148c03583071b2a2bec82e4003860e365402e8d8701ca364c0068d8b00d636440338d4f071a092401c800307f63632006c08f007201ac6c8805d1b0e03946c980670c4a017c00984050c9a00340948a270516016a047c06b01de01746c380e904f101ae02e8d8707fe01746c384011b2a01ac02e8d8701ca364c0478067068a353a035cd230072365402e8d8701ca364c6a783f31b1a1b2403a405d8676072c6a74059802e22d4035401780ba01640358269156e02445919193023a29d4088815702262cb400b8b25086a054202ec06b210e016602c80b10225016689e816b00b2024400b8a7501062d6c0468e31236e2b2202cc0590a362c4a02cc06b00ba02440f983730a0e08ec8308113112a016400b8a75010602344de405d802e043c0488b23023a017c594843900ba2cb453a913d0a7a36fa058d06100d50246048805f1651024603585710162045c1f68b1280d72c9c02f80b2804703047ce896b0122008c289806b051202da087c3730a2e032c05f82fb0a2e024205fc5b70d361b6408780bf0c9501f600a807c815f15c4057404f83c6013a094c3a70019045626e82110d76417207ec2ff23e103b6347857281c319dc41f407d8af60cc4805807d071e239447780ed0a5a27d42b340d7a016028a061c331014744f4272857b22b203940c2854d2356030c29580ad0142146c05180d7022a42e431e80e081e309dc15c866080db03f4141403180623af2020c6270f4100fe0788041007d0006000806c824f000450a41218002053208fc0010271046e00087be823300041c94117800221da08ac0010465002e0058116821f002c43a410b80020c8207bc001048903d600081a881e700045c740ed801606f2075c00103a103a600082ca81bf00042c940dd800209aa06dc0010321035e00082a281a7000436e40cd80160ef2065c00106c503260008588818f00040a740c380160a9a05bc00b14a102d600088b28167000449440a38002028a058c0010f4902b6000818c8157002c5a740a98002244a053c0010281028600087e0813f0004468409d801610ca04cc00b103d025e00082de812b002c2a140938016174a048c0010fe5023e0008dba8117000457f408980020272041c001013d01f6000827280f7000440a40798002204a03bc001122d01be000891480d7002c26a40638002249a02ac0011269014e0008918808b00044a3402d800224aa014c00112a1009e0008954804b00044a4401f8002243a00bc001126d003e000891a801b00044ab400b80020262002c23f228213ca000c0050a3600340028013001e09b48db800b05ba00040138f9b0f290016136800b05ba001400091b704e2250400b91ef0622047a00bc303236e001413684710002120c133800d023a002c00a801f0136005a00fcaa9055600a414781450039005e8db811d000a00041368941001a3e6c074848306060dcc05b847104ce002c5ca80f5051e0d9c03b82ac801b09b48db811d00160b7400280010bb612b428d827123de047c159843f15a9002e00291b704da002c00681c30bb500368db800b05ce09b4054811d001a066c04b8095107a19c48d8848d062900360f5810501f21a0c04a800c8017002c00b801f015a0094181855104da0014000848311ae014a00fc01f0015009600b826d000209c4012865d062500960058723002e035c0298024802f002c1368005236e005c28d85da802f09b4054800101a616e41a4869b0a22141c14f84b0801709b4002800104e2005c0338025005a015428d804500c6032c0358383079e2a4c00580b7002a099c04d8b95048501ae8db80cc80c7002c03380c31d92005477f809b109e3dba02ac02d04da200c002402d804a005c016805380ce09b400291b7023a04cc0e4805309d2144c00780ba80a702dc05482710ef2014c58883c71531014e2cb80a900a6465c4738aa880a702a41de839b169d00b600b806704da001400091b70a3600b408e813b004d011613886e104c207ea016c013001d009600280250002146c20f402584da0004241401784da000413882a504da0b9400291b7002e00940ad867903f6267c133827d098a0b52012c26d05ca19cc309861503f63fcc005401784da0b9405488ed04da0b940028017004a07ec8db867500022b4c10a82d505b209f40168bf514e212142b1864e804b02a433983b30aca15b42888d75050a2c4200bc26d05ca02a48db80170efe073433c86730c1e056c2888906802f005c136800104e20e2c02a401784da0b940008271054a2bc43bf81cd1a7e19cc3ff4005808a009400b80630009005e1818017134e01145548005000246dc00a828b00ea44bc69a842907f611ba00bc045000246dc00b404580260012012c001236e02aa00bc7a900e90016136802500d6005c0298045000a1ac4181853b00de) (ReplayFast.packedGroup 6 0x252011c015000a02fc000802704ca26a41108023007a0f444fd4023822622bc05483d512f9000600280151b723e6c13e8281004e09940028015054203bc00080230076030c2848513029602e401f810702120b944588aee807f0a8403380ab16160f94025848680772a1c539898504722a0a011c37307c620fc88e901f00ad000608980010a3602140114037822602bc0298a5b14e62a1c4c2830b200e4462013c0270526001406d80c901ae35840a5820f0e0e1d6c01b876d0376086c69e803180a200c201bd023016900be7ab87f51eb100ae82088b11b61009e002802e804722a40294005851e0a4400281351ffa009c0018dab026e34ea002c023025e0dcc002402380fa3ec40a3827500460474013d0111ce9008e01f814b041e1bfc38887070006349c6d68d3b1b5e36ac00c81370bd2045401b82bd0c3205ac18b81e70dce438c6b4401384562b3a006c0a302d6023405680230106003413280d107d203a405082f1028a0bcc013400d8146002c00a85130a360dcc06d8013012e003418280e3045602744018ae8804f386c033813b1c1d003e132800e801b043c0064023804e008c06d80a116e23e7417d903a801b028c00680a6804f005404680a302d6020c009c1bb0eda1c0c10d848f00160b3c00940238602005405186a1015a192430386050199003e06d800f20162afa007c06307aa0172005c00f0142008c0158147008e2e6c013800f01860e240e6810f077e0eec064800b0cd619cc1cc8647080202d42b1821e8057009c041811d0046003c1c480c30055009e00a802700760bfc150403b8046003c1c480c90202030c08e802b816a02840e683e8804f008c1c480db21b20284007d061001e008c1c4900b01b6436428d8015116a030c04180270802051c15086e70265009e80586ad0a1606cc06e810b00e9003e01183892016036c86c800f0672044a011c02701590016011805f000a46740874027a016009601180f48003146c2888f9b09a225ec04281c702460a040008094800b0dcc01180db1f3a0012011c00901b5008631080ea803f031c08e401d80de007a008c01101b5006603e8d53049636b2008c009013e008c2ed4009804a006c03e80150012003603089a70bd2487a004c0150036009400e800900fa004414780190042009c2f4800d070a389c7c0824b1da9009e0088107020600240128265003a006c2f283e3051e0064010805b004e013c0698fb11bc1009e03e8048804301f407d4019803617941f18265001213a408180b701be047a008c01d003617941f1801501ca002414e82c9046e004400c8021051a3e6c1ef8080804b007400d85e507c60054012839d20d62572012cca316e200240128263038206e407f402596e20074004825f107e467c0208056803b006c03e8015003a1db424785e903750076004812100fa29641c38a0280130994004805905da0072004c0590012007600e8b4c80130094034801b0bca02ec01388930e8e1c6401d874b0f9a094c03e80ed0286155c2d085a300561bfc38585550012086477b402b8036168c01380690bca02ec44987470e3200941e6802b043a2dc45a0402b84a206c41274027804a006c2f280bb00d2015403d8079004e011445a8b4d05da0c6c3a587cd01da050c2ac85a10b4615543bb83d8804f1264056402581e2007645a80ac8037010c0138071003a144400a86a5116a036c015802500fa403c182806d00ae20fc04d801a80db038c115809280b701f47bf8b7f1da101263b983768087022c012401d8092010c00e80c9004a01f45664049802a009c353888111de010c0128265098a0382021c1a1003b00ac19180270d4e007400a829d059201fc03985dd0c6d00760218027004a005404d80a5201601f400e815880870054013802b06460a7402180491f361344140862b038e009c805802501660efc2b2809480930124206404380560a7401382f30d4e06fc07384d111de124a000c001016500ae02d8027002a00ac15088ef01b6010c0c0808880b7009403e821b070e1db2028c07d00a2004c1268ed2809f3e6c02b911d0032462c0a4403180fa00c470c824b1edd009e02d802507a6009a012c0ad201602b445a80f100d203e416e806d004a2c740278111079a1d1c5a8813d0006031438c80cf021d01b604c86a500e2005406d88b500fa403c8db806d056a194419a809b16e2007408d40998a22141c352801501b622d4807806d0212026405e830481f3005405688b501e201f415080f91d923d2c0338eff1ef201348b28f7481f3036c05688b5169a21c4176899d163a21e408280f9017a0252009c0131c3104d60a3811c82670fa408e412f85fe020a03ec07d0145045e29e8116825b04b417a8082825b020c0ae84c70cce0b64090c121005d01be52483d500dd04a62cc8648821f2dc406d40c7821e0ae406340f1969a14f4034409f81e2027a092c25301b5047e1dc800280bf017c4d240f180be03c2011c05f0045046e02f811e822f017c08d410b80be042a07bc05f01ed03d602f80f48227017c549411180be0e92075c05f01d5043e02f8b5e81bf017c06f40dd80be0372074c05f0251032e02f80ca81cb017c16040b580be02d2056c05f0159031e02f8b5a8143017c05040c180be162a045c05f011502ce02f8f8e8163017c5aa409780be1aba048c05f1421)) (q (ReplayFast.packedGroup 5 0x291c5d382ff0a7a002424740078bca146c00d4005816a028c00a801700ea010c016804d000a002c01880130a9200b2002c003005a002c01880350656010c02681ff0146003c00382f305fe0b7400a80210026052c0068005002201bc1b980d103ca0f5430d833d026202440f4875302aa054a00bc00306021a8401582f70251004600180a30026001c17f801d0a7a023a003c003008a04b43b64005801a00141ea826f00d1001651483d3011d000e8db802506e6030c002800300ea002c00a814b007e008c00c8d3d009a1d748af86d3108e00e406280c9007500160028025000e030c45a80490016005400f8008800b00940618373001600540a5804b000601d401f802f003200cc0118d3d000a01343ae803d0da6211c01c81970106011a003c0250022000c0518373024a00bc00b8015004601d400580190d02013401f89611a7a457c3a9875d0eb2003438586d30f8a001c10b821900ca00e425985cd2416172c400810d0a7a041c0474017802201240128373024a008c03a876708221c3412d80408013009c0098017006e0b3c004401180920044025c4710093146c012403386e600fc4b08033005e00643108807096a172a023c003007e00ec14d8022808b094c1ca400180021652021c0011d1d01060008eb0807f0004757403d80023ada01dc0011bb100de0008ed280670004756403180023b42017c0011d7100b60008d58804f0004748402380023a22010c0011dbd00660008eba802f00046ae401380023b72004c0011dc9001601a80d50c3e12d441c4001802a0014000829901e60a72002c07d001635840028003000200540048d7b1a4e36bc00c8dab0bd20362004c8170002002459a8015053a001400180ad116a040c08e900b002e0acc56a808707a600b2004c005019603d40e684b6800b01f40058015000a0004019814b041e1c1439b8fb11eae3ccc7808f7f00423e02002c0090016001400a8ffd00664084382873701920db4011400980160014017801506e6004c00480268027000414c83730066408438386db01b603dc064832505e6004c0f882cc805f002c41f402786e603d2011c0011c4e37bc7088e091c4600862f4813b0575004e00987ab14d1004e1c183871c450016000801505390006005801500020014013800906e60a840838ffd010600c2000c005002a36e4000802704ca00540028275004610bc5e4820b0e0a1f1401080370186144c0178285019a0974009402f800a26a42bf843121ba00ba010c42f00ea000c1b988af06f60de41c28127057e3d5c45a8020804700040138265002a001405f88ef0a3600ec0118a13133a10c201dc2850026) (ReplayFast.packedGroup 2 0xc80580030146003c0058015002e02d4002800700120004068812b001a045c08c4001800200a2004c009005d0036001800d08820f5407e806a8003000c0068001236e03f44bb4001800600340518017000203241f3821d0022030400980fd011d004e2ad87c90e3a1f1c05885728023000c051801700ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24615 : (runProg 6 (evenMask 217) (s24615,get4 s24615 0) p24615).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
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
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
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
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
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
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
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
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h38 h40 h68 h84 h86 h88 h90 h102 h104 h106 h108 h116
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u88 (R u84 Z1003 84) 88) 116)
  have u82 := (R u116 (R u88 (R u84 Z1009 84) 88) 116)
  have u92 := (R u116 (R u88 (R u84 Z1014 84) 88) 116)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s24615 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3881,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5093 u38 38) u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u106 Z2180 106),Z6063,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u63 Z3128 63),Z6942,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z233 65),Z4458,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1265 90),(R (R (R Z5373 u38 38) u86 86) u102 102),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2390,(R Z6286 u83 83),Z2390,Z2390⟩,⟨(R u127 Z3261 127),(R Z7166 u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u106 Z498 106),Z4743,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u90 Z1539 90),Z5671,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u116 Z2678 116),Z6671,(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3489,(R Z7360 u83 83),Z3489,Z3489⟩⟩,⟨⟨Z695,(R Z4940 u86 86),Z695,Z695⟩,⟨(R u40 Z1829 40),(R (R Z5811 u38 38) u102 102),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u49 Z2920 49),(R Z6816 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3697,Z7768,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4046,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1027,Z5147,Z1027,Z1027⟩,⟨Z2230,Z6131,Z2230,Z2230⟩,⟨Z3195,Z6992,Z3195,Z3195⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z4553 u38 38) u102 102),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),(R Z5408 u86 86),(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6460 u92 92),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u127 Z3294 127),(R Z7198 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4796 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1631 u24 24),(R (R Z5717 u38 38) u102 102),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2706 49),(R Z6716 u68 68),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3539,(R Z7448 u108 108),Z3539,Z3539⟩⟩,⟨⟨Z721,(R (R Z4982 u38 38) u102 102),Z721,Z721⟩,⟨(R Z1919 u102 102),Z5865,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2966,(R Z6835 u68 68),Z2966,Z2966⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4118,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1084,Z5179,Z1084,Z1084⟩,⟨Z2261,(R (R Z6188 u82 82) u92 92),Z2261,Z2261⟩,⟨Z3221,(R (R Z7048 u82 82) u108 108),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4614 u38 38) u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1452,(R (R Z5478 u38 38) u102 102),Z1452,Z1452⟩,⟨(R u113 Z2529 113),Z6518,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3327,(R Z7240 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),Z4858,(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨(R Z1735 u38 38),(R (R Z5753 u38 38) u102 102),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2775,(R (R Z6743 u68 68) u108 108),Z2775,Z2775⟩,⟨Z3596,(R Z7633 u92 92),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5012 u38 38) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2029,(R (R Z5982 u68 68) u92 92),Z2029,Z2029⟩,⟨(R u106 (R u90 Z3011 90) 106),(R (R Z6877 u68 68) u108 108),(R u106 (R u90 Z3011 90) 106),(R u106 (R u90 Z3011 90) 106)⟩,Z3813⟩⟩,⟨⟨⟨Z163,Z4188,Z163,Z163⟩,⟨Z1171,(R Z5350 u86 86),Z1171,Z1171⟩,⟨Z2347,(R Z6227 u82 82),Z2347,Z2347⟩,⟨(R u63 Z3242 63),(R Z7112 u92 92),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4708,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1503,(R (R Z5622 u38 38) u102 102),Z1503,Z1503⟩,⟨(R u49 Z2550 49),Z6566,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3412,(R Z7288 u82 82),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z656 79),Z4899,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1798,Z5788,Z1798,Z1798⟩,⟨(R u127 Z2840 127),(R (R Z6778 u68 68) u83 83),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3644,(R Z7676 u92 92),Z3644,Z3644⟩⟩,⟨⟨(R u15 Z765 15),Z5033,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2107 u42 42),(R Z6022 u68 68),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3063 127),(R (R Z6912 u82 82) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3885,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z885 u20 20) u26 26),Z5127,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R (R u106 Z2184 106) u108 108),(R Z6082 u108 108),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u127 Z3153 127),Z6961,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z244,Z4470,Z244,Z244⟩,⟨Z1274,(R Z5381 u86 86),Z1274,Z1274⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6310,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3266 63),(R (R (R Z7176 u82 82) u83 83) u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u106 (R u90 Z505 90) 106),Z4749,(R u106 (R u90 Z505 90) 106),(R u106 (R u90 Z505 90) 106)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5679 u38 38) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u116 (R u84 Z2683 84) 116),(R Z6683 u108 108),(R u116 (R u84 Z2683 84) 116),(R u116 (R u84 Z2683 84) 116)⟩,⟨Z3496,Z7412,Z3496,Z3496⟩⟩,⟨⟨Z706,(R Z4946 u86 86),Z706,Z706⟩,⟨(R u116 Z1847 116),(R (R Z5815 u38 38) u102 102),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u49 Z2932 49),(R (R Z6820 u68 68) u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3704,(R Z7848 u108 108),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4078,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1063,Z5153,Z1063,Z1063⟩,⟨(R Z2237 u108 108),(R Z6150 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3200,(R Z7004 u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z309 15),Z4574,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1366,(R Z5415 u86 86),Z1366,Z1366⟩,⟨(R (R Z2505 u104 104) u108 108),(R (R Z6475 u92 92) u108 108),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u127 Z3298 127),(R Z7219 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z562,Z4827,Z562,Z562⟩,⟨(R Z1655 u92 92),(R (R Z5722 u38 38) u102 102),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2731 113),(R (R Z6726 u68 68) u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3553,(R Z7481 u108 108),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z728 15),Z4991,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1977,Z5872,Z1977,Z1977⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z6840 u68 68),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,Z3746⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z4142,(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z1094,Z5189,Z1094,Z1094⟩,⟨Z2300,(R Z6196 u82 82),Z2300,Z2300⟩,⟨Z3225,(R Z7057 u83 83),Z3225,Z3225⟩⟩,⟨⟨(R u88 Z382 88),Z4634,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1478,Z5598,Z1478,Z1478⟩,⟨(R u113 Z2533 113),Z6539,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3351,(R Z7246 u82 82),Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z616 u68 68) u92 92) u108 108),Z4866,(R (R (R Z616 u68 68) u92 92) u108 108),(R (R (R Z616 u68 68) u92 92) u108 108)⟩,⟨(R u106 Z1758 106),(R (R Z5758 u38 38) u102 102),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R Z2800 u102 102),(R (R (R Z6748 u68 68) u82 82) u83 83),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3616,(R Z7639 u92 92),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z752 79),Z5017,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u40 Z2038 40),(R Z5991 u68 68),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u63 Z3025 63),Z6886,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3827⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R (R Z4279 u38 38) u86 86) u102 102),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R (R Z5354 u38 38) u86 86) u102 102),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2358,(R Z6234 u83 83),Z2358,Z2358⟩,⟨(R u127 Z3249 127),(R Z7117 u92 92),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4718,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1510,Z5643,Z1510,Z1510⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z6584 u108 108),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3420,(R Z7296 u83 83),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z660 79),(R Z4905 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1812,(R (R Z5793 u38 38) u102 102),Z1812,Z1812⟩,⟨(R u127 Z2849 127),(R Z6783 u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3651,(R Z7683 u92 92),Z3651,Z3651⟩⟩,⟨⟨(R u79 Z785 79),Z5047,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u106 Z2112 106),(R Z6027 u68 68),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3087,(R Z6917 u83 83),Z3087,Z3087⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4006,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z889 u26 26),Z5135,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2189,Z6098,Z2189,Z2189⟩,⟨(R u127 Z3164 127),(R Z6972 u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z270 u38 38),Z4510,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u90 Z1321 90),(R (R (R Z5386 u38 38) u86 86) u102 102),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6404 u92 92),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3270 63),(R (R Z7186 u82 82) u83 83),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4784 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5707,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u116 (R u84 Z2688 84) 116),Z6695,(R u116 (R u84 Z2688 84) 116),(R u116 (R u84 Z2688 84) 116)⟩,⟨Z3517,(R Z7425 u92 92),Z3517,Z3517⟩⟩,⟨⟨Z712,(R Z4950 u86 86),Z712,Z712⟩,⟨(R Z1893 u38 38),Z5833,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2947 113),(R (R Z6825 u68 68) u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4088 u38 38) u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1070 u86 86),(R (R Z5159 u38 38) u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2247,Z6164,Z2247,Z2247⟩,⟨Z3209,(R Z7029 u108 108),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4598 u38 38) u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1392 u83 83) u92 92),Z5438,(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R u49 Z2514 49),(R Z6490 u92 92),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3317,(R (R Z7229 u82 82) u92 92),Z3317,Z3317⟩⟩,⟨⟨Z573,Z4838,Z573,Z573⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5729,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2739 113),(R (R Z6731 u68 68) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3575,(R Z7577 u92 92),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z739 15),Z5002,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1993,(R Z5957 u68 68),Z1993,Z1993⟩,⟨(R u106 Z2997 106),(R Z6848 u68 68),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4168,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1100 u24 24),(R Z5316 u86 86),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2326,(R Z6211 u82 82),Z2326,Z2326⟩,⟨(R u63 Z3232 63),Z7080,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4680,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1491,Z5605,Z1491,Z1491⟩,⟨(R u113 Z2537 113),(R Z6550 u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3357,(R (R Z7252 u82 82) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4872 u38 38) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1782,Z5766,Z1782,Z1782⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R Z6753 u68 68) u82 82),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3620,(R Z7644 u92 92),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5021 u38 38) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u40 Z2048 40),(R Z5999 u68 68),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u127 Z3045 127),Z6899,(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4334 u38 38) u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5362 u86 86),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R Z2372 u38 38),(R Z6250 u83 83),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3253 127),(R Z7123 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z460,Z4730,Z460,Z460⟩,⟨Z1520,Z5650,Z1520,Z1520⟩,⟨Z2594,Z6616,Z2594,Z2594⟩,⟨Z3452,(R (R Z7333 u83 83) u92 92),Z3452,Z3452⟩⟩,⟨⟨Z682,Z4911,Z682,Z682⟩,⟨Z1817,(R (R Z5803 u38 38) u102 102),Z1817,Z1817⟩,⟨Z2859,(R Z6789 u68 68),Z2859,Z2859⟩,⟨Z3666,(R Z7700 u108 108),Z3666,Z3666⟩⟩,⟨⟨(R u79 Z790 79),Z5054,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2135,(R Z6034 u82 82),Z2135,Z2135⟩,⟨(R Z3095 u52 52),(R (R Z6927 u83 83) u108 108),(R Z3095 u52 52),(R Z3095 u52 52)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4016 u38 38) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z940 u20 20),(R (R Z5139 u38 38) u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2211,(R Z6106 u83 83),Z2211,Z2211⟩,⟨Z3177,Z6982,Z3177,Z3177⟩⟩,⟨⟨(R Z294 u86 86),Z4538,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),(R Z5393 u86 86),(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨Z2454,Z6446,Z2454,Z2454⟩,⟨(R u63 Z3274 63),(R Z7191 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4789 u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1627 u24 24),Z5713,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u116 (R u84 Z2692 84) 116),Z6710,(R u116 (R u84 Z2692 84) 116),(R u116 (R u84 Z2692 84) 116)⟩,⟨Z3528,Z7434,Z3528,Z3528⟩⟩,⟨⟨Z717,Z4956,Z717,Z717⟩,⟨Z1912,Z5853,Z1912,Z1912⟩,⟨(R u113 Z2956 113),(R Z6830 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3732⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4108,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1075,(R (R Z5163 u38 38) u102 102),Z1075,Z1075⟩,⟨Z2251,(R Z6174 u82 82),Z2251,Z2251⟩,⟨Z3215,(R Z7038 u82 82),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4606 u38 38) u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1413,Z5462,Z1413,Z1413⟩,⟨(R u113 Z2525 113),Z6495,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3323,(R (R Z7236 u82 82) u92 92),Z3323,Z3323⟩⟩,⟨⟨Z583,Z4851,Z583,Z583⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5748,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2750,(R Z6737 u68 68),Z2750,Z2750⟩,⟨Z3589,Z7611,Z3589,Z3589⟩⟩,⟨⟨(R u79 Z744 79),Z5008,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z2024 u104 104),(R (R Z5963 u68 68) u82 82),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u90 Z3004 90),(R (R Z6858 u68 68) u108 108),(R u90 Z3004 90),(R u90 Z3004 90)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4176,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1154 u24 24),(R Z5341 u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2342,(R Z6218 u82 82),Z2342,Z2342⟩,⟨(R u63 Z3237 63),(R Z7107 u92 92),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4694,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1497,Z5615,Z1497,Z1497⟩,⟨(R u49 Z2546 49),Z6555,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3376,(R Z7263 u82 82),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z645 79),Z4881,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1788,Z5779,Z1788,Z1788⟩,⟨(R u63 Z2814 63),(R (R (R Z6759 u68 68) u82 82) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3637,(R Z7651 u92 92),Z3637,Z3637⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5026 u38 38) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u40 (R Z2052 u38 38) 40),(R (R Z6010 u68 68) u108 108),(R u40 (R Z2052 u38 38) 40),(R u40 (R Z2052 u38 38) 40)⟩,⟨(R u127 Z3056 127),(R (R Z6905 u82 82) u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4428,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1259 u26 26),(R Z5369 u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u106 Z2381 106),(R Z6270 u83 83),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3257 127),Z7144,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u90 Z491 90),Z4738,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 Z1532 90),Z5660,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6660,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3462,(R Z7343 u83 83),Z3462,Z3462⟩⟩,⟨⟨Z690,Z4918,Z690,Z690⟩,⟨Z1822,(R (R Z5807 u38 38) u102 102),Z1822,Z1822⟩,⟨(R u116 Z2896 116),(R Z6807 u68 68),(R u116 Z2896 116),(R u116 Z2896 116)⟩,⟨Z3690,Z7732,Z3690,Z3690⟩⟩,⟨⟨(R u79 Z794 79),(R Z5084 u86 86),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u106 Z2170 106),Z6043,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u116 Z3108 116),Z6935,(R u116 Z3108 116),(R u116 Z3108 116)⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3882,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5116,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u106 Z2181 106),Z6066,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u63 Z3140 63),Z6944,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z237 65),Z4462,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1267 90),(R Z5376 u86 86),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u106 Z2393 106),(R Z6287 u83 83),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3263 127),Z7172,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u106 (R u90 Z501 90) 106),Z4745,(R u106 (R u90 Z501 90) 106),(R u106 (R u90 Z501 90) 106)⟩,⟨(R u90 Z1545 90),(R (R Z5676 u38 38) u102 102),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u116 (R u84 Z2680 84) 116),(R Z6674 u108 108),(R u116 (R u84 Z2680 84) 116),(R u116 (R u84 Z2680 84) 116)⟩,⟨Z3491,(R (R Z7388 u83 83) u108 108),Z3491,Z3491⟩⟩,⟨⟨Z702,(R Z4941 u86 86),Z702,Z702⟩,⟨(R u40 Z1831 40),(R (R Z5812 u38 38) u102 102),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u49 Z2921 49),(R Z6817 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3699,(R Z7787 u108 108),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4050,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1038,(R (R Z5148 u38 38) u102 102),Z1038,Z1038⟩,⟨Z2231,Z6132,Z2231,Z2231⟩,⟨Z3196,(R Z6996 u108 108),Z3196,Z3196⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z4554 u38 38) u102 102),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1343,(R Z5412 u86 86),Z1343,Z1343⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6464 u92 92),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u127 Z3295 127),(R Z7200 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4797 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u88 Z1646 88),(R (R Z5719 u38 38) u102 102),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2707 49),(R (R Z6719 u68 68) u92 92),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3540,Z7451,Z3540,Z3540⟩⟩,⟨⟨Z722,Z4983,Z722,Z722⟩,⟨(R Z1920 u102 102),Z5869,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2976,(R Z6837 u68 68),Z2976,Z2976⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4120,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1085,Z5183,Z1085,Z1085⟩,⟨Z2262,(R Z6190 u82 82),Z2262,Z2262⟩,⟨Z3222,(R Z7051 u82 82),Z3222,Z3222⟩⟩,⟨⟨Z353,(R (R Z4616 u38 38) u102 102),Z353,Z353⟩,⟨Z1467,(R (R Z5479 u38 38) u102 102),Z1467,Z1467⟩,⟨(R u113 Z2530 113),Z6520,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3328,(R Z7242 u82 82),Z3328,Z3328⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),(R (R Z4859 u38 38) u102 102),(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨(R Z1736 u42 42),(R (R Z5755 u38 38) u102 102),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2776 u38 38),(R Z6744 u68 68),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3613,(R Z7635 u92 92),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z749 79),Z5013,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u40 Z2035 40),(R (R Z5984 u68 68) u92 92),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z3018,(R Z6880 u68 68),Z3018,Z3018⟩,Z3817⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4262 u86 86),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1181 u83 83),(R Z5351 u86 86),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2348,(R Z6230 u82 82),Z2348,Z2348⟩,⟨(R u63 Z3244 63),(R (R Z7113 u92 92) u108 108),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4710,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1504,(R (R Z5623 u38 38) u102 102),Z1504,Z1504⟩,⟨(R u49 Z2551 49),Z6567,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3413,(R Z7289 u82 82),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z657 79),Z4900,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1799,(R (R Z5790 u38 38) u102 102),Z1799,Z1799⟩,⟨(R u127 Z2841 127),(R Z6780 u68 68),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3645,(R (R Z7678 u92 92) u108 108),Z3645,Z3645⟩⟩,⟨⟨(R u15 Z766 15),Z5034,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2108 u42 42),(R Z6023 u68 68),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3068,(R Z6913 u82 82),Z3068,Z3068⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3886,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z886 u20 20) u26 26),Z5128,(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨(R (R u106 Z2185 106) u108 108),Z6088,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u127 Z3154 127),(R Z6966 u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z247,(R (R Z4478 u38 38) u102 102),Z247,Z247⟩,⟨Z1280,(R (R (R Z5382 u38 38) u86 86) u102 102),Z1280,Z1280⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6330 u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3267 63),(R (R Z7177 u82 82) u83 83),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z512,Z4750,Z512,Z512⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5683,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u116 Z2684 116),(R Z6686 u108 108),(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3498,Z7422,Z3498,Z3498⟩⟩,⟨⟨Z708,(R Z4947 u86 86),Z708,Z708⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R Z5816 u38 38) u102 102),(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,⟨(R u113 Z2940 113),(R (R Z6821 u68 68) u92 92),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4080,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1064,Z5154,Z1064,Z1064⟩,⟨(R Z2238 u108 108),(R Z6152 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3201,Z7007,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4590 u38 38) u102 102),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R (R Z1388 u83 83) u92 92),(R Z5416 u86 86),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨(R u49 Z2510 49),(R (R Z6476 u92 92) u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3299 127),(R Z7226 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z565,(R (R Z4829 u38 38) u102 102),Z565,Z565⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5723 u38 38) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2732 113),(R Z6727 u68 68),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3560,Z7484,Z3560,Z3560⟩⟩,⟨⟨(R u15 Z730 15),Z4992,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u40 Z1978 40),(R Z5874 u68 68),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2992,(R (R Z6843 u68 68) u108 108),Z2992,Z2992⟩,Z3756⟩⟩,⟨⟨⟨Z88,Z4146,Z88,Z88⟩,⟨Z1095,Z5190,Z1095,Z1095⟩,⟨Z2318,(R Z6202 u82 82),Z2318,Z2318⟩,⟨Z3226,(R Z7067 u83 83),Z3226,Z3226⟩⟩,⟨⟨(R u88 Z393 88),Z4636,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1479,(R (R Z5599 u38 38) u102 102),Z1479,Z1479⟩,⟨(R u113 Z2534 113),Z6546,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3352,(R Z7247 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R (R (R Z617 u68 68) u92 92) u108 108),(R (R Z4868 u38 38) u102 102),(R (R (R Z617 u68 68) u92 92) u108 108),(R (R (R Z617 u68 68) u92 92) u108 108)⟩,⟨(R Z1761 u102 102),(R (R Z5759 u38 38) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2801 u86 86),(R (R Z6749 u68 68) u82 82),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3617,(R Z7641 u92 92),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z753 79),Z5018,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u40 Z2039 40),(R Z5992 u68 68),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u63 Z3035 63),(R Z6889 u92 92),(R u63 Z3035 63),(R u63 Z3035 63)⟩,Z3828⟩⟩,⟨⟨⟨Z194,(R Z4294 u86 86),Z194,Z194⟩,⟨(R u88 Z1217 88),(R Z5359 u86 86),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2364,(R Z6242 u83 83),Z2364,Z2364⟩,⟨(R u127 Z3250 127),Z7118,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4720,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1514,Z5647,Z1514,Z1514⟩,⟨(R u113 Z2572 113),Z6588,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3432,(R Z7305 u83 83),Z3432,Z3432⟩⟩,⟨⟨Z671,Z4908,Z671,Z671⟩,⟨Z1813,(R (R Z5794 u38 38) u102 102),Z1813,Z1813⟩,⟨(R u127 Z2850 127),(R Z6784 u68 68),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3661,Z7688,Z3661,Z3661⟩⟩,⟨⟨(R u79 Z786 79),Z5051,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u106 Z2113 106),(R Z6028 u68 68),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R Z3092 u52 52),(R (R Z6920 u83 83) u92 92),(R Z3092 u52 52),(R Z3092 u52 52)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4009,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z935,Z5136,Z935,Z935⟩,⟨Z2191,Z6099,Z2191,Z2191⟩,⟨(R u127 Z3165 127),(R (R Z6977 u92 92) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4518 u38 38) u102 102),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u90 Z1324 90),(R (R (R Z5387 u38 38) u86 86) u102 102),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6410,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3271 63),(R (R Z7187 u82 82) u83 83),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4786 u86 86),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5708 u38 38) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u116 (R u84 Z2689 84) 116),Z6696,(R u116 (R u84 Z2689 84) 116),(R u116 (R u84 Z2689 84) 116)⟩,⟨Z3521,(R Z7428 u92 92),Z3521,Z3521⟩⟩,⟨⟨Z714,(R Z4951 u86 86),Z714,Z714⟩,⟨(R Z1894 u38 38),Z5834,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2952 113),(R (R Z6827 u68 68) u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4098,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1071 u86 86),(R (R Z5160 u38 38) u102 102),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2248,Z6167,Z2248,Z2248⟩,⟨Z3211,(R Z7030 u108 108),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4600 u38 38) u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1400,Z5439,Z1400,Z1400⟩,⟨(R u49 Z2515 49),(R Z6491 u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3318,(R (R Z7230 u82 82) u92 92),Z3318,Z3318⟩⟩,⟨⟨Z579,Z4848,Z579,Z579⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5730,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2743 113),(R Z6733 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3578,Z7595,Z3578,Z3578⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5003 u38 38) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2015,(R Z5959 u68 68),Z2015,Z2015⟩,⟨(R u106 (R u90 Z3001 90) 106),(R (R Z6851 u68 68) u108 108),(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4170,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1129,(R Z5317 u86 86),Z1129,Z1129⟩,⟨Z2329,(R Z6212 u82 82),Z2329,Z2329⟩,⟨(R u63 Z3233 63),Z7081,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4686,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1494,Z5607,Z1494,Z1494⟩,⟨(R u113 Z2538 113),(R Z6551 u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3359,(R Z7255 u82 82),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4873 u38 38) u102 102),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1784,Z5767,Z1784,Z1784⟩,⟨(R (R Z2805 u86 86) u102 102),(R (R Z6754 u68 68) u82 82),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3632,(R (R Z7647 u92 92) u108 108),Z3632,Z3632⟩⟩,⟨⟨Z758,(R (R Z5023 u38 38) u102 102),Z758,Z758⟩,⟨(R u40 Z2049 40),(R Z6006 u68 68),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u127 Z3049 127),Z6900,(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4336 u38 38) u102 102),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5363 u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u106 Z2375 106),(R Z6254 u83 83),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3254 127),Z7126,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z481 u42 42),Z4732,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u90 Z1527 90),Z5653,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2607 49),Z6623,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3456,(R (R (R Z7338 u83 83) u92 92) u108 108),Z3456,Z3456⟩⟩,⟨⟨Z684,(R (R Z4912 u38 38) u102 102),Z684,Z684⟩,⟨Z1818,(R (R Z5804 u38 38) u102 102),Z1818,Z1818⟩,⟨(R (R Z2881 u24 24) u52 52),(R Z6791 u68 68),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,⟨Z3668,(R Z7723 u108 108),Z3668,Z3668⟩⟩,⟨⟨(R u79 Z791 79),(R Z5075 u86 86),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u106 Z2167 106),(R Z6035 u82 82),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R Z3096 u52 52),(R Z6930 u83 83),(R Z3096 u52 52),(R Z3096 u52 52)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4018,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z941 u20 20),Z5144,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2212,Z6112,Z2212,Z2212⟩,⟨Z3182,(R Z6987 u108 108),Z3182,Z3182⟩⟩,⟨⟨(R Z295 u102 102),Z4546,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R u90 Z1337 90) u92 92),(R Z5394 u86 86),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨(R u40 Z2465 40),Z6447,(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨(R u127 Z3291 127),(R Z7192 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z544 79),(R (R (R Z4790 u38 38) u86 86) u102 102),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1628 u24 24),Z5714,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u116 (R u84 Z2693 84) 116),Z6711,(R u116 (R u84 Z2693 84) 116),(R u116 (R u84 Z2693 84) 116)⟩,⟨Z3531,(R Z7439 u108 108),Z3531,Z3531⟩⟩,⟨⟨Z718,(R (R Z4957 u38 38) u102 102),Z718,Z718⟩,⟨Z1913,Z5858,Z1913,Z1913⟩,⟨(R u113 Z2958 113),(R Z6831 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4110,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1081,(R (R Z5164 u38 38) u102 102),Z1081,Z1081⟩,⟨Z2252,(R Z6182 u82 82),Z2252,Z2252⟩,⟨Z3217,(R (R Z7041 u82 82) u92 92),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4608 u38 38) u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R Z5464 u38 38) u102 102),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u113 Z2526 113),Z6500,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3324,(R (R Z7237 u82 82) u92 92),Z3324,Z3324⟩⟩,⟨⟨Z585,Z4855,Z585,Z585⟩,⟨Z1712,Z5749,Z1712,Z1712⟩,⟨Z2753,(R Z6738 u68 68),Z2753,Z2753⟩,⟨Z3591,Z7622,Z3591,Z3591⟩⟩,⟨⟨(R u79 Z745 79),Z5009,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z2025 u104 104),(R (R Z5964 u68 68) u82 82),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u106 Z3005 106),(R Z6861 u68 68),(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z3773⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z4178,(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨(R u88 Z1158 88),(R Z5342 u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2343,(R Z6219 u82 82),Z2343,Z2343⟩,⟨(R u63 Z3238 63),(R Z7108 u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4696,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1499,Z5616,Z1499,Z1499⟩,⟨(R u49 Z2547 49),Z6556,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3378,(R (R Z7283 u82 82) u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z646 79),Z4890,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1789,Z5784,Z1789,Z1789⟩,⟨(R u63 Z2815 63),(R (R Z6760 u68 68) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3639,(R (R Z7655 u92 92) u108 108),Z3639,Z3639⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5027 u38 38) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2083,(R (R Z6011 u68 68) u108 108),Z2083,Z2083⟩,⟨(R u127 Z3057 127),(R Z6906 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4436 u38 38) u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1260 u26 26),(R Z5370 u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2384,(R (R Z6274 u83 83) u108 108),Z2384,Z2384⟩,⟨(R u127 Z3258 127),Z7151,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u106 Z492 106),Z4740,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u90 Z1533 90),Z5661,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6666,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3465,(R Z7344 u83 83),Z3465,Z3465⟩⟩,⟨⟨Z691,Z4919,Z691,Z691⟩,⟨(R u40 Z1823 40),(R (R Z5808 u38 38) u102 102),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u116 (R u88 Z2898 88) 116),(R Z6808 u68 68),(R u116 (R u88 Z2898 88) 116),(R u116 (R u88 Z2898 88) 116)⟩,⟨Z3691,(R Z7736 u108 108),Z3691,Z3691⟩⟩,⟨⟨Z811,(R Z5085 u86 86),Z811,Z811⟩,⟨(R u106 Z2171 106),(R Z6054 u92 92),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R (R Z3120 u92 92) u108 108),Z6936,(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3883,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5118 u38 38) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u106 Z2182 106),Z6070,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3151 127),Z6945,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4464,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u90 Z1268 90),(R Z5378 u86 86),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2398 u102 102),(R Z6290 u83 83),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3264,(R (R Z7173 u82 82) u83 83),Z3264,Z3264⟩⟩,⟨⟨(R u90 Z502 90),Z4747,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R Z1550 u86 86),(R (R Z5677 u38 38) u102 102),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u116 Z2681 116),(R Z6676 u108 108),(R u116 Z2681 116),(R u116 Z2681 116)⟩,⟨Z3493,(R (R Z7390 u83 83) u108 108),Z3493,Z3493⟩⟩,⟨⟨Z704,(R Z4942 u86 86),Z704,Z704⟩,⟨Z1833,(R (R Z5813 u38 38) u102 102),Z1833,Z1833⟩,⟨(R u49 Z2929 49),(R (R Z6818 u68 68) u92 92),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3701,(R Z7789 u108 108),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4070,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1046,Z5149,Z1046,Z1046⟩,⟨Z2235,Z6136,Z2235,Z2235⟩,⟨Z3197,Z6999,Z3197,Z3197⟩⟩,⟨⟨Z300,(R (R Z4556 u38 38) u102 102),Z300,Z300⟩,⟨Z1355,(R Z5413 u86 86),Z1355,Z1355⟩,⟨(R Z2503 u108 108),(R Z6472 u92 92),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3296 127),(R Z7201 u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4798 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u88 Z1647 88),(R (R Z5720 u38 38) u102 102),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2719 49),(R Z6720 u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3542,Z7459,Z3542,Z3542⟩⟩,⟨⟨Z723,Z4987,Z723,Z723⟩,⟨(R Z1922 u102 102),Z5870,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2987 u26 26),(R Z6838 u68 68),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3743⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4126 u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1086,Z5187,Z1086,Z1086⟩,⟨(R Z2264 u42 42),(R Z6194 u82 82),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3223,(R Z7052 u82 82),Z3223,Z3223⟩⟩,⟨⟨(R u40 Z366 40),(R (R Z4618 u38 38) u102 102),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1470,Z5587,Z1470,Z1470⟩,⟨(R u113 Z2531 113),Z6531,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3342,(R (R Z7243 u82 82) u108 108),Z3342,Z3342⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4863,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5756 u38 38) u102 102),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R Z2778 u38 38),(R Z6746 u68 68),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3614,(R Z7637 u92 92),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z750 79),Z5015,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u40 Z2036 40),(R Z5986 u68 68),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u63 Z3023 63),(R Z6883 u68 68),(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z3823⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4270 u86 86),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5352 u86 86),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2351,(R Z6231 u82 82),Z2351,Z2351⟩,⟨(R u63 Z3247 63),(R Z7114 u92 92),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4714,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1508,Z5628,Z1508,Z1508⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6580,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3417,(R Z7292 u82 82),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z658 79),Z4901,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1800,(R (R Z5791 u38 38) u102 102),Z1800,Z1800⟩,⟨(R u127 Z2846 127),(R (R Z6781 u68 68) u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3647,(R (R Z7680 u92 92) u108 108),Z3647,Z3647⟩⟩,⟨⟨(R u15 Z767 15),Z5043,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2109,(R Z6025 u68 68),Z2109,Z2109⟩,⟨Z3071,(R Z6915 u82 82),Z3071,Z3071⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3978,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z887 u20 20),(R (R Z5129 u38 38) u102 102),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R u106 Z2186 106) u108 108),Z6094,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u127 Z3162 127),Z6970,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z261,Z4498,Z261,Z261⟩,⟨Z1287,(R (R (R Z5384 u38 38) u86 86) u102 102),Z1287,Z1287⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6336,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3268 63),(R (R Z7180 u82 82) u83 83),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4759 u38 38) u102 102),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5698,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u116 (R u84 Z2686 84) 116),(R Z6687 u108 108),(R u116 (R u84 Z2686 84) 116),(R u116 (R u84 Z2686 84) 116)⟩,⟨Z3505,(R Z7423 u92 92),Z3505,Z3505⟩⟩,⟨⟨Z710,(R Z4948 u86 86),Z710,Z710⟩,⟨Z1871,Z5824,Z1871,Z1871⟩,⟨(R u113 Z2943 113),(R (R Z6823 u68 68) u92 92),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3716⟩⟩,⟨⟨⟨Z35,Z4084,Z35,Z35⟩,⟨Z1065,Z5156,Z1065,Z1065⟩,⟨(R Z2240 u108 108),Z6156,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3203,(R Z7022 u108 108),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4592 u38 38) u102 102),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R Z1389 u83 83) u92 92),(R Z5417 u86 86),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R u49 Z2511 49),(R Z6480 u92 92),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3300 127),(R (R Z7227 u82 82) u92 92),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z567,Z4834,Z567,Z567⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5724 u38 38) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2733 113),(R Z6729 u68 68),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3561,Z7488,Z3561,Z3561⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4993 u38 38) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u40 Z1981 40),(R Z5954 u68 68),(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u106 Z2994 106),(R Z6846 u68 68),(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4154 u38 38) u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1096,Z5191,Z1096,Z1096⟩,⟨Z2319,(R Z6203 u82 82),Z2319,Z2319⟩,⟨Z3228,(R Z7070 u92 92),Z3228,Z3228⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4638,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1481,Z5600,Z1481,Z1481⟩,⟨(R u113 Z2535 113),Z6547,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3353,(R Z7248 u82 82),Z3353,Z3353⟩⟩,⟨⟨Z618,(R (R Z4870 u38 38) u102 102),Z618,Z618⟩,⟨Z1765,(R (R Z5760 u38 38) u102 102),Z1765,Z1765⟩,⟨(R (R Z2802 u86 86) u102 102),(R (R Z6751 u68 68) u82 82),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3618,(R Z7642 u92 92),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z754 79),Z5019,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u40 Z2040 40),(R Z5995 u68 68),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u63 Z3036 63),Z6890,(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4298 u86 86),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5360 u86 86),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R (R Z2369 u38 38) u42 42),(R (R Z6246 u83 83) u92 92),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3251 127),Z7119,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z455,Z4722,Z455,Z455⟩,⟨Z1515,Z5648,Z1515,Z1515⟩,⟨(R u113 Z2573 113),Z6599,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3434,(R Z7331 u83 83),Z3434,Z3434⟩⟩,⟨⟨Z676,Z4909,Z676,Z676⟩,⟨Z1814,(R (R Z5795 u38 38) u102 102),Z1814,Z1814⟩,⟨(R u127 Z2852 127),(R Z6785 u68 68),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3663,(R Z7692 u108 108),Z3663,Z3663⟩⟩,⟨⟨(R u79 Z787 79),Z5052,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u106 Z2115 106),Z6030,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z3093 u52 52),(R Z6921 u83 83),(R Z3093 u52 52),(R Z3093 u52 52)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4011,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z936,Z5137,Z936,Z936⟩,⟨Z2193,(R Z6102 u82 82),Z2193,Z2193⟩,⟨(R u127 Z3166 127),(R Z6978 u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z275,(R (R Z4520 u38 38) u102 102),Z275,Z275⟩,⟨(R u90 Z1333 90),(R (R (R Z5388 u38 38) u86 86) u102 102),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6430 u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3272 63),(R Z7189 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4787 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5709,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u116 Z2690 116),Z6699,(R u116 Z2690 116),(R u116 Z2690 116)⟩,⟨Z3524,(R (R Z7429 u92 92) u108 108),Z3524,Z3524⟩⟩,⟨⟨Z715,Z4953,Z715,Z715⟩,⟨(R Z1896 u38 38),Z5835,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2953 113),(R (R Z6828 u68 68) u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4100,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1072 u86 86),(R (R Z5161 u38 38) u102 102),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2249,(R (R Z6170 u82 82) u83 83),Z2249,Z2249⟩,⟨Z3212,Z7032,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4602 u38 38) u102 102),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1401,Z5441,Z1401,Z1401⟩,⟨(R u49 Z2518 49),(R Z6492 u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3320,(R (R (R Z7233 u82 82) u92 92) u108 108),Z3320,Z3320⟩⟩,⟨⟨Z580,Z4849,Z580,Z580⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5743,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2744 113),(R Z6735 u68 68),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3582,Z7596,Z3582,Z3582⟩⟩,⟨⟨(R u79 Z742 79),Z5004,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2016,(R Z5960 u68 68),Z2016,Z2016⟩,⟨Z3002,(R Z6854 u68 68),Z3002,Z3002⟩,Z3765⟩⟩,⟨⟨⟨Z113,Z4172,Z113,Z113⟩,⟨Z1141,(R Z5323 u86 86),Z1141,Z1141⟩,⟨Z2338,(R (R Z6214 u82 82) u108 108),Z2338,Z2338⟩,⟨(R u63 Z3234 63),(R Z7095 u92 92),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u1 Z420 1),Z4688,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1495,(R (R Z5608 u38 38) u102 102),Z1495,Z1495⟩,⟨(R u113 Z2540 113),(R Z6552 u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3373,(R Z7256 u82 82),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4874 u38 38) u102 102),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1785,Z5775,Z1785,Z1785⟩,⟨(R u63 Z2808 63),(R (R Z6755 u68 68) u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3633,(R Z7648 u92 92),Z3633,Z3633⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z5024 u38 38) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u40 Z2050 40),(R Z6007 u68 68),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u127 Z3050 127),(R (R Z6901 u82 82) u83 83),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3845⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4422,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1235,(R (R (R Z5364 u38 38) u86 86) u102 102),Z1235,Z1235⟩,⟨Z2378,(R Z6256 u83 83),Z2378,Z2378⟩,⟨(R u127 Z3255 127),(R Z7132 u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z4733,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1529,(R (R Z5654 u38 38) u102 102),Z1529,Z1529⟩,⟨(R u49 Z2610 49),Z6627,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3458,(R (R Z7339 u83 83) u92 92),Z3458,Z3458⟩⟩,⟨⟨Z688,Z4915,Z688,Z688⟩,⟨(R u40 Z1819 40),(R (R Z5805 u38 38) u102 102),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u116 Z2886 116),(R Z6792 u68 68),(R u116 Z2886 116),(R u116 Z2886 116)⟩,⟨Z3670,(R Z7725 u108 108),Z3670,Z3670⟩⟩,⟨⟨(R u79 Z792 79),(R Z5078 u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u106 Z2168 106),(R Z6038 u83 83),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R Z3097 u52 52),Z6933,(R Z3097 u52 52),(R Z3097 u52 52)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4034,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,Z5145,Z1023,Z1023⟩,⟨Z2214,(R Z6124 u92 92),Z2214,Z2214⟩,⟨Z3188,Z6990,Z3188,Z3188⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4548,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),(R Z5404 u86 86),(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨(R u40 Z2468 40),(R Z6454 u92 92),(R u40 Z2468 40),(R u40 Z2468 40)⟩,⟨(R u127 Z3292 127),(R Z7193 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4791 u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1629,Z5715,Z1629,Z1629⟩,⟨(R u116 Z2694 116),(R Z6713 u68 68),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3536,Z7440,Z3536,Z3536⟩⟩,⟨⟨Z719,Z4964,Z719,Z719⟩,⟨Z1917,Z5863,Z1917,Z1917⟩,⟨Z2961,(R Z6833 u68 68),Z2961,Z2961⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4114,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1082,Z5168,Z1082,Z1082⟩,⟨Z2259,(R Z6184 u82 82),Z2259,Z2259⟩,⟨Z3218,(R Z7042 u82 82),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4610 u38 38) u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1420 u20 20) u26 26),Z5465,(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u113 Z2527 113),Z6504,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3325,(R Z7238 u82 82),Z3325,Z3325⟩⟩,⟨⟨Z588,Z4856,Z588,Z588⟩,⟨(R (R Z1733 u38 38) u42 42),Z5750,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨Z2768,(R Z6739 u68 68),Z2768,Z2768⟩,⟨Z3594,(R Z7626 u108 108),Z3594,Z3594⟩⟩,⟨⟨(R u79 Z746 79),Z5010,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z2027 u104 104),(R (R Z5966 u68 68) u83 83),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u106 (R u90 Z3007 90) 106),(R Z6862 u68 68),(R u106 (R u90 Z3007 90) 106),(R u106 (R u90 Z3007 90) 106)⟩,Z3774⟩⟩,⟨⟨⟨Z159,Z4182,Z159,Z159⟩,⟨(R u88 Z1159 88),(R (R (R Z5343 u38 38) u86 86) u102 102),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2344,(R Z6220 u82 82),Z2344,Z2344⟩,⟨(R u63 Z3239 63),(R Z7109 u92 92),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4698,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1500,(R (R Z5620 u38 38) u102 102),Z1500,Z1500⟩,⟨(R u49 Z2548 49),Z6562,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3380,(R (R Z7285 u82 82) u108 108),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z647 79),Z4892,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1796,Z5785,Z1796,Z1796⟩,⟨(R u63 Z2824 63),(R (R Z6762 u68 68) u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3641,(R (R Z7662 u92 92) u108 108),Z3641,Z3641⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z5028 u38 38) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2104 u42 42),(R (R Z6012 u68 68) u108 108),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3061 127),(R Z6907 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4450,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1262 90),(R Z5371 u86 86),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u106 Z2386 106),(R Z6278 u83 83),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3259 127),(R Z7163 u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u106 (R u90 Z495 90) 106),Z4741,(R u106 (R u90 Z495 90) 106),(R u106 (R u90 Z495 90) 106)⟩,⟨Z1536,Z5662,Z1536,Z1536⟩,⟨(R u113 Z2632 113),Z6667,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3467,(R (R Z7348 u83 83) u108 108),Z3467,Z3467⟩⟩,⟨⟨Z692,Z4920,Z692,Z692⟩,⟨(R u40 Z1825 40),(R (R Z5809 u38 38) u102 102),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u116 (R u88 Z2903 88) 116),(R Z6810 u68 68),(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩,⟨Z3692,Z7739,Z3692,Z3692⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5086 u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u106 Z2172 106),Z6060,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3124,Z6937,Z3124,Z3124⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3884,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5125,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R u106 Z2183 106) u108 108),Z6078,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u127 Z3152 127),Z6960,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4466,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1271 90),(R Z5380 u86 86),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2401,(R Z6291 u83 83),Z2401,Z2401⟩,⟨(R u63 Z3265 63),(R (R Z7175 u82 82) u83 83),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u106 (R u90 Z504 90) 106),Z4748,(R u106 (R u90 Z504 90) 106),(R u106 (R u90 Z504 90) 106)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5678 u38 38) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u116 (R u84 Z2682 84) 116),(R Z6682 u108 108),(R u116 (R u84 Z2682 84) 116),(R u116 (R u84 Z2682 84) 116)⟩,⟨Z3495,(R Z7411 u92 92),Z3495,Z3495⟩⟩,⟨⟨Z705,(R (R (R Z4943 u38 38) u86 86) u102 102),Z705,Z705⟩,⟨(R u40 Z1836 40),(R (R Z5814 u38 38) u102 102),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u49 Z2930 49),(R (R Z6819 u68 68) u92 92),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3703,(R Z7808 u108 108),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4072,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1048,Z5151,Z1048,Z1048⟩,⟨(R Z2236 u108 108),Z6140,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3199,Z7000,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z308 15),Z4568,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1364,(R Z5414 u86 86),Z1364,Z1364⟩,⟨(R Z2504 u104 104),(R (R Z6474 u92 92) u108 108),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3297 127),(R Z7217 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4804 u38 38) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u88 Z1652 88),(R (R Z5721 u38 38) u102 102),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u113 Z2727 113),(R Z6721 u68 68),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3543,(R Z7479 u108 108),Z3543,Z3543⟩⟩,⟨⟨(R u15 Z726 15),Z4988,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1923,Z5871,Z1923,Z1923⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z6839 u68 68),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4138,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1093,Z5188,Z1093,Z1093⟩,⟨Z2295,(R Z6195 u82 82),Z2295,Z2295⟩,⟨Z3224,(R (R Z7056 u83 83) u92 92),Z3224,Z3224⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4620 u38 38) u102 102),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1471,Z5596,Z1471,Z1471⟩,⟨(R u113 Z2532 113),Z6538,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3345,(R Z7244 u82 82),Z3345,Z3345⟩⟩,⟨⟨(R (R (R Z615 u68 68) u92 92) u108 108),Z4864,(R (R (R Z615 u68 68) u92 92) u108 108),(R (R (R Z615 u68 68) u92 92) u108 108)⟩,⟨(R u106 Z1753 106),(R (R Z5757 u38 38) u102 102),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2781,(R Z6747 u68 68),Z2781,Z2781⟩,⟨Z3615,(R (R Z7638 u92 92) u108 108),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z751 79),Z5016,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u40 Z2037 40),(R Z5990 u68 68),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u63 Z3024 63),(R Z6884 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3826⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R (R Z4278 u38 38) u86 86) u102 102),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5353 u86 86),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2352,(R Z6232 u82 82),Z2352,Z2352⟩,⟨(R u127 Z3248 127),(R Z7116 u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4716,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1509,Z5630,Z1509,Z1509⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z6583 u108 108),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3418,(R (R Z7295 u83 83) u92 92),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z659 79),Z4903,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1808,(R (R Z5792 u38 38) u102 102),Z1808,Z1808⟩,⟨(R u127 Z2847 127),(R Z6782 u68 68),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3649,(R (R Z7681 u92 92) u108 108),Z3649,Z3649⟩⟩,⟨⟨(R u15 Z768 15),Z5045,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u106 Z2110 106),(R Z6026 u68 68),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3074,(R Z6916 u82 82),Z3074,Z3074⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3986 u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z888 u20 20) u26 26),Z5134,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R (R u106 Z2188 106) u108 108),Z6095,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u127 Z3163 127),(R Z6971 u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z269 u38 38),Z4500,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u90 Z1320 90),(R (R (R Z5385 u38 38) u86 86) u102 102),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6342,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3269 63),(R (R (R Z7183 u82 82) u83 83) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4767,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5704,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u116 Z2687 116),(R Z6688 u108 108),(R u116 Z2687 116),(R u116 Z2687 116)⟩,⟨Z3506,(R Z7424 u92 92),Z3506,Z3506⟩⟩,⟨⟨Z711,(R Z4949 u86 86),Z711,Z711⟩,⟨(R Z1892 u38 38),Z5828,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2946 113),(R (R (R Z6824 u68 68) u92 92) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4086 u38 38) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1069,(R (R Z5157 u38 38) u102 102),Z1069,Z1069⟩,⟨Z2241,Z6162,Z2241,Z2241⟩,⟨Z3208,(R Z7027 u108 108),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4597 u38 38) u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1390 u92 92),Z5432,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u49 Z2512 49),(R Z6487 u92 92),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3316,(R (R Z7228 u82 82) u92 92),Z3316,Z3316⟩⟩,⟨⟨Z569,Z4836,Z569,Z569⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5728,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2738 113),(R Z6730 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3572,(R Z7567 u92 92),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z737 15),Z5001,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1990,(R Z5955 u68 68),Z1990,Z1990⟩,⟨(R u90 Z2995 90),(R Z6847 u68 68),(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4156 u38 38) u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1098 u24 24),Z5192,(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2321,(R Z6210 u82 82),Z2321,Z2321⟩,⟨Z3229,Z7071,Z3229,Z3229⟩⟩,⟨⟨Z406,Z4678,Z406,Z406⟩,⟨Z1482,Z5604,Z1482,Z1482⟩,⟨(R u113 Z2536 113),Z6548,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3355,(R Z7249 u82 82),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4871 u38 38) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1773,Z5764,Z1773,Z1773⟩,⟨(R (R Z2803 u86 86) u102 102),(R (R (R Z6752 u68 68) u82 82) u92 92),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3619,(R Z7643 u92 92),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z755 79),Z5020,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u40 Z2047 40),(R Z5996 u68 68),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u63 Z3037 63),(R Z6896 u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4310 u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5361 u86 86),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R (R Z2370 u38 38) u42 42),(R (R Z6248 u83 83) u92 92),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3252 127),Z7120,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z459,Z4726,Z459,Z459⟩,⟨Z1516,Z5649,Z1516,Z1516⟩,⟨(R u113 Z2575 113),(R Z6610 u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3437,(R (R Z7332 u83 83) u92 92),Z3437,Z3437⟩⟩,⟨⟨Z678,Z4910,Z678,Z678⟩,⟨Z1815,(R (R Z5802 u38 38) u102 102),Z1815,Z1815⟩,⟨Z2855,(R (R Z6788 u68 68) u108 108),Z2855,Z2855⟩,⟨Z3665,Z7695,Z3665,Z3665⟩⟩,⟨⟨(R u79 Z788 79),Z5053,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u106 Z2116 106),Z6032,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3094,(R Z6922 u83 83),Z3094,Z3094⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4014 u38 38) u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z938 u20 20),Z5138,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2210,(R Z6104 u82 82),Z2210,Z2210⟩,⟨Z3175,(R Z6980 u92 92),Z3175,Z3175⟩⟩,⟨⟨Z284,Z4534,Z284,Z284⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R (R Z5389 u38 38) u86 86) u102 102),(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6436,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3273 63),(R (R Z7190 u82 82) u92 92),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4788 u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1606,Z5712,Z1606,Z1606⟩,⟨(R u116 (R u84 Z2691 84) 116),Z6700,(R u116 (R u84 Z2691 84) 116),(R u116 (R u84 Z2691 84) 116)⟩,⟨Z3527,(R Z7432 u92 92),Z3527,Z3527⟩⟩,⟨⟨Z716,Z4955,Z716,Z716⟩,⟨Z1911,Z5836,Z1911,Z1911⟩,⟨(R u113 Z2955 113),(R Z6829 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4106,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1074 u86 86),(R (R Z5162 u38 38) u102 102),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2250,(R (R Z6172 u82 82) u83 83),Z2250,Z2250⟩,⟨Z3214,Z7036,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4604 u38 38) u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1404,(R (R Z5455 u38 38) u102 102),Z1404,Z1404⟩,⟨(R u49 Z2524 49),Z6494,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3321,(R (R Z7234 u82 82) u92 92),Z3321,Z3321⟩⟩,⟨⟨Z581,(R (R Z4850 u38 38) u102 102),Z581,Z581⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5747,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2745 113),(R (R Z6736 u68 68) u92 92),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3585,Z7604,Z3585,Z3585⟩⟩,⟨⟨(R u79 Z743 79),Z5007,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2019,(R (R Z5962 u68 68) u82 82),Z2019,Z2019⟩,⟨(R u106 Z3003 106),(R Z6855 u68 68),(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4174,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1153 u24 24),(R Z5340 u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2339,(R (R Z6216 u82 82) u108 108),Z2339,Z2339⟩,⟨(R u63 Z3235 63),Z7106,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4692,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1496,Z5614,Z1496,Z1496⟩,⟨Z2541,Z6554,Z2541,Z2541⟩,⟨Z3375,(R (R Z7260 u82 82) u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4875 u38 38) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1787,Z5777,Z1787,Z1787⟩,⟨(R u63 Z2811 63),(R (R Z6756 u68 68) u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3635,(R Z7650 u92 92),Z3635,Z3635⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5025 u38 38) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u40 (R Z2051 u38 38) 40),(R Z6008 u68 68),(R u40 (R Z2051 u38 38) 40),(R u40 (R Z2051 u38 38) 40)⟩,⟨(R u127 Z3051 127),(R Z6902 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4426,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1257 u26 26),(R Z5368 u86 86),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u106 Z2380 106),(R Z6258 u83 83),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3256 127),Z7136,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z4735 u86 86),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1530,Z5659,Z1530,Z1530⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6654 u108 108),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3460,(R (R Z7341 u83 83) u92 92),Z3460,Z3460⟩⟩,⟨⟨Z689,Z4917,Z689,Z689⟩,⟨Z1820,(R (R Z5806 u38 38) u102 102),Z1820,Z1820⟩,⟨(R u116 (R u88 Z2892 88) 116),(R (R Z6806 u68 68) u92 92),(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩,⟨Z3689,Z7728,Z3689,Z3689⟩⟩,⟨⟨(R u79 Z793 79),(R (R (R Z5079 u38 38) u86 86) u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u106 Z2169 106),Z6042,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u116 Z3099 116),(R Z6934 u92 92),(R u116 Z3099 116),(R u116 Z3099 116)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4038,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1025,Z5146,Z1025,Z1025⟩,⟨Z2229,Z6130,Z2229,Z2229⟩,⟨Z3194,Z6991,Z3194,Z3194⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4550,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z5406 u86 86),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2477,(R Z6456 u92 92),Z2477,Z2477⟩,⟨(R u127 Z3293 127),(R (R Z7197 u82 82) u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4795 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1630 u24 24),Z5716,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2700,(R (R Z6714 u68 68) u82 82),Z2700,Z2700⟩,⟨Z3538,Z7442,Z3538,Z3538⟩⟩,⟨⟨Z720,Z4981,Z720,Z720⟩,⟨(R Z1918 u102 102),Z5864,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2965,(R (R Z6834 u68 68) u108 108),Z2965,Z2965⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4116,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1083,Z5169,Z1083,Z1083⟩,⟨Z2260,(R (R Z6186 u82 82) u92 92),Z2260,Z2260⟩,⟨Z3220,(R Z7043 u82 82),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4612 u38 38) u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1447,(R (R Z5477 u38 38) u102 102),Z1447,Z1447⟩,⟨(R u113 Z2528 113),(R Z6514 u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3326,(R Z7239 u82 82),Z3326,Z3326⟩⟩,⟨⟨Z590,Z4857,Z590,Z590⟩,⟨(R (R Z1734 u38 38) u42 42),Z5752,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R Z2774 u38 38),(R Z6740 u68 68),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3595,Z7632,Z3595,Z3595⟩⟩,⟨⟨(R u79 Z747 79),Z5011,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2028 u104 104),(R Z5980 u68 68),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u106 (R u90 Z3010 90) 106),(R (R Z6876 u68 68) u108 108),(R u106 (R u90 Z3010 90) 106),(R u106 (R u90 Z3010 90) 106)⟩,Z3810⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4186,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u88 Z1165 88),(R Z5348 u86 86),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2345,(R Z6226 u82 82),Z2345,Z2345⟩,⟨(R u63 Z3241 63),(R Z7110 u92 92),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4706,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1502,(R (R Z5621 u38 38) u102 102),Z1502,Z1502⟩,⟨(R u49 Z2549 49),Z6563,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3397,(R (R Z7286 u82 82) u108 108),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z648 79),Z4898,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1797,Z5787,Z1797,Z1797⟩,⟨(R u63 Z2826 63),(R (R Z6763 u68 68) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3642,(R Z7674 u92 92),Z3642,Z3642⟩⟩,⟨⟨(R u15 Z764 15),Z5032,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z2105 u42 42),(R Z6016 u68 68),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3062 127),(R Z6908 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4454,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1264 90),(R Z5372 u86 86),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u106 Z2387 106),(R Z6280 u83 83),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3260 127),(R Z7165 u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u90 Z497 90),(R (R Z4742 u38 38) u102 102),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u90 Z1538 90),(R (R Z5663 u38 38) u102 102),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2634 113),Z6670,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3488,(R Z7351 u83 83),Z3488,Z3488⟩⟩,⟨⟨Z694,(R Z4939 u86 86),Z694,Z694⟩,⟨Z1827,(R (R Z5810 u38 38) u102 102),Z1827,Z1827⟩,⟨Z2912,(R (R Z6813 u68 68) u108 108),Z2912,Z2912⟩,⟨Z3696,(R Z7761 u108 108),Z3696,Z3696⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5089,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u106 Z2179 106),Z6062,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u63 Z3127 63),(R Z6941 u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z3880⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24615 ok24615)
