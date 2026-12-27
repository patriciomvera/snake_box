import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s25590 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506553) (lf 90117) (lf 90117)) (node (lf 10920940896786378440712) (lf 1135024762163740696) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 64327672045589) (lf 12819005460) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130791) (lf 13153894456) (lf 16712130791) (lf 16712130791))) (node (node (lf 2885804043) (lf 878304193596047406) (lf 2885804043) (lf 2885804043)) (node (lf 12685041813) (lf 9297933724652820332584) (lf 12685041813) (lf 12685041813)) (node (lf 138003407855819) (lf 1062964968028889170) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067180253) (lf 990895278289027128) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14295408787) (lf 954848888546885648) (lf 14295408787) (lf 14295408787)) (node (lf 12953559213) (lf 864785693971841068) (lf 12953559213) (lf 12953559213)) (node (lf 7315693637) (lf 9002893888271801679880) (lf 7315693637) (lf 7315693637)) (lf 3326221)) (node (node (lf 8117414157133615939732) (lf 1116978477548142616) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12175328519692063694914) (lf 954865383100809274) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13429788193594314358828) (lf 990873288056438804) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3342661))) (node (node (node (lf 873778601320824964) (lf 107212852920336) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 129204361715851) (lf 6420241642551826022428) (lf 129204361715851) (lf 129204361715851)) (node (lf 134704738771093) (lf 11409285162) (lf 134704738771093) (lf 134704738771093)) (node (lf 113643749955258445950943320) (lf 129754989428796) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 9887652997285959254020) (lf 107214866874426) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1107989974220161190) (lf 9150422822457658785832) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1567320846287716380) (lf 8559919828922833928200) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 9445872513899808129212) (lf 1062977062656868408) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 31337759285257) (lf 837764092583575568) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564847) (lf 6863008546213539004462) (lf 1564847) (lf 1564847)) (node (lf 16040927463) (lf 8560280116893024223240) (lf 16040927463) (lf 16040927463)) (lf 3522841)) (node (node (lf 1269903) (lf 94563234840600) (lf 1269903) (lf 1269903)) (node (lf 1941701) (lf 9298122889031309770816) (lf 1941701) (lf 1941701)) (node (lf 13577380161132323242088) (lf 8117513229723985657876) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3227987))) (node (node (node (lf 1613957) (lf 107213658325016) (lf 1613957) (lf 1613957)) (node (lf 130304812884139) (lf 819740899323330588) (lf 130304812884139) (lf 130304812884139)) (node (lf 135804250415315) (lf 13556768842) (lf 135804250415315) (lf 135804250415315)) (node (lf 1153058410315186392) (lf 134153707094086) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 95667109314694) (lf 963886881576763476) (lf 95667109314694) (lf 95667109314694)) (node (lf 33539064487979) (lf 9150539916047970631720) (lf 33539064487979) (lf 33539064487979)) (node (lf 16980353237) (lf 103363220307976) (lf 16980353237) (lf 16980353237)) (node (lf 2105535) (lf 9002956971651933814852) (lf 2105535) (lf 2105535))) (node (node (lf 10537361547) (lf 1116992771199516688) (lf 10537361547) (lf 10537361547)) (node (lf 1630403) (lf 9298023799943902789678) (lf 1630403) (lf 1630403)) (node (lf 108807751488355205487820840) (lf 115458116829196) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3162411)) (node (node (lf 417827) (lf 1135002771930857496) (lf 417827) (lf 417827)) (node (lf 102158438020456222141603906) (lf 9150548947436481200212) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880243) (lf 120957419880486) (lf 16577880243) (lf 16577880243)) (lf 3293533))) (node (node (node (lf 1140924421) (lf 107212853329948) (lf 1140924421) (lf 1140924421)) (node (lf 1071961176664260750) (lf 981870486714171420) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5973401625) (lf 990895278490615868) (lf 5973401625) (lf 5973401625)) (node (lf 9298289549712696230074) (lf 129757136912476) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14161207443) (lf 92361661284368) (lf 14161207443) (lf 14161207443)) (node (lf 35738222026781) (lf 9150368781461153497132) (lf 35738222026781) (lf 35738222026781)) (node (lf 106994141370981130044981282) (lf 846751500763332616) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105597) (lf 9003002008747719229510) (lf 2105597) (lf 2105597))) (node (node (lf 51131384569869) (lf 116555749425168) (lf 51131384569869) (lf 51131384569869)) (node (lf 1035945575395639430) (lf 864791189248278582) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16846266603) (lf 7231889370199221420052) (lf 16846266603) (lf 16846266603)) (lf 3359035)) (node (node (lf 100616656707719) (lf 963875879145439256) (lf 100616656707719) (lf 100616656707719)) (node (lf 48933972369477) (lf 747674510333100044) (lf 48933972369477) (lf 48933972369477)) (node (lf 16980549875) (lf 7231970447087142141994) (lf 16980549875) (lf 16980549875)) (lf 3375473)))) (node (node (node (node (lf 286739) (lf 3375485) (lf 286739) (lf 286739)) (node (lf 15637749897) (lf 6346436651858344083484) (lf 15637749897) (lf 15637749897)) (node (lf 134704738771155) (lf 891794096455729172) (lf 134704738771155) (lf 134704738771155)) (node (lf 16577880247) (lf 14496235576) (lf 16577880247) (lf 16577880247))) (node (node (lf 11476770955) (lf 878304194132918326) (lf 11476770955) (lf 11476770955)) (node (lf 16443138197) (lf 9297942731852075089960) (lf 16443138197) (lf 16443138197)) (node (lf 1126020867820241098) (lf 1044956066809110620) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 141304224719069) (lf 945863679390810168) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 954848892909928580) (lf 819747494782369808) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12684992669) (lf 94565516820524) (lf 12684992669) (lf 12684992669)) (node (lf 15638241477) (lf 8117459179931387346952) (lf 15638241477) (lf 15638241477)) (lf 3490065)) (node (node (lf 270359) (lf 837761893560287256) (lf 270359) (lf 270359)) (node (lf 99740291233317385788735498) (lf 954868679756595264) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906676909) (lf 9002857866071852417044) (lf 15906676909) (lf 15906676909)) (lf 3457353))) (node (node (node (lf 1409392645) (lf 107214061027344) (lf 1409392645) (lf 1409392645)) (node (lf 1053937981860438154) (lf 774704903049543708) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 9003002018649834406084) (lf 945860936517435434) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 113643749955257345633878072) (lf 115461874925636) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 95118293049477) (lf 105558351306816) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737953558569) (lf 7896071247040891846696) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810651) (lf 7305577260705321746440) (lf 1810651) (lf 1810651)) (node (lf 1056887) (lf 9002893916859104002108) (lf 1056887) (lf 1056887))) (node (node (lf 48932092846089) (lf 94565516541968) (lf 48932092846089) (lf 48932092846089)) (node (lf 96718788228421268288241696) (lf 7084387489496965791790) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911047) (lf 81373255860236) (lf 16040911047) (lf 16040911047)) (lf 3473693)) (node (node (lf 855771900466610318) (lf 94565516541976) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1941645) (lf 9298276011418640646208) (lf 1941645) (lf 1941645)) (node (lf 1657395039200723048) (lf 9002983966861419020308) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3408215))) (node (node (node (lf 4765048839) (lf 107215269134360) (lf 4765048839) (lf 4765048839)) (node (lf 15906218125) (lf 7822257242551085383708) (lf 15906218125) (lf 15906218125)) (node (lf 135804250415255) (lf 14764728412) (lf 135804250415255) (lf 135804250415255)) (node (lf 8389615707) (lf 129755928952906) (lf 8389615707) (lf 8389615707))) (node (node (lf 1224996691971784716) (lf 1135023667417153620) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 103916399648923) (lf 981877085260431400) (lf 103916399648923) (lf 103916399648923)) (node (lf 778327) (lf 115457848393736) (lf 778327) (lf 778327)) (node (lf 2023663) (lf 9002983993249698086980) (lf 2023663) (lf 2023663))) (node (node (lf 14698111123) (lf 105558351282192) (lf 14698111123) (lf 14698111123)) (node (lf 11953940565910645915652) (lf 1135002771931119662) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1117020816129425576) (lf 129751768203276) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3359023)) (node (node (lf 1384581) (lf 954863182198259736) (lf 1384581) (lf 1384581)) (node (lf 120410953392339) (lf 9298276023513268551766) (lf 120410953392339) (lf 120410953392339)) (node (lf 9224480056519836713138) (lf 7969840207837843128358) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3162467))) (node (node (node (lf 2751602697) (lf 1116999920441557020) (lf 2751602697) (lf 2751602697)) (node (lf 32439284424723) (lf 9150539909450900865052) (lf 32439284424723) (lf 32439284424723)) (node (lf 66526426865689) (lf 972885278027612228) (lf 66526426865689) (lf 66526426865689)) (node (lf 70926889558125) (lf 134156257230956) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 7748434236364146507923) (lf 102258473893904) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723570860061) (lf 7822239236948668891180) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876163) (lf 1044909887320424456) (lf 1876163) (lf 1876163)) (node (lf 3162371) (lf 9003002010946742485066) (lf 3162371) (lf 3162371))) (node (node (lf 86322065875085) (lf 1135024762163740688) (lf 86322065875085) (lf 86322065875085)) (node (lf 4765294601) (lf 9298023804341949300790) (lf 4765294601) (lf 4765294601)) (node (lf 16040943787) (lf 103364025614356) (lf 16040943787) (lf 16040943787)) (lf 3350935)) (node (node (lf 127005875364007) (lf 116553870327832) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132995624981) (lf 801717705861644300) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980582645) (lf 11945836594) (lf 16980582645) (lf 16980582645)) (lf 3506545)))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (node (lf 25841543503883) (lf 7084306414808068325404) (lf 25841543503883) (lf 25841543503883)) (node (lf 134704470319301) (lf 990873288258060308) (lf 134704470319301) (lf 134704470319301)) (node (lf 9150697582724241866934) (lf 16375513144) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11476885643) (lf 963877534855512118) (lf 11476885643) (lf 11476885643)) (node (lf 2007189) (lf 7822239234749645635624) (lf 2007189) (lf 2007189)) (node (lf 1126020317460381850) (lf 1099005860212703295) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 141304224522429) (lf 1098986069003108408) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 5838921751) (lf 954855485616750608) (lf 5838921751) (lf 5838921751)) (node (lf 9298023808194401632412) (lf 9150539918246993887276) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1941733) (lf 8560199052099731406856) (lf 1941733) (lf 1941733)) (lf 3227925)) (node (node (lf 778267) (lf 963862685005709336) (lf 778267) (lf 778267)) (node (lf 1663173) (lf 1116998268757852224) (lf 1663173) (lf 1663173)) (node (lf 7584211047) (lf 8117450179329202356244) (lf 7584211047) (lf 7584211047)) (lf 3260747))) (node (node (node (lf 10000343173) (lf 13086867472) (lf 10000343173) (lf 10000343173)) (node (lf 33538124898317) (lf 9150359765465805717532) (lf 33538124898317) (lf 33538124898317)) (node (lf 9003002017000365523092) (lf 12819251250) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303956283625) (lf 129755526299716) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1171471) (lf 1116999922857476160) (lf 1171471) (lf 1171471)) (node (lf 66524279136297) (lf 9298023796645367906344) (lf 66524279136297) (lf 66524279136297)) (node (lf 16980353243) (lf 8707529810309797806088) (lf 16980353243) (lf 16980353243)) (node (lf 1007727) (lf 7453376426261984362564) (lf 1007727) (lf 1007727))) (node (node (lf 84628054252196339615170568) (lf 95662746484752) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1153027620231151776) (lf 837765195719196718) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15503777959) (lf 7969741114352389636108) (lf 15503777959) (lf 15503777959)) (lf 3440927)) (node (node (lf 2214797329) (lf 837765192095219736) (lf 2214797329) (lf 2214797329)) (node (lf 1062970471896088716) (lf 1135023662652096590) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7852679251) (lf 7231889380094826070054) (lf 7852679251) (lf 7852679251)) (lf 3359067))) (node (node (node (lf 13355786375) (lf 119859854393368) (lf 13355786375) (lf 13355786375)) (node (lf 11142328850567594852390) (lf 864776895597117468) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 972895731106496662) (lf 15838576735) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16980599019) (lf 127557442535506) (lf 16980599019) (lf 16980599019))) (node (node (lf 3422724115) (lf 1135024766928781398) (lf 3422724115) (lf 3422724115)) (node (lf 138001260109995) (lf 9298275998224501112872) (lf 138001260109995) (lf 138001260109995)) (node (lf 2105561) (lf 129751499767816) (lf 2105561) (lf 2105561)) (node (lf 2105473) (lf 9003056050843736145988) (lf 2105473) (lf 2105473))) (node (node (lf 8043618171440365453450) (lf 105560632983568) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1630279) (lf 9298113871936450363438) (lf 1630279) (lf 1630279)) (node (lf 136355080077480) (lf 7231970430594467725324) (lf 136355080077480) (lf 136355080077480)) (lf 3162419)) (node (node (lf 125355869667460) (lf 1135007169977434136) (lf 125355869667460) (lf 125355869667460)) (node (lf 133605361344659) (lf 860280996443275272) (lf 133605361344659) (lf 133605361344659)) (node (lf 13724936103172250681444) (lf 103365502009386) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3309923))) (node (node (node (lf 9195012228) (lf 92364211552291) (lf 9195012228) (lf 9195012228)) (node (lf 12550856883) (lf 9298275991627431346204) (lf 12550856883) (lf 12550856883)) (node (lf 16711885015) (lf 990900776048754758) (lf 16711885015) (lf 16711885015)) (node (lf 68726792364093) (lf 8560181060790966075442) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 46730922074117) (lf 117653515730960) (lf 46730922074117) (lf 46730922074117)) (node (lf 68723570745373) (lf 7084387488397454164012) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990891) (lf 8117414143935113560072) (lf 1990891) (lf 1990891)) (node (lf 3285391) (lf 9003002015344788996178) (lf 3285391) (lf 3285391))) (node (node (lf 88521223348365) (lf 756690501989793816) (lf 88521223348365) (lf 88521223348365)) (node (lf 7047159877) (lf 9298113876334496874550) (lf 7047159877) (lf 7047159877)) (node (lf 9224444023324234301610) (lf 115458653700116) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3473729)) (node (node (lf 1035923583082487942) (lf 136347495546904) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 51133264076869) (lf 909804096918732812) (lf 51133264076869) (lf 51133264076869)) (node (lf 16980549861) (lf 111062620389426) (lf 16980549861) (lf 16980549861)) (lf 3309941)))) (node (node (node (node (lf 1597575) (lf 3506559) (lf 1597575) (lf 1597575)) (node (lf 129204361732267) (lf 8043537106642709839900) (lf 129204361732267) (lf 129204361732267)) (node (lf 134705007239381) (lf 882796792805621798) (lf 134705007239381) (lf 134705007239381)) (node (lf 66528306077785) (lf 115461338054716) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1155085) (lf 1135014320695902262) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407855638) (lf 7084387486198430908456) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718605853) (lf 6936606350433440595976) (lf 68725718605853) (lf 68725718605853)) (node (lf 139104127525053) (lf 1044953867785797688) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14429642887) (lf 1116985074618007568) (lf 14429642887) (lf 14429642887)) (node (lf 516143) (lf 981879284283686956) (lf 516143) (lf 516143)) (node (lf 1892455) (lf 8117540244724680163336) (lf 1892455) (lf 1892455)) (lf 3375385)) (node (node (lf 1319063) (lf 783720896249823256) (lf 1319063) (lf 1319063)) (node (lf 15906463941) (lf 9150539929242110165056) (lf 15906463941) (lf 15906463941)) (node (lf 16040943791) (lf 7969885233938512265236) (lf 16040943791) (lf 16040943791)) (lf 3457359))) (node (node (node (lf 1155205) (lf 13087146000) (lf 1155205) (lf 1155205)) (node (lf 11068532865973856059404) (lf 783712102304301084) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 103367511432038939215151126) (lf 13154115652) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445854497302812360920) (lf 118760544075846) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 5301739535) (lf 13087146062) (lf 5301739535) (lf 5301739535)) (node (lf 66524816023577) (lf 92366493564968) (lf 66524816023577) (lf 66524816023577)) (node (lf 14832803997) (lf 7305676339897124077576) (lf 14832803997) (lf 14832803997)) (node (lf 115457138689183988937637950) (lf 8707755023276515573828) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3959660571) (lf 1135002771930857488) (lf 3959660571) (lf 3959660571)) (node (lf 581699) (lf 7822284274044454305838) (lf 581699) (lf 581699)) (node (lf 8121098345) (lf 103363488743436) (lf 8121098345) (lf 8121098345)) (lf 3162407)) (node (node (lf 1319069) (lf 963865983540641816) (lf 1319069) (lf 1319069)) (node (lf 12322920488879339945998) (lf 119854284357710) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577896691) (lf 107763280150566) (lf 16577896691) (lf 16577896691)) (lf 3539291))) (node (node (node (lf 13355901063) (lf 138546787147800) (lf 13355901063) (lf 13355901063)) (node (lf 131403384971431) (lf 9150449837458353291292) (lf 131403384971431) (lf 131403384971431)) (node (lf 1777753) (lf 120952655151160) (lf 1777753) (lf 1777753)) (node (lf 16846315707) (lf 127557845188696) (lf 16846315707) (lf 16846315707))) (node (node (lf 10403094675) (lf 136352529055856) (lf 10403094675) (lf 10403094675)) (node (lf 9224227824150619963546) (lf 783720898397323308) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 876645) (lf 7748434226463977652232) (lf 876645) (lf 876645)) (node (lf 8658034801) (lf 8560235114981610897478) (lf 8658034801) (lf 8658034801))) (node (node (lf 18143888187405) (lf 136347495546896) (lf 18143888187405) (lf 18143888187405)) (node (lf 127008023044231) (lf 7084387493895012302902) (lf 127008023044231) (lf 127008023044231)) (node (lf 7315742795) (lf 8560181039900245147660) (lf 7315742795) (lf 7315742795)) (lf 3326259)) (node (node (lf 88859811120682653817520134) (lf 1116994970222805016) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8929206032956583854226) (lf 909801897895477256) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13724936103172250566740) (lf 120957688315946) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 3260781))) (node (node (node (lf 1138699) (lf 963877533915988008) (lf 1138699) (lf 1138699)) (node (lf 16308986035) (lf 774711500119310376) (lf 16308986035) (lf 16308986035)) (node (lf 51133398278219) (lf 990902975072010314) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672121417788) (lf 8117540267814424346674) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10182981044251920580612) (lf 138546786795536) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16980091067) (lf 9297996777246626889772) (lf 16980091067) (lf 16980091067)) (node (lf 7315726437) (lf 7969876220142187741192) (lf 7315726437) (lf 7315726437)) (node (lf 3211529) (lf 9003074076237361938520) (lf 3211529) (lf 3211529))) (node (node (lf 103914386137229) (lf 837755296490422296) (lf 103914386137229) (lf 103914386137229)) (node (lf 1477229060987322376) (lf 864793390553235514) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 62129722662957) (lf 129752305074196) (lf 62129722662957) (lf 62129722662957)) (lf 3178821)) (node (node (lf 31338833174537) (lf 1117009263874179096) (lf 31338833174537) (lf 31338833174537)) (node (lf 48933972254741) (lf 1044912086343999500) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147479) (lf 127555295051826) (lf 8121147479) (lf 8121147479)) (lf 3408249))))) (node (node (node (node (node (lf 155653) (lf 3539321) (lf 155653) (lf 155653)) (node (lf 11342766217) (lf 136347495825432) (lf 11342766217) (lf 11342766217)) (node (lf 64327135043605) (lf 9932890132) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130775) (lf 13288128568) (lf 16712130775) (lf 16712130775))) (node (node (lf 5033517067) (lf 107214061289518) (lf 5033517067) (lf 5033517067)) (node (lf 16443220147) (lf 6862972514117985091624) (lf 16443220147) (lf 16443220147)) (node (lf 120410684874907) (lf 990910671653404760) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067180221) (lf 1062952873400696888) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10537312389) (lf 1116978477548142608) (lf 10537312389) (lf 10537312389)) (node (lf 12953559197) (lf 9150449846254446313516) (lf 12953559197) (lf 12953559197)) (node (lf 7852564549) (lf 7453376393276635529224) (lf 7852564549) (lf 7852564549)) (lf 3375377)) (node (node (lf 8117414157133615939724) (lf 1134992876326060056) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12175256455500754599946) (lf 9298113878533520130106) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16980484331) (lf 1062930883168108564) (lf 16980484331) (lf 16980484331)) (lf 3162439))) (node (node (node (lf 872488965) (lf 92363473354768) (lf 872488965) (lf 872488965)) (node (lf 129205167022219) (lf 6715389547731715719196) (lf 129205167022219) (lf 129205167022219)) (node (lf 134705007206597) (lf 105014769418282) (lf 134705007206597) (lf 134705007206597)) (node (lf 113643749955258445950812216) (lf 134153036005436) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 95118293049483) (lf 1116999922454822970) (lf 95118293049483) (lf 95118293049483)) (node (lf 1107989974220161174) (lf 9297996775047603634216) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 12839492372788973043740) (lf 81372987424776) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9335178535360133824700) (lf 1099008059235991608) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 48929945329673) (lf 864785690750451728) (lf 48929945329673) (lf 48929945329673)) (node (lf 1581121) (lf 7084369475098456277038) (lf 1581121) (lf 1581121)) (node (lf 16577798375) (lf 9003001974662858768392) (lf 16577798375) (lf 16577798375)) (lf 3375389)) (node (node (lf 1564827) (lf 954857684640038936) (lf 1564827) (lf 1564827)) (node (lf 1613965) (lf 981890279399964736) (lf 1613965) (lf 1613965)) (node (lf 13577380161132323242088) (lf 9002956945263654748180) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3277139))) (node (node (node (lf 1105927) (lf 107213926793240) (lf 1105927) (lf 1105927)) (node (lf 130303739125901) (lf 9150404801462079504412) (lf 130303739125901) (lf 130303739125901)) (node (lf 119311441748119) (lf 14094426194) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153058410180968664) (lf 118760812511306) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 10035172900632860393480) (lf 981901280086278228) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 94905178124558541550665754) (lf 9298113868637915480104) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832803997) (lf 107761266884616) (lf 14832803997) (lf 14832803997)) (node (lf 2056439) (lf 8117540277710028996676) (lf 2056439) (lf 2056439))) (node (node (lf 12550643867) (lf 1135007169977434128) (lf 12550643867) (lf 12550643867)) (node (lf 1663171) (lf 954858784151945262) (lf 1663171) (lf 1663171)) (node (lf 136904835915945) (lf 118756651761676) (lf 136904835915945) (lf 136904835915945)) (lf 3244331)) (node (node (lf 1417385) (lf 837769590141796376) (lf 1417385) (lf 1417385)) (node (lf 102157552558725185994768402) (lf 1117009263874408532) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846315731) (lf 127554489745446) (lf 16846315731) (lf 16846315731)) (lf 3342685))) (node (node (node (lf 1677795333) (lf 954870333855924252) (lf 1677795333) (lf 1677795333)) (node (lf 1071961176664227982) (lf 85769423798300) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 66526426882073) (lf 891820484734795844) (lf 66526426882073) (lf 66526426882073)) (node (lf 2072701) (lf 134155183489116) (lf 2072701) (lf 2072701))) (node (node (lf 12013756563) (lf 94560952975376) (lf 12013756563) (lf 12013756563)) (node (lf 68723839311931) (lf 9297942734051098345516) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892581) (lf 882780298319167496) (lf 1892581) (lf 1892581)) (node (lf 2105593) (lf 8707908146763358076998) (lf 2105593) (lf 2105593))) (node (node (lf 85835946946058649289785356) (lf 1117009263874179088) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1035945575395639430) (lf 7822284278442500816950) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726091) (lf 7305676346494193844244) (lf 15906726091) (lf 15906726091)) (lf 3391803)) (node (node (lf 127005875314855) (lf 105560632983576) (lf 127005875314855) (lf 127005875314855)) (node (lf 64327403610195) (lf 765688908842614796) (lf 64327403610195) (lf 64327403610195)) (node (lf 16443662549) (lf 7305793452179133595690) (lf 16443662549) (lf 16443662549)) (lf 3441009)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391869) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127554691580040) (lf 6420223628153316507676) (lf 127554691580040) (lf 127554691580040)) (node (lf 119311307530389) (lf 909808494965243924) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577781975) (lf 14764703800) (lf 16577781975) (lf 16577781975))) (node (node (lf 13624254603) (lf 878307492667850806) (lf 13624254603) (lf 13624254603)) (node (lf 1548437) (lf 6863008542915004121128) (lf 1548437) (lf 1548437)) (node (lf 990912328639266970) (lf 1062970465587028060) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 141304224719037) (lf 972885277557686328) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1237015) (lf 837761893560287248) (lf 1237015) (lf 1237015)) (node (lf 16980091053) (lf 1116987273641574444) (lf 16980091053) (lf 16980091053)) (node (lf 1908965) (lf 8560181037701221892104) (lf 1908965) (lf 1908965)) (lf 3522833)) (node (node (lf 270351) (lf 864783491727163416) (lf 270351) (lf 270351)) (node (lf 15772377291) (lf 963875879145553984) (lf 15772377291) (lf 15772377291)) (node (lf 16980484269) (lf 7305793440084505690132) (lf 16980484269) (lf 16980484269)) (lf 3539273))) (node (node (node (lf 4630618117) (lf 107214597963792) (lf 4630618117) (lf 4630618117)) (node (lf 1053944578930204810) (lf 7822194192156302082076) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 8117540287063797563540) (lf 990885382885965866) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 136905775554793) (lf 118760409858116) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10537246853) (lf 107215269249088) (lf 10537246853) (lf 10537246853)) (node (lf 35737953558553) (lf 8043645199630836695080) (lf 35737953558553) (lf 35737953558553)) (node (lf 16980353243) (lf 7748299118475156291592) (lf 16980353243) (lf 16980353243)) (node (lf 1056879) (lf 8560181066288524214332) (lf 1056879) (lf 1056879))) (node (node (lf 84626873552489231146975240) (lf 1116987273641295888) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11806492703664705601568) (lf 837765193437495342) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040911015) (lf 666609714423037964) (lf 16040911015) (lf 16040911015)) (lf 3490077)) (node (node (lf 2214830105) (lf 1116987273641295896) (lf 2214830105) (lf 2214830105)) (node (lf 14832672909) (lf 981901273039798350) (lf 14832672909) (lf 14832672909)) (node (lf 1657395039200706664) (lf 8560280123490093989908) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3424599))) (node (node (node (lf 9597689991) (lf 13086867480) (lf 9597689991) (lf 9597689991)) (node (lf 1062952877763674252) (lf 837755300114546716) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 135804116164807) (lf 15570108479) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615675) (lf 134153975529546) (lf 8389615675) (lf 8389615675))) (node (node (lf 1224996691971784712) (lf 981902379597906006) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 103916399583387) (lf 9298140890235679752232) (lf 103916399583387) (lf 103916399583387)) (node (lf 778319) (lf 118756383326216) (lf 778319) (lf 778319)) (node (lf 2023615) (lf 8560280149878373056580) (lf 2023615) (lf 2023615))) (node (node (lf 12550627467) (lf 954868679756480528) (lf 12550627467) (lf 12550627467)) (node (lf 15369674949) (lf 7896161322331974303790) (lf 15369674949) (lf 15369674949)) (node (lf 128108541542568) (lf 134149814779916) (lf 128108541542568) (lf 128108541542568)) (lf 3440943)) (node (node (lf 1876137) (lf 963870381587218456) (lf 1876137) (lf 1876137)) (node (lf 133605092925651) (lf 1135043453861691504) (lf 133605092925651) (lf 133605092925651)) (node (lf 2007157) (lf 8707836071577133973542) (lf 2007157) (lf 2007157)) (lf 3195235))) (node (node (node (lf 2751668233) (lf 1135014318951071772) (lf 2751668233) (lf 2751668233)) (node (lf 11289668611578869858322) (lf 9298113862040845713436) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 8120901657) (lf 990899676537126980) (lf 8120901657) (lf 8120901657)) (node (lf 68727329366109) (lf 1062947375842525234) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1220629) (lf 105557411430416) (lf 1220629) (lf 1220629)) (node (lf 35738221912093) (lf 819749697698054188) (lf 35738221912093) (lf 35738221912093)) (node (lf 1925351) (lf 7231970428395444469768) (lf 1925351) (lf 1925351)) (node (lf 3187075) (lf 9003056054142271029322) (lf 3187075) (lf 3187075))) (node (node (lf 103914386186389) (lf 136347495825424) (lf 103914386186389) (lf 103914386186389)) (node (lf 7047159879) (lf 1116992771199713334) (lf 7047159879) (lf 7047159879)) (node (lf 16846250187) (lf 107762072190996) (lf 16846250187) (lf 16846250187)) (lf 3375425)) (node (node (lf 127005875298439) (lf 117653516173336) (lf 127005875298439) (lf 127005875298439)) (node (lf 64327135158341) (lf 846753702135431180) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905641205973) (lf 103366038880306) (lf 136905641205973) (lf 136905641205973)) (lf 3539313)))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 1597573) (lf 1597573)) (node (lf 90068884532266470469812234) (lf 756690504540028956) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 117112149942421) (lf 1044916484390510612) (lf 117112149942421) (lf 117112149942421)) (node (lf 2039929) (lf 107764756545596) (lf 2039929) (lf 2039929))) (node (node (lf 13624369291) (lf 981891933365026870) (lf 13624369291) (lf 13624369291)) (node (lf 134153036513428) (lf 819747498674798632) (lf 134153036513428) (lf 134153036513428)) (node (lf 1810525) (lf 5460866824533992112136) (lf 1810525) (lf 1810525)) (node (lf 139104664527069) (lf 1044943972181000248) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12282159251) (lf 963862685005709328) (lf 12282159251) (lf 12282159251)) (node (lf 532543) (lf 9298113870836938735660) (lf 532543) (lf 532543)) (node (lf 16443547845) (lf 8117513223126915891208) (lf 16443547845) (lf 16443547845)) (lf 3277077)) (node (node (lf 188431) (lf 92366493253656) (lf 188431) (lf 188431)) (node (lf 1810635) (lf 1135012667535769664) (lf 1810635) (lf 1810635)) (node (lf 7584211023) (lf 8560172037099036901396) (lf 7584211023) (lf 7584211023)) (lf 3293515))) (node (node (node (lf 1122437) (lf 116561319460880) (lf 1122437) (lf 1122437)) (node (lf 59927477723179) (lf 9297933718055750565916) (lf 59927477723179) (lf 59927477723179)) (node (lf 9003002018649834291348) (lf 1564728) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 141303956283609) (lf 134153572876356) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1140973579) (lf 116561319460942) (lf 1140973579) (lf 1140973579)) (node (lf 66524279136281) (lf 954855485617061928) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103053766813) (lf 91268592222216) (lf 139103053766813) (lf 139103053766813)) (node (lf 1007711) (lf 7969885260326791331908) (lf 1007711) (lf 1007711))) (node (node (lf 84628054252200188107210760) (lf 954858784151683088) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 140750441922720) (lf 9150422825756193669166) (lf 140750441922720) (lf 140750441922720)) (node (lf 9076870068535266164902) (lf 93467883945996) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473695)) (node (node (lf 4362346521) (lf 864786790262095896) (lf 4362346521) (lf 4362346521)) (node (lf 61028197556295) (lf 117655261069390) (lf 61028197556295) (lf 61028197556295)) (node (lf 7852679219) (lf 7305676356389798494246) (lf 7852679219) (lf 7852679219)) (lf 3391835))) (node (node (node (lf 11208351879) (lf 7516741656) (lf 11208351879) (lf 11208351879)) (node (lf 11142328850567594852366) (lf 7822284264148849655836) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1108004270019068054) (lf 16376127604) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16980599003) (lf 129756465823826) (lf 16980599003) (lf 16980599003))) (node (node (lf 5570207763) (lf 119859854573658) (lf 5570207763) (lf 5570207763)) (node (lf 7010609527555859234970) (lf 6715398563727063498796) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1777825) (lf 134149546344456) (lf 1777825) (lf 1777825)) (node (lf 8658067577) (lf 8560199086184591867974) (lf 8658067577) (lf 8658067577))) (node (node (lf 1286173) (lf 1116998268757737488) (lf 1286173) (lf 1286173)) (node (lf 5839118407) (lf 9150548926545760272430) (lf 5839118407) (lf 5839118407)) (node (lf 1925227) (lf 8560136003903971360780) (lf 1925227) (lf 1925227)) (lf 3195187)) (node (node (lf 1368103) (lf 864793387331960856) (lf 1368103) (lf 1368103)) (node (lf 8929206034056162730178) (lf 9127321608) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 13724936103172250681428) (lf 107763548586026) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 3178857))) (node (node (node (lf 92368171745412) (lf 92364211773480) (lf 92368171745412) (lf 92368171745412)) (node (lf 12282388627) (lf 6420241649148895789096) (lf 12282388627) (lf 12282388627)) (node (lf 16711885013) (lf 1062958370959122502) (lf 16711885013) (lf 16711885013)) (node (lf 114852675792889672658419804) (lf 7969939293626715226162) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10182728842672787832836) (lf 119852807421968) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12953559227) (lf 7822257251347178405932) (lf 12953559227) (lf 12953559227)) (node (lf 1925315) (lf 8560136001704948105224) (lf 1925315) (lf 1925315)) (node (lf 3293443) (lf 9003056058540317540434) (lf 3293443) (lf 3293443))) (node (node (lf 103914654638229) (lf 774704900767711256) (lf 103914654638229) (lf 103914654638229)) (node (lf 5973254153) (lf 1116992771199991862) (lf 5973254153) (lf 5973254153)) (node (lf 1941613) (lf 118757188632596) (lf 1941613) (lf 1941613)) (lf 3506497)) (node (node (lf 1035927981128999046) (lf 138546787237912) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 64327672078421) (lf 945832893937762316) (lf 64327672078421) (lf 64327672078421)) (node (lf 16980549845) (lf 115460666966066) (lf 16980549845) (lf 16980549845)) (lf 3342709)))) (node (node (node (node (lf 1204363) (lf 2349006864) (lf 1204363) (lf 1204363)) (node (lf 102815948431499) (lf 756690506821730332) (lf 102815948431499) (lf 102815948431499)) (node (lf 121510599237781) (lf 990883183862710310) (lf 121510599237781) (lf 121510599237781)) (node (lf 66528306077753) (lf 118759872987196) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 15944059559947) (lf 107214866595898) (lf 15944059559947) (lf 15944059559947)) (node (lf 93696104730989123407757334) (lf 837761894902612008) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718556701) (lf 7231754255613330292744) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445872513900345131228) (lf 1062968266563715128) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14429905047) (lf 1134999473395925008) (lf 14429905047) (lf 14429905047)) (node (lf 1581247) (lf 1116987273641852972) (lf 1581247) (lf 1581247)) (node (lf 7047274567) (lf 8560262102494514708488) (lf 7047274567) (lf 7047274567)) (lf 3424537)) (node (node (lf 1319055) (lf 819749693805658136) (lf 1319055) (lf 1319055)) (node (lf 13624713357) (lf 9298113881832055013440) (lf 13624713357) (lf 13624713357)) (node (lf 16040911023) (lf 8117459186528457113620) (lf 16040911023) (lf 16040911023)) (lf 3490127))) (node (node (node (lf 13221601413) (lf 136352529055760) (lf 13221601413) (lf 13221601413)) (node (lf 12684992683) (lf 7822203199355556839452) (lf 12684992683) (lf 12684992683)) (node (lf 103367511432038939215052822) (lf 13288128575) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1153058410315284712) (lf 120959567364166) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 5301985295) (lf 136347495546947) (lf 5301985295) (lf 5301985295)) (node (lf 66524279021593) (lf 1116985074618318888) (lf 66524279021593) (lf 66524279021593)) (node (lf 2072797) (lf 8560054936911655288840) (lf 2072797) (lf 2072797)) (node (lf 2105595) (lf 9002902928456405270596) (lf 2105595) (lf 2105595))) (node (node (lf 6107144219) (lf 837769590141796368) (lf 6107144219) (lf 6107144219)) (node (lf 614467) (lf 7896071250339426730030) (lf 614467) (lf 614467)) (node (lf 66528037642281) (lf 107761535320076) (lf 66528037642281) (lf 66528037642281)) (lf 3211559)) (node (node (lf 1581217) (lf 981880382318559256) (lf 1581217) (lf 1581217)) (node (lf 12322920488879339913230) (lf 1135026961187029070) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16846332147) (lf 108862791794726) (lf 16846332147) (lf 16846332147)) (lf 3178845))) (node (node (node (lf 13356032135) (lf 138551552344088) (lf 13356032135) (lf 13356032135)) (node (lf 131403384971407) (lf 9298023790048298139676) (lf 131403384971407) (lf 131403384971407)) (node (lf 5973401685) (lf 882808887433527356) (lf 5973401685) (lf 5973401685)) (node (lf 16846250203) (lf 129756868477016) (lf 16846250203) (lf 16846250203))) (node (node (lf 12013707411) (lf 138551552344176) (lf 12013707411) (lf 12013707411)) (node (lf 9224227823600260169882) (lf 7822203208151649861676) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942181) (lf 7969795155348894924808) (lf 942181) (lf 942181)) (node (lf 8658034753) (lf 8560262136579375169606) (lf 8658034753) (lf 8658034753))) (node (node (lf 33537050976269) (lf 138546787237904) (lf 33537050976269) (lf 33537050976269)) (node (lf 126458200121538) (lf 837769593765707830) (lf 126458200121538) (lf 126458200121538)) (node (lf 7315742763) (lf 8707836057283482812428) (lf 7315742763) (lf 7315742763)) (lf 3359031)) (node (node (lf 100617059377319) (lf 1135009369000722456) (lf 100617059377319) (lf 100617059377319)) (node (lf 8929206034056095482002) (lf 990866691188293640) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028083) (lf 127554758180906) (lf 139104933028083) (lf 139104933028083)) (lf 3309933))) (node (node (node (lf 1006739467) (lf 981891932425502760) (lf 1006739467) (lf 1006739467)) (node (lf 133603213598867) (lf 7895981175048344272936) (lf 133603213598867) (lf 133603213598867)) (node (lf 104576584825608357357961242) (lf 1044946171204460618) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067245805) (lf 8560262125584258891826) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10182981046450943836164) (lf 756690501989793808) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 103916399599773) (lf 864785691690139692) (lf 103916399599773) (lf 103916399599773)) (node (lf 7852597349) (lf 8117450172732132589576) (lf 7852597349) (lf 7852597349)) (node (lf 3178765) (lf 9003056064037875679324) (lf 3178765) (lf 3178765))) (node (node (lf 121506572181645) (lf 864776894657298456) (lf 121506572181645) (lf 121506572181645)) (node (lf 1477237858288320520) (lf 9150449853951027707962) (lf 1477237858288320520) (lf 1477237858288320520)) (node (lf 68727060930605) (lf 134150351650836) (lf 68727060930605) (lf 68727060930605)) (lf 3227973)) (node (node (lf 57728185999399) (lf 1135023662652096536) (lf 57728185999399) (lf 57728185999399)) (node (lf 64327403610133) (lf 1062926485121916940) (lf 64327403610133) (lf 64327403610133)) (node (lf 8121147447) (lf 129754318340146) (lf 8121147447) (lf 8121147447)) (lf 3424633))))) (node (node (node (node (node (lf 155655) (lf 3187075) (lf 155655) (lf 155655)) (node (lf 15637749927) (lf 138546787516440) (lf 15637749927) (lf 15637749927)) (node (lf 121510599237843) (lf 846758100181942292) (lf 121510599237843) (lf 121510599237843)) (node (lf 16712130743) (lf 13556596792) (lf 16712130743) (lf 16712130743))) (node (node (lf 9597722763) (lf 954870335063883822) (lf 9597722763) (lf 9597722763)) (node (lf 1466517) (lf 783718699374067752) (lf 1466517) (lf 1466517)) (node (lf 138003407855771) (lf 1062968266563772504) (lf 138003407855771) (lf 138003407855771)) (node (lf 139105067049149) (lf 1098981670956531768) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14295474325) (lf 774711497837576208) (lf 14295474325) (lf 14295474325)) (node (lf 16980123837) (lf 9298023798844391161900) (lf 16980123837) (lf 16980123837)) (node (lf 15906709733) (lf 7748524298456525225992) (lf 15906709733) (lf 15906709733)) (lf 3440913)) (node (node (lf 8117414155484147122316) (lf 774711497837576216) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12175328513094792527882) (lf 1116994970223247418) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15906726061) (lf 1098959680723943444) (lf 15906726061) (lf 15906726061)) (lf 3375433))) (node (node (node (lf 1409359877) (lf 107213658325008) (lf 1409359877) (lf 1409359877)) (node (lf 837765199746654346) (lf 6862963500321660567580) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 121510330671253) (lf 860290894329774122) (lf 121510330671253) (lf 121510330671253)) (node (lf 113643491687329514818043960) (lf 108864805060676) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10537246859) (lf 1135014320964337722) (lf 10537246859) (lf 10537246859)) (node (lf 1107989974220062870) (lf 864783492666884136) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1567320846287667228) (lf 666607515399782408) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 9445872510601273245884) (lf 7305793462074738245692) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 48932092846101) (lf 954857684640038928) (lf 48932092846101) (lf 48932092846101)) (node (lf 35738222010401) (lf 7822239238048180518958) (lf 35738222010401) (lf 35738222010401)) (node (lf 15638257863) (lf 8707908112678497615880) (lf 15638257863) (lf 15638257863)) (lf 3391773)) (node (node (lf 1237135) (lf 963864884028997656) (lf 1237135) (lf 1237135)) (node (lf 1941725) (lf 1116998268758130752) (lf 1941725) (lf 1941725)) (node (lf 1657386792662171752) (lf 8117540251321749930004) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3342675))) (node (node (node (lf 2617319431) (lf 107214597963800) (lf 2617319431) (lf 2617319431)) (node (lf 12684992653) (lf 9297978754052024352796) (lf 12684992653) (lf 12684992653)) (node (lf 135804250415303) (lf 14497079384) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056315) (lf 120959835799626) (lf 2056315) (lf 2056315))) (node (node (lf 10035172900632860393480) (lf 116561319690324) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 94905178124558541550600218) (lf 963862686750916648) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980353181) (lf 108860778528776) (lf 16980353181) (lf 16980353181)) (node (lf 2056431) (lf 8560262135479863541828) (lf 2056431) (lf 2056431))) (node (node (lf 14698127515) (lf 864793387331960848) (lf 14698127515) (lf 14698127515)) (node (lf 1728707) (lf 95665028448302) (lf 1728707) (lf 1728707)) (node (lf 136904835899561) (lf 120955675049996) (lf 136904835899561) (lf 136904835899561)) (lf 3375405)) (node (node (lf 11611218053) (lf 864791188308672536) (lf 11611218053) (lf 11611218053)) (node (lf 102158438002440724053245970) (lf 1135023662652325972) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315699) (lf 129753513033766) (lf 16846315699) (lf 16846315699)) (lf 3318163))) (node (node (node (lf 22541666230281) (lf 963877533110681628) (lf 22541666230281) (lf 22541666230281)) (node (lf 8781505959233624260750) (lf 1116978477548552220) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8120901717) (lf 909834883244310596) (lf 8120901717) (lf 8120901717)) (node (lf 68727732084845) (lf 129757942218856) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14161240211) (lf 95660598820880) (lf 14161240211) (lf 14161240211)) (node (lf 33539064438813) (lf 6863008545114027376684) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925349) (lf 891787497708126216) (lf 1925349) (lf 1925349)) (node (lf 17249018049) (lf 9003056051943247773766) (lf 17249018049) (lf 17249018049))) (node (node (lf 85837127663781805736280084) (lf 1135023662652096528) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 5973270597) (lf 864791191529979958) (lf 5973270597) (lf 5973270597)) (node (lf 15906726059) (lf 97866467393556) (lf 15906726059) (lf 15906726059)) (lf 3440955)) (node (node (lf 127004935774343) (lf 1116998268757737496) (lf 127004935774343) (lf 127004935774343)) (node (lf 51132995625029) (lf 12818939916) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104933028069) (lf 8560172049193664806954) (lf 139104933028069) (lf 139104933028069)) (lf 3457393)))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 6715371533333206204444) (lf 1400875) (lf 1400875)) (node (lf 121510330785989) (lf 945837291984273428) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577781943) (lf 15570108472) (lf 16577781943) (lf 16577781943))) (node (node (lf 11476787339) (lf 107214598160438) (lf 11476787339) (lf 11476787339)) (node (lf 2007229) (lf 7084369471799921393704) (lf 2007229) (lf 2007229)) (node (lf 1126020867820241050) (lf 1098999263142838335) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 141304224653533) (lf 990899676335603768) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 3691192343) (lf 864783491727163408) (lf 3691192343) (lf 3691192343)) (node (lf 16980091037) (lf 7896161321232462676012) (lf 16980091037) (lf 16980091037)) (node (lf 16443613413) (lf 8707754990291166740488) (lf 16443613413) (lf 16443613413)) (lf 3178773)) (node (node (lf 221207) (lf 92364211552280) (lf 221207) (lf 221207)) (node (lf 14698504331) (lf 981890277923471424) (lf 14698504331) (lf 14698504331)) (node (lf 1135037413930598572) (lf 7748515297854340235284) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3162443))) (node (node (node (lf 4630683653) (lf 107214866432016) (lf 4630683653) (lf 4630683653)) (node (lf 1053944579064422538) (lf 7895981168451274506268) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 9003002018649834406036) (lf 1044940128319766570) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905775554777) (lf 120959433146436) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 11611119757) (lf 963877535526600768) (lf 11611119757) (lf 11611119757)) (node (lf 66524816023607) (lf 864783494948585512) (lf 66524816023607) (lf 66524816023607)) (node (lf 14832853149) (lf 8117233999950018412552) (lf 14832853149) (lf 14832853149)) (node (lf 1056863) (lf 9002956967253887303740) (lf 1056863) (lf 1056863))) (node (node (lf 84628054144109948558278664) (lf 1135001672419213328) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 11806492703664705568800) (lf 7822257252446690033710) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577781959) (lf 7969660049559096819724) (lf 16577781959) (lf 16577781959)) (lf 3522845)) (node (node (lf 2214830097) (lf 1135001672419213336) (lf 2214830097) (lf 2214830097)) (node (lf 15906414733) (lf 116555749425230) (lf 15906414733) (lf 15906414733)) (node (lf 1990771) (lf 9003001981259928535060) (lf 1990771) (lf 1990771)) (lf 3473751))) (node (node (node (lf 10134560903) (lf 116561319460888) (lf 10134560903) (lf 10134560903)) (node (lf 1433647) (lf 9150422815860589019164) (lf 1433647) (lf 1433647)) (node (lf 135804116066455) (lf 15570821224) (lf 135804116066455) (lf 135804116066455)) (node (lf 8255135803) (lf 118761349382226) (lf 8255135803) (lf 8255135803))) (node (node (lf 1224996691971768328) (lf 117660831318102) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 138001394393259) (lf 1116985074618597416) (lf 138001394393259) (lf 138001394393259)) (node (lf 1810649) (lf 120955406614536) (lf 1810649) (lf 1810649)) (node (lf 1958079) (lf 9003002007648207601732) (lf 1958079) (lf 1958079))) (node (node (lf 14698111115) (lf 963875879145439248) (lf 14698111115) (lf 14698111115)) (node (lf 14295801989) (lf 954858786031042606) (lf 14295801989) (lf 14295801989)) (node (lf 1117020816129425576) (lf 972854491232010252) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3457327)) (node (node (lf 1417349) (lf 100063074762776) (lf 1417349) (lf 1417349)) (node (lf 133604958691475) (lf 630578720997998600) (lf 133604958691475) (lf 133604958691475)) (node (lf 68727597867093) (lf 97867943788586) (lf 68727597867093) (lf 68727597867093)) (lf 3228003))) (node (node (node (lf 79790579942186610048679940) (lf 878304193193394216) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11289920813158002606098) (lf 963856089681149980) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 14564384981) (lf 1044942872669577284) (lf 14564384981) (lf 14564384981)) (node (lf 68727329366077) (lf 8560172053591711318066) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 46730922074131) (lf 5234688016) (lf 46730922074131) (lf 46730922074131)) (node (lf 68723839311917) (lf 9150404810258172526636) (lf 68723839311917) (lf 68723839311917)) (node (lf 1990887) (lf 7305757404690416893960) (lf 1990887) (lf 1990887)) (node (lf 3195139) (lf 9002984000946279481426) (lf 3195139) (lf 3195139))) (node (node (lf 121506572230805) (lf 138546787516432) (lf 121506572230805) (lf 121506572230805)) (node (lf 5973270537) (lf 954863184077553718) (lf 5973270537) (lf 5973270537)) (node (lf 16846250155) (lf 108861583835156) (lf 16846250155) (lf 16846250155)) (lf 3408193)) (node (node (lf 819750800968704134) (lf 119852807864344) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 46734814781461) (lf 882782499154460684) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712114405) (lf 107764085456946) (lf 16712114405) (lf 16712114405)) (lf 3178869)))) (node (node (node (node (lf 1138823) (lf 3408255) (lf 1138823) (lf 1138823)) (node (lf 102816082665643) (lf 7822176177757792567324) (lf 102816082665643) (lf 102816082665643)) (node (lf 134704470319253) (lf 1062930883168428052) (lf 134704470319253) (lf 134704470319253)) (node (lf 66528440393785) (lf 108864268189756) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 13624500363) (lf 107214598438966) (lf 13624500363) (lf 13624500363)) (node (lf 1499191) (lf 9150404808059149271080) (lf 1499191) (lf 1499191)) (node (lf 68725718605909) (lf 76974940848136) (lf 68725718605909) (lf 68725718605909)) (node (lf 139104664527037) (lf 1062960569982206008) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14429642899) (lf 981877083783626768) (lf 14429642899) (lf 14429642899)) (node (lf 516155) (lf 963864885774172204) (lf 516155) (lf 516155)) (node (lf 2007269) (lf 8560235080896750436360) (lf 2007269) (lf 2007269)) (lf 3293461)) (node (node (lf 86441664369572614215221262) (lf 1116985074618007576) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1941707) (lf 7896161332227578953792) (lf 1941707) (lf 1941707)) (node (lf 7584210991) (lf 9002893894868871446548) (lf 7584210991) (lf 7584210991)) (lf 3359055))) (node (node (node (lf 13221568645) (lf 117660831105040) (lf 13221568645) (lf 13221568645)) (node (lf 59926403964941) (lf 6862972507520915324956) (lf 59926403964941) (lf 59926403964941)) (node (lf 1761367) (lf 12819333180) (lf 1761367) (lf 1761367)) (node (lf 136905641238745) (lf 111063962566726) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1140973575) (lf 117660831105102) (lf 1140973575) (lf 1140973575)) (node (lf 35737953443865) (lf 963862685006020648) (lf 35737953443865) (lf 35737953443865)) (node (lf 1810645) (lf 93467615510536) (lf 1810645) (lf 1810645)) (node (lf 974959) (lf 8117459212916736180292) (lf 974959) (lf 974959))) (node (node (lf 84628054252200188107194376) (lf 95665028186128) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1597507) (lf 9297996778346138517550) (lf 1597507) (lf 1597507)) (node (lf 1908841) (lf 97865930522636) (lf 1908841) (lf 1908841)) (lf 3490079)) (node (node (lf 4362346513) (lf 95662746484760) (lf 4362346513) (lf 4362346513)) (node (lf 61028197523471) (lf 1117010363385823310) (lf 61028197523471) (lf 61028197523471)) (node (lf 7986896947) (lf 97867675353126) (lf 7986896947) (lf 7986896947)) (lf 3473755))) (node (node (node (lf 13355835527) (lf 13087146008) (lf 13355835527) (lf 13355835527)) (node (lf 11142328850567594819598) (lf 7896071240443822080028) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1108004270018969750) (lf 16375513183) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16980598971) (lf 134154512400466) (lf 16980598971) (lf 16980598971))) (node (node (lf 5570453523) (lf 1117012567442522202) (lf 5570453523) (lf 5570453523)) (node (lf 9224227824150620029098) (lf 6862972516317008347180) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 140752254075040) (lf 801715504221143048) (lf 140752254075040) (lf 140752254075040)) (node (lf 8658067569) (lf 7969939304621831503942) (lf 8658067569) (lf 8658067569))) (node (node (lf 15944730714125) (lf 1135012667535654928) (lf 15944730714125) (lf 15944730714125)) (node (lf 5839052807) (lf 1135002771931398190) (lf 5839052807) (lf 5839052807)) (node (lf 7449976939) (lf 7305793435686459179020) (lf 7449976939) (lf 7449976939)) (lf 3227955)) (node (node (lf 56628540137479) (lf 954865381221548056) (lf 56628540137479) (lf 56628540137479)) (node (lf 8043744303020015894674) (lf 12818907144) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13724918087124272316500) (lf 115460130095146) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3178861))) (node (node (node (lf 11275411590) (lf 107213658636328) (lf 11275411590) (lf 11275411590)) (node (lf 16308953267) (lf 6715389554328785485864) (lf 16308953267) (lf 16308953267)) (node (lf 136354006221012) (lf 945866978798223434) (lf 136354006221012) (lf 136354006221012)) (node (lf 114852675792889672658419772) (lf 8117513246216660074546) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 83418980732527781374738436) (lf 7516389392) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12685107373) (lf 837764096207568940) (lf 12685107373) (lf 12685107373)) (node (lf 1990851) (lf 7305793433487435923464) (lf 1990851) (lf 1990851)) (node (lf 3318163) (lf 9003002018643323879512) (lf 3318163) (lf 3318163))) (node (node (lf 121506840682645) (lf 783712100156669976) (lf 121506840682645) (lf 121506840682645)) (node (lf 7046995977) (lf 9298276005921082507318) (lf 7046995977) (lf 7046995977)) (node (lf 68727060930667) (lf 120956211920916) (lf 68727060930667) (lf 68727060930667)) (lf 3522881)) (node (node (lf 1035927981531652230) (lf 963886874261880856) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 51133264076821) (lf 972854491702034444) (lf 51133264076821) (lf 51133264076821)) (node (lf 9298276040563618513108) (lf 118759201898546) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 3252619)))) (node (node (node (node (lf 1597579) (lf 4496490512) (lf 1597579) (lf 1597579)) (node (lf 129204227498123) (lf 9150341751067296202780) (lf 129204227498123) (lf 129204227498123)) (node (lf 134704738771141) (lf 1062940778773078054) (lf 134704738771141) (lf 134704738771141)) (node (lf 66528305946681) (lf 120958896275516) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 24740957921293) (lf 954870335869190202) (lf 24740957921293) (lf 24740957921293)) (node (lf 135801968418983) (lf 7896044225443127574568) (lf 135801968418983) (lf 135801968418983)) (node (lf 1567320846287716436) (lf 7305541231908302716936) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 9445872513900345131196) (lf 1062970465587003448) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 963870385950048390) (lf 783720896249823248) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564859) (lf 1135001672419770412) (lf 1564859) (lf 1564859)) (node (lf 7047274535) (lf 8707836055084459556872) (lf 7047274535) (lf 7047274535)) (lf 3473689)) (node (node (lf 1564833) (lf 837764092583575576) (lf 1564833) (lf 1564833)) (node (lf 14832722061) (lf 963875880890449984) (lf 14832722061) (lf 14832722061)) (node (lf 131407344877742) (lf 8560181044298291658772) (lf 131407344877742) (lf 131407344877742)) (lf 3539279))) (node (node (node (lf 1220741) (lf 138551552344080) (lf 1220741) (lf 1220741)) (node (lf 11611234445) (lf 6863008536317934354460) (lf 11611234445) (lf 11611234445)) (node (lf 103367511432038389123694614) (lf 13289119814) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1153058410315284696) (lf 127556637229126) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 11745222795) (lf 136352529055822) (lf 11745222795) (lf 11745222795)) (node (lf 11511308769138242404392) (lf 1134999473396236328) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1810589) (lf 97865662087176) (lf 1810589) (lf 1810589)) (node (lf 2105591) (lf 7969939303522319876164) (lf 2105591) (lf 2105591))) (node (node (lf 6107389979) (lf 864791188308672528) (lf 6107389979) (lf 6107389979)) (node (lf 680003) (lf 864786793483468846) (lf 680003) (lf 680003)) (node (lf 7584161833) (lf 108861046964236) (lf 7584161833) (lf 7584161833)) (lf 3260711)) (node (node (lf 319523) (lf 95665028186136) (lf 319523) (lf 319523)) (node (lf 1728595) (lf 1135043453861691470) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 115459861659686) (lf 16443662547) (lf 16443662547)) (lf 3244381))) (node (node (node (lf 7305658333200028598407) (lf 878301993364799516) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 855780147877691534) (lf 954848888547295260) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 48934106603545) (lf 909830485197799484) (lf 48934106603545) (lf 48934106603545)) (node (lf 16846250171) (lf 134154915053656) (lf 16846250171) (lf 16846250171))) (node (node (lf 14161191059) (lf 1135043458626453624) (lf 14161191059) (lf 14161191059)) (node (lf 1548349) (lf 7895990184446622285868) (lf 1548349) (lf 1548349)) (node (lf 942183) (lf 8117369107938839773192) (lf 942183) (lf 942183)) (node (lf 8657969217) (lf 9002983994349209714758) (lf 8657969217) (lf 8657969217))) (node (node (lf 51129237020685) (lf 963886874261880848) (lf 51129237020685) (lf 51129237020685)) (node (lf 117661100425350) (lf 9150422830154240180278) (lf 117661100425350) (lf 117661100425350)) (node (lf 7181262891) (lf 91269397528596) (lf 7181262891) (lf 7181262891)) (lf 3424567)) (node (node (lf 96218610196615) (lf 105558351282200) (lf 96218610196615) (lf 96218610196615)) (node (lf 1744981) (lf 1062924286098661384) (lf 1744981) (lf 1744981)) (node (lf 136905641320661) (lf 129753781469226) (lf 136905641320661) (lf 136905641320661)) (lf 3342701))) (node (node (node (lf 2885787659) (lf 1116999921246863400) (lf 2885787659) (lf 2885787659)) (node (lf 1089973376620322962) (lf 774711502401011752) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 104576584825608357357895706) (lf 1062960569982378058) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067245789) (lf 8560280139982768406578) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10182981046451145187332) (lf 774704900767711248) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 139100906021037) (lf 7822284272944942678060) (lf 139100906021037) (lf 139100906021037)) (node (lf 7047258181) (lf 8560172030501967134728) (lf 7047258181) (lf 7047258181)) (node (lf 3244301) (lf 9003074078436385194076) (lf 3244301) (lf 3244301))) (node (node (lf 6936696433977169445004) (lf 954848888546885656) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1477237858288304136) (lf 9298023806540972556346) (lf 1477237858288304136) (lf 1477237858288304136)) (node (lf 13429788193594314407980) (lf 882786895388934164) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3260741)) (node (node (lf 57727112241161) (lf 117655261069336) (lf 57727112241161) (lf 57727112241161)) (node (lf 64327672045637) (lf 747678908379611156) (lf 64327672045637) (lf 64327672045637)) (node (lf 7986667575) (lf 134152364916786) (lf 7986667575) (lf 7986667575)) (lf 3449251))))) (node (node (node (node (node (lf 155659) (lf 3219847) (lf 155659) (lf 155659)) (node (lf 128104447402121) (lf 1135043453861691416) (lf 128104447402121) (lf 128104447402121)) (node (lf 119311307530437) (lf 882786897200971796) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577880279) (lf 14093533240) (lf 16577880279) (lf 16577880279))) (node (node (lf 10403029131) (lf 981891932828155950) (lf 10403029131) (lf 10403029131)) (node (lf 2007219) (lf 7822203205952626606120) (lf 2007219) (lf 2007219)) (node (lf 138003407790235) (lf 1098997064119550015) (lf 138003407790235) (lf 138003407790235)) (node (lf 141304224719085) (lf 891820483057057848) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14295408773) (lf 783718697226534928) (lf 14295408773) (lf 14295408773)) (node (lf 106115557073053) (lf 954857684640317484) (lf 106115557073053) (lf 106115557073053)) (node (lf 16443580645) (lf 7969885227341442498568) (lf 16443580645) (lf 16443580645)) (lf 3457297)) (node (node (lf 8117414157133615890572) (lf 819747494782369816) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12175328519691862294538) (lf 9298276008120105762874) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16980484325) (lf 7969840197942238478356) (lf 16980484325) (lf 16980484325)) (lf 3424585))) (node (node (node (lf 4630585349) (lf 107213926793232) (lf 4630585349) (lf 4630585349)) (node (lf 1053944579064430763) (lf 7084324429206577840156) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 134704470204565) (lf 882798991828877354) (lf 134704470204565) (lf 134704470204565)) (node (lf 113643749955258445145505848) (lf 111063828348996) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 11610988683) (lf 105558351282211) (lf 11610988683) (lf 11610988683)) (node (lf 9076653868811560468630) (lf 7822284270745919422504) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853205) (lf 7231790284410349322248) (lf 14832853205) (lf 14832853205)) (node (lf 1056891) (lf 8560172059089269456956) (lf 1056891) (lf 1056891))) (node (node (lf 31338296188937) (lf 963864884028997648) (lf 31338296188937) (lf 31338296188937)) (node (lf 11806208975238779568160) (lf 9150404811357684154414) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15638257831) (lf 9003056017858387312648) (lf 15638257831) (lf 15638257831)) (lf 3440925)) (node (node (lf 1564815) (lf 981879282806915096) (lf 1564815) (lf 1564815)) (node (lf 1810573) (lf 1135012667536048192) (lf 1810573) (lf 1810573)) (node (lf 1657395039200723052) (lf 8707836061681529323540) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3359063))) (node (node (node (lf 4764803079) (lf 107214866432024) (lf 4764803079) (lf 4764803079)) (node (lf 15906349229) (lf 7084387479601361141788) (lf 15906349229) (lf 15906349229)) (node (lf 119311441649815) (lf 14765514844) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389615731) (lf 127556905664586) (lf 8389615731) (lf 8389615731))) (node (node (lf 1224988445433233416) (lf 1117009268907638868) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 103916399648939) (lf 9298122875837170237480) (lf 103916399648939) (lf 103916399648939)) (node (lf 778331) (lf 111059801817096) (lf 778331) (lf 778331)) (node (lf 2056383) (lf 8707836088069808390212) (lf 2056383) (lf 2056383))) (node (node (lf 12550627475) (lf 1135009369000722448) (lf 12550627475) (lf 12550627475)) (node (lf 1613893) (lf 1116988373153202222) (lf 1613893) (lf 1613893)) (node (lf 136355080093924) (lf 127552744914956) (lf 136355080093924) (lf 136355080093924)) (lf 3457325)) (node (node (lf 15369347241) (lf 100060793061400) (lf 15369347241) (lf 15369347241)) (node (lf 102158438020455122562727954) (lf 1117010363386036310) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16309182643) (lf 134151559610406) (lf 16309182643) (lf 16309182643)) (lf 3514795))) (node (node (node (lf 1677860873) (lf 981891931620196380) (lf 1677860873) (lf 1677860873)) (node (lf 1466419) (lf 954848890426392604) (lf 1466419) (lf 1466419)) (node (lf 5973385241) (lf 945863680263340100) (lf 5973385241) (lf 5973385241)) (node (lf 68727732019293) (lf 134155988795496) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14161436819) (lf 100059182202896) (lf 14161436819) (lf 14161436819)) (node (lf 68723570860077) (lf 7084369473998944649260) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990885) (lf 972852292208754696) (lf 1990885) (lf 1990885)) (node (lf 2105537) (lf 9002983996548232970314) (lf 2105537) (lf 2105537))) (node (node (lf 85837127663781805736280076) (lf 1117010363385823248) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 7047012421) (lf 9150449851752004452406) (lf 7047012421) (lf 7047012421)) (node (lf 16040943819) (lf 9932570644) (lf 16040943819) (lf 16040943819)) (lf 3506491)) (node (node (lf 100617059360903) (lf 1135012667535654936) (lf 100617059360903) (lf 100617059360903)) (node (lf 64327672045651) (lf 9396019212) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104933028053) (lf 8560181056392919564330) (lf 139104933028053) (lf 139104933028053)) (lf 3482023)))) (node (node (node (node (lf 1138821) (lf 3539325) (lf 1138821) (lf 1138821)) (node (lf 32438747504683) (lf 6862945485923151052828) (lf 32438747504683) (lf 32438747504683)) (node (lf 121510330785941) (lf 972858889748545556) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577650871) (lf 15838576696) (lf 16577650871) (lf 16577650871))) (node (node (lf 13624270987) (lf 954870335600754742) (lf 13624270987) (lf 13624270987)) (node (lf 16443220117) (lf 819747496393097256) (lf 16443220117) (lf 16443220117)) (node (lf 1126020867820175514) (lf 1062977062656868447) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 141304224653501) (lf 1044942872669356088) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 5838675991) (lf 92364211552272) (lf 5838675991) (lf 5838675991)) (node (lf 139100905906333) (lf 954857686519414828) (lf 139100905906333) (lf 139100905906333)) (node (lf 15906676933) (lf 9002902895471056437256) (lf 15906676933) (lf 15906676933)) (lf 3195157)) (node (node (lf 221199) (lf 954855485616750616) (lf 221199) (lf 221199)) (node (lf 1053962173196812426) (lf 105560633098304) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1957999) (lf 7969876226739257507860) (lf 1957999) (lf 1957999)) (lf 3244363))) (node (node (node (lf 9463472261) (lf 107215269134352) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 774704905331245084) (lf 1417261) (lf 1417261)) (node (lf 9002984002601856041108) (lf 1062942977796333610) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136905775456473) (lf 127556503011396) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 774704907278172292) (lf 107215269527616) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 31339772715033) (lf 9150449844055423057960) (lf 31339772715033) (lf 31339772715033)) (node (lf 139103053766869) (lf 8559955857719852957704) (lf 139103053766869) (lf 139103053766869)) (node (lf 1007735) (lf 8707836083671761879100) (lf 1007735) (lf 1007735))) (node (node (lf 84628054252200188107210772) (lf 837765192095219728) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 106115624304800) (lf 7896044228741662457902) (lf 106115624304800) (lf 106115624304800)) (node (lf 16577781927) (lf 91268860657676) (lf 16577781927) (lf 16577781927)) (lf 3359007)) (node (node (lf 4362346525) (lf 819750793317302296) (lf 4362346525) (lf 4362346525)) (node (lf 15906611341) (lf 1117009263874179150) (lf 15906611341) (lf 15906611341)) (node (lf 8255348851) (lf 9003056024455457079316) (lf 8255348851) (lf 8255348851)) (lf 3490135))) (node (node (node (lf 11208302727) (lf 117660831105048) (lf 11208302727) (lf 11208302727)) (node (lf 25841409253391) (lf 9297996768450533867548) (lf 25841409253391) (lf 25841409253391)) (node (lf 1108004270019068102) (lf 15839256684) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16980599027) (lf 120960372670546) (lf 16980599027) (lf 16980599027))) (node (node (lf 1204243) (lf 1117010368419266646) (lf 1204243) (lf 1204243)) (node (lf 102816351084699) (lf 1134999473396514856) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810593) (lf 127552476479496) (lf 1810593) (lf 1810593)) (node (lf 1153058960071049406) (lf 8707908145663846449220) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 14698373275) (lf 981890277923356688) (lf 14698373275) (lf 14698373275)) (node (lf 1026937276495052932) (lf 9150539919346505515054) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 136355080093864) (lf 1062926485121597452) (lf 136355080093864) (lf 136355080093864)) (lf 3506479)) (node (node (lf 1876141) (lf 1116992771199516696) (lf 1876141) (lf 1876141)) (node (lf 133605092909203) (lf 666607518017028104) (lf 133605092909203) (lf 133605092909203)) (node (lf 112434676557187077582389332) (lf 11408965674) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3260771))) (node (node (node (lf 92368171745412) (lf 878307491728326696) (lf 92368171745412) (lf 92368171745412)) (node (lf 11289920815357025861650) (lf 1116978477548830748) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 136903762043093) (lf 1062957271447494724) (lf 136903762043093) (lf 136903762043093)) (node (lf 68727329235005) (lf 8117459203021131530290) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 46731190542357) (lf 116553869885456) (lf 46731190542357) (lf 46731190542357)) (node (lf 68723839311901) (lf 9297978762848117375020) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892547) (lf 7969840191345168711688) (lf 1892547) (lf 1892547)) (node (lf 3227907) (lf 8560280157574954451026) (lf 3227907) (lf 3227907))) (node (node (lf 103914386186381) (lf 1135043453861691408) (lf 103914386186381) (lf 103914386186381)) (node (lf 7047012361) (lf 9150539923744552026166) (lf 7047012361) (lf 7047012361)) (node (lf 15772246187) (lf 111060607123476) (lf 15772246187) (lf 15772246187)) (lf 3440961)) (node (node (lf 1035927981531660455) (lf 7516831768) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 64327135158293) (lf 891789698409218060) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712114389) (lf 108863597101106) (lf 16712114389) (lf 16712114389)) (lf 3277173)))) (node (node (node (node (lf 1204359) (lf 3441023) (lf 1204359) (lf 1204359)) (node (lf 96218878664843) (lf 7895963154052764991516) (lf 96218878664843) (lf 96218878664843)) (node (lf 121510599237829) (lf 12819152934) (lf 121510599237829) (lf 121510599237829)) (node (lf 70926621122617) (lf 111063291478076) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 7453250302387237781643) (lf 1116999922186387510) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339772796967) (lf 9297978760649094119464) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398294557) (lf 630578718380752904) (lf 51133398294557) (lf 51133398294557)) (node (lf 139104664395965) (lf 1098993765584617528) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12282159239) (lf 92366493253648) (lf 12282159239) (lf 12282159239)) (node (lf 516151) (lf 9150548925446248644652) (lf 516151) (lf 516151)) (node (lf 1876165) (lf 9002956938666584981512) (lf 1876165) (lf 1876165)) (lf 3326229)) (node (node (lf 1319067) (lf 1134999473395925016) (lf 1319067) (lf 1319067)) (node (lf 1663117) (lf 954868681635692608) (lf 1663117) (lf 1663117)) (node (lf 7449731119) (lf 7748524305053594992660) (lf 7449731119) (lf 7449731119)) (lf 3440975))) (node (node (node (lf 10000375941) (lf 119859854393360) (lf 10000375941) (lf 10000375941)) (node (lf 59927477723149) (lf 7084333436405832597532) (lf 59927477723149) (lf 59927477723149)) (node (lf 103366625961301253300994070) (lf 13154902084) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 141303956185305) (lf 115462009143366) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 3154255887) (lf 119859854393422) (lf 3154255887) (lf 3154255887)) (node (lf 66524816023593) (lf 981877083783938088) (lf 66524816023593) (lf 66524816023593)) (node (lf 16980353237) (lf 7231889363602151653384) (lf 16980353237) (lf 16980353237)) (node (lf 909407) (lf 8560181070686570725444) (lf 909407) (lf 909407))) (node (node (lf 1269787) (lf 1116988373152940048) (lf 1269787) (lf 1269787)) (node (lf 565315) (lf 864786791201767470) (lf 565315) (lf 565315)) (node (lf 7584161893) (lf 9395699724) (lf 7584161893) (lf 7584161893)) (lf 3522847)) (node (node (lf 12953329821) (lf 954858784151683096) (lf 12953329821) (lf 12953329821)) (node (lf 12322920488879339946054) (lf 1135024762163740750) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7718199347) (lf 11140530214) (lf 7718199347) (lf 7718199347)) (lf 3490139))) (node (node (node (lf 11208417415) (lf 136352529055768) (lf 11208417415) (lf 11208417415)) (node (lf 96218744414351) (lf 864776897878818844) (lf 96218744414351) (lf 96218744414351)) (node (lf 1108003719927611542) (lf 990889780932476978) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16846315739) (lf 120960775323736) (lf 16846315739) (lf 16846315739))) (node (node (lf 10134659219) (lf 1135026965952036954) (lf 10134659219) (lf 10134659219)) (node (lf 9224227824150620029082) (lf 7084333445201925619756) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 843877) (lf 7305712368694143107080) (lf 843877) (lf 843877)) (node (lf 8658067521) (lf 8117513257211776352326) (lf 8658067521) (lf 8658067521))) (node (node (lf 33537051025421) (lf 116553870327824) (lf 33537051025421) (lf 33537051025421)) (node (lf 98531217821735768159698950) (lf 9298276001523035996206) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8255283307) (lf 8560172032700990390284) (lf 8255283307) (lf 8255283307)) (lf 3309875)) (node (node (lf 88859811084653856798556166) (lf 102262098051096) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8929188018558074372242) (lf 882780300131205128) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13724936101522781798484) (lf 118758665027626) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 3244397))) (node (node (node (lf 11275411588) (lf 954870334661230632) (lf 11275411588) (lf 11275411588)) (node (lf 12550824083) (lf 7084324435803647606824) (lf 12550824083) (lf 12550824083)) (node (lf 1794139) (lf 972888576562495562) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658288700) (lf 8560235103986494619698) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10182981046451145187346) (lf 136347495104528) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 12685107357) (lf 9150422824656682041388) (lf 12685107357) (lf 12685107357)) (node (lf 1089999768121016514) (lf 7748515291257270468616) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3178761) (lf 9003056061838852423768) (lf 3178761) (lf 3178761))) (node (node (lf 103914654638221) (lf 819740897712504856) (lf 103914654638221) (lf 103914654638221)) (node (lf 7047159817) (lf 7822284280641524072506) (lf 7047159817) (lf 7047159817)) (node (lf 68727060930661) (lf 127553281785876) (lf 68727060930661) (lf 68727060930661)) (lf 3547567)) (node (node (lf 1384489) (lf 116555749425176) (lf 1384489) (lf 1384489)) (node (lf 64327403610181) (lf 990868890211549196) (lf 64327403610181) (lf 64327403610181)) (node (lf 2023543) (lf 120958225186866) (lf 2023543) (lf 2023543)) (lf 3375481)))) (node (node (node (node (lf 1597587) (lf 13086425104) (lf 1597587) (lf 1597587)) (node (lf 102816082649227) (lf 9297915703657241051164) (lf 102816082649227) (lf 102816082649227)) (node (lf 119311307415701) (lf 12819185706) (lf 119311307415701) (lf 119311307415701)) (node (lf 66527500640313) (lf 127555966140476) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 9887652990688889487364) (lf 963877535123947578) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 855784546461073558) (lf 837761897184313384) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1567303803656110108) (lf 7969624018563054534664) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 9445872513900345000124) (lf 1098999263142838328) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 13745439023113) (lf 819749693805658128) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564855) (lf 9298276000423524368428) (lf 1564855) (lf 1564855)) (node (lf 6912794663) (lf 9002983960264349253640) (lf 6912794663) (lf 6912794663)) (lf 3490073)) (node (node (lf 1269911) (lf 864785690750451736) (lf 1269911) (lf 1269911)) (node (lf 1810629) (lf 9150548936441364922432) (lf 1810629) (lf 1810629)) (node (lf 62129856946281) (lf 7969939277134040809492) (lf 62129856946281) (lf 62129856946281)) (lf 3162451))) (node (node (node (lf 13221666949) (lf 107212852920344) (lf 13221666949) (lf 13221666949)) (node (lf 15906218155) (lf 7084369465202851627036) (lf 15906218155) (lf 15906218155)) (node (lf 119311441748167) (lf 13557555274) (lf 119311441748167) (lf 119311441748167)) (node (lf 1121531563521933528) (lf 129755660517446) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 11745222791) (lf 138551552344142) (lf 11745222791) (lf 11745222791)) (node (lf 1531963) (lf 954855487496159272) (lf 1531963) (lf 1531963)) (node (lf 16980353181) (lf 9127264264) (lf 16980353181) (lf 16980353181)) (node (lf 2105583) (lf 8117513256112264724548) (lf 2105583) (lf 2105583))) (node (node (lf 10537361555) (lf 954863182198259728) (lf 10537361555) (lf 10537361555)) (node (lf 1614019) (lf 9150449847353957941294) (lf 1614019) (lf 1614019)) (node (lf 8121032745) (lf 111060070252556) (lf 8121032745) (lf 8121032745)) (lf 3522857)) (node (node (lf 352291) (lf 1116988373152940056) (lf 352291) (lf 352291)) (node (lf 50033618231379) (lf 963886876006727764) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880275) (lf 118758396592166) (lf 16577880275) (lf 16577880275)) (lf 3277149))) (node (node (node (lf 1122313) (lf 878304192388087836) (lf 1122313) (lf 1122313)) (node (lf 1071961176664260774) (lf 963856087936253980) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8120901719) (lf 972880879981101116) (lf 8120901719) (lf 8120901719)) (node (lf 16846119099) (lf 127558113624156) (lf 16846119099) (lf 16846119099))) (node (node (lf 12013723795) (lf 85763786211344) (lf 12013723795) (lf 12013723795)) (node (lf 35738222026797) (lf 783720900679024684) (lf 35738222026797) (lf 35738222026797)) (node (lf 942187) (lf 8560090965708674318344) (lf 942187) (lf 942187)) (node (lf 17249050873) (lf 8560280150977884684358) (lf 17249050873) (lf 17249050873))) (node (node (lf 51131384569877) (lf 981901273039798288) (lf 51131384569877) (lf 51131384569877)) (node (lf 126457193447558) (lf 9297996782744185028662) (lf 126457193447558) (lf 126457193447558)) (node (lf 16040960235) (lf 93468420816916) (lf 16040960235) (lf 16040960235)) (lf 3277113)) (node (node (lf 127005338443943) (lf 954868679756480536) (lf 127005338443943) (lf 127005338443943)) (node (lf 51133264076883) (lf 666609717040283660) (lf 51133264076883) (lf 51133264076883)) (node (lf 16712114419) (lf 134151828045866) (lf 16712114419) (lf 16712114419)) (lf 3285391))) (node (node (node (lf 5033271307) (lf 878301994572759086) (lf 5033271307) (lf 5033271307)) (node (lf 1548467) (lf 9150359772062875484200) (lf 1548467) (lf 1548467)) (node (lf 138003542139091) (lf 990907373118521426) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067245757) (lf 8707908135768241799218) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10537312403) (lf 864776894657298448) (lf 10537312403) (lf 10537312403)) (node (lf 139100906021021) (lf 7896071249239915102252) (lf 139100906021021) (lf 139100906021021)) (node (lf 7852630117) (lf 8707745983091911983112) (lf 7852630117) (lf 7852630117)) (lf 3260685)) (node (node (lf 8117288054694580748428) (lf 85769423388696) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1663051) (lf 8043735281518988918842) (lf 1663051) (lf 1663051)) (node (lf 13429788191944845590572) (lf 945837291111645204) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3293509)) (node (node (lf 57728185999369) (lf 1117010363385823256) (lf 57728185999369) (lf 57728185999369)) (node (lf 51132995510293) (lf 860280997248581652) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130803) (lf 12616958008) (lf 16712130803) (lf 16712130803)) (lf 3473785))))))
set_option maxRecDepth 524288 in
private def p25590 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1caa3cdc7c70f351da63e387b68e131f1c384471f8f8e1c7a380c7690e011d663b4875880171f1400547c18f8a1f023f2c7e70fc91e663f387988f131f9c3c4474d8fce1d323a3c7e70e8d1eae3fe87aa8f0f1ff43c347ef901a202a3d9c80d0f651d8e40687628f9b204c3e646f390261bca3d8c8130f611e9e40987a68f2b204c3ca476190261d823adc8130eb51f7e3ef87ee8f7f1f7c3df475f8fbe1d7a3dec7f50f791e3e3fa878e8dfb1fd437e4737900a1cda374c8050dd11e7e402879e8d73205435c47d190321ae23e7c8170d711f3640886b889c31f3c27047cb8f9a13823e4c7cb09c11cde3e484e08e6b1f4427041958e6a0652399c73303291cc639b81948e5f1cc40ca46f38e5e0652005c6f300151bbe377800a8ddb1bb400546e98dd2002a161c31505850b1618a82c488f7131c23d4439899210e221ec4c9087910de26484368877132421d43b789960eda1ddc4cb07750e0e19d8382870f0cec1c3438186760e021e3c33d078d3c061fc8f009f5f0c747d7434f867e0d3a7d4c2031f510cce0dd83329f2b0c747ca4fa3868a3e8a7c1c55d1f053dae2e38f6a9e7f0cdc79f41878372061a7a9c0511ea53a2e18a8e8a9f8f142478b4f25863a3c9212fc32104bd09961908264871f0d0c1c742a1863e0a82152c31f05490a9e18f82a687a70d141e942db863a0b6a16ac31d05a90b4e18e82d287b70d141ed43d5868a0f521b0c34106c10a7e18f829e85470c7c151435f86820d7a1adc34106b50d761a0835c87b30d141ec432f86360cba1b1c34106c53eae2888faa9e870c7c7a1471b8ffa1c6a3d7c7c70f5d1d763fe875c9f8b383c3368e109f87019465f4fc18efe1fc27dfc7150fe114be29785270c750d8e02d853106c53ef632a864f04f93eee05f80bd00413af6277801903e1367e6ba8e1d02b635121f1cd9f07c60fec1fb8d8c9b3f367c1f783eb1b1d367e6cf84031d793ee632984b30d3d0f5e1a283d69f6f06bc1708fb5827205927d9c3ef1d7d1cb63bb872c9f6304f432683bf08f53ebe32a82d4869f00d41a747fb8ffa1fea437c86f1f5e262c15689869f5f0ae41598a8c90df0aec15882b7138921067d78841057221ba7d7c2bb056e21227d3c5270a913df628b8f7c9de336b476683ed1de13e9635e86c30d350f5e2e383d69d5b3e9c7d24ea995ee296452682df146136266c48ead07da3aa27d6ce331af60fb472a43d781ce0f5a7ccc9e513b20b7c4d5487d90fa22c415a885695ef3e6458182e115ed3eae01c824903a10b5e18e82d69f5300cc027806e9f4f3e9c15a82ab15293e9e55782af16cd3e964e78995055227927d1c0dd07b13e86009801900dd3e7e7ce804f03e53e76297852b0d9d3e6e10a82d484db07041364f9985ca0bac5bd4f97868a03741eb4f958caa0b5a7c9c34507ad3c861a0852506bd07be29381ee8e933c843a44f91816e095216cc31d05b13e3e0a181829f1b15bc04a822a84c70c841314f8b863606dc1974edb9a6634e41198d489d8b097c6a6c59b0b3213da696cd2d1d8a0dbc7594d2d86ea0da476d4d2b9a5a04a40918d2a9a5b35340908d2c86671b9c1994f899ace32fc0918e089f0f1b0c35d86409f0b00ac7c04f83837e020c1094f818a020d223bfc7c50efd1c563e287149eff0aec2ea4807866e057479f88070f021c5e3b487169efb01040e84d239a26348c1f58cfa8cc313ac27686609ef703ac1494f0b8a623c2a7bcc5050a4e3d827bbc6e71eeb06ec1984f738b2a0c6405b82529ee31b5c1944f1d89fe3c727b7c5b307f6034407c826d0ea21c327b6cf610dbe1b3a3a8c8050ea13dae07383da85330c5c14c4f698a1607427b3c03903a13d9640987488e4b20343924f638b523c843ca4f618ca2193c27b4f5f8ace16727aec31b0dca0cca7adc31b06653d662ca85a89ea300dc06b80209d17193409e82c2830f12e426a4185830a065c0c34ce789c23d442bf48078806034407d46f9900e1be2321ce8b19cd18fe32186bd0c7d3d5e3d388130e313a2e1ba8e8a9eab19ac2bf4f5389d2138c1af4f518faa20143e44f4f8cd610042eb4f4d806601c27a5c0af02d205c40d44f49859606a27a3c57f0ef61f5e3fa87d682ef05dc0574f458cda175a378c6f10fde175a7a1c60f02360a8a3c6c78d100a1de27a0c015001e01c279fc503005a100c1a44f3d87de034c07d4f3b8c1e046c2294f39867a16c406983c68e271f7c3894f378f1a201437d4f358c5618c43674f33821e17e40998f318c4e3cbe38f87c710013cb60cd819904c61b241524f2b8ca6123203bc089015d01d603b800d00e93ca62a385818c5e18dc367457d8b0213642be4f278ab215fa792c65d05a9035e06c80d703511a963a888050fd9098619082608d471a8c35d86a49e471ae42d488111e43204c3f04f1f8fda1e0e402878c8dd71bac3c14741900a1d0278ec66d0afd1e8e37887a29e3715fc78cc78d100a1f523c9c6d50b511cee403873a84bb0c8412e46f58dea1e4a78bc41f1e291ce640287389e2b0cfc1a74f138eaa1d0e3fa87428e0f1f9c3834f11822a04640104f0f822e044c010433186360cc2786c0b701953c2e02d81f286570c4c1954f098332067c0c14f0789f6186c2e74f05833606840c14d0786ce0dd41b88d069e071b0435d814305ad3c061f083f11b413bfe11b82331a65) (q (ReplayFast.packedGroup 6 0x313460b87ad21d230f41b78bd4a20b013c84151038fea30ca0f7cc17063e0c8410281eea20316f47c950ff8a0e107478a50fd885a3c5248fc2ab123d43ee31a8546a1f3184c2ea50f785660ae457350e5844e439411250f5847e43423d6c20303d91e663cc87ac9e5f3cbc09750f38fbe1752878c5bd01ba10547c950ef811208b2876c56f012a08b2591c4fb164543ae47382ad11d52c8e2d98b22a1d30c7c19090e78a62016c0fa50e589d600540fa50e3887e01441b050e180fe0282591c61907f617524d9cb23056626ca86fc5bd0be9437618e831f21b7039c2e3827ca1b343645b44fc7807e3f1a86cc2b313cd2d965d282b316c9435e18e83210636274c4d9820f133d431e18e8321218d435602085171e29434e5818ae70566267a576cb0305562bb2868c31d0642407a7bfc2ad0556433a3abc5b301a2434413687570ea21c543f68f7f01f1434615782b1219f03e47df85d4a19b40f405050cb80fa0282829c03f20a543262848f14a18f022411250c5887e3e5a861c43f218314941b043c58b6e03541e250bf8a2610741a750538a26414a85ec03f1e2942ee289834ea17316cc2ea50b78b7a3e8a0f6c31f0642013c0f650b5862a192c3e64ffb8dba06d47fd45c5879e115a2e0c5c50b8141a60108fbb20d142ce2fc845f0c4142c6374870d01f140de05d9036a15f053c32f848ca15b1b8c31e50ab897242a637190a0a14f3f7c19650a58272192c16142fd89761b842c582fd0d41428e30682a6a14306e426a509f8dc612d426a509d9c7a0da4717509b932e15ec4c950999e1e008413982a29ea302247a84073806601ca84bc11b08ad038607280e103514256082817c9f1f060c7c781410455424e66883691c7d424601c80aea11f050c17b817ca11b050c16c504580ce4112838c1db04c91d1e0889070858b0b143a2c7630ed91aae04482538aca08a211cc20f05be08e43a287471eca1dc412986ab06553fd625f81b91f1d15461c6814f1fea0b622a7c54f09c61542845c0bf03ce098a399c733019142261e484529f033e040b15087808a0762842c0670265420e0188070a10302b417d8f8ea0ff046c22a507d817202dc5a3507b87b610c283ccfbb04c541de1a28343091541d63628262a0e7050c0c050718bfa0a621c6c38d029a123a821c5930e061c243ca87e920853c3636a81ad0af602747865015a02a1e5a837c7310f393f267e480caa0cf3d6c35e86bf20cd41b638d872e8e5b1cb433b506b806e02ba834c21704c1419609d847aa063076c12f825d0d92419228dc3bb0772146c8188386a0cf076c1319065834a0a92831c7010f0141863c786eea0bf017c0e985350415417636386a0a0b700c47a58020a0b31c6c3b7832ca0af14b41b05055877a10ba829c4271e2941460a284ad03053fd611482250ade3fd2827c32b02ce41363958772a09712f47c74ff98d8a3fe2824c4cd1999408609c9020a08f04fc0a08020a0430ba48105045821a04ca821c3bb06d616a2399c7070e65410629e80691f2140fe35e86c30d4140f638087dca0771b8432a86a0a073181c36750378b2e0ee22e0c5c10d9d40d62cb8252a0671afc131502582864092818c6f50e6940be01580a0a05b0144038502b8ca612ac350502985de1b5c1955027816e0322812c2151ff2408e36282d8a043192c162501f8aca089a80ec5131e29406e36b9019865619e480bc7ef0ed940563d5843aa027019c065501181d604b27b9c09d1ee5403e12e82630b3208aa806c71b0e093dce05b820f01923dcc805cf650e05402619490079fa204ca802cf0f0549400e05d83ba8923197c248500186a63ffe2fe811108753ff605c83bb06de16a27fdc32b1fbe032213dc659028e09ec16d4ff78b2a3fda7fcc21504c13fde7f18fd50b4d3fd60a7848e8e5b1cb44074ff39fbe0caa7f8c10f02653fbe0a2848e9fdb164c1dc4feb80d2032a23ec64908f93fa634a84329fcf053c32f848e9fcb03bc0b245ab825a1c843dc45a58b561aac2d24fe3835e3f8636e832a9fbf1c243b94fdd82ba35da7edc5070a993f663f285a89faf164c1a983ba9fab1dd43f54fd3856a0c9a7e8c71f0ee53f3e1a9837a9f9b0efc23d4fcb9d8a032a7e4c7950e053ec62cb82549f37332c66183f719a51cfe39f87ea9f23032c76285a89f03033438387289ee31e8c3be4f6f8c9211ea199c31b06653d56087812e9e9f06dc7ad4f4b809601340d4400b80161cd2799c5050a913cb60ca87d09e1b03242d38ec58e161faa037c02f015e00540374ead8172032a43ec3eb1ad521be64a8cd1046a32d2420cd471cca08d46ed481999a214046614817806e3d2a40ac3211d8907060e08f6e9027118c799481189fe3d3a406c4ff1ea9202e2638fb0900f210443e480586323e423fec3211f351fd64378eac8fcf0c4c7b847c7866e3e023e2c02d100d1ede0ce8f2c82ef00bc0bb426b838209aa196c3130659094e18c8252842706fc109438986760e223bbc1b51e190a6e18b829a83b306f40ec41d7837a075a12ac31904a90e1619d838484a30c64128426f838209ba194c31306510c9e189832686930cdc1a443c5867a0f121abc33906ad0f0619e83c087870cf41e1447d898e11f21dcc4cb07711cc63bb87308eeb1ddc3ba473f8eee1cfa390c7770e411c2e3bb870a832b1f1c0ca472b8f8e) (ReplayFast.packedGroup 6 0x19da900c4b1091d47c622a91f1089d47fe0468228a3fb02ec80ac11106a617f480a44b389663fba377c6ef01411fe63fc86229e5f3cbc31151fb84e23d0a2d0c5390b4147e635f86c90c7547de0cb848ca02b40541dd4b7385720aac5b951f5821e47b47abcf57026547ce25b8432a3e304541ec51ed88d6043c8f651ef84e244a2153c2712252067c1534299821a0a628f6c35323d717e421d47f98fde1fe28f4c10d025d479e25b84d49a5b064c1dd4cf99a5a33e28f2c2cb0351478e06b811ca3c3118458b51df8ce219b474f51dd8cca1f328edc51f06ad47660a7814707b1475e08d82a49dc711c43204d259a4a3b3c1b48ee2a3ab06bc17787e6a3a71ecc3b6418987220e7c247418788da061a09ac62910021c7c098c135031204c28e8c18d02c9473e2369176a39b0d7c05f825ca3971b6c80451c984fe0a8a8e3c2bb13c547164c98aad05562a4a8e1c45f08ca27d2804c1b3201105be043816ea38312c434d4f318bf63cc47fb51ad83660ca488786269a0f1b1435f91ac99f3346c6838cf885970684165825c9a1f343c69383671a0146fe02c844706c146f60338d22a37717ec0868f2ca28700348a1416f82de02ba7e7c90500d6238a3c2c3531f9e10ec3d38784a3732c4415c8afca36f0ab44cd4a7b8d7e1b242f685450c7529e653d8a788b431b642d042cb8596024480751b5859608aa53dc35314f546ce2618432a3630d4c21d51af8a7e29f275cc36f06ea3ae28d6c4b70d3546ae00d80aea353076c15251a780a23c828d2c14305ad468e15d899e8b4317ec2d0862723431fec3f1519f955a2b3415c8992a33b09642ce5161a2c229f2611cc2301f5466e028835ea33316cc068826ea32b2ac41788a10a2c314e453f515d81a245aa540ca8114120bbc53b4f3d87de3cf284fc473213d30f627d8c3c89470f94251515b87d2458203ec07d22b944ce27f915aa08b117c8994f4589fe3d127fbc1b12089154632f85509f3f1b747fb41ed83da3e7a8c2c521230930961f48c24a24700a4891518d80560d22812c5011e4d0bee17d9024a04f06d48134fd383623f4a8bfc2072329449e08b917ea18b0bac7f146078a26449a2e2c6070b89429617490a4a16f102c86242fd8caa0bf2814c1af205141460dc90509f0b0cdc7c246ab80664632121c2430d55105620a90b6a15711cc8555197a01e089283fc60f20fd465628386351f4d464e29085230d9d0a662fd8298a3230854896518f81120214130518d84123da28c5c4ef09d2151a8c4c05906b9461e0cf819902fd46162af850509ed460e294835ea30301540d4517f83c20a928bec1b3025d213e42784f6a22f06bc0da81b311bd128e23c9117094645ee3de87a09ffb164c05c87730ee21c243cd87e51ffa032a8bcc0b90b260eea8bbc1bb0dce13528bac089045545ce35f86c50d3545c636f8638a2df195413882f905ae067c14f516d8bde18fa8b5c5b304d930960698c24a24b11e489287aca2d31564004516787ba43528b2c17920d5458e1f785d4a2c3057c3378f3ca2bf02241144b7f88f22dfa8aec23102c202828adc66b0b9d45662d885d4a0df29a404e89628e6b159411546f5a0de0ee2004c47906761eb43c886f50f461cd400483c6a2af15942c6511788f2445a831c2352196418c3e351558c421fec3e74f3d8b6244fc79e51538f561cba8a8c5b30bad453e3c687c6800315643d087a30f1e1df41c380010f8d4536289841d21791bc6378877ca297034407c5149880e0d3a60bc235182d451e27883daa28b02542b7838ea23b00b488e8f3ea287005405746758fde19d28a0c0f9227f3efc2eb513d85460a9413a913b83c613da88ed11d0f0140d605d9034a2731b742c981b50dfb3f6419646ef8dfa1bba7eccfd90ee144de06e83d49ed70d147b5513580a20d72850c6e1097e4282899c5f9021e1b6c15c832d0ede1c6c3d587fb026644c621d912f86de189a896c65f029e0b62895c2ef05d2274a80cc6d70c924062894c2f91f29449e208834ea24b137c1e347138e261bfa891c15b1e7944863298488a23f154c39b409f80fe027a1c2c07f0ab20e127a2cf4502b61fc438a8f3c8ddb1cec37647a58f4a447638b80f8a12f183c84b4f1b80fe156478d83849feb0bfc7fa421b8436052c169511ba0524466379876aa09f06bc827511781aa16dc1e35115800e09ba889c55b0afd444636d8623065a443e3ba8802a21b00bc816510b8db60cb257cc2ef15f13dfe07d87130efa0d22616c0dd021130a627885f4984b11e41e349878242261a26ec4dd04d9308e374870c97ff442c3ed857e8ba31fb42e84af7a21a09fc57b8285221e437461b8c01188630d47a2910b0fe12bde1438c53186e2bdc6274bd1847a431a57bd10f17ca43d42e590dd063a1b04365831b1f560924142827f1efe2ffc6148c23184a00b420180d322223cf407c812117a2082431d8c2d0c362bda888c7130efa3cfa7bfcc33186a09247d583370b960c7436086cb06363004621802d080616c40698f7f041218ec626861b15ee17547df80fa9eff30040f781bd063e0c845ea8045024203e486b870d1efe1ba44cd8211135d443e8868503186d44361438c52a2171dfc79f51098a0a151a7a2c3ef0b623d12883c2ad057226ba874c3eb0ba930f630d85d4982f156c40647ad80fe11e41c341ef83de))) (q (q (ReplayFast.packedGroup 6 0x11e4779529f8db24a7a696c5930db214e42d487e30fd21eac3cd8d2c98531434614858ca5b316f41e952b789da151a95ad2d9256e4ad2981c593257d3fce7f980cca60313b492d52ffa59638b473184031ae94bf61ff8e28a5f7138c275858ca34346842d452f99c5a0dd466652f79c5a393c1f68d74a5eb162c35152f38ac21632978c5f3239f130435140fd896e473a07bc30b0d45000e07e800301ed4bbe292854aa5db148487d4a0f85c6283a975c15d02c235a27eecfdd1a8d4ba61808f76a5cf284455882e915314b967098e1f06ce3852971c53d0b493d160148f448a5715a4295440f82f6103a93ec1b124f9483e304920e85330acc14c50038b2e400a920c659248112ce32984b2a3af183c8eb45c5822a171237ac4cb0de94abe36286bf0a424aac957869ca5c338349708e00a55f17c495752e186ce380a96fc2b5056e27e296ed2950c3a187c73352db80664b3296cd2b507ee0fe46bd52d780a2460a96ac5210b394b4e0998fd1064d12360cf848ca5a30d24967c49d25671ef43bd4fad965a2ce41708a3a9b5f3bcc1f68dae90fb4acc43e8faca59b14440e852cba59635ec1fe8d6aa59710041ff8e329d33397c71d83671c59190e3218e98a33b2a2c1708a0c9fab3f5494d4db784e23eba295c52b233907f665f8e0d03fa36da964c521243f142c2a54b0da43e11842338b0ca58f32541b98d3aa3a303bc8e852c594ee261415c8a7ea58714a42ce52c1874a1a7a95fcfd51fc132867068e0106ea32fa64ecc9d06ce3282772c37506d23b9294cc53f0a7a280a822c1b320893f567ea9298a57b292c58052bb95fa28ac1708af2a5730ff41f28d16809335dc6fc87c51cbd002e024800a9aff35f46c283eb1afd07c629581f09d2f102c6164e899d12100c1f68e969d133a441f78e88a56f39742018d72a56b38cc71583fb1ad5103e01b840f18594ace7d683ef080638a2958c5b10bad4abe2f4854ca55b38e4665836f1cb14aae29092a98a0a152a84ed09d199e33141b38cc2a13b42741b783751c494a9e6658e2b06d238e24e3c2ad138d4a9612c9258a4f7011c0228dba8b8f171c93d52a39c02380c1b48cbea127424c718529da53a4a8c71e83651c5d4a8e1b583711c494a2666783731c5d3bfe6e882351c4137761188eff1bb93f6636e8fd91fc546de0e4802096c30acc5b04aed95da46dc4d5497792ee4a22887c6db221e0cb2906c0e107a9292e9068a2f05be292a4bbc2b912ed4a861079034a53f14e42d44da19b420fac6c8529d9cb238e41b38e2aa5371b7419652719a8e186c6a5488ba4e20ae4445406380c604ca94cc6dd0b4d21f643e8d70a52f06cc09652959c12396430d8e5c9ab30da46ac52938bd218ea948c5e90c79168e36e85a3251f3f547f0520d85d60b8457a513b8236475c906913aa4673ebc9198f94a51b0bac170899ca517192409d849908f54a2652182ab13014a1e06e85c893b327641558b5c949b4a1c17182ef14994a1e53882e1170d443e8878624a50b11ac7fb528380920762825c1b920954a060828184a4ff04149134fe589363f923c2c0670a7217e408787849fdf066426a4efd895a3fba77ccef9099a3bf293ec1b3035623fa16cc2f505b149ee07383d8a4f30c047ba525384e2494c16b51db8092476a875c02f00e124f693c90eb05720acc49e527992a623dc1558940a4ef0374214527584ea17224bbc97b055a25da939c9d3055a270a938c88b055a2112937c2f504e2086a936c203054949ae36d8328935f0ab44d74b73939a0ab44f14b6596e62d928d6c6db235949a68939098a387470c230846b08ce2f028e1d1c313f2116c4ff52678a124892932c52906b5498e2829224879b1b1436484f50b920f3401052619d9a3bec1b38ee0a4bf14e46908edf06d23b2a92ec087010a06a28f2c6cd04b2096c8f24f498d9a49248ff8f48a4b701541af4d2d8bf20d4c696843aa4b315a411452578a4214ac105525584e244a4929c19f0545494600d8108a48b0acc9225131857244c2927c2b908d248da926c3051eed492e09d8194a49315a41135247802a02fc807499188be2642922c6d3035611a407785cd1e5d490e01c8076a4830bdc13c91a491172124159888aa47f20ac159881e86f306c403383788f2f1e6c3b9437986a6043c23390030f2e1c6c3c387ab025a0de41f68436a47b0a1c31d523b8a42152a91cc4ed09e21672181c3031eed44c608785f908d606cc36d82ef0fce40243b787ab0ff644c28e8c1ab23a20ca291bc0ef03660bbc24d87e723a31dbc3b9871b0e564742797c10d0bf63cba91ac353086d48ce0a58228a463065c198522f88e6486e2f790ac9b330d4c90d8d98a0ff11c483f522d8abe1632915c14305ee48a613882d6a44f130c0c251d1a3a204ba912c5210a8d488e2f7863ca44328bc1778b1c8c471b4c2e68622a43f268c22d89a4a43b0aac577521b899a366a90cc5df21593d760dd8f5ca42f485c4d584671621485e2358465134548560a19128a42709fc150520f83b6483a908c1db0415483e13a82a0a1ef114c227811906bd419e1a28341089d2bb687b8aec8f6f419c0ed87b6a41b09d4151520b8f363f5a904c4a9091146be35f86c90bbe18ea769c0b9202918a629c91ae8c4b18a435486249d63340c76983751d61481e0a283d8a40b0b8c32592038b9a) (ReplayFast.packedGroup 6 0x46ea7ebc33f068a17bc2144d138dca49e2458d2e300d23f2a457c343068a4482456cd1310c522ae3019066909312b49d8482f905e22ac0338848915720bc45788ab0b2602e49ae80cb0e061c243ca87e91fae4a7c45688b1276f180c2389066a6bb06c44244eef88f2345276bc343068a194c9ae4ebf833e06640c04dab867e0d146cd8ebf07de36426cdc341068a36ac1b38ed707da366a6d5ceef07da36aa9dac341067e42729d9c0ad0761344e41f8019067e004c410807100ce32ac6898cfb07da32b2689c3e907ca329a655c33f068a32ac68983ff19ed4ec60a29076a75f0cfc1a08eb59d9633ec1b78eb4a75b164c45953aba74a21329d4c0b911654e9e894865505121a7a9d2c341068a04340878e8a9dbb140c76e4e8b911e425c46047458e8a3a2a89cc46d2271170e2e183d29e5f17342348f2e886f043c38d87ab22fa0fa421b53a385760adc4f3468d898210c2240c6cf09024e7a340c68d0d021b3a9bbc27126ed4e862f6863ea73f16fc1ec539d8616092a9cdc55f0ac21b3a9cccaaf15420b8c56853979a9a13dc2b28260a72b16f41ec45e58d921afc32045db8bb6179427b53939b2a0fcc6c853918c06114a4efc565272108662788218860f0c1c4ef51158582445410953918e6a089c0468262875f0ebc0c0538f9e164e367a183629eaf118c0878f5723d5377616e8ddd1db53f3e7e7806900ce2612925ce691a9608d46ef42198432205289cc4b70dc2135278cc51503a10ee627684e70a8d026e05c81af0626132c94d91390ee6492c3b887e50ee61e6c38486dd036a169c2c980b909f20ee40648559013a026c2bf8f19070d3fce0da82eb013a3fca7efcfdf018d1686159846b0b413f561558fd4a71702b40c153898386434a39bc5ef1e291ba61fe918c83ab1d440de85b301a21cdc37481d522d54e1e2e0827ca19f16c406990ce85930b2413e51919b9e37a41608dfe83170bd48c840cd96ca280a063c0c703160332990c6d90ede1dc43fd87e50c4f4c843134731862e04343985385833e0b5a7fdc0b91ff53fd632a86e11fea0bfc1d486a0a70706d47e4c0b91f9245e2162c2e11fc604e416253818dca3dd2183c3071eba27e29bfc5e90caa1a7c1d2869c860f23bc97489a313ee0c0c4be809d035a27a405c859301923b1494f41b7836e0c1c1974f738c0a1902744c1ad1ee535fe7448d7ea6fb171c84b5059826206cc82c426d81aa09b280ac59320294dee2a1854509ed478e8f181a8a1a72bb486951c7856e471a76aca03056a2e92759ced51d654de627584e50a8d4dde30282a2a6eb09cc14f53738d8a0b5a376c4730c7d075e37681d6a16306f4022812121614dc6014815b01412bb61918aeca3fb165c8fe52eba5d634a40af8d389ed300f47b452b1847e4b32389c71301f1002e0de800a9dbb0fac8c68fc125613b5676e83eb1da94dbe2f39170a3cf16c41e35065828a06e425681809017125440547b380ce04b23d4c49720c91a9e23991e68bd71aa435383bf087211ec3d987a88bbb17ac2ee84f6a6db0c842cd86cea6d714941ad4f2b8b7a10442fa44b189563caa0a6c4b1071905260a68148a6d3318462d83ff18094d9e146828705ad405e33b901724d54d9680b832aa6c7053c32f82d68e5b126c3968fe4a6c3141c2fa414982920082798c2b31e612eae25a8baaa6bf41341944491829e12429aec4b10911196e18283308caf195c32d84f6a6b7132c263846d175549460079250a6b300fc2098f14a6af1e341c4535587fa320a9a9d34326a305743c8934d8f7e127a01dc03b1e29438e5f9934d17de2f3427690e28713132c26380830aba0e22871d0e317e94cee9a2933b26954d3e00b8108a687132c2639342a69b2fcc5ef8bef216e2fd29a5c4c7268d4d2626384c90b620f028bdc4c7099216c41f3934922f60f029a4c4c70cd60f9c24e4f71898e13241f585b11ee21f1a9a3c66b09393dc67b883c0a68b132c263855907014d0e03f838280e70824039534182ba0f0c8bd849ea67f057424f43c3898e132406983c2a67b0e0c99dc7830f754ce60cc845084db16dc13643878ab20e1a813c31f0c0a1b3a0abc1af0b2a1b7405b8f590fd23f64384819502ae409a798c46b1e614c7636e931ca66b016c99a5337861a1a8a6f1c6030c7532de6f18de506de32da79ec15d1e794cd6298835e88ab182c22a45bb8b76097a2a6c4eb09ca1532999c365198916fe2e185bf0d9d16ee05e822a8b7316ec2dc86ce8ce7192424a8672a66306d4176832a9fd706d47f5532f81fe040c7dd532d836a0b7c1954fb181763ec2995c6010bfe13da994c6dd0eee3b147ac5327865a064c3b7871b21093fde0da82ab20b23fda992c6e51e9d169e2c985a6a14f06d48534f91836a02e436e85931f21429e85380caa3d7043c23191eaa10b06c484253239fa24a6a990c6b50b514c7e3018454a11b0bdc846531d8b2a02dc820531b820602ac0c2531989c6139c87b91f107b2005c1af5317a512332c72c83751c554c5672e8e6307e238ca944d28906ee0dc4661531386b64994988c52d0d9d4c3e8c98546a61b0da4719530b9c164c26707866b1c2134b622f8d2ca60f0d8c9328262a60b00847dd804f04c546860da832a9df714e42ca91a121653bce7fe8bb08e9306d436e8ffd065509562ca82550e924a7a775ceeb1df6)) (q (ReplayFast.packedGroup 6 0x7c19f8013106a04240778d9b1b2120de41b8845825e0f7c00c801308ea4f0a41bc3150eb61934400918b097604f426383b50032004c1a08345086a425c038883510ce212c42288371041219e1da812f1066231444788578db214e4798484b8032004c038831507be2114413883920ce48fc29c882f0bf60b7c8d64845817206c4033883b112a0434159906d250920ee19f8341068a14e492f8cfd07ca345241bc33f0686162c9d94835898e0ed442a88450db2201e2c985391e45200640083b5025e218441890a108ea212c45c84350db214e479890e890031d6c1da812f00320cfc1a088b3092e12ec45c918b0a72497c76590831b351f3e0d9929a8f0b1b6c15c91d08e3f0ed40978341068a1c7a3adc3b511a61b6409788c306820d1425d8837231622dc29c8edf06a6232c84b88931e62214238fc5f90bf63a2a37ac59310611a361a083450bf217ec45543b5825e231c27a84e923160ed42fa88dd0d1a23544248869093612a400f833f00260d0493081091b551a361da88dd09ea13a409785f52316231c00c833f06820d1424a88570d1a49846d59083237a20ea346c3df0032004c26693c2876b22f425d8ed723162364948801900260d041a283b500e2225c84b8784876b215c00c833f00260d0441d807100ce0ed467d8d0906ce34821dac83b036202e408683171dae2354263812f118e0f7c24b88691fea228c09e86f50de611e438c9011195504be09783b5117912be3b987090eed0ed6097883b10ae3ac425788d50032004c1a083430dc212dc1da88cf00e2019c1a993bb1a0512e60e188068877019c415412f89e613bc0978eb109d213d437084b7076a213c4668539278a3ac437084b7076a462c2578343106a3bbc0338d10876b0d041a2846d2672135214cc36f087504be21a812f1d6212dc9e8412f89723ac425783df067e0d1408785f30532219c0d583b50e3212dc21880eb26ba04ba1dac7a71d620a6425791ed116d0a6675885f3021e12e42fc84c907be1a348fa882f06261b6c15c91cb02663d5c16e87190e361d6c37084b70d3e191432a87cf05321bcc1da889b05c2218214cc13b05311a3634687190e3e20043d391eb07be17e441786db057244ba346ceb1021e20bc2f983df067e0d1415c917d01d61a32440c3150632220214cc137027a217c89491ef04ce0a6442e44af895e22ba9e8c8af0032004c038918b0f0a212a77dc6d91df54f3e1b38d6aa3eb06ac0d888209e270d041a285f91e25211627a84e909e613bc1a083450bf217ec4279097108946ee0e98fb09d6346ec1ef8019002601c49df846d279e12e441f882110ca47d443044b987be00640098071277e11b425c8eb0a79f0f7c00c801300e24efc23691bb07ba4f444348eb190923ac445e882f1096411445a40c58e060312839c2f720e54f36189882e9db3132426388ca9d630064009807123161e1619f8341068a3ac477783530f0a4eec9e6806710723b6441d53cd867e0d041a2885710aa3b6629c925f08f23b629ddc341068a342423c8d048f0b0f7c41b88d310a21e1446a4eef89ea13a4279833f09de0d041a2884f119e20d446688cb00ce14e4777925e9d6313d427484f309de0d0c7588353109e233c41a88cd00ce14e46884eb1867e0d041a18eb0a3eb019c0d883df23ea4d7615c882ea3774d741ef883d08a211b48dd53b1857247529aec451067e0d0c23693b1096a0ec42b9882f035e0bbc9ae930311b2215489888cca7630264236882f05de4d749d893bb226221547fd881ea77720ec7fd88d8a76320d47fd88cca6bb212c45a9131117944861a1834527613ed61748fb4a1d30d041a2888d212e22d2833c341068a4d726cbcd8d06d2365a7ebc341068a043c08693ba9e2717ec9dd4f018a722252455c8cb212e224a228d3c707bf0d041a2845911560f7c833845108b71af47f7442b8dc613521efc8ab08b213d427484f309de116c42783df21524484467846911810f7e4558459067e0d141ef8429052210aa1efc45b10ca13cc27784e909ea213c455801f067e004c1a288c1021203bc7808d9107be363222dc8ab08b23c4c7eb845a9e27118422f885681ab16dc06a48ab896a4f3c22c84f509d213cc2778f1311564f344604f13a1d2119478988cea7b31b5c85353d786a6400a9eac6dd0b514f3e25a845b88c2116c4264f139e2612d49e7884c9e27116445584b5279e3c4a9e9c0b910654f4646384b910d14f3e23384591156119442b53cd88ce213a874c8c708d6213244fc89f0922232a0b2c1af02760592827c6490dae19da7c1c09d209d3c4e23588c68fe71d4c40347598a0616cc13687590fe643a23a9c605054109be14b826d0ea61cec6d440d581aa0b041378f131f053b1e28184ff1d8d4f2e0a182d2a7930a1c6fa53c7a77e4f1600c801300e14f0e03893bea78321e41a98874a70b09c4150829f0d864e129dfc33f06824a9a948c59311794a0e36186bb0c793bb636f92909b53147c94143e3867e0d141f18ec91b520fb477653bd851a0a440c253bb9132425c46853b98be61a8a820c0b90b264102417c333105d4ec64288491108d4d76415909710693b7e19f8341068a3b7c75b83e51db146ee46d88bf11ba216c3c288d0a2430cfc1a281050855229646d88a5117e235c46e885b1132164c36c8315027a132c05c864d0362) (ReplayFast.packedGroup 6 0x34c00544918032004c03893b488a31ddc805880485030a04033882885030a0400c801300e2019c41c81d30b2a0cfc1a0909d0a6a20bc9ea87e11eca3ec441843b58d8a1a7a15ec3751bcd0a06033801f025e0ecc3a98121052a0074279822d03ee20b441482810386209a140c341041e0ed414082851ac50a060978613067e36a41b4873d1ac21d7c14082bd05be37821dac33f068236c41b48db2876720bc00f88810556222421d882b10fe0ecc3bb813d836604bc38193b71122132408786f3027a04e4449884910b9007e41782ab003e04bc9db889108760d141a18491112600641ef801300e24efc239888f077e3322128c88d112a20ac09793b7112210ec1a99382803f0ed441883b5025e181492a9377105e0ad41288825245e0d041a29097003e04bc138875303b612e4410401f82160d141a184911db206cc189801f02761bcc39787230f5611441778fe5106511461ef88d111920efc91a401f803e004c0a98109068a0d0c24882bf07be0d0446b88371186126c0778d98876b04bc1a08345212e20bc15a834309220f7c1da82710ea6076c43d88791f424efc23988772782019c1df8d04876b0ed41a2834309220d0484b8ed9025e1814128882f056a06cc19182bf26ee1fcc92a810b08a220dc46885a110ca12e617b84b888a304bc30283450686124400c8013068248bc2288887110a0efc038806706a63412228c12f0c0a48bc138875303a64ddc0cf810b24aa0d141a18491003a13cc7d8874b1eca1eac3b5864d23420b74228464d87be1aa436b843911ae0efc46443b584a220bc15a8323057e0ed43f9812f04e24ddc0cf810b0c0a49541a2834309220d0484b8ed90366007427988b7117e168443082f708a11686189813b223512e6097827126ee067c00e84f308a30b4c0e18228876b11440974251905e0ad40d982ab025e09441da80b9111a114643a81db04e21d4a1dac3b5105e0aac41543b5905e0aac0d982b504a204bc138875303b62092128c12f076618141da925504a10ed605b80b91105094641e83b3105220e437a86d7025e18140c783450686124405d88b721d24ddc138922f033e1d4c45981d3092a0efc7b787b50f721d343ba82510656083416e82d2876721fc05b882a8653181415242ff83a64e12097c3b3065204bc00f801900260bfc426884722420a2425d8109107e462c24b80711b364eba17fc3b30976211400c801300e20bfc1a08345212e0ecc76b83b5025e007c8c5886709720a24084845101de16844698839092e019c65645a1867e0d0429c925f07ca364a25cc329076a228425c882c85ff0ecc19483b5025e006400984bb231601c417f8ff5113a228441688470973019c41d42ff908a006400983b300e2462c25d8341068a425c19483b5025e007c19f810908a20bfc426912110aa125c92f4451803e004c08488ac85ff219c19f8341068a32ac0778d968513195437082ff097e48540dc81430d3e0a240c043b387660ed41a08345108a425c42d88db1132215c41e43b38c9a0ca4228849b10be0ecc333871f06520ed41a0834511a621142c990972242168444943b3876a1c7c26586d30c920f7c27a84e9025e17d432685cd092a20d433386731012201c25c83b30f9a17ec3468ef51002212a346c3b507be13d4274812f0bea19342e684950cce0e9477c466788a2193424a866709360ed42e686d30e3e132c27a84e9025e17d419483df2316217c34688d30b2614e4648915490bf0d0c1a284911092217a425c3b506860d14266918b1e023baa41bc343068a227a41acc87099a3232403c3df067e0d041a28eb3099a3b82228c4510c9a0ed42e684f509d204bc2fa833f06821334403480186820d1484b8800900f462c9304801825e11d23f9cebd10da09c43f9475b887206347b7471f8c9a13d4274812f0bea0ca41da83df06860d1445c918b117e226c29c85cd09223bdc45b84cd1dd5193609788b3076a04bc46486d3068a0d0c194889d0922230c324812f279a0d141a18329113a124446184c70e3e0ed440388c48c471de479f44b987be0d0c77484cd1dcd0f8e361869e865304bc1a08345108a425c194886710990ca61f18341068a211484b8849076a1934417864b06460b8c4458329036a06cc40f43298b9a1b4c1ef8329202e1dbc24a87fb0d1a188a1f1c12f003e004c08484b9025e218c27a84e90eb617d41da833f068a20fc1f1885d056635fa1f1c4b909ea13a4097875b0bea218c1ef83e306820d1484b84748c9b0d041a2864d212e2112326c75b097221ac42482bf114a20f225cc3b50eb612e432688010db2236a326c343068a1914326920911ad20063ad84b9117e1d6c25c88db0eb612e441e84cb076a1d6c25c8f13062a164c09c81ad01723cb47eb885a89730c541da812f06820d0c1a2864b0da612e424984990936230c38f8833118a41dc244819f0d8622cc9d493ad08ae132c3e8920b118112e625c812f109a12e409c8315025e4e940d583b5105e22cc9d884cb0ee64f4c0ca44b985d20ed4369864b02a613d4274812f0eb617d415f801f067e004c1a285cd0cee203c3ba81091b1212e4199831089730c0441784b923a91d6e76b8315076a04bc3ad84c70c9a04f44008837106a1c7c41988c5035a02e436c859327563cb241ac75b10020c5432688370976125c8c58153025e)))) (q (q (ReplayFast.packedGroup 6 0x5c4244d338d861aec31d4d119a220bb41758a6a9a232e6c1788a529a13465417582ed143d0966282856504b133b6755837519d909662c6832104b2149c2a38d05908a209a681c5b909ed33ce223835c806b00d48164ceb8a4a442264ccd5119320dd46a946e59eea1b942a34ce59e82094a655c87b23f1324633586711c4532366a1836b1a79321e0d081a501d130f6412869a984b3d040574b6596ca1c12244c6570911138627090da96e7005c87541c1824a07025b2c78706f903365b28b73019926be4d789be96d72e441558b6a86530ca415285230a8d2d4e705815d1a6d28de104807492ef3c7c3d648dd8c0643da46dcb53173e4ca45e348d99cae19ac72e47139c7236fc28f8712890f121c400c56b071d1216242880083830a5c0e048d78cae123a46ac1ef037a313c61f8c4718a60cec62148d38ca6054244cc0d302ba00a444c870d01f522462d88c248e27396c7268e431b7e395c3898e5c8f9711845164713837a0cea270cfe71ed50cee27f8559067611e42d887cb09c21e3c3d18890813f00a4389809e91a3051c010444d889a415a198c06503620ad4803875685e709c41798330919f087c0a5902304c1233628292ee91971b8425d84d4862f132c18b845f0222454c80048b3893622ca02bc73d04c9014e02b80530351232620e90d4918f428c08983da918b00cc78c48c382d206a2460c8c11186368c1fe8d8c91870f941f38d94918336846d648bf812206a245ec53b0576189245cc50510524bca45bcd471a760dd41b38c9525ae34f245ad2b70be922ce3699202915f06bc170935f1f6d22b6422863c915721a41af48a58cf61a1c2c18f9d09ed228e1598da8914313b4273854a913f0c1c4fd82e313a922762d9829722ba1a9461e489b882e4352120c50d048122663c1879f2249225e79f87790ea203442d9915d0a063cfc88e877d056643ca44ac5270a95224e8a3838e8483159434a82410b1922461c3800723cd223e2d986f0911b14e429e8a1c911713f40168348911300349a74887862602e433981b5223122161ec85bd0c9e1a7a062c1b10189220e25e90a8910344ac4bc82e312f51d360ed920f0392072c3a684b9905a2132198c4b924a60a8c35d833090ff160c2c3884490f717b42ef84f690f316cc27f866d0ab6175c3f687410ea2445243bc121219d1bc628183fd0cd61bc43e348758ca64702436c6030c79217e24c885e90d714142c6486980b24602433c14f0cbe0bd4914456f812a15bc11448658842218e2f4847490c347647ca485f82763dbc8e991d4878f034c1e3485d8a4e149402e802090b728dc51f8a5123fa2952062c0b9021e019c24880c490ab129c23684d503324222428c1b100ce3f2c94f484f8a524c42005c00b272d176e00585da909b002c83c421980160862425c00b26f5177600585dc8caf002c32b414980160522424c00b2609211e0059046908b002c995484380164cba41fc00b200920f6005913c9077002c89d4839801646da41bc00b24d120d600591849067002c834483180164262417c00b1ea120b60058d4c9057002c82d481580162052414c00b1ef1209e0058f6c904b002c7b0482180163c3a40fc00b1e210086005802089ef002c27b48098a7242ca2bec66b0af9201e0d992d29003068c36745a18dae1682277c2ef09dd1fce2ca93d48fc306d498e47cd81723faa3dac50725d91c7e8f2871e8593038c164475f8ca64802374c5030dd11a9e37086a68cb71b9432d4757836a4a6a3a6c11326e91d2e17c8db68e7b002c7dd472f864625da391c1ab1fc91c7e2b48f488dfb1b5c90246f585664a12379c5ff24311aa670c83e51c251a36370902a8663066419846738dae4cc2333c0b9214d04be0da86dd025d193625e8f048c5b06d498145a185c64682098c065026113d6329869e89e702b482844ef8932413a274c4b508e610b225cc6c30d7a0bcc91882d689230d4c3ca87a707761ad48d8443b887e0d8a1efc02d0a061d5a1d9c2d705a615b48af42518b2609421a2c46f263d0d0e31686330d9d0d069758d9e867f04840928cca84a31b7437e422d845a33ac1b78ea6845b0da41b38cf2825f3ff494d407380ce429a00cc36f1d0d002e19f800b06824b84005833f00320d0403992a2803b33941b38ce880270da41ba8e92801700740e1812f09d213cc2c6800b00320cfc009834100e2210c42d88550af6424a097c12f00162152097c3df045a3b5c12883430ee61cac9e3882f036a002c097847310862144426883f05d6027409d849702cd0d0e41786dd0016468442182eb107d0cd626683b084a33b5c09793b7001613d400c84e909e613bc00990ab00e22144427884d077e0cfc1a08345199238dc1b48e28845b002c40f413d8dbe4a4a00fc09d041e34ca005c00b003b0064009807109d20cfc27783410a964272005c01f025e0074005882f055604f4116843a827b20bc00c801300e20d041a2813d20ce0cd484b8250866b20bc44888b5119a3e44140c535242104f6417813d105a226c1a99383114104f641781b306260a04446882b017204f40654281825e0074116c1db065206940e1900e80170a041d98019002601c4248801d003e13cc11683df277e04bc31a8335067e0d041a18345040a1d4c1428cb5198a33246618cc719a632cc65185b10a0600b4041855d0a3e) (q (ReplayFast.packedGroup 6 0x169a2b5c6df0c75159e2b3856aa08f411c016802b1a5140ce29f9033174943668198aaca0371ac480d50cf8dbe33b2859c8451dd942c636f869e9aab0c7c6aa50a9856a0aa44e84da39b463de27e5cc01186229d620188969063181441842af855e29d276ad19f238e3b526dacdb51b7235741ef8dc689cb13ac272854a855f3f2c57382af133d428e71183fb1ad1426636186bb0c7141e670d82371a852a3e4c68a8f05562a924c4c98905c6265a551c65923b20b4a548ca9115462d8c1578306a0ef38446b384031c01143e287834e942b2a9c56182ef1429175685c85d50b6237ca836ce511132391a834d31520d238ac1fe8e569faf1b7c7eb506987ee0fcc7164a49949229ac1718a52a0cf06740be506389ce1632446c88d14de14fc50d505ba5ba4a5470686191c21415e4168262a08f34ec0148d6aa073058470550338a7a14e4557502b9c1238041b88e0ca047381c69b8e051c1622646b348a58c1220fa443c587114921de26588868b2f0fbc43b43798b2e0de2797c6d31e5d3f560d98fd49b170fec6c543df88060f7a404c6d91011086627282189feb00ac831483b8c1e20ea7d9cff51865196632c8fb2a02f08f49215011847e358a467c0bd119d3e4e0e98f92a01f009485841d7837a075a396c1ab0e59055e18981569e5f0acc797443788ba10da7eac5951fa93e0e1758f828f0b11a43c24f9d85f24e9a761c40921bd3b0615d89529b5b3e749624d8f87e236b2654cd8f19524e4a6c7cec31d9210046c74dad87ee36b2410caa906a62a92151c821054536861f48da11d81402e15c8a1095832b0455382b9131d401e30482a4a00b176c31e40e381c606a27fac1ef03f22f52548ca91131d2a8e15a82a913910ac652c82b1147d283e5518a0e9ef33de44f34da39b46265a551d2e705de0b845514a0f943e283c5084feb84ee0b4a7d9c27905a93bc650b82ef158d257e778895f1f662302070c0e1273d3f9699a852523ae0d6a4aec95d0d9d3ede7db899e9faf2114748867b0d9d3e867d0899e9f970ad4154899a95e30ba45784af985c22be27ddc6c50d413ede4d682e313393ec607f810300413e864d682ef12e51c66087813309221c627cecf9d16060ad44d54f9d856e468a53aca77130a0aac53a4f9383de3e7244cc3e911313e360cf809710413de655882af16d1201e08688069d1b0ddc6624de386b6378c3018e8c95232a9c1558a9081af035c084460b8c1614ca7baca1d141a0ab45084f6d8c7642fc3204f6189c613b42fa4877804a21da7abc2bb056a29625becf2106b600342378f14949f15b41134a4796fa293c52382e714b53d467098373198133ce4348cf30351378e6998de326253d261ba8cd09dff387c66083751c253b6e69b8e0f046e37fa6eecddd1dfe3b6a527c2df05da293a798c88113053c5e69d82311ba52df617582f105ca2df2789cc3717aa0dd46264f11983e08cc6274f0f9a8e08c46ed4f019a8e34ec1b38d3c9df3351c11b8e649ddf0e8484e4eeb9aee4f3c6b64ee99b7e397444e8df49dcf374c69d82351c613b866e78e0f046a34da64bc47308e2325a76fd25122c9325e1ca84d30ebe4832649cc93192d3b6604891b49daf019c47d4ecd80ce2462765c40721a93af6201911c8ae315c427b4eb9812208aa759c5051d153ac62858f669d57141c33f930e9b5b32a46d6468f8a0a442497d868f0d064c3a752c6c90d7e18f274fc6590cba212a749c52508a92046080802085b7196416d46a58d4a2042743c6c31d0d3a4642286389d1b4e6c43d4e8ba7361632166c56d05993a1e2b886089c73436c2184d598b0e160c304411d802a0472166c2cd044d1a462df8f928d0b1a143484d558c121b3a424c015109132766aa8c9d06ea35626f3c47110d20d726f0c067122d36de302813c9b6700fc78b4db190f618ea6d5c8e1055624226d1c2ab152d355e7ce81f29aab35546ab836f193536861ff88c092bf23042018ef0927f252c47782ab127d2126006884892bb40e430584f692af43645d443179202252c4b1893f12be255c4ae81af02760c5a6c6c4d3099a11b46c6444988ea134c22481a89ac3176c8fc4d2b9f1a0ec2658cd611962049468e4c939a56324c0928c9e9b3f16fc0708f928d231a443674d9d89820ec264bcd2b192d03a607488389b37005c7a64b6d972e27dc1558b6c9b27364c1ff84011d21364e74684031d3d36061fe8d809b17100c2008ec299530fe41fd83f51d990d7e427835e994f329c6c98caf06d23672653cca706ea0d9c6544ca7994e0dbc6c546098c1a182427b41498292123a4e5c5fb1395366611584f104f915ae2b586ce9b2f0e9c2194d9593be097a6c8c56509ed047600d811c9b1b06a423a91e3023a03842184d258d061a3c3674d0d85e2279a67fc599105a4904115444d80b2113265dd0530c7d2de652b82e516f12c9e59382ab137d32e689f80fa996f349475c8cff06ce343215eccb719760af465c4cbb86ce0da465d4ced908a18ea116c22d19da3a92197c32f1eea066c8194945928a0b9c4aa4d898d3e1b0c6c3c5331049360e6a986c3027902be32a8d52811302241d98224810f021c0574d7f8342066c421817c9ac714448ab4d61825204846d345c199de04846c3429d83a607bc2e0829d273613da6a9c5e91aa31b7c34e4d4d9d463a742008d829093) (ReplayFast.packedGroup 6 0x2d82593cb27167d04c615d8130a3c70ed49164f9584c636540d08f94a3530d04397400ba5f6418c0055071908e060a435d1a9034a41c22b1c56310d547862b29233203d422e4928b0715fa2c3c95d862c89eb09dc42644ab8dc212ac27a425b84b647fa772c1db23ad1cf639e882d04c1079e84581e70d9220fa06ace071bfe373c70280d51bd1348e35e8ee499ef3efc26d483d99ee348a304c6091079116e150845b053d47668ec8d42a1e734e46b48e171c3a226470c41eb8cb243cc0f584f6a3bf0ef442f51d9824632528e9c5b10b6637ca8d1ce4f1aea0fbc7315137a26e05148d151d19c2a0db466051cd9bfa39546ef80d51c95472e6eb8e1b1c8637d406a8e4c85b7205412e81a105b5121672083671ccd110e221844109093de6720930d19a5259e7bc8d3a92b3467c8734941a54e472c1b99332926f24dc4a0895923fa259a8e5ccc306da389266bc36719ad471e21491b707b5470698380bf06b909ee40a827b236946f697c8e5ea33f467c99a84e3239941ee236907aa37319ec343930ea36f49dc21945c5902a17148dac73d04b93a462398e90a10306e425e9080a36312f40c24e918dc63a428d6ce291c660f9c71648c7a5ee0fa497e416d89da3dac46340a982da2222051c0a3015200828d5c3eb1c31468e7cb913709da235a8cfd335102a4c0412e51959546230206dc25f102a097436486c50e7a036c94348bf85a6067c45f518ba7364b0c36743b58d7e0ed28c2c61909b5460606f938687c71af41f141759dca114a0b6c17502da06a2799d1931e6545f6412869ea2cb299c52989010c5a29726d3c43f1b4d170e32985c2a2bf4c843e7515585aa0b4c35d819709a944b6238835c95672acc3a4891099ef4ae467b83e71a013dd635e8f749f733ee44424aa3a25a171c5515147828a122a2ecc65905a620b42ec4f758d861b244ae45a78daa169a772c6c30d921b2c4ae4ebb909e13da15bc2b71301234e00b88d29a1f343c7728ebb06de3b42158c2b11ee9290e148914685630ac415b82a91485451e14586a2a27f034480751039b7236a47124ee39c260da470a469d904a1a7245fc21b05a6068442e408d811a22fa008c011235534363018ee28c231844881897a8c230bac68644458c3613ec2cb420f85662d6200ec4450c2100665a8820f1705004e00c80130039356e6ad915496df2dbc1558b98a2770acc15c8b6289031104240512b935a4874582511d92e60aac511491f923e238a751d1df1d4619bc74e510385da260a859c91b121a0b8c485491f923e248a6d5cdab121942a67118e21213719ac70e4fe9941e01ac4404fe580ce262a7c6cccd1c760da47164f799a8e0dd464a4f7386ea374a44bc3691ada390444b8dee9e6335e46af82351a51361666181211ad5257e18d895e9b0334dc6e782311bfd35f648688fb05de246a671cd931afa36046c24a59813a1cbe3978a3f12f60acc52c40199d1e00646714ec1834a3e324abc2f105d6255a6e5c92312560ae44714945928a0bb46e54eaf8526037c41c4e87a372268a6e5c95505be251a6e4c33d01a6403a4e9c6991fd10b9e8a389e705ce274a4c4c98913152b0656092df060e0aec5cc4da78b7e0f4a6adcd5b056a3b026adc8eb056e23da321c64305762202698c2970eb1293602d883e93b7142485e488191023cc44f382e113b5190e5268e868ba700f496642af9efa0aba2e0c017227d0abe2e983330b82190c7b982af193d190e19985c11b5a190c2e083331b5a440a658c53d1635174e7be83330b823f3c6588cc3197e0abc7f293328b8317041d09317216617067be93171efa356c2e085d32159170614684e51ab61704856850b108917066988d5b0a0e152c2938eb1225e44ec2e04da39ef242a46d1433f9f1244ac19f4d5b9efa153c98b452da66a14b2698cdff1c1e3ac411b8d3699eb0ddc67a4d1da0f2396a677c6cf23261672658cfcf19950cfe704833f1ae5121624281a8993f3f3c65f4c93a32613da2e0c601193e3da42e08eaf1ab632c46d3899702b60bb488e45c18b82426a296d1d706b6462429682a48b83324c11b85c0993f327c67782371a3a07e46e54cef99de07e46e44c9f993e07e4698444d8542113414f515591c2246415c890ca2a70dcc65f514785da0b7c4ed46118d9e213c308513f802a0544029513d8c120a8289dc37306ca152c2928cc4a25f38c470982371a7544ae094812519453d9e28a8f66994b009c0168ca4a167142c2a784e5216621aa892c57b140d44862b4856d1e6918066a986c31dd917660d082648ba7180490f44db8bb2136c2e9511d92e24c944c5511b8ee21f9488c4811820e204233ac6b10ce944662bd85a4a207440c1bb83731efa3a3a881cce91efa0dc467150f78a124bba16bc2d505ae087c4684e879d0e2dec1748ba8a1e749bc46882d29b1f363c654506389e2418a524d0f314922e6c1748b76a1e7292417782e1170536861858da09b0f45cc6c34d119a222c4c57e82ef14553a1e5268a589b43162c97840e38d923a1a06fc0df01c52de65258b792579257e18f91029183257c46084011b413dce3718f72a1b31b2c360863aa06740cc86c445f88be47844d5445f88be11ac4d250eb8a1a4e6c33d858ca1d319f432988010761437e6b583e51ae1121624280e09d8b3f7472f40498092399a2d3cead1d8a))) (q (q (ReplayFast.packedGroup 6 0x2747c0425b8b2616545a3414782763f32058c511028e365435f86c5105a48b42f092c10a22051c6ca922d105a166c92383a904b6097405880bd04f20e84145825d0336144413f8699061a0c1416e882d0bc21afc97f827b09aa14442af913d0ae6116416591f91e424b248fc853504ba02f4058882d0b1e07241e685c522ca24fc5b681ad0b462d8a165c7f524c6082a13dce0b1ace34dc7008de90f8a384213cc6c90d8a178413f85c90a22157c89e8699061a0c1414582dd0ae64b6c3558033107235841e683d1079e0e8497f916521160c5c04e88b684b714440a38d95105a48b4165859b0abe0c84115825b001e4b347a086c90d8a178413f85c90516163c10582791d963a9493142798a6a1a64186830505ba17842b992ff04f2274c19f9165060e3f644fb4279992e44220a3c511028e09fc17c901105b5051e0a3803d0a2209e42ec829322ae17844168f9484f3051c0e4832f075200f4288827b068206149c2828704f220548ab82d121621fd42a7888d1c1909ee13d8279102a12ec8ab427b8bb20a4c3499156828f1444190827b028e1afc362882d245a096c2f0827905f21a7c89482d70982067c0548292828f144413d884d028e486489490108e3b23141574599a3ce1d5a100c20112e512be3bc834888c73a7c6d843798b66034465c420186661cfc5108201145a043c51388fd06f2118c03390850e3a1c1c3bb446384021f2a1bcc201145a0de42e58463146223f437181b30e7e288488e82b5141217a45198067095e1b5c2cc90270656168416e8a25270a3a7c32e81e31b61118e0d984630bf20ae4888437986f223f221cc075055d0de621c8a2b0e7e28841008a2d06f228a221cc73f14420804516810f08c223f40d880b700ce288c518847301961c1438d87870f5604b4075863f215a14d42fb837d08720d1c82a4a238e7e288447e8a2f0f6f02dc2ca88508f331e649eb473f8e7e0ccc51383210b321edc15c911d1462076c30286e3241e1d4c367886b0ada212c91e47b78666289c47e8201145a043c23090850e361dbc3ab8a2e8e7f23f41998a27040228b40878a0908c20cc4517420191fa08045188067145e28a439f8f5d144d1cfe9c1812f06a241fc88e4201840223f48538a27145e23f403386130a72215c2ca8a2314421edc50480750a9e0aec67444eb8572457a100c8fd0402288c42b8a2e840332ac8538a2700ce184c8fb80b714421edc5178a0909d64a7c15d873f040147de4288a2ea14f06c4033846b0db60ae499390a68b3316645174cab83a6475a2ccc97311fa1664518858f253e1fa4384806703623ab4514459992e616642388a2d021e116447e8067036228a4248c0b91d5a124438145998b3214d44b988fd00ce06c447e8a2f0b1e28a47c88ead144e1c248bb87e90b5212ec36a8a328b3325cc6558599144228a435f86c923ed32ae4b986bf0d9232ac2cd8a21145247de2b4863b145a17bc515837911f933be2b38ceea00b0c6c18f87f48427156c10947f3a51e1fca7ddc6df10fe160c8024b6397122e5480a8b628cf31b5c33c4d058d7e3eea42ac5051a0a4422361c4a70792215426a86c323ed488631a88b49d6b057474c4d0b86e6342a53ccfcf14f23312653cd0f194e100c2008eb49a170d94685521f9f9e13ac667517d8dc212ec2c3917ca43b06e47c74aef90ae2bba8d2c4d300a636328b8ce3319a60dd47334f499e9238c284cc229044a15b48d24f5f961e14e45884d51a2e2426443f8d508a5314a47af5219803609dc39a521588da171a8f5cafb1a5a2bfa746d1eb06d63a32908d2211601483622c845508bd10be216839f085d1d7e3af92fb11ad482e95a84cd25fd48261d386a2a40b19bc6488e68a40739843368e62996332c46b54af195e22c12900c0230052328a27cc4ff09f2399a6c3c69b1f4a361a6cec4c123fa36728ffc51d03b147f643a88010d35213e42783609f9730cc7e58c52a3eb162c1d890ed273945869be8f42a1d70e8c84e4f39a66a42723d2c7a51e7132762f48587193941762ce88269b3318d42a74c9d904a42c2167cc9d0459037e04880df059e366264ec2bd046232727a8cd2308ad39b67368cd08cb33c9432c4e398d824172658cd7706ea328a5ffc4ff17fd2dae2f391ce91273d4470d46299c720a4a275d1610c5232c2049c0e50125120e36186bb21d5024e04984831125016e02d835b24ca13ac1158b6aa3d7333c1b68e3ca3cf14e499046598cb213da8eec15d09493b3e2ca8fd88b3f167c8ee4ea79c3a398c7308df710f237624e5c5f9139539b665a8cc119a621e465e4de59d4e3b447368de510f23b3a8f2c1b3036a23ba6decdc71b7234bc76e8dbca357392c73184791ca9131626290b09d774e6c75d511787fa0f9472a401d8ac200749cd4f93a22e25ea4e3c9c713b907d67c981f491a30dac70a421b85a6086c46851378d9e14cc32b4d8fa39a388a643ce4f07d6398a5b5c265190e015a59fcb3f16d5343622c8d8e90f308cc43c40c588c203122b4c6e31a19096e2b4825a890f024c2434d8d88e6363238cc4610e312df62928b7c9d571a2c7554db18c0a36c267fccff24b10cee1f3833a916b141c45a48078556201a7f3c7df09b50e367f38653071a1cd2273d13709ce3e5a803cec1200d3f564d18ae915b62bf47ea8b0e96c346ac7094b3f8572) (ReplayFast.packedGroup 6 0x15944ae80a50c16195422384d3011905d690a8f6a823b06ac0d681af11d504262b280e30b0e433a071c4bb0dc200dc868856509a6016c12c81091d721cd404680bd01c61b146ca40e38dc2161c98791930bd218bc2388c971b2249d408e403781c6066c6b186e1006e016c12c90d120ea161c98791931f7504262c3865505f24c3c8c98c9c80b743442b2901f25aa19548c98854806f038c0cb8d6303320e942c386e107420e541c681090aca0abc868856b039205d4113817b00b60a44145869f0c9e00da0bdc52b041505d632a82f926ce1a7a084c01b243244a439a405b855e18243708109273e05d48e18cf926260d7432a8fbd002a016a084c5f323e5038e4658d62814f082c15740a58b0e20944ae40898a16115a042c8251e5101be238931e806f1cf442681df1b2100667a1829d23ad004e01b80a700320044037810908e6029c00c906b228600dc3fe806f1d2e0044084841b083e0214043828505160a4404480130a163da41029379227a3632009d14308da02141ae8f7707ba405c16980e31d520af468780130752186c65b8de510f20292071c22d09a633ca052ce7719be39f473f85b1102902260538019006e3092037c0a70032450c01b8071014e0064148808900de072c1d1906b0116004401b8087096a10a40529317112a151a052d283215a1bcc247860307b501be03782ae8113029c00c8053a4a241aa00cc169014e0a1414580e307660224029817b05220ea499b810521aa3e2c834886517062e6c58982df0031014e082816902f60a1414580a705221ff40528f69040a3f1c029829f0156176214fd337053d014e07f817102d21ff401b884300a620bc8da429f9f161aac04483b3053e218c432d0a9240a480a431c54d1c26388c70e801907fa2c4a2a6c2e700ce103e4a2892c853f33347368cd307fa330a00ccdd11c26388c70e83fd0031029601b80ff014a00843fe816902e221a420790ea822f045c14f440f82d203fc0b887fd014a20aa173c2e71f6d038e05381710ffa05a407f8285051600dc02980a50041014e029924726e62132053c1c3014d03561b1909c814f073c14280d5047a092401b8397014e038a10dcfa70a9a44f20f5d00b1439036679281eb270903561228f77039e09241488245047a0a1405680d5074e03da06ac075006e03546d18dff197e38446e78e0f1bd221e41ee810901b23fac7f440d580ea00dc04c80d50436196416a8017117e34cc3fa8fc510c5035611788c507560e742078d8f10ca035403a8e6d1522106c8e581291102224a432c8650cda2d82462c22f006e23141ee8c2d027e0e6c6c788650cda426a462c0751cda3a9c6488fe91c4122de2a588958a4a2502432ce5307d60f9c71883ab1cc1218e6608dff1c3e388c0ff861b159a2abc48c8ffb1575207e3fa80128547107c86a40e381c60a8a40bd0d921a5205601386f08ffb0e9c623809907462bdc14886c70d820a2c34f8c3317a207bc18e831f18a630c460f8c35052e0b043378b5e8f9701d47d947c583de0c7418f831b186230d414b919d15191cfe7548c348d9b3a8c7428e810cd63a0a35fc467246d1a76068869982be19f61ff864d805a3dfa2f2c50d2371176628292fb0b36151a2e4c6cd0d7e1b2475945c580063efc85c45ab8b560ffc1fc8e568b5735cc1f88d748b4701fc866459b8c6e18bc759408d8aca0234115456b8bca3f5a25fc11d011912ce7fc87fc894716c48b142898512360a0a3c10f0356125c0a380ef0b55087e7ba844e80af006c007821f00ad00ee289841d0075121e79f8fe70ef9115e102889487a314941e7c50721f50f361fa815f00050d662058f96865f10fc9b5431780623a5a103c20700e90c3e302856a861b0c346938d0106e2347a186c30d06e60dd477b430d9da20ddc76441838a0e18d420c818326c10b6e7ef875685af01fc812903d205d0b2e0e1807485131b7c2a185450d3907960d19066830f1a2433e85e9232615220c1c6890cfa16e464940c3836a030a055c183214212fc18686a301560992060c9bf137226f469689b48157030485084d3097e0c340c08183207e34140c286e10156211c35081a11c721a8c75f818708e2110c0f2845684cb17cc43141e58be617c423a83591049076634d80e10ca2193c4254183861a030425f83a903090306060839501820e5c06090a109a61b8425f830d0306121c3504141a5660d2209fd1ad222e321a060c0c1061e428425f813f015a0b2a09fc58b01810386699869a818312cc85084d30dc212fc331815305120304070830d0c9a060c78482cb0346050409f85730742160c2c3873503b20a442e98285076a04147a7860904ca3f548d682d7239a0fac1fe8e4e83b31b8485084bf081610547dc40e18966030485084d3097e03840d1828b0305038614884b30182428426986e1097e198c0a9803d266e0e842e9828b0b0607dc08282850c9a0ed48be921d20e2038428c804303ca36f46c082d71e2e0b6c0ec8d451dba398a16dcd41046237520ecc3e5094a1eec3df87390efa076414b8dfd0dd234d216bcdeb1c2e384c70c84a31c39030625f81790752029471c86a3207e105416b8037103e115c40b925b06b2210c06042d7897e05e41d490a110ca1a8a165c6a3229a0ec2132c6e10b06161c39a826503be340c8be4279a19640f4889425d835a)) (q (ReplayFast.packedGroup 6 0x3322136c66b05b107f60fb807503f909ae33684be83fb09ac0fe81ff03f2370a135ccb3199e07ec0fe424f846e3c7211cc0a10a0a18c431585432736176c745421387fa35ea0b3c2d1149d027e24c8649027606bc3b9876d0e561da43f7816502ce11f423d867901a615ec04f42119436027453e41ef83624c8c84241e5842a0b4c0d084b2834f081475841a3834644ec4e482ad060d068e5b789f8833b04840ae800283032cfc4e389f082fb0ce4673411d823a49f47c940a1986602840d18c00814302840be8c4d146e2f540ce818118a607bc18f8fc7050a3114618861d02520a5c4e741a3814205f46268a3717aa06740c08c5303de048480281c30346069c30e8c451d96435462183dd1b91069e0be8c4d033a401418f831b146e070c5ea812103de0c744e78f99052e30d413f8c3083470c7c0ce831b21a607bc0e9831d034e0c8403c9197183e435c10889ae833b0604629817d189a028436086cb0c2618f47e38c01146e226c76590d517aa311c62183dd004a04842cb856b09fe11e46278399187d06060be8c4d0302028428480410e6d06060be8c4d014207bc18e831f0636010451b828721fe2f546188c450252257c14b89c51386070c1468aed05be30d20bec17d18620a1c0be8c31050a300486e8c4303de14740508c5309f6186c25183ef0fe21c5413f8c3522462f941d5839b075a23520bec0a102fa414c0be87fd03de0a5c0fd853501420c740ce81a3063e0c6c62990d90c362a5414590d5038630d484a8ea882fb07bc14b80a1180206040be8c5322ce22720c0cc0103de07ec29a821282fb14d405086c1063e1b2c85f8f6d188a187c09289ce814307bc18e819d03460c7c18d8c37014230cc0be8af717ca30c43fe8bd1052e300460f81e5066e314c1468c3505822d640e18ae51e220bac1768a3d16be1a4c0c041e580ea0792109c1d3063e082c4c38bd482fb028461b817d06ea2f520bec099186607bc18e819d03460c7c18d8213045e08e41278287051a30c40be8c3504d60a5c51f82df1479093e60080991866028429a8c3703de0c740ce81a30636314c86c861b08062274618827f02fa1cfa11ccc33014214d40f7831d063e0c6c1428291051630c462990d9186a0a5c30d8b5d05be2d9a109c0a10a6a01d4619831f0636084c60081c30522205a109c07501d630cc0508c3703de070c109828d04fe314c19b8c30842702640ce81a30471079605085351e2502861098449186e07bc18e831f0642313461a8c1f21da30fc050901f218e089c1128c4f17ca13c400d827d1862079414b8c32847305f4135820083cb08dc18e831f06362b9457382e105c60b5a050c321063a43b461f8c35186e07bc11781e50ffa2f94015807f0472054c05086fb0e021d443c187dd050a43d46188c33189e0a5c2ac83871e3a09b423b8c53082a310a11cc1e5186628dc7d9828503861f120f2c1e5146e30cc6008bd5024230d418e831b1102162c25d8e3883cb02b40f2421388920c740ce81a30636084c1ce8c4d186a313c11c824902fa162c1c681f70f9508e661a8c0118661b1c18e831f06361aac5ea812121ae0b9c9468325076608e486982010bd2131211cc1ef049e313c61a831d033a068c118823917ca0ebc4bc43b3863a0c844cc82df13610e761098449050a1ff40f7831d063e0c8418d8c3517ca30c411882c118660a5c5728b2112762d645ad81c3049e06d44588a8a84270834224857304261ff46ee8291050a30d462983b3186109ae2408c00842711246008c351866084c61890dd15ee0a1c6218f4518a5084e1068573186a3c4461b850103de0c7418f82c1052e0344572826b0d32092c3aa8c470e860e741098c3e88930a2c13f8c37051a3f2a19bc4031139075606880f282ab10fc880407b880600b419b85b301a211247c28ebd0c9a19a433287790efa06ac0aa87510fbe45748cc90b9021a40842fd87650ece1d8c3ae81950d720a6c03d855503a91b0e28086988c1708dc2ac807f1e3a40f49b8421384660b0404182128ad7034c3d2455d805200940168c9a8aa306bc885452b9952362c68683ff1de912fe22484df17fd12060ad8c3488af24ac0e18918889313fc2eb8fc11f090ece33684ff0ab6444c3ea87410ea216cc88a434fa3fa0ec219dc79923d9002603a90bf1af628dc6bb84fb229235c42d8834f082e35d41ee82031aba06f428e833b1af20e641d68d6f1a5200242ae8d5f047e02c4672433b86760e446b7438d8386283a16cc0d10b66450215ec50916f90a7e3708874853b11b4361426582e21ff4461425989021a4212bc67b21d1090e3088fa0845b053c32f82d882f712ec97a417588e610aa084c605106d029674692ac811b029407184bb0b0e00dc08483a109a602348f1871f088e4272046c0370742038c79c808c821343442b285871a461b8433d86cf048200dc2368471097602ac7bb85e1110e20b41218229203e15bc8f0855122de49440ba91a92045029605291c101c63bba052c0a501c61594114801523063bba052c6e10b0e00dc8688565014a08a480f86551aaa134c25f40a58b0e00dc86880a509a605ec12b81090caa209439a81e9097d04261d084bb0dc2161c01b90d10aca1a7c3678d5502123b648d2844882f702948e080e309761b842c389df05f23622052c265006d0236370858721a2) (ReplayFast.packedGroup 6 0x20561d48be680f30b1c03c83a10f960ea462a83a5102a140c413878d17ea0dc45fc83730d562f32413c3f726a920562638bed180e31a463583f326861e443df849f093b05841458c5a858f01e41d08395075231545f88c6518160b1c1d28c78858f2054337828b18b901e61d083950f960ea462a84c700f20b1c632840310550b1e62a83a90f960e541d08079093a13ec4138843093a13ec03c8827105d0afe263933e80f3132c2638bed17e2100c1d28f3f17ee1de43be87510f061efc1c483830702127c5f180790aa6057c1158beb057e0b1c8cc8be8893b213c4208bed17e22fe428283a51e7e2fdc3bc877d0f061efc1c4849d17c6198c8ab4841909e131c4208c6510570e9479f8c7910561df2427c403108710041d28c6a908320bc281878c905f131c1d2934326a231aa415c15d2699209e201878c902f131c5ec935317b5205626386e907fa4b3a3c6d3430f1a46323eeca3717991f2e1d48c55047e2f9c61083a118721f2c1fe83a518911f2e28187cb072a31023e5d35723191e5623886e310d91276263849c8d630ff42018c1088f71e543d883bb0d6211ea3cbc067075a4034096456d8ada160209ec87f0279152628386350a911b1636283971df91d9e166835b0c6e050c33047578eae1e5c8bc467599f219d41b88d0a8ceb19d41b6836b19f919d667a8eb6859b1a041ae412b926626dc3b3812b0fba2ce415582b5164a2a1c3028b4d0dba19d429a85430a8a0b345a892550bb6163c2d487eb0f961ff63ba91a0859b19d429a8b4d12661f7459c89b702560ad454382cd223619ca33ac7dd16722d3436e812b136e0aac592893303621d9c6db8b51102a2b6c17686730af61ff43b692bf0b9619d240ac9b702561f7459c82b503862a1a3fec767025626dc3ee8b3905562c9430286e30c751f767ae8766875f064c1d6412b82562ce43b387dd075e2d423eecb43126602e44db81b10ece019c1d687190e0a1c0c5a5871b0f2a2d3436a904322f242141a8810b00dd04ae49989b7036204ac19387730e12019c7568b4285b70ef4945412b8fba1dcc384876f0e360c8c49989b703622d343e5806701960b6c0c98099025603ac0ad8a3b0372423a3eec9b70f9e2d323b3cb4f126626dc85387668f972ce45968fad05c602ac5a8476786662ce2387c07512811be643d85338ada0d0a216ce0906da380a1edd0d5262d0e6657482ab13450b360e18ada803f007c2f990d483d317841cc401fa2ce007a0bed1a30ece35c41f38d7a8183434c030ca591279007e25d83a10d460a2c25d86e107421a6c32883a3003e07a41618517249a43547488f7d0d36193c32886a305f230f48b9866304fe0d3416680610182082a030c5190a62080c0be88411dc221bc9258f31127a019c030836f09f60b646f7434d83be0e72060c0351b0d007e37084bb0586145c00f83a1187a150c7be401f83d212ec16180ab249a145c37086630cca489432a801f0332069426a87371f8e0e8c1c883a105263f1c2a385250a4e14642a781f7244a0ee49bc8ecb073a0b34811817d127a1cbc04e8d2f1a6a34f41378d40803f0e8c1d08a370a2e151c29285270a321b8433286530caa153c0fb922507724de429a81e909760b0c055924d023a198c35182dd051609fc86a839d059a05f4925886f1e623b8439780cd069a048449e846d0182007c3f9927316f50d3601285250a4e49ec749833f085a0f6c06780f90e1e1c5437c87f100da136c060801f24e505f6869817c83d312ec161851707460e441d086a30dc21a6c7d29173187a07a4293921283d312ec3708db72392066408d918909aa11d4299834d03d20b3476042c38b1603da0dfc139058505f67088e0f1b9e380c6f484ff0b6606fc2ad817c8f8b32fc706836f1c051e9610081af035a248a3cccabf15662a9a3b3d1a307d2100472a459b9af6186c6bb40a18142166a06bc0a101ad176605085d8810b028404245e5814217923b2c0a11bcd060e0508182830f02840c3421f8142087a3b1c0a1109d037e05080de8eab028482e474381423aea00ec0a100391d06050913688870284221473f81423cca054c0a101511cf60508da68e6f02848c042598142096238fc0a123151bee05088aa8d9f0284757469181421a422e0c0a10b81120e05084828acf02842b346cb81423492363c0a11bc51b06050895c8d0b028434246b981423aaa347c0a10d1d0d7e050835e8d3302846ab4681814221a21a1c0a1068519f6050939a8cf30284340458181421602334c0a1270d1996050930e8cb7028492e45bf814216fa2dcc0a10b7118de05093128c6302848c9462b814220aa30fc0a11e95176e05088268b77028479a44cf81421b3a0d4c0a1035113160508d9e896712cc3da829e897f18d420488b4896702842688653053e464c2838f28891b42241e4848c82e302840b48fb102e221a2114c22903be21ea251c0a12242177c425448184ce172c7bd421387fe084a23ec0a1247216fa224c41d20390ece8ba8d2a875f06ec32d43ad8362404a1cec5bb20ad0e6e1a08ddd04010e660508886866f291c19b4387840602c219bc20115f22bc2192c0a10c6e33ba06cc23d048a07340e7827101b10c8666881211af10c7e0d591e8863b0ae4935431b8bc217c427b42d7899e134c21942d188de180c84442c181a219f213ecca321e2))))) (q (q (q (ReplayFast.packedGroup 6 0x31e4605934118e90996645881518f9090661c8391187201e41328c41008e414c601804709960e7c86a83dd0822205463f83c30f421e3c1c2838919160904615426598720e7c1d080471872414c03c8381181631e463e8c5d04ca1eec3cf83c921aa104463a4381808e30e48298079091a322c6088c610052056c11b8380891b011c61c905300f24d0c3c887bf091a30541328c04891b01e461c916710290fde35d848c87e7120c916834318510f261f483c282ff12b40a281b902fd0e069a18f3721c1099626381610ce21282103c291008d01e6023807905222f7a03cc0470996131c03c83dd040e2fb401683c917f60e545f8826517ea10245f983c30f421e8c3c7877d070213641a44265840e09945f643c9840e2fb4016807907ba011c3e387790f3e0f0c5f9840917ea09961b88bf9040e2fb41b987dc840f01e41ee804708222fcc1e187a10f1e0e445f8934507422fea03cc04700f22fdc103826517f2488431a86630bca2fec1e4801f17d90f2626383ff005a1404968426584ca2fbc1e4836717d90f2602390bb06de2f32132c265179a0dd486a8bec84cb081c03c8bf7008e42ec5f683ff11161de43cf83c317e6093e21f9134840f2fd41038bed0faa28dc5fa820717da0dcc5e64207808e42ec2898bcd06da2fbc78a800d06ee3c845fc407980f20e7c5f6407980f20fe42668bf4828315842dd4079873e2fb4016839317e20e941c18bfa808f011c0a0820700f20e7c5fb4079808e081c1278bdf00f22fec0a08c5508024cec1c88bf0849f081c023824f17e601e45fd814118aa0e7c8bd8bf6849f050420990d50281081e1d18141808e31541278141040e2fb463584010026301a103c141049e011c62a83fd0d62004c5fb4141849e099410380270792004c1278265040e009c1e4807918aa131c0a083f306e60da43c1879f26920e5c1fb8f3f18fa322c3be83890f7e30bc24f8153202d0fce1328207004e315428184ae828301e462a8c1102823052132c24f008e01e462a8bed18de0fcc6354207849e011c03c8c55040e2fb46378c6b04ca0fce99d839718c909961038bd7049e31ac0238bed18aa0fcc20083e718d2301c1328c66840f093c62a87d9040e0ff41f586b1104e2f6c63f8265a1060c5c026804b04c9081e3ec824f040e12740098c10893b01e41278c8b005a0e0c24e42078fb201e462a882b005a05045ee807918aa00b40a0882f191e081c60e802f205a31cc27386eb0c4520be0178c55005a050403c8367205a31ca415c7d900f23154420882f1056004c6078c15269645ec3dd8c0d0f060d9c9a28c090d02302a417c82f0fb1210e51b8bce90830dc4415882f946e004c5e7482b8026304a3eccc55049e011c03c8bfb17ee2f341fe917b26960f243dd802d0dd63ea45f084e721c62fbc1b891a717f11f561b88bf8893b0e5c63c41418a0605021fbcc550a060d243be87bf07064d2c63f8c7918e21a0464143c998aa140c023807917f62fdc0a0c14126950e0e8a79344849f011c1d38be6808f31541c184ff008e093c0158f7106921e343be87bf26960f2463a839318fd0f2662a8383008e093c01584ff06921df43df934b0f1a127463c83c907ed127662a8383008e093c27f878d072631021fbcc8306e2322451b837317b50f26340839318e20d9c1b48c89058f28dc5ed424f808e0e0c62a824f058e0f241c8839f18f219ac9a587c30f821c5c3f883f702ba3b2c63b918518f628dc5ec812300050fde12782c707220f24605841321a90f26163824f008e0e0c62a83c918ea4d243d087bd26960e7c63c43c987220b1e1278c5507063194163824f18ca011c1c1807918aa132c26483f718d619ac9a587bf0fb2305c6139145053e2edc1e48bb087ef093c3ea42c798ce45ec163424f808e31541c18c3909960e143c887bf26961e8c9a4824f073e3b2c63f424f873e132c1c287910f7e4d2c3d193490fbe13fc6418c7f21aa104c608860b18c209fc62b8c590c3a42e2023cc5507ba011c24e824f104e4354635424f893a0e0c62a83f710560e7c12787d587263192127c4cb0ab20e143c187d50516093c62d482b87ee20ac1fd839f180d20ae1cf8c6887ef13fc265840307ee303c417839318ee3c6c336882a905f08dc415c28b18bd1276266849c89cf132c26491da893b3124023c3dd18aa0ff41f38401093a011c86a8c66893b0fcc1fe83dd21aa31a2023c38318aa124c04c804721aa01e463186810761011e33584930132132c26390d5180e127425087bb0f7e1bac3c187d9182e309c023838518c9011e0238bd7062e0254145828500ea0b2c78290990406072c67f8262808f011c26584c906de0d5c636851f011230621c1c07909ce31bc8b38382902b01fc26584c7267a0afa1c1c07909ce31bc1c88c7d0a2e01fc03c84e718de315426584c707061e443d187bf269232049ac8c15057e0e7c64544e780f2139c6428371191e1f2e1b28c73234e0dcc5ee44e798aa140c03c84e718e61f2c640868118fa1e341fe84cd19151a0621f835d0126134c34047cb80f2315428183eb0f1a4d2463e87a307261df43748c8a89cf01e41b38c8f06d228dc5ee42c7872631aa03cc3a1187201e416383950f96315428188150f1a0f741f583fd074a1ac463f882b18e242dc21f84ed06c2139c444482b86ce0da464486ab17b5) (q (ReplayFast.packedGroup 6 0xe7c7bb810b2502276c0c2410ba6f20e841cf86a30a12151c29285270772499c1d1853502ce098c4328227040248344968b05163a2b8c0858156844f377476d8227270a030439789571a71098e22c8263034a11548e1804109e9059e1cf937907421a8c28485470772499c1d1804102ce123227ac34d109a040413b829282cf0e8429383a30a123f1c26882930c62059c27a834c82cf059c1cd420f841e167a2e0c9f317262ef48228bb689bb009414b812101a203e438684538e721d4426e908683e717040f9444f88a6113c08c8f208d0b272c4e785fd13fd0afe15f8e11073e0e8c1c88d371c0a359c3038e0b0d03226470342bf873e172c1d183a11ace0afc76d8d371c16383c13f8029080219ac0ae84ff06f237a215fc39107460e847088d67057e353c74a8029073e408c74e8d4d02ba438437f87df146e3b2c7508e9b0c322c8c735827f0d9a136a15fc39f1c2213fc1d18d671a6e382c702802902ba19ac15f4623851a35ea057c2f9015d17d658589a105722bea00cd1d703c600622dcc7730e120eb22d1c4031c5d083e93982b9041d167e4ec8b7a85bf0bb416f82b9170d15b670f88d11c351596298909c8ac301d484e453ba746265c15c8ab08a573f1c829863c8543078c15041e183c2045a248cb27220e26ca1c0c10f0362019c24842999d3e3e1a099c461021e06cc15585fd0f9e1dbc38d87ab053204ca0fac6ab055d024618a81390701016e02d8565044e19541298091002a003c8f781f50a564ac202dc6e100b514ae1298f4104150f9e1f3915889fb184c0fb854f03ee14ec03484e780ea333a26cc04b009a02a226bc56d1095132e1b48d6c8993005452644c78d0a076225fc4290b7e471a1fac5ab1ad60fd471544af991a351a250cd4706ee325224ed3350415086610c88a4891b34746658865040d12269de828d23510f8609080f8805f0e2c2444021805e3d040b781770c3e2dcc01043c9907611d2137cded1c5236e41378e24830718d43da93790772060a1e1c67b0d0e1cfa03dc2650346382c8c88e0516fe381a023c04700f50e4e023859e8713011c7964387808e3c8a1c2c0470e61055e02381568707011c85a4381808e1cca0cac04703290d7e02387d086af1a2c33f84ce83b31b7c0ec42bf8b463c9a132c8c721be4bda127c38725b5084e6868ca90a56084c6d2424188124402103c92d00ce26b20aac52511ba4daa03cc40902a9011e023807883234e344ac4047808e0ea40238c51040e0e5c6018c41005a0e0c1d383ff189101e603c8c38828320d42839109028213da07dc2051f4d01e61d1804783220e4c1038241008e01e4607837106ca0dcc6098c09234e2f3a03cc04722ee093c103824100f21adc26580fb02fe099414e8a5d17120afc5d64265840e03ec0bf804722ee090403c86b70996132452f8b8b057e2eca07dc0fb008e45dc0c8824100f21adc26584c7228a2e345dc8265057f056c0ae8fd906e2320a132c24f048201e47c2877d0f7e131c24f8ff5185501ce155807281f7064407d8395008e09046428371191d03ee023819104820e543e58c84808f093c0c880790482131c13280fb008e057424f87bb0f7e1e7c3be83c91f0a0e540c88c730d023202023c2070482011c60482bf179e0dd41e88c12858f14942a340fb80f209040c88207008e0e1407d8c13072a30547c283810ef103ee03c82410056132c26384c902ba127c3dd87c30f7e1bac38b877d231a135c1ab800501f509961278191048201e413282bf18e20d9c64483890dd60e543bc8f8519150afe268804700a2460c89a8f53225a0d7c2dc846d26b6194c2fa426597b609041328375191109960238bdb0a2a090431a85470a4a0da4638424f8482093c13283ff07da320c63f82bf18e20f0c120826507fe093c64183ed18fe0afc6388369058d0e26023836909ce2f6c8bf8c1a84cb093c1038241008e304460783e5181a0afc6048385182609943dd83818dd60da42738bcf22fe2ff215fc681032109960238207048230441278c0f07ba0d1c26392210cc61284246828d26d1093e10382bf0481064610382410322093c13282bf87f20fc4608426580f206441c093430f221efc127820704820afc1b9826510850e0612784590322081c1208079098e31e4605838902ba127c3df877d11160dcc63d8265946e205a127c191040e01e41208047098e093c63c8c0b18ee05741ff8381093e1efc3be888b1f0a31ec63e86350bca12fa127c191040e01e4120802b008e4d0c3c887bf07c2093c1c18265057e18d42f2854f0386176215fc24100f21e3427e820719120afc609424f8322081c12083dd093a30441f28c0d095e304c1ba8bcf06ce093c60444af832209041a384af008d12761ee819104820d1c02383ff07da31fc24e8c89095f488431a85e5076112760c8824106ea2f6c1b3824f18e10f86103824100f2320c60783ff057d064625481910996131c5d5419183220f821c4c20704820e2460543e18996131c25e8a608323011c2e586b30996131c0c886ad07c20b7434b8bbb0e5a27b21f0c3dd099a081c1208047093a303c1f08c0d0b7a0f641b88365002e304c7908c08893b090403c815b07f2317a246c20700f2056c0b08c1087ef1dd481443c3870a32221c4c3f918ed0a7614e86bd07ed0e161b3824084cb099460a4381898e) (ReplayFast.packedGroup 6 0x13bc2f484e9155a02ac50d899303562afc48b84ab1592125c09d8795158a117408785eb1f0605ec53e44ef89d22b3c4c981ab157e2ab40558a1b1daa02fc23486db01de1cc482c44e9a49a2b3a261c30314350c3e26184e88357245c187924d155a264c0d590a7017d06ae18784ef158a11b489c8199132602ac301931f26de4cd446691d716d606ac54944ef861e1cc403a8993249a118427780bf09e311cc66544efa08a2ab2187c30f06662ab2187c30f159e0c8c36b84ef1436126427886d709de286c48b81b506462ae405c89930e6244c438c80bf09b24712277c3231572245c85587311daa199a187c4b5061d13a60568638861f01d43988ccc835f0c1418585e9238a084418780750e623ac464a41ab94360c1455682dd03560aac1938773122e1c2450d81af157202e4064830b0421120615c8b8888c7017c20d8481025616540d180b709d2118c655845089d32e64428830689032b043a681a288c7118c4fc8bc107022eba231c2b913ea34b44f4441b92c623bc15c894a8833007c25d82fd23e90c7e20d908285b71064283818705b5086613f8752842f40c410b821885ef1aec52b42db8c6a3d842a442d18b2a4afa153c2f7270a09c491581e31e0619742314131877a03ac27440fd935203f458a892907022c2207ec9a901fa0c0c58080fd094e0a9c58d40fd840203f458e8333160248440988aeb05560b4435f8b0e85a30b6c814876d0fde1dcc3b4872b093213bc94581650b960ef4075846d085d04c607e8b1d04020ccc58090290ee61da408d831f1636120423782d10261120607e8b1d04020ccc58090290eda1fbc3b587610ee61cac58791fb09010c7e07e8b1d04020ccc58082b9249e2c3c23682791e76477c58c42db84f22c62098cf3b05b62c6207ec0fd0bd21e5207ecb1b02622c3c07e8b01054f429c494413196360804077846902622bac159831f0e361dbc2a8924d160104c63708b1b0b4608040d5814b249a2c043458b79054e0cac24b876f16321c6c09842a794961e120a5c65523de0a9c3a584cf02964a92098c11b163611a410080ef0dc2168c32984cf0b1e24a40988a7d1dca0a9456f81d3100a3d943b5924d16020ae42a8431f85660c7a2d1c2010c1e180c5758b1b0566493458085510ede1c6c37a89288903080458e849b16021b5c90881af15ea0c443258fb5214a120433b450f940644944d544d988e61362278c4f10a1e168c5558ac9122a0bbc3a48ab68b4709e45548913158a3bc43a48ab48a1f285c13c8a1889e32b2c13c8ac689b3181490d44c9a4da01d2262c8350b010a6e73385a31aed075e0eb829a890f1fc438a819c88a7034414b845288ab19ac79e444395aa2b8c1718ad6883b38bc6b58e331b7222746f643b580ce2d941d6438188c20e020f3c00d03cd0c7636e8454862f107426c42cb801a132214ec1b30639013e0d0804e84f311b414e42538516188a127c07514f105a603a921e82a30ed46c44147a0f610ca084c23504f10076278801c81ff100c24340e588ba051a070c6df01c1037e22184c4809f065c06f402f851600bc165824e806302e45d6402f80ea070c8418285052201d40e58031062e014420d91e3009e005c00a92fb0b1a1964017815109a6187a027c29100ea08240e591050dc23622018d083052200c407f804f236a01d420d8051002a041418180ab04a607dc2b981b90c5605140b481c30bb2418c072842d0a1e0a1430981091faa09ec137864306ce3c3c70f46439c6e36ec7208d311bdd143e23a91d7034636047af8e0c84a7107c287424f9e82093c12945a78d1e4aac2ec862f0d9515ae3218a0e85f70fbc2b541e5932e246c55e8381158d02fe0f28a7f017e49345688995159a246455d81b11d9a15ec2d341e5a5d202fe55781e5015628740d78acd0dba02fc0f280ab143a2abc17582e114fe0bf455041e5955e2b4439f81e505da4e648408a7e84ef406c95f41e5955e2b3436e8995036602fe1958aaf159a1b7448c8ffd1575028e0f282fb04ee02fc0518d7e8e7f2b4450e8acd155e0bbc48c8749157507be03393d9032607ba399c9930a722652398cde113251cb681482ef209a1c8a31cc30925010e4e2e586d50a6a0e4c2fb86388dff1dc43f2876b1eca1dcc38486dd0b2a20147ac905f0eed07c641681f08dd7072401982ae8cb34bec8ab86588d9b06d40d889e28d7729bc15c897e8d6f4e343a945db8c0a15142ed46b3925a26b458e8aef163d1ac636f887f099d05de302883e82df0054006817702de187a356c0d1184509ee6c0828d1dc2360414586ad074209fc13d46ad874a3b8234bc45911050a262f482888d171b6c36c8b008d131b5c9b2904e8cc31b4c3fc86768c6701ac47c40358746435401a8407082e107c1c890f28adb2c5c4d5892b08be0e045854035806a28dc2b641fb8c661a2476140058ea21ce414b81fb22d600148ff44ed884a42f2054c405216e13b48df90c300aa02a226cc635079e007c7b0441b883613621adc43f06b518c628582c6885b0f7497f8fa3027d06a60e1854e82e710b465f416b82d605cc0d444a788e2220a14ec4a70539167e23990d489eb1984318448d87ae475c86d44558db61b5c5e543cd863216541c3426388e642b2113c3fb079a19bc67b41678fe2136a072c0e5240d055e6848a808217153c51b81c30746))) (q (q (ReplayFast.packedGroup 6 0x3d4484b8f61033e06640d286b901561b84258903b0e6e0454928807b076210648a2839a80f70e5c877807a822b18d46cc83d10a0e4de41158f51022a046441c41098212047e0c183cf045618d40b180ab037241cc26884f5228e0e5c0bf4109866611642e585350212047408f910f057227bc4da8efb13d5047e4a48b37171e1edc4ee4109823e0bcc199863508b2141c2e58535023a1344332864502120334248893d0db2164c18c87b70d0a0e1a084c625221e1ffc17887e502110bce1e785270c6a4de428382712279047e199863508b2172c29a8475023a047c36c81090fc61fac3fd87750c4217e42f982f3129a2cec3db89e085e73f842758880823f0bc436d910f023e0ae42fc89fc823f18844018775065a047c19542f1973a2cf419d89e285d338746ff86a9034504262c9810885c302e42c98f631fd908ae11582db83863662115c5bd0c6a10242838ec31b3208449bc81830d720b6c25985c7272a1054430801b030a08ac1cd42db9b3218d420485071d86084416d84b327290b6e0558010856727c40778a6482c710840558f60823f1aec1708b850572275a084c6d90b51031618389d505c225f2061c4ff02110196752863d25061ac47d2403193ee00c40d5806506662e5a018c0c517020acc5cb89f702c61b8c0618a6712c2070c07e809d00ce047c5e286730ee61c24018411f8bd2195417c92c11aa503160618a67038603f415989f702c6258404e811f178a17a43ca8bbf018a2eb2159cf5d02c727dc0e180fd05662584199806712c22e5c33987730e12030c533809d0061047e4b08b970ce61dcc384872b0186299c04e82f1035a04e40b18031023e21dc5d642b3978a49341598b96856f15149d040c393ee25840618bbf07022eb2061c4a70606030c5cb42b393ee030e4b090a71785019615a83230186299c03282b705661c1c3b891d48187258415a81b501562f1436b80c306590ade4b087cd1759019615a8961036a0194383877120520c9c2a8832d178a0b741708bc30da24dfc5c0406592c2019406342b392c22e5c5e2809d161e0bf45c082e11fa6030e5d687730e121f32018cb970062030a144c6df0bd20a240dd92c0853b29ec4164225866e465468842038af60c820fdc509058d06ee328864f109634ca0c3c1bb1eb505e60bc806b00d223ba0bcc91100ce263a0a4c3a11dfd03ce03a9317119a2502067c1791dbd01e62d583f51c59001e10187170006100c01681d5000e37f40a480f3019e0fb41fc829d03f601e47398cd906ea0b6c73b4079805a1c5c0ea829d00060f741fc83ed01e6033c0a48007080637f40fd939508fe16f403c8cdb0a2a0dd473d8225030e4d82112d23b0b7501e603c82db08d107ee73c8cdd1cea01e41b48e6e800f0a1c38b8003000e03ac1a392b4800f1c5c00180eb068e21f41018149005a1c5c07980070006100c1ee829d0e020d1c1eb843f03f6089411e8245154612340448d0e844b0d1c758909c83f7100c1128e6904fe07ea112c3a51cc5080e0a4807483f7388c6a58237205d052601687170006100c0ea80eb068e0adc15981491bfa21f420183dd07ae10fc242414985660ba415b802d0e2e03cc067800307da0f7414e81d5050e37cc1469395050e4d8c0a48deb272a4d8c6e681fb0156070c10082331bee1a4c6fd41fb8a2a3b0c9c081c305cd052688084410a2a00cc10185bd097201e49ca81c321da49241128a4f0e8200540fd8148856700b438b800307f20754075834705650ba615b802d0e2e000c1fc840303aa0d1c179830d05ea0dd417442f5850e39ea179c717000600b40ea80f3056e0bcc06783ed050e0bd403c846988d2335c66f446986d20dd473842f599b20dd473b42f387da100c1ee80eb1bfa0bcc6d783751a2d0bce1a383d7087e343a15bc209005a1c5c0ea829d0006100c15b82f306d2100c075834705ea3904292835b10f90bd61e88183050e39ba179ccd303060a1c66e42e9850e336a15bc34701d60fe4159d3c925690a761ff80028473267c471862d13410846108823903864bea11cd1090bbe0502108c5e50b1608e20d7c97b056e25c20d5c211053a06bc4c981ab157e0ba450d82f5092e2a4c27480bf0b9a11a42fd82f305662b2426186490cc113a64c984971526043417a82e914364c9455691c50d2e06bc4c986d70e62402224bc2f505d2286c14e81af122e3ddc55686d7092e2a7c32584c309d23b5430284ef0b9619dc3fe880e89df1b8c31d8a370e6212f467844e9835e192c14e8f77155a1b5c48b8993036206ac55f87e70eda1fbc33b86fd0b9602fc30286e30c7628dc3988ce0898706bc0d58abf092a13cc56442f5835e0bd455682e3153e125e174908114350bd617484c285e706bc48b8993036206ac55f8f2f01d64192174c1af132606ac55f82f505de0ba45568a9f05e62a4c9228d13017d0bd6199829d132606ac55f80ef1ad206bc55682f5153e1cb409d8ac910ce47146ff42f5835e264c0d58abf155a493c05f86d702a64944444849b01de22bc8e2803d10610a760d7899303562afc108830106120bd45568a1b153e04e43964211866603f40d78917155a19cc3b987091326245c55c80b9075906be48b8993036206ac55f8acf0156286c07784e9155a125c16e82f906162a7c108813902c61c943b6829d064e06bc05f4497959e) (ReplayFast.packedGroup 6 0x144104929d08e60ccc204803325c214540fb805f050e178c08b826f097224f406683670a7205ba015c075041200cc0388051253a133474c800505223bac970800903ee3ea4143802b04ca00c429b828d04de0d9c6f7869d1c2900ae7d4803300e200146cd807500a2082494e8287022e133414892e1009609049ca833309a2134c2b480df0c3e12240e186c5010d0026019807100a201d41048009253a133403a820900660014038805100120a4471780431f52397c02482091cbe38bc01a8e65072a00aa01ac5011aee3f7401a404985220a341d48e1f1aee39940af8501006b0b0401a402b8412391c72f8e2f253a38f419c8dc3037a3c041d8802b00fe00bc6bb8fdd07fe1ab401ac2871bf10026019807100a201d41048e3d06723ea46e181bd000a010c1d083a3073e0e4482986071a8e399472f8e471aee3944014855907a1001603a820906d600142668e5f006a145c1d1839105460024765906d1a8d00d6019807106d6134c30f800500ea08242668e5f066600d40288e3d1f52370c7068e6703ee38bc1fe83c308da38bc72f8e6700921de439c8da9052a0a5c6fc82850862024c27040499e7e1ba46bb80131a8d00d6019807100a201d410480051c7a3ea46e1851f037a399c1b5804d1b3605342668e991c5e140c8fc86131c7a0ce473386e300de1bb43488e51039616c41f38ced223e1fb2002c36b006601c4028804d00ea08246cd8f411f5200147018e410c3600d40bb91f91a66053419984cd1c4a1b8c03786ed09a618ec348861f0bfe190c0e182c9050a19a40278e1521624234112403580ea072c019807106d6134c30f813700a200147018e410c360ccc01a8049109200cc03880511f5236ec28e81bd09f6380c30d8c3b009a010c03a81f700be41f40b7829523ae13241cb91ff0bee154c39c873b0fa6150412d81810dba4e0c0da89f111762ed43e4810f0b5e0e220c0c9e517220e045cf416fa0fa0334248818120064e0c3ce8b6713ca06c41c24049806601c402880051c06390430d804d1f52017c364858f054a0ccc01a80cd030202e49c183bb13ca1e7438583ac800b0ccc1b5803300e201d41048f411f5200140bb84cd0092053637690d48093082469983671c02014410481f70386072c0a6816f051609fc024414d9d320d9c71984fb1b72184c70990b10cde060c6f6828508d24bfc0af84db0fda1fc439c87152206000c155814d21562e6a002c36706d600cc03880751f5211fc7008e330c3600d42668209009a01447008e33038613ec30d8db91d32001433180ab0306450c6f68f0104fe03041f184c8800b38cc27d8e010c3636e422c81c305be045c6f680cd21a600140c187ed0af642e4718802f25950b7e13f8e130cde2ea45038bcb163e1b747fb82df04e22dd201ac36b006601c4028804d00ea08240fb8d9b1e823ea449e8457022e13240f08271099a0f8c4a2803488ff0dac03a82091b363d041d0851721aa0e8c1cf839108fe0a8c0048ecb08da007c24b8485127a25bc0f08864892f49c430d848d9caa398c44c8e4a890b121443282dd092e0d4c2468bc6892f07840c0448d86a61d245cf4485940e2ef41c08bc886d700cc038805100ea08247d4929d20b618fc1d090d507460e7c1c883dd0666007c2578485091a0dac72d8e5d1cae1c4c721866b082625bc5d48bbd179635cc3058748891b017c1f6896f17522ef47c88bca890b017c7208e3b1c7e19ac4b78ba9177a4e0c5e5447f85460afa234c0091dd5012697f841d1e0201241b3846886e340ac95a841d08fe00b46b983711aed11fe23f8d771b86396473381c11bf111fe1b88ee91ae511a66dd8d6d1c8222746f7445d8c3619ac07f41458372051425683092715110615a8fc2887f11747aa4419942a1e6220ac1290c210fd66e28dc70cd637021f6ce651cce19ac72f414d829a296a1ebc0070f010c660da831887a301fc06990610f590f3e21790d4842737ec69a82351b9907ae2198213034506be0d78f5703d50f0e23a91d7034500d601a92e48773072c142913c83c320e413f81e0872f3d0445242179286255415588f8838f11cc8b641c5838a071c0ed8216832b04e40ca43878d7a1104348437ba3ae0f5c3a9434d8b763f6a19dd09d0b022502195c52526d611bc2a343218a0a150c317875485eb0bd498b4319a51e169218bc27b0752383a186c49d21390bf63a9821a85eb11bc06a42f3a7121fd2178c3771c110ba636e868b16050b6e29c853d017d09ae05f846b132108ae29185210d964bea10fc6150c2e186c1c341838b6600142e8417f9fca24320b1c40304d505361558a4480cb1b7c032411f9bfe40e469b41198ca6053208ac0570a0e4de48648411043d04261e192fa8117015c7c4407b8116424202bcd9900f60f3c29381830a0e18d4912822b062e084426884d30cca0b6c0848057215e195440088b507621084839909082130b6c03d83cf1b32141c31a922507724de41a6407b879e149c31a93790a0e01ec143913c80f718d408488b508da0ccc03d84590a6a047c08e893720fa045450189f113fe40544e74115a0fa019c1d687050e361e1c1bd88db1fe20d4c0c041098c6a3664283818304221ae481d80ab00f60ccc9bc822b062e17cc1e481c31d520ba203dc3331b32060c2838635244a4de41e7822b062e0f44108810908da)) (q (ReplayFast.packedGroup 6 0x1e443df9346832b09241d0832f084a104c0028377199a06546644249884e001466983771ccd06561ee8619084e13e433585b10b9e1fb43cf841f0c7e0e440ca8435078a0f0423c82851be109062508d42847b14a438f833480f30e7c1c88ecb0919005e03c8da1002d086e412857080f3070c1d1807881b30cfc82d863f140d01e603c80d904920cbc00b83dd047a004c117821b1af619b46af855b1ad609040138245800a328a120c5010481086e1178249048a08f400b807901b20e9c197821b09be156c6e98ddf1bb20dae01686f08437219419783dd043638cc280802d04833d1c3e3421b800a0cbc1ee84ff17fe38b4661815f0afe1f6c38a80030242380206cc249065e08f41228013045e35a47118dd10ab60e8c70983a710ca2ffa062c3a31dfd01e600283a3002e12d4124832f048a02b47bb85ef050e1454009803b0fea036410d856b1dfd00ee7058dff1ace37a470080d10d85005e1b5807900ae005c01882451eee09241978013000a00ec77f8cb1213a13341a891bd02be19c40568a6b14a6240452e933505120f0c3ab4079802e09141b5823d0026001486a807901560904062889284830a1c7d740c5800a0cfc0624079800a005c122836b047a004c143807904824f2c19f889e84833ddc52483a722a901e686a8005048a224a00bc013070a005c86a8078802f0e141b5801300ae001401d8265070e11c4120801706ba42721c3c36b0076001402b82450a2a09247618d050dc21a3439e909c870b13341d58005262e0dac28a81c3116d0dae1228f7706d609241229209074e21944b289fb03862e6c03a844115850dae86a8013074e4bfa1b3c23719290d5e6a08c9506d2259c0548d3c865f0bec0028cd085f7089c17d8e310a2e0a8c9ac8e5b06ee0db47328e3f02ab05540fd42fb80be0d1c013837306ea424c72d8e6500ae0cbc7348e530a060fac2d883490efa1f7c87c8630844f0bec72d8d79000a33441bb8e6506e638c41cf8e6106da38fc0fd861307460e446a48e491c1e048401290d5011222646e28e53082239a411381c11c4209fc6fd42fb9af200146688e0f024200941ab8ecb1192226c7298e691cc20bec23c83911c910d5e6bc8e0f000a3d2473280571cd2424c2928e3119a2048475e80d306b6394a1a6c057087103ee28580fa867318dc84e4331921a01ac47543259b5a327a05ac0b5019506060c089528633103c4a2892105c6248a18acf0b103d0bc6178826a80170e8411783150a0a4bec2a385c925e61b8c8138563045e220c371886d22ae4bcc19990630ae60e9418b90690856065c0cd848f0016471c0958d110062459449f85951f3e02dc7868b9a862b08bc97d929d23364c5a17ec47126d50a9603a8cbe84d7001465f425b851633020ddc04704fe33520cac0050c620d8c0fe820b04d5043e23387b2819f14e436c846b019e1fac4018626819f1c2c39083ad03264212043c08709760632043c10f08e6007c144830b015617a436f84bb032a033c92880870b4e0d3a043c4bb021e11c431784590512021c29a82dd0bd21b7c0dd81d904b615cc33e84c50642163c90782a5063227144f08ed313b90a964fe89cd1da627ba0cac10f08e60a24043801f05ba17a4905818f80620c1c3a489e8831b17a40708d3323f21ac2043c087021f17a425d8064810f02ac93e8471010e043c52a838114a1043e22c847101560a2416e810f0e0e1dc47f08a6d0702298a087c06705120b7440380ab075a3ab43bb819314c6290451c83311b6e284c0ca920f0539021e239845900ce02ac93e828905ba021c185809101de043c1d680c70326027407e92971fa23f8a087c7050e0e1c6c3b892971fc2063412e80fc812300c436e87491fe62c1a043c0870172063c239806705120b74185809104ba2bea048c0ef1711021e239847108b202ac93e828905ba0eb4383877105f20c2c15280ef006205345ca8b77010e043c04842a580ce0a940c6810f04ba2bfa0bec42d0a5605f2144c28905fa17a469991f90d62360a17ec5e905fa12ec35142fda55e1b7c18a862f099e194c45093810bd2184c3318075119a141433c882908e61e5400f85c3085a05e49518f791992330454884db05fa1fc414287151f5604dc8918c94862b17a436f832509ca0c5430043258bd2354218ac50511590af694c873284b70d5c12d40e38b16038a015c4c10055055615e81548213084408442df8d920e1a164c5131e55079e00a81e6857b0af40fd42bf839a1baa02dd0110dc208fc02d409f85de027a152c1b10f2d09be0c2839a808f13fc02341698a9e05a212dc6cb098d08963178324841320b41ce41bd871a0cda00ec55f003906562a185da82c708dc0b1418381821cbc869820f05ca32620bbc6870cf64db418d416f832e122a0a6c33315f904de65184cb1ad5045e055924d03921cbc6ac88368213120c41a834d0b76042206fc0ab249a06bc04e8d5a812714341f94087a18a02744a54071800a0f6a00cc05100320d8a028c0050415013e2c9929e809b11b4219404b8b661a948ae404992e242044c44043975e12044f4403588e6153a019c315032900ae2f3806480133ad478040059f5200cc03a80710412001400490d507460e7c82988c9057e0ccc8b68489050e045a004c009000a00cc03880751b363ea4015805104124a74269861f026e) (ReplayFast.packedGroup 6 0x350c72b828b04fe13fc6b98df5005205741bc4061897600242f986e10d361944327829f277202ac117801f00c20ec41c7828b0036051a030c0110026051a021c005067d002611780090bd21794002804303d2029a021c0090be60024002822f0752120c28685e90bca0e8437084750b061b046918177063608f492b856080130ea41d08663011a482c0048d67074a38047088e0b1a6e47749598f3e8013023411783a9066602ac1d280090086153c76a81af05b63b12021c18d051208ac9544009874a160c1d0920b06660024032818d08e60c84425920f010e24fa004c587074a0e542c1822f07521b84055804300c2356441d8609224e052c004819f03320694089901f012e07843674061866608bc03091a90d1e49c2004c22f0666161c2c186e101564704004872f1ab2076c907814b041100261d0822f06821a3c004859a808708bc19983a50742482c1d485730156010c8f9846d018206048e080cd01b60d04347874d00c23c0206dc2f714ca18b448140cd866602ac11782dd05d63aa44678116808741bc20d8031008629a45cc82eb1ff503062c383a5072a160c11783a9074202ac199811d0dc215cc8f9846d0862060423e84f7018246a4066849105ba0b42060c60903c6067c3af816c811b1b84075808d074a13540cb8f9d045e0ea4060827b0dc210e41d284d5033214441d083330156160c0328609041e24f4030872f05ca04e46a18d3b06e60972060c7351e8200da046c22f075200bc060808d04f50306017822f0752160c1ca8587011a030411783a9066602ac14582851ed200f410282891f5e401c06d820f127a03343978e8909210306117808d0b060e8419980ab027a259c84e80df01820a140c883b881931334653408b81560c0c04580c903ca25bc5e58ba9042e04bc5de4217856a0aac05f8b75042e2ef213ec53503a6014210bc96f00ce06c41c08ead17921c0c77291d71eca46ec5ab41e58192022c18180ab03ca2e9c4aa87b710ae2d045b480cf0a763b942e0838117410796055808b063a03240f290a712d907960d982b9065a05f623591e68193022c18181b9015628144f388f9140e1b740da89f3097a410469680b9009e1d24097899714021fa416e82ad0e124c6c4e880c90c1e02648939070811742ac05581e5011627ec093c06712c9022e0f2805f060602ac093817d00ce119c4aa896d1c1206cc3e78471099a1dbc4b48e0b0e3610dc21f835101d610043e2808b1c2105f650289e711f204bc4f9412783ca05f409381e502fa0c0c05581c311f2279c5028883094e11644f98a010b261d24769854d054e2742093c05f060602ac093806712aa25b410b86dd03860a9c4968319128e3f843b587711eca1f944ad92a10b2624e414085a883cb05f485581e5000a32fc1c48467199611c42668ccd21aa330c19483ff07ca09f21c4d0ab060602ac5cd82ab16e202ac85582a717060c0c5cd80310dba25948f281c316263bcc996432999a6330c7cd83fd2091079600290ab02fa079429a856900a2435406a41e58156281447c830313ce3e444f9417d860602ac0f2817d140a279c47c86dd036a41044f9417d81560c0c03a81e5071232fc6d1860506521b8c85582b5174e2e6c29e8467028a139c66588a100ae11c426683d302f9079603a90ab01562b0c4cb891b08ce019c665847103c90ca6181843908e2116403a80ab099a07941c48cbf1b4614b47be909d0112142c1948f691d62461a1c4c0690c650cf605691b0857b334c6518f3f198509267ec83930ed5065616d81aa830b485c7044129873e0e4407ac3a1065e06146a28d3f07d211e407a88c91a9622443d087bd268d03d60c28d451a7e04a41de80050a2e010407591d901ea0d0414690fc81eb11e41f4802501a603d438887bd093d0616094802501d60e841978249113205741f482bd119206542f485ef051a061470b867114d50af672584ff08a909260948e4500fe092486a88c907ba01e4069833d0112382c8078dc0849304a472b82491cbe0014020807901b24072124c3bd06da055471d419582522264721819503f60db471a41959c860ddc7234129800a333464a8899198d036629a916d084e0cfc1d0832f07460364211828d0be6070c93f83410a1e14e44bf40d98bde0af203cc129000a0e8419784f921aa0f741c480d905460e8c20380791a9632546a084451a5101e600282a3073e06541c883a1065e01e430d824880f30a8c03c8d7a8493480433582491ade35c42ac85b10f5a3c7c78342498cd6115426d8487199106567318ccd1aea111472740d98c7e416c0ca80050746350c72e90d507420cbc1cf82491cae236420980d9067e35cc055815d1301065686a83a1000a11641d1839f071a0654052438d88b20f7419784f9067e0ddc6698c95199a328c900866b05b203648e7827f19790e261cf90d51c160e2470482a307460e442038d671a6e1a04702438986ee09aa1c3ccd30cd63332178ce410cd638ea094ce0d025243541d0832f09f200146678e6707ba107c20b84071aee0fb472f8e510242009416c915b1bf209fc70f4129873e3834002863f20b60e846678e5902520fb400f8a068493395c3358e4d0b620f741c882f11c863c1c2ac8976832b107c0098005048209241d0832f084a104c1ee81951cbe39441c283911c8d0e162ac84790f5a)))) (q (q (ReplayFast.packedGroup 6 0xdd41b7843b1c4902560ff819480f701fc661406180f6018413f807e80c3018403d8095065d02a613f8df8812b01e42ae827f011a3e143c0871722960dd46fc407f997a29d4669407b865e13e403c8cc31c5e34ec719802304fe186c6f690b90fe20a2c38a8d6b0242452a030c12100520014661827f197a29d41468cd280bf0914014803b00be012e6588631026d010e4648078807700ec021828d2701010e002803b045e0084197828d1bba0a1c76d85150bd2015c0218f7d1e32003402581fd0ea606ac2bd8da28097177c010805703e2159437c4043845e008401d8ddd00ae07241058043012a008401d84490669010e9528533045100ee00080210b3e0014197803b04fe44bc057828506d2010c7bc81371c2a058c69e4043865e00ec13f80af1db60a14010804308de482c00480310406049a021cddd004208bc8e0856f066900ee197804b008638446a58dfd046e388c129828b01a201fc7198d4b0a02048401d809d24161932025c0210052145c6d982928087184c1978021008644bc7008ded051635ac82380d100f60184025841d0fe23ea438a83e1198501ee1458d6b1c0234ec27f8613045e1aac66181210076027490585c48087184c1978021045e010c355807b07fa0fac20180b101520b7411b8357052502a611786ab01b6482c1458e190152385206dc35106d2096c09b40b181b64bfa03dc4ff0042012c3f8877f1f0a0d240138c94809713fc025404389fe184c010806100861df43ef804ba172136c2ea857b0cd600c42028df680873e14046402181be008414880431a8601ec6b9402180420a2c02180b0804308bc06f86ab067e010c6a180b11cba35cc90080c100423b1c71592b500960f5c1a440df80860014058828d019b01e498b40c1851a000400540b19a8608bc83c8e1b065e08c46eb8005006d016e117912f1c263c5c058805a811b00144b340618ae6482c046920b00c20ff406d80c1019a0c7c14580ae81b7351414582371c390336905857306ea3be41458e1e8183010c6a182370516386a057c36719810236145912e80ff00146694061800a45c2021c06100861164000800b000a0cbc046807f258e0a2c11b8892811b0184002800108b2002c197808d0a16010c01490d507220e7c76d8f7707ba49fc0578c95082a34e2057c2371ad2388c70b8e1d26b20e1470c408d80f24a2203fcca306e635aa030c04308b2000411782911a5201841978237051a35a2030c71d03ee0a44199901109060a3414382d5236206f46b4404388b20004021800b011a010c03080eb08b2000419782370076027403f80a70052428c9138008814f000495a91b300110236092812304d5010e075845900861164030807b011a029c1d08029000a036477c8e1e814f1164030807b014d023622c806100f6023419783a1014f0014944408d80c2000411b803b001202741fc807f051a4ef41cf8e1280f708bc38e80eb04221aac197823700f501fe4c1857b12fd01ee14682bf11260e441cf90c9082243ca030c459000208bc030843900f6001401482411bba01fc0948d4109460b2203fc06100f600a469c8d37024a0cbc0008d4b1eee0fec308927f001101ee00292c680c31164000822f20c64bec0058141000a0902025c00102b602740ac815d11f223d401d833304ee23aa01dc8f90af623d2014c00500430e441cf832f051a01e428490d504fe0a2c1ee8021067e3b2c2cf90230a8e146401482531aea35bc6948d7109fe474c8b4402981ea04846644021a1aa0f74146828b04fe0e7c197802100524c2c7088d3716a637a427f920106f100a6197839f051a01e4117828b1efa081486a83dd004209fc0148ccd197a334c6598297009500a61cf8391065e0a3403c822f05163df410290d507ba008407a827f004a00a47278df71b82398c20381c109fe236416c4029865e0e7c1c8828d00f208bc1458f7d040a43541ee802104fe00a42bd83f50cd6214c7258dfd0076352a014c39f07220cbc1468079045e0a2c7be820521aa0f7401080f504fe000450288590af200a47258dfd1a96371c01dc07f227d00a601283dd05b237cc69a8407033a00a438a861d02cd008613f800104a635d46b28d2909fe19ac8a888f90fe202743e084a4801327ec2bd80308003018486a84bb0012290c00484bb000208bc0108d2b0012493425d80ab05f2195481f80af06823b6c929872e80433774146827f0119000603084bb00120cbc055822f0022014c00085e90be217847b38287051a405c848807b249a00ec81f8d050232086c1ec82650542068a000c4bb00121a8c11780ab00c2014c0089143065e029c13f909100f600e408c83d5000200841b0910d09c61494298820b03a1000697f8e551af646ac7198e4b1bfa16dc00083c68043018411780ab0022029c00484bb00a6424408c83d500f61a8c13f832f25fe00c42bc866323a6175c3f687f10f3e1dfc0108e2d1c4e35ac4488e28804308bc79f8021026d029e05384bb00121a8c182822f0156018402992ff1f4a450c197827f21223d0c08c80c11dda07ac8f88e0b1ace380470885ad06d503067a18f4d08e2068c95140a7815608bc84880a7088e134c32d40a789760024351827f1e8645cc055822f2122463c8738fa500c2014c776843906e2072c163408d9e62084c7738ee114ea492a014c32f1cba) (q (ReplayFast.packedGroup 6 0x61200ec01d00160a2400486e10c120f247f7401d80160a24013400b8016162c000800b06660e8434a82dd003a0a2c905401d815608040048afd134624940338090801b03f44d18b11019e2492005c0090dc202ac00f802d0072007c00486e1001a17a40328471001500369268021003a00e400f800d00121b848eb847500160a0c22d4039803e4934010800d001200c401c83c30346118c2968940807317a40ec82191521008600486e10156007c01680210bd207640c68a3719c605e465f40218012007c01c8031249a007c0558009061600e4010892512962404477896302fa431201cc03b1acd00866b3800905ba493400f8021007200ee1468d928073063c0678b98805b0c2c147805324a20d3a010c6dd05ba02ac926811d064e00247fe802105662eba010cffd02fa479c23289e8801b0b74006828d003e4934370869b0c9e076414f8009015603dc01681df004100b6000842d040203f40958afd1ebe3b3a00ec30b000d003600e80090dc23c2c01685e90cfe1ae434c81ed001a4074926881e805b1b840c3801d0dc21a6c32a829f003e00b42a78075062900b637080ab00ca14bc26981f2803b0024370801d0332046c26a84750bd2038429791730a160212010c6e1039630f200ed1c91f4a1814306860f003a3f6c00f8020805314fc0ca4021801211d41b180750ce900760ed8fa50b96183c30281d305ba0c2c182800101fa02ac3d2801d1fc21dbc3b587fb1eca00842ca880512562024493402181fa2b744048ae0803b000407e892315ae2c0c05b825480370dcc74740098be612dc37080ab249a007c00491b708e611b416191b708b2006c0088d9d020210c407380290525002600f924d096e007401082d7001201348f986a70b161164014c57305ba000407e82390ada14e427591ea80430a2c00ec01d003e493425b86e101560a248e7817b09561a7c8be83950752161c3278147020e008445c8029000a001c95140298b0e160c51b80e3200d008634f8655051200840a84027800205a2010c5d3000a078c0c18ca0803b007c25b86e1266a007414491cf02f61a7c67586550a5a18a402885d2803b007c25b801d002a0d74145804c803b007c25b86e101560074214843300420f2c22580271b3a161c3418742804f368483540218c6e499432984be803b1b8405584d308da18dc166835d0caa234a005c69b0b862302004c4b70dc20a7c68384310b7e051a003c00121a5000e07e8001800a000414580010522001c03c801300060cbc03d82371dfd001e0008013000600ec1978021045e1aac07d8fc70c620a2c030805a800700040098021045e00240008013004208bc01785d307420c32000c0030002001c2b99011062d001e00280070006002c1d1801d254641dc31886131c0238441978501194a0d243be83a70fbe4c2c26d401d800a002c1d180031941002e1978005000e000c01d800b068e012c00e896722e208dc11a8eff004e0dd45e981ba804f0cbc11a8c4b008e02a200ec0050006006631892a28017000c70080291db5001e001828d000e3b6c01c832f000a017c02b84491941001e0018001045e0e848318e010212001465f83751c19000e00380050006002c1d48020801708bc00090630212120c1d0809308da134419c4007800a000c28880070002404413f822f00024bec00583a10bb20ea426684d100321b1c1674019868208bc00091b1245a0ccc1d091a9035e006484e40078526000c060822f000e002600085d8800f000c00280c109a214441d0822f00024bec2c6909d0d8e14b400e4003800a01141d180071b0a001c0228003051a09fc1978027074e0022013c07f1945002609080271af635944478d74800f0114001828d0746002413f832f045e01b41d392ff00ee140401683490f021c5c003914b01f2054c65e80d32286225c1ba8df3218637e203bce331bda330c71684ff004a09b2036c28d065e328c6b58d7b1aca009c2d986f1074e35d2004c04500060a341d1832f045e4ad4000806d0d560cfc6cb800880db00040228003051a0e8c13f832f045e4b7431f83710a1e3ea419f4003808a0cbc001805f845e0014157833f00020e8c98b88931282142c31885250dca0b9c308829902864d9c0534003808a017c00290eb000a017c022832f045e015c75881a703ee0e8c09b83a725fe3e347bc886500060af46628cc1198632cc3bc878102be03fc39c88a3000d000e0908ee302be000c38887bd02be19b4252405f80be001402280c500be35a4002832f1982015c31885251c46184c27f859706b6386202fc05f05fa18c202fc045065e08cc0028039045e0e8c02f8ca3199e32d4661881900ee054c1d38ccd08ba0b0466982871979017e022832f04660e8c0028039045e01b46ed8077074e017a036c045065e08cc1d18005074e017c80b8f7280bf46f4338808a808b011402f806d00f70084021808c80db0cbc0108005046e010c77f405f808a00ec010832f045e1aac318805f225e018605783691a7a08dc70a405f80ae042a022c0290076018407d802100ae001402f904700da01140fc827f1b6901b613f807a808b00ec07d806d04fe0112036c02100ae09fc1b486311bde29d47bc4045824234ec6f68db908a6011437b870d00da02740ea4061800a017c01d8021051a01e4030829b10fa09fc03d80950416) (ReplayFast.packedGroup 6 0x3f1c1ee813f01ba0b7c12c8567259214842ce91b503863a5c1458f8e809f0e640a6404b93b622847cb813f02f2334c6618cbf19922a4414a8759050a32f200ac0150096414c84e404b802a47e469980790675005623986e30012012c8968015111206e40b890510ecd012e147804b1112016402a816a809743046998762808b01a4035801e801f003c3fb403b800236b401d8309067900ee08281030fea00ec23a81b9028a183c8eb9161059614c442386fa8077041486a854f00ea4c5a010c0ef00990046008803b00d20cc2008c021009e01d4855811d08e612d401d80450a7a00441a38009199a139c665894101e613941b2832f26d6149413c85dd00960e1c7e48b92809f013c02f805a809f00840298075009e00ec022853d00220d1c44184a700ca0ffc1fe83e500c20bf402b8f7880c332bc69390f11a29017e08e805f00c101964a58307172a0e045c440618042014c03a804f0076011429e8011068e002419784e700c2332c02b838706522e6a030c36507e2252c7e48b8880bf00840298075009e00ec022853d00220d1c2c2858909ce0e541d480f3039a4ac404492c9048e325422c8471200e097c660816110b5016e02280090076000458289230f4a1b548208afa80a712a401d80450a7a0084008834700ea139c266894126d6149430193190a95013e03a8ccc80430084022895300122ea436a803b13ca06c48208b90804301d4022803b004232fa025c955129e126447f40118096004402780530696016c02f85ef085d017e208863e80b71b8c27288452445014e86a804a809f013c27286e30022012c28490531159013e0088cbb009701d4661401180ea011401d853d0022133467d8d21006a4352008c04508b2013c01d853d06fa1e1c3f180111292164c3c94011808a00ec29e8459009e0df43c387e322321e243ff878b0e421c2c2498793018e4b8c2c9866b114e22a44ee88bd03620ed45c880b5032602cc239812d1712012c0788010809f00ec022853d001225544f383b501722e4a022c045174625445c789e300a600c413c804e80a7014c4f18075008a2e8c2548951007601a40048ba708ce346424d8a571106153c8198d1a80a7254403a8b8f007601a402984711daa32fa029c9e312a2013e1c08b9c8097126c0778d21195a153c02b88a113b611c41ac883c808b01140188951007601a40048ba700ea1b344f1804b215611cc52b8499027613c42308b9d096a10ac5c7819901723ab41a293910e060d441de847a8097278c4a886cd00ea00ec0348009174e2e9476a854f20661b4c23588131a3611b45ce404592a200ec0348009174e125403a89e308ce01145d28ed50a9e40cc36985cd1a4204d407784bd14ad01164f18951008a2e741c08b8e808b278c233807512a200ec0348044807700ec30990330a9e05fc273403b921a262c0d880bf035600ec253817f154a20847e4404781661bba01dc90d131600ec54c804715622844507813900962a9c07787230e4e1ca438d8707009b06c41d7810e809702fc486898b036206ac0bf909f154a3f240cc835100de2082023c0bf010e243201dc03b1316011c2308467155209e4553404780ea05fc01d865f029e02fc0238ccb08e213342698189059a123c112909c808f000453b818b007700ec5088001210229da01dcaab00762a9c4c580091562192405f817f00ea119c0728aa9008b11c4665403b931602fc48681ab154a02e400490ab08e62ac450886d5093212d40bf8075075a410c68c40398d6a16440eb402da35e0a7200dccbf00363822014c6130051009e13f828d1bf9008615d84fd003f0084479802d004e23bc371801f077a0efc478860308e2113c320401f801223e401d88eb003e00e401088f311be04ec7b783f70f71009e01388f9007623ac47a801f023a00e401088f3005a237c371847311da164c177831320321a241249028805b00ec01688f511d6007c01088f311be011404f9028808b007c46f88eb05de008447988f7023a00e42e686888077000497488e280730084479801f11be12640164027800236844714021804223d400488f90daa009c472859508ee007c46f881b103a4ba4475811d05de40a47cf87f30ee61dac2bb85750f363d943b088ed017640d481b820d010608b428d88e90c8e0e0c2da81be804f009c016c00911f1009e47a88ed0b26007c46f802d066623ac1778fd90a6a14f44708569004d00b6476801f11be23d447b804f0fd61dd481492e911d5009e19988eb06261b8c47a88ed0b2612a436a88f1038a239c2fe802706be192c0c588e8804f04442fe83530f5e1e6c800843d076e11641de837f02de135200fc303000202ac47188f9061202b493f88ef003e12f482888f3092a3872010c00111c5007e47582e311d20bb484088e2803b16543a787e9100a09f42d4401181da1bba007c3bf0f4e1ec43ad400b819219d2004c4bb001600242c5868d003e00348a280170761003600b824a8013002c37080270d461a842f88651003a002400080208013002c013903b0dc21a84328801f0766002405584d3001e002c01386a30be21b843508651003a007c3468f7705120024055801100262214000826521a60032007c6a304ae0ec4007808f01ae09ba013c5830b0e007405583a900163ddc14480010402434c08f402180163ddc144800921a6))) (q (q (ReplayFast.packedGroup 6 0x3f8401787730e121dbc38d8021083100be0d58011001e009c01180670e92136454782a4805700240158a0f05ba000c011800f005e00441778a0f05ba02dc0d585950dba3b5c039845105fe2832017c023016e06ac2ca80110dba0024007806700e6114417f8a968057008c00180b7001e00440d981ab0b723f82011c001120a002448d8027001e00440d981ab004642ac488802b1fc21dcc3b490811216129c489880b028a2452015c009001e00440d98027004600ac000890505ba028c859402b80022414008800300564204859402b83563f843b9879b094e243c9eb8912804701d4013800f002206cc00481ab1afa3f843b9879b0046000c3f98535121e4f5c801891306a211c40524023801e0044004891b11f606cc0008905005e24443968023027200aa017c00f0022002448d8d7d11f606ac0d980271fc21dcc3958001120a17bc26c89091b5600bc48a849910be04c40b2402f821a09340d581b31fc21dcc3b7875d0f561c6c41182790316244c48584610e8e04cc7ff864b058a00cc03182691fb20d540408038805724540c5890a804f003c00880bf057206cc0d5817d253500961389377033e0b4a007c3330356007c008800f0e922632007c011001e00244cb82ef0091003e000898480070ccc01b802500a600fc01e800f004e00ac01f801f0006002402e89c0801f04ac01f8003001e11942cc801e801f04ac232802f06461244095804b0b9a00fc001801f004e14e402a8975028a26ec24a8041137217e4007880880ab1b7481482ef0b9a1dbc3b687fb0fde188435788b2809700244e0803f807e00f6000802f007a2b82020d1fb1e86015413382e30e8a168201fd0a7009500be01f804b00b2000c0208027210226d40178054808300fc855812b0006012c02c86dd0002016c02f80550b421dcc384804080bf00dc01282a721022b4a020c0030096019c36e803f215604ac02c8009018e0264020804d0e361dbc2d091a100aa0b748254041813206e4075908f008100fe025800300b200fc1778001006e00943a481c315b100fe0008037007e009202ec2ef0e9226d202dc4671fed01660048059000624e43a48b4880b3000401b802505ba0a240e18ae2800700f40014041807a0ccc000800308862474020874915b101564d8892f00aa2ca402c90a716650156373927900a9011e09080ed01e2032c06380b5008d0166497800906662cd402c8a351362129c5978381165501665948b31125e0bbc3a48b2a80ab000456a405383860102025c03d00022472020c00115ad00fe0e18200807b00dc0e18024806f07dc1998025006e00f429e8011003e06cc15a8251126100f601b802500221b740da904100ea11044da4037802200245aa86d7004a24d403489bd056a199c5a2402b861e25d2013c001133100960158011004e282c0048a89004a241c0d5908115062a14017c2e30e91009e013801100574ba40124027920e06b40d5800915121b548148ffd150900960008a72804740a43b987690e560bbc24d86490d1205941f787a8802b03f44cf802f003d003686a800d0bde06a4006800121aa108c01e8041011214241a6828d050e08449dc85ef03f64de408a913d08be0054359400d807a28dc04485090002009400681fb26f2042c13f913d02e60ccc869400d807a4354015800d146e009401b800100460224113833f135a0e7c43283f5261609fc3a9899b052e37f43358df6804b0034011803d146e435400b823f0476473c913839f067e21941a08982801b008c044803d007e009486a840d074200340258a370352070c6d0827f06021d4c87b8da3044e0bc41c3836d11b100961d0803f21aa000401e81f5009610340118a37004a35ec6518227067e35d46b9866b0c3a081c0ec89aa804b0e8c044803f21aa00f40fa81f7009610340118a37004a089c19f826f192a332c669827f2402014a012c3dd004a048417d826f04fe01540298dc709ba009a02acdbf09ba37d2029c0010c3a26ac01589ad07ea19ac0e08df68097435401f840d004628dc65f8d67004a0e8c1d08e111ace089c7058d371b9e4c245a980c2807f008c1e7803d807a167c0d4403d8722000476590d511360e8c02b808900461424199847326f2042c13f913d21a6408a017c7491341008e82980230516042a011c50926b2276c0aa84ed02ea066401f819b146e0404017802310ba0174102854a805f276c28484ed02ea066c0cb83910746025c26c93591f8e1b8c0aa83a121560f748bb9053001228dc45682230442087487283370622474438940239022276a00ace1b1cae19c419740138546004c0028023099a00bc00a8291237a32848b889670c3600f41458efe807b00243378161011629c200ac005005e11c400a4023800a0a4401782a31c1a133472f8e2f0026351c0008e6707fa1ba43c0877d0ef61c043ef87d700460cbc1f6803d00120ccc81280528047333c0098d47004600241459011029201f46ed403d899a00bc72f8c4b00020f7420584211ca2399c40685b1226615f42ab8555043d00be2668057007a002401785d9066606a40e1861308e211cc025403d800a0ccc28580891f8e000401e847306564de414292a3227a0bca01ec0131f8e0cd41bf803d0666002402b853500a60a2c432405380622e6c4b28bb10dba0b8201ec4d109a6004c01e808900ae) (ReplayFast.packedGroup 5 0x53c46b4003800e000c009800d000a0062009c003000e015c006800b802e004c0009077000a11cc0118cbe8007005c0008003000e372c02b8013001a03f49058e8708da17d42b68d2d0b2602e442889a48007001c02b8013001a0004239800b0006006a005c473000e015c0048013001a0004102800b0037482c00f400b802e000407e875306f609c443e8af316262bf449286ff0b41001e00b80010016001c7048025242e383400d800501b2328200dce0900f2006a012c01722da15a458640078016001c8b68070800f005c02881d3000e009401f400b8016009c00288c91941009e005800500f23282005c01700a200a4015802f007e004c00090d3005a071c2b4801f007a002c2f683430df2195c01392d903420694019828701d1002e00290d5001500a6014800500863282014c05103a600940e3856906c6001486a909c804b005c00080fd05d2372c00e80b70e1209541d689aa8047249403389a2800700e4001401f809e005e00f81c30a9e005c0028025199d005e01880230386007c0ca82db005225ac0348005002e330464a8cbf006e0a44651815b111900de0e1801f036e00ea018c28d0047070c002801f0a9e008c00980cc8047007c0e1854f00f2008c00b8005003e070c2a789671dfe32c4650833302b6007c0e1803b035d008e00282dd04fe08ec18483010386004400f854f213a32849c7844d008207f415881ab032a3b3a00fc01f0386008c00688a109ca015c28384f70a4a1c3a011c01f038617bc002828721aa427435b8f0b0041007e00f8013038618fc0068005039e22da00fc1c3004643540e681cf000a344c008800f004a0a946698ca319860ad415483df0806007c4e48cbd00621f8413a8273008a011c01b4023838600140e7802309ca2114131402380f20bd4010401b800a006a010c0510041000e0118002805b00b40014047905a000a022c1e7000501068cf8002807f1d34001403da382000a01cd20f000500de4198002806702f4001402f83ba000a015c1df0005009e1308002804b01140074023853a181426b886a803732fc1bb801a804307f4007c333001e00040088027004600840a990ab004a00ac44184590f3206ac0d98fe10ee61c243b7871b0e9201340f7887310e2011a015c011004a0b8c01081b90046009c000800f1106129c015908102861d94127402b953a0e0454d40258116008601180270022002400781ab0056008416e8a0f02ae0854012802f143e2a5c6d1810d01362af2017c0270022003c01082dd0012283c0ab802b042a00941778a0d05563b5c1524021804600440d580210e92284a010c00f0012004401181ab0366)) (q (ReplayFast.packedGroup 3 0x34008800100360cbc007800b0026133490582b5070e27ea003c003000e007c00a4007803e000c00080170006001c010801f08e2035200fc00300e9005e00b8324803b005c0fa401b802e028200cc0171ed1005600b82ae8027005c7e74007802e3df2001c0130006001c00680050c622502009c007000600340098e091c0200148a9401380060adc003800d0002002437980130bde001444189411e420054444833e802b005c12180148027005c42586e30012150c006853500023a949418795215a409c2fb891f2256004c01e80051281004e00b800101fa1b541e680b7003a19243258709075a269c4ce84a90716) (ReplayFast.packedGroup 0 0xccc00380030a9e000c003801d006a015c00c80050012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25590 : (runProg 6 (evenMask 217) (s25590,get4 s25590 0) p25590).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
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
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4223 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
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
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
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
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6365 := (m.poolC false [23, 34] [30] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h76 h82 h88 h90 h92 h100 h102 h104 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u112 (R u104 (R u102 Z2058 102) 104) 112)
  have u120 := (R u112 (R u104 (R u102 Z2070 102) 104) 112)
  have u72 := (R u112 (R u104 (R u102 Z2071 102) 104) 112)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s25590 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3863,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z995 u24 24),(R Z5046 u76 76),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2155,(R (R Z6114 u24 24) u88 88),Z2155,Z2155⟩,⟨(R u127 Z3049 127),(R (R (R Z7502 u24 24) u88 88) u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z206 1),Z4324,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u90 Z1320 90),Z5207,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2338,Z6667,Z2338,Z2338⟩,⟨Z3211,(R Z7639 u92 92),Z3211,Z3211⟩⟩,⟨⟨(R u90 Z495 90),(R Z4761 u72 72),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u90 Z1537 90),(R Z5370 u120 120),(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R u49 Z2547 49),Z6847,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3380⟩,⟨⟨Z720,(R Z4919 u76 76),Z720,Z720⟩,⟨(R Z1892 u38 38),(R Z5690 u120 120),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2779 u38 38),(R Z7114 u92 92),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3641⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z3980 u72 72),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1065,Z5073,Z1065,Z1065⟩,⟨Z2178,(R (R Z6295 u24 24) u88 88),Z2178,Z2178⟩,⟨Z3092,(R (R Z7520 u24 24) u88 88),Z3092,Z3092⟩⟩,⟨⟨(R Z272 u38 38),(R Z4504 u120 120),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1389 u92 92),Z5256,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2372 u38 38) u48 48),Z6728,(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨Z3227,(R Z7685 u92 92),Z3227,Z3227⟩⟩,⟨⟨Z579,(R Z4787 u72 72),Z579,Z579⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5431,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2621 113),Z6878,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3439⟩,⟨⟨(R u79 Z748 79),(R (R Z4944 u76 76) u103 103),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5742,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R Z2880 u40 40),Z7159,(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3701⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4056 u76 76),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1111,(R Z5119 u103 103),Z1111,Z1111⟩,⟨Z2218,(R (R Z6371 u24 24) u88 88),Z2218,Z2218⟩,⟨(R Z3122 u92 92),(R (R Z7538 u24 24) u88 88),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4652,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1452,Z5296,Z1452,Z1452⟩,⟨(R u102 Z2391 102),(R (R Z6795 u24 24) u88 88),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u127 Z3252 127),Z7758,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4836 u72 72),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5463,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2669,(R (R Z6953 u24 24) u88 88),Z2669,Z2669⟩,Z3517⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4965 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2104,Z5841,Z2104,Z2104⟩,⟨(R u113 Z2953 113),(R (R Z7316 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3747⟩⟩,⟨⟨⟨(R u36 Z154 36),(R Z4160 u103 103),(R u36 Z154 36),(R u36 Z154 36)⟩,⟨(R Z1179 u88 88),(R Z5167 u103 103),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u36 Z2251 36),Z6519,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3175,(R (R Z7562 u24 24) u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4734 u72 72) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1503,Z5325,Z1503,Z1503⟩,⟨(R u49 Z2524 49),(R Z6818 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 (R u112 Z3293 112) 127),Z7793,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨Z691,(R (R Z4886 u72 72) u120 120),Z691,Z691⟩,⟨(R Z1815 u100 100),(R Z5600 u103 103),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2731 113),Z7072,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3589⟩,⟨⟨Z951,(R Z5006 u76 76),Z951,Z951⟩,⟨Z2138,Z6039,Z2138,Z2138⟩,⟨(R u90 Z2998 90),Z7434,(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3873,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u82 Z1012 82),Z5057,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2165,Z6135,Z2165,Z2165⟩,⟨(R u127 Z3057 127),(R (R (R Z7507 u24 24) u88 88) u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z226 65),Z4424,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1324 90),Z5221,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R Z2342 u111 111),Z6691,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3215,(R Z7646 u92 92),Z3215,Z3215⟩⟩,⟨⟨(R Z507 u76 76),(R Z4771 u72 72),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u90 Z1543 90),(R (R Z5394 u103 103) u120 120),(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u113 Z2570 113),Z6852,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3397⟩,⟨⟨(R u15 Z727 15),(R Z4925 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1897,(R Z5725 u103 103),Z1897,Z1897⟩,⟨(R u102 Z2798 102),Z7127,(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3992 u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1072 u81 81),(R Z5080 u103 103),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2183,Z6326,Z2183,Z2183⟩,⟨Z3097,(R (R Z7525 u24 24) u88 88),Z3097,Z3097⟩⟩,⟨⟨Z290,(R Z4523 u103 103),Z290,Z290⟩,⟨Z1399,Z5262,Z1399,Z1399⟩,⟨(R u112 (R u102 Z2376 102) 112),Z6739,(R u112 (R u102 Z2376 102) 112),(R u112 (R u102 Z2376 102) 112)⟩,⟨(R u63 Z3233 63),Z7696,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z585,(R (R Z4796 u72 72) u120 120),Z585,Z585⟩,⟨Z1629,Z5443,Z1629,Z1629⟩,⟨(R u113 Z2632 113),(R (R Z6887 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3455⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R Z4949 u76 76) u120 120),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5752,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z7166,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4080 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u82 Z1121 82),Z5131,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2225,(R (R Z6387 u24 24) u88 88),Z2225,Z2225⟩,⟨(R u63 Z3127 63),(R (R Z7544 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4672,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1479,(R Z5304 u120 120),Z1479,Z1479⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6800 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3257 127),Z7762,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4851 u72 72) u103 103),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1737 u38 38),(R Z5487 u103 103),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2695 u120 120),(R (R Z6957 u24 24) u88 88),(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3536⟩,⟨⟨(R u90 (R u82 Z904 82) 90),(R Z4984 u76 76),(R u90 (R u82 Z904 82) 90),(R u90 (R u82 Z904 82) 90)⟩,⟨Z2110,Z5862,Z2110,Z2110⟩,⟨Z2961,Z7348,Z2961,Z2961⟩,Z3765⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4184,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1247,Z5176,Z1247,Z1247⟩,⟨Z2258,Z6551,Z2258,Z2258⟩,⟨Z3188,(R (R Z7566 u24 24) u88 88),Z3188,Z3188⟩⟩,⟨⟨Z455,(R (R Z4739 u72 72) u76 76),Z455,Z455⟩,⟨Z1510,Z5345,Z1510,Z1510⟩,⟨(R u113 Z2528 113),(R Z6826 u92 92),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3317,Z7814,Z3317,Z3317⟩⟩,⟨⟨Z702,(R Z4893 u72 72),Z702,Z702⟩,⟨(R u36 Z1822 36),Z5607,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2739 113),(R (R Z7084 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3613⟩,⟨⟨Z961,(R (R Z5029 u76 76) u103 103),Z961,Z961⟩,⟨Z2143,Z6051,Z2143,Z2143⟩,⟨(R u90 Z3004 90),(R (R (R Z7489 u24 24) u88 88) u92 92),(R u90 Z3004 90),(R u90 Z3004 90)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1026,Z5062,Z1026,Z1026⟩,⟨Z2170,Z6155,Z2170,Z2170⟩,⟨Z3068,(R (R (R Z7511 u24 24) u88 88) u92 92),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z237 65),Z4448,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 (R u82 Z1334 82) 90),Z5240,(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨(R Z2347 u111 111),Z6705,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3219,(R Z7651 u92 92),Z3219,Z3219⟩⟩,⟨⟨(R u15 Z531 15),(R Z4777 u72 72),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1550,Z5401,Z1550,Z1550⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6860,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,Z3415⟩,⟨⟨(R u15 Z734 15),(R Z4931 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5730 u103 103),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u63 Z2811 63),Z7133,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4020 u72 72) u103 103),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1084,Z5086,Z1084,Z1084⟩,⟨Z2187,(R (R Z6350 u24 24) u88 88),Z2187,Z2187⟩,⟨Z3108,(R (R Z7529 u24 24) u88 88),Z3108,Z3108⟩⟩,⟨⟨Z300,Z4548,Z300,Z300⟩,⟨Z1403,Z5267,Z1403,Z1403⟩,⟨(R u102 Z2382 102),Z6746,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3238 63),Z7733,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z589,(R (R Z4805 u72 72) u103 103),Z589,Z589⟩,⟨(R Z1656 u88 88),(R Z5451 u120 120),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2636 113),Z6927,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3463⟩,⟨⟨(R u15 Z763 15),(R Z4954 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1975 102),(R Z5822 u103 103),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u49 Z2920 49),Z7297,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4104 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1151 u24 24),(R Z5140 u103 103),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2237 u111 111),(R (R Z6395 u24 24) u88 88),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u127 Z3152 127),(R (R Z7554 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4692,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1491,Z5312,Z1491,Z1491⟩,⟨(R u112 (R u104 Z2497 104) 112),(R (R Z6804 u24 24) u88 88),(R u112 (R u104 Z2497 104) 112),(R u112 (R u104 Z2497 104) 112)⟩,⟨Z3264,Z7767,Z3264,Z3264⟩⟩,⟨⟨Z669,(R (R Z4856 u72 72) u120 120),Z669,Z669⟩,⟨Z1765,Z5493,Z1765,Z1765⟩,⟨(R (R Z2699 u100 100) u120 120),Z6982,(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩,Z3553⟩,⟨⟨(R u82 (R Z913 u81 81) 82),(R Z4990 u76 76),(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,⟨Z2128,Z5970,Z2128,Z2128⟩,⟨(R Z2987 u26 26),(R (R Z7400 u24 24) u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3773⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R Z4221 u103 103),(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R u90 Z1262 90),Z5192,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u112 Z2274 112),Z6587,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3197,Z7602,Z3197,Z3197⟩⟩,⟨⟨Z474,(R (R Z4745 u72 72) u76 76),Z474,Z474⟩,⟨Z1520,Z5352,Z1520,Z1520⟩,⟨(R u113 Z2534 113),Z6835,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3324,Z7839,Z3324,Z3324⟩⟩,⟨⟨Z708,(R Z4904 u76 76),Z708,Z708⟩,⟨(R u36 Z1832 36),Z5637,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2750,(R (R Z7089 u24 24) u88 88),Z2750,Z2750⟩,Z3617⟩,⟨⟨(R Z966 u81 81),(R (R Z5034 u76 76) u103 103),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2147,Z6071,Z2147,Z2147⟩,⟨(R u90 Z3009 90),(R (R Z7493 u24 24) u88 88),(R u90 Z3009 90),(R u90 Z3009 90)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3885,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1053,Z5068,Z1053,Z1053⟩,⟨Z2174,Z6255,Z2174,Z2174⟩,⟨Z3085,(R (R Z7516 u24 24) u88 88),Z3085,Z3085⟩⟩,⟨⟨Z247,Z4468,Z247,Z247⟩,⟨Z1364,Z5247,Z1364,Z1364⟩,⟨Z2358,Z6720,Z2358,Z2358⟩,⟨Z3223,(R Z7679 u92 92),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z556 79),(R Z4782 u72 72),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5409 u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2594,Z6874,Z2594,Z2594⟩,Z3432⟩,⟨⟨(R u79 Z743 79),(R Z4937 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1956 102),Z5736,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2847 127),Z7140,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3684⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z4040 u72 72) u120 120),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z1100 u24 24),(R Z5094 u103 103),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2212,(R (R Z6363 u24 24) u88 88),Z2212,Z2212⟩,⟨Z3118,(R (R Z7534 u24 24) u88 88),Z3118,Z3118⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4640 u103 103) u120 120),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1413,(R (R Z5289 u103 103) u120 120),Z1413,Z1413⟩,⟨(R u112 Z2387 112),Z6784,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u63 Z3247 63),Z7739,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4812 u72 72),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5457,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u36 Z2664 36),(R (R Z6948 u24 24) u88 88),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3498⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z4960 u76 76),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R Z2001 u40 40),(R (R Z5829 u103 103) u120 120),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2940 113),(R (R Z7310 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4119 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1168,Z5146,Z1168,Z1168⟩,⟨Z2242,(R Z6479 u92 92),Z2242,Z2242⟩,⟨(R u127 Z3163 127),(R (R Z7558 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4724 u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1497,(R Z5319 u103 103),Z1497,Z1497⟩,⟨(R u49 Z2510 49),Z6812,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3269 63),Z7784,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z682,(R (R Z4881 u72 72) u103 103),Z682,Z682⟩,⟨Z1811,Z5587,Z1811,Z1811⟩,⟨(R u49 Z2706 49),Z7006,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3561⟩,⟨⟨Z941,(R Z5000 u76 76),Z941,Z941⟩,⟨Z2134,Z5999,Z2134,Z2134⟩,⟨(R Z2991 u26 26),(R (R Z7407 u24 24) u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩,Z3814⟩⟩,⟨⟨⟨Z194,Z4232,Z194,Z194⟩,⟨(R u90 Z1268 90),(R Z5200 u103 103),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2300,Z6615,Z2300,Z2300⟩,⟨Z3201,Z7623,Z3201,Z3201⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4750 u72 72) u76 76),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1533 90),Z5362,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2542 49),Z6843,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3352,Z7848,Z3352,Z3352⟩⟩,⟨⟨Z714,(R Z4909 u76 76),Z714,Z714⟩,⟨(R (R u36 Z1840 36) u40 40),(R Z5660 u120 120),(R (R u36 Z1840 36) u40 40),(R (R u36 Z1840 36) u40 40)⟩,⟨Z2766,(R (R Z7093 u24 24) u88 88),Z2766,Z2766⟩,Z3632⟩,⟨⟨Z978,(R Z5040 u76 76),Z978,Z978⟩,⟨Z2151,Z6091,Z2151,Z2151⟩,⟨(R u63 Z3024 63),(R (R Z7498 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3864,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u82 Z999 82),(R (R Z5054 u76 76) u120 120),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2156,(R (R Z6115 u24 24) u88 88),Z2156,Z2156⟩,⟨(R u127 Z3050 127),(R (R (R Z7503 u24 24) u88 88) u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4340 u103 103),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u90 Z1321 90),Z5210,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2339,Z6675,Z2339,Z2339⟩,⟨Z3212,(R Z7641 u92 92),Z3212,Z3212⟩⟩,⟨⟨(R u90 Z502 90),(R Z4766 u72 72),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 Z1538 90),Z5371,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2549 49),Z6848,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3392⟩,⟨⟨Z721,(R Z4920 u76 76),Z721,Z721⟩,⟨(R Z1893 u38 38),Z5692,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u102 Z2787 102),(R Z7116 u92 92),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3983 u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1069,Z5075,Z1069,Z1069⟩,⟨Z2179,(R Z6302 u92 92),Z2179,Z2179⟩,⟨Z3094,(R (R Z7521 u24 24) u88 88),Z3094,Z3094⟩⟩,⟨⟨Z281,Z4508,Z281,Z281⟩,⟨(R Z1390 u92 92),Z5257,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2373 u38 38),(R (R Z6734 u24 24) u88 88),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3228,(R Z7687 u92 92),Z3228,Z3228⟩⟩,⟨⟨Z580,(R Z4788 u72 72),Z580,Z580⟩,⟨Z1606,Z5432,Z1606,Z1606⟩,⟨(R u113 Z2622 113),Z6880,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3451⟩,⟨⟨(R u79 Z749 79),(R Z4945 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5744 u120 120),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R Z2881 u24 24),Z7162,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3703⟩⟩,⟨⟨⟨Z88,(R Z4060 u76 76),Z88,Z88⟩,⟨Z1112,Z5125,Z1112,Z1112⟩,⟨Z2219,(R (R Z6378 u24 24) u88 88),Z2219,Z2219⟩,⟨(R Z3123 u92 92),(R (R Z7541 u24 24) u88 88),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R Z374 u24 24),Z4656,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1470,Z5297,Z1470,Z1470⟩,⟨(R u102 Z2392 102),(R (R Z6796 u24 24) u88 88),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u127 Z3253 127),Z7759,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4837 u72 72),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5481 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2682,(R (R Z6954 u24 24) u88 88),Z2682,Z2682⟩,Z3521⟩,⟨⟨(R u90 (R u82 Z901 82) 90),(R Z4979 u76 76),(R u90 (R u82 Z901 82) 90),(R u90 (R u82 Z901 82) 90)⟩,⟨Z2105,(R Z5850 u120 120),Z2105,Z2105⟩,⟨(R u113 Z2955 113),(R (R Z7317 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3749⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4164,(R u36 Z156 36),(R u36 Z156 36)⟩,⟨(R Z1180 u88 88),(R (R Z5169 u103 103) u120 120),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2252,Z6535,Z2252,Z2252⟩,⟨Z3177,(R (R Z7563 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4735 u72 72) u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1504,Z5326,Z1504,Z1504⟩,⟨(R u113 Z2525 113),(R Z6819 u92 92),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 (R u112 Z3296 112) 127),Z7794,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨Z692,(R Z4887 u72 72),Z692,Z692⟩,⟨(R Z1817 u103 103),Z5601,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2732 113),Z7073,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3591⟩,⟨⟨Z952,(R (R Z5009 u76 76) u120 120),Z952,Z952⟩,⟨Z2139,Z6043,Z2139,Z2139⟩,⟨(R u90 Z3001 90),Z7444,(R u90 Z3001 90),(R u90 Z3001 90)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3874,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1021 u88 88) u92 92),Z5058,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2166,Z6139,Z2166,Z2166⟩,⟨(R u127 Z3061 127),(R (R (R Z7508 u24 24) u88 88) u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z227 65),Z4428,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 (R u82 Z1331 82) 90),Z5235,(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨(R Z2343 u111 111),Z6695,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3216,(R Z7647 u92 92),Z3216,Z3216⟩⟩,⟨⟨Z512,(R Z4772 u72 72),Z512,Z512⟩,⟨(R u90 Z1544 90),(R Z5395 u103 103),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6853,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3399⟩,⟨⟨(R u15 Z728 15),(R Z4926 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u102 Z1905 102),(R Z5726 u103 103),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u102 Z2799 102),Z7128,(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3660⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4000 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1074 u81 81),Z5081,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2184,Z6335,Z2184,Z2184⟩,⟨Z3099,(R (R Z7526 u24 24) u88 88),Z3099,Z3099⟩⟩,⟨⟨(R u102 Z291 102),(R Z4524 u103 103),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1400,Z5263,Z1400,Z1400⟩,⟨(R u112 Z2377 112),Z6742,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u63 Z3234 63),Z7702,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z586,(R Z4797 u72 72),Z586,Z586⟩,⟨(R Z1630 u24 24),(R Z5446 u103 103),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2633 113),(R Z6889 u92 92),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3456⟩,⟨⟨(R u15 Z759 15),(R Z4950 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1968 102),(R Z5818 u103 103),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R Z2885 u24 24) u40 40),Z7167,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4092 u76 76) u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1126 u88 88),(R Z5135 u120 120),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2229,(R (R Z6389 u24 24) u88 88),Z2229,Z2229⟩,⟨(R u63 Z3128 63),(R (R Z7545 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4676,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1481,Z5306,Z1481,Z1481⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6801 u24 24) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3259 127),Z7763,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4852 u72 72),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u102 Z1755 102),Z5488,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R (R Z2696 u100 100) u120 120),(R (R Z6958 u24 24) u88 88),(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩,Z3539⟩,⟨⟨(R u90 (R u82 Z905 82) 90),(R Z4985 u76 76),(R u90 (R u82 Z905 82) 90),(R u90 (R u82 Z905 82) 90)⟩,⟨Z2112,(R Z5872 u120 120),Z2112,Z2112⟩,⟨Z2965,Z7390,Z2965,Z2965⟩,Z3767⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4188,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R Z1256 u26 26),Z5177,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u36 Z2262 36),Z6555,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3194,(R Z7576 u92 92),Z3194,Z3194⟩⟩,⟨⟨Z459,(R (R Z4740 u72 72) u76 76),Z459,Z459⟩,⟨Z1514,(R Z5349 u120 120),Z1514,Z1514⟩,⟨(R u113 Z2530 113),Z6829,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3318,Z7816,Z3318,Z3318⟩⟩,⟨⟨Z703,(R (R Z4901 u72 72) u120 120),Z703,Z703⟩,⟨(R u36 Z1826 36),(R Z5630 u103 103),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 Z2743 113),(R (R Z7085 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3614⟩,⟨⟨Z963,(R (R Z5030 u76 76) u103 103),Z963,Z963⟩,⟨Z2144,Z6059,Z2144,Z2144⟩,⟨Z3005,(R (R Z7490 u24 24) u88 88),Z3005,Z3005⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3881,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1048,(R Z5065 u103 103),Z1048,Z1048⟩,⟨Z2171,Z6159,Z2171,Z2171⟩,⟨Z3071,(R (R Z7512 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z238 65),Z4452,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R u90 Z1337 90) u92 92),(R Z5244 u120 120),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2348,Z6713,Z2348,Z2348⟩,⟨Z3220,(R Z7657 u92 92),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z550 79),(R Z4778 u72 72),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5402,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2575 113),Z6870,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3417⟩,⟨⟨(R u15 Z735 15),(R (R Z4934 u76 76) u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5731 u103 103),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u63 Z2814 63),Z7134,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3668⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z4024 u72 72),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1085,Z5087,Z1085,Z1085⟩,⟨Z2188,(R (R (R Z6354 u24 24) u88 88) u92 92),Z2188,Z2188⟩,⟨Z3109,(R (R Z7530 u24 24) u88 88),Z3109,Z3109⟩⟩,⟨⟨(R u15 Z302 15),(R Z4624 u103 103),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1404,(R Z5285 u103 103),Z1404,Z1404⟩,⟨Z2384,(R (R Z6765 u24 24) u88 88),Z2384,Z2384⟩,⟨(R u63 Z3239 63),Z7736,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z590,(R Z4806 u72 72),Z590,Z590⟩,⟨(R (R Z1657 u88 88) u92 92),Z5452,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨Z2645,(R (R Z6932 u24 24) u88 88),Z2645,Z2645⟩,Z3464⟩,⟨⟨(R u15 Z764 15),(R Z4955 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1989,(R (R Z5825 u103 103) u120 120),Z1989,Z1989⟩,⟨(R u49 Z2921 49),Z7298,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4111 u76 76) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1153 u24 24),Z5141,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2238 u111 111),(R (R Z6398 u24 24) u88 88),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u127 Z3153 127),(R (R Z7555 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4700 u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1494,Z5314,Z1494,Z1494⟩,⟨(R u112 (R u104 Z2498 104) 112),(R (R Z6805 u24 24) u88 88),(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,⟨(R u63 Z3265 63),Z7773,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z671,(R Z4857 u72 72),Z671,Z671⟩,⟨(R u36 Z1770 36),Z5497,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2700,Z6989,Z2700,Z2700⟩,Z3555⟩,⟨⟨Z917,(R Z4991 u76 76),Z917,Z917⟩,⟨Z2130,(R (R Z5973 u24 24) u88 88),Z2130,Z2130⟩,⟨(R Z2988 u26 26),(R (R Z7401 u24 24) u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩,Z3793⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4223 u103 103),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u90 Z1264 90),Z5193,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u112 Z2280 112),Z6595,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3198,Z7618,Z3198,Z3198⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4746 u72 72) u76 76),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u90 Z1527 90),Z5356,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2535 113),Z6836,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3325,Z7841,Z3325,Z3325⟩⟩,⟨⟨Z709,(R Z4905 u76 76),Z709,Z709⟩,⟨(R u36 Z1833 36),(R Z5650 u120 120),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2753,(R (R Z7090 u24 24) u88 88),Z2753,Z2753⟩,Z3618⟩,⟨⟨(R Z967 u81 81),(R (R Z5035 u76 76) u103 103),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2148,Z6079,Z2148,Z2148⟩,⟨(R u90 Z3010 90),(R (R Z7495 u24 24) u88 88),(R u90 Z3010 90),(R u90 Z3010 90)⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z3973 u72 72) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1057,(R Z5070 u120 120),Z1057,Z1057⟩,⟨Z2175,Z6279,Z2175,Z2175⟩,⟨Z3086,(R (R Z7517 u24 24) u88 88),Z3086,Z3086⟩⟩,⟨⟨Z249,(R Z4484 u103 103),Z249,Z249⟩,⟨Z1366,(R Z5250 u103 103),Z1366,Z1366⟩,⟨Z2367,Z6721,Z2367,Z2367⟩,⟨Z3224,(R Z7680 u92 92),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z557 79),(R Z4783 u72 72),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5415 u120 120),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2597 49),Z6875,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3434⟩,⟨⟨(R u79 Z744 79),(R Z4939 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1957 102),Z5737,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2850 127),Z7141,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4044 u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u82 Z1107 82),Z5095,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z2214,(R (R Z6365 u24 24) u88 88),Z2214,Z2214⟩,⟨(R Z3119 u92 92),(R (R Z7535 u24 24) u88 88),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4643 u103 103),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1414,(R Z5290 u103 103),Z1414,Z1414⟩,⟨(R u112 (R u102 Z2388 102) 112),Z6790,(R u112 (R u102 Z2388 102) 112),(R u112 (R u102 Z2388 102) 112)⟩,⟨(R u127 Z3248 127),Z7740,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4826 u72 72),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5458,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2665,(R (R Z6949 u24 24) u88 88),Z2665,Z2665⟩,Z3500⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R Z4961 u76 76),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R Z2002 u40 40),(R Z5831 u103 103),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2943 113),(R (R Z7311 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4120 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1171,Z5147,Z1171,Z1171⟩,⟨(R u36 Z2244 36),Z6495,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u127 Z3164 127),(R (R Z7559 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4728 u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1499,Z5320,Z1499,Z1499⟩,⟨(R u49 Z2511 49),Z6813,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3271 63),Z7788,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z688,(R (R Z4882 u72 72) u103 103),Z688,Z688⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5595 u120 120),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2707 49),Z7029,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3572⟩,⟨⟨Z948,(R Z5001 u76 76),Z948,Z948⟩,⟨Z2135,Z6015,Z2135,Z2135⟩,⟨Z2992,(R (R Z7408 u24 24) u88 88),Z2992,Z2992⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4236,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1280,Z5202,Z1280,Z1280⟩,⟨Z2318,Z6619,Z2318,Z2318⟩,⟨Z3208,Z7624,Z3208,Z3208⟩⟩,⟨⟨(R Z484 u26 26),(R Z4751 u72 72),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1534,(R Z5365 u103 103),Z1534,Z1534⟩,⟨(R u49 Z2543 49),Z6844,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3372,Z7850,Z3372,Z3372⟩⟩,⟨⟨Z715,(R Z4910 u76 76),Z715,Z715⟩,⟨(R (R u36 Z1843 36) u40 40),Z5661,(R (R u36 Z1843 36) u40 40),(R (R u36 Z1843 36) u40 40)⟩,⟨Z2768,(R (R Z7094 u24 24) u88 88),Z2768,Z2768⟩,Z3635⟩,⟨⟨Z979,(R Z5041 u76 76),Z979,Z979⟩,⟨Z2152,Z6095,Z2152,Z2152⟩,⟨(R u63 Z3025 63),(R (R Z7499 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3866,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u82 Z1000 82),(R (R Z5055 u76 76) u120 120),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2163,Z6127,Z2163,Z2163⟩,⟨(R u127 Z3051 127),(R (R (R Z7504 u24 24) u88 88) u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z221 65),Z4344,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z5214 u103 103),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2340,Z6683,Z2340,Z2340⟩,⟨Z3213,(R Z7642 u92 92),Z3213,Z3213⟩⟩,⟨⟨(R u90 Z504 90),(R Z4768 u72 72),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u90 Z1539 90),Z5372,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2568 113),Z6850,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3394⟩,⟨⟨Z722,(R Z4921 u76 76),Z722,Z722⟩,⟨(R Z1894 u38 38),(R Z5705 u120 120),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 Z2789 102),(R Z7117 u92 92),(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3652⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3984 u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1070 u81 81),Z5076,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2180,Z6306,Z2180,Z2180⟩,⟨Z3095,(R (R Z7522 u24 24) u88 88),Z3095,Z3095⟩⟩,⟨⟨(R u102 Z282 102),Z4512,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1392 u92 92),(R Z5260 u103 103),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2374 u38 38) u48 48),(R Z6736 u92 92),(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,⟨Z3229,Z7688,Z3229,Z3229⟩⟩,⟨⟨Z581,(R Z4792 u72 72),Z581,Z581⟩,⟨Z1618,Z5436,Z1618,Z1618⟩,⟨(R u113 Z2623 113),Z6881,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3452⟩,⟨⟨(R u79 Z751 79),(R Z4946 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5750 u120 120),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z7163,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4072 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u82 Z1119 82),Z5126,(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z2223,(R (R Z6382 u24 24) u88 88),Z2223,Z2223⟩,⟨Z3124,(R (R Z7542 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R Z375 u40 40),(R Z4664 u120 120),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1471,(R Z5300 u120 120),Z1471,Z1471⟩,⟨(R u102 Z2394 102),(R (R Z6797 u24 24) u88 88),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3254 127),Z7760,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4838 u72 72),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5485 u103 103) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2688,(R (R Z6955 u24 24) u88 88),Z2688,Z2688⟩,Z3527⟩,⟨⟨(R u82 Z902 82),(R Z4980 u76 76),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z2107,(R Z5851 u120 120),Z2107,Z2107⟩,⟨(R u113 Z2956 113),(R (R Z7318 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3756⟩⟩,⟨⟨⟨Z158,Z4168,Z158,Z158⟩,⟨Z1181,(R Z5170 u103 103),Z1181,Z1181⟩,⟨(R u36 Z2256 36),Z6539,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3182,(R (R Z7564 u24 24) u88 88),Z3182,Z3182⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4736 u72 72) u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1508,Z5340,Z1508,Z1508⟩,⟨(R u113 Z2526 113),(R Z6820 u92 92),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3297 127),Z7795,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z694,(R Z4888 u72 72),Z694,Z694⟩,⟨(R u36 Z1820 36),(R Z5605 u120 120),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u113 Z2733 113),(R (R Z7082 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3593⟩,⟨⟨Z953,(R Z5010 u76 76),Z953,Z953⟩,⟨Z2141,(R (R Z6046 u24 24) u88 88),Z2141,Z2141⟩,⟨Z3002,Z7450,Z3002,Z3002⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1023,Z5060,Z1023,Z1023⟩,⟨Z2167,Z6147,Z2167,Z2167⟩,⟨(R u127 Z3062 127),(R (R (R Z7509 u24 24) u88 88) u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4440 u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 (R u82 Z1332 82) 90),Z5236,(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨(R Z2344 u111 111),Z6697,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3217,(R Z7648 u92 92),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z518 15),(R Z4773 u72 72),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 Z1545 90),Z5397,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2572 113),Z6854,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3412⟩,⟨⟨(R u15 Z731 15),(R (R Z4929 u76 76) u103 103),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1906 102),(R Z5727 u103 103),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2801 u120 120),Z7131,(R Z2801 u120 120),(R Z2801 u120 120)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4004 u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1075 u81 81),Z5082,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2185,Z6338,Z2185,Z2185⟩,⟨Z3100,(R (R Z7527 u24 24) u88 88),Z3100,Z3100⟩⟩,⟨⟨(R u102 Z293 102),Z4532,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1401,(R Z5265 u120 120),Z1401,Z1401⟩,⟨(R u112 Z2378 112),Z6744,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u63 Z3235 63),Z7722,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z587,(R Z4798 u72 72),Z587,Z587⟩,⟨(R Z1631 u24 24),Z5447,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2634 113),Z6896,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3458⟩,⟨⟨(R u15 Z760 15),(R Z4951 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1969 102),(R (R Z5820 u103 103) u120 120),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2912,Z7169,Z2912,Z2912⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4096 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1129,Z5136,Z1129,Z1129⟩,⟨Z2235,(R (R Z6390 u24 24) u88 88),Z2235,Z2235⟩,⟨(R u63 Z3140 63),(R (R Z7552 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4684 u120 120),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1482,(R Z5310 u120 120),Z1482,Z1482⟩,⟨(R u112 (R u104 Z2491 104) 112),(R (R Z6802 u24 24) u88 88),(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,⟨(R u127 Z3261 127),Z7765,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4853 u72 72),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u102 Z1756 102),(R Z5491 u120 120),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R Z2697 u100 100),(R Z6977 u92 92),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3540⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R (R Z4988 u76 76) u120 120),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z2119,Z5955,Z2119,Z2119⟩,⟨Z2977,(R (R Z7398 u24 24) u88 88),Z2977,Z2977⟩,Z3769⟩⟩,⟨⟨⟨Z162,Z4208,Z162,Z162⟩,⟨(R Z1259 u26 26),(R Z5180 u120 120),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u112 Z2269 112),Z6559,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3195,Z7594,Z3195,Z3195⟩⟩,⟨⟨Z463,(R (R (R Z4743 u72 72) u76 76) u103 103),Z463,Z463⟩,⟨Z1515,Z5350,Z1515,Z1515⟩,⟨(R u113 Z2531 113),Z6830,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3319,Z7836,Z3319,Z3319⟩⟩,⟨⟨Z704,(R (R Z4902 u72 72) u120 120),Z704,Z704⟩,⟨(R u36 Z1827 36),(R Z5635 u120 120),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u113 Z2744 113),(R (R Z7086 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3615⟩,⟨⟨(R Z964 u81 81),(R (R Z5031 u76 76) u103 103),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2145,Z6063,Z2145,Z2145⟩,⟨(R u90 Z3006 90),(R (R Z7491 u24 24) u88 88),(R u90 Z3006 90),(R u90 Z3006 90)⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3882,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1051,Z5066,Z1051,Z1051⟩,⟨Z2172,Z6163,Z2172,Z2172⟩,⟨Z3075,(R (R Z7513 u24 24) u88 88),Z3075,Z3075⟩⟩,⟨⟨(R u65 Z239 65),(R Z4460 u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1341,Z5245,Z1341,Z1341⟩,⟨Z2354,(R (R Z6717 u24 24) u88 88),Z2354,Z2354⟩,⟨Z3221,(R Z7665 u92 92),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z551 79),(R Z4779 u72 72),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5405 u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6871,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3418⟩,⟨⟨(R u15 Z741 15),(R Z4935 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5732,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u63 Z2815 63),Z7136,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4028 u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1086,Z5090,Z1086,Z1086⟩,⟨Z2189,(R (R Z6358 u24 24) u88 88),Z2189,Z2189⟩,⟨Z3111,(R (R Z7531 u24 24) u88 88),Z3111,Z3111⟩⟩,⟨⟨(R u15 Z305 15),(R Z4628 u103 103),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1411,(R Z5286 u103 103),Z1411,Z1411⟩,⟨(R u112 (R u102 Z2385 102) 112),(R (R Z6779 u24 24) u88 88),(R u112 (R u102 Z2385 102) 112),(R u112 (R u102 Z2385 102) 112)⟩,⟨(R u63 Z3241 63),Z7737,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z591,(R (R Z4810 u72 72) u120 120),Z591,Z591⟩,⟨Z1659,Z5453,Z1659,Z1659⟩,⟨Z2647,(R (R Z6946 u24 24) u88 88),Z2647,Z2647⟩,Z3465⟩,⟨⟨(R u15 Z766 15),(R (R Z4958 u76 76) u103 103),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1996,(R Z5826 u103 103),Z1996,Z1996⟩,⟨(R u49 Z2927 49),(R (R Z7307 u24 24) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4112 u76 76) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1154 u24 24),Z5142,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2240 u111 111),(R (R Z6399 u24 24) u88 88),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u127 Z3154 127),(R (R Z7556 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4704,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1495,Z5315,Z1495,Z1495⟩,⟨(R u112 (R Z2503 u111 111) 112),(R Z6806 u92 92),(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨(R u63 Z3266 63),Z7782,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z676,(R Z4858 u72 72),Z676,Z676⟩,⟨(R u36 Z1774 36),(R Z5507 u120 120),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u49 Z2701 49),Z6992,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3557⟩,⟨⟨Z937,(R Z4995 u76 76),Z937,Z937⟩,⟨Z2131,(R (R Z5974 u24 24) u88 88),Z2131,Z2131⟩,⟨(R Z2989 u26 26),(R (R Z7405 u24 24) u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3810⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),(R Z4224 u103 103),(R (R (R Z192 u72 72) u76 76) u100 100),(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨(R u90 Z1265 90),Z5195,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R (R Z2292 u76 76) u100 100),Z6607,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3199,Z7619,Z3199,Z3199⟩⟩,⟨⟨Z481,(R (R (R Z4748 u72 72) u76 76) u120 120),Z481,Z481⟩,⟨(R u90 Z1531 90),(R Z5360 u120 120),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u113 Z2537 113),Z6839,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3326,Z7845,Z3326,Z3326⟩⟩,⟨⟨Z710,(R Z4906 u76 76),Z710,Z710⟩,⟨(R u36 Z1834 36),Z5652,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2755,(R (R Z7091 u24 24) u88 88),Z2755,Z2755⟩,Z3619⟩,⟨⟨(R Z969 u81 81),(R Z5036 u76 76),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2149,Z6083,Z2149,Z2149⟩,⟨Z3012,(R (R Z7496 u24 24) u88 88),Z3012,Z3012⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z3975 u72 72) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1059,Z5071,Z1059,Z1059⟩,⟨Z2176,Z6287,Z2176,Z2176⟩,⟨Z3087,(R (R Z7518 u24 24) u88 88),Z3087,Z3087⟩⟩,⟨⟨Z261,Z4488,Z261,Z261⟩,⟨Z1382,Z5252,Z1382,Z1382⟩,⟨(R (R Z2369 u38 38) u48 48),Z6722,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨Z3225,(R Z7683 u92 92),Z3225,Z3225⟩⟩,⟨⟨(R Z562 u76 76),(R Z4784 u72 72),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5416 u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2598 49),Z6876,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3436⟩,⟨⟨(R u79 Z745 79),(R Z4940 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1959 102),(R Z5740 u120 120),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R Z2855 u103 103) u120 120),Z7142,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,Z3688⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4048 u72 72),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 Z1108 82),Z5115,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2215,(R (R Z6366 u24 24) u88 88),Z2215,Z2215⟩,⟨(R Z3120 u92 92),(R (R Z7536 u24 24) u88 88),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4644 u103 103),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1416 u26 26),(R Z5291 u103 103),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u112 (R u102 Z2389 102) 112),(R (R Z6793 u24 24) u88 88),(R u112 (R u102 Z2389 102) 112),(R u112 (R u102 Z2389 102) 112)⟩,⟨(R u127 Z3249 127),Z7754,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4827 u72 72),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5461 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u36 Z2666 36),(R (R Z6950 u24 24) u88 88),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3503⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4963 u76 76) u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2083,(R Z5837 u103 103),Z2083,Z2083⟩,⟨(R u113 Z2946 113),(R (R Z7314 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3745⟩⟩,⟨⟨⟨Z139,Z4140,Z139,Z139⟩,⟨(R Z1176 u88 88),(R Z5165 u103 103),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2246,Z6503,Z2246,Z2246⟩,⟨(R u127 Z3165 127),(R (R Z7560 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4732,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1500,Z5321,Z1500,Z1500⟩,⟨(R u49 Z2515 49),Z6814,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3273 63),Z7790,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z689,(R Z4883 u72 72),Z689,Z689⟩,⟨(R (R Z1813 u100 100) u103 103),Z5596,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u49 Z2719 49),(R (R Z7054 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3575⟩,⟨⟨Z949,(R (R Z5004 u76 76) u103 103),Z949,Z949⟩,⟨Z2136,Z6023,Z2136,Z2136⟩,⟨Z2994,(R (R Z7409 u24 24) u88 88),Z2994,Z2994⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4248,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1287 u81 81),(R Z5205 u120 120),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2319,Z6623,Z2319,Z2319⟩,⟨Z3209,Z7627,Z3209,Z3209⟩⟩,⟨⟨(R Z485 u26 26),(R Z4752 u72 72),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1535,Z5366,Z1535,Z1535⟩,⟨(R u49 Z2544 49),Z6845,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3375,Z7851,Z3375,Z3375⟩⟩,⟨⟨Z718,(R Z4914 u76 76),Z718,Z718⟩,⟨(R (R u36 Z1844 36) u40 40),Z5662,(R (R u36 Z1844 36) u40 40),(R (R u36 Z1844 36) u40 40)⟩,⟨(R Z2777 u38 38),(R Z7108 u92 92),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3637⟩,⟨⟨Z980,(R (R Z5044 u76 76) u120 120),Z980,Z980⟩,⟨Z2153,Z6107,Z2153,Z2153⟩,⟨(R u63 Z3037 63),(R (R Z7500 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3868,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1006,(R Z5056 u76 76),Z1006,Z1006⟩,⟨Z2164,Z6131,Z2164,Z2164⟩,⟨(R u127 Z3056 127),(R (R (R Z7506 u24 24) u88 88) u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z225 65),Z4352,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 (R u82 Z1323 82) 90),Z5215,(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨Z2341,Z6685,Z2341,Z2341⟩,⟨Z3214,(R Z7643 u92 92),Z3214,Z3214⟩⟩,⟨⟨(R u90 Z505 90),(R Z4769 u72 72),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1540,(R Z5390 u103 103),Z1540,Z1540⟩,⟨(R u113 Z2569 113),Z6851,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3395⟩,⟨⟨Z723,(R Z4924 u76 76),Z723,Z723⟩,⟨(R Z1896 u38 38),Z5707,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u102 Z2796 102),Z7123,(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3988 u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1071 u81 81),Z5077,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2182,Z6311,Z2182,Z2182⟩,⟨Z3096,(R (R Z7523 u24 24) u88 88),Z3096,Z3096⟩⟩,⟨⟨(R u102 Z283 102),(R Z4521 u103 103),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1393,Z5261,Z1393,Z1393⟩,⟨(R u112 Z2375 112),Z6738,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u63 Z3232 63),Z7694,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z582,(R Z4793 u72 72),Z582,Z582⟩,⟨(R Z1627 u24 24),Z5441,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2624 113),Z6882,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3454⟩,⟨⟨(R u79 Z754 79),(R Z4947 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5751 u120 120),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z7165,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4076 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u82 Z1120 82),Z5127,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z2224,(R (R Z6386 u24 24) u88 88),Z2224,Z2224⟩,⟨(R u63 Z3125 63),(R (R Z7543 u24 24) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4668,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1478,Z5302,Z1478,Z1478⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6798 u24 24) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3256 127),Z7761,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4848 u72 72),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1712,(R Z5486 u103 103),Z1712,Z1712⟩,⟨(R (R Z2694 u100 100) u120 120),(R (R Z6956 u24 24) u88 88),(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,Z3531⟩,⟨⟨(R u82 Z903 82),(R (R Z4983 u76 76) u103 103),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z2108,(R Z5860 u120 120),Z2108,Z2108⟩,⟨(R u113 Z2958 113),(R (R Z7319 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4172,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1235,(R Z5175 u120 120),Z1235,Z1235⟩,⟨(R u36 Z2257 36),Z6547,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3185,(R (R Z7565 u24 24) u88 88),Z3185,Z3185⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4738 u72 72) u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1509,Z5341,Z1509,Z1509⟩,⟨(R u113 Z2527 113),(R Z6824 u92 92),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 (R u112 Z3300 112) 127),Z7811,(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨Z695,(R Z4892 u72 72),Z695,Z695⟩,⟨(R u36 Z1821 36),Z5606,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2738 113),(R (R (R Z7083 u24 24) u88 88) u92 92),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3595⟩,⟨⟨Z960,(R Z5011 u76 76),Z960,Z960⟩,⟨Z2142,(R (R Z6047 u24 24) u88 88),Z2142,Z2142⟩,⟨Z3003,Z7458,Z3003,Z3003⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3879,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1025,Z5061,Z1025,Z1025⟩,⟨Z2169,Z6151,Z2169,Z2169⟩,⟨(R u127 Z3063 127),(R (R (R Z7510 u24 24) u88 88) u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4444,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1333 90),(R Z5239 u103 103),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R Z2345 u111 111),Z6703,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3218,(R Z7649 u92 92),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4776 u72 72) u103 103),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1546,(R Z5400 u120 120),Z1546,Z1546⟩,⟨(R u113 Z2573 113),Z6855,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3413⟩,⟨⟨(R u15 Z732 15),(R Z4930 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1923 u103 103),(R (R Z5729 u103 103) u120 120),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨Z2806,Z7132,Z2806,Z2806⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4008 u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1076,(R Z5085 u120 120),Z1076,Z1076⟩,⟨Z2186,Z6343,Z2186,Z2186⟩,⟨Z3105,(R (R Z7528 u24 24) u88 88),Z3105,Z3105⟩⟩,⟨⟨(R Z294 u72 72),(R Z4544 u120 120),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1402,Z5266,Z1402,Z1402⟩,⟨Z2380,Z6745,Z2380,Z2380⟩,⟨(R u63 Z3237 63),Z7725,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z588,(R Z4801 u72 72),Z588,Z588⟩,⟨(R (R Z1653 u88 88) u92 92),Z5448,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u113 Z2635 113),(R (R Z6918 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3460⟩,⟨⟨(R u15 Z761 15),(R Z4953 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1970 102),(R Z5821 u103 103),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u49 Z2917 49),Z7171,(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4100 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1141,Z5137,Z1141,Z1141⟩,⟨(R Z2236 u111 111),(R (R Z6394 u24 24) u88 88),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u127 Z3151 127),(R (R Z7553 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z406,Z4688,Z406,Z406⟩,⟨Z1490,(R Z5311 u120 120),Z1490,Z1490⟩,⟨(R u112 (R u104 Z2495 104) 112),(R (R Z6803 u24 24) u88 88),(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7766,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4854 u72 72),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1762 u100 100),Z5492,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2698 u100 100) u120 120),(R Z6980 u92 92),(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩,Z3542⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R Z4989 u76 76),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z2125,Z5959,Z2125,Z2125⟩,⟨Z2986,(R (R (R Z7399 u24 24) u88 88) u92 92),Z2986,Z2986⟩,Z3771⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z4212,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R Z1260 u26 26),(R Z5190 u120 120),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2271,Z6563,Z2271,Z2271⟩,⟨Z3196,Z7601,Z3196,Z3196⟩⟩,⟨⟨Z472,(R (R Z4744 u72 72) u76 76),Z472,Z472⟩,⟨Z1516,Z5351,Z1516,Z1516⟩,⟨(R u113 Z2532 113),Z6834,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3321,Z7837,Z3321,Z3321⟩⟩,⟨⟨Z705,(R Z4903 u72 72),Z705,Z705⟩,⟨(R u36 Z1828 36),Z5636,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2745 113),(R (R Z7087 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3616⟩,⟨⟨(R Z965 u81 81),(R (R (R Z5033 u76 76) u103 103) u120 120),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2146,Z6067,Z2146,Z2146⟩,⟨(R u90 Z3007 90),(R (R Z7492 u24 24) u88 88),(R u90 Z3007 90),(R u90 Z3007 90)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3883,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1052,Z5067,Z1052,Z1052⟩,⟨Z2173,(R (R Z6238 u24 24) u88 88),Z2173,Z2173⟩,⟨Z3084,(R (R Z7514 u24 24) u88 88),Z3084,Z3084⟩⟩,⟨⟨Z244,Z4464,Z244,Z244⟩,⟨Z1343,Z5246,Z1343,Z1343⟩,⟨Z2355,(R Z6719 u92 92),Z2355,Z2355⟩,⟨Z3222,(R Z7677 u92 92),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4781 u72 72) u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5406,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6873,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3420⟩,⟨⟨(R u79 Z742 79),(R Z4936 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5735 u120 120),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u63 Z2826 63),Z7139,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4032 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1096,Z5091,Z1096,Z1096⟩,⟨Z2211,(R (R Z6362 u24 24) u88 88),Z2211,Z2211⟩,⟨Z3114,(R (R Z7533 u24 24) u88 88),Z3114,Z3114⟩⟩,⟨⟨(R u15 Z308 15),(R Z4632 u103 103),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1412,(R Z5287 u103 103),Z1412,Z1412⟩,⟨(R u112 Z2386 112),Z6783,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u63 Z3244 63),Z7738,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z618,(R Z4811 u72 72),Z618,Z618⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5456 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u36 Z2659 36),(R (R (R Z6947 u24 24) u88 88) u92 92),(R u36 Z2659 36),(R u36 Z2659 36)⟩,Z3467⟩,⟨⟨(R u79 Z787 79),(R Z4959 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1998 u40 40),(R Z5827 u103 103),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u49 Z2932 49),(R (R (R Z7308 u24 24) u88 88) u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4116 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1167,(R Z5145 u120 120),Z1167,Z1167⟩,⟨(R Z2241 u111 111),Z6435,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u127 Z3162 127),(R (R Z7557 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4708,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1496,Z5316,Z1496,Z1496⟩,⟨(R u49 Z2509 49),Z6809,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3268 63),Z7783,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z679,(R (R Z4876 u72 72) u103 103),Z679,Z679⟩,⟨Z1791,Z5508,Z1791,Z1791⟩,⟨(R u49 Z2705 49),Z6998,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3560⟩,⟨⟨Z940,(R (R Z4999 u76 76) u120 120),Z940,Z940⟩,⟨Z2133,Z5991,Z2133,Z2133⟩,⟨(R Z2990 u26 26),(R (R Z7406 u24 24) u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3813⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),Z4228,(R (R (R Z193 u72 72) u76 76) u100 100),(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨(R u90 Z1267 90),Z5197,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2295,Z6611,Z2295,Z2295⟩,⟨Z3200,Z7620,Z3200,Z3200⟩⟩,⟨⟨(R Z482 u26 26),(R (R Z4749 u72 72) u76 76),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u90 Z1532 90),Z5361,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6842,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3351,Z7847,Z3351,Z3351⟩⟩,⟨⟨Z711,(R Z4908 u76 76),Z711,Z711⟩,⟨(R u36 Z1838 36),Z5656,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2764,(R (R Z7092 u24 24) u88 88),Z2764,Z2764⟩,Z3620⟩,⟨⟨Z970,(R (R Z5039 u76 76) u120 120),Z970,Z970⟩,⟨Z2150,Z6087,Z2150,Z2150⟩,⟨Z3018,(R (R Z7497 u24 24) u88 88),Z3018,Z3018⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3976 u72 72) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1063,Z5072,Z1063,Z1063⟩,⟨Z2177,(R (R Z6294 u24 24) u88 88),Z2177,Z2177⟩,⟨Z3091,(R (R Z7519 u24 24) u88 88),Z3091,Z3091⟩⟩,⟨⟨(R Z270 u38 38),Z4492,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1388 u92 92),(R Z5255 u120 120),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2370 u38 38) u48 48),Z6726,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨Z3226,(R Z7684 u92 92),Z3226,Z3226⟩⟩,⟨⟨Z567,(R Z4786 u72 72),Z567,Z567⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5417,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2610 49),Z6877,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3437⟩,⟨⟨(R u79 Z747 79),(R Z4941 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5741,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z2860,Z7158,Z2860,Z2860⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4052 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u82 Z1109 82),Z5116,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2217,(R (R Z6370 u24 24) u88 88),Z2217,Z2217⟩,⟨(R Z3121 u92 92),(R (R Z7537 u24 24) u88 88),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4648 u103 103),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1447,(R Z5295 u120 120),Z1447,Z1447⟩,⟨(R u112 Z2390 112),(R (R (R Z6794 u24 24) u88 88) u92 92),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u127 Z3250 127),Z7755,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4831 u72 72),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5462,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u36 Z2667 36),(R (R Z6951 u24 24) u88 88),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3515⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4964 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2084,(R Z5840 u120 120),Z2084,Z2084⟩,⟨(R u113 Z2952 113),(R (R Z7315 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3746⟩⟩,⟨⟨⟨Z141,Z4144,Z141,Z141⟩,⟨(R Z1177 u88 88),(R Z5166 u103 103),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u36 Z2250 36),Z6515,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u127 Z3166 127),(R (R Z7561 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4733 u72 72) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1502,(R Z5324 u120 120),Z1502,Z1502⟩,⟨(R u49 Z2518 49),Z6815,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3291 127),Z7791,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z690,(R Z4884 u72 72),Z690,Z690⟩,⟨(R (R Z1814 u100 100) u103 103),Z5597,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2727 113),(R (R Z7068 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3585⟩,⟨⟨Z950,(R Z5005 u76 76),Z950,Z950⟩,⟨Z2137,Z6031,Z2137,Z2137⟩,⟨(R u90 Z2995 90),(R (R Z7410 u24 24) u88 88),(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4320,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u90 (R u82 Z1319 82) 90),Z5206,(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨Z2327,Z6659,Z2327,Z2327⟩,⟨Z3210,Z7630,Z3210,Z3210⟩⟩,⟨⟨(R u90 Z491 90),(R Z4757 u72 72),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1536,Z5367,Z1536,Z1536⟩,⟨(R u49 Z2546 49),Z6846,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3376⟩,⟨⟨Z719,(R (R Z4918 u76 76) u120 120),Z719,Z719⟩,⟨Z1871,Z5688,Z1871,Z1871⟩,⟨(R Z2778 u38 38),(R Z7112 u92 92),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3639⟩,⟨⟨Z990,(R Z5045 u76 76),Z990,Z990⟩,⟨Z2154,Z6110,Z2154,Z2154⟩,⟨(R u127 Z3045 127),(R (R (R Z7501 u24 24) u88 88) u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3862⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25590 ok25590)
