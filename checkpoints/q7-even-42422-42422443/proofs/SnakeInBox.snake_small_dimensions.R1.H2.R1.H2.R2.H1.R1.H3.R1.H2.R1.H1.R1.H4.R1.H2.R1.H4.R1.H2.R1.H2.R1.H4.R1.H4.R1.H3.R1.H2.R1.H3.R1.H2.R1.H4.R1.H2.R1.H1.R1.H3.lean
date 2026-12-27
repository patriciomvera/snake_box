import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s26979 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3449251) (lf 57349) (lf 57349)) (node (lf 6510092321) (lf 7896125281440327368728) (lf 6510092321) (lf 6510092321)) (node (lf 131405532717199) (lf 882782499154460684) (lf 131405532717199) (lf 131405532717199)) (node (lf 2105585) (lf 8707908114877520871436) (lf 2105585) (lf 2105585))) (node (node (lf 1138699) (lf 107214597963816) (lf 1138699) (lf 1138699)) (node (lf 11142328850567594852366) (lf 117653515894824) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 66526426882073) (lf 882798991828877354) (lf 66526426882073) (lf 66526426882073)) (node (lf 9445854497302812360888) (lf 7231952429390097743908) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1187981) (lf 981896882039767116) (lf 1187981) (lf 1187981)) (node (lf 66524279136297) (lf 136347495432236) (lf 66524279136297) (lf 66524279136297)) (node (lf 1925283) (lf 115455096979538) (lf 1925283) (lf 1925283)) (node (lf 8657969217) (lf 945853784188928050) (lf 8657969217) (lf 8657969217))) (node (node (lf 6789122479188201341064) (lf 7896125277042280857616) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 15503909063) (lf 1080981565829988416) (lf 15503909063) (lf 15503909063)) (node (lf 15906726059) (lf 8707773004689676255240) (lf 15906726059) (lf 15906726059)) (lf 3391803))) (node (node (node (lf 1335443) (lf 89619861700624) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 9150666008041444212760) (lf 1351717) (lf 1351717)) (node (lf 1843345) (lf 765693306889125908) (lf 1843345) (lf 1843345)) (node (lf 16846315699) (lf 8707628896098669903892) (lf 16846315699) (lf 16846315699))) (node (node (lf 7453250302387237781643) (lf 112163272884268) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1966224) (lf 1116992771199516712) (lf 1966224) (lf 1966224)) (node (lf 9224371956382669815962) (lf 1004418177570586674) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846315739) (lf 8707773020082839044132) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161240211) (lf 1080981571400237142) (lf 14161240211) (lf 14161240211)) (node (lf 136351858475160) (lf 1080983764853276716) (lf 136351858475160) (lf 136351858475160)) (node (lf 15906709733) (lf 1099008059235991647) (lf 15906709733) (lf 15906709733)) (node (lf 3227913) (lf 8707773031077955321912) (lf 3227913) (lf 3227913))) (node (node (lf 14698111123) (lf 8043483061248158040088) (lf 14698111123) (lf 14698111123)) (node (lf 99739700883462732043010058) (lf 8855446073854818779212) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 110016824868412175078228012) (lf 9002677717688710758412) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3211591))) (node (node (node (lf 11074117765) (lf 107212584779800) (lf 11074117765) (lf 11074117765)) (node (lf 819750800901554310) (lf 927827290380140572) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5973368853) (lf 1062930883168428052) (lf 5973368853) (lf 5973368853)) (node (lf 138555110105316) (lf 8707745989688981749780) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 7526974222789667537028) (lf 123156241842228) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 64324987412501) (lf 1135019264605519912) (lf 64324987412501) (lf 64324987412501)) (node (lf 8389402653) (lf 1062972119954849848) (lf 8389402653) (lf 8389402653)) (node (lf 1056879) (lf 8560118003799113007142) (lf 1056879) (lf 1056879))) (node (node (lf 85772108734596) (lf 1135039058432458864) (lf 85772108734596) (lf 85772108734596)) (node (lf 16912957596) (lf 131948912050228) (lf 16912957596) (lf 16912957596)) (node (lf 15638257831) (lf 8707529810309797806088) (lf 15638257831) (lf 15638257831)) (node (lf 3473689) (lf 9002956971651933814852) (lf 3473689) (lf 3473689))) (node (node (lf 270359) (lf 819738698689380376) (lf 270359) (lf 270359)) (node (lf 1679437) (lf 9298167937122211463254) (lf 1679437) (lf 1679437)) (node (lf 7584210991) (lf 8560036924712169029644) (lf 7584210991) (lf 7584210991)) (lf 3424599))) (node (node (node (lf 13355835527) (lf 918820090991108124) (lf 13355835527) (lf 13355835527)) (node (lf 90068884478223274941366282) (lf 7600977378459460927516) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7852302357) (lf 1062939679261450276) (lf 7852302357) (lf 7852302357)) (node (lf 66528306077785) (lf 7453232293481722200100) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 13892706439) (lf 112161125400640) (lf 13892706439) (lf 13892706439)) (node (lf 100617327796375) (lf 100059182432300) (lf 100617327796375) (lf 100617327796375)) (node (lf 140752589668512) (lf 945864779774967878) (lf 140752589668512) (lf 140752589668512)) (node (lf 2023663) (lf 8560118005998136262698) (lf 2023663) (lf 2023663))) (node (node (lf 13745439023113) (lf 981863889644093456) (lf 13745439023113) (lf 13745439023113)) (node (lf 680003) (lf 8265060179407863906358) (lf 680003) (lf 680003)) (node (lf 13282196226605860028456) (lf 8707610875103090622472) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3309863) (lf 1098989367538155594) (lf 3309863) (lf 3309863))) (node (node (lf 1564827) (lf 1080947480969248792) (lf 1564827) (lf 1564827)) (node (lf 130305886871693) (lf 909801897895477256) (lf 130305886871693) (lf 130305886871693)) (node (lf 13577380161132323242088) (lf 882782498684698636) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3211625)))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 1106053) (lf 1106053)) (node (lf 10805780625) (lf 9150503878454858579992) (lf 10805780625) (lf 10805780625)) (node (lf 16174932173) (lf 909804096918732812) (lf 16174932173) (lf 16174932173)) (node (lf 7986896979) (lf 6272631656766815633428) (lf 7986896979) (lf 7986896979))) (node (node (lf 2885804043) (lf 112163272884264) (lf 2885804043) (lf 2885804043)) (node (lf 16040452267) (lf 138546786959400) (lf 16040452267) (lf 16040452267)) (node (lf 66526963769369) (lf 93464864423978) (lf 66526963769369) (lf 66526963769369)) (node (lf 1153058410180968632) (lf 828752497295687716) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1204243) (lf 1080976073842098252) (lf 1204243) (lf 1204243)) (node (lf 66524816023605) (lf 981896874993221676) (lf 66524816023605) (lf 66524816023605)) (node (lf 8929278100447367282850) (lf 1062972121699680338) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050849) (lf 9003056040948131495986) (lf 17249050849) (lf 17249050849))) (node (node (lf 828750302635278472) (lf 9298077826646756917264) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1908935) (lf 1080987063388209216) (lf 1908935) (lf 1908935)) (node (lf 16846250155) (lf 1062924286098604040) (lf 16846250155) (lf 16846250155)) (lf 3408193))) (node (node (node (lf 1409359877) (lf 918841536031588368) (lf 1409359877) (lf 1409359877)) (node (lf 88255274414894044026257412) (lf 819740897712603164) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 6107619411) (lf 1004403881905946644) (lf 6107619411) (lf 6107619411)) (node (lf 68727329415221) (lf 801722103438393364) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 42333143965709) (lf 123156241842220) (lf 42333143965709) (lf 42333143965709)) (node (lf 63225878454323) (lf 113254932676648) (lf 63225878454323) (lf 63225878454323)) (node (lf 6510305309) (lf 1098976173398417458) (lf 6510305309) (lf 6510305309)) (node (lf 16846119099) (lf 1044925280483475492) (lf 16846119099) (lf 16846119099))) (node (node (lf 29139004497941) (lf 1008926169741606979) (lf 29139004497941) (lf 29139004497941)) (node (lf 11585104751532957843482) (lf 1117024657037197356) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16443613413) (lf 6124949611188743929864) (lf 16443613413) (lf 16443613413)) (node (lf 3195149) (lf 1098979471933505592) (lf 3195149) (lf 3195149))) (node (node (lf 1286173) (lf 83566373699608) (lf 1286173) (lf 1286173)) (node (lf 120410416455883) (lf 9298239989218691383372) (lf 120410416455883) (lf 120410416455883)) (node (lf 139104396091621) (lf 7231862344203410636812) (lf 139104396091621) (lf 139104396091621)) (lf 3162443))) (node (node (node (lf 13221798021) (lf 963859940656201752) (lf 13221798021) (lf 13221798021)) (node (lf 31338833174565) (lf 1080949679992438812) (lf 31338833174565) (lf 31338833174565)) (node (lf 7852417093) (lf 1004393987374891044) (lf 7852417093) (lf 7852417093)) (node (lf 7986667575) (lf 8560199058696801173524) (lf 7986667575) (lf 7986667575))) (node (node (lf 918820095555379332) (lf 918834390481076278) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 64324987297813) (lf 1008923970718318632) (lf 64324987297813) (lf 64324987297813)) (node (lf 8389238813) (lf 909834883244310596) (lf 8389238813) (lf 8389238813)) (node (lf 974943) (lf 7748515307749944885286) (lf 974943) (lf 974943))) (node (node (lf 3691175955) (lf 684626312492679184) (lf 3691175955) (lf 3691175955)) (node (lf 516151) (lf 1008918473160097844) (lf 516151) (lf 516151)) (node (lf 16577781927) (lf 6789140484234552836104) (lf 16577781927) (lf 16577781927)) (node (lf 3408159) (lf 8707908145663846449220) (lf 3408159) (lf 3408159))) (node (node (lf 221199) (lf 927825091356885016) (lf 221199) (lf 221199)) (node (lf 7315497035) (lf 9150666047623862812768) (lf 7315497035) (lf 7315497035)) (node (lf 16175194319) (lf 7305676342096147333132) (lf 16175194319) (lf 16175194319)) (lf 3375457))) (node (node (node (lf 7305658333200028598407) (lf 927848736091652124) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 129205167055019) (lf 8855355975473992138780) (lf 129205167055019) (lf 129205167055019)) (node (lf 135804116164807) (lf 1004396186532397094) (lf 135804116164807) (lf 135804116164807)) (node (lf 66527500640313) (lf 9002758795676143108132) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 9346855575561) (lf 119859854393408) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653869361651925142) (lf 117653515960364) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 106994141370981130044981282) (lf 1062958370959122502) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1958079) (lf 8707755008982864412714) (lf 1958079) (lf 1958079))) (node (node (lf 48930482233353) (lf 918813493921415184) (lf 48930482233353) (lf 48930482233353)) (node (lf 1728707) (lf 9150593966940080570422) (lf 1728707) (lf 1728707)) (node (lf 16175145189) (lf 9002812823478508863496) (lf 16175145189) (lf 16175145189)) (node (lf 3391789) (lf 1062964968028831826) (lf 3391789) (lf 3391789))) (node (node (lf 1826967) (lf 7527091320773662916632) (lf 1826967) (lf 1826967)) (node (lf 130305886822541) (lf 74773166751752) (lf 130305886822541) (lf 130305886822541)) (node (lf 1657395039200706664) (lf 891789697939456012) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3244397)))) (node (node (node (node (lf 1597573) (lf 3359103) (lf 1597573) (lf 1597573)) (node (lf 303139) (lf 8265105198911463276568) (lf 303139) (lf 303139)) (node (lf 1695889) (lf 122604942458892) (lf 1695889) (lf 1695889)) (node (lf 7718199347) (lf 738671708655091732) (lf 7718199347) (lf 7718199347))) (node (node (lf 10403029131) (lf 123156241842216) (lf 10403029131) (lf 10403029131)) (node (lf 131403384971407) (lf 117653515960360) (lf 131403384971407) (lf 131403384971407)) (node (lf 138003407855819) (lf 1062972119015325738) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615675) (lf 7453367401470543560740) (lf 8389615675) (lf 8389615675))) (node (node (lf 5570453523) (lf 1135019269370642508) (lf 5570453523) (lf 5570453523)) (node (lf 35737953443865) (lf 1008919572671741996) (lf 35737953443865) (lf 35737953443865)) (node (lf 7047258181) (lf 127558314950744) (lf 7047258181) (lf 7047258181)) (node (lf 3187075) (lf 7748515317645549535288) (lf 3187075) (lf 3187075))) (node (node (lf 6107144219) (lf 8855446040869469945872) (lf 6107144219) (lf 6107144219)) (node (lf 15637979273) (lf 8043708269816829296716) (lf 15637979273) (lf 15637979273)) (node (lf 59930564993069) (lf 6051198665889813790732) (lf 59930564993069) (lf 59930564993069)) (lf 3522881))) (node (node (node (lf 2483134469) (lf 1080971122617221136) (lf 2483134469) (lf 2483134469)) (node (lf 125355399856260) (lf 1008892084880736284) (lf 125355399856260) (lf 125355399856260)) (node (lf 1089990970954113218) (lf 1004411578487455764) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8389566517) (lf 7748461254658811691028) (lf 8389566517) (lf 8389566517))) (node (node (lf 81000834017446539126980612) (lf 918829992434565166) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 133603213598867) (lf 131948912050216) (lf 133603213598867) (lf 133603213598867)) (node (lf 8389353549) (lf 882806686598291512) (lf 8389353549) (lf 8389353549)) (node (lf 139105067245805) (lf 9003056033251550101540) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 83417800140907063963435012) (lf 1117012567442522202) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12550758555) (lf 100059853537332) (lf 12550758555) (lf 12550758555)) (node (lf 16443547813) (lf 7231754255613330292744) (lf 16443547813) (lf 16443547813)) (node (lf 3375377) (lf 7453376426261984362564) (lf 3375377) (lf 3375377))) (node (node (lf 10537361557) (lf 927825091356852248) (lf 10537361557) (lf 10537361557)) (node (lf 129207314800843) (lf 8855446074954330406990) (lf 129207314800843) (lf 129207314800843)) (node (lf 1135039063399416036) (lf 738667310608580620) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3342667))) (node (node (node (lf 2617319431) (lf 1008913529116033048) (lf 2617319431) (lf 2617319431)) (node (lf 57728185999399) (lf 918820090991247388) (lf 57728185999399) (lf 57728185999399)) (node (lf 958553) (lf 882795693293994020) (lf 958553) (lf 958553)) (node (lf 16712130743) (lf 9002956945263654748180) (lf 16712130743) (lf 16712130743))) (node (node (lf 5301985295) (lf 1008913531129298998) (lf 5301985295) (lf 5301985295)) (node (lf 1499191) (lf 1080983764853276712) (lf 1499191) (lf 1499191)) (node (lf 778327) (lf 107758515585092) (lf 778327) (lf 778327)) (node (lf 2105591) (lf 8707773021182350671910) (lf 2105591) (lf 2105591))) (node (node (lf 10268893319) (lf 702640709391581200) (lf 10268893319) (lf 10268893319)) (node (lf 1564847) (lf 1008923970718318644) (lf 1564847) (lf 1564847)) (node (lf 62129454243881) (lf 8560027915313891016712) (lf 62129454243881) (lf 62129454243881)) (node (lf 3522847) (lf 8707773038774536716358) (lf 3522847) (lf 3522847))) (node (node (lf 86441664369572614215221262) (lf 1116976278525018136) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 5167947789) (lf 1004379691844468744) (lf 5167947789) (lf 5167947789)) (node (lf 16040911055) (lf 9002812825677532119052) (lf 16040911055) (lf 16040911055)) (lf 3514795))) (node (node (node (lf 9739988966106397196292) (lf 1080953531236483100) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1053937981793255562) (lf 8043744272225569259548) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1108007568553951382) (lf 1004410480183771174) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905775554793) (lf 7305676355290286866468) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1224996691971784712) (lf 131954482479168) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 35737953558581) (lf 100059853537324) (lf 35737953558581) (lf 35737953558581)) (node (lf 1876163) (lf 1004418179181199434) (lf 1876163) (lf 1876163)) (node (lf 8658067577) (lf 8707908131370195288106) (lf 8658067577) (lf 8658067577))) (node (node (lf 84628054252200188107210760) (lf 8264925050528321617936) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1026932878448541828) (lf 963882476215304256) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1925227) (lf 8707691939896383438856) (lf 1925227) (lf 1925227)) (node (lf 3506479) (lf 1099005860212703320) (lf 3506479) (lf 3506479))) (node (node (lf 2214830097) (lf 7527109335172172431384) (lf 2214830097) (lf 2214830097)) (node (lf 12322920488879339945998) (lf 1062972116733624328) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194345) (lf 909804096448970764) (lf 16175194345) (lf 16175194345)) (lf 3375473)))) (node (node (node (node (lf 1597575) (lf 3506559) (lf 1597575) (lf 1597575)) (node (lf 1351843) (lf 8265123213309972791320) (lf 1351843) (lf 1351843)) (node (lf 1679505) (lf 1098955282677751820) (lf 1679505) (lf 1679505)) (node (lf 16443662515) (lf 8560036929110215540756) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624270987) (lf 138551552344104) (lf 13624270987) (lf 13624270987)) (node (lf 1966254) (lf 100059853537320) (lf 1966254) (lf 1966254)) (node (lf 1126021967331868874) (lf 1004410480989077554) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 16980599027) (lf 8707745998485074772004) (lf 16980599027) (lf 16980599027))) (node (node (lf 14161191059) (lf 1135020368882270286) (lf 14161191059) (lf 14161191059)) (node (lf 136901614297241) (lf 1008923970718318636) (lf 136901614297241) (lf 136901614297241)) (node (lf 7315693605) (lf 134155384815704) (lf 7315693605) (lf 7315693605)) (node (lf 3318163) (lf 9002893914660080746552) (lf 3318163) (lf 3318163))) (node (node (lf 10537361547) (lf 702645107706527768) (lf 10537361547) (lf 10537361547)) (node (lf 50033081294923) (lf 8265105227498765598796) (lf 50033081294923) (lf 50033081294923)) (node (lf 68726792233005) (lf 7453151215494289850380) (lf 68726792233005) (lf 68726792233005)) (lf 3227973))) (node (node (node (lf 9463472261) (lf 89620398571544) (lf 9463472261) (lf 9463472261)) (node (lf 88859811084653856798556166) (lf 783712100156801052) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8929206034056095482002) (lf 81370236518420) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1135043461982863588) (lf 9002839851673342902292) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 86321394720901) (lf 1080971124630487086) (lf 86321394720901) (lf 86321394720901)) (node (lf 1089973376418857106) (lf 963882476215304232) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1024097) (lf 1004418177973239864) (lf 1024097) (lf 1024097)) (node (lf 17249050869) (lf 7231952430489609371686) (lf 17249050869) (lf 17249050869))) (node (node (lf 702645114753925252) (lf 1117015863829921888) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1523868) (lf 113254932676660) (lf 1523868) (lf 1523868)) (node (lf 7047274535) (lf 8707493781512778776584) (lf 7047274535) (lf 7047274535)) (node (lf 3522833) (lf 8707773037675025088580) (lf 3522833) (lf 3522833))) (node (node (lf 10805813389) (lf 1116976278524985368) (lf 10805813389) (lf 10805813389)) (node (lf 8043708269824413548682) (lf 9150566962934502342742) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1135039063399366860) (lf 6272640659568023879692) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3539279))) (node (node (node (lf 10134560903) (lf 85764860043292) (lf 10134560903) (lf 10134560903)) (node (lf 57727112224777) (lf 981870486714056732) (lf 57727112224777) (lf 57727112224777)) (node (lf 7852466197) (lf 1004413778584485924) (lf 7852466197) (lf 7852466197)) (node (lf 16577781943) (lf 9003074038853966594068) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892722831) (lf 918841538850160698) (lf 13892722831) (lf 13892722831)) (node (lf 101717107957911) (lf 1135030259721961512) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827031) (lf 1062972120760156228) (lf 1827031) (lf 1827031)) (node (lf 2056439) (lf 9002812842170206535722) (lf 2056439) (lf 2056439))) (node (node (lf 14429642887) (lf 9150287701274697891856) (lf 14429642887) (lf 14429642887)) (node (lf 1441222253865320480) (lf 1135030259721961524) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 13282196226605860044900) (lf 7231871349203642138632) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3260709) (lf 8560235117180634153034) (lf 3260709) (lf 3260709))) (node (node (lf 1564833) (lf 918817891967991832) (lf 1564833) (lf 1564833)) (node (lf 15906480331) (lf 1004396184519131144) (lf 15906480331) (lf 15906480331)) (node (lf 1974385) (lf 8560117989505461846028) (lf 1974385) (lf 1974385)) (lf 3228003))) (node (node (node (lf 10268778631) (lf 10939105320) (lf 10268778631) (lf 10268778631)) (node (lf 59926403964941) (lf 3490021416) (lf 59926403964941) (lf 59926403964941)) (node (lf 8120901719) (lf 1062972118746890278) (lf 8120901719) (lf 8120901719)) (node (lf 141303956283577) (lf 8707628904894762926116) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 88520417976457) (lf 927853686511222860) (lf 88520417976457) (lf 88520417976457)) (node (lf 35737953558569) (lf 113254932676652) (lf 35737953558569) (lf 35737953558569)) (node (lf 1892547) (lf 1044946171204460618) (lf 1892547) (lf 1892547)) (node (lf 8658034801) (lf 882803389405626418) (lf 8658034801) (lf 8658034801))) (node (node (lf 88520954912905) (lf 8264961079325340647440) (lf 88520954912905) (lf 88520954912905)) (node (lf 12027736546106338197510) (lf 1117004865827602496) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7181262891) (lf 8560172030501967134728) (lf 7181262891) (lf 7181262891)) (lf 3359031)) (node (node (lf 4362346521) (lf 1080947480969347096) (lf 4362346521) (lf 4362346521)) (node (lf 13893197967) (lf 1004392886252634124) (lf 13893197967) (lf 13893197967)) (node (lf 17248952557) (lf 945832893468000268) (lf 17248952557) (lf 17248952557)) (lf 3539313))))) (node (node (node (node (node (lf 90117) (lf 3473785) (lf 90117) (lf 90117)) (node (lf 10805813401) (lf 8043699234030272217112) (lf 10805813401) (lf 10805813401)) (node (lf 8781650092016033906830) (lf 1004410478438940684) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1990771) (lf 9003056020057410568204) (lf 1990771) (lf 1990771))) (node (node (lf 1812045835) (lf 10939269160) (lf 1812045835) (lf 1812045835)) (node (lf 11142328850567594819598) (lf 123151745122344) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8120967257) (lf 1004410480452206634) (lf 8120967257) (lf 8120967257)) (node (lf 1153058410315284664) (lf 7305739405685070168100) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10805715081) (lf 1008918477656555596) (lf 10805715081) (lf 10805715081)) (node (lf 66524279136281) (lf 138546787123244) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990851) (lf 122609640079442) (lf 1990851) (lf 1990851)) (node (lf 8657838145) (lf 1062947375842787378) (lf 8657838145) (lf 8657838145))) (node (node (lf 720660063086346376) (lf 8265060158517142978576) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 14430036103) (lf 1008926169741606976) (lf 14430036103) (lf 14430036103)) (node (lf 16040943819) (lf 9002920909869565952008) (lf 16040943819) (lf 16040943819)) (lf 3440955))) (node (node (node (lf 1597587) (lf 107212047745040) (lf 1597587) (lf 1597587)) (node (lf 29140078370853) (lf 9298239960631389061144) (lf 29140078370853) (lf 29140078370853)) (node (lf 1974417) (lf 1004396185324437524) (lf 1974417) (lf 1974417)) (node (lf 16309182643) (lf 9002776801278559600660) (lf 16309182643) (lf 16309182643))) (node (node (lf 1155085) (lf 113262784528428) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 1135007169977434152) (lf 1466419) (lf 1466419)) (node (lf 794715) (lf 97862910935090) (lf 794715) (lf 794715)) (node (lf 16846315707) (lf 9002920925262728740900) (lf 16846315707) (lf 16846315707))) (node (node (lf 14161436819) (lf 1117010366271782998) (lf 14161436819) (lf 14161436819)) (node (lf 16644513944) (lf 1080987063388209196) (lf 16644513944) (lf 16644513944)) (node (lf 16443580645) (lf 1099008066416705644) (lf 16443580645) (lf 16443580645)) (node (lf 3293449) (lf 945857082723811384) (lf 3293449) (lf 3293449))) (node (node (lf 12550627467) (lf 8264843990133075312664) (lf 12550627467) (lf 12550627467)) (node (lf 99740291179273090748661770) (lf 9150593979034708475980) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 110016824881924623227781164) (lf 6125057699778824273932) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3227975))) (node (node (node (lf 13221601413) (lf 918823944382414872) (lf 13221601413) (lf 13221601413)) (node (lf 1035927981531652258) (lf 963856087935975452) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 680005) (lf 1062972117538930708) (lf 680005) (lf 680005)) (node (lf 2023543) (lf 9002893894868871446548) (lf 2023543) (lf 2023543))) (node (node (lf 918813498284261508) (lf 123158389325876) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 31339638464533) (lf 981897974504865832) (lf 31339638464533) (lf 31339638464533)) (node (lf 1024077) (lf 1098979471933562936) (lf 1024077) (lf 1024077)) (node (lf 1056863) (lf 8707691956389057855526) (lf 1056863) (lf 1056863))) (node (node (lf 1237015) (lf 1135043458626453624) (lf 1237015) (lf 1237015)) (node (lf 2064540) (lf 136347495432244) (lf 2064540) (lf 2064540)) (node (lf 16040911047) (lf 9002677715489687502856) (lf 16040911047) (lf 16040911047)) (node (lf 3490073) (lf 1044942872669519940) (lf 3490073) (lf 3490073))) (node (node (lf 270351) (lf 837753097467297816) (lf 270351) (lf 270351)) (node (lf 5167996997) (lf 8855446081551400173658) (lf 5167996997) (lf 5167996997)) (node (lf 7449731119) (lf 8707610877302113878028) (lf 7449731119) (lf 7449731119)) (lf 3490135))) (node (node (node (lf 11208417415) (lf 918823944650850332) (lf 11208417415) (lf 11208417415)) (node (lf 90068884532266470469812234) (lf 7896125283639350624284) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1761367) (lf 1062972118612672548) (lf 1761367) (lf 1761367)) (node (lf 66528306077753) (lf 747687704002871332) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13892968591) (lf 112163272884288) (lf 13892968591) (lf 13892968591)) (node (lf 135801968418983) (lf 4295393324) (lf 135801968418983) (lf 135801968418983)) (node (lf 843877) (lf 1004418178912763974) (lf 843877) (lf 843877)) (node (lf 2023647) (lf 8707691958588081111082) (lf 2023647) (lf 2023647))) (node (node (lf 31337759285257) (lf 1008885487810969616) (lf 31337759285257) (lf 31337759285257)) (node (lf 1614019) (lf 9150503894947532996662) (lf 1614019) (lf 1614019)) (node (lf 136905372803303) (lf 7231889363602151653384) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162411) (lf 8707908148962381332554) (lf 3162411) (lf 3162411))) (node (node (lf 1826971) (lf 1116976278525083672) (lf 1826971) (lf 1826971)) (node (lf 15906480325) (lf 1004413776705437704) (lf 15906480325) (lf 15906480325)) (node (lf 1657386792662171752) (lf 8707745985290935238668) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3228009)))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 1138821) (lf 1138821)) (node (lf 15100813465) (lf 9298077831044803428376) (lf 15100813465) (lf 15100813465)) (node (lf 13893214353) (lf 1004413776973873164) (lf 13893214353) (lf 13893214353)) (node (lf 7986896947) (lf 6789140490831622602772) (lf 7986896947) (lf 7986896947))) (node (node (lf 2885902347) (lf 113262784528424) (lf 2885902347) (lf 2885902347)) (node (lf 11745419407) (lf 100059182432296) (lf 11745419407) (lf 11745419407)) (node (lf 12691900407449987498008) (lf 122606955724842) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 2056315) (lf 8560118002699601379364) (lf 2056315) (lf 2056315))) (node (node (lf 3422724115) (lf 1117004868713644108) (lf 3422724115) (lf 3422724115)) (node (lf 31339638497305) (lf 1008918473160097836) (lf 31339638497305) (lf 31339638497305)) (node (lf 1876069) (lf 1098993765584724050) (lf 1876069) (lf 1876069)) (node (lf 17249018097) (lf 9003074055346641010738) (lf 17249018097) (lf 17249018097))) (node (node (lf 828750302635262088) (lf 8265069165716397735952) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1630345) (lf 1117015860944044096) (lf 1630345) (lf 1630345)) (node (lf 15772246187) (lf 1098953083654438920) (lf 15772246187) (lf 15772246187)) (lf 3440961))) (node (node (node (lf 2483101701) (lf 981891930814890000) (lf 2483101701) (lf 2483101701)) (node (lf 11074289796) (lf 85766202261532) (lf 11074289796) (lf 11074289796)) (node (lf 5839151123) (lf 882786897200971796) (lf 5839151123) (lf 5839151123)) (node (lf 8389599349) (lf 8707664924895688933396) (lf 8389599349) (lf 8389599349))) (node (node (lf 42334217707533) (lf 123158389325868) (lf 42334217707533) (lf 42334217707533)) (node (lf 63225878437907) (lf 117653516058664) (lf 63225878437907) (lf 63225878437907)) (node (lf 745549) (lf 1098983324385181746) (lf 745549) (lf 745549)) (node (lf 2072701) (lf 1062939679261392932) (lf 2072701) (lf 2072701))) (node (node (lf 1946361877) (lf 1008926176385433690) (lf 1946361877) (lf 1946361877)) (node (lf 12550824107) (lf 1135039055815114796) (lf 12550824107) (lf 12550824107)) (node (lf 15906676933) (lf 6272523563778688778248) (lf 15906676933) (lf 15906676933)) (node (lf 3244301) (lf 8707908139066776682552) (lf 3244301) (lf 3244301))) (node (node (lf 1946329101) (lf 819738698689347608) (lf 1946329101) (lf 1946329101)) (node (lf 129207314784459) (lf 8043744299713359953998) (lf 129207314784459) (lf 129207314784459)) (node (lf 139104396091597) (lf 7305649320498383061004) (lf 139104396091597) (lf 139104396091597)) (lf 3195211))) (node (node (node (lf 7231862348606289805445) (lf 963877532842246168) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 22542605918217) (lf 1116978477548273692) (lf 22542605918217) (lf 22542605918217)) (node (lf 5570600981) (lf 1004396186398179364) (lf 5570600981) (lf 5570600981)) (node (lf 16712130803) (lf 8707773011286746021908) (lf 16712130803) (lf 16712130803))) (node (node (lf 1171471) (lf 918841538581725238) (lf 1171471) (lf 1171471)) (node (lf 11363716797751741530148) (lf 1117010363385823272) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1826911) (lf 1004413780731969604) (lf 1826911) (lf 1826911)) (node (lf 909407) (lf 882796792335859750) (lf 909407) (lf 909407))) (node (node (lf 5838659603) (lf 7526956208386795044880) (lf 5838659603) (lf 5838659603)) (node (lf 516143) (lf 1117004865827602484) (lf 516143) (lf 516143)) (node (lf 15503777959) (lf 7231862342004387381256) (lf 15503777959) (lf 15503777959)) (node (lf 3440927) (lf 9003056050843736145988) (lf 3440927) (lf 3440927))) (node (node (lf 188431) (lf 963853888912719896) (lf 188431) (lf 188431)) (node (lf 5167996941) (lf 9298240000213807661152) (lf 5167996941) (lf 5167996941)) (node (lf 16175194287) (lf 765688908372852748) (lf 16175194287) (lf 16175194287)) (lf 3440993))) (node (node (node (lf 1122313) (lf 963877533110681628) (lf 1122313) (lf 1122313)) (node (lf 129204361715851) (lf 9150503880653881835548) (lf 129204361715851) (lf 129204361715851)) (node (lf 135804116164759) (lf 1004400584578973734) (lf 135804116164759) (lf 135804116164759)) (node (lf 113643749955258445950943320) (lf 6567806592340562624548) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 18143082815497) (lf 123156241842240) (lf 18143082815497) (lf 18143082815497)) (node (lf 9076653869361651826838) (lf 119852807651372) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1892581) (lf 1062972120894373958) (lf 1892581) (lf 1892581)) (node (lf 1827007) (lf 8707773023381373927466) (lf 1827007) (lf 1827007))) (node (node (lf 48932092846089) (lf 1008885487811002384) (lf 48932092846089) (lf 48932092846089)) (node (lf 1613893) (lf 8265060181606887161914) (lf 1613893) (lf 1613893)) (node (lf 16712016101) (lf 7231952413996934955016) (lf 16712016101) (lf 16712016101)) (node (lf 3359023) (lf 1098993765584666706) (lf 3359023) (lf 3359023))) (node (node (lf 1826959) (lf 7896026202248525037592) (lf 1826959) (lf 1826959)) (node (lf 1062962225558880396) (lf 122604674023432) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175194349) (lf 8560181039900245147660) (lf 16175194349) (lf 16175194349)) (lf 3309933)))) (node (node (node (node (lf 1138823) (lf 3383707) (lf 1138823) (lf 1138823)) (node (lf 319523) (lf 8855401009271242670104) (lf 319523) (lf 319523)) (node (lf 16174932113) (lf 1044912086343999500) (lf 16174932113) (lf 16174932113)) (node (lf 16577896691) (lf 8560027921910960783380) (lf 16577896691) (lf 16577896691))) (node (node (lf 11476770955) (lf 123158389325864) (lf 11476770955) (lf 11476770955)) (node (lf 8781505959233624260750) (lf 123151745187880) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 120410684874907) (lf 1098971775352168490) (lf 120410684874907) (lf 120410684874907)) (node (lf 8255332443) (lf 7748515306650433257508) (lf 8255332443) (lf 8255332443))) (node (node (lf 10134659219) (lf 981897981551394894) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023593) (lf 1080977167783411756) (lf 66524816023593) (lf 66524816023593)) (node (lf 7047258149) (lf 129749620613208) (lf 7047258149) (lf 7047258149)) (node (lf 3219847) (lf 882806687940509752) (lf 3219847) (lf 3219847))) (node (node (lf 3959644179) (lf 9150593946049359642640) (lf 3959644179) (lf 3959644179)) (node (lf 1908873) (lf 8265069198701746569292) (lf 1908873) (lf 1908873)) (node (lf 68727060930637) (lf 6272559594774731063308) (lf 68727060930637) (lf 68727060930637)) (lf 3547567))) (node (node (node (lf 4630618117) (lf 1135014318145765392) (lf 4630618117) (lf 4630618117)) (node (lf 1368103) (lf 1080949679992406044) (lf 1368103) (lf 1368103)) (node (lf 981902380672499858) (lf 909808494965243924) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 139104933028083) (lf 828743701202665492) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 81000834017453136196747268) (lf 981891932828155950) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 837769598262853778) (lf 136347495432232) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6107537437) (lf 882806688410271800) (lf 6107537437) (lf 6107537437)) (node (lf 16980599029) (lf 9003074047650059616292) (lf 16980599029) (lf 16980599029))) (node (node (lf 86321931657363) (lf 1135026965952036954) (lf 86321931657363) (lf 86321931657363)) (node (lf 16845856939) (lf 1008906378532012084) (lf 16845856939) (lf 16845856939)) (node (lf 15369543845) (lf 7453115184498247565320) (lf 15369543845) (lf 15369543845)) (node (lf 3440913) (lf 7748542345840383574084) (lf 3440913) (lf 3440913))) (node (node (lf 10537361549) (lf 963853888912687128) (lf 10537361549) (lf 10537361549)) (node (lf 120410416439435) (lf 9150593980134220103758) (lf 120410416439435) (lf 120410416439435)) (node (lf 1080994218402152652) (lf 8560027917512914272268) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3359055))) (node (node (node (lf 4764803079) (lf 1080971123154092056) (lf 4764803079) (lf 4764803079)) (node (lf 57727112241161) (lf 1008892084880834588) (lf 57727112241161) (lf 57727112241161)) (node (lf 729109) (lf 1004410480049553444) (lf 729109) (lf 729109)) (node (lf 16577880279) (lf 1062930883168370708) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731956875) (lf 1080971125167358006) (lf 9731956875) (lf 9731956875)) (node (lf 93696104730989123407855638) (lf 1117012562409111592) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778319) (lf 122608700555332) (lf 778319) (lf 778319)) (node (lf 2105583) (lf 1044926379995103270) (lf 2105583) (lf 2105583))) (node (node (lf 12282175639) (lf 702640709660016656) (lf 12282175639) (lf 12282175639)) (node (lf 1441187619047669792) (lf 1008926169741606964) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 66528037642341) (lf 8707601867903835865096) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178789) (lf 1044943972181147718) (lf 3178789) (lf 3178789))) (node (node (lf 1319067) (lf 1134990677302935576) (lf 1319067) (lf 1319067)) (node (lf 59928551661581) (lf 666607518017028104) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911023) (lf 7231952416195958210572) (lf 16040911023) (lf 16040911023)) (lf 3539297))) (node (node (node (lf 9740061023700435124228) (lf 1080971123422527516) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1053944578863022218) (lf 8265123215508996046876) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1108007568553853078) (lf 1004411579695415334) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905775554745) (lf 7453250307880231714852) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1224996691971768328) (lf 136352529055808) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 31339772813353) (lf 918834384642424876) (lf 31339772813353) (lf 31339772813353)) (node (lf 1876131) (lf 111057050468426) (lf 1876131) (lf 1876131)) (node (lf 8658067569) (lf 7231952437086679138354) (lf 8658067569) (lf 8658067569))) (node (node (lf 84122774184073) (lf 79169132593168) (lf 84122774184073) (lf 84122774184073)) (node (lf 1630279) (lf 981896874993221696) (lf 1630279) (lf 1630279)) (node (lf 8255283307) (lf 9002839845076273135624) (lf 8255283307) (lf 8255283307)) (node (lf 3162419) (lf 1099008059235991640) (lf 3162419) (lf 3162419))) (node (node (lf 4362346525) (lf 918817891968090136) (lf 4362346525) (lf 4362346525)) (node (lf 12322920488879339913230) (lf 1098953083654496264) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1974511) (lf 8560199054298754662412) (lf 1974511) (lf 1974511)) (lf 3457393)))) (node (node (node (node (lf 1204363) (lf 3539327) (lf 1204363) (lf 1204363)) (node (lf 1368227) (lf 8855446045267516456984) (lf 1368227) (lf 1368227)) (node (lf 15101173905) (lf 738671709124853780) (lf 15101173905) (lf 15101173905)) (node (lf 16577880275) (lf 9002758786880050085908) (lf 16577880275) (lf 16577880275))) (node (node (lf 11476885643) (lf 10939269164) (lf 11476885643) (lf 11476885643)) (node (lf 16107552912) (lf 918834384642424872) (lf 16107552912) (lf 16107552912)) (node (lf 999919527894007962) (lf 891810589130145842) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 16980599019) (lf 8707755005684329529380) (lf 16980599019) (lf 16980599019))) (node (node (lf 12013723795) (lf 981902379597906006) (lf 12013723795) (lf 12013723795)) (node (lf 12416630936) (lf 1080981565829988396) (lf 12416630936) (lf 12416630936)) (node (lf 7852564549) (lf 1062977062656868447) (lf 7852564549) (lf 7852564549)) (node (lf 3326211) (lf 891813887195267128) (lf 3326211) (lf 3326211))) (node (node (lf 12550643867) (lf 702645108243398680) (lf 12550643867) (lf 12550643867)) (node (lf 58829174317131) (lf 9150548943038434689100) (lf 58829174317131) (lf 58829174317131)) (node (lf 110016824881924623630630988) (lf 666609716570521612) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3293509))) (node (node (node (lf 10000343173) (lf 878297595049787416) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120682653817520134) (lf 85765396987932) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 729171) (lf 122605479329812) (lf 729171) (lf 729171)) (node (lf 138555110105330) (lf 7453367392674450538516) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 112710479126669) (lf 10939269172) (lf 112710479126669) (lf 112710479126669)) (node (lf 31339638579237) (lf 1008918473160097832) (lf 31339638579237) (lf 31339638579237)) (node (lf 794653) (lf 105015709204536) (lf 794653) (lf 794653)) (node (lf 17249050861) (lf 7305739406784581795878) (lf 17249050861) (lf 17249050861))) (node (node (lf 85772108734610) (lf 1117015865977405536) (lf 85772108734610) (lf 85772108734610)) (node (lf 2064570) (lf 117653516058676) (lf 2064570) (lf 2064570)) (node (lf 6912794663) (lf 9002641686692668473352) (lf 6912794663) (lf 6912794663)) (node (lf 3277077) (lf 9002920942854914785348) (lf 3277077) (lf 3277077))) (node (node (lf 10537312397) (lf 1134990677302902808) (lf 10537312397) (lf 10537312397)) (node (lf 8634004080183119200394) (lf 9298140915524447191126) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1957999) (lf 6789149493632830849036) (lf 1957999) (lf 1957999)) (lf 3227987))) (node (node (node (lf 11208302727) (lf 89620667007004) (lf 11208302727) (lf 11208302727)) (node (lf 57728185999369) (lf 1008892084880932892) (lf 57728185999369) (lf 57728185999369)) (node (lf 958533) (lf 1004418176631062564) (lf 958533) (lf 958533)) (node (lf 16577650871) (lf 6272640672762163413028) (lf 16577650871) (lf 16577650871))) (node (node (lf 11745222795) (lf 981891933633462330) (lf 11745222795) (lf 11745222795)) (node (lf 135802102669491) (lf 1117024657037197352) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827023) (lf 1098986069003329604) (lf 1827023) (lf 1827023)) (node (lf 2056431) (lf 7231952432688632627242) (lf 2056431) (lf 2056431))) (node (node (lf 14429905047) (lf 9297861653864642740240) (lf 14429905047) (lf 14429905047)) (node (lf 565315) (lf 918834384642506806) (lf 565315) (lf 565315)) (node (lf 13282160193960349040680) (lf 7453232278088559411208) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3309861) (lf 8707809069770579001418) (lf 3309861) (lf 3309861))) (node (node (lf 1826977) (lf 927825091356950552) (lf 1826977) (lf 1826977)) (node (lf 13758980237) (lf 882780300131205128) (lf 13758980237) (lf 13758980237)) (node (lf 62129856946281) (lf 8707691942095406694412) (lf 62129856946281) (lf 62129856946281)) (lf 3309923))) (node (node (node (lf 10268778629) (lf 107214061027368) (lf 10268778629) (lf 10268778629)) (node (lf 59926403915789) (lf 100059182366760) (lf 59926403915789) (lf 59926403915789)) (node (lf 5973401625) (lf 1098969576328912934) (lf 5973401625) (lf 5973401625)) (node (lf 136905641238713) (lf 9002776810074652622884) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 9731940489) (lf 963882481382768716) (lf 9731940489) (lf 9731940489)) (node (lf 35737953558553) (lf 119852807749676) (lf 35737953558553) (lf 35737953558553)) (node (lf 1892515) (lf 1062960569982378058) (lf 1892515) (lf 1892515)) (node (lf 8658034785) (lf 9002893911361545863218) (lf 8658034785) (lf 8658034785))) (node (node (lf 101715631349909) (lf 8264979093723850162192) (lf 101715631349909) (lf 101715631349909)) (node (lf 12027736550504384708614) (lf 1135019264605519936) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040960235) (lf 8707745983091911983112) (lf 16040960235) (lf 16040960235)) (lf 3424567)) (node (node (lf 6509830169) (lf 1116976278525181976) (lf 6509830169) (lf 6509830169)) (node (lf 16040714439) (lf 1004393985764278284) (lf 16040714439) (lf 16040714439)) (node (lf 1974509) (lf 8560235083095773691916) (lf 1974509) (lf 1974509)) (lf 3252619))))) (node (node (node (node (node (lf 90119) (lf 3506553) (lf 90119) (lf 90119)) (node (lf 10805813393) (lf 8265060162915189489688) (lf 10805813393) (lf 10805813393)) (node (lf 1695949) (lf 891789698409218060) (lf 1695949) (lf 1695949)) (node (lf 7852679251) (lf 9003074034455920082956) (lf 7852679251) (lf 7852679251))) (node (node (lf 2885787659) (lf 13086752808) (lf 2885787659) (lf 2885787659)) (node (lf 11745452199) (lf 131948911886376) (lf 11745452199) (lf 11745452199)) (node (lf 6510288921) (lf 1004411579963850794) (lf 6510288921) (lf 6510288921)) (node (lf 1121531563521933496) (lf 7453313358275015016484) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1187977) (lf 1008918479804039244) (lf 1187977) (lf 1187977)) (node (lf 35737953542185) (lf 927853678659469356) (lf 35737953542185) (lf 35737953542185)) (node (lf 1990819) (lf 1044950569250971730) (lf 1990819) (lf 1990819)) (node (lf 17249050873) (lf 1098976173398622258) (lf 17249050873) (lf 17249050873))) (node (node (lf 828750302635278484) (lf 8855355968876922372112) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 8486466157489704943750) (lf 1080983764853276736) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943787) (lf 9002956938666584981512) (lf 16040943787) (lf 16040943787)) (lf 3350935))) (node (node (node (lf 7158066364012550996100) (lf 107212047908880) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88255274378863047984037892) (lf 85764860084252) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1080987069697327248) (lf 1004400583371014164) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 2007157) (lf 7231925398996240449556) (lf 2007157) (lf 2007157))) (node (node (lf 15944059559947) (lf 117658683621420) (lf 15944059559947) (lf 15944059559947)) (node (lf 32439284441139) (lf 1008908577555300392) (lf 32439284441139) (lf 32439284441139)) (node (lf 6510305357) (lf 122607492595762) (lf 6510305357) (lf 6510305357)) (node (lf 16846250203) (lf 945846087607533604) (lf 16846250203) (lf 16846250203))) (node (node (lf 7748434236364146507923) (lf 1117010368419266646) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1531963) (lf 1117015860944044076) (lf 1531963) (lf 1531963)) (node (lf 15638241477) (lf 5460866824533992112136) (lf 15638241477) (lf 15638241477)) (node (lf 3326217) (lf 1044936275599753272) (lf 3326217) (lf 3326217))) (node (node (lf 14698111115) (lf 9150287705672744402968) (lf 14698111115) (lf 14698111115)) (node (lf 99740291233316286277107722) (lf 9298167931624653324364) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 139104396091627) (lf 6567779557548658819084) (lf 139104396091627) (lf 139104396091627)) (lf 3293511))) (node (node (node (lf 11074183301) (lf 918841536568459288) (lf 11074183301) (lf 11074183301)) (node (lf 1035923583015338118) (lf 981870486713892892) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 958547) (lf 1098983322371915796) (lf 958547) (lf 958547)) (node (lf 8121147479) (lf 9002902902068126203924) (lf 8121147479) (lf 8121147479))) (node (node (lf 918820095555379338) (lf 138551552344116) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 64325255864357) (lf 1008919572671741992) (lf 64325255864357) (lf 64325255864357)) (node (lf 630813) (lf 891820484734795844) (lf 630813) (lf 630813)) (node (lf 1007727) (lf 9002839861568947552294) (lf 1007727) (lf 1007727))) (node (node (lf 3691192343) (lf 5756068777307456864272) (lf 3691192343) (lf 3691192343)) (node (lf 532543) (lf 138546787123252) (lf 532543) (lf 532543)) (node (lf 16040911015) (lf 6125057697579801018376) (lf 16040911015) (lf 16040911015)) (node (lf 3490077) (lf 1062957271447437380) (lf 3490077) (lf 3490077))) (node (node (lf 778273) (lf 83567179038744) (lf 778273) (lf 778273)) (node (lf 59928551710789) (lf 9150593986731289870426) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175194347) (lf 6789167508031340363788) (lf 16175194347) (lf 16175194347)) (lf 3178841))) (node (node (node (lf 13355901063) (lf 918820090991370268) (lf 13355901063) (lf 13355901063)) (node (lf 90068884532267569981440010) (lf 8043699236229295472668) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48934106587207) (lf 1098968476817285156) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528305946681) (lf 8560036937906308562980) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 7600842263877932630150) (lf 113262784528448) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7010591510958326464662) (lf 112155286732844) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 876645) (lf 108858027212870) (lf 876645) (lf 876645)) (node (lf 2023615) (lf 9002839863767970807850) (lf 2023615) (lf 2023615))) (node (node (lf 48929945329673) (lf 1134986279256391696) (lf 48929945329673) (lf 48929945329673)) (node (lf 1630403) (lf 8265069186607118663734) (lf 1630403) (lf 1630403)) (node (lf 16712016103) (lf 7453250292487068925960) (lf 16712016103) (lf 16712016103)) (node (lf 3309867) (lf 9003056054142271029322) (lf 3309867) (lf 3309867))) (node (node (lf 1237135) (lf 1134990677303001112) (lf 1237135) (lf 1237135)) (node (lf 13758931085) (lf 945830694914506760) (lf 13758931085) (lf 13758931085)) (node (lf 1657395039200723052) (lf 9002893890470824935436) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3309929)))) (node (node (node (node (lf 1204357) (lf 3391869) (lf 1204357) (lf 1204357)) (node (lf 15100813457) (lf 8265069170114444247064) (lf 15100813457) (lf 15100813457)) (node (lf 1843407) (lf 1004418175020449804) (lf 1843407) (lf 1843407)) (node (lf 8255332435) (lf 7231862348601457147924) (lf 8255332435) (lf 8255332435))) (node (node (lf 5033517067) (lf 117660831105064) (lf 5033517067) (lf 5033517067)) (node (lf 16040452263) (lf 4295393320) (lf 16040452263) (lf 16040452263)) (node (lf 1794139) (lf 1044928579018416170) (lf 1794139) (lf 1794139)) (node (lf 8389615731) (lf 8707691955289546227748) (lf 8389615731) (lf 8389615731))) (node (node (lf 5570207763) (lf 1117004870861127756) (lf 5570207763) (lf 5570207763)) (node (lf 66524279119913) (lf 1080976068271767596) (lf 66524279119913) (lf 66524279119913)) (node (lf 7315726437) (lf 1099000918718709842) (lf 7315726437) (lf 7315726437)) (node (lf 17249018081) (lf 7305793459875714990136) (lf 17249018081) (lf 17249018081))) (node (node (lf 1269787) (lf 8265105194513416765456) (lf 1269787) (lf 1269787)) (node (lf 1908933) (lf 1135030259721961536) (lf 1908933) (lf 1908933)) (node (lf 9224444023324234301610) (lf 8707908112678497615880) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3473729))) (node (node (node (lf 4630585349) (lf 1008895936393117712) (lf 4630585349) (lf 4630585349)) (node (lf 15302172834) (lf 918820090991149084) (lf 15302172834) (lf 15302172834)) (node (lf 102158438020456222074355730) (lf 1004410478975811604) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727597867061) (lf 9002812830075578630164) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 42334217805837) (lf 131952334995500) (lf 42334217805837) (lf 42334217805837)) (node (lf 92487031319405306755432466) (lf 119852807749672) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1024091) (lf 1098976173398679602) (lf 1024091) (lf 1024091)) (node (lf 8389566573) (lf 1098968476817227812) (lf 8389566573) (lf 8389566573))) (node (node (lf 3556974613) (lf 1080983768276009050) (lf 3556974613) (lf 3556974613)) (node (lf 12550824091) (lf 8265060175009817395246) (lf 12550824091) (lf 12550824091)) (node (lf 15906676901) (lf 6567671468958578475016) (lf 15906676901) (lf 15906676901)) (node (lf 3293453) (lf 9003056044246666379320) (lf 3293453) (lf 3293453))) (node (node (lf 10477894764999764770828) (lf 83567179005976) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 120410282221707) (lf 8265105228598277226574) (lf 120410282221707) (lf 120410282221707)) (node (lf 139104127590605) (lf 7453223273088327909388) (lf 139104127590605) (lf 139104127590605)) (lf 3244363))) (node (node (node (lf 1105927) (lf 981891931351760920) (lf 1105927) (lf 1105927)) (node (lf 57727112241189) (lf 1134992876326191132) (lf 57727112241189) (lf 57727112241189)) (node (lf 7852417045) (lf 1004400584444756004) (lf 7852417045) (lf 7852417045)) (node (lf 16712130791) (lf 9002920916466635718676) (lf 16712130791) (lf 16712130791))) (node (node (lf 3154255887) (lf 963877534855512118) (lf 3154255887) (lf 3154255887)) (node (lf 11363716797751741530132) (lf 1135024762163740712) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 794719) (lf 945863680263340100) (lf 794719) (lf 794719)) (node (lf 115457138689183988937637950) (lf 8560172046994641551398) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 5838921751) (lf 8264825971336519286800) (lf 5838921751) (lf 5838921751)) (node (lf 1564859) (lf 981897974504865844) (lf 1564859) (lf 1564859)) (node (lf 1908841) (lf 7453223270889304653832) (lf 1908841) (lf 1908841)) (node (lf 3473695) (lf 9003074065242245660740) (lf 3473695) (lf 3473695))) (node (node (lf 778263) (lf 1008889885857513496) (lf 778263) (lf 778263)) (node (lf 59928551710733) (lf 9298276029010826690656) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943823) (lf 8560054939110678544396) (lf 16040943823) (lf 16040943823)) (lf 3473761))) (node (node (node (lf 13745036271621) (lf 981891931620196380) (lf 13745036271621) (lf 13745036271621)) (node (lf 837765199679471754) (lf 9298077833243826683932) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1108007568553951430) (lf 1004403883113906214) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 113643749955258445950812216) (lf 6789167521225479897124) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1224988445433233416) (lf 123158389325888) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 9076653868811560468630) (lf 123151745187884) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925349) (lf 1098987168514957382) (lf 1925349) (lf 1925349)) (node (lf 9445859000902036996286) (lf 1062942977796276266) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 84626873552489231146975240) (lf 1080943082922672144) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11953940561512599404548) (lf 8265069188806141919290) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16712081641) (lf 828737104132898824) (lf 16712081641) (lf 16712081641)) (node (lf 3408175) (lf 9003074072938827055186) (lf 3408175) (lf 3408175))) (node (node (lf 8191210140627507527822) (lf 8264961083723387158552) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1695823) (lf 1044909887320743944) (lf 1695823) (lf 1695823)) (node (lf 16175194349) (lf 8707754992490189996044) (lf 16175194349) (lf 16175194349)) (lf 3342701)))) (node (node (node (node (lf 1204359) (lf 3408255) (lf 1204359) (lf 1204359)) (node (lf 352291) (lf 9150548914451132366872) (lf 352291) (lf 352291)) (node (lf 1843405) (lf 1062926485121916940) (lf 1843405) (lf 1843405)) (node (lf 16846332147) (lf 8707601874500905631764) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624254603) (lf 131952334995496) (lf 13624254603) (lf 13624254603)) (node (lf 16174669969) (lf 131948911951912) (lf 16174669969) (lf 16174669969)) (node (lf 138003407855771) (lf 1099000916034355242) (lf 138003407855771) (lf 138003407855771)) (node (lf 8255332411) (lf 882795692824231972) (lf 8255332411) (lf 8255332411))) (node (node (lf 10403094675) (lf 1008919577168183374) (lf 10403094675) (lf 10403094675)) (node (lf 66524816023577) (lf 1135020364117164076) (lf 66524816023577) (lf 66524816023577)) (node (lf 7852630117) (lf 129757338239064) (lf 7852630117) (lf 7852630117)) (node (lf 3252619) (lf 8560172056890246201400) (lf 3252619) (lf 3252619))) (node (node (lf 6107389979) (lf 9298167898639304491024) (lf 6107389979) (lf 6107389979)) (node (lf 127556637982856) (lf 9298086866831360507980) (lf 127556637982856) (lf 127556637982856)) (node (lf 68727060930605) (lf 6789068428839538032652) (lf 68727060930605) (lf 68727060930605)) (lf 3178821))) (node (node (node (lf 2483200005) (lf 89620398538776) (lf 2483200005) (lf 2483200005)) (node (lf 30239724216359) (lf 1116978477548240924) (lf 30239724216359) (lf 30239724216359)) (node (lf 1089988771729391762) (lf 1004413777510744084) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 139104933028069) (lf 8560117993903508357140) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 86321394720907) (lf 1008901984982138926) (lf 86321394720907) (lf 86321394720907)) (node (lf 1089973376620322978) (lf 138546787123240) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8389353501) (lf 1004410481391730744) (lf 8389353501) (lf 8389353501)) (node (lf 16980599021) (lf 8560054953404329705510) (lf 16980599021) (lf 16980599021))) (node (node (lf 86321931657349) (lf 1080987066810892384) (lf 86321931657349) (lf 86321931657349)) (node (lf 9224227823600260169882) (lf 1116992771199516724) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9003074085041038983332) (lf 630578720528236552) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3457297) (lf 909834882774548548) (lf 3457297) (lf 3457297))) (node (node (lf 88521223348365) (lf 1008889885857480728) (lf 88521223348365) (lf 88521223348365)) (node (lf 129206509461643) (lf 9298167932724164952142) (lf 129206509461643) (lf 129206509461643)) (node (lf 1135039063399416012) (lf 8707601870102859120652) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3457359))) (node (node (node (lf 4765048839) (lf 1116982327987077144) (lf 4765048839) (lf 4765048839)) (node (lf 31338833158153) (lf 7527091322972686172188) (lf 31338833158153) (lf 31338833158153)) (node (lf 7852466245) (lf 1004411579561197604) (lf 7852466245) (lf 7852466245)) (node (lf 16577880247) (lf 1098959680724205588) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731956871) (lf 107214866481210) (lf 9731956871) (lf 9731956871)) (node (lf 93696104730989123407757334) (lf 1080987063388209192) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1843423) (lf 1044942872669577284) (lf 1843423) (lf 1843423)) (node (lf 2105567) (lf 8707908129171172032550) (lf 2105567) (lf 2105567))) (node (node (lf 14429659287) (lf 7526974222785304559632) (lf 14429659287) (lf 14429659287)) (node (lf 1441222253865320504) (lf 1080987063388209204) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 62129454227497) (lf 9002749773083725561864) (lf 62129454227497) (lf 62129454227497)) (node (lf 3195173) (lf 1062958370959065158) (lf 3195173) (lf 3195173))) (node (node (lf 1319063) (lf 819738698689445912) (lf 1319063) (lf 1319063)) (node (lf 7315496973) (lf 1004384089891045384) (lf 7315496973) (lf 7315496973)) (node (lf 16040714415) (lf 7453313345080875483148) (lf 16040714415) (lf 16040714415)) (lf 3162467))) (node (node (node (lf 9740061028098481635332) (lf 1116999920441557020) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 24741897609229) (lf 9298140883638609985564) (lf 24741897609229) (lf 24741897609229)) (node (lf 9076798001593970114710) (lf 1004418176765280294) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775456441) (lf 765702102512386084) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 9731956877) (lf 138551552344128) (lf 9731956877) (lf 9731956877)) (node (lf 31339772813337) (lf 1080963973643681836) (lf 31339772813337) (lf 31339772813337)) (node (lf 1925351) (lf 122609103208522) (lf 1925351) (lf 1925351)) (node (lf 8658067553) (lf 828760193877082162) (lf 8658067553) (lf 8658067553))) (node (node (lf 101715094462613) (lf 981863889644191760) (lf 101715094462613) (lf 101715094462613)) (node (lf 12027736550504854511682) (lf 1008918473160097856) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7315742795) (lf 7453367386077380771848) (lf 7315742795) (lf 7315742795)) (node (lf 3375413) (lf 9003074085033454960744) (lf 3375413) (lf 3375413))) (node (node (lf 6509830173) (lf 963853888912883736) (lf 6509830173) (lf 6509830173)) (node (lf 13893198023) (lf 666609717040283660) (lf 13893198023) (lf 13893198023)) (node (lf 16175177961) (lf 8707773006888699510796) (lf 16175177961) (lf 16175177961)) (lf 3482023)))) (node (node (node (node (lf 1335435) (lf 878285499884830736) (lf 1335435) (lf 1335435)) (node (lf 1400995) (lf 9150593950447406153752) (lf 1400995) (lf 1400995)) (node (lf 16174915729) (lf 1004392886789505044) (lf 16174915729) (lf 16174915729)) (node (lf 16577880243) (lf 6567806583544469602324) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624369291) (lf 13086752812) (lf 13624369291) (lf 13624369291)) (node (lf 16107552912) (lf 1008906378532012072) (lf 16107552912) (lf 16107552912)) (node (lf 1126021967331868826) (lf 1004411580500721714) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 16980599003) (lf 909817290588504100) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161207443) (lf 1008923975214694486) (lf 14161207443) (lf 14161207443)) (node (lf 16644513974) (lf 1117010363385823276) (lf 16644513974) (lf 16644513974)) (node (lf 7852564517) (lf 1099005860212703327) (lf 7852564517) (lf 7852564517)) (node (lf 3178761) (lf 909828285704781880) (lf 3178761) (lf 3178761))) (node (node (lf 14698127515) (lf 702645109048705048) (lf 14698127515) (lf 14698127515)) (node (lf 43435877294091) (lf 8265123241897275113548) (lf 43435877294091) (lf 43435877294091)) (node (lf 110016382146554406048989228) (lf 8559955859918876213260) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3342661))) (node (node (node (lf 11074084997) (lf 89620398637080) (lf 11074084997) (lf 11074084997)) (node (lf 100617059360903) (lf 85766202294300) (lf 100617059360903) (lf 100617059360903)) (node (lf 5973368901) (lf 1044916484390510612) (lf 5973368901) (lf 5973368901)) (node (lf 136355885498596) (lf 7748515297854340235284) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 112710479093893) (lf 112161125400628) (lf 112710479093893) (lf 112710479093893)) (node (lf 29140480991253) (lf 1080976068271767592) (lf 29140480991253) (lf 29140480991253)) (node (lf 8389402701) (lf 101161445818424) (lf 8389402701) (lf 8389402701)) (node (lf 16980549869) (lf 7453313359374526644262) (lf 16980549869) (lf 16980549869))) (node (node (lf 83572884127876) (lf 1135030264486920288) (lf 83572884127876) (lf 83572884127876)) (node (lf 16912957596) (lf 119852807749684) (lf 16912957596) (lf 16912957596)) (node (lf 16040927463) (lf 6051198663690790535176) (lf 16040927463) (lf 16040927463)) (node (lf 3375385) (lf 945863679793578052) (lf 3375385) (lf 3375385))) (node (node (lf 720662262378037388) (lf 783709901133545496) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8634058123378647646346) (lf 8855446079352376918102) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7584211051) (lf 7231871351402665394188) (lf 7584211051) (lf 7584211051)) (lf 3277139))) (node (node (node (lf 13355786375) (lf 85766403620892) (lf 13355786375) (lf 13355786375)) (node (lf 1400875) (lf 1080949679992602652) (lf 1400875) (lf 1400875)) (node (lf 565269) (lf 90166329540644) (lf 565269) (lf 565269)) (node (lf 9150697582724241866934) (lf 6789149506826970382372) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13892706443) (lf 1008913531397734458) (lf 13892706443) (lf 13892706443)) (node (lf 101717107859607) (lf 1135039055815114792) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843297) (lf 1099000917779185732) (lf 1843297) (lf 1843297)) (node (lf 2056415) (lf 7453313361573549899818) (lf 2056415) (lf 2056415))) (node (node (lf 7896026202252887867526) (lf 79167790317584) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 581699) (lf 1008906378532094006) (lf 581699) (lf 581699)) (node (lf 13282196222757368004648) (lf 747672310840082440) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3326245) (lf 1044946171204403274) (lf 3326245) (lf 3326245))) (node (node (lf 1269911) (lf 963853888912785432) (lf 1269911) (lf 1269911)) (node (lf 130305886871749) (lf 1004410478170505224) (lf 130305886871749) (lf 130305886871749)) (node (lf 70926084186217) (lf 9002839847275296391180) (lf 70926084186217) (lf 70926084186217)) (lf 3342691))) (node (node (node (lf 10268844169) (lf 10939170856) (lf 10268844169) (lf 10268844169)) (node (lf 1351139264859242508) (lf 4295327784) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 66526963769431) (lf 1099000915765919782) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303956185273) (lf 8707664933691781955620) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 9731940489) (lf 963882483530252364) (lf 9731940489) (lf 9731940489)) (node (lf 66524816023607) (lf 123151745286188) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990891) (lf 1062972121162809418) (lf 1990891) (lf 1990891)) (node (lf 8658034753) (lf 9002902918560800620594) (lf 8658034753) (lf 8658034753))) (node (node (lf 101715094446217) (lf 918813493921579024) (lf 101715094446217) (lf 101715094446217)) (node (lf 98531217821735768159698950) (lf 1008919572671742016) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16846266603) (lf 909801897425715208) (lf 16846266603) (lf 16846266603)) (lf 3506487)) (node (node (lf 4362346513) (lf 1134990677303099416) (lf 4362346513) (lf 4362346513)) (node (lf 13893165199) (lf 1004396184787566604) (lf 13893165199) (lf 13893165199)) (node (lf 17248952553) (lf 1044912086343942156) (lf 17248952553) (lf 17248952553)) (lf 3375481))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3539321) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15100813469) (lf 8855355973274968883224) (lf 15100813469) (lf 15100813469)) (node (lf 15101190349) (lf 1004411577950584844) (lf 15101190349) (lf 15101190349)) (node (lf 7852679219) (lf 6125057704176870785044) (lf 7852679219) (lf 7852679219))) (node (node (lf 5033271307) (lf 112161125400616) (lf 5033271307) (lf 5033271307)) (node (lf 11745452175) (lf 136347495268392) (lf 11745452175) (lf 11745452175)) (node (lf 8120901657) (lf 1004418177033715754) (lf 8120901657) (lf 8120901657)) (node (lf 1153058410315186360) (lf 7748461263454904713252) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1319057) (lf 1080976071694614604) (lf 1319057) (lf 1319057)) (node (lf 35737953542169) (lf 963882476215304236) (lf 35737953542169) (lf 35737953542169)) (node (lf 1597603) (lf 1044957723190165586) (lf 1597603) (lf 1597603)) (node (lf 17249050865) (lf 8707908135768241799218) (lf 17249050865) (lf 17249050865))) (node (node (lf 828746454143238280) (lf 9150503874056812068880) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1630405) (lf 1135026961187029056) (lf 1630405) (lf 1630405)) (node (lf 16846250187) (lf 1044909887320686600) (lf 16846250187) (lf 16846250187)) (lf 3375425))) (node (node (node (lf 872488965) (lf 918823943845543952) (lf 872488965) (lf 872488965)) (node (lf 88255274414891845003001860) (lf 85765396955164) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1728595) (lf 828743701672427540) (lf 1728595) (lf 1728595)) (node (lf 68727597867123) (lf 7748434233061047418900) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 24740957921293) (lf 119859854393388) (lf 24740957921293) (lf 24740957921293)) (node (lf 63225610018867) (lf 112155286831144) (lf 63225610018867) (lf 63225610018867)) (node (lf 8389402715) (lf 1062972119552196658) (lf 8389402715) (lf 8389402715)) (node (lf 16846250171) (lf 9002956954059747770404) (lf 16846250171) (lf 16846250171))) (node (node (lf 1220629) (lf 1135024766928781398) (lf 1220629) (lf 1220629)) (node (lf 11585104751532957909018) (lf 1135030259721961516) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15638241445) (lf 6051162634893771505672) (lf 15638241445) (lf 15638241445)) (node (lf 3178765) (lf 1062950674377670712) (lf 3178765) (lf 3178765))) (node (node (lf 14698373275) (lf 83565836828696) (lf 14698373275) (lf 14698373275)) (node (lf 99740291233317385788735498) (lf 9150666036628746534988) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 139104127639757) (lf 6789140486433576091660) (lf 139104127639757) (lf 139104127639757)) (lf 3342663))) (node (node (node (lf 13221666949) (lf 927848735823216664) (lf 13221666949) (lf 13221666949)) (node (lf 1035927981061849222) (lf 1008892084880769052) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 679957) (lf 1099000914557960212) (lf 679957) (lf 679957)) (node (lf 8121147447) (lf 7748542319452104507412) (lf 8121147447) (lf 8121147447))) (node (node (lf 918820095354028164) (lf 107214598045750) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 64325255864341) (lf 1135020364117164072) (lf 64325255864341) (lf 64325255864341)) (node (lf 1024029) (lf 1004411581708681284) (lf 1024029) (lf 1024029)) (node (lf 974959) (lf 7453367402570055188518) (lf 974959) (lf 974959))) (node (node (lf 5838675991) (lf 684626310882066448) (lf 5838675991) (lf 5838675991)) (node (lf 516155) (lf 981896874993221684) (lf 516155) (lf 516155)) (node (lf 16577781959) (lf 6272631650169745866760) (lf 16577781959) (lf 16577781959)) (node (lf 3359007) (lf 1098986069003272260) (lf 3359007) (lf 3359007))) (node (node (lf 221207) (lf 918817891967926296) (lf 221207) (lf 221207)) (node (lf 42336231399437) (lf 9298167939321234718810) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194343) (lf 7231889365801174908940) (lf 16175194343) (lf 16175194343)) (lf 3318163))) (node (node (node (lf 13356032135) (lf 918841536836894748) (lf 13356032135) (lf 13356032135)) (node (lf 102816082649227) (lf 8265060165114212745244) (lf 102816082649227) (lf 102816082649227)) (node (lf 103367511432038939215151126) (lf 1099000915631702052) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 70926621024345) (lf 8707610890496253411364) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 1187857) (lf 117660831105088) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925158) (lf 113254932578348) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 876647) (lf 122608834773062) (lf 876647) (lf 876647)) (node (lf 1958111) (lf 8707746001783609655338) (lf 1958111) (lf 1958111))) (node (node (lf 48932092846101) (lf 79168327221264) (lf 48932092846101) (lf 48932092846101)) (node (lf 1663171) (lf 8265123229802647207990) (lf 1663171) (lf 1663171)) (node (lf 136905372803301) (lf 8707628889501600137224) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326251) (lf 9003074068540780544074) (lf 3326251) (lf 3326251))) (node (node (lf 1564823) (lf 819738699360550936) (lf 1564823) (lf 1564823)) (node (lf 15906480269) (lf 1004418174752014344) (lf 15906480269) (lf 15906480269)) (node (lf 1657395039200723048) (lf 7453376395475658784780) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3178861)))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 1335429) (lf 1335429)) (node (lf 1008894837687255184) (lf 9150512885654113337368) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1974479) (lf 76972190007308) (lf 1974479) (lf 1974479)) (node (lf 8255332403) (lf 7748371182666264117268) (lf 8255332403) (lf 8255332403))) (node (node (lf 9597722763) (lf 119859854393384) (lf 9597722763) (lf 9597722763)) (node (lf 16040452239) (lf 112155286732840) (lf 16040452239) (lf 16040452239)) (node (lf 6107586635) (lf 1062942977796333610) (lf 6107586635) (lf 6107586635)) (node (lf 8389615707) (lf 9002839860469435924516) (lf 8389615707) (lf 8389615707))) (node (node (lf 5570256915) (lf 1135019267223158860) (lf 5570256915) (lf 5570256915)) (node (lf 66524279119897) (lf 1117004865827602476) (lf 66524279119897) (lf 66524279119897)) (node (lf 7852597349) (lf 127550328922200) (lf 7852597349) (lf 7852597349)) (node (lf 3162371) (lf 7453367412465659838520) (lf 3162371) (lf 3162371))) (node (node (lf 3959660571) (lf 8265123208911926280208) (lf 3959660571) (lf 3959660571)) (node (lf 1613961) (lf 1117024657037197376) (lf 1613961) (lf 1613961)) (node (lf 1941613) (lf 9003074032256896827400) (lf 1941613) (lf 1941613)) (lf 3506497))) (node (node (node (lf 1409392645) (lf 1008913528579162128) (lf 1409392645) (lf 1409392645)) (node (lf 125355399856260) (lf 927827290380107804) (lf 125355399856260) (lf 125355399856260)) (node (lf 133605361377491) (lf 891794096455729172) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121131061) (lf 7231952420594004721684) (lf 8121131061) (lf 8121131061))) (node (node (lf 80999653353768227677749252) (lf 131954482479148) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 102816619585683) (lf 123151745286184) (lf 102816619585683) (lf 102816619585683)) (node (lf 745501) (lf 1099000916571226162) (lf 745501) (lf 745501)) (node (lf 14020102025499227619436) (lf 8707908128071660404772) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 3557007381) (lf 1080983770423492698) (lf 3557007381) (lf 3557007381)) (node (lf 16845856947) (lf 8265069182209072152622) (lf 16845856947) (lf 16845856947)) (node (lf 16443547845) (lf 6789032397843495747592) (lf 16443547845) (lf 16443547845)) (node (lf 3326221) (lf 9003074058645175894072) (lf 3326221) (lf 3326221))) (node (node (lf 86322065875085) (lf 918817891967893528) (lf 86322065875085) (lf 86322065875085)) (node (lf 129206375243915) (lf 8265123242996786741326) (lf 129206375243915) (lf 129206375243915)) (node (lf 9298240007368016167116) (lf 7748371178268217606156) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3260747))) (node (node (node (lf 1543577607) (lf 1008895936929988632) (lf 1543577607) (lf 1543577607)) (node (lf 31338833174537) (lf 85766202359836) (lf 31338833174537) (lf 31338833174537)) (node (lf 729157) (lf 1004403882979688484) (lf 729157) (lf 729157)) (node (lf 16712130775) (lf 945837291514511380) (lf 16712130775) (lf 16712130775))) (node (node (lf 5301739535) (lf 1008906383028650038) (lf 5301739535) (lf 5301739535)) (node (lf 11363716797751741415444) (lf 1008926169741606952) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 778331) (lf 1004418178778546244) (lf 778331) (lf 778331)) (node (lf 2105595) (lf 8560199068592405823526) (lf 2105595) (lf 2105595))) (node (node (lf 10268893331) (lf 9150269686876188377104) (lf 10268893331) (lf 10268893331)) (node (lf 1564855) (lf 1008919572671742004) (lf 1564855) (lf 1564855)) (node (lf 66528037642343) (lf 738665111585325064) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490079) (lf 8560199086184591867974) (lf 3490079) (lf 3490079))) (node (node (lf 778255) (lf 1080947480969183256) (lf 778255) (lf 778255)) (node (lf 7315497029) (lf 122605479125012) (lf 7315497029) (lf 7315497029)) (node (lf 16040943791) (lf 8560090967907697573900) (lf 16040943791) (lf 16040943791)) (lf 3490145))) (node (node (node (lf 22541666230281) (lf 1008913529384468508) (lf 22541666230281) (lf 22541666230281)) (node (lf 1053944579064422562) (lf 8265069172313467502620) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 999917328870719638) (lf 882796792805621798) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 113643749955258445145505848) (lf 7231889378995314442276) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1224996691971784716) (lf 131952334995520) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1515577) (lf 131948911951916) (lf 1515577) (lf 1515577)) (node (lf 1990885) (lf 1099000917913403462) (lf 1990885) (lf 1990885)) (node (lf 2105473) (lf 1098971775352111146) (lf 2105473) (lf 2105473))) (node (node (lf 84628054252200188107210772) (lf 1116971880478507024) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 15369543813) (lf 927853678659469376) (lf 15369543813) (lf 15369543813)) (node (lf 1117024664621465828) (lf 8560117987306438590472) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3440943) (lf 1062977062656868440) (lf 3440943) (lf 3440943))) (node (node (lf 2214830105) (lf 9150404799263056248856) (lf 2214830105) (lf 2214830105)) (node (lf 12322848423038629232654) (lf 1062924286098661384) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16175194345) (lf 7748542315054057996300) (lf 16175194345) (lf 16175194345)) (lf 3285391)))) (node (node (node (node (lf 1335431) (lf 3473791) (lf 1335431) (lf 1335431)) (node (lf 417827) (lf 9298122867041077215256) (lf 417827) (lf 417827)) (node (lf 1974477) (lf 1062972117002059788) (lf 1974477) (lf 1974477)) (node (lf 16443662547) (lf 9002749779680795328532) (lf 16443662547) (lf 16443662547))) (node (node (lf 11476787339) (lf 131954482479144) (lf 11476787339) (lf 11476787339)) (node (lf 1425552) (lf 138546787024936) (lf 1425552) (lf 1425552)) (node (lf 138003407790235) (lf 882803389875388466) (lf 138003407790235) (lf 138003407790235)) (node (lf 8255135803) (lf 8560172045895129923620) (lf 8255135803) (lf 8255135803))) (node (node (lf 12013707411) (lf 1008919579315667022) (lf 12013707411) (lf 12013707411)) (node (lf 66524279021593) (lf 981902372551442476) (lf 66524279021593) (lf 66524279021593)) (node (lf 7315693637) (lf 134148203995224) (lf 7315693637) (lf 7315693637)) (node (lf 3285391) (lf 8707746009480191049784) (lf 3285391) (lf 3285391))) (node (node (lf 10537361555) (lf 702645107438092312) (lf 10537361555) (lf 10537361555)) (node (lf 1663051) (lf 8043744298613848326220) (lf 1663051) (lf 1663051)) (node (lf 62129722466349) (lf 7231790286609372577804) (lf 62129722466349) (lf 62129722466349)) (lf 3195205))) (node (node (node (lf 4630814725) (lf 107212584583192) (lf 4630814725) (lf 4630814725)) (node (lf 88859811120685952419553314) (lf 1134992876326158364) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1089990970752647314) (lf 1004418175557320724) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1135043461982863588) (lf 8707691946493453205524) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 112710479093899) (lf 1008913530592428078) (lf 112710479093899) (lf 112710479093899)) (node (lf 1089971177395601554) (lf 927853678659469352) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 794701) (lf 1004411580903374904) (lf 794701) (lf 794701)) (node (lf 141304224719085) (lf 9002812839971183280166) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 702645114753925252) (lf 1080987068958376032) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 16980074653) (lf 112155286831156) (lf 16980074653) (lf 16980074653)) (node (lf 7047274567) (lf 8559919828922833928200) (lf 7047274567) (lf 7047274567)) (node (lf 3490065) (lf 8560199085085080240196) (lf 3490065) (lf 3490065))) (node (node (lf 10805813397) (lf 1080947480969150488) (lf 10805813397) (lf 10805813397)) (node (lf 8634058124478226456770) (lf 8265123247394833252438) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1135037413930598604) (lf 9002749775282748817420) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3490127))) (node (node (node (lf 9597689991) (lf 1116999920173121560) (lf 9597689991) (lf 9597689991)) (node (lf 57728185999397) (lf 918820090991345692) (lf 57728185999397) (lf 57728185999397)) (node (lf 5973254165) (lf 909817291058266148) (lf 5973254165) (lf 5973254165)) (node (lf 16577781975) (lf 9003056024455457079316) (lf 16577781975) (lf 16577781975))) (node (node (lf 11745239183) (lf 918836589504331834) (lf 11745239183) (lf 11745239183)) (node (lf 101717107957927) (lf 1117015860944044072) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827035) (lf 1062957271447494724) (lf 1827035) (lf 1827035)) (node (lf 2105535) (lf 9003074048749571244070) (lf 2105535) (lf 2105535))) (node (node (lf 14429642899) (lf 8264843985735028801552) (lf 14429642899) (lf 14429642899)) (node (lf 11806492703664705568800) (lf 1117015860944044084) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 66528037642281) (lf 6789149491433807593480) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227941) (lf 1098987168514900038) (lf 3227941) (lf 3227941))) (node (node (lf 1319055) (lf 83567179104280) (lf 1319055) (lf 1319055)) (node (lf 13758980293) (lf 1004393985495842824) (lf 13758980293) (lf 13758980293)) (node (lf 8855513644349823500462) (lf 828739303156154380) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3195235))) (node (node (node (lf 84122371432583) (lf 1135014318951071772) (lf 84122371432583) (lf 84122371432583)) (node (lf 59926403964965) (lf 9298167905236374257692) (lf 59926403964965) (lf 59926403964965)) (node (lf 6510288983) (lf 122606687289382) (lf 6510288983) (lf 6510288983)) (node (lf 141303956283625) (lf 8560054952304818077732) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1187983) (lf 927853684363739212) (lf 1187983) (lf 1187983)) (node (lf 66524279136309) (lf 112155286831148) (lf 66524279136309) (lf 66524279136309)) (node (lf 1990887) (lf 1044946177043005514) (lf 1990887) (lf 1990887)) (node (lf 8658067521) (lf 9002839868166017318962) (lf 8658067521) (lf 8658067521))) (node (node (lf 101715094462601) (lf 1008885487811067920) (lf 101715094462601) (lf 101715094462601)) (node (lf 12027664488512300269574) (lf 1080976068271767616) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7315742763) (lf 7748515291257270468616) (lf 7315742763) (lf 7315742763)) (lf 3424565)) (node (node (lf 2214797329) (lf 1008889885857677336) (lf 2214797329) (lf 2214797329)) (node (lf 16040714443) (lf 1004384090159480844) (lf 16040714443) (lf 16040714443)) (node (lf 16175177961) (lf 9002920912068589207564) (lf 16175177961) (lf 16175177961)) (lf 3506545)))) (node (node (node (node (lf 1597579) (lf 89619861667856) (lf 1597579) (lf 1597579)) (node (lf 1466531) (lf 9298167903037351002136) (lf 1466531) (lf 1466531)) (node (lf 1974497) (lf 1004393986301149204) (lf 1974497) (lf 1974497)) (node (lf 16846315731) (lf 6789167512429386874900) (lf 16846315731) (lf 16846315731))) (node (node (lf 13624500363) (lf 112161125400620) (lf 13624500363) (lf 13624500363)) (node (lf 16107552912) (lf 1080963973643681832) (lf 16107552912) (lf 16107552912)) (node (lf 1126021967331803290) (lf 1004413779524010034) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 16980598971) (lf 8560199067492894195748) (lf 16980598971) (lf 16980598971))) (node (node (lf 12013756563) (lf 1008923977362178134) (lf 12013756563) (lf 12013756563)) (node (lf 136351858475160) (lf 1008926169741606956) (lf 136351858475160) (lf 136351858475160)) (node (lf 6778560549) (lf 1099005867393450088) (lf 6778560549) (lf 6778560549)) (node (lf 3211529) (lf 8560199078488010473528) (lf 3211529) (lf 3211529))) (node (node (lf 12550627475) (lf 7526974227183351070744) (lf 12550627475) (lf 12550627475)) (node (lf 99740291233317385855918146) (lf 9298140910026889052236) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 110016824881924623630434348) (lf 8707529812508821061644) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3162439))) (node (node (node (lf 10000375941) (lf 878301993096364056) (lf 10000375941) (lf 10000375941)) (node (lf 127005875364007) (lf 918820090991181852) (lf 127005875364007) (lf 127005875364007)) (node (lf 7852466259) (lf 1044957719029415956) (lf 7852466259) (lf 7852466259)) (node (lf 138554908754148) (lf 882786896731209748) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 702640716170477700) (lf 112163272884276) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 64324987412517) (lf 1117004865827602472) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510190621) (lf 122607895248952) (lf 6510190621) (lf 6510190621)) (node (lf 1153060609606975724) (lf 828753596807315494) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 85771907383428) (lf 1117024662070427760) (lf 85771907383428) (lf 85771907383428)) (node (lf 16912957596) (lf 123151745286196) (lf 16912957596) (lf 16912957596)) (node (lf 15638257863) (lf 6789068426640514777096) (lf 15638257863) (lf 15638257863)) (node (lf 3424537) (lf 8707809066472044118084) (lf 3424537) (lf 3424537))) (node (node (lf 270363) (lf 83566373732376) (lf 270363) (lf 270363)) (node (lf 8634058124478159274122) (lf 9150593984532266614870) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211023) (lf 7453232280287582666764) (lf 7584211023) (lf 7584211023)) (lf 3359063))) (node (node (node (lf 11208351879) (lf 107212853215260) (lf 11208351879) (lf 11208351879)) (node (lf 32438747504683) (lf 1116978477548437532) (lf 32438747504683) (lf 32438747504683)) (node (lf 958485) (lf 122606553071652) (lf 958485) (lf 958485)) (node (lf 2039929) (lf 7231871364596804927524) (lf 2039929) (lf 2039929))) (node (node (lf 11745222791) (lf 1135014320964337722) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669479) (lf 1135043453861691432) (lf 135802102669479) (lf 135802102669479)) (node (lf 12987084341976450662432) (lf 1004413780866187334) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2056383) (lf 828755795830571050) (lf 2056383) (lf 2056383))) (node (node (lf 1253401) (lf 918813493921382416) (lf 1253401) (lf 1253401)) (node (lf 614467) (lf 1116992771199598646) (lf 614467) (lf 614467)) (node (lf 13282196226605860044840) (lf 8560036922513145774088) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3162407) (lf 1062960569982320714) (lf 3162407) (lf 3162407))) (node (node (lf 1269903) (lf 1008889885857579032) (lf 1269903) (lf 1269903)) (node (lf 112713566560397) (lf 1004411577682149384) (lf 112713566560397) (lf 112713566560397)) (node (lf 13577380161132323242088) (lf 7453367388276404027404) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3178857))) (node (node (node (lf 684626317392527492) (lf 13086654504) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1433647) (lf 112155286667304) (lf 1433647) (lf 1433647)) (node (lf 53332287348761) (lf 1004403883382341674) (lf 53332287348761) (lf 53332287348761)) (node (lf 1153058410315284712) (lf 9002812838871671652388) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10805715085) (lf 981896879892283468) (lf 10805715085) (lf 10805715085)) (node (lf 31339772715033) (lf 131948912050220) (lf 31339772715033) (lf 31339772715033)) (node (lf 1925315) (lf 1098989367538212938) (lf 1925315) (lf 1925315)) (node (lf 8657969249) (lf 9002920932959310135346) (lf 8657969249) (lf 8657969249))) (node (node (lf 101715631349897) (lf 1008885487811166224) (lf 101715631349897) (lf 101715631349897)) (node (lf 14430101703) (lf 1008923970718318656) (lf 14430101703) (lf 14430101703)) (node (lf 15906726091) (lf 8560199052099731406856) (lf 15906726091) (lf 15906726091)) (lf 3359035)) (node (node (lf 6509830161) (lf 7600977376260437671960) (lf 6509830161) (lf 6509830161)) (node (lf 131405532717255) (lf 1004400582834143244) (lf 131405532717255) (lf 131405532717255)) (node (lf 1974505) (lf 1062926485121859596) (lf 1974505) (lf 1974505)) (lf 3424633))))))
set_option maxRecDepth 524288 in
private def p26979 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1541bd47159f021c4e03987118eaa1496405871e8207040c79285251e26148c7ee4627822e045601f81bb027d040e28584f309de040c7948ffd1ada04543138e890422096438a8ebf0a7201447e987110ebe08ec1688713044e0b2415f8e330c823bd2389c7550e261c7c3f087628e2b3ff46b686271d12096408a850b0e3214ac7938fbf1f021d5c38a87e90f3e3c740818f290d5a3f1a7e8c10101853efe27984ed04ee3f447df8ede8e333ff46b686271d120964108811502063ca42a6850b09e613bc78985351fae1c6411382c9057e38cc77a811705720adc195815b1dbe08946eb803f037604dc0c48209068616b406447199ffa35b478981150f3e3c741af850b0eb61c643cd83c306d93f5e78981031e5213c42778461089238cc7918fef08693f4e10887530fbe089c317855c8ec7084c29c825300a208e40398fd30ab5189e7fe8d6d0a663c4c08a879f1e3a0d7c285852d1e4e0f141b687990e2a1fa43cb87130e3e1e5438887630ebe15d4313859b0bb23f5c75f82130a72094c028823900e63fee13f8fd981ce0a6a7ebc4f3045600247eb46279ffa35b42998f13022a1e7c78e835f0a1614b479383c506da1e5c38987e10f2a1c443ea854d02063ca43138ebf1fb23fd603383949fb3142c0818f291ffa35b408a879f1e3a14b479385331e260d7c1e2836d0f2a1c443ea87970e261f843138ebf0ec63f5a313c2130a72094c7fa86270ab93f5e2968f270aea13cc275822b048a0034020827f050a3f646eb8edf010e3f5c13046898d3e1bb2342c6890da21a1208ac02d00560454789479fa00213c4276879f06b60d747898f1b07ae0fd41dd4fdf8e0e1afa3cfd0011ffa35b40818f290a1613c42768ffb1e2614cc2958e891e4e09641eb83bb1fbe375c021879f0422089c16480c7037638ca7efc25904f63e043cfc7530e221e7c7ef50059fc21d5a800c1031e52400422d8f12a00709647c050019ffa35b404a8dd7004e027c76f8fd702063ca428585330a563a2479382590aee3e043ab87150fd23ffe35683d50b413ff67fd838f1e253fee0818fdc9ff33ed43ca4fd9842a085c7ec8ede9fef1f9c40487d49feb0d7c2ba84e89fe70844018827b04513fc62ba859c9fdf040c7f78f289fcf00e47f34fef889204647914fed8aee09e42ce4feb840606127f4c0bf035e06d40f64fd99fb23bd27f3c0fd01853f961b685a11fc71e647f0c7fb0fd13f4e13f80e71f5f176414d40f9837203e405f41158a663a22081c5291e4e3f847d785311d1214bc7898037042214a4793850b09e613c42758cbb197e04541148f81049a096475f8d6d00b63f4c1228edf0516040c71982bd1dea3f8c012812308963c8a7f1c57706b6142c27984ef001a00e415c8dd7064a0f4c042826306da3f567ea8762820713cc278803b004a044c0bc810300fd04567d785311d1214bc7898037042214a4793850b09e613c42768cbb197e09ec13b8dd71dbe09c41398285050e0cac75f8ef5049a089c15e8e33007e06ec08a80bf1f26082407d81889fa713cc275824d1fa53ebe2988e890a5e3c4c01b835b0a523c9c2858fe306da14c474485291e4e3f4404080130a5e3c4c01b82110a1613cc27587950f361c4438c87630eb63e041268ebf048a0a1413f8faf1dbd3f8e1e283d31e3a02546eb4fe18eb61c643cd85311d1214bc789803706b6142c1e7836c9fbf0fb41fa8f1b0a6e014c1bc4fdd88b63ca27edc65b02b60ba27ecc4f309de0cac15c4fd784f209d4793852d1d113f5640487949fa73afc14282449fa309dc13d8edf0126375a112c033042a09d428f82249f9f05e40b981ec9f9b188435482b88fdf147416482288eb3196c0ad84708e771d643f7873a9f9719c433b86ec900b1d0c3e888048a4f1a7424e41418a4e08b209dc141001a04ea7e2c093017d168e1b38fc48b3f168c272859e9f933f240bd81369f93044c0f68175026d3f1e2ba83c90b413f162c5809f07753f0e28485d70c2a1bb27e0c0931f7f0a141384115826e006c08980ff017d044e08a811303d93ef62ae8fb39f661d7a7ddc4db0baa100a7c5c21f1f151e963e387a49f473e8c3b14fb990261fc23d4c8090f513ede1b183709f6b1c443cf4fb390121f7a7cfc3631f3d39ce2bb85751ce53ec640487629f5f15dc13047bd82aa07b238bc7170f793eb638987e09f5717fc15047a18e261e823ddc7ad0ff61eea7d4c52704613e9e1b183e506e13e963d48fa390121f9a7d0c36307ca3e7e29783709f3b08641154f9b822e04fa7ccc8090ebd08c610c82309f2f046409f4f958f9a1cd63fa87348b73055c0ac80248b6b16e427685b49f2705440a780249f231a740ce849c9f1f019c1234b5f868a0d62320c117056d18ee32084ef0c752a865af830905e20c145504b5f9f1e2d7c1798ab29f1f0bdc1868a9893df27bc7c7830f05ee279a7c7c9ef16be0bd44fd49ef86120bc418389ee942b1214241847714293e367c6843b089e3c427c6cf1308863c8a7c5c1170c320ada7c4c3cb07a23c3a7c3ca09174611fc5cd4f858406054c0c44f839f063c841e98f0e9f070f341e38f169f0308441124f7f8cd205ac5044f7d885223f25dccbb9090611e45db4bb9978a11dc5dc4f7b807e04fa7bccf791ef6009c0158d909ef73de469e80311a493de6014802f006a349a7bbc20106ad) (q (ReplayFast.packedGroup 6 0x9821d1c35f074d0dd61ae837486f70d741bd42d586920b5211dc213047508de10982368473084c11c428386960a0a156c35f0745089e1088226845308441144217842e0ab21abc34506ad0d561a2835486a70d141a9436d86b60db21bbc35d06ed0de61ae837886fb0d741be442d86c210b21f8c4d307e11d2e3c9874a8f231e4c3c847398f261ce20e8c7d103a11d163e887448f0b1f443db47378fa21cda3a1c7d10e85001e3c280068ebb1e143ae472f8f0a1cba392c7850e491cb63e3872c8fe71fd43f947b58fea1ed23bbc8010eed1f0640087c08ff7203c4064781901e1e023b4c80f0ed11f6640987d88e37204c38d47bf90261efa3d9c8130f651dfe409877e8ef3204c3bc47ad8ff61eb2395c7fb0e551f5640487d48e1f202438746cd902e1b32408c81b0d991f7640a86cc8fb7206436647d990221b32274c7d909d11f5e3eb84e88fab1f5427447518fba13a23a7c7db09d107463a781d08e9b1d340e8474b8ea207423a3c74b03a11c6e3a381d0800f1c6c003470f8e1e001a850c3f5077d427e0238fb6864f0d1c1934329868e0ca2233c4d108cd0fbe26983ee87e7134c1f943a186be0e821d2c35f07490e7e1af839ea117135c845452789ae149a3b3c4d50ecd415e10d905680930d8c0245069843a41a282fc36920bd404e2a59012845708641154f778e063dda819c5792065403e1b3900ea0230d9c80850198c4640627f9c5191fe53f3610f8fcc90170d1c405414184320502803c367200d1c661ae8718a13b01147ce429386a20a4a116c2190459100e26d840284db08741364271843a09c2137c21d04dd126626b8498877f0d9c1df43b986ce0ee21dbc367076d190610f864085cf0d3c17342eb869e0baa176c34f05d910c61b48430866b0d3419a42478436091a121c21b048509ce10e82728567087c15942b7843e0ada21cc369087110ce1b484328483086c120447589b211d2239c4d908e511c626c847085cb0d3c17242e9869e0ba215ac21f05690ae610f82b8870b0d941c243bb86ce0eea1dec367077910de1b4843688db1364236446f89b211ba270c4d509c1128626b84a0893b135c24e449b89ae126a24fc4d7093d42261b29088a0c714b47ee505586d24152820c21d2081141e2839062a13714c4117475989b21d623f0c21f0fc13f6e1a78fdaa133011c7cf473f90021cfa84bcf8f048e15041ca5095852e108c14c5093808e115474042458a9609123a4c74903a14246291856f09ee18e23e1c7d10f851dee400877aa11f017c0f6508d841606222d2c5a50b521422845c1a50a4d3fd602d8ff4a113019c2a58384a10f037c06d8024a10b00442788230a10713e400c90089e7b3cf421f845908aa38f279ecf3d089a112471f4f3d9c9e118479e443586d210d2840c15520d941fe0d280d303d9413e8278e93088e383283ec48308f22dfa26fc4cd09bd41ee241847915912846243848308f2284283cc5c70b8a142283bc34f02a60b9283ac7cb0fff20043ff50738a8215ba838c05b007601fa2f8c28d0be20a626fbc3c507a637da816c53320593d067218f4708823d02837c6d10db21afa21ac623086941b626c8657070211ca21ac123086941ae1ca83f5070941a61b3858b0a11419e01f8fc4a0cb287456b806f1325418e27c8019048d418626a820b0e1213823b3c20b09c10dc63c28766809301241b8505f823210da82ec011003201fa82dc01500fd3a96752844308763a52752cea5089e3a4a82ccc5b0876317a82bc05b048d415626b84d90861414e2a485450dd906061018180a0a30da408c8434a09f11742218e0ea09b0da421a504b8a6e014c2ae807520931f94391c7c70e45411e1048188a08b086c2a08242a087033414150418b16027c139503f8a22157281ec5d30b9e142281dc215010a098a6efc39507f60e125a1cb4302d605946ca4b439bae058c6cd49ef93de2d0c1e18de296870f244f74b3587ee0efa4f7cdf5079e377a4f1c9ef13c62d0c598831516692d0e17d83031685278e4f789e313aa0bf44eb50398db21b3c3435037869a185430c8334a06b074c0ee8182a067085404682628f371f1c3cd503183a607740c445fd8bfa17c4376422b808208aa817c21f02a2046c12384f7056d40b602482309f1f152c7c7502b8a42150480550298b820d2c066828086b31bd41a2820106b1409e28c8577042a02147f98261204b3ec43a95023a0161c14376502186ca136c26c83848ceb19d433e86eca03f0a4c04c80e30775407604682608ee720243b9501ba03616542cb8ba4a0372c2c2c98b26845f0864022822e8317062c12a824f1cbd062e75c824b1d01061e0c381d503154066091843885a70d241695017805a0db403885258a4a1e5a7bbc3451eed4056016836c848b086c033828d0489404e16b8f8ea02302541dc500f833a06641dc476b90261daa806c15503113ee67dc87b2a0171a6c34c85088193160c2eb40c5818a002c064500984360912803c09507753e3e10d8f8ea003148c33d856e9ffb17042f34ff78a4215fc2d94fef8f1e1f3e3e887ce9fbb01041184fd786920be47bb4fd3869208d42e0828303960b527dfc03f02260092405c697032a0c9a3f4c4d7069a1aa437647e18c46048c15b479f8c261424326863c8ec713a47fb85a08ebf0c4417f8b5a8e3f144c11347198a76) (ReplayFast.packedGroup 6 0x16042db52178b0216ca90ac57f0775484e27a9008821f021c1e680b081070d8408780830e1d481e0438575240d484629b805306f1483e2bb82792075483616b8246a41714e48a552098a6e1572903c3cd0559481616b82b6a2c7196c8b15203806e08a2900c031005634c28ffc01b018547f608080c4a3f714a431f51f982ca01d28fbc791100d47d637e866d100e1e441ab51f38dfa0d5a8f7c03f23dd47c627691caa3df06ec7cb51ed9f3208e28f5c013018547a6006801b0181479e13d8f80901f15dc40751e5891e0e92802d0050b39478e0598fc7896a3f1a8f0c0732092156a8efc5331fb9477629b855aa3b7185c82651c3a386089a8ecc7a50e9d40fe12d802d0f3a1e5c3928fad00ea0c0c81f4fd59faa0db28ebc14722be2016402816ea3ab17642ad51d38afe401a8c7d18f151547460298074a39f198c5a551cd806a058c12a917aa39713f431c519f82be467a8e4c009002a04f28e3c6bd0c7d471604280b0a3871d6c3cd836ca3833ed43ca83cf0fa145762bb87d49f0f3e1c5cc915d140143fe2bc82ac9f0f118c7c3847d0902281238fc51321fe1c7a388c7111f0146fe26980d103a146f62b6867ea377004c06051b9810e1d6c39680b2a36f0fd42d151b58a6e0dd28d9c087016546c62fb85b4a35f0f4c1b647438efa1d0c0b743e987d23eda8d6c57f0b5d46ae0218fb684db0d341a8826ca3530d440808296a1ef0d341a890f6a34f186415a5109a21202ca8d2c0850165468e355863ea3431cac3ab426d812609b28cfc65f063d467629b805306f5466e08c813ca3330d4484a51978d5606a419e519587c642628c9c5ff053d464630b905ea31f463c17c82ff13ad463e4d482fb151900f601e918d8a6208c28c5c05b048145a62409168a3130d1c34887d8a30f1c0486fc1fd21bd46163c88810a30743a47c0510391c612ac47446218c42440a8c0c6d108e544160689104a2ff0f4c71f517d82aa060a3dac1ff019e1ed426f517b80ea1c44113517983f605bc39f87cb09bd45de0d386a9093945d6386868281ab034c06a8024a2e71c348355171a1820d5a8b7c65905d944560ff9114a2db07fc26f516b8c92053416a5169828e1914233516787ce16d23eec7810fb9406e2df85e49f7f024c10e8fbe97972f2c80d8b229797406c5e58599174145968b28f2b0cca3dd28b2c6610cd23cba856c5572159458e0ad8474a2c307ec0b8515f8c8a19b28aec4891f0d0476090811d03d93d7e7af8dff078e3d128adc9d30b26273a511c597144545660fc86f7060e0d5a8abc34d033607b289bc14d226d455612f8dcaa2a70ca45af91518f021e2285fc201217d453e30c863c8e9b1d34077514d807202fa8a2d14503420aca8a5c051047545163f09145056945262c48272a28f1d0c3be51458c4212728a1c6d91f9a0ba23dac3f10f6a1f328a0c2a5101544fe08b82b2a27b056c239513b82aa11ca89cc36906ce126a89bc64905a544d61d681a5093d44ce85480f08e8f1cfc3a3513184b6179a897c03f017d44b60aa9016a257064c19351299f5a1e5a893c03b00ae0092892c73f0f160d5a891c1530309448627684fd0c79447e298822ca18f09c4136858b218d44767ce822d001613b413850f98b7e033c87c83f0a237148c31e5119a1823dda88bc1f700de03c23a2c7450f1d445606780eea227065c0cc8024a22305140b8510f8c2e41423a6c7350e9944361f5852f0c79442e1b983f2a2131cbc3f651078ca61bb2882c5c307e1440e30e86eca203170c14050ff8aba43f67d68754a1f71e3c3e784dea1f342a40774ffd8f9a1fcc39a87c90ed603342e08ffd1012094c07850f78b0209ba3dec4d90f7943d63fd8788a1e707f405590dea1e304d40998024a1df097c19447299f5a1ca2876d0b10bc943ae39f8732a1d31d743ce4f959f2a137a873c6a90941439611982d4a1c7054c17450e1807e030286fcb5f218203ba158c6a3033e0ac419a50d58ff21792863c1a7093d2d2e86384171695372e0ca869706512d5e6e5827b1dd92d2e86a8b57096e2d2a86ec1d703ca060a86dc15305d543662a090d780b6402286ac41f218d434e0a38170a1a314b411650cf833a127a866c5bf07e1431e86390cb88320a82864d0050b4117a60d386a9093d178e2f486c10bc5431e5a590c5096e2d5a862c4210541430e3808b5ea1831cdc3c750bf8e062d7a85ec03d046142ee0c38153063942e606783f0a16f16fc85885e6a16b1fcc2f350b38d3a127a3fcc7910ff142c685584dea15f1d0c3c750ad8b7e179a855c7cf0fed42a63d98730a14f170c14150a58a82415a39cc0f10e72179a851c1e50311425e7ca80f0a0ff02ec0de506b840e13823a8c3710ea101660228fa880af015c02c81eca08714842b7502f839603c2815c1d10fb5409e07785e50e731ce43fc501f802601fa80ec52120e5405e1bf8472a02b033c0784fff807a3e727f4c1230c460ae27f2c0091faf005409f4fc1807e3fa27a0c36720d52cd61b38b3490370d6c7f248198436425a40bc35b202d20561b3901e90273cf47a0480f8a2a3ffa406c4d720fd20261a590429003054c81747f5843640aa3f7c27b204d1f461ad90148f8f15e480e47b7806a1fba38fc2110e3d1e4e3818fd681f300e407c43a7843a3f02140c34b0501098e10a826284cb08541324261842a))) (q (q (ReplayFast.packedGroup 6 0x1d8a084c0af18c640b46218c6319b210cc684909b0892348a057c721187e4a0c5ec81091886063c05784331a11063e26c84db0a7214dc93a40af815e496c94280310a26084426b84db031e15c41db83c10c522fc4801875b0f361f443c1462989ae136c108851324b64a14057818f0ae20edc1e083bf0036002c01886291f021d6c3cd836d0f070f5c66c462984ae49e466040af810a496c94280310a26135c26d87270ea63e048018257049a2fc46608c79007605f483880e7238a02bc1e081a9077212d600d8136831f0d847d887d5207618443028325194e4964691410997b21c849418c3f031e12d492d9285186e0d8493985770a26084431487d502121844612462987aa15dc01885130e4e1f9c63491a482130d849398577010a00c4289821109ae136c7d887d5241e0984301832504fe0ae4084801b002a1c3c1df84f5204230c402a9009183d12d60c78bd90e4230fc1b384d909ae406492f8c25078212d41eb8c2c896b49cc018851306b60db42bb82110f2a1e747d887d50eba483c1548ff2831f2f642bb872124b64a0c9428031187e144c26a84d709b6063c92f83b9076e002c009801b09ea13b481086290f06479c8018257049a12d484f8bdd0b3a1764212836d01ce1e7439791c48f0715dc26a84db0eb61d5c3968fe1238a1ec42ce462987a6427c01885130422331c8f28ccf06ba18a43a991e72006095c1268bdc8c5315dc7d887d5241e184430283251932496466e44b5810a1f9c3f58fb10e5a09848d2827f0352402409b8bd702fa31b20c7c3c117b21c8492d9283250a00c461f8513031e4694397872d0f3a1d6c8f3900304ae09341b683d717b9063e390928317b20f042bb925b250a00c461f85130422135426b83d70fda16742d0818f0ea61d6c7d8879b241e0c941b691e5101e12d42608cdd125249643ea8b53055232620c7c5770062144c10891e71fe6400c12b824d0aa22f741ad836d0f2a3ec43ea920f0d1a0aa4314818f064e0b343bb87828fdb00c428987eb0fda1e6c3ae91e72006095c126836d17b931a626385a097b31c8492d92831846496c6488c3f250a0f54289821109ae136c641925f07720edc64380130ae213d427684fd06c24084642853717b21d4c3ab87d51fc2181463485a09907496c1eb8c7f9906110c2198c8697b300c428991e704ae2f6463f4c698d5618fc64a4bd98062144c8f39003049a2f6491e8c68a50f016c91d528584f609d46485283a4aa1c8268fc5291a3d4a0608b8136a4ff00ec82d813c97bb2f7465a923d18e108e629c805104a608e2801c513200549f62898f80a4f719a45a5527982fa04f293bc03b247549d6675908918f149be0be807e989331248448c548e431c849379270a4e7136426d85390a6e307c8448c30a4e3311c2288c3aa4df1c84219926f08761144686526f9a321114681526b8a2209642ae5269819e07fc7cacf9501e1479626c84db0a7214dc6389089198d478e02d82d7050a0902673c4d909b631dc8448ce699df136426d8c7d211233ba3d8c0e70bb21092390cc3f24d21c843d847e38f521e541b647b18f62478c93584430fc52fae26a84d7095e49ba3f1d235006614441e5808709aa135c1b6879d0f321cbc3f18d0917d64794059926f89762e72935c3cb246a135426b8ccf091e2e7425c8b9f0d7a3364584909b04f6314a8f1c7b10796021c05183eb23ca478c901c4430876334a8f1d235199e2fac288803324d6478a8f2c3cb010e48d424784af199e2fac288803323c702cc397879d06d92fae294909b18b609d464386bd0bf62f9e2c085b08f6348d4678844319951c8691a8c3f21320f041f1838f070e1c84678843b19e91c8691a835f010e1c8421d8d1517d6339c2868575004e014c29b91e50fc61ec43d1837b0856001c108909b20b11c866848d0317ce338c286802700a614dc90187e30f461c841bd47e38f5a478a390c7210fc601d4936c4810ab9478e39591e2a4070964901526b89aa135c25d8b1ea4d348d461b9263887630ea8f1cfe123c5497608b82b8a3c7021c2ba91e5074a478c13d9203a136316a8f1c08723c5344628f92029a0f135c26d925c987f344461f92350876341a68fc619238d0fa6021852b07d130fe68f9263187e116468852639a3e10cc9318d06a4cf41d4337526584f2469202ec05d2041498e21f8d10a4c314ac84f480f84f2203a92fc4d909ae136c1dc83b7003613f421c525d87b6404219ec3250679496e26b84db013e162c1df5259822e495e30c82b8a4ab0f64917525387ae493a928c013017d493e26b84db07720edc00584ed1f6d08be0ed81e3045e418c0de524d8a623f72925c4d909ae48ca924c32b0671491e08b813ca2030344880524589b2135c2518bbaa4871c042df81fd216b42d41ab50aba156179a920c051102d48fe3808354a16b42d43c65239982248e421e8433181948f602d803b02fa48ee082807ea4732fdc22b8c10a46f12045a84bff89b2135c084810d021630345ff8623087110ce26c84d7086548d630b905488670464219523386d24062918cc0721122fea117c52d045d48be26b84db245b15fc1db522b8e1241aa914c07d0541489e160880aa44b1c2c34346898e0e1a22894d1290ab5488e02a8238a3cb021c1e591e4a44309ec3db521f84ea359a90ec32b2081486e34e8498a433) (ReplayFast.packedGroup 6 0x321e01b836c990b087c10e8c83867631fe1a1819b066931f628887d098f302142bb826098ef044c09f4c758cb644f2169c64705a531ce0ce849c98e307740ea81bc98db15ec29085088dd31ba437084d902b211cc635c06103d931a6829824702a2423a5ebc6210571212e0fc816e909321244258508928b07cc0fe81f9128924e623e8bd69247248c23f893898ab08040fc8a1c977f2efc097812b13ad2efe4ce812d149d285650a8a1d142a11ec5df4c53854a0b32624c5cd0a11310e2ca86f30bc930ee06785bf07e530c6049827298531b4c36d86be97b31c1433f4bd78df6457a024c53300910e6e7da87d5073648423eec2c90582313202ed23500ba1f746088d030a9a111c08447dd887601745eb44e98a5e46aa02ec05d00863e8202ec05d06ba307426b84db0a9a30a428882c7021213a411b818f08662f646188c1118be34546818ca5042200dc30887dd0faa1e541b683c1078a404467a47dd8ae215d43ee8cf49863113c6144bd98a9a30a4163810909d208dc0c78bd91f160b5c92c844f0a22304462f8d15197e341c01b825719ea0f141b6879d0eba3e0413b832b191530a61638cd300ba153408484e9046e300c6298433199e119402e8bd906e615341ca87ed19a61b5426c86e30a9a05f43438cb50cd2095c5654c258c3218e2611c1bb20cd2fee308876297ef14a42c08bf697af48d42a68bd718192f7e16182268fdb00e402d87ec97b331dc5ec844f18e12f665ec8bfb00860f947db84ef0a5e415463e843f18e92f662a68bd7858e04223dbc2110f6e40943e34bd58f4a1d6a163c2c7246a2b4e22f84531a310b1e22984471a0501762a6805d15a613a41638ce695a7136426d8c4880bb01742a6823708662f7c21d8ce680bb017467349b385ae0c72163c4590882308a02ec05d17ae059412c812703b607a40c184d509b202be4da8477136501761c5838f198e339c22b838b18e6339c0578c5500ba13d436a86e309ae15340848237058e2f54219835b0fba2f7c5ec868719be123c3348ad297ef1af42d84bdd837644ba163c54d02122f5411b8c7304ae0d6c5ec40af80ba13ac85e405d8daa1b8c2a6805d18622fdc6148bd9015e3154274803d19de1a0416391ce815f30c45fb805d18e615340578c2517b902be6188bf718522f6402e86d50dc615340578cc7187633bc34091ce98771b54371852f0d0e453a057cc3117ee30a45ec82570a26492c5ef854d006e089c3ad87550f363eb461d8bd5089602ba61dc03718622fdc6148bd904ae144c60e84d509b60db41e080fd23aa1092618c05d18e6016c0f486e3054630c4174824698630174618838f19ce115c6634c3198e61534084823706b62f52614c05d1851309615e82c317ee30945ec4bf789b2136c5fb4c2d84b2089a611cc2319dd307629b8539183a339a614cc73184b016c9064c23a46a2f7a60fc3e52131307629b8539183e30746774c1f8a6e14e42a6843f08b22ff45ef4c1d8a6e14e491a843b17bd2ff6219823697ef32748448c6a97bf136426d8c752112338a5ebc4d909b62f7c8448bd697bb08dc08b8109022a2f525ecc4d909b632dc8448c6c97ab136426d9230979f3e6438e4929822e00fc09e481b812609c2407c529238d181615386048fdb03ec03f474f8e4a1e9a0c7c23702121d3c1538c03031e42623a7c109054e48e2356c05122f51826304923713bd182623e848913b9181691c8c0286b705f407d9070846f04245fb823718860a9e1f382a6855b0b5c15a42a789aa136c2fd87b0846f04245fb860909d2307410886ad046e311c3028c3f24e6144c1af874f0f361f5c7d6810917ee04041538c2d006e0f141b642a7987e13a460e851324e604245fb84d509b60f9461d84250cc217642ac42378d5a30fc2748c1d0a260844939810917ee0ab427584ed0a5e30b41ad80370fba30d41e2836d0f2a1e747d88f990faa1d743f68c23074e307c1268227012609cc138827f0656309415382368fdb144c10882770f8e3e04801827f049a2f5486b8c1e8fbb135c26d8095077d1ab62ba8577186a496c61142ad8d5a13a460e810917ee30fc1568c2d0c1b010c7d342ad855a18266838c34855b00dc1b08513042249cc5e784cb078a0db43ca879d0f323ec43d487d50eba3f84301860d0c121844612880f0fda206c611808d04ee40cc3e382ad074a16740ca83270b8617743ee481b81263f42407c00d00720ae45ea900304ee0cac61147ed8422144c9398361006e0f141b687950faa184461287971f5a1ea424783a5011a308c3f6855b0bb2432a3f6c257049a09646148c1f23c62f523f5c4db09aa1ec608084248c0b136426b86050c0e30dc9198c248f072ff492d8c0a8ec70854286915c89d34274274472b856e0cd2390c307224a05ba314ccfd091e3422274c10904562fda0c7d23907c6300a084c72124aa063c3908109188e116c3144109987e04240c7872124b6308c0578c1d09d218a69298c2c89d314c41ea857704f249cc28680330c5213a2356d235186d18a640d86032345063e0578721031e18a49298c528c5310cc2218c5a831f0424390925324b631fc9298c3f0866063c314909b19b918a661f92530866063c84d84431a1913a61e9803306b615dc13c821509d21d8c39584c72349063e22d857704f208542868ccf23ca0d841ea86ad0c0a)) (q (ReplayFast.packedGroup 6 0x2bdc17c8af2953726bc55382fb15354c0e55f8aa705fa2a6a6b0cd611d1a4c0c6a94d61a60a4c0c1248d60a60b35c41258ec2a60709541278e669dc73a346ed82751dc536e613d8db89ddb361c6ae824d1a9d351e13c92f49a57351c6954db9849636e273ac7131cea09e46d84d4784f209ec6a34e659dda37fc13a8eaa8ff31fe476a8eaf049636323fcc7f91aa609346b047f984b239922f0c7f90bc14b9697290c2a6034b941a952ff955e2a7417e8ad6a5fb29f48128a82a5f30f8c97c52e58ff24b9287fc08d21fd4bee6d9824b1b813b1612a824b1d894be629592a4a5ef34a41268d36a5eb36cc1298da2a5e72ae423f89aea1d326bc55f8315154d3b0674f82531cc1399673382531d5d357e6888d57a1d2321a6a2ce651aae35446a282511a91355e6ab82570492357a6abcd571add3996760825b049e09547324ec19d8239741298e8a9d8309641258ec0a5e3145c2888eaea5df144c28c851f1e9115162a29008a43f151414690089aaf09346ab471f849a1c7a5e7c253179d3db674b8e5f04a6352a7b4cd6d1d12092c75f4eb59d6a094c12c8e5a9d6b39dc1258eb49a5734ac13b8d269b7309dc6dc4ef184ea3bc25abcd39243e354a389c27716ad0ffe0158713044d03261ff80c89e7f3e4c0c44d85887a11546c2444988923d147a6843f1e7d1126224843d08aa3db2224cf7308923da2976c27b2191377e76d82771d0124e649c8ddea5d71bfc85552e79e5609ec74552b386064aca964d2eb174543b637f90eca3cb479424392e69bbf4b246ef52eb890e2812974c485133d43b62cb90eca203097c88051838a3e460a973c48313ed4b9638085e4a5c71bfc87652e184021c0c26f92df9fde42fa2f0c7010bc14b7638085e10ff2430a8d0c27523413e461b28363072924e696481f903e6268a193c6fb08fa3e4449c40a183ba07940508f9285a7160c1fb83b6838f0b4c0e383269e7313244c149ef93de0f2c1ea83d11e714b6e02a823a965f033c0668b2ea3ef47dc8af52d98402137a7d0c6fb0c8a11f47d047118e2201d296bc00f003a03028ddc00923754b563808356a5a7046409c52d18c7a1afa967c3c71c8139f670a82c11cf94b3630c82b6a5971bec37e8b889c570afc715471580561c52964c20103ea07ec4ce52c7895e2e0a95ac20d09c14a5e94d92969bbf27dc0f78a5a8e8b377c2a18394835b07cc95a874503594b162c183baa587024404781eca583047c19682b2a57f161413852bd854a44da95dc9a3025e277a063c0090026031a95cc1470c8a4a7e243830f253d46fe0a28647237d4ade11a916aa56b07cc1ab45d789ee13f42eb52b3828a191c40252b1860e2d2a957c5ab18514ab68c48786a5574aac1765295a52a27442428b24a557077419a52a98af616c2953c21b043e0b9a952c57b0b6531260158713193917462e88c48a547004400f80c6a5433c9c78983d31bad4a7e096862f10094a7601f8138a5370da41b2846c8c47087c1b486230a1122ae45488ab0a114a660a98319208d28ee51d89bf025e266294bc5b908e54a56243848313994a4e30b863ca2ff394c8bf8d9aa52306740de528f87aa378292fc47324be11b2946c09704e11d263c08748a0770c5481d528ba5160c5418489bea51727141878ae2a51314cc2988f4c900b201433652838df6137a93cc01b002a039293ac15b05d949ce0a68466a4db1b4c370867e947704ac0968a3a8e9f014c8ce874f00e5499e63a83208bbf07ec2ef525f82ae10da92ac14505a5494e24f849903424132928d0af1095491637f84dea47312ac5c1415d822605722efc6ff0bbe137a3a3c74702dd48de7c18ddb1ba60f146ea52319b1a35fc1e68d36a44700ac64e80530e2548860ad82eaa3db47b43a9520fa4da1c628c1c0372305473629d92229ec73d8c70083c71e91471608f91cca307460c64351a1806247148d08f80a41b018c123520b85823822894c0912251480674c8db5078e3a828f3c9b7090a2b528e7d1cf144212145e451e593f612145c551e3834e0cd2033c067201143ee03190faa3af18d41a151d58b2a165c560452580a214927d9c53904723ecc2ad51cf890e120c50d51cd865a0ae28e3c1fb0912191c0a286fb09be1f2c8dfc73f0ef61ffc169816f058219b28d5c597015a367a378c6f10c5a19b28d1c489164545ee37d81fb0912137a8aec00924a144f61838a7ca25306cc05f4137807e04da3d2c7610f4a1c6287dc2dd048d423e1e683f0a04b080481250758f1641c63bd916aa0cf0cc4139503b83f240ea349c693074940ee24490258e06408687d8f76a033198c7b94137837604dc00d80bea007047421c4fa1a4ce137a292c02d00e614943e84f91a0ea137a2efc7cd0fe6177a748c79b18f936b66d68e91079a36a26d6c3d3078a36b27b3c0930185348e7a68f67078e3812683c11b056d2f3e016805104722f3c0394cef8072030a673ca85157a166456e4ce3a2520db2669c01304e1331e24091d6966b160c59a4c6d806646ba50ac2c3239920561a888148a7b14f46364a1194222852616c5131859330607d914c996f00c48f34bdf806a2f7a344c34d0d1132d61089220994f12e49224ca5869646fa643c51f190d31e613c8c78993b00ac8014beb898a2faa64cc2532415325601b92009923082c80647c7842a1f1a645c4d71f21) (ReplayFast.packedGroup 6 0x4cfa9d4c3192245480610191569b5b36b4900529184064a429d3c4c714cd27f618b831313f94e9634e8436a42b0fd490a53a39f9e06f29d0c30705ea2a629cfc57b0afa1bb29cec4b915814e6e1878a8ca733185c31f53978e0a1a1a091c1230eb14e562428bbca7271c1431f53918c2e10da977c09701321632975c6e10da61a1a74cd2ef25d63a642868e96a71f18cc31a85089d5b3aa43318eaca03340647b751a3a346273a9c6c203220a06129c5cabb135e122455f4acb890611dc565538988a2390a7b9cf731ca6115472c4f7388ae11847b945478a8e193c1c243e187c2474a9c3c08701614e162418b74a707144429c8ce2a7033a2c3308e8ea6ff056c1c2447182aa193c2384ff99ff2321a9bec1030ade3c929bdc58118614de61808b30a50707fc941537782a6483293ac65b24e94da679793691bb94dd613f8c78a6e7187c21b537181320fe41dc536f8a5e18fa98ac65126293e967d283a4a6971c142f7934aa66b13b427e863ea44709649115213869a0ce2883c4d9220d0e9e1459008838700ec99a40f3850a484c1d340ed81da070c079536d869205143a55187819e461a899c0cf226630ea9b5c4170189334e1d59252848713ac27b863e8483090c12084f519a54da613c8ee4a6cf1944343536591c623840124845908a210c0125125a24a4ac4504512586120c544ec454583f24492175c6e10a8a0baa9b1c9f316b60bd459b415d82ba07b29b0c51f0a263c529afc5170a22146c7ba4f239e263c8c2258e32a6bb13d4276856ea6b713e4278856ea6b313ec279856e8b5f13fc27885ae8ee308743b84ee798ea019c7c84de39b8e3b9c74c82751bc54d5e28c9005196d4d5629c855aa6a707e40fe894ca63311948ce51ed820a0a6a8a7c6f70b2a4c6486a47fd87be010c06047758a26096464e90fd24111bc68f68f80838f0bdc15286470d2218b40e387750ffa314c22986f0838f1de43bf81c69fdf4c3c7f792d49a5b193c2364c2786a2174c37648059a5a34ec15f8d26834b134c2668a6f02be04ac0d2867b158a2d3c09d830b184d069626984cd176613445d686250d9207140e686c3100a0bbc9a98b65229e3f6a0d0c1a503412016095848710094d4e17f8ac4a6a305549a7c20303054d3630a861718e5405e327901683430684012534b84be1bb2250c69d0941439e0d390e68d431a843528508a693003c0108138896b002c25a5347850a019a001c4d3099e000a9a2c45108be30e29a1c7a123691f8e01987e3266d17b62f686ec8af348845ce43a389a6133c046857907454d0626984cf09a213345db837f175d4cfe385933d8c9e19fa99dc7c704fe0a6a001c7a31f6a1eb43ca83a100060db299bc4d3099e4cda99cc4d3099e15d41cf51b589a613448da4bdf84ae2f7a99bc08707414cd608c8024a6673ed48ce533180a60dda0c9cfb10116098c0c9870e80ef01dc82343a58aea0e92997c02700e540fe29c80510f2a40fc7cc914aa65b1c343b3428381a20a0a3a8c2150ea14cae1a786510dd9159e11185951d19158e2b385630a1147fe00691fea653003c00e80c2a64f195c239514986664522992c62105694c8e277865ca64339041e18e4a8c3f187c30d86eca63f1504123531d8c2a184c37651f783fa1bf48fb8356a14f1a7c19a4cbf81a2429a65dccbf197607b2810c7010402408298dc64d0c96142298cc6c50d5d45c60fe9170a62f07f406787010b7e1ce298ac31921b54c4e2b69224a62307f40379171a2e203c2336c1470c8a1bf41ab878b0e7e1f043ff884b22d21134336530d8aca4c321c0c69d0d321b645ec863524be0e04805530f8dfe45b21d9c3b308054c362b5900aa4171c1435f4da58b7e033c39c42c19b220b046d24e6ba41639aa985c63317b14c263278472a60f151c376469b89da13f434d4b5f8c5e2d7a968d0350379472e38684e0a20b04d40998351210e07b40cc90f08d371a6c9684b5f969618c456f477184360a4a39dc1fd25c9170e0fe8b5e8507170c88287710505089e8b880ee826300d4113873b0261454e3cd8c868f0314a48e585b08edb185c218432989d613d42d842818afa16c212fc5670ac6402a0e4c153064506fe12f87010b8206fc14081c30392454a0dfc76d0ed61e043c38329037e430a3b8c7850ee1017602e8c3ea1ab1c0486a8354a607148427a857d0cea15ba97cc3f70b454bc618882f913d9296625d84a314b131b628b8c6c8bd717ac97c52eb8a3e4bc2965c6f9259549561819254a51314b49444c2d805630b265bc519196d488634e90ce9f23196c91040678a96019a3a2cf910e892d8e9818b6325d62de25b1c2f906262d8a975c30116b543a69759244974f2e9c12b82511cc52e9e75482491da5248e4918ba6923b43a4983891d16f14c1e189831713e539b613d8e6c92472e842448a06923b0c445044855923a248c42a491da60e213c240891ca60f122423e88489cdf11dc24289ca9b8f371c13d82791cdd371e6e382771b514c162c183b69de33abc7788e00a3870dfc63a4e5190263cf422b843d1ca142be0b890af06a5151602d85449ceb147c01b91c29ccb39d473251478626287289bc6f9198d17862f092d4942711dc5094edd828a05bc8a391368ea315e43a887c69d6b11ec5644db98aea15dc76e4d479a5636e46a38eb487ff144c02983fe95e7)))) (q (q (ReplayFast.packedGroup 6 0x108420f840d082a1b3c06085af093220cc23c890c90d311246f38398889311dc1ccc23110d6008c1cc891f0416138438484c7124d0e6611884bb10d508c61cc802322e608c448f93af0946246a118d173275e1124278836300220da423b892b118610a4449823110d20c6498a908308560c147c648699126006427c88d1048e0bcc1b18369089e3a947c68ec902fa092c6bb4449a2e64ebc1b1836908ee113c495842908a638f21ccc023073211dc9d78479127624c483084ad12850e66011850309e20d8c1b48f31123e418420a841f124e18dc22440238a0613c427f84f91dca0e64424891f004645cc4924023873221ac27f84f909e2140c424802306c600441b481390256113c426c43b1c790e66011801110d23bbc79981390e1a103427081d3082a44e423d80230032007c008884d108e0e6442248699dde45cc799439986ce0da4214839910d2115c7234925890e249242bc48510ad3cc624189249dcb137428184f109fe13e47998485109137be37b91709bcf11e449d49199256439c46e45c18b7e1704439c917231222da434c36306ca0d9c1b48ee4906720cc43484c9123120ce439882b106220cc1cc85931e6121ce79a83991e62379c05488730b2621da6f3c36506ce0da46f384651bdd3cd643684c912653bbe23c8eee90af120c42b4449924216bc47e859308913cce23b847b10a13cc61b2836706d23d6c2328f509ddf11ec42b4ee59e6611947984ea19d1e3b9413a8ddc9c9f1bdc1aa4df583c61bb26f0c27b1bad24262fd82a085cf19441734885a10a221244ec10520b910b626884cf0859221644e8909104603f44424909913a0d8c1b388a0918b3d7c6fa8f35079a3782450cea11e6a0f2c6f0489d913a2282455ce3f0886393a44ecfd10a0613c427f84f906ce3bbc44e922b244222ac25188a6913b140c278863f00460044462813d1139231620a8909118a12e44614909904624240be889c9ddf140c01184f1002204fc777863f11393bbe0088023027e2274411801f06c60d9c35e8cc107d52426281802306c60d9c80282c505763c147b08f470572321c192832b0f2a242477750058a06008c1b18367211a3c4c15c8c87064a0cac3ca8fb12009423677a82bf1e51401678e90331dbd3f461b483631d4937d61e28df49dd704144114ed1805614648028f809d430f0c1e88df09beb0f4c6f849099f6240ca47ccfd518f123d60dd80be91db147c7c048e98a2e09e42ce8fe30fa1239636c86cf0d0522be0a983192119228e96f92d890470d941b183950a9a17fc472850309e213fc27c88af11da105420c84051156208c45186ff11d24c3a476c8a109e213fc2d9836306ce23b4478c10113dd23b645084f109fe16cc00f836300220d9c06189ee91cb0d941b183950bfe13c400f84ff00223ea447285b311da09c47e88e6491db10ac8c484f10bfe13fc2d9854d06c60d9c1508421020227bc47c89051212080438190b691d316fc85548e586ca0d8c1ca85ff2195238e29d92da913b0d8c1b48f3d1e8e210672a844b1ed51fc62e090ec89631fc40118019003e004442084b111ea227436688e8913b227425288ec913b10843f8c42b053e00640088023003e22743f844a186ce0da4250489d910a17ec9ad48858782007c00880c290bf07fc07747f1882e4d92258c4b10fe1210620c93648963107c20a88e30d5623c42d785930d56140c278836306d218fc224442b88561084258885f11da210425f88e29083106421544b18856221447a841911c612c4420488588560d9c91088e9113a4624472829511e2221484293b327623b4447182850b2e0e647508eeb020209d46fa53b389e213fc20c85b29da30d9c91088e927620414471859707323b44750824b1b014ec61b1836701760faa9adc36306ce0fac4f788e28e731be406785bf0aae1ce297dc2df048d4bd620a8910a2074bd412c92faa15323448b1891e927f42a449d86ff127d42a637c86fb126d23ce26388e7897221ba246c64f253510ae21588e3091a007c00880c306c60d9c46ac5fb13dd231e3e68735222921069d788e88857105c246414b8e1e052c2158466904b0d941b4869182aa11ba246d18911ca2094348848d11ea21049db88ed082a23c447a86f306c60d9c2d788e30b2635ec6c0901b078e1fdc39b80ec90831a441b183651082231c1ca932d26b5231e24688f50fe34edc476448d86ce0da4246921b11d1123624687f111da1054881469191e220948c488e5019e01ac82e869111ea1b3447487f111da48ac20a885f11c607c41cc80f1215243323f8c6cd094623a2366c36706d2486a348c06b11e2462447285bf019e134c1b2836706d21bcc46388e921ce23541a3869127621fc436688f30c86191489d88e6a7631cd407881f12769231e9db88ed0046006400f8011096210549b247f18de6462447285bf09a60da49d984710fe2239c18c88c70692192436651898baa4ec23f8c6f306d211c447384d106ce16fc9db88ed09aa10541c988e325d640e434385932656190c80d88c70fe21fcc1a491890d9a235434790e711d14ede25384c111d24ed69d7885ea7670d9c1b486cf0e1a1c1447688f5094e126447453b186ca0d9c071840290832094420806f11094ebe0ce9138a75b130c25589329f77038c7dd5151a2a2202a9d5d2571fd2047c293533f8ada) (q (ReplayFast.packedGroup 6 0x208e0679170903b3b0c795824d1d19204e75f824d1e49158e20a85629023086410e84088f7f07f496a46ef8626155c0c645638a06158c20f86ee8f271b041f847798432086c88192f71a4d1dbe6dd8da7049634ba39ec1e505251c6e86786cf20d51bbe21085af0a0213cc2d99329003a0eec279800f1f6e27ba2b1c421104e140c2b192d710c6008410c800f113e029c45e813f110e088c0978d908ac716bc2b146cd86224c422b1c563083e241a2d7c0e30baa1dc22b1c827003a14041dd88f709a616fc06785af0d9a158c3b846cd843e086c93a88fb0042005c00e821d001e077c0f282ed0c861b4436c86510ece433c19a890b108a23fc46b86f9028e07dc1a38697032a40aa2d7c8f70b7e134c1038827043e086c10e88c90ac60a4c0ef84e1245645cc37786cf121e242c47083350c8e07f417e8357255a235a2b1c6d320d5140e14c85031162107c25b88b48a07105c14c44ff8de61654357416d83ee01bc0b644f98b9e0a4a278c6fd22e112c60fd848509bd12862ab8364891b18dc3428651063511d6008934a885704ac0968a5086d30abc19a43678baa4b121b2c20106c716fc0c6434984a60964731433d850a0a62175c5cb05d50b5629c8513049a157211acf3d1026394442041f580221a8c353856283ab12bc26384bb178d071e0fa81f303e225fa0c6c7012169004600885d9067a0a82011ce891e4e09dc76f401f8dfe45e200cc12d22f100460c688110b5e007c258848d0022104c14a86cd0842006446888b7046a071a00cc019004608047bb878b0e7e1dec0ea88cd21a620fa0eac0190a0613c427f84f903aa212495b883a83ab00640119110838f00640e3802306ca0da448b8cbf0ede1cfc3bd916b123e11c4327847510a2050c0fc8170803f075441885af11a6063440880190046123436684211242214c49b8649029a458439e873f0ef21e2c00f82d483ab039c00882a0803f08d445c879308550046011801f06c600441b3841f082e17ec25880c303aa2314482418d8b5e204444b8881031a008c00f836300220d9c20b80c3111217ec462418d869200640118413052a222c43d84d301a212343668421111a20dc44981470c9245840fd873d0f7e1c6c493818d0972223c25088989023008c03588228c6f1c2c8de45af8b5e008c44e88228b5f071c32883192626008c2d745078c92249a0eac02325c1006617781c7004600643868823210a107c439841507261a1c4448ba70ca2141a00cc63703aa071c2b682ef0046006400f836309f200441b390852626194420b824701862e9c450888883ab008c0ea85afa452208a0eac1d5004620dc428881d10a64c3c0ff86ff0f9a3ff43f9883b2312211c2d785bf226118de21084b10c6e1b36011807d104518de0ea802325c22142246c48d038d16be0678f94881334ac5ab43998e160a720eac4b106220c1c43f41c788121b340ea81c70732237425188da87330e6420486cd03aa16bc25184bb10d916be2d7886e87330cdc204433d80463baa0eac36506d20cf4204870908de0754270433d8c6e105419e8f7d073118de204833d038e105446c8637066e219a31bc33d084220a4011801f00220da40d480c1110a029c6fc4409881218dc49e833d25e918de20481c706ce0da42568919095a10541cc44098972071c1b3836911be439c2044399867a071c1b3836911b2439c480433d8732107c19e439992361b341cc433d867a0e661e083990986209219ec3c109e213fc2d9833d07820d8c1b389ef066e4a8a19ec6cd038e12ac46d42319a4637dc79d83cd1bc9071e0e384c31021071e43a88110a0613c4118863700460d941b4833d275e20ac480862b038e458c47e84291ed5071e41581c6905f07dc959482b882a20aa19ec82b067a1054433482b90560cf44738810905720449d7882b095a24aa0e3c8751022232c0e388be905712e4408482590ee4ebc9d6481184620cf443b93af046224cc408893d09564bd2408c2310813128c499433d846206a419e4399898a131c48842318d9a1024257839904621054915886687330e64492441d83f24b52204c231082a0e6401188f312010e6620f823190ea08c41cc892b114e1bec25b89010812244c408841d10552046011916d0f921f4c3b587910b8610ac88088b28733128c1cc84ab120917063c885c28733105c118c231126e128c4974231921a24fc118892b0962008c4514231927e0d1c43a802306ca0da42678697032a128c1cc85c10fb21f6c3c387c3046223448b1891f0852119c0e084b125aa0c244614231899e24fc2e0887507321f6c3e188110046249c48f8419105e08c4412885103ee4db2493c42924e524364868925804623ca48dc4ab096e24aa486c9050946240243ac87512622434251893a90eb246c9d788749237243449d86cd0982250a486c41f0046105448688f3904621ce1e0802309e2007c27f836306ce16cc7f388c490d7382470e82bf1c4521a676f82751bad215e1e680ee90670c2c18b8b4a889307fc84b439986ca0da43228647215108c606780cd10e5008e1188023104a123442b423186ca0da4011846f03aa4a6c36884e1104a123442884871275008e118844900460e64996883311e624f2419c44900460e64996823110de1b342d7c4af12550e661cc82310046007c008836706d221a410584e120c2) (ReplayFast.packedGroup 6 0x63c3d8421387860f241e5818f19b20a9c601418f871a1f9437383cb0c06181430187e50dce0f2c0c78387054e301a0c7c6030fca1b9c1e5818f071e0a9c5e8418f8c061f9437383cb187e0e6c11b805d031e00a4129821300a60d7c26a84db084a039c039871d1f6a48441ce870f054e2ffa11bc6031106498411b48838c061f9437383cb11060a9c6084883824e01ac0f486d509aa13640ed86e30cfe060c50846038c061f9691788b88dcf1b9c3d8c8bf199633f41e882a718151b9e30181e909aa076c0f184d7071e2f8c67a82a7181604240d5812702ca060c0de89a3094a2682301c39b09aa136c3d888ba8737135c26d85d90dce0edc1cd85ff187e17ec45d8cfd117e14341c3838f19ea337c5f1860304b2477c62c460380a630fc60e855b0fbe1f947da87232632220c5fe8cf0873717ec26d84d70dce0edc2ff8c3f07860f2445d8cd9071e2fc41cd825923be318a1cdc3c9078633641c38ceb071e2fc468a85ff0bb230fc1cd804918c50e6e60e85130736156c30187df1f6a4c6482a8d0887370d7c10885130ab60e6c3ef48c395b218b456b46e78bf61b9a45ec00923d51b9e37386dd1172163445d88bd117e33f41e18cd8917f0f3c1e48cca917b010c2118f66917722ec60b83cb19f922ee1ea83c9181522e626b84db2022493c45c8cd907aa300a45cc3cf07a2305a45bc4d509ae2fac53384ab14e5192618c8651262a1a1c2a090d72012061c7c28fe48bf3192493945ed8bf217b245ace7d059238aa459cd9f059236d2458c8b1090612144dc48b1936a121c56b48ad80ce31d2209c487090a2eca0abc41302ae11ba0e4c1c905d9229e13c8eb291473eb464c889d85a2227244fc1470e4122762ae919f00e9226642381829117067444548978a4618fa44ace6f139a11ec58c489380ca31aa447c56b0aca1422446c87b0379162e04f858b04e1222e102907e911316fc2cb92e4891b15b424646538466414c2a0805c81c30384012441388da31d432982b687bf025402183df018614ac2bf84130b650de68ec8378910f04b4183847b028e49441a9488588ee4b823d2c047233515863d288e28abf1584271855e910700a48fc48818a864c1a008c011271921fe008938e838700440e146a180221a820d0c011034121ee008911290ef0044986438180220e0212fc01104bd21d6008931a90e70044882487180223cfa050c0110141174600885d08a7b004429e40d580220352437c01121e121b60088fbe90cf004481e48558022449a2d2c0110b49214e00890788feb00443fa48518022408a3cfc0110f3d213e008900a909300447e1484780223e4a2dcc0110b71009600880248a13004428446098c122d2a160c2c11b6d0a661e683d31d8d0a5e007827f052e0a62422cda304f2396a420c1f9215d20fe2b6864f244907860f08df489430c4c25047e3878e1f8a41dc24f207d20de1008fee86d3067c1b44831806e23b2416c51317bd01de0a88076904f08049a947fd812a1ff240fc64b2615204604991488f27004413f800f210d1de617b91be8e27163c38945df84b231222d7c5bf0bbd0ffe12c83fe8b370c3c8e345638cf618e2281c5170b350a5e007827f08460a5a280c0ab0b2e409a279c27f1f5d003e2b1800f11d6140c3bc8295107614042b1800f0436140c3bc8295105a07f42d78915019e22442ff84f3043208746a3806b071e405420b8dc70e62240c1e287b30f2643ca280c563001e086c2818779052a20b40fe88910bfe17ec27985af122a086400e8501043a1fe4035838f202a105c39a83bb12064ca43c68dad1de2095c1a9477989e6158c28185af001e245410f821b126a16fc1508105020222443bc81f9109e204486a82ef05f241dc4674811801e158c49a85970832240a3bcc7010ac6140c2d7800f122a16fc27982190436087486192e50f1a351c3f9881e89e7158c454800f904e140c00780d70ee216ec0808105052a13cc456889b0dfe080485f92e50f1a1fcc2f3854d0ef20f5420c889e89e72044281800f02020a5420c821909e6140410e85b31cc92046413800f0a06086c10e8101020a0a542d7821909e6007428084fb102223bc20c83bb11c216cc2cb87f91ac20e348008de308aa08c2408c503001e035c3b88101020a0a5427988371062204241bc503001e42fc3c687f30e06209c06b87710b76040408282950b5e20dc2f38419003a14041dd8907094a12fc25e892d10e248844a04837843213cc10d821d0a9a094c12c8d471cce20c620c92a4904f140c00780d70ee216ec14a889510f2220c10092e50b2e10644434821849e398a282c5570bcd032e10f821b24ea1414279850109f641dc1738854802f0554984400f8542032c44180170432086c10e800f0bfe17ec44d882100fe1fe441d8d469043086c10e85030b960a4c0f281d7113617ec2ff88830432007400788210ff2060c47a8d469043140c44d85fb110616bc10c801d0a020e3c20b83bb11c24ca46d682231175032e06582a0903f15342f340cba17e1e3c39b87030402140c10d821d0b9617ec2ff8293019620ec40f80f1106220da40fc5030b5e0074280881f104220c4408838f082e0eec4f788269077105c994483790f243cc20b8886906301ac10c821b043a440c3fc83d51a8e105c44f482b8686429c19c48298dee170a412c5bb0319))) (q (q (ReplayFast.packedGroup 6 0x4e8a376c05d273d1bae02e93728dcf0174900401180ba00420aec05d02b91b8e02e8c268dbb01745eb46d580ba21ca356c05d2585187e02e861e8d2f017498e468980ba4c0a33ac05d2655194e02e8c768c5301747e7462180ba31a22fec05d0bf9180e02e86888b6f017431045ab80ba455a2d4c05d10d9047602e811c8b4b017442a405780ba015a2b7c05d1f81158e02e905289b7017433a44d980ba214226bc05d1f95135602e8fc889970174424411380ba044a247c05d0dd907b602e81ec8867121c9594429840631c40c2439d80ba187c801439b93ee11dc4fa40af815e121475a4347807649ba181c70d26790c062428b50858f1d547d691dc842f184410b42a7890611e45a8429589de15ba13ec02b04961ab2117c9df03d711dc4ee41e989ee18f20f1c27b07a6460a0edc02b00a2092c03a41d5a0f62b2c56b41c1807604fa0d6c30306024742084c2f516b903462fb90428177105c150405d81a20e3406880bb0876111c02e810907ca3042068d203017702ec91a80d1199e113c681414d907631f2068c0bb246a0174163838d07ca042460640bb8daa1b7405d80d10d7d02ee05d84d509ae07540a684a3095a29da0a6c4d709aa075453a84b914e503460d680d10866053422f9270829b0174623845d029906b602e8445088605361f18cdc81a30174686845b07c6333a05dc0bb035a078c0ed80d1037a111c0a69235249a316a0a6cad3035902ee0a684d509ae02ec25c84ad16a6088c56740bb835a01740f181db01a206f405d80a3029a07040f484d5167e088c55741e980ba13540f484d503fa07ac067918701de1cd43c683530586105c5aa41eb89aa135c26d8baf176a2d3c19b82c3057a2db48a8835283d325dc1118962838301740f181db01a206f405d814d09ae128c0e08975044625820e0c4a3029a135c26d81c1169a088c56141c183c6076c06881bd0146033c0e084a3029a135c59e82231559070638190de835b034426c84d724c630dc3b69270832300d438f418f80f20092068c0d1031e12e42518ca708ee135c9708b8681a303440c7c433037605340c7843b088a304468c86bd2136345413d9058831f10cc0dd814d181a340c2288d0d0d7a426c684827b18b5034621981bb024e13540c780d116b23034084829519720d1c219909b112e316c30c82bb1941063e26b84d5095a2d4c0dd8b83045e135c26a84ad16a618c421981270322063c0d6843b038106b60938c11035a34620c7c1eb03d2076c0f18cb9087632ea0a6c2a704fa12b40c7805d0dba1b5426a81db03c6136c0de80a3017625ac5888b27029a2bf48c38b230b561afc91a8c3708ba0f9466742a7831e135409381bb086605345768afd181a04241538cb9060a2a0a153c4d509b22c641538b250cf60d1e68684511a050a9e23c8d02852b340c26c84d5178211e42288bcd0cf6343213ec18f09aa135c58f422f860a2b3a0e0cc0d1a1a06b633d8108832b07e444f419189aa136426b8bb90c7634620c7c4d70946063c4428afa831f136426b8b16829b135426c84d7163210a458f40d189aa136426b8bc108522f1a02ec7e509aa063c5a481ad00ba0344153405d89ae13640c8923300ba13540c787e5173a2c2c26d814d202206520d6c05d0dba1b540d6419180ba1b7436a8191035b1afc373419189ae13643b682a701a2017426a84d7031e1f945ce8b0b035a05360c8814d24b64a14631827918950536314827b029906b615380d109aa135c0c787e5173a136c808814d035a123c65081bb057a30da0d6cc9f03760af461a4191982e2fe46068277091e1e0a068c1db03c6426c92681bc80bb063c3f2839d01a214a40c882a7045e070402e84fd0d7a16da02ec4d5120601740d68b6083831b740f1833724320cd202ec5290dd61b740f486d50dc60ba417682330ca601742d28562835b13545858b6b054a180c62641958c0605320c8cd1f01a1053662c848f18b5034637384d5031e1f940688b7509aa0c1455d40d189aa063c3f284d7173a163c585839d032a0704068822f066e2dd45b583530f0e1e243bf876910162aec151822307360d1c13e40d1831e13543f284d9173206540a68b6109ae2e740c880d1140a0e742d484db245a2c2c5338abb045a088c62c8c4f091e0c6462d8b751746492c37e839b068e06b20cac2a709aa063c3f284d7173a064414a8b0b045e2aec111845118cd06460c8819514ce0cdc5b542958fca13540c7839d16162dd414a81f314ce08bc3018c5e852b0d1426a84db1726132c1a9878f194a074414a8b2c81a3135426b818f0fca2e7426d8b93161613645cc839d0996051c3a48beb14ce0cdc5ba8b6b03f20c1c34b819501a22cb409684d509ae2e740ca81f9068a13645cc814709b62e4c2658747052b033c14a89828e93057c26c84d50dc618dc7c343478bee0422068c34701a21d2487746e7831e135426b86058c0a1b9c5ce439d854e0e740c787b10fcb063c26c84d709462e5c4428b728fbb11dc2428a008f6313545ba87b11692135450281f909b2221c5cc47b189aa2c2c26b8b9d09b22e64093813508662d2421481bb181a04247d4860318b51b9e2568ba48c0b12e42518b9e8c07088c55d439d83c6076c3f581bd054d0e6e3ee8caf057a319a153c18f09ae22dc11bc4bb09462992109c4fd09de16ca0c7c2130fca) (ReplayFast.packedGroup 6 0x2c6a66ec6d90d9e19fa54dcb0f138e2bdc81d8b0a852b13dc14a472b8e562a6a66cc4ef0b61333e534855714d5332e29486b70dda16ca594c00d20b5249e8d18b2891d323146534649869e192234cc699274921ce1e988e88dab080c36a466d83f219b205ac0b5124d0e0643b838086a30d4443941a58a460692474c57711d1064e10a81928e4307e4390466d88f219b265dc6f9215932e613d93568ea30d7c3a8468984064b422bdc57b0d1132be1298fb2994f2c2c8128af6832314e40c84ca596f218ac5bd4a77898629da311cfdb047e188a650c00b203d2d0e5a1845327112d0e7a3845f1c7d1d7e3af8e2f08823c42500c29714011d7e21e84571c611cae3af872a93db2d0c4f642e985d2086c1724c9f993e32841848c37157d3286553830d16f1327e5478c37166d31de009900896872d0c1888317171527b65578ad7062a26d2084c10905f70bec4ef82f113d90bee17d8307166531ae471887f0dad27a608f81ec8e5727cc17c89e88347006c0d1872a98d336c41e68e9c9403214c5004c6783f627ca631cc631a660f1469c4c6387a60f1c6c04a6d896e29b262fc11d0dd529b625c84bb14d9316e327939698b34a2c4e892b11601195e32b848e989f4ddc104806310e64022626c30d186e2c0205cc0b501720092625c32f0db916ae1a185ab0675312618882f91381311e1779024987f1a5c88d4c37860a0c4c5a54c35862240921a4ceed06923b4c1258ea8984f2a0c24289a6983b1bf41aa4b2598ea2c7658e8b2508f22c6258ec48308ee2c7260bc18b1ad530467448f2504b235b2606c255049235722b1d1990ac5302e31a8852980f0d3c328847517b2207c359863510a62492466c8cd067522b64569274910f07e44434c03938e2c1c23f8b0a97ff027401246af8dee1abc87a915897fb10d411a49a193422aba5fcc237173a12bc5334237896e08da259cbf109662aea5f8c4bb096e28b2259cacf096628c25f5c0371b4d2f8e7708dd904ea3a2a5e8c83317a20c1418689fa97a32f445a54bdf9d723a041268f1497af094412b8e5e97a30c5c18989d6979b3b6c6e982751d012a861a681ec8ed32a843b44a29946a28a417e8a2a977307547324b87806e14e45c34b9f84ee09ec6e64b87849a237a46dc25311b52e0e7608d4c92c3258443845258a3e092c2924b5d908e0094089818496af3c5c6e982791db5211653a840904aa093c4228d60969b31d45084b43a28e27da58bc27b1e2d2bee12d82551de22b4e6d982791ced2b2e4d489ad061226e2561cb4b151a2a4c81d89a8955b3aa412d8d4e955736247b78eab07fe3d52545cabb25c22a9a3b4c76916960c4c9bc4a759dc629d413c8e6c94eb369c13b8dc494cb3c9c6f08e88944726bc55d8abf20762a9a25ac4b517b90ba647f82e8922307940eb8184921b2444486409b8136419a500c58d0a11268e04d8272934326b423f8aaa8d471a9c351888e92eb14842d94961807e061a337c6f90cdd1fae19587e10fd616324a4c0950b19250e37086d30d05048e0918fda927b1b6449e494190ea19fa49fc6ed0b6109be2c4826e927b163447f46a98d52478a49dc5390a6e3aea2d6c5ad0b4e23fa49bc05d070909be199826e926b187c8264743828a1d0a499c01b01c924c634b863d09d61972176c6d9065e0bb2497c7eb13dd10c69298430925b23fc247492b882e3f9a493c27f001e06cc05c88ee924b1c1433a49218b9609fc00783510e1621d4247491f8ac6091a48dc2df091d055e3f0815682132cfc08489f68caf441c32b8508917722ec5c5439b8736121423d8b7e895b12b45c14919881e422248bc4a309722e1a158c1fb1291059e15883350d4e14220b1c1631a82059c6c44913a2ca4062488cb431a4a059c69a490f823a4132486cb431a5d242e6eb86611bb1241e9678e4a920b365c6cf83c51b3116662cc8a229203117422f8f1891ff196432a8508866309fc007835104ce0cc442381ec8343068424f48fd8b0e123a47dcf731e8923de3398679091d1c7e101871e91eb0cc419c48f38d6a1aec247481b903613b47ee48ef86a2211c43948ed8a924bea1f0c8e30b61058e0b581631ca50f7e1ef83e091d7010c1f28f6691cf080c3de48e390ea1362470c52b07c616ca46fc51119c523760bf81770d59236e028853923c1236635680c291af4894342852910e9234e43d81ec91a303fc07a81ec919f14bc9cc48cd840a066c0de48cb83be079409248c9909e1afa45fc8471fd522ee17b8b5c917300c49c346d78dca1b5c34148b3813a026431448939166381224bc5b7056d0efe24b83be892b224c24a8ded04ea3ba224ac27704f637221dfc587077d078624a81e0916f1a8424f489f857a0b0c77a48939b563a6c13c8e709107068c0cf802490ab00fc0b981790d5a215406081af00ad22061a7815303d9192618c86510e0a4e5c34185650ad621fc26c85cf0c9116ae10285aa90e7082406b81ec90db0cac7f44855852e1ab401f886f018121463c9829290930a142c5406380c6017c0f6483b8a663e9a3fac09b03d91fae1dd83b90b0e12723f2c5210fea0a022f6c52923f64cd430986150bda16c23d8c64f0d0d1e0e3c1816b02ca382a3c1cd4902ce34f23b4caa115162d2c17e8a8c80bb0174449474980ba22022f6c05d0bd911d602e84748e8f0174992471f80ba)) (q (ReplayFast.packedGroup 6 0xa418086710616466431982970a35173606b84f88b1b18cc28dc56709b10c2e1808895112e185c1c48d2c860300a4497856d0a9a0c045768aef15c60d94150841115cd0c064a18301005224bc8cc85650ada15ac2a6830b107227344e789c51382080496a83650f161e1c4e4877b0ed6146c63584d90c86193c7e989cb137a4af48b580e3138608cc13482928a3715b44e7892f138a27342a683651392274c25e8405138d0c2e014830b0e0a1a0c327889486170c04014892f0aca050444a826f090a2c9c3188d731d8a3a3a180c029045e22520f5c3d70b19034e57d840880e310642da4029805201c441f93130ca2338a038c02900e21a149759039223e35141509095067a0a2c069830113ae0be44ea892519060b842d540d3805201c4150903925d60c14179830b13ce24944fa8463073501c6014919900e2034c28d89df13ae0be44ea80cb03d5146e18882ff167e2cc423f80cb1675034e038919900520c14179830b13ce032c1cd40718a9a00a4472894300e20c044ef89e113ae0be44ea892513ca034c1ac43018622121459f407180520c14179830b13ce01c4117c38918e901c60148305073500a6117911f233200a421193130ada1c2c36c86511a8a247c84a828500e100a6180822f23321894014851b107a27844eb8e3d13ca1c14319863508ee27743d8864f0a9a159444784d906ca17344ed451b890a0c02065c56b01963e447738fdb02461d6431192570b9e1a8c26b4301845e447c8cc802913be2cfc1808b591c9e1e2c3c4877b0ff6146c5aa883f262615b45a886430ca235140a390e516650c0646087050c6618d418087b10702135c2b3c8672129146e312914f16b108be014851b0e0a1a0c327822f0e0a1a0c32783008a371a142b6854d0052146c4ef89e113ae03644f2451b8d0a15b415086850ada15340148485167e2d545ac81f90b2a178420885bf169d09be7c7920d261103667bb80d38f1a1fcc70e40298052108c989856d0e161b6437086e50d0a447c6a29095050a3454038c0090026105c2fd80c314e900a6150822304de447c6a4919901a6039c28d92eb2072351474580d91c1600a42b387b10cea34547c7804d002a3a0c03891db0e3a3a1c7da93188acf447c6a2833d23321c142f6810114e9146e1378297233215942b5909509961b6c14485cf10ce21fc30c8c82899719dc3388e2a84df0a84111868502823a3c6a480d301ce0e341c481011d023a0c6d3851b00a60f4440b40d38542088c069868502823a3c3c186d7212a035c09d82050226424c09e40d38446447c3c180d30542036688f8d45067a447c20c84110202426453a83951fea151c66540d38446447c14b8d4900de1e0c8cc856b0ce219dc2b2848501a60a6c06c863310ce136206cc991127e159c4ca40d38aca15ac88f8e510cee19c407a80d701a6036426586ed14ea4afc13784d69ca304ec1028113027a011c2278e809c9735bc0b28e348b6f3ca48468675059216dc15b81171c65391e1958e649c7f1d647c7846d08de152490648119d1220447934e3d9eee43d48a74e318c9e02ba408c27b04ee375c4088ede9c57136434b889693eb0c1418582f313ce42544fa80d71c0b056c2d54c439c0a310a70ec5950bc5381636284fe9a9f040c1168c109a7b2a4c9708a8c904320846a74a9f953e16545514d2f81ae16ac170833d1905339e4dd89b7136a26c44d68595040216fc96e4bd18e160a825e4c5fb1e4d24be69e8d2f17a123a68ea8ce68803160c1dd8493080207b2246c421083e0a8221bd2d506ae4b2c5e4410d9ffe10da085c10b021a3c0221bc437069e0c6a21bc323020a328415084171fce18042fd85f3083e103c1c5838f16520a5c177848d0ce61a5c35288f7063631d4603914906860cec0cd87e9086e23a44978de11cc923a644a88e8891b041424682a09aef381471f486b90d635dc15e82c91db1381674a82bd1df121362278453109937e62278b4299b313f466c4df79d56394c15e8f02978312e45054a1788ee121450b4a1f978211ec50f4bff866a0da45ff4df586660cea6f6c5210aca0f826f3c12f025a267a6f2c2d9065a07b26f0c7dd173211ec50241919c7e3b2c0c88f42919f06ec9a4419f8d0a193c6969397119d059e0cf8166927b06e40d981ec8dbb1b8449e45d78572175c36e49e9823627a26eac6eb0d42123a6e4c1130279371e38687090c75371638693669b57194433f4d9989d613dc9c94d9793560bc44d64d779cd639ea681cf891a060f0c6ea4d23877648da483c30b274124164828907079a0f4c71d45b18a521bb435885b09543348c5504d5d8b060eda6a3ca8d204a2a4a69ecae3137e0c4453c4aa193b20c4459b411fa59a186408f811b15420ad2699c7b1015d0ef62c183bc9a5f0c2c18289c49a570c2c18282f313cd1a0638286809a470c2c18289f291fb175c34b45838b0623f25e8d13d134d2b2e5e88acb1a460c549584d23a7362aca68fc925063534663598cdc9a2b19d448f430188f60c02686d2f31575342633a831a999716d438293970cfe0c6c1a78cca9a073e246e9492d869e24b2352d2c507760ee435288f699fb413411a4cf58af625d2678c9cf19d70c4454246598cb2435a671c39b015e4bc418882f908ee27aa624cc4915e20bfc4e24a1399c6284c50d4ce388f64e5266fc9cf08f6) (ReplayFast.packedGroup 6 0x3e74115911f045a050484e800b09da14b40cf82a1083210446918a08833f155c78a8f2d08c238d20cac0af044605a406c8029032a0a842ab8e8b0832046c7468597140a27cc250841113fd0656057822302d2036401482a113f6315420c8a09111210445074169820608b474440d9890e02bc111802901b21e0c8168f9d045608b4005890d09da14b4150841908220eec7c18163890a2e8a06cc0af044642746a4816900520a8424280d882374d744ba40d9971610642088ba311122eca057c029159600a4561804f05424254081822d005202bc06c8adb136e0ba437d811a81b300a402780af01b240944d640d98052013c1509095015e065437f8103045a036408dc11b02c609fc0078e8902064664794908d059238cc4948dd704ea09ec76f8f270512485c2d688f2823707ec744819f0c4a046c959903b1531046e8cc889f259a4b0430c86bd02360ad479388d106561c4a0cfce891e5242341648e33227e24a41958868832b409455940d983f6425415080d7020608b474480d9032a18ec7948e0504dd0656081822d1d12067c5af82d51e5102be84a8103045a3a248cc8ad7136a2b5455780af0df230740fc878b0ffe1de454e81951592196c7c8833d051a3b7c47982771e4d06560ca82c922bd0ba656d810315ba13043168a331e52129c31c934d15a10b5637f810323e23094174889f028645e2137c62d057e0b24551874324a9067e37f81fb020608b474480d9033e3ca43c08c251e4e227c9598a9e833f18b415f82c915463b7456640d989722b7a057cad51526230c56c8f290b2a1e04793404f916200a632f8029009e1a149759039223e02bc06c892f1e4a35b47448c9d0eea1d5478d8fad05aa3afc7c78925033d0366057804f0d0a447c014865f01b21764989865104de463c7928d6d1d12157c87e8c2c84df013c06c93130ca202bc01484ff0bb21a1488f8f251ada3a24289909504fe32bc75f82851dbe09dc5e440d9815e00a469e804f20724bac01480d904de249427f426f81b200a418040d9815e013c342802901b2058e150911f1d121af4793827b0202375a06cc2a102c63c9c20c88e8818f40e497586870cea193443a920d04d213e2057c02904de00a46138029018e20fc05740c78052013c34280d90c4a031c20589b5136e26b44dd83590f121e343fd87f31885102e1838485155d03663828d32818f013c34286250052031c06c89b4818f013c3428029090a031a0b1c685019733648fd40c78c4a2b545578ad90b2a07e435786c52601013e01480c71a7a032c0639199009e15942b6856b0282153401484ff0ca24a9c28d86770b1a466449f84d9060e058c5588ab50b2a12f42d78aa71552102c150451b8052032c27f88e51286249418044ff920e365a180c30109b326d425c89ba86030c1c55784b91569058e56a8ad90b2a3aac0b182bb1e0649644948e468197031c027856d0ad605040148d471d12032c33b87051e524234164833b068638cc19581bb10d1032e7449199019619c418086bd127d0c06744919910223c9c26b827b04ee375c76f8093045f0a2495f40cba33223944a185b6818f013c01480c701962a4c4d4918f08fe08bc54840cb89b2032c4d682f113560d3c18040cb920e0c1c1a780cb134113662b6854d11ca250c26c89ad05e226ac4928ce7238602ba26cc907060e08bc4d04301819602ba063c029018e09be54984851351031e2b6854d0052031c8f38485135a0d944d884b7080a26ba06cc9b7135a38f44dd40c7818e19c4312804f0aca15b42b5854d005226d44488ad5155e07e496a878b0eee036456c8633015e04b416682a31fb62a746298aa5069a146a06cc1f90b2a1abc36285e0818f1b5c4a1804f0aca15b42b5854d0052031c41a89b5136e26b406c89bb1c621362063c6d71286013c2b2856d0ad6153401480c7152621f454a8a8d08fe3ddc548878d0c9e1fcc26c8e1d152d031e01480c70e0a38c434140c7809e15b401484850a9a2abc56a8ad903f24b542ca87890bc21fec362863109fd013e49780291506269c0fd856d150a15942b581410a9a031c6b68e89009e19c453e9199150a21e40cf882509b1067e54184b91511013e53c8f2914fa0b2428e86ff106e1c840278714818f309c014c029018e1a1488f8c111a8a0bfc81c92eb0ca2249484a93130601031e014819f018e09bc17fcd2b05fe275c17c89d485ff0c4417f8b3084df19440148141033e031c38e821b0aca15b42b59199054217c4311894311ca249438e8d2f2129031e2b2856d0ad605048cc8f691d12086c137931f208a483402f828d050a3b7c13b82751e4e375c6f6893d22ba031c2d385aa84df086c0a086510bda17c433b919909b2135c49f8810833f190c62486430aca15b42b58141005246647b4821b04664c7c822920d04de0a34145801509963ca474491990542067c2d58705092e42344df8aef15c62b8457481fb20ea4b520cfcafd16461c040cf4643805224bc321471d981a2082351c61910cd190e2b681411ed217b432892a70aca15ac8cc85f10c47135c26c86a3067517b64728943124a4254180cd2f0541067e57689cd15fa2c641648194805300a41808685223e35142f68f8f072a067c44a45ed86021a1488f8d4500524bac81c8651124a4254989828b0542381444a430b90ce0a6a180c5650ad6))))) (q (q (q (ReplayFast.packedGroup 6 0xa6620b85a3052a01a4014818705320d940238fb709d64c8a1b2c365096b28a497f84bf16c50d96532923715722afc23e8aba8533105c2d18059005201a40c3903102aa0a641ca846f05d3011c7cb429988d2126c25942958052061c0dd81e788464daa08ac15518ea4c9c12340599f5600a402c929900ee4c7c0f385ff0ad60a5c84a80d90db6250c43381150c66320a136c1011f55087655d84771571079e7d58029033e01dc0ec818700b24a64120821d0aca15ac84a828903ce21bc135826711c60cea0f3c0590aca15ac84a8289043a062a0ecc1d903ce062208dc21d007e024c13688470add0166014818700b215340cf80690bfe0a549ac9095054201dc823815302aa4c7c08d82930a7a04045dc8a83150e29f453d8a8104020bf47d0411b805217fc150904702aa054c10480772332061c2a6819f00d216a4208838d0832046c2d181d5118a2af45b18abb154e0d9455b419f83ae428a069d0311f0a080c0c486211b324832034c029030e01a406986852136351406f82a1253201dc40c84192131037e342883f082e426425a40d381be466401481872062034c03b9047189e054c27585611031034e0148187054217ec84e909501be067c11f806909be0a841468285233200a414c80d30c02048c1c38b248247054c10d8187096a048c32d8759091e375429a914323210a667c2936a833f0a8406f80690052061c7c78395008e105c0cf820303123edc275920c833f0a8403480df1f1e105c1ca8029030e067c275909e833f01a406f8029030e3e3c1ca80471fae091a06fc029030e1634034d1990052061c818805900d2157c2a080de832b30dc6268ae283170ce41a1826918d50456351894280d301a401485412062466406fcc4f1f5501a60149095022a054406f838900d104561c68029030e016414b82e9031615b4150909501ae15ac2a69031083214fc6b08115020210440ca8af30532168c0cf80d9111e250c319903706750a666d6824904aa0a646944195982e10443b783d3161a2c1457b8365161504560c380590ada42542b582a101ae0a5c2b284190a7e411c174815f032a132c06c86d30229132e0c390950542035c1049047022a1c141a1833b026a0cc208ac14f02aa04540c342e9a12a061c0a990db20ee411c0c486e10caa0a840eb8569052623fc134925c83170e34014818b02aa17fc58e818700b20a8408d815f0ed2065208dc419023506560808d6101ce305c0ca876f0a2e09ec72e92411a91062e01490471f55045698f8059052e46646b08115108a0ba414484cb126a062c6c28d4a84d709ac149458da13a35122b0c04708323eda2afc71d1ed114fe90b92a50525146e05680ab12a1144611c8bcf0ec202ac74844d98baa136226fcc1106032ab412b830089b3038c14944b592320e52069c0d314e9129e29784171f6d1286149909488ab01bc4c1440b872a103c1c2435987b6030a120c2850481093e24787490cb9062e127818b08aa39a2174c24904aa09ec69442d59b6e229c73d426f8a22145c795419fa12a17341504169940e165450541399c6e387c13c8d9482270f9c8fe40ff837600fc25a813901eb03d407f811281b30a8406c909482c701bc0fb873881b303dc14940af82020a82027cf2b1ae209647464029805202bc0278c5901b2058c2ff8d4e82c7013c0578a83082e12dc53f40d980524a54027c02902c6067c0278acb1a9d013e0b1804f015e00a44dc89b50df6108c4a381ff082e103c26f89af01b226c20b1c0291596013c0578029082e103c0b18483005202bc211804f082e103c0b181690bfe277c4a68a05141a02ac067826f0456447c4858ddc84df108c4a68a050156088c745866721be27da0b4c947136a4e2c4d880ab222a1cd43c68f771359058e2118a1d129e282450780ab222a1cd43c68f7713f5013e0148acb009d036605588c6809f013c0cf80af084617640b48f25082e103c2fd8f2704f609dc6eb8edf0b4623ac78e83951e260f249a38b871d7d013e0148acb090e02bc0148b4b009e088c06c902d1f3a08ac116800b09da14b420b840f077648dc0b140d9815e108c01480d8833f17fc05740d99a92121483240af805202bc62c80d904424a540b440d9805202bc62c80d9134e27444e78557033e040c1378f2481b300a40578c5901b20b544938c1115090b5606c8029015e31640cf8d6d02d23c946088c9d150e29e454187531f6a0b548ce8f1b070e3c4c25b918285ab07ec37c92b881b300a40578c5901b20b540cfc029015e4a520cacd61071a040460b83d30edd03662a68a8714f22a0c0fd848902064df4839853f1d7e3c6c2cd8fa10ac102be01480af01b22d2c0ca89e105d22b2c84e8141223e40b40cf42e980522b2c174430184aa361a174c02901b22d2c057819513c2155c4ef82e909063c92174c0af00520b5401480d9032a277c2418b4a832b00a406c8b4b015e20cc0ca8b550912040c116826f182106560578029106603645a58557032a08840a0909d1c9605a20cac02901b22d2c0578557106606547928d451ade18242448e3f00de05944bb8e350f4a0e549a3810117c5065605780291066065416ac10304df41cc7b44195805203642438b4a81b302bc01480d9032a20cc1868a20832b036405782230052473c0b440d980522b2c0578223005205a406c8195205a) (q (ReplayFast.packedGroup 6 0x100a025c04b0051034e34293970c7d012e025838d020a03dc025820901a6060c81a8153212a09fc007831d06720d0c1278d19103e1c141b785a910ce20ac47b82691281012e082804a89f71c2495a424f8686093c40f85a88097106427d8421020203dc10486a3212a09fc00781410306012c0a98899063a19ec419903522fa2ff441544fb8832108427d80f704121a8e0ba81ed0672069c2db44fb8412104441c839508321084211917d0306437481a86a32112053c0a884f709f6150c48781010096009406c809f093616da41cd09d045a13ac35140a182ea02822cecc630b3920de04383a4906b20d425d84b9149920d659384c7148d20ce1338338860b0c141798af083d313ac0f44827914a22a4442889a8143012c0504825851a246a410d2c714b520669af88191e9614547a448198a1a143c7a646cf84923b322d8c6d90d9e16c2127d095049e20aa40bc27504ee224a28ec51d0e292046289850f0a1a3aca3fdcba319762e4a3a1cef10e862b4a3fac52b242d1d0e5cf8ef08873398473383cd1b450ac641382b0876f209c1db81f712fd0cc61438330873b0e7493c8438876f209c15889f6869f0d3c6ae83b9076e0b7c135473d89ea08fc8b782730e791bb66a083d31a4916766bd8d75079a34c20abcc7502ad125e2ce8db6856307fc15840bf852e00943a180be85670acc24b459b818a00fc2cd45098dda1422199cb0b160a25a41998b0e8fd71aa416d87e88f13111c7884783899a13442698bac8ef3130425f89888ee3255c4aa84bd12b51b8e43f88750dc5049609281d303091dbe21e8e0e8cbb19745a547618526232c4284749896e12ac2618bc68e8721ec09241678d9e1d0a010c02102cd19b618a866c8e1b1c343d8426b81b609aa2c2c3d924290a462c28290877f02741df432d865a1faa3a2c35d06f11d0e36d8c4a8e730bbc489471d89b20a72117c22f091d1c4e51e8a47149220dc4a946e5815229fa36bc4251f760a6a351d035072a45f449b429185224a32333c28f0539190692e864102a61b9a0c7c07b031d14fe368853e8cbb293c18a899a8caf120c23c8b988cab47140de4653870e31d231cc297070e18e4212412182420092159c34d056508f611e831c85333f943298933027d03d694e80f50531190e47e863c8b6f08dc2db46398806038606e80e08c630a340e4c1c90639188e77f83c71ba118860fb91368c1314e437845cd8b9a12dc2518b728be317c426384c5158117c651b84c3145917b67e68c728b5b16b45a384a31691178623887590639173691c8b748b6f2fe425584c514e516be0ce849a895b12b45c645ad896e12ac5a945a98c820adc0a781828b4f355475882531cd116763308db28a7f1b6437086e50cad14263a48508832b065429f459b836a2362205c40b0b3916369ce8aba8ad725ac0548a468ad3260c0538a668acb29b42b0d3a71749157e84a85f3052514f629e8b4b167e0bf4599453f94fa2a1c1848a788a7b22ec178830916d102f604b87f4816f02f405b88468a371ab489744ff9f463fb217dd2e105f5132e00a80e513d112d65819025164d12ce28d8a2d014e257a246c3e7018911ae4808e2f08b638e2205cfe306d907660ec83d1079e376a1b2c40f0b450cfe34f833886671bec934421386660f3c10943339e2e0f0c79042ff9bbe3c5a17bc2f113d50b9e964848509062822153c09501850a668f4929c852b40e433a819e84270f2478741d99e2e0f546e941d585ce067e17f84ff231d062e1538b4a81bf3c4c8c18e88818f17ec057407786620cea014c48d005101a69738dd880b311ac487402980b201a401490390d0a1af4642868523f64cd446b8cd8805300a40ec80c700ee411c0a9806903161ad435d8155084601640c384190426498406f418b80d2031c08dc42300e1031e06382a081bf1d140c540d3808e194a063c5fb00d3037c150802903b201a402c80df018e3e140cf903111ce061c84e81bb03aa40e434280d325d604d4101909501b21dc419888ef04d6046c19d41d583aa1da453292fc82374e5c31a864d18d5031e02c811b25d61a14014819f052a411c84a877106720d0c3828635018d0a5606f82a08237037c03480290542411c0a9815502362a0c5438a8514fa29ec54082fd08fa408208dc02901be0a848238155030e4274034811b02022ee208dd09504fe003c01480df0542411c0aa8153030e4274034811b03aa0cfa127c3310671062e1278394831324c4247411b833e061c08d809304122582091c339068609a443f40df881e048c0c4805925d600a40cf818701be12820c4c12300b24894327864d0052061c342818b040606240a882948317048c02c92250c9a4bac3428297212a475c0c54295882e42642054123852a108c01481d9033e01a40c3903102463e1447381d5213a0a647328a83150e257453d8a8114f207fc17b862f064d0a660148187213a01a40cf81d92062239c0ea8f85052a016412090950ed209fc5328d6d1e4a3a2475f8f270a1a00ac29c80510de1048e0148187213a425414c80690c02105c19984170b9600a40cf8293052a01640ec80691cca29d425a823f02460e1c63a81d4867f1da453242998052061c84e84170c02425414280690052492483b829906672a0c51284bf14fd0a6620b85cb005207640348299091e0ccc19f869d0965) (ReplayFast.packedGroup 6 0x39fc65582c3076a38b2233c74b1e150ed63f680fb225218a20e8cef70a9a3c14342927a81d308e473f803101d103ae11c8e7f007200ec6e88e2d05861fba074c2391cfe144c63c83d50eca1e6c1b687d0810732743a98fb504b200ac289821106ba14dc02992230eea1c9c908919d01d603a437c85bf0c8a12040a380830fee1f6c80d857307aa1f5434683b481071f0c0e8808308cd0b1e2898259058e32723e8c38f1df51c9e289825900a61c42340c5b5078231f41f18efa87c3194434040b1816208e473f83e11e161f243b2879b190e1f4a058d193047239fc1f08f0b0056039c11c8e7f04f615ec05887271f6242543e4c27f050a1f222bdc087010a3bfc4248ed887c3150411c8e7f195617dc06885210fa2202412a8ef70af60f8420c8cf487c3086c14d828d07c1202611c8e7f23061f4e1c68efa8fa308e473f8275067a3b623e4cc791db108e6868823902823c2211ccf0b045637441ea8fff1ad214348168efb212a1f4413f87951f623e6463c82391db21a8c75b47b591ba32823b7c3c1078a3f9c04a8efe8e970414484472987ea0e52387c3230e1d1c4e028824b0e211c3e5658a1102051bd614b800d002a47fc44644f589ea13b489088c8813730c404d46d5a6420f3c1e48e3a8ccb13442678b968137026c0de45e7852e0c2a2f2c03123721c82148d1490522123a24fc47308de1b4436c849f0dd5175601d818480b301640f645c5a70219a43328eb08b532bf45ba80ad14b5110602583231b560c6a038c9090bf601c4484804b0a52148435d84410b3236ac191459980960c6a220c90907e30414014419383be066c2d4414b82e61b52066c0cd08ae1dba066ce9308823832064c7e122ee4512036c06d148e033406489990bb2052602582a080db13742cc848308ee292c52188350c9e01b442d87050702484c24740c98192291c2428a3d186a2892077c1f90902191418a91f48193107c524842112a6103452080cf147a1c0406440cd883e2922064c6cd144901b636986e110b601b40648a490b8a171c0668a4b0c6e21fc0a540cd80da064c02580c91492107c52380cd1481032603686d301921d9c52340c98bb2032403681931482012c066c953019e07fc066814901dd052e3b3883480db2664036814b0842254a0a5c99900da1034520814b07e229240b18a2487e74c043c787370f0a423c07743f19332107c036414b933201b420f80c99492052c06441938dc244b40c940c99492292c36986e110b60fcc02589530d0e19fc1778a3d0e0207f43df878f0f1a1cdc3c287f307e2291c3898477094620d45218a45103e18d489d90810672219c06485e887e3012c4a985bb081a10545208a3f019e0fc442b901a87e72924525885b133201b4210926d12a6103452080cf0baa29341f98415147d175640f863506150fce2dd86f30b2617943fb8737222e28920a5c14b133201b41f9840d14810fce4cc8a2500da10844a9806f0a9a4c5c51e414b8a9a012c4a9814b081a29041c9802905de490c51e414b8096254c2a685bb0dc2291c0ff90e908ee290c1c4913a80db291c0a5806d1495052e5238489029629242e488931481052e24483f312a64c3c3e6814b0e6a052488a43f383f6108c0368a4914962894244834b082229021a5c6ff216232ea0c9ca4307da17242ea840d148e29240c9864508fa052c4a9804b133245ec3e58a250ffe155c18b866e8327292c7ec8953009601b44cc414b832607dc52085d51472172452486f9029645ea0c9ca41081a291c4cc8a410baa28e42e48a490df21b840ff912d148611f4941814b9ffa28920a4c48303fe033480a80cf0df616ec94187b50f921ecc1f9837300a6052443e899882934a0c3e587c1010e009c370885d10b244ec5218645096e02cc0a58726819b033c2dd86e10e621cd43d987cd07e64a0c8bd837308fa266489d8a4280db121426e806d1492108c2e4889712a6290452686f5112101b6242865f00da254c20c84b7147d01b60fd86ff0b76217442c930f25c61f243e687d30ed61ecc39a87f30bce143444c80cd1472175452092690f6a30ec88a806d079a021c90487290165033628681fb099a0d2c06688092052217c07880510a7215dc01380850aba1f7c7cc870f0326452c0a4874a91331f3439a806f1ffa405451c85d51481225e523848510b617242e285c71482224c525887f096e4abc51f48938846254c37d8891a4d221f60378a2490f315ec1f048699d022c5c6e9484580960e6a117d149045d20f65508aa7135e0c1c54742638aee098a0eac1d5159520e66c98d9f04ee364217bc2f713b908061008b7503f22812100c20118cd20ce5aa8307143520865ba8a05060e2d223afc75f251e3d123afc3d1079e37fa3a3c48f05b61d1a390c0311f011c4601587108d470a1488e467780960c7a2cec59d04b236b22c4c07320924822138c58904e1196652c88208a87150c0644599a5c228f21a8c7010e4105a602584230b32012c21181688653131452440b58c9e2f6203ed0b3065222da025c04b016a01f203bc077212908f684888970cee23f203ec07d0052012c84a8689036205d41a8421d843a2a2a098c23d2129042e0858130816b02d484a463f8ebe3c8a172c2e50cb2438a2d4c9a305250ed628c92ed196d012e8cc804a849f19ec0f49000809704140254209876a))) (q (q (ReplayFast.packedGroup 6 0x49ac03984870e250146129853900a200ac93e87531f3208ec3ad87231f6a01ac722823d0eea0b1c1bd9223035a1882039c2530a720144015927d0ea63e6411d87551f5a1d6c391851324d601cc9aa87130df220ba0a6ce1b06b605346d0827b04ea396471185fb0b02238472185111ff614920a6c35b1c3605340638e58829b0404289802b04a6014429c82771c4623ac7218c7d029a1e543ce879705fa38e21adce1b06b60dbc6d08101018e396413b8e2311d60f3c721436f8a2600ac05588da86b70f042ec85971cb202bc6d082751c461fd41e88e4285c30b741708e3906b30aec041434d87ea474a1a2c09506b10cbe012805d0b721ba424f42fd9f321c9445142ab8abe0a82148c2531f7a3262134c695055644aa11ecd430e4e39120a8c04b053d052e344811f8406025e14b807b00f2223203bc0770ada052203bc14b012e061c03d82030296025c0c293a90d0a40e40f2811f066e01da066c0cd05860aec712843d1c4d047e0cd811e812f066c0a881770dce08f404b8cdd03ea0cd204bc23d0406052c9d4815102ee1b9c19b819b069a015c3398679012e0cd436d834d0ce619e404b86a902ee090c123838b212a4c243b6807b0ec1025e04b8290847b0a5c11e84fd09de18644a0870b029108f60a8804b0406052c9d482b70fc20cbc1c7801b02ee1b9c0cd834d00ae052420780e50b9623dc11a41f5850e42520a8c33702964d3c0a7815121ba080c9d4819b03ea4b3411e83350db6090c12384a0847b07d4101814b27524d3c0a8834d0486091c84a82890162452447b41f580960a849368cdd03ea052c9a7814f21ba080c9d4819b0e160acc19a909500ee09a449085fb06de14d20fac14b269e08ac63841a3879a3fc404391088297052c09a813302ea1b9c3c99094829704d4099819b069a080c02582970502004c014814b03464c5432890d907321a1a0d1c34d033600a43148203026604d4140804b052e0384009814b05fa0cdc1a281a311ca07d411e41a38346320c30c861d07321a0a1a2c685207240dc0d142fd84060d340cd8133026a0a0404980970e3e00a2140c2970b4a21c208fc11f066908e65eb8bde844b012c191421b892e36c2044c57f0111076e095812d144d074636d92aa82c33ee465d41218e020d1417e8647230a1efa075d03925d63452074c285212903460f2859b11b200e486e40b18036002c1338850811714a414092a911ee1e02044c52b07ba16ca041c0891d6e08e473f8083049609340588d68810708e473f808b0eb61e6c0758efb024203ac77d82391cfe020c785851901161d6c396872302c2039c08281011ad23744074827b07aa3bf406891a1236e3b620b0c2391cfe03ac77d80831e1605840f18dd082c303ac77d8161007e1174716416181d63bec11c8e7f01063c2c045875b0f360a9c77f83c5190d03ae07583871df903ae0448eb7071a3c2429c82391cfe020c785851901161d547d6875b0e461d4c7da8f05071e35a490781da8107022c3ad872301123adc11c8e7f01d60e3c6b4802b00a2020c073807281070e3c6b481131ba2058411c8e7f195a32a41c3838d1dfa3c2404182c682270f8c2fd811322ce010c1ef91ff0bd648ac31c40eb8bf602240e88dd102020f9c08980eb22cd074677d808b0eb61e6c11c8e7f07a2321a090c3c1190d022e0e8808b1e1208e473f81211ba232dc78585210bfe10641c692171df6089476c41d1847239fc0908dd1196e24247854121811609b478440eb81d648ac38e8424811704840b08efb043637441ad8d6903a20f3c045435b820232ac1ad87b512560a821adc039047239fc6558ef7105a44a4716813717ba023c314421b8242058477d82391cfe09ec78583d103a21d2c6b441d1847239fc01b851306da1e5c7d6879d0e4a1e547cc80891d6e14e4028814d1932227477b4161847239fc0b08dd104ea09ec76c8f0b07c617ec3fa4161847239fc08088eb1db209dc1f48f0a824308e473f8831193a3bec1c78d6881d74dec246833722cd03a6029932e81a3374411c8e7f1dfe188c45c40b187263c22044c0891e1202c41c98d6881634254655821b051a0224784854101d2034478580b11ba202bc04485ff1e1103462fb852110f20342074c02901d637440448f09212a0a1476c82391cfe03a401c83b51e1609dc1c88efb0ede357a075c0891e1242541428ed904fe08e473f80bf1ad20e4477d80e91e1631e41ea91530ec903a60448f09020a17dc15040bf80d600a2058c0891e120f540584089817e00a484a82851db208e473f80e91ba2022413b808b818e3c2a044c0e9047239fc05f8d69212a0a1476c827f193a1d4c7d88fb50f8e022477e82c724461c9c90881f721f1022611c8e7f017e35a412c9095050a3b6413f8c9d0ea63ec43e38eff01d2374404a8513051632ac6568ca90a9643ec0758f0b0aee0984002808b01121c442ef80e703ee15bc71681610e9903ae04a858481d308e473f80bf1ad209642899095050a3b64146827f195632b4654857b04ea1c843a9875b0eaa3ec43cd8fad0f92098478584e70ab6176404186811dfa3e3c16f88f2817f42541428ed9051609fc655846701d602fc0748dd0817f016c10d80390fda03ec1ad817702fe1ed405f812103d903ae2339095050a3b6413f8ef701d603a46e881d1076b3bdc84a828b0472) (ReplayFast.packedGroup 6 0x16e675782511ccd0b268cc82c8865f466419745b3a3323722140d199050116c68cc88b281ff466407f4059a3320162068d19901a1022e8cc808a81d74664075422fa33208ba2d2d1990e8d166e8cc8de48b2346643214189a33206222c7d199104914268cc8508873b46641ce4299a3320a621b7d19906dd16268cc8934877b46641de4583a33227a22c0d1990b6115ee8cc893c8ae746642c14571a33235722b7d1990d49157e8cc8c5e8ab746645ae4545a332247a29dd19911ed14e68cc88e680c746640314525a332234202ed19900b911d68cc84748a43466438f451ba3321baa0aed19902b914468cc86ac8a17466430f4505a3321a5a27ed1990f7913be8cc862889cf46642fe411da332047226dd1990b49135e8cc880c80af466402b44d5a332136a265d19909ad12ce8cc84d4891f466424741eda33207b2256c38f0051102e22e840a89430b14028449fa332175c00d84ca892f0a5c24b80770c920d0a24bc2970c920cea246c07706750fce0fe85bf019e0fcc3df448193e601bc55344678a261822232d2d51eee2e820f9c1f103e627cc025897c817b466405e8b5c88bf466410188d288ab06a40958de713b1113657684bb094601b46458aea887b115455d44378a2e0f147ea87c6886b466461f440b88b60142200c07106f10fb62b48b0a86f746641bd4047808e4a021f2c5c51d5a3a22148c53905210f7e2a2884a87bb15dc17e43b7876e427472043b7845a117c94443b587ea401a1bdc2c91fcd0de62bf85fb07b216ca16ac0530b110b2608287b4850721ac40b82d5058209e445a427d8282447c33f413d8df21412040c3c1010201246d94081827e0f041c38deb0592367484c8e0304fa02041c390991c060afc6e78157022e011c84f8f9b027a10d427785ed26e21902040c3871bd614641c7808100a634da040c3871bd637f41bc8397071e427c69b84ed005608a43a98fb11f6a0ddc38c837b07da139c2d183bb1b9a0204141826086f3118c2328dfb20a213bc84f427d86ba14641108211027e163c1e085910e8609f42d190411b820fb4195853b00aa373c30383788593114c6fe427d90921d0a09fc3c9027e0f546f9413f827e0f3c79b413f8782010c0248fb7071e3a7c1c384eb0a1613bc2978f5d1afe3d3c7b28053020204fc1648165142a09f478f8ecf076e47a48dd83b4876f33dc87d805f127904fe72481bb23d204fa1dac44d1eb2413463a824687670f040b4804b0846456a1d3d1a90b350e468d4885484e309c4863405f80be0e9a06ec0dd07650ac61db84dd0561059e36f816684d7173c135423b884608ea196c6a706590dbe370840086b73ddc21b42fd8a2e102a170c917095903d68d480f4858f46a428d42a7909a22aa12dc4b300da1b944ae4245848a385c2238ea6848b111422f8e0e8477041487b804b212a0a24014831b06461944479823a847b1664014423b80e22f9a0d6c071242d05ae8cc8cf482a3080c44641158d9e3a5a089c1130e021bdc5d4411396ee1bcc5bd40bb82a20432028ce5500a237e2033c04102020d12028c38d054e0144029836e80a3395c8168e170a2602ec6d081131cb201440338e57017636840898e5900a20bbc0358e55030e1a141f18f7e80cf368403383c10fea388c13a823b1ca901461da851300a2019c08a8e45047a09d419e8e228227395c0b58e39205a044c70b416b9cae02ec6d0850d004e0e1c7228e5504b619a40b5904a82270dbc28682448177395c8ef8e170086019c080834511d6044c7268e231cb209dc64e87531f624cea033c1ad1c4602ec0338da0817717ec72c80bb1a860b8472185d910e5019e033822b1c2d019e2fd8e59035a388c2bb82e11c86145c1ad80bb1a86176413b8ed110620f041e987550bfe36847d68e5723ba019c02841ad8bf6396405d8d430bb217fc72b82fd1c2e01449a38e45035a0b1a17ec2e11c8602ec6a185ff1cae17ec72c8517005a0d6c2ec86a31c3632bc9c1827f07a6206c6d042e185fa17ec72c83911b420b84711902d1c2e09ec05d8d430bb2014416393471c890e4621182e111d6388a170c5fb1cb202ec6a185d90bfe395c1c88da107ca477c70b805104ee0b1c033ce4505c2019a1c8c5fb1cb217fc72b827907220ed68168e1687330f5c02443918176350c2ec82c706df0e1c722435b85fa02ec6a1825904a6385c70d85fb1cb202ec6a185d9205a1a8c7218e2310e608ac6d042e185fa108c06280bb0516311449e8d4305c206b41ad42e184b217641638e451f1e0b8453c435b8bf6396217ec5ff1cad0a9e1c78d42848b0bbc02881ad047b0964029802b0e223e0438a8775058e07dc3a986f9198e4cca11dc16b04aa1c420d6c27701d2388a08ad3471c46019c13f80bb1a86045472b8275010a32742fd87531f6209843e385711c9a0f640a6c0710b65045662283930bee1f9480e824509b600a205dc1ad020a02ec4848e58817704547ff8e1704f6368413b8e23012600e408280bb018504567ff8e170726395c0a682571c720e2c08a414d820a3ffc70b918303c60f041e28da100e6393208ac1051ffe385c1c98e57021a01e403d814d1caa460c1268e1b022a23b4150841f0c6e2c720d6c38f1c8505361e983c51b420d14726407380720a9a028ce1b029a014403983871c8501ce015825324fa1d547d685130a72)) (q (ReplayFast.packedGroup 6 0x1f484d8c5104da09d466b8c810bf62fda03ec041070e0e2c5ed8379193a0e6200ec387003a04dc628401d870e1d4c3d4834719920fd41c58bdb06f2134c2668259003a1054562401d870e1d4c3d48347199246dc6408275010a0de41c58bdb04b21d6c3968fb1004e007466b83d50aee098c2f691a5064a465a00ec3f5008214a42c2807d235a48b400e908b0d621adc887861708d214220b3c04109a6133c2668167198a42641eb8415080a2ebc3c185e918ea49645b68b6519360a945a741678082059c1be852304761e9c3ae825519ae10042fa8cc907b20f2a11dc277047509560b3823b02ce01042ff909b18a209ec28c872104aa092c6598c6f0a8240021bec167008233548da87a70eba0fb466b837d078e2f6a1f6c16719aa46d420083ed199110063d187ad068d0fb62fd83d907d3010429483cb8d7a46b21beccd5236a1e9c3ae850d026e3144018827b06fa1c846378257247a32ca1e3c26d0733426c628434787964cda0b3c041232a42641e083d7071a0e3c0b387a70f461d743d6933719f22f8467d826d205a315a0b3d1b504ee2fb2038c04100e22fd41a38c01232a426460a83c107ae0e1c1c68c09180a304c0b39338868f113c6074137a136010208bc611022210b2038c453181d010608b807100821144607411780824d140808117088a010208bc1371f6a47bc08b838f071a13445f28d05233a0e1c6704137822e0e3402084d1099a1f148f78d011a0a1984245815f026d086604a8093043108ee1c98bda82cf4d0c3d54117847601042288cd080e308ec0388041022e344c66b8387071a0e3c6748d1b17de46d428786611f6a1f7c9048259205a318208bc23b00820d1c08b838d08a2343a08bc37909a613446628cd507262f6c02983770f4e1d740148141022e314465a8c2a822f14540a08c5104f61c847f9824b057e42546378c97022e059c26a4379870e0e2466a434784760d1c2288040868f33441c3838f19ca2fa48da87a70eba40b462e826d84f6327211dc45b008106b62bf814c8107134c266842300fa103c20f8b930156262a038c0410106116c03840838a5601041f181ad06f2020a0d6c38d070e0f8c0d68ce508b2498461741ad871e134c26881ad236a0ddc0298bec835b0f8c3d18fb50f5a1f7c1d1826d047606b4646423b8a6e08ea136cc89035b17ec0d6423b8a1e14ac330855908b2176493092171841020e679845924c230ca038c0c709a61344600807101060e4c1c48bdb198a014c1bb87a30f5a08ec1e083d9266e332211dc5f5242e3fdc10ccc8107463322041ccd1008233543308083039f108448440839212134c2668423083210442da8783016a2eca033c6cb099e07140e786c3099a48ac9108bc3204e263a020c0411a42019c2008cfe80cf020c66d806718ca086464983a30f521e541e18c8684330104690815784762422041c083183201041f48d208107019c63284d10062020c66d838f070e0e345f98ced1a3a09648da874f0f4e1e8c3ae87ad193a02ac99b40838a3e1f8a03ec4d3099a107c2078b1080cf0104690852d099a17ec83183791832019c2068411080a16d403e922107da01046908067080a14b41bc8cff20c630641e3804919b501f636584cf038a073c36184cd173a2c7c4c785011785019e0208d210bf614b41bc90631832431426984cf099a2ebc5888067172616d4056922114dd019e26984cd1622133c5d7852d0432106403e898b033a029c537404180820e1c66d844f1a2d0106676804117e6019c7da8795071e336c0418c6d1831020e041822b18c9019e8da83468083020c63284d309a2014c1bb87a30f5a055c60c804104da019c67f4041810631940ab8c19008220ec66d415789a6134402983771f6a1e543d187ad01063194013920719fe055c1cc8cda82af145c8d7408382ae190c66d808318320f4c2258ced1ff209da225c0831832190c66d815703c609641c48d1c8107190c66d80830eb61e6c1e78c8684ef134c268933084db0f1499c4083810609b468e40838c86336c0ab8c2d193a09dc649810101262f7402882bd0896020c4368d0a8c87055c01585190cfe30641c680431a3a096432187531f0204043234643871a347426986428cff19fc1c68d1c8cff09ec0ab84d3193a1d4c321cfb524220e1c676415797e604145f98157068e1a0c1e08d570cfe306465b824d04ae31ec661923d0815055e5f98157068f0e4c68e415797e619fc60c838f19b60f4c13d81cf0d8613446ab8cb71a22093412b8c7b1986016c1a380510c860af48b880831302404c0ab437d8a6e134c268824d00aa3e045ea837c8cff19fc341c38f19b519fe33f8cff0d0300e407e83448cff134c2678575078a0e7c3d48795190d191e13b8c931f8a23ac0dd840b19b5190e2698b6f099a10345ba464180f601e443788be8c730414177802889ab26cc14684d48c5312dc2558b1e8c47080c02581330de9188685d934e844f07f4113461f883e0522066c63f209e033415d889f1c51117e14b813502e6117a2eac1550406117c2ea900c8c3b18341ca4609891e1a742b84607a52a44ec58e45fd8d66123a2f6c51921923e022efc5050c790cfe19f86be8baf11440284279907209e413d8e088b8b394c6cd827b1c21167e7d2859e84732acc8128ad6822b2f7c11c81148b7316e412482571da9) (ReplayFast.packedGroup 6 0xf041e183cf19e60d3468940058006017c00284431a01001602f801d0082117461c803f221e04648cd8f7b000a05540bd81af052e14441a2832e80cf019c02f8be880cf017c000838b19c9017e2298001089e017c0418c2a80bf113c00e80a3036a017c00d8f7b0039017e00e81b500be02e400e81b503a6017c01f804b04160a5c87080cb004a046406a87fd00cd032e02f838700be010406a861707064142051c44f00be00740518297019603740d7805d10dd037622780a300960a5c00e803f0196211c16340d5803a00fc66681dd0f5e1c5c08b8f9b192d032e00e8041011e025404884fd221e032c26984cf09a2133424d8a7117562edc27084070e1219942648bba8197010488784cf09a2133430f85af176d028e02f80a301730e1c00e803f23364a0407a8ccd192e032c0ee40a383760072033c49b2681017e000801d0082307c6624005823200fc02592d3119e06bc0da80b901aa05640f6400186e600040e283950006113c002801d0072000c00080dd1a02343c61c80fd236a08ac7da8c5d0f2a321c1e083912335001622e8003838a334406e8ccd003a114c8f78c2a80030714033800103ba1eac3d0805e8003007403383db07820004001844f19e5000e3d187ad09a6133c00184e5073d000600e806707b60f0426984cf09a209dc1bb8375000a0004271836d0f2a1ea41d0839317c1019e0f0839300ce2fbc00e8101038a335c13b87a30f5a344c00e80a319f60e8c6478f67007e115c62040a3803a0d1401f81371881019e0f0801d014601042fb83e90b0246c40d280670189069602084d3099e1334025841108422ebc50690cf034907861c981c504762f6c0e2801d04ee1e8c3d6821919a20074229810103c230aa11dc23b089e2fa211dc517238209da0f0c03f0185077600e83c107ce0f6c66b933919910736020924d00390716020852f0c1a007206ec01d008210ec06e8c1f088e30e206ec43b0886334202fd1b50476335200ec01d089e017c00e845d187101c62b58b0a80bf0d1c0388041038a017c00e836b02ce0faa038c041038a185c82880dd00e2017c26984cd1726073485981dd03c2185c82886e107f611ca0f0c1df09a613345c98041080611a435c81e0839b01c42668ba5274e01040e2861700e213342698b9320a2037402f90cf0db609540e6840284ab01040e2861720a201c426984cd06fe2e4a0e6c1e507fa4c2431d41c581ba01c402f81c5099a486c2d78560838b017c06e801d06d6010490d849907d618548fd40dd899e133403884d3175e10141a38b9c81971eec08b40718c3e105402f84d3099e10341a38b910e3604ea02fc05f0082371c0388767027501c6020805f1b8e41aa02fc05f099a037426984cf175e0d1c5c983ad122a09b403883830832262c065886f14de029c58840cb89a6037426683471726105c5d88127003a28345a78b7d039a113c1a8405f899a0374269805f16ca133c5d7834717260eac1d6891504da049c00e836b00820b3430b81190926071450680cb0c9e223c94b803b0729071689d853f0a460e540bc84da819713342698bb3008218940e286c308264aca02fc34704da31d41a3826d01ba032c93a84cd09a62e4c20b805f051a150a02fc4d3099a03742678baf068e010413680cb24ea1d642a5849309223f6c5a786c9038a0734361853b17664a7c506817b00be13f206ec34704da010426784cd07ea037412a919122c62d9a12ac26d099a0ea463a8b6081bb0fd41fc83f7068e09b4093801d06d6010426683792322124424980dd07620ea4481837d04aa193c265929700761ca21bec4cd120609b4020913b09de14fc291872884ab13345d180410c4a0714361825514090de61fa834704da049c166c0410c4a133c0e286c3099a11b4696846f0d221b640ee849d178a10cc50c426d899e1344266878317320ea45db425585ce4aca065c0411f1649641bc800b0c3209b4828865b06fa032c20a8254819701047c5925906f209b430c905123220df41a3815b20da0a8c10f81270c4a134c36184cd17262d3c20c83ab13160e6443f8b7d176a131c2e180cb0f1604d43bb8a0d060e0b321ccc4cd09a62d3c00e80410c4a1b240e28bb316fa0c2422791f486fb01047c5861924b209b48e19050868f00741e8807084db133c26884cd22ee09b41fa840d068d0de692c8f9b248e0cdc03b863a868f458c5db426d89a6133c26887591755098e0db81ec84ab0eec6e3857282cf185c40740758d6614ea00ec075003a30ac2298cd080fb067410381bc80eb007403a825518e201041c381670f06101403e41678a5e059a12ac07518e2134c26784d1040e06f40ce8387081a41ac8c08baa82cf11bc984929280fb01c436584d1099a2e643c183d5081e10445de898d0e762dfa03ac07100ea01f40d580cb89a6133420a840514dd01f603e83d7078230cc99b87ab0f4209dc041c387185d01f603e838f17a501d61c68387071e1b240e281cd0d8601247bc808317a630bc61e8c1b04ee014c12c85130a6e1e9c7da87250eba1f7c03a8c2d253e1572041c07100fa0124041845318b9020e1c380830f4e09dc2298ce481070e341c3808308a6343a041c75d0e4a0964136808319d2344c0b291d08107010404186bd019504de2298d1280fb0e3c2298be8803b01040388167070e0e2c1bc8bdb003a)))) (q (q (q (ReplayFast.packedGroup 6 0x62452a82f925aa0634411878b04a641c20c4c319115e0e4c6e2410b8d8a4b92060ca6b062e176466786c70b7e19bc5308489081a299a028ca570182295c0858a6b0c9e11c407f870b083e014453381190be629b434c848e8217295c0c4810a818328b406082ef062629ac41f80fe8183012c4aa806b02aa0304530840d202e299c53584832049014620f8a6710c6061c81a82ef14ae4094536823708a2114c241869d0a4e10bc0288a6b181614ea085c6fd009625540fe83570f1e1f3c0858a67090645b2085c41f021606261898a2c8217042c648806b009625540608159881a2982085c40d0096255453482ef0f7e1e343f98a61197628b207fca6901fb05540258955002e0dcc07e901714c103f63808c3b0b821ee2060c1fd019e208c80a84f10d821cc453587b32216005a048c41f14cd023e32b8b9b08ee2e8a03fc03b01fe03ec5ee9129011e13ba032c0671bea14ea030cb2325c22bfa021cd2d0c2e497a001c5ff0e16105c21188bd000601941ca861d00c2010c47584eb1b56030c123808f055501962fd870b00ca105c21180c5035208ac8ff88bd071e00e41bd8fe700fe3a6434280eb107e023c0af849708be476c159863f109a0a9c82780cd174e042a032c417000617bc93692eb06f601861ca852f0c3900fe37e82268007108c20b8003007e103c03091bb23d203042a3808f012212cc9894061881e105c001803f036a06bc07e931300c207940ba85b280c3108c1d34003882e108c8ff838b03ce103c03085470c6e000c121838526a24c4c385815906361d649c885e90675018620b842300ca01842bd91ba82bb17cc24741598ae60f6c1da415198d23aaa090ceab07aa36c208bc6ab0a0503d63b887791e72265206ac2c309410326049914c80bb18648e2811702a2446c0f480c900ba0a8484a841f01921af430c91c5022e054488d81e900ba037419c82af2492035431e85cb00ce196c171870f00f6214206ac619238a045c0a8911b03d2032402e802905b60574033405d820a0e5408380f7082201749bf81ec8193087c35c86bd02a213d408b8619238a1acc68391a7066e03d430c82b70036469c19580c90fc23e2c31e8531223603541ca90a107d627bc090884d0329035630c82b7002a006c3f08d0701aa06241c5846e81ab041406a921f0555054631a86b30c32087c0a884cb0ce2139c33d886723da00a20a8c63500c6045c35c8619043e05440ac86190d72045c0318151034a0adc35e8635234e006c10f806710ea0a8420b840f0659069631a86b90d66186410f8675180e0c2a0a8d1c5020a0e5419c8151020e03dc20882b701fa166c34341178c321ae435e86b30a5e045c0db82b7001a06920dbc6190c7a087c2b38674834b10647cf4195a49239920aec5f30541056642985e681eb149407a4151820e03dc2c1412180da12bc58441178d72186408b82b50d6614bc09086750c7904860908619022e0ae400682b50a5e1ae406e821f10ce174424f863d1f3e192420a820e826f26944ce83091335048630c8117057200342534117822e00342538117001a0cac29786b3043e04840338f9f03d61e7a090c6190a5e087c18541178a5e186410f81170616045c30c82b7065614bc8e286b90d66087c33a8067125a4a4c17186dd0a4e0f5c9b884f90539045e30c82b70a5e1ae4359821f10a619d427a892c81eb0a8406e936a81cb158c80440dd8c320cdc15c80dd01ca0f6c8ff40e5866e496430c865503ae4eac15c801b01ba2cd482082b500ce0b8c15540dd8c320cdc15c82b5002a006c35c86b301ba0ab416d85a5045e0aac06ac28f01aa199a06ec3370c320ae400d80dd054224ac01440dd8c32018c886833724b2186415c800d002a087c0a8918d0d72018c91586190572006c006821f09ea3e7c13989ef123a29d400e40d58b920392031c6bd0c6618d406a806281730a5c429406381ba1acc31a87052456019c031853b0cea193c3268117085203d4816803d231a002400691db1e8227bc1f58de101723e3207ac0dd0d6614ec31a80670e0a045c214864f0cea48ac07a8029071e27bc1f58de10172299400e40f581ba1acc29d863500ce1c1408b8429066e19d48d3864f24564104090882710ea03d41eb83ab0eda033422640f5a4560374359853b0e0a19d4033864f0c6a045c214812101ea04dc6458f9f001a476a09bc8950ebe007207ac0f50c52007207ace6514ea03d42d641178e0a19d40db81b1022e04cc09a8281052e21d4977808303d9045e08b864f02ba03dc93f8028824339946718a74822f002400980150502472207ec05d0a8d03d61cd8109060e11dc17b40dd8d6618cc31a9095019614ec00182a101f600a206ad095019709fc007886681730bec9b140a3863608fc06c408382ea05cc014400180020482039c0010fb1019e35c85fc80c7132c21a4041925e06540208497060a29f41788a7a80bf018c123404194f22b8c497819505f2125c570401d95ca271c5858af7090a0c1c812400588162d0a001c2970c6618d442980750d6618d4319870b052e214c247864d0bf6000c50083db084601cc0144003882e024c7f38028800300041c480028003000402f8ce48007017c0008ce5039a017c62e8067000a01ac0e6805f09be001402f8cbd0006017c00e80411cea0b0c15d8c390c4e328a020c05f003a) (ReplayFast.packedGroup 6 0x6dc594810d0542425438385cb0b1220fc4588022836f1a7415090950b9606bc01441b3a442322c0419291012a42547f383670542188c9a887070b1103fe06881b3036e130c4b282070c3e107c56e91cb156a024407f840d07e62b1a0d9c3c108420712068c3c10be213140688a3103664cb44cb8a27081a108420f8a2f12a228ac519830707e506ce0688a3120c2265c0488a2703b604ec1878323031903461e08bf0813706cc02582a1082e026c30f82431716080c0688539110241f429e831d004506ce0d9809a8487026c00181488137026c04184288137187c041809b25220b8204dc3370106080c02581bd03be090c35c86bd0d66018c34d809b212a0c742c782aa8487080c04181bd032e4a4430f8b3f00962bf455790950542088c38385cb0a3608d481682448297020c0a5423993c60c8401141b1867208e41a141359d4609646c1413387920e92041c083026604d410190950f2606c211dd1650e72008a11cd06f0c0507ce2e5885082eb1c140ba41a9835242320cfc3cd033d034602580d082ef07bc0f940a182ee028211bc50b0739087e982834e84331b4c1b7420f8b722072068c1d701a1075617781d48417093423341eb82a60b920f2c5d30e79016630d805881830634060825704a2381a060ce1304923862055c297015601ec1988334815b02a44b780ad12b102460608ad7012207942618ade83cb030456b922b098a28d2060c0c103ca2b6a060c5d90542012c26e80c1116208e20f2c417096e2afa048c415157d015e02b8a0b012212e4502409180ae0d0c0f281eb0122281a0f2c1eb140e27cc4d78421129607f43779173141104f617390248147000409d81e4812316fc20689fe811312ec000405780ae447c0a08fff00520c8c18d87051b55015e0f582a1020207ac84a89d9138e26bc111884301220434191831b0e0a04f402b80890d6a05ac2c78f6d08b6169a02bc9d9138e02441058843212a0c8c09e81eb18520c8c18d8705212a0a8406b80d9014643ec16b8057050608140d8c1b103d9082e191831b0ca21c140f58a0713e61c0441e83550f0e1dfc84a825d067a0a2411781af01621a744f88dcb1405024604881eb907a27cc20f8a05204a107c173841f140a1f7420f8a050bfe210c5e081e98c9e4cfc3858381103e18d4429848e83cf01bc41141e588aa06320f1c4c514ed073e4d2830714bd039635986b90a8a163c072417b8e0a1acc0bac6350dc5059e47d8f731c8211647a6413982ea05ec0f6402d805a32546a580271b51040e27584f70c9a034a07cc04b027608142d94057867e0d0a009c5cb0b8e172463b92c48013004c00480f901f644a402b40f38bf6073c21240df81e6037c25681031d42059c7c6410381e612b422d8bcc81e7434406f40898bf6022206fca7501be447c9b440df81e6037c5ab40f394ea118484e813881bf40b453a40bf8a0a4dba055c07900f6220a054c0a9015601b201bca3b02760632011c0bf1ada0e3c0f38f2701e63c4c08180bf1ada037c85e8e89006e041414d827f050a3b7c01181e300720d1421b8f1c83c7079c08180bf1ada037c85e810501e60a6c1428edf04fe3c9c7898e890a3e00dc6eb81e911f103ce2fd80bf1ada037c02d85ff0c0203ac07980390846103c20f841703c503ce06f80bf1ada016c08190bd0bfe18040758f27084617647898e89006e103c20f841703c603cc1a280231b723c741e282fc83c7040c05f8d6d217a29940f4833281bf07ac74480bf1ada0e4c409820b1e4e0e3c78981e31bae079406f420b817e35b41c781e683d702fc6b68103217907a605f8d6d071e4a820f3cf131f1a116c0b38f2883cb04040118c2308ba063206fcf131e4e0f3c06f41e1872600a20eec1b104c5074e13c88391c2a09d471041cd85ba03620e2c58d036f12dc2618ad881130f8c1c38089039e1b5c25688e10afa0f8c2da85eb036b012c0d7cd1f064506a61628358834b024c155419f8a3209ec2f2418d831a0e3c717844f1c6506567f684f318f1063605f8d3e831309fc84a4159891a0d0a09ec67300ce18cc31a8866805b00cc01680371a4d03fe4fe89bb062a2ad207ecacb01820a5c07e84750ca2067a07ec2ef1596018c1f0819e81830bbc048c3f10541014687590d28003000452b809114ce01448124091883e0302000c0c10002298c07e847d012103060008a6301fa11e4534805101fa000453186450cbe28b4667866f100e1e4452b80510f7e107407f895480a303f4516830d14a1000607e800114ce295c028903b133d000620f8a57018201444a280fd0dfa267c18a83570f1a1fcc3c7878512aa103453080cf08c621844328a6902b216fc80d90cd248630ec11385750a9e154c1b9919d010e31d43d187a114aa1eb43eb86930001030607e842314d2012c4cf865f03121084533917b0f961ffc51680c102790626025899f01fa1fdc3e7917b0842299a07fc04b133d03f652b818901fa267c07f9025062228b20c4c0ff25d203f6535818914d203fc52b80fd110a298a0c4c189081e29820c4c42312aa033c07f8a570e0629ac51686cd133e0144531818908ee40920c4c2ef05f24c4c3288a5481ff299c20f8a6b14ce03fc4cf8a57145a0c44210895500de10340acc95514d21c044118a6081ff295c0ac841f01fe298c5348701009625540fe8a2d0b7e)) (q (ReplayFast.packedGroup 6 0x106400f800b87e21664112800b00a6108c1e08421096e2f2c04081050ca2425402c808b05ba1fe433e833b016a074406c40b584ce08ba045c0f70b55014e07b804b06360b642d5400ba23e001c04084230782108425b8bcb076e427408081050016363c23086ec80173e74005822d09da001c21183c1084212dc5e580810282447c40c822500960c6c16883b7213a040432f808b00a63dd41488ed68117012c18d80f705ba16aa029c3c10102001c20883bb08c22412027c007020207ac82080de80932e848128b76808f001c47840438832015a00fc12701ee10840ee8143003d001e20c80068057114c2eb40279b6a09647004007a05a001c045802b00860e1c040838d0842012c5a68105009619dc4f1804f01ad001e021838d00961a14068838d0102010c015808b00921a1481682ef070e104421081050096108c05a87f9212a0cf413f80d51426108402580071806435421085bf008e12f458a4007820a040420484950e860964029835d0aaa154491f90d51b6a39e43c385bf0b7a009c10a80850efe48443a287a706e2001c134826481ab108442240b58842012c02c8d0c8093010c1c680490d0a49b466e89250b3101260248120811703540b4838d008602d401584210846022c0e741698092035606a81218842012c508802a81ab03540158043071a108402584230d0a49b466e8a130b2606d450b8a1e81ab00ac210804b1bc2012c02b802b00860e342108423009202d404540d18ca60c6a045c48517950186110827b081203a497b4049820a194c33b8028808f16fc588402b871a0414024802b0cbe011c11284de808f0e3402180490056197c023822507c9011e0408043071a04141c3802b00c2039c0238d871ee23d4c029851d04f604046fe404780860414015865f008e362c331808a808f0e340408387008600ac030865f0842012c073804707fe040451183d51bd1011e1c68081070e010c01580610cbe012c11280230352198c18780d51eae1c9c0b48207008d018632f8225047500ae0248043070e02041c6810501ce01847b78d891eaa3aac55588110eea00ac11182d480c30e34040804908420414211810100c23994074834902ce165c545406181a2010c1c6804900c210846538423084200dc66e926d0046012c2c981af09690346021838d00920184045c2250045018608282ef0602022a021c0d10a5e1044021806300ba1ae4211863d0b22184c282863107e1010e06880490202426404084210096091c02180010d7210ac7cf800b09762c2c0e985c5045e378432782e680870924025842101a201240809099070e1044040838d020a039c02e86b300c20fc40ed86731f3e225400580430ade06da030c23907aa04840308d35244637a2124c0d10092040484c8387082202041c6810501ce01741248e6504720f541e485a31be1091e2108411009624e402b824701a2012484c838701020e34082842301ce0924970805d138a27e42cb82388493108420880d10d660fc40ed8f9f001615bc0db85b6848f012c21189cd13ee286c4448a0c83b70e1c210804b03b5090e327804281a3108406881070202426421081bd033a1d2430242399bee2aaa10ccdc50ca2078c8ba42178b3a083609f8f62835b1d7c0d688a0803f012c2118057040205bc39f878b08ca2dd400f8b76840f020c07e41118222085a07dc0fb1845073e02583b300ad05366dd8ec307a63ae2079c1d9121202040ec40e3820a07641e080f307820764681857f081e053205ec29701c602f426c41378cba04dc18781ce83f31a7489a41efa57604ac0968a5283d7040491b41e3872600a40f0c5ff049d076e9338a1083af008c1c6844f1ad5070614b825f0995055e0ab80de8303020c0c041b78bd2433c19c41b38f4a020c17441a781061a220bdc08326a1017e145888100bd032607d80c882d7020c0e041678542106402c8abc828f020c9a7412381022422058c02900f60784014849717a201e4091829725d61a14428801b0c8202c41504123a14a03aa058c07900f6125c2b693130b9603ac32680b1028e075c0918292828f211c2ad818503be0a1c7c5882a816309ac058817b0681003e13f800f017a0a4a08dc1eb231503fe07f8fff1d6503fe07f83931ee903fe07f8f2f0a9a095c06b40ff871e04340be816681af08ec045c685012102061f8811b0116020435d844081171af4211808a81030fc4211841902d501860408e00806f018458684c515fe05246788149139e00dc58d814701ae2cac37b8cdf07be04b457740d780da0184586922b096e2c8a030c037163605244e78415164611fc57f8ceb204900de01b8149139d00de01b8b23090a018201bc03724562cac2618415161900de1a18aef00da00dc25d8b22806f1c2403681ef02be035c57a82f5006e2bfc18f833906a612bc327869f0f1e2c842478785034e42cc1fb85bb09f60e5c58990b912d9035e0ad865b0e1201b40f78aff06720c1c1a9869f095e1e3c2478b210f0a16ec0d390b322ee0e5c06b896d01fe101c85c8b1281ff0ca458640d7841a106c26b821881a329b40f1856480b3034407f922b096e12ac5578acf0d3a067464581b30846012c1028ad5136a2a0c84a859703f2035c0f68059036e1c1424781c58b764b920dbc9b5155e0244458866d1592056c11c41b3991648ac1e081b301fa) (ReplayFast.packedGroup 6 0x4fc7b74053852e063a003c00700a502c600380b0836f0a5c0f440ad800e02b20dac0071f8906560038194835f001c21e40dd800e0372038c00700e106b6003825a8353001c15540a1852e02820d2c00705610686003823681eb001c07a419d852e0682070c29701c1061600382988303001c2b440b7852e02da0bac29717fd05ce0038b2882df0a5c2ad416b800e071a008c297002105a614b81c282b70a5c350414d852e21da0a1c29710e9050614b884e827b001c4b94137800e25da012c297004904b6003895c824f001c4af4121800e259a08cc00712f504260038970820f001c4c94105800e2632080c007132103f6003898281f3001c4c340f7800e258a075c00712f1039e003894c81c7001c4ab40d9800e261206bc00712fd0356003842481a3001c4be40c5800e25a2061c0071329028e003898e812f046401d816b2335025600382a080971c1c20784170c11012620b8423018a108c20b80490096022e00181bb0c420c8a025c2c919dd012620b842300520064062402782a600640c0401b804e34e200cc01b012e022c03c829700f621ec02580190406020c2fd89110c82061444093771f1e13ac2a490bd071e090402480950425006e0458423052e190400d804b0106244403d8019071e103c0d283c10bf648dc2d181f32129006600c804b80961da404bc08b00f20a5c03d887b0106244400185208097022c10180832245006620b84ad0116020c0c6841f08460a5c04b80390186024c00c80230146115c02540a396162c1c23e8003161d025e04582030106025a045c4170103108c6508cef01020e3c0718023083e0b9c30083930046107c3d88de0810317fc2f9860100cf0a545654053974a45b44c4404f83fe446480a4019810601e400c404b8bf63c5c5ab822b1bbd0126011841f0bf629d4303404788d6476c31f404589fe31e2007c03b012248ec08292eb17a203ac0bc817301620a1c007404381064a4200fc1fd1052430480a401992221752005c29f000f012c20c86390086001c11280a3083218e40218421003e108c00c804b0402001c1ad87870efe2a6c112800b066e04045b580df04ba41046e58578803f18e4210801900961064021813d000f012c20c86390086015c00c8007090a4092003c00b0e0a012c20c86390086015c00f80190102001c210842316922e84585841d0f0e1dfc614920b067e0cdc345869d040a2dac0df8b9d020203dc59691411b962d8412e80d701be0a4c11a82dd03b9010e04080070202011c210804b096e01140f78049000e02040058419020e03dc0808705066e013c2cc8651008607b40cc819d077a27ba021c04b084212dc021804503de04046384045800e02040218101008a45fa024c04b0842001c04084b7008604040228aed139a04b48bf40458086007c0038df88087020400f800b009604ec07b81dd0376001c2118c2903b227bc19b9041039a166200fc08b096e007c045804b00160114031813b08320204003842103de010c02e86730672019c36a804905a5007e045804b0842002c022806312720064068810900a6007c3288597038a019a068c4b70117002c0228063083210840258001011612ec410408b8832002c02280630002108402580a30976017433984af173a1acc19c8067036e012697c86a8808b106400c84210096108c0228411011608041ad878d0fe6012406890250ff62aea068c08b0842012c20c82e68093011420c84210096108c49180488117011404080070202011e11281d8808b106400c800b0842012c07e89ed01a24492021c13b03de063200cc4190016010c07b8101003210842118afd0102001c5ba804701f2011419b89ef2082378c22781ac808f108c2108b8916ea165c080804b167e27dc0968081000e011c72040438842006459f804b13ee04b42118b8915fa020409d841916ea16a42cb81011b3d00660258019096e010a023c3d11b3d0066040804b084600645a08ae3008e293c09d8bbf020210648d58b36808f03dc31c8205084600645a086ff03f6121425887cb0e7e128c25b8b3d166e067444581ed024e011a00cc0810032002c045806301ee18e410280d503f6001c905869d01ae121492287cb0e7e08d409381dd008f050c0b74019890a022c005870501020cfc3198635008e194403380cb0b76017419c80d5003207ec21090ed0976000432c81f904e21aa206ac42301aa128c5c240d780c630a4382855e81ab002c045870501021a7406a80630d7d035621180d88117011c005842301162e3c8bd87cb0f8203545c280d701b312ec52e40d788460814645819d01ee109c0f6916902b62e0206ac08b084610642528b768117108402591e5083207ec00c800b0842012c06a841101162de45b7834b1445022e02583230115035607e891d01a312fc09b408ba48a1f343f98081000e041407385970fe235c478b85e3179e04040f5814d1092037a023c1050479006621180370dfe011c57882f5028a121400c4047a12a1214211803703f6022c328800b0e0a0204208841915f22bdc2df90e90a9a0344304804681a3226c36d85cf02ea2f62045c423006e07ec580848908222be41a58a7c801718e4005405395da0c1c4e6401f8842012c211883280170d0c02584210016106410080570846007c2428b7517422f2c20892e50b7e2e4a00fc101119a))) (q (q (ReplayFast.packedGroup 6 0x2400c80370bb61774012857506be3a049b0821119623ec43ea90330c1e182c15480730e6203b4090402381f606342298022807312b4014806f02463c5c787857506be3bcc0048e8126c23c541088cb100623e0c04380391db601c43a9875b0eae1ea43968fe1240e011c059810f1fe21684067868f03e203c42ee85db22661cc403985370c161f52038ce81196e03a408a4039895a01bc7408ef30052048c78b800926c23c5401c8cb71fe6045415e805b031a49dc04b811b004a3c4413f86110ea100e63a987571f623f840ca40258a6e002e1c58f0c801300240638156801321a417f803901f6024c064818d003206e4004800b004a0a1c08e878880df3ffc01440519d7a3a141268f1e805f0f540174047879a20da017c1ab005e499200bcd7d1a6a0f346c4400f80421a12006c00d081a003c5b8801716f219140238ca5154e003420f8b770aae044c23c866b10061fcc65d8b6e808f011c02b90610019011e03880d1008e2dbc0678aa700de07dc0078b71222e11ec028407182be0034177872b04322472023c40d0019003e007800d01a2103463a8b6f06e6005c5bc841f16ee2a9c0b08c3a802f01c40069173001a137404d8aa700ae2de400b841f16ed005e00680d102c6011a007c00f002e003402b80dd0e56121c5bc864f00ea1c348ba839301dd01d6006801700ae10345b7848716f22d6c0a280d103ee1cac06e8aa7021a107c5bb9015226601d439983730a9a1cfc1ca830302da13a41219099025601f4000401796b60034068801700ae037439581f7028a05c43a08735202a011e2068b6e802f2a9c5ad800d008e0bcc011932d0639003e30f800d801a327c0238b7516f21bec04580a3081e2dbc06881ff270a18bc934832700d62dc40bd8088801b2a9c0518b750e1615b400b8233001e029c5b88477069240b413e909d223e3e74325800d19f9003e04580a3081e2dbc0688b7503fe003a00bc08b0146103c5b780d116ea07fc054800f80d60e2c80a80170e6a2dc43e6800e8153022c24b8b5b16ea00a417780a716e245ac3be87cf001f11dc00740a78116028c07b815881470524045c0dd00ae03445ba81ff01162dbc80a87350f9a45ec5bc8485001f03445ba81ff248a12e45bb8b7b001e03ac34e85cc81172dd40688057081e2ddc06e81ff0116491405187cb03961cfc41e81708117121402b407581a22ddc553815f02c601d45bc811300c70084031407580ae01d406880dd1b4a2dda03ac36301b2079c0b340638246018a038c12306860084031d20b029a3462023c095008e103c59c4047882e2cdc20f8b3f008e12f45a24047808e15b40108d1901d5011e02389d7027a018c0378a8c80c7107c59f804713ae2d2c8bd87cd0e6a04f40fb9014808f107c59f8047149e105c25f8b36808f052c0238095082e022c00c40478106080c0c38183016e022a01ec0a9030201c2010c095001f18cc31a80b90382003c68c853b0051003e0078101001e18cc31a80b9019602ea007c1e300ea18cc31a80630cbe034c62d81030ca2017401e90570042103c1c78047014e3f9404b8179007606147c680d5001d029e20f803d082e029c08a845d0181029e02c821c808f04ec0b981d5008d008631a863318b6034c328810320ae40e4082803d02460174031865f01fe008409d838f1f1a2134066904f01aa1d7c73a80a6804301ec319863501a6040c81c8105024601740a180bd015e0ebc8348053004203e206ac115089e2e9a05ed32d0c6a18cc069903918b6040c07f81430ca2415c02e838b01aa02f4070820900a502f603c814f020e05e405e9094820f053c09240ff828610c48ed876d02e603fc1d8932d01a9041609186350286018c01c8cc1036a2522080c1e325d503fe3278cd3028503e6031833881ef15b40db40ef83c2075a075c5fb1fbd039e07f8d8e80cb19cc03240e382fa047a06ec48101a1035e0418620818718040ae40b5965e37ba053ce951aee0642051c449261d01de0568001161e029c07c400380ee039c00180a306464cfc0828137110e035a051c0a30215000e05180770005028e03b80e7026e028c07181290185028e06b8077034a0d4c3c5877b0bf60cdc08c80a301ce04dc31280dd00c602d408380ef020a3f6c07582a524a9028e2fd83370232035c09b8077034a0d4c3c3877f01ce3f7c34e80a31b96097407b933f110e041207bc0490646037a03bc5fb026e01dc024870701ae040419b82030106046402181bd014606640b28107183a1e1c3bf91552282202c08480eb0546172c01381e501ee088c0cb869b0326146c098858f01ca05041228533046905962fd806320de18da080c07701c604dc09780c381ae04dc071816b06a61e2c3bb87070bf60cfc31281bf059d01de03b8159063a030c06b86f7026e0d543c5877702b2041c31683430676066c1018153110203dc84a81f504460a2c16582ed054631fa03bc343010600640c3400380ee048c001833a80ef01dc080810b8686006401440778bb218ec06181010b2a04dc31280d706860cec03b80e7034a042c35740b58246000c19c81c30675000e08681a501ae04dc073830706a61e2c3bb8625064619cc33c80f7223e425404a8223016a000c167840902ca39920e1c063064506fe11180f6837748c41c7820c815f0e3c1f5408b815e0dec04591fc831f) (ReplayFast.packedGroup 6 0x94002802f0032085c1068023046100660048025000e00bc06b831d000a005c2ff8013009217ec018801924620164019803500560f340734035802601242ff85fb2462001c330807680674bdc69d82d70cc220145a54031870e00c4004802f063a107c0028025002e001c2ff80130bf631d4019813f1eea3abc3fc82d71e0e0afc0c54033806200240128007005e035c18e8005002e17fc00980490bf6094c12c843905ae00cc03b866100560f347594033802e001c2ff8049043636dc5a5843f058206cc6d7403180b20012017c0250092069c2fd85ff24da06c2002c41f00620024003831d000a194c047400580120c742f98601002e001c2ff85fb0a6a023c84085e10cb6142c061815b20be0012015c1351ec90096004817d0056001a00bd02d213a447c6fc8007809217ec0098007118a001c2ff85fb0026063c8168025071e005c12c8058804b01242fd8150800f107c0048025000e0c6401a8b611692003401781fd05de004c0ac80f717320d4c3c587c10ef6141c2fc92bd173a109c8738b6a805f002400682ef005d001e004800d05de107c003802fa04a03f2003c00905de0094006840f083e00cc01a8b93000e033c0aa802f007e01ac0a3803c806740945d14007801200340fe841f05de1bf48f9878f0f9e001c8b68b98800f002400681fd05de47cc3c787cf0dfa107c01991f7006e001c01c8001006a04bc5a44039883e00cc004800d05de004c9108337204a1e1c3bf8b9d16d6489c5a4403780120034177862b23ed00d60048c47001900ce01280490bf600cc01a8039006e447c2e240398012425402485fb213a399414388f5027100de01a90950b9617ec0d840358066009402485fb010617147ff80d680670024177841f194d009620f8024804f103c582402580ae0024177800d004a00340d2805700120bbc013402980ae107c0d740158686035c00a40238cc20242004c0090051006602485fb0046354a00bc0490bf6005a007c00f01fa02d45d2400f8002130407a804f1729002600480808017004c02488d4801342541c9838f00d6004c02485fb001202c4005923703762314334809104ae3ffc6d6400b881e107c0358049193e00d2004c039212a0e4c1c7801900d6004c142832b20ee002c0198b630011002e1c9800f02b1002603d840f07160e4c00c841f00d6004c004803706863e74355800a8073006419c400b8bf609bc02485d9001601a41b6893b0f32237c7f0820f00a215d42814033809217ec91b81bb118a19a404880ad04a200ca01ac0df006d00ce6df8dc3078a36f2009c40f0025009e1a9878f0e6e4094420902f01f9004e0198013006a0e3c035841f004e0124079803796160034062804f160900d601380408067004c014401586461c2c0194013a12a172c2d18013102a161c06186d100660a4c06d83b903be005401a831d05b620aa01ac5a3212a172c00988150b0e030c36880330bf614ec90581588067342419140158092010a009c0130b46425400a832306361c2c0194015802617ec01b831d002a0274807856f0361005601b831d212a168c01c864d11da192c01a8015240a20aa01cc037063a1c2c00985710c121fa419d4037a12a168c16f82d7047e00d406183bf105500d6807820300bd009e0248365006a037c013870b0be617fc84a80b100cd009e01a83650092037c565876900520d9401a802706720d0c34f836902a601ec03c82eb00a6012c0ba809905c606a201ac3650092425430085f3081e00d418e8323043e1fac0218338806b0d9484a86010be6103c018831b0067087c33a87eb0d3a0cea018c06302b100be5d184f101f9009681281ae8047349c1e68d4c8023354413d8d36801700cc5f5400980520e4c256806f0052002c0118f0f004a374c0048e811e2a01fc1c5818d1e1a00d40088eb900aa0624105401180fe016c3f680e91db642540c6827f0f6e3c64400801100ba0d0a012c023095a00a403781231e2e002474093611f0600bc0748edb004a4252017c023005212b403781231f063c5c787857500123a049b08eb9022a1c840cf812d19721d4c0f88f990f524254903827f239a44ca011c4ad005201bc0118edb212a048c78b86811ba63a040049361004a1a0407940258aee021413f82611f621f9c7f685d90129008e90e800b895a00a403781231e2e3a0477980230d02374c005803b031a0af47f987531f3200e474086811ba6048c78b8ef3001600ec0c682bd1fe61d4c7d886811ba6048c78b818918f1002e3408dd31de6048c78b80091d024d8478a80370ea61d6c7d880470016045442492871db64dd408d400b804a1cb47cc86811ba600c40c6800b005e3b6a005c8490b16002c75c40318ee61a046e9803104fe162c76d804d06c22fea026c0971e2100c601887ef1db62124820809f1d720c943788111009a05a478840478d02374c01b87531f323c540128ef302463c5c74082bd031a025c78883610c221d8c01ccedb1092162c75c8115001709fc8e6800a806f3bcc0918f171d0232dc7f98115057a016c943818d02f2046c2d8828b02dd008e2568ef3005201bc0048e8126c23c3c01c8dd300463b6c01b8071006a011a01bc08d095a00a403781231e2e002474093610ea61d5c3d480371fc201b47e3813280e308a415e804780fe063201bc4ad1e2a00a403781231e2e)) (q (ReplayFast.packedGroup 4 0x69c3c28001098212a41f780a50b3d005600b80190bfe17ec3fc80e9002e012400480130142051c00085ff0bf6005c00c804900360044062841f097600f2008c0170032001400485ff002601242fd909500221fe414280a1028e0d0c7fa80e4802342540088019002e17fc02485fb002a0964125827b0e860a146e04015802e006484a85ff009217ec00a8de3050a3db200ac049002e00b400c85ff0bf63a641b687991fc2002400985d90046028473981470029008e00490950b96001400b85ff0026176414280651706035c2ba8015822e0d0a008c049002e00b400c85ff0bf63a6400480130bb200446a58d4d1aa60db42ba879905fa3f842048503212a1aac2e581591bea0052008c049005a00342ff85fb1d32002417780130bb2008c0088d791aea34c46bd824d03463fc46ac81770fce1ea41a992070f0e03a43b58d63197e0112011c5ff009217ec204806101d21fe2008cc870f323f84008824d0f3a1cbc3ca87a91f6200342ff800905de004c02485fb0046006c3fc8d81236605dc1a9878701d21dac6b387c7197e43fa011c0130bb20f747f88d6501d2356a008c5ff002601242fd85d91b1a35fc0088ff08033002c0938009001a0bbc024840f083e2adc55d80cf0e06013c113806b034e06b2002c017000e17fc00980490bf6) (ReplayFast.packedGroup 3 0x25420b800900020c6c191870b0bfe36ac0108003212a172c05f40038012000419185ff0e16001c18d8dab00420bbc207841f0016003402b801d090a000c0148b93003e2e92000d095009200040a583428003172c00280010a5e1c1c01085de8003004c02485fb13de0044000840f00f201ec004817f02fa00140038013001e1c1c01080e500ba1acc18e81c9109a067445686e10341003e004800d05de000420f80150022103c035800e802b01240a540118002002402480e3001200040bf800506860ce4359805d01550006004800d0bfe0bbc02485d90022005401380c5083e0e540678b0b06e63ddc381878f044e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26979 : (runProg 6 (evenMask 217) (s26979,get4 s26979 0) p26979).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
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
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4695 := (m.poolC true [44, 47] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h42 h46 h84 h86 h88 h90 h94 h96 h100 h104 h106 h108
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u110 := (R u46 Z2348 46)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26979 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3861,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z768 15),Z5023,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2019,Z6063,Z2019,Z2019⟩,⟨(R u104 (R u88 Z2905 88) 104),Z7034,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z194,(R Z4204 u84 84),Z194,Z194⟩,⟨(R Z1153 u24 24),(R (R Z5202 u84 84) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2252,Z6311,Z2252,Z2252⟩,⟨Z3119,Z7228,Z3119,Z3119⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4604,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1403,(R (R Z5371 u86 86) u96 96),Z1403,Z1403⟩,⟨(R u113 Z2536 113),(R Z6655 u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3273 63),(R Z7618 u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z612,Z4870,Z612,Z612⟩,⟨(R u100 Z1799 100),(R Z5740 u96 96),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2733 113),Z6861,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3986 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z864,Z5054,Z864,Z864⟩,⟨(R u104 (R u100 Z2074 100) 104),Z6111,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u113 Z2956 113),Z7080,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z244,(R Z4280 u86 86),Z244,Z244⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z5245 u84 84),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2347,Z6428,Z2347,Z2347⟩,⟨(R u127 Z3162 127),Z7270,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4684,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5409 u86 86),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u113 Z2568 113),Z6711,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3353,Z7665,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z657 79),Z4916,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1893,Z5811,Z1893,Z1893⟩,⟨Z2778,Z6900,Z2778,Z2778⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4080 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z964 u84 84),(R Z5080 u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u42 Z2140 42),Z6163,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R (R Z3017 u90 90) u106 106),Z7135,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨Z295,(R Z4406 u90 90),Z295,Z295⟩,⟨Z1298,(R Z5284 u84 84),Z1298,Z1298⟩,⟨(R u46 Z2364 46),Z6488,(R u46 Z2364 46),(R u46 Z2364 46)⟩,⟨(R u63 Z3234 63),Z7340,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z4726,(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),(R (R Z5539 u90 90) u96 96),(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨(R u113 Z2624 113),Z6746,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3436,Z7758,Z3436,Z3436⟩⟩,⟨⟨(R u15 Z727 15),(R Z4939 u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1924,Z5859,Z1924,Z1924⟩,⟨(R u63 Z2815 63),Z6929,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4153,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1046,Z5157,Z1046,Z1046⟩,⟨(R u42 Z2156 42),Z6227,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z3085,Z7180,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z344 79),(R Z4518 u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1381,(R (R Z5327 u86 86) u90 90),Z1381,Z1381⟩,⟨(R (R Z2503 u108 108) u110 110),Z6579,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨(R u127 Z3257 127),Z7431,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z567,(R Z4779 u84 84),Z567,Z567⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5621,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2673 u36 36),Z6777,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3505,(R Z7811 u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z749 79),(R Z4976 u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1960,Z5999,Z1960,Z1960⟩,⟨(R Z2881 u24 24),(R Z6996 u108 108),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3866,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z789 79),Z5027,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u104 Z2059 104),Z6071,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u49 Z2926 49),Z7038,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4220 u84 84),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 Z1159 88),(R (R Z5207 u84 84) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2261,(R Z6331 u108 108),Z2261,Z2261⟩,⟨(R Z3123 u108 108),(R Z7233 u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z406,Z4612,Z406,Z406⟩,⟨Z1407,(R Z5385 u86 86),Z1407,Z1407⟩,⟨(R u113 Z2540 113),Z6668,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3293 127),Z7631,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z616 u108 108),Z4875,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z5747 u96 96),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u113 Z2744 113),(R Z6876 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4016,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z889,(R Z5060 u84 84),Z889,Z889⟩,⟨(R u42 Z2084 42),Z6124,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z2972,(R Z7102 u108 108),Z2972,Z2972⟩⟩,⟨⟨Z262,(R Z4298 u86 86),Z262,Z262⟩,⟨Z1242,(R (R Z5260 u84 84) u96 96),Z1242,Z1242⟩,⟨(R u46 Z2352 46),Z6445,(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨(R u127 Z3166 127),(R Z7284 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z471,Z4695,Z471,Z471⟩,⟨(R Z1471 u30 30),(R Z5415 u86 86),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2572 113),Z6715,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3373,(R Z7681 u108 108),Z3373,Z3373⟩⟩,⟨⟨Z671,(R (R Z4923 u84 84) u90 90),Z671,Z671⟩,⟨Z1899,Z5815,Z1899,Z1899⟩,⟨Z2790,Z6907,Z2790,Z2790⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4098,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z972,(R Z5085 u86 86),Z972,Z972⟩,⟨(R u42 Z2144 42),Z6172,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u63 Z3037 63),Z7149,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z299 u86 86),Z4434,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1308,(R Z5299 u84 84),Z1308,Z1308⟩,⟨(R u46 Z2368 46),Z6539,(R u46 Z2368 46),(R u46 Z2368 46)⟩,⟨(R u63 Z3242 63),Z7356,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4740 u96 96),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5555 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2635 113),Z6752,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3462,Z7766,Z3462,Z3462⟩⟩,⟨⟨(R u15 Z732 15),(R Z4944 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u46 Z1932 46),Z5869,(R u46 Z1932 46),(R u46 Z1932 46)⟩,⟨(R u127 Z2840 127),Z6937,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3758⟩⟩,⟨⟨⟨Z139,Z4160,Z139,Z139⟩,⟨Z1064,Z5162,Z1064,Z1064⟩,⟨Z2229,Z6236,Z2229,Z2229⟩,⟨Z3091,Z7187,Z3091,Z3091⟩⟩,⟨⟨Z354,(R Z4536 u96 96),Z354,Z354⟩,⟨Z1390,(R (R Z5334 u86 86) u90 90),Z1390,Z1390⟩,⟨(R u49 Z2524 49),Z6595,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3261 127),Z7459,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z583,(R Z4790 u86 86),Z583,Z583⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5648,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u100 Z2685 100),Z6817,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3528,(R Z7835 u108 108),Z3528,Z3528⟩⟩,⟨⟨(R u79 Z753 79),Z4982,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1969,(R Z6011 u108 108),Z1969,Z1969⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7004 u108 108),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3880,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5043,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z6084 u108 108),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u49 Z2932 49),(R Z7048 u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4238 u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1171,(R (R Z5229 u84 84) u90 90),Z1171,Z1171⟩,⟨Z2338,Z6344,Z2338,Z2338⟩,⟨(R u63 Z3128 63),Z7249,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4620,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1411,(R Z5393 u86 86),Z1411,Z1411⟩,⟨(R u49 Z2544 49),(R Z6680 u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3318,Z7646,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z622 15),Z4898,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u100 Z1860 100),Z5791,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2763,Z6884,Z2763,Z2763⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4040,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z5069 u84 84),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R Z2130 u106 106),Z6136,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u42 Z2984 42),Z7112,(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨Z270,Z4334,Z270,Z270⟩,⟨Z1280,(R (R Z5265 u84 84) u96 96),Z1280,Z1280⟩,⟨(R u46 Z2356 46),Z6453,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨Z3208,Z7291,Z3208,Z3208⟩⟩,⟨⟨Z480,Z4704,Z480,Z480⟩,⟨(R u94 Z1481 94),(R (R Z5510 u90 90) u96 96),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2576 113),Z6721,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3392,Z7733,Z3392,Z3392⟩⟩,⟨⟨(R u94 Z703 94),(R Z4929 u84 84),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1911,Z5832,Z1911,Z1911⟩,⟨(R Z2801 u86 86),(R Z6912 u108 108),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4108,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z979,(R Z5106 u90 90),Z979,Z979⟩,⟨(R u46 (R u42 Z2148 42) 46),Z6195,(R u46 (R u42 Z2148 42) 46),(R u46 (R u42 Z2148 42) 46)⟩,⟨(R u127 Z3051 127),Z7162,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4456,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1341,(R Z5304 u84 84),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6551 u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3249 127),Z7375,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4751 u84 84),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5573 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2654,Z6761,Z2654,Z2654⟩,⟨Z3467,Z7774,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z741 15),(R Z4950 u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u46 Z1942 46),Z5956,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u127 Z2849 127),Z6970,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3763⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4178,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1072 u86 86),Z5178,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2238 u108 108),Z6256,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3099,Z7193,Z3099,Z3099⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4544 u96 96),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1395,(R (R Z5341 u86 86) u96 96),Z1395,Z1395⟩,⟨(R u113 Z2528 113),Z6608,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3265 63),Z7486,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z590,Z4809,Z590,Z590⟩,⟨(R Z1763 u106 106),(R Z5719 u96 96),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2700,Z6827,Z2700,Z2700⟩,⟨Z3542,(R Z7847 u108 108),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z760 15),Z4993,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2001 u40 40),Z6024,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u88 Z2892 88),(R Z7011 u108 108),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3885,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z5047,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 (R u100 Z2069 100) 104),Z6099,(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨(R u113 Z2947 113),Z7065,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4252 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R Z5236 u84 84) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2342 u110 110),Z6412,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3151 127),Z7255,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4648,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1430,(R Z5404 u86 86),Z1430,Z1430⟩,⟨(R u49 Z2548 49),(R Z6688 u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3326,Z7651,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z646 79),(R Z4905 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1873,Z5803,Z1873,Z1873⟩,⟨Z2773,Z6893,Z2773,Z2773⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4058 u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z940,(R Z5073 u86 86),Z940,Z940⟩,⟨Z2135,(R Z6151 u108 108),Z2135,Z2135⟩,⟨(R Z3013 u90 90),Z7117,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z284,Z4360,Z284,Z284⟩,⟨(R Z1286 u90 90),(R Z5279 u84 84),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u46 (R u42 Z2360 42) 46),Z6472,(R u46 (R u42 Z2360 42) 46),(R u46 (R u42 Z2360 42) 46)⟩,⟨(R u94 Z3216 94),Z7333,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R Z507 u106 106),Z4714,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R (R u94 (R (R Z1547 u86 86) u90 90) 94) u96 96),(R (R Z5534 u90 90) u96 96),(R (R u94 (R (R Z1547 u86 86) u90 90) 94) u96 96),(R (R u94 (R (R Z1547 u86 86) u90 90) 94) u96 96)⟩,⟨(R u49 Z2598 49),Z6729,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3399,Z7746,Z3399,Z3399⟩⟩,⟨⟨(R u94 Z711 94),(R Z4935 u84 84),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1919,Z5855,Z1919,Z1919⟩,⟨(R Z2805 u86 86),Z6917,(R Z2805 u86 86),(R Z2805 u86 86)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4125 u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z986,(R Z5143 u96 96),Z986,Z986⟩,⟨(R u42 Z2152 42),Z6204,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u127 Z3062 127),Z7172,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4480,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1370,(R Z5309 u84 84),Z1370,Z1370⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6564,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3253 127),Z7422,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4766,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5583 u90 90),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R Z2668 u36 36),Z6769,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3493,Z7805,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z745 79),(R Z4970 u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 Z1953 104),Z5972,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2859,Z6979,Z2859,Z2859⟩,Z3769⟩⟩,⟨⟨⟨(R u100 Z176 100),(R (R Z4190 u84 84) u86 86),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1086,(R (R (R Z5194 u84 84) u86 86) u90 90),Z1086,Z1086⟩,⟨(R u42 Z2245 42),Z6288,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3110,Z7200,Z3110,Z3110⟩⟩,⟨⟨Z390,Z4592,Z390,Z390⟩,⟨Z1399,(R (R Z5365 u86 86) u96 96),Z1399,Z1399⟩,⟨(R u113 Z2532 113),Z6619,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3269 63),(R Z7592 u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z602,Z4834,Z602,Z602⟩,⟨(R Z1788 u36 36),(R Z5723 u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2719 49),Z6845,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3572⟩,⟨⟨(R u15 Z764 15),(R Z5009 u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 Z2007 104),Z6036,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u88 Z2900 88),(R Z7022 u108 108),(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3862,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z785 79),Z5024,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2029,Z6064,Z2029,Z2029⟩,⟨Z2912,Z7035,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z4210 u84 84) u96 96),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1154 u24 24),(R (R Z5204 u84 84) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u42 Z2254 42),Z6312,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R Z3120 u108 108),Z7229,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u88 Z396 88),Z4606,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1404,(R (R Z5372 u86 86) u96 96),Z1404,Z1404⟩,⟨(R u113 Z2537 113),(R Z6656 u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3274 63),(R Z7625 u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z613 u108 108),Z4872,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u100 Z1800 100),(R Z5743 u96 96),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2738 113),Z6862,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3988 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z875,Z5055,Z875,Z875⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6112,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u113 Z2958 113),Z7081,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z247,(R Z4284 u86 86),Z247,Z247⟩,⟨Z1235,(R Z5246 u84 84),Z1235,Z1235⟩,⟨(R u46 (R u42 Z2349 42) 46),(R Z6431 u108 108),(R u46 (R u42 Z2349 42) 46),(R u46 (R u42 Z2349 42) 46)⟩,⟨(R u127 Z3163 127),Z7271,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4686,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R Z5412 u86 86),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R u113 Z2569 113),Z6712,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3357,(R Z7673 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z658 79),Z4917,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1894,Z5812,Z1894,Z1894⟩,⟨Z2779,Z6901,Z2779,Z2779⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4086,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z965 u84 84),(R Z5082 u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u46 (R u42 Z2141 42) 46),Z6164,(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨Z3018,Z7136,Z3018,Z3018⟩⟩,⟨⟨(R Z296 u86 86),(R Z4408 u90 90),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1302,(R Z5287 u84 84),Z1302,Z1302⟩,⟨(R u46 (R u42 Z2365 42) 46),Z6491,(R u46 (R u42 Z2365 42) 46),(R u46 (R u42 Z2365 42) 46)⟩,⟨(R u63 Z3235 63),Z7341,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z512,Z4732,Z512,Z512⟩,⟨(R (R u94 (R (R Z1552 u86 86) u90 90) 94) u96 96),(R (R Z5540 u90 90) u96 96),(R (R u94 (R (R Z1552 u86 86) u90 90) 94) u96 96),(R (R u94 (R (R Z1552 u86 86) u90 90) 94) u96 96)⟩,⟨(R u113 Z2632 113),Z6747,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3437,(R Z7760 u108 108),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z728 15),(R Z4940 u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u46 Z1929 46),Z5863,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u63 Z2826 63),Z6930,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4154,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1048,Z5159,Z1048,Z1048⟩,⟨Z2189,Z6228,Z2189,Z2189⟩,⟨Z3086,(R Z7183 u108 108),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z346 79),(R Z4520 u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1382,(R (R (R Z5329 u86 86) u90 90) u96 96),Z1382,Z1382⟩,⟨(R u49 Z2509 49),Z6580,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3258 127),Z7432,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z579,(R Z4780 u84 84),Z579,Z579⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5623,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2678,Z6783,Z2678,Z2678⟩,⟨Z3517,Z7815,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z750 79),(R Z4977 u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 Z1962 104),Z6000,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6999,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3868,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z791 79),Z5028,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u104 Z2060 104),Z6072,(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u49 Z2927 49),Z7041,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4224 u84 84),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u88 Z1161 88),(R (R Z5222 u84 84) u90 90),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2267 u36 36),(R Z6332 u108 108),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3124,Z7235,Z3124,Z3124⟩⟩,⟨⟨(R u1 Z414 1),Z4614,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1408,(R Z5386 u86 86),Z1408,Z1408⟩,⟨Z2541,Z6671,Z2541,Z2541⟩,⟨(R u127 Z3295 127),Z7632,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z617 u108 108),Z4879,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5748 u96 96),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u113 Z2745 113),(R Z6877 u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4032,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R (R Z5062 u84 84) u96 96),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨(R u42 Z2087 42),Z6131,(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R u42 Z2977 42),Z7105,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨Z263,(R Z4300 u86 86),Z263,Z263⟩,⟨Z1254,(R (R Z5262 u84 84) u96 96),Z1254,Z1254⟩,⟨(R u46 (R u42 Z2353 42) 46),Z6446,(R u46 (R u42 Z2353 42) 46),(R u46 (R u42 Z2353 42) 46)⟩,⟨Z3177,(R Z7285 u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u42 Z472 42),Z4696,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R u94 Z1478 94),(R Z5416 u86 86),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2573 113),Z6716,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3375,Z7685,Z3375,Z3375⟩⟩,⟨⟨(R u46 Z689 46),(R Z4924 u84 84),(R u46 Z689 46),(R u46 Z689 46)⟩,⟨Z1905,Z5823,Z1905,Z1905⟩,⟨Z2793,Z6908,Z2793,Z2793⟩,Z3663⟩⟩,⟨⟨⟨Z87,Z4100,Z87,Z87⟩,⟨Z973,(R Z5086 u86 86),Z973,Z973⟩,⟨(R u42 Z2145 42),Z6176,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u127 Z3045 127),Z7150,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z300,Z4436,Z300,Z300⟩,⟨(R Z1310 u30 30),(R Z5301 u84 84),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2401,Z6540,Z2401,Z2401⟩,⟨(R u63 Z3244 63),(R Z7357 u108 108),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z525 15),Z4742,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5557 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2636 113),Z6754,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3463,Z7767,Z3463,Z3463⟩⟩,⟨⟨(R u15 Z735 15),(R Z4946 u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u46 Z1933 46),Z5870,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u127 Z2841 127),(R Z6941 u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3760⟩⟩,⟨⟨⟨Z141,Z4168,Z141,Z141⟩,⟨Z1065,Z5163,Z1065,Z1065⟩,⟨Z2231,Z6244,Z2231,Z2231⟩,⟨Z3092,Z7189,Z3092,Z3092⟩⟩,⟨⟨Z364,(R Z4538 u96 96),Z364,Z364⟩,⟨Z1392,(R (R Z5335 u86 86) u90 90),Z1392,Z1392⟩,⟨(R u113 Z2525 113),Z6596,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3262 127),Z7466,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z585,(R Z4795 u86 86),Z585,Z585⟩,⟨Z1712,Z5676,Z1712,Z1712⟩,⟨(R u100 Z2687 100),Z6819,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3536,(R Z7836 u108 108),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z755 79),Z4985,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1975 u110 110),(R Z6012 u108 108),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u104 Z2888 104),Z7006,(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3881,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5044,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z2066 104),Z6091,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u113 Z2940 113),Z7050,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4240 u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1181,(R (R Z5231 u84 84) u90 90),Z1181,Z1181⟩,⟨Z2339,Z6347,Z2339,Z2339⟩,⟨(R u63 Z3136 63),Z7251,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4632,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1412,(R Z5394 u86 86),Z1412,Z1412⟩,⟨(R u49 Z2545 49),(R Z6683 u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3320,(R Z7647 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z630 15),Z4899,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u104 (R u100 Z1863 100) 104),Z5792,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨Z2767,Z6886,Z2767,Z2767⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4048,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z917,(R Z5070 u84 84),Z917,Z917⟩,⟨(R Z2131 u106 106),Z6139,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2992,(R Z7113 u108 108),Z2992,Z2992⟩⟩,⟨⟨Z272,Z4352,Z272,Z272⟩,⟨(R Z1282 u90 90),(R (R Z5266 u84 84) u96 96),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u46 Z2357 46),Z6455,(R u46 Z2357 46),(R u46 Z2357 46)⟩,⟨(R u94 Z3210 94),Z7292,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z486,Z4708,Z486,Z486⟩,⟨(R u94 Z1482 94),(R Z5517 u90 90),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2577 113),Z6723,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3394,Z7742,Z3394,Z3394⟩⟩,⟨⟨(R u94 Z705 94),(R Z4931 u84 84),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1912,Z5833,Z1912,Z1912⟩,⟨(R Z2802 u86 86),Z6914,(R Z2802 u86 86),(R Z2802 u86 86)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4112,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z980,(R Z5111 u90 90),Z980,Z980⟩,⟨(R u46 (R u42 Z2149 42) 46),Z6196,(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨(R u127 Z3056 127),(R Z7165 u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4460,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1364,(R Z5305 u84 84),Z1364,Z1364⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6552 u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3250 127),(R Z7389 u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4752 u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5577 u90 90),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨Z2658,Z6762,Z2658,Z2658⟩,⟨Z3488,(R Z7788 u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z742 79),(R Z4951 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1943,Z5959,Z1943,Z1943⟩,⟨(R u127 Z2850 127),Z6972,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3764⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4180,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1074 u86 86),Z5183,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2240 u108 108),Z6260,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3101,Z7194,Z3101,Z3101⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4548 u96 96),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1396,(R Z5343 u86 86),Z1396,Z1396⟩,⟨(R u113 Z2529 113),(R Z6611 u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3266 63),Z7568,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z593,(R (R Z4815 u90 90) u96 96),Z593,Z593⟩,⟨Z1765,(R Z5720 u96 96),Z1765,Z1765⟩,⟨(R u49 Z2705 49),Z6828,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3553,(R Z7848 u108 108),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z761 15),(R Z5003 u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2002 u40 40),Z6027,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z7013,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3886,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5051,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2071 104),Z6103,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u113 Z2952 113),Z7067,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4270 u86 86) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5238 u84 84),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R Z2343 u110 110),Z6415,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3152 127),Z7263,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4676,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R Z5405 u86 86),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R u49 Z2549 49),Z6703,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3327,(R Z7655 u108 108),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z647 79),(R Z4907 u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1874,Z5805,Z1874,Z1874⟩,⟨Z2774,(R Z6896 u108 108),Z2774,Z2774⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4064,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z941,(R (R Z5074 u86 86) u90 90),Z941,Z941⟩,⟨(R u46 (R u42 Z2137 42) 46),(R Z6152 u108 108),(R u46 (R u42 Z2137 42) 46),(R u46 (R u42 Z2137 42) 46)⟩,⟨(R (R Z3014 u90 90) u106 106),Z7129,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨Z288,(R (R Z4378 u90 90) u96 96),Z288,Z288⟩,⟨Z1290,(R Z5281 u84 84),Z1290,Z1290⟩,⟨(R u46 (R u42 Z2361 42) 46),(R Z6474 u108 108),(R u46 (R u42 Z2361 42) 46),(R u46 (R u42 Z2361 42) 46)⟩,⟨(R u94 Z3218 94),Z7334,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z4716,(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨(R (R u94 (R (R Z1548 u86 86) u90 90) 94) u96 96),(R (R Z5536 u90 90) u96 96),(R (R u94 (R (R Z1548 u86 86) u90 90) 94) u96 96),(R (R u94 (R (R Z1548 u86 86) u90 90) 94) u96 96)⟩,⟨(R u49 Z2610 49),Z6730,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3417,Z7747,Z3417,Z3417⟩⟩,⟨⟨(R u94 Z714 94),(R Z4936 u84 84),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1920,Z5856,Z1920,Z1920⟩,⟨Z2806,Z6920,Z2806,Z2806⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4126 u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z990,(R Z5144 u96 96),Z990,Z990⟩,⟨(R u46 (R u42 Z2153 42) 46),Z6212,(R u46 (R u42 Z2153 42) 46),(R u46 (R u42 Z2153 42) 46)⟩,⟨(R u127 Z3063 127),Z7173,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4496,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1371,(R Z5310 u84 84),Z1371,Z1371⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6567,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3254 127),Z7424,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4767,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5599 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2670 u36 36),Z6771,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3495,Z7806,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z746 79),(R Z4971 u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 Z1954 104),Z5991,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2860,Z6980,Z2860,Z2860⟩,Z3773⟩⟩,⟨⟨⟨(R u100 Z182 100),(R Z4196 u84 84),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1095,(R (R Z5195 u84 84) u86 86),Z1095,Z1095⟩,⟨(R u42 Z2246 42),Z6291,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3112,Z7201,Z3112,Z3112⟩⟩,⟨⟨(R u88 Z391 88),Z4598,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1400,(R (R Z5368 u86 86) u96 96),Z1400,Z1400⟩,⟨(R u113 Z2533 113),Z6623,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3270 63),Z7596,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z603,Z4845,Z603,Z603⟩,⟨(R Z1789 u36 36),(R Z5724 u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2727 113),Z6846,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3575⟩,⟨⟨(R u15 Z765 15),(R Z5010 u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 Z2009 104),Z6040,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z7024,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3863,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z786 79),Z5025,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 (R u100 Z2057 100) 104),Z6067,(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨(R u49 Z2920 49),Z7036,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4212 u84 84) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1156 88),(R (R Z5205 u84 84) u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u42 Z2255 42),Z6316,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R Z3121 u108 108),Z7230,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4608,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1405,(R Z5382 u86 86),Z1405,Z1405⟩,⟨(R u113 Z2538 113),Z6663,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3291 127),(R Z7626 u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z614 u108 108),Z4873,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1817,(R Z5744 u96 96),Z1817,Z1817⟩,⟨(R u113 Z2739 113),Z6873,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4008 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z887,(R (R Z5057 u84 84) u86 86),Z887,Z887⟩,⟨(R u104 Z2080 104),Z6120,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z2965,Z7097,Z2965,Z2965⟩⟩,⟨⟨Z249,(R Z4290 u86 86),Z249,Z249⟩,⟨Z1236,(R Z5254 u84 84),Z1236,Z1236⟩,⟨(R u46 Z2350 46),(R Z6432 u108 108),(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u127 Z3164 127),(R Z7278 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z455,Z4688,Z455,Z455⟩,⟨Z1447,(R Z5413 u86 86),Z1447,Z1447⟩,⟨(R u113 Z2570 113),Z6713,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3359,(R Z7679 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z659 79),Z4919,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1896,Z5813,Z1896,Z1896⟩,⟨Z2781,Z6904,Z2781,Z2781⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4088,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z966 u84 84),(R Z5083 u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u46 (R u42 Z2142 42) 46),Z6166,(R u46 (R u42 Z2142 42) 46),(R u46 (R u42 Z2142 42) 46)⟩,⟨(R u63 Z3024 63),Z7144,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z297 u86 86),(R Z4420 u90 90),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1303,(R Z5288 u84 84),Z1303,Z1303⟩,⟨(R u46 (R u42 Z2366 42) 46),Z6535,(R u46 (R u42 Z2366 42) 46),(R u46 (R u42 Z2366 42) 46)⟩,⟨(R u63 Z3238 63),Z7342,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4733,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5541 u90 90) u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2633 113),Z6748,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3456,(R Z7761 u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4941 u86 86) u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1930,Z5864,Z1930,Z1930⟩,⟨(R u127 Z2834 127),Z6934,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4155,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1049,Z5160,Z1049,Z1049⟩,⟨Z2191,Z6231,Z2191,Z2191⟩,⟨Z3087,Z7185,Z3087,Z3087⟩⟩,⟨⟨Z349,(R Z4524 u96 96),Z349,Z349⟩,⟨Z1388,(R (R Z5331 u86 86) u90 90),Z1388,Z1388⟩,⟨(R u49 Z2510 49),(R Z6583 u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3259 127),Z7433,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z580,(R Z4783 u84 84),Z580,Z580⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5628,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u100 Z2681 100),Z6785,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3524,Z7816,Z3524,Z3524⟩⟩,⟨⟨(R u79 Z751 79),(R Z4978 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z1963 104),Z6007,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z7000,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3874,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z793 79),Z5032,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z6080,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u49 Z2929 49),Z7043,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4232 u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 Z1162 88),(R (R (R Z5224 u84 84) u90 90) u96 96),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2295,Z6339,Z2295,Z2295⟩,⟨(R u63 Z3125 63),Z7236,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4616,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1409,(R Z5387 u86 86),Z1409,Z1409⟩,⟨(R u49 Z2542 49),Z6672,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3296 127),Z7643,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z618,Z4890,Z618,Z618⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z5749 u96 96),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨Z2750,Z6881,Z2750,Z2750⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4034,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R Z5064 u84 84),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨Z2109,Z6132,Z2109,Z2109⟩,⟨Z2978,Z7106,Z2978,Z2978⟩⟩,⟨⟨Z267,(R Z4302 u86 86),Z267,Z267⟩,⟨Z1260,(R (R Z5263 u84 84) u96 96),Z1260,Z1260⟩,⟨(R u46 (R u42 Z2354 42) 46),Z6447,(R u46 (R u42 Z2354 42) 46),(R u46 (R u42 Z2354 42) 46)⟩,⟨(R u46 Z3194 46),(R Z7286 u108 108),(R u46 Z3194 46),(R u46 Z3194 46)⟩⟩,⟨⟨(R u42 Z475 42),Z4698,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨(R u94 Z1479 94),Z5477,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2574 113),Z6718,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3378,Z7686,Z3378,Z3378⟩⟩,⟨⟨(R Z692 u30 30),(R (R Z4926 u84 84) u96 96),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1906,Z5824,Z1906,Z1906⟩,⟨Z2796,Z6909,Z2796,Z2796⟩,Z3665⟩⟩,⟨⟨⟨Z88,Z4104,Z88,Z88⟩,⟨Z974,(R Z5087 u86 86),Z974,Z974⟩,⟨(R u42 Z2146 42),Z6184,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u127 Z3049 127),Z7151,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4448,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1311 u30 30),(R Z5302 u84 84),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6547,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3247 63),Z7359,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4747,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5561 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2647,Z6756,Z2647,Z2647⟩,⟨Z3464,Z7768,Z3464,Z3464⟩⟩,⟨⟨(R u15 Z737 15),(R Z4948 u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1934,Z5871,Z1934,Z1934⟩,⟨(R u127 Z2846 127),Z6943,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3761⟩⟩,⟨⟨⟨Z152,Z4172,Z152,Z152⟩,⟨(R Z1070 u86 86),Z5164,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2236 u108 108),Z6248,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3094,Z7190,Z3094,Z3094⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4540 u96 96),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1393,(R (R Z5336 u86 86) u90 90),Z1393,Z1393⟩,⟨(R u113 Z2526 113),Z6599,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3263 127),(R Z7481 u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z586,(R Z4796 u86 86),Z586,Z586⟩,⟨(R Z1735 u36 36),Z5683,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u100 Z2690 100),(R Z6824 u108 108),(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3538,Z7842,Z3538,Z3538⟩⟩,⟨⟨(R u79 Z757 79),Z4987,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1977,Z6019,Z1977,Z1977⟩,⟨(R u88 Z2889 88),Z7007,(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3882,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5045,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u100 Z2067 100) 104),Z6095,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R u113 Z2943 113),Z7051,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4242 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1218 88),(R (R Z5232 u84 84) u90 90),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2340,Z6348,Z2340,Z2340⟩,⟨(R u63 Z3137 63),(R Z7252 u108 108),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4634,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1413,(R Z5396 u86 86),Z1413,Z1413⟩,⟨(R u49 Z2546 49),(R Z6684 u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3322,Z7649,Z3322,Z3322⟩⟩,⟨⟨(R u15 Z634 15),Z4900,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R u100 Z1868 100) u108 108),Z5795,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨Z2768,Z6889,Z2768,Z2768⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4054 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z922,(R Z5071 u84 84),Z922,Z922⟩,⟨(R Z2133 u106 106),Z6140,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3002,Z7115,Z3002,Z3002⟩⟩,⟨⟨Z275,Z4354,Z275,Z275⟩,⟨(R Z1283 u90 90),(R (R Z5267 u84 84) u96 96),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u46 Z2358 46),Z6456,(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨(R u94 Z3212 94),Z7304,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨Z496,Z4710,Z496,Z496⟩,⟨Z1499,(R Z5519 u90 90),Z1499,Z1499⟩,⟨Z2593,(R Z6726 u108 108),Z2593,Z2593⟩,⟨Z3395,(R Z7743 u108 108),Z3395,Z3395⟩⟩,⟨⟨Z708,(R Z4933 u84 84),Z708,Z708⟩,⟨Z1913,Z5834,Z1913,Z1913⟩,⟨(R Z2803 u86 86),Z6915,(R Z2803 u86 86),(R Z2803 u86 86)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4114,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z984,Z5118,Z984,Z984⟩,⟨(R u42 Z2150 42),Z6200,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u127 Z3057 127),(R Z7166 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4472 u96 96),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1366,(R Z5307 u84 84),Z1366,Z1366⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6559,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3251 127),Z7395,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4759,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z5581 u90 90),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨Z2660,Z6763,Z2660,Z2660⟩,⟨Z3489,(R Z7789 u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z743 79),(R Z4966 u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u46 Z1944 46),Z5960,(R u46 Z1944 46),(R u46 Z1944 46)⟩,⟨(R u127 Z2852 127),Z6974,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3765⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4184,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1082,Z5186,Z1082,Z1082⟩,⟨Z2241,Z6272,Z2241,Z2241⟩,⟨Z3106,(R Z7197 u108 108),Z3106,Z3106⟩⟩,⟨⟨(R u88 Z382 88),(R Z4552 u96 96),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1397,(R Z5349 u86 86),Z1397,Z1397⟩,⟨(R u113 Z2530 113),(R Z6612 u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3267 63),(R Z7573 u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z594,(R Z4821 u90 90),Z594,Z594⟩,⟨(R Z1786 u36 36),(R Z5721 u96 96),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2706 49),Z6840,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3563,Z7852,Z3563,Z3563⟩⟩,⟨⟨(R u15 Z762 15),(R Z5006 u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 Z2004 104),Z6031,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u104 Z2897 104),Z7014,(R u104 Z2897 104),(R u104 Z2897 104)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3976,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5052,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2072 104),Z6104,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u113 Z2953 113),Z7069,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4272 u86 86) u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z5243 u84 84),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R Z2344 u110 110),Z6416,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3153 127),(R Z7267 u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4678,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z5406 u86 86),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u49 Z2550 49),Z6707,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3351,(R Z7662 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z648 79),(R Z4910 u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1875,Z5807,Z1875,Z1875⟩,⟨Z2776,Z6898,Z2776,Z2776⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4066 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z960,(R (R Z5077 u86 86) u96 96),Z960,Z960⟩,⟨(R u42 Z2138 42),Z6159,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R (R Z3015 u90 90) u106 106),Z7131,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z291,(R Z4386 u90 90),Z291,Z291⟩,⟨Z1296,(R Z5282 u84 84),Z1296,Z1296⟩,⟨(R u46 Z2362 46),(R Z6475 u108 108),(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R u94 Z3221 94),Z7335,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4720,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨(R (R u94 (R Z1549 u90 90) 94) u96 96),(R (R Z5537 u90 90) u96 96),(R (R u94 (R Z1549 u90 90) 94) u96 96),(R (R u94 (R Z1549 u90 90) 94) u96 96)⟩,⟨(R u113 Z2621 113),Z6731,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3432,(R Z7754 u108 108),Z3432,Z3432⟩⟩,⟨⟨(R Z719 u110 110),(R Z4937 u86 86),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1922,Z5857,Z1922,Z1922⟩,⟨(R u63 Z2808 63),Z6922,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4127 u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1023,(R Z5145 u96 96),Z1023,Z1023⟩,⟨(R u46 (R u42 Z2154 42) 46),(R Z6215 u108 108),(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨Z3068,Z7176,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z341 79),Z4500,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1375,(R Z5311 u84 84),Z1375,Z1375⟩,⟨Z2454,Z6568,Z2454,Z2454⟩,⟨(R u127 Z3255 127),Z7426,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z562,(R (R Z4768 u84 84) u86 86),Z562,Z562⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5604 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2671 u36 36),(R Z6774 u108 108),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3496,(R Z7809 u108 108),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z747 79),(R Z4973 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1956,Z5992,Z1956,Z1956⟩,⟨Z2870,Z6981,Z2870,Z2870⟩,Z3774⟩⟩,⟨⟨⟨(R u100 Z185 100),(R (R Z4198 u84 84) u90 90),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R (R Z1102 u24 24) u30 30),(R (R (R Z5197 u84 84) u86 86) u96 96),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2248,Z6292,Z2248,Z2248⟩,⟨Z3115,Z7225,Z3115,Z3115⟩⟩,⟨⟨(R u104 Z392 104),Z4600,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1401,(R (R Z5369 u86 86) u96 96),Z1401,Z1401⟩,⟨(R u113 Z2534 113),Z6624,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3271 63),Z7604,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z605,(R Z4850 u96 96),Z605,Z605⟩,⟨Z1791,(R Z5728 u96 96),Z1791,Z1791⟩,⟨(R u113 Z2731 113),(R Z6858 u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3578⟩,⟨⟨(R u15 Z766 15),(R Z5011 u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 Z2010 104),Z6044,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u88 Z2903 88),(R Z7028 u108 108),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3864,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z788 79),Z5026,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 Z2058 104),Z6068,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u49 Z2921 49),Z7037,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4218 u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 Z1158 88),(R (R Z5206 u84 84) u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u42 Z2258 42),Z6328,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R Z3122 u108 108),Z7232,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4610,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1406,(R Z5384 u86 86),Z1406,Z1406⟩,⟨(R u113 Z2539 113),Z6664,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3292 127),Z7630,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z615 u108 108),Z4874,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z5746 u96 96),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u113 Z2743 113),(R Z6875 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4014,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z888,(R (R Z5059 u84 84) u90 90),Z888,Z888⟩,⟨Z2083,Z6123,Z2083,Z2083⟩,⟨Z2966,Z7101,Z2966,Z2966⟩⟩,⟨⟨Z261,(R Z4296 u86 86),Z261,Z261⟩,⟨Z1239,(R (R Z5259 u84 84) u96 96),Z1239,Z1239⟩,⟨(R u46 Z2351 46),Z6444,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u127 Z3165 127),Z7282,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z459,Z4692,Z459,Z459⟩,⟨(R Z1470 u30 30),(R Z5414 u86 86),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2571 113),Z6714,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3372,(R Z7680 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4921 u84 84) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1897,Z5814,Z1897,Z1897⟩,⟨Z2787,Z6905,Z2787,Z2787⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4092,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z967 u84 84),(R Z5084 u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u46 (R u42 Z2143 42) 46),Z6168,(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,⟨(R u63 Z3025 63),Z7146,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z298 u86 86),(R Z4428 u96 96),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1304,(R Z5291 u84 84),Z1304,Z1304⟩,⟨(R u46 (R u42 Z2367 42) 46),Z6536,(R u46 (R u42 Z2367 42) 46),(R u46 (R u42 Z2367 42) 46)⟩,⟨(R u63 Z3241 63),Z7354,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4734 u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5554 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2634 113),Z6749,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3460,(R Z7762 u108 108),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z731 15),(R Z4943 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1931,Z5865,Z1931,Z1931⟩,⟨(R u127 Z2837 127),Z6936,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4156,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1063,Z5161,Z1063,Z1063⟩,⟨Z2212,Z6232,Z2212,Z2212⟩,⟨Z3088,Z7186,Z3088,Z3088⟩⟩,⟨⟨Z353,(R Z4532 u96 96),Z353,Z353⟩,⟨Z1389,(R (R Z5332 u86 86) u90 90),Z1389,Z1389⟩,⟨(R u49 Z2514 49),(R Z6584 u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3260 127),Z7451,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z581,(R (R Z4785 u86 86) u90 90),Z581,Z581⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5643,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2684,Z6791,Z2684,Z2684⟩,⟨Z3525,Z7817,Z3525,Z3525⟩⟩,⟨⟨(R u79 Z752 79),(R Z4980 u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 Z1966 104),Z6008,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z7001,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3875,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z810 u96 96),Z5034,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z6083 u108 108),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u49 Z2930 49),Z7047,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4236 u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1165 88),(R (R Z5226 u84 84) u90 90),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u46 Z2300 46),Z6343,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨(R u63 Z3127 63),Z7237,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4618,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1410,(R Z5388 u86 86),Z1410,Z1410⟩,⟨(R u49 Z2543 49),(R Z6679 u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3317,Z7644,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z621 15),Z4894,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5750 u96 96),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z2753,Z6883,Z2753,Z2753⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4036,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5065 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2121,Z6135,Z2121,Z2121⟩,⟨(R u42 Z2981 42),Z7108,(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨Z268,(R Z4304 u86 86),Z268,Z268⟩,⟨Z1273,(R (R Z5264 u84 84) u96 96),Z1273,Z1273⟩,⟨(R u46 (R u42 Z2355 42) 46),Z6448,(R u46 (R u42 Z2355 42) 46),(R u46 (R u42 Z2355 42) 46)⟩,⟨(R Z3199 u30 30),Z7290,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u42 Z478 42),Z4700,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R u94 Z1480 94),Z5484,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2575 113),Z6719,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3380,Z7687,Z3380,Z3380⟩⟩,⟨⟨Z702,(R Z4928 u84 84),Z702,Z702⟩,⟨Z1907,Z5828,Z1907,Z1907⟩,⟨Z2800,Z6911,Z2800,Z2800⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4106,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z978,(R (R Z5104 u90 90) u96 96),Z978,Z978⟩,⟨(R u46 (R u42 Z2147 42) 46),Z6188,(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨(R u127 Z3050 127),(R Z7158 u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4454,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1314 u30 30),(R Z5303 u84 84),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6548,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3248 127),Z7374,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4749,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5562 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2652,(R Z6759 u108 108),Z2652,Z2652⟩,⟨Z3465,Z7773,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z739 15),(R Z4949 u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u46 Z1941 46),Z5882,(R u46 Z1941 46),(R u46 Z1941 46)⟩,⟨(R u127 Z2847 127),Z6968,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3762⟩⟩,⟨⟨⟨Z158,Z4176,Z158,Z158⟩,⟨(R Z1071 u86 86),Z5168,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2237 u108 108),Z6255,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3096,Z7192,Z3096,Z3096⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4542 u96 96),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1394,(R (R Z5337 u86 86) u90 90),Z1394,Z1394⟩,⟨(R u113 Z2527 113),Z6600,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3264,(R Z7482 u108 108),Z3264,Z3264⟩⟩,⟨⟨Z588,(R Z4797 u86 86),Z588,Z588⟩,⟨(R u100 Z1754 100),(R Z5717 u96 96),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2695 u84 84),Z6826,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3539,(R Z7846 u108 108),Z3539,Z3539⟩⟩,⟨⟨(R u15 Z759 15),Z4989,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1999 u40 40),Z6023,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u104 Z2891 104),Z7010,(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3884,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5046,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u100 Z2068 100) 104),Z6096,(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨(R u113 Z2946 113),Z7052,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4244 u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R Z5234 u84 84) u90 90),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z2341,Z6411,Z2341,Z2341⟩,⟨(R u63 Z3140 63),Z7254,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4636,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1414,(R Z5403 u86 86),Z1414,Z1414⟩,⟨(R u49 Z2547 49),(R Z6687 u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3324,Z7650,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z645 79),(R Z4904 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1871,Z5802,Z1871,Z1871⟩,⟨Z2769,Z6891,Z2769,Z2769⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4056 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z939,(R Z5072 u84 84),Z939,Z939⟩,⟨(R Z2134 u106 106),Z6148,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3012 u106 106),Z7116,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z282,Z4356,Z282,Z282⟩,⟨(R Z1285 u90 90),(R Z5277 u84 84),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u46 (R u42 Z2359 42) 46),Z6460,(R u46 (R u42 Z2359 42) 46),(R u46 (R u42 Z2359 42) 46)⟩,⟨Z3214,Z7331,Z3214,Z3214⟩⟩,⟨⟨(R Z506 u90 90),Z4712,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R u94 Z1536 94),(R (R Z5533 u90 90) u96 96),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2597 49),Z6728,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3397,Z7745,Z3397,Z3397⟩⟩,⟨⟨(R u94 Z709 94),(R Z4934 u84 84),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1918,Z5853,Z1918,Z1918⟩,⟨(R Z2804 u86 86),Z6916,(R Z2804 u86 86),(R Z2804 u86 86)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4116,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z985,(R Z5139 u96 96),Z985,Z985⟩,⟨(R u42 Z2151 42),Z6203,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u127 Z3061 127),Z7171,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4478,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1369,(R Z5308 u84 84),Z1369,Z1369⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6563,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3252 127),Z7397,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4764,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1629 u30 30),(R Z5582 u90 90),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2665,Z6767,Z2665,Z2665⟩,⟨Z3491,(R Z7790 u108 108),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4968 u90 90) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 Z1951 104),Z5968,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2855,(R Z6977 u108 108),Z2855,Z2855⟩,Z3767⟩⟩,⟨⟨⟨Z172,Z4188,Z172,Z172⟩,⟨Z1083,Z5189,Z1083,Z1083⟩,⟨(R u42 Z2243 42),(R Z6276 u108 108),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3108,Z7199,Z3108,Z3108⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4590,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1398,(R (R Z5364 u86 86) u96 96),Z1398,Z1398⟩,⟨(R u113 Z2531 113),Z6618,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3268 63),Z7577,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z599,(R Z4822 u90 90),Z599,Z599⟩,⟨(R Z1787 u36 36),(R Z5722 u96 96),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2707 49),Z6842,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3566⟩,⟨⟨(R u15 Z763 15),(R Z5008 u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 Z2006 104),Z6032,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u88 Z2898 88),Z7015,(R u88 Z2898 88),(R u88 Z2898 88)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3982 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5053,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R u100 Z2073 100) 104),Z6108,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u113 Z2955 113),Z7070,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4278 u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z5244 u84 84),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R Z2345 u110 110),Z6420,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3154 127),Z7269,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4680,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5408 u86 86),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u49 Z2551 49),Z6708,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3352,Z7664,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z656 79),Z4912,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1892,Z5810,Z1892,Z1892⟩,⟨Z2777,Z6899,Z2777,Z2777⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4072,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z961,(R Z5079 u86 86),Z961,Z961⟩,⟨(R u42 Z2139 42),Z6160,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z7132 u108 108),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4388 u90 90),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1297,(R Z5283 u84 84),Z1297,Z1297⟩,⟨(R u46 Z2363 46),(R Z6476 u108 108),(R u46 Z2363 46),(R u46 Z2363 46)⟩,⟨(R Z3224 u110 110),(R Z7338 u108 108),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4724,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R (R u94 (R Z1550 u86 86) 94) u96 96),(R (R Z5538 u90 90) u96 96),(R (R u94 (R Z1550 u86 86) 94) u96 96),(R (R u94 (R Z1550 u86 86) 94) u96 96)⟩,⟨(R u113 Z2623 113),Z6736,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3434,Z7757,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4938 u86 86) u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1923,Z5858,Z1923,Z1923⟩,⟨(R u63 Z2814 63),Z6924,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4148 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1025,(R Z5146 u96 96),Z1025,Z1025⟩,⟨(R u46 (R u42 Z2155 42) 46),(R Z6216 u108 108),(R u46 (R u42 Z2155 42) 46),(R u46 (R u42 Z2155 42) 46)⟩,⟨Z3071,Z7178,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z343 79),Z4512,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1376,(R Z5312 u84 84),Z1376,Z1376⟩,⟨(R Z2479 u40 40),Z6572,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3256 127),(R Z7429 u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z565,(R Z4775 u84 84),Z565,Z565⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5606 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2672 u36 36),Z6776,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3498,(R Z7810 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z748 79),(R Z4975 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1957,Z5996,Z1957,Z1957⟩,⟨(R Z2880 u40 40),Z6993,(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3793⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4200 u84 84) u90 90),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1129,(R (R Z5199 u84 84) u86 86),Z1129,Z1129⟩,⟨Z2249,Z6304,Z2249,Z2249⟩,⟨(R Z3118 u108 108),Z7226,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u88 Z393 88),Z4602,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1402,(R (R Z5370 u86 86) u96 96),Z1402,Z1402⟩,⟨(R u113 Z2535 113),Z6627,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3272 63),Z7611,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z608,(R Z4855 u96 96),Z608,Z608⟩,⟨(R u100 Z1796 100),(R Z5739 u96 96),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2732 113),Z6860,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3589⟩,⟨⟨(R u15 Z767 15),Z5021,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2015,Z6052,Z2015,Z2015⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z7029 u108 108),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,Z3860⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26979 ok26979)
