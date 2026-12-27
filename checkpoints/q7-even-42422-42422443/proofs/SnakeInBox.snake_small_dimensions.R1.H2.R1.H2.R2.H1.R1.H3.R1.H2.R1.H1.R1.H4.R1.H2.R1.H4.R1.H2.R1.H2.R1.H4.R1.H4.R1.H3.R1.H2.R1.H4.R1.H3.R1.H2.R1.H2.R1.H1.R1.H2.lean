import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s22377 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008913529384468508) (lf 57349) (lf 57349)) (node (lf 102816619585683) (lf 9150566955237920948296) (lf 102816619585683) (lf 102816619585683)) (node (lf 1549291054346977352) (lf 11946098738) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 68727732084845)) (node (node (lf 5033517067) (lf 1135006070465789968) (lf 5033517067) (lf 5033517067)) (node (lf 103916399648923) (lf 81370236518420) (lf 103916399648923) (lf 103916399648923)) (node (lf 106994141370981130044981282) (lf 8707709980683172020280) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293443)) (node (node (lf 1237015) (lf 136351925076026) (lf 1237015) (lf 1237015)) (node (lf 98530627489893313900199942) (lf 1004413780866187334) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7181262891) (lf 3260741)) (node (node (lf 1237135) (lf 9150593952646429409308) (lf 1237135) (lf 1237135)) (node (lf 1695823) (lf 8707908112678497615880) (lf 1695823) (lf 1695823)) (lf 16712114357) (lf 3195253))) (node (node (node (lf 1335431) (lf 819754099167117364) (lf 1335431) (lf 1335431)) (node (lf 64325255864341) (lf 9150593986731289870426) (lf 64325255864341) (lf 64325255864341)) (node (lf 9224371956933029675162) (lf 111063291478076) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141304224653533)) (node (node (lf 1155211) (lf 117658213859356) (lf 1155211) (lf 1155211)) (node (lf 12685107381) (lf 14966882372) (lf 12685107381) (lf 12685107381)) (node (lf 7315726437) (lf 1062977062656868440) (lf 7315726437) (lf 7315726437)) (lf 3440913)) (node (node (lf 10537361547) (lf 14362214486) (lf 10537361547) (lf 10537361547)) (node (lf 48933166964805) (lf 990907373118521426) (lf 48933166964805) (lf 48933166964805)) (lf 1941739) (lf 3490127)) (node (node (lf 1400995) (lf 1135017065582231592) (lf 1400995) (lf 1400995)) (node (lf 15034073288) (lf 8117414146134136815628) (lf 15034073288) (lf 15034073288)) (lf 16712130743) (lf 10939293736))) (node (node (node (lf 882786900221427845) (lf 102265521045562) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 31339772796967) (lf 1004411577682149384) (lf 31339772796967) (lf 31339772796967)) (node (lf 14832853149) (lf 13556711498) (lf 14832853149) (lf 14832853149)) (lf 909407)) (node (node (lf 18143082815497) (lf 16912449576) (lf 18143082815497) (lf 18143082815497)) (node (lf 516155) (lf 16376389748) (lf 516155) (lf 516155)) (lf 7047274535) (lf 3522847)) (node (node (lf 51131384569869) (lf 85769423487004) (lf 51131384569869) (lf 51131384569869)) (node (lf 15638012101) (lf 6936606350433440595976) (lf 15638012101) (lf 15638012101)) (lf 1657395039200723052) (lf 3178845)) (node (node (lf 58827831894059) (lf 8264961099116549947444) (lf 58827831894059) (lf 58827831894059)) (node (lf 16443482323) (lf 129752305074196) (lf 16443482323) (lf 16443482323)) (lf 113643749955258445145505848) (lf 1335342))) (node (node (node (lf 7305658333200028598407) (lf 12482723856) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1515577) (lf 990868890211549196) (lf 1515577) (lf 1515577)) (node (lf 1827035) (lf 7231952430489609371686) (lf 1827035) (lf 1827035)) (lf 8658067553)) (node (node (lf 12013723795) (lf 123157382692916) (lf 12013723795) (lf 12013723795)) (node (lf 1728707) (lf 1099000916571226162) (lf 1728707) (lf 1728707)) (lf 66528037642281) (lf 3359031)) (node (node (lf 8117414155484147122316) (lf 7379535384781250838556) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 129207314768011) (lf 9127526408) (lf 129207314768011) (lf 129207314768011)) (lf 16309182643) (lf 3178857)) (node (node (lf 25841409253391) (lf 9150485880549023481910) (lf 25841409253391) (lf 25841409253391)) (node (lf 48934106587159) (lf 11140792358) (lf 48934106587159) (lf 48934106587159)) (lf 8389615707) (lf 15033983072)))) (node (node (node (node (lf 90119) (lf 98966985670696) (lf 90119) (lf 90119)) (node (lf 8929043885775664726162) (lf 9298167929425630068808) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 51133398278219) (lf 134152364916786) (lf 51133398278219) (lf 51133398278219)) (lf 68727329366109)) (node (node (lf 13624254603) (lf 1008926169741606928) (lf 13624254603) (lf 13624254603)) (node (lf 138001260109979) (lf 1044916484390510612) (lf 138001260109979) (lf 138001260109979)) (node (lf 1876163) (lf 9003074058645175894072) (lf 1876163) (lf 1876163)) (lf 3178761)) (node (node (lf 5838921751) (lf 119860189937736) (lf 5838921751) (lf 5838921751)) (node (lf 118211393167559) (lf 990900776048754758) (lf 118211393167559) (lf 118211393167559)) (lf 16040943787) (lf 3211591)) (node (node (lf 1318945) (lf 9298275991627431346204) (lf 1318945) (lf 1318945)) (node (lf 12322920488879339913230) (lf 93467883945996) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 9298276040563618513076) (lf 3424633))) (node (node (node (lf 7158066364012550996100) (lf 98963563118627) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915996995733) (lf 1135030259722092640) (lf 103915996995733) (lf 103915996995733)) (node (lf 68725987057755) (lf 127555966140476) (lf 68725987057755) (lf 68725987057755)) (lf 9445872513900345131196)) (node (node (lf 1171471) (lf 136349911810076) (lf 1171471) (lf 1171471)) (node (lf 12685107381) (lf 14966931530) (lf 12685107381) (lf 12685107381)) (lf 7315693637) (lf 3178773)) (node (node (lf 14698111123) (lf 14630649946) (lf 14698111123) (lf 14698111123)) (node (lf 48933166964745) (lf 1099000918718709842) (lf 48933166964745) (lf 48933166964745)) (lf 2072813) (lf 3227987)) (node (node (lf 25841275035655) (lf 1135026961187029032) (lf 25841275035655) (lf 25841275035655)) (node (lf 12470404365078690807826) (lf 1044912086343942156) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 16577781943) (lf 89620666875920))) (node (node (node (lf 4764803079) (lf 1008926176385433690) (lf 4764803079) (lf 4764803079)) (node (lf 93696104730989123407855638) (lf 74773166751752) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101304989) (lf 14764703832) (lf 15101304989) (lf 15101304989)) (lf 2105583)) (node (node (lf 1224996691971768328) (lf 13422362670) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1548449) (lf 91265841168422) (lf 1548449) (lf 1548449)) (lf 16577798375) (lf 3326247)) (node (node (lf 103914386186389) (lf 900805692213280796) (lf 103914386186389) (lf 103914386186389)) (node (lf 1663051) (lf 8559919828922833928200) (lf 1663051) (lf 1663051)) (lf 7852679251) (lf 3375457)) (node (node (lf 15772115115) (lf 8264979113515059462196) (lf 15772115115) (lf 15772115115)) (node (lf 16443400341) (lf 6936804515414115024916) (lf 16443400341) (lf 16443400341)) (lf 136905775456441) (lf 12215148598))) (node (node (node (lf 40134926016521) (lf 14630469648) (lf 40134926016521) (lf 40134926016521)) (node (lf 66524279119913) (lf 1004393986301149204) (lf 66524279119913) (lf 66524279119913)) (node (lf 53332555800609) (lf 7453313361573549899818) (lf 53332555800609) (lf 53332555800609)) (lf 17249050873)) (node (node (lf 14161436819) (lf 102266795671606) (lf 14161436819) (lf 14161436819)) (node (lf 11953940559313576148996) (lf 1062952873400983612) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 108807751456828358694338600) (lf 3506487)) (node (node (lf 778273) (lf 7896107269240841109532) (lf 778273) (lf 778273)) (node (lf 1941707) (lf 134149546344456) (lf 1941707) (lf 1941707)) (lf 68727597867061) (lf 3244397)) (node (node (lf 11142328850567594852366) (lf 9298059835337991585850) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 103367511432038939215052822) (lf 134151559610406) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 8255135803) (lf 1597552)))) (node (node (node (node (lf 77978150488493595035746308) (lf 109962102112296) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538930286643) (lf 8265123242996786741326) (lf 33538930286643) (lf 33538930286643)) (node (lf 104575551798932480008470554) (lf 115461069619256) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 114852675792889672658288700)) (node (node (lf 13624500363) (lf 136347495825424) (lf 13624500363) (lf 13624500363)) (node (lf 1126003273486450842) (lf 14966636582) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1892547) (lf 7453376421863937851452) (lf 1892547) (lf 1892547)) (lf 3293449)) (node (node (lf 14429642887) (lf 138551887888456) (lf 14429642887) (lf 14429642887)) (node (lf 118211393151111) (lf 945866978798223434) (lf 118211393151111) (lf 118211393151111)) (lf 9224444023324234301610) (lf 3162443)) (node (node (lf 1319069) (lf 837768490630152232) (lf 1319069) (lf 1319069)) (node (lf 13893165199) (lf 107761535320076) (lf 13893165199) (lf 13893165199)) (lf 8121147447) (lf 3391869))) (node (node (node (lf 4630585349) (lf 963870386754863158) (lf 4630585349) (lf 4630585349)) (node (lf 134702859493557) (lf 122609640030271) (lf 134702859493557) (lf 134702859493557)) (node (lf 1567320846489067610) (lf 115461874925636) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 9445872510601273245884)) (node (node (lf 5301739535) (lf 12214255656) (lf 5301739535) (lf 5301739535)) (node (lf 1548469) (lf 1826904) (lf 1548469) (lf 1548469)) (lf 15638241477) (lf 3326229)) (node (node (lf 8043618171440365453450) (lf 138553498501216) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 57729259970569) (lf 129757338239064) (lf 57729259970569) (lf 57729259970569)) (lf 7449731119) (lf 3178841)) (node (node (lf 126456052375714) (lf 819754091852234798) (lf 126456052375714) (lf 126456052375714)) (node (lf 16309215443) (lf 97866467393556) (lf 16309215443) (lf 16309215443)) (lf 66528306077785) (lf 102265520603152))) (node (node (node (lf 10134560903) (lf 1135030264486920288) (lf 10134560903) (lf 10134560903)) (node (lf 135802102669491) (lf 666609717040283660) (lf 135802102669491) (lf 135802102669491)) (node (lf 16980353181) (lf 127558113624156) (lf 16980353181) (lf 16980353181)) (lf 2056415)) (node (node (lf 5570207763) (lf 15033172014) (lf 5570207763) (lf 5570207763)) (node (lf 140750106329248) (lf 1099000916034355242) (lf 140750106329248) (lf 140750106329248)) (lf 16040911015) (lf 3326251)) (node (node (lf 103914654638229) (lf 7379508363183486566428) (lf 103914654638229) (lf 103914654638229)) (node (lf 12175256455500754599946) (lf 91268592222216) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16577896691) (lf 3490145)) (node (node (lf 1941675) (lf 900818889037381684) (lf 1941675) (lf 1941675)) (node (lf 16443285653) (lf 8560280123490093989908) (lf 16443285653) (lf 16443285653)) (lf 141303956185273) (lf 13423108168))) (node (node (node (lf 109960357789828) (lf 16912449552) (lf 109960357789828) (lf 109960357789828)) (node (lf 136351858475188) (lf 882786897200971796) (lf 136351858475188) (lf 136351858475188)) (node (lf 12987084341976450695200) (lf 6936804531906789441586) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 2105593)) (node (node (lf 1243022085866012676) (lf 123157516910646) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 13490495621) (lf 1004418178778546244) (lf 13490495621) (lf 13490495621)) (lf 136355080093924) (lf 3522875)) (node (node (lf 86441664369572614215221262) (lf 9150485866255372320796) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14832722061) (lf 8117414143935113560072) (lf 14832722061) (lf 14832722061)) (lf 13724936101522781798452) (lf 3285391)) (node (node (lf 32439150206995) (lf 7896134315027861192776) (lf 32439150206995) (lf 32439150206995)) (node (lf 1108007568553951382) (lf 107763548586026) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16980598971) (lf 16913031292)))) (node (node (node (node (lf 1335429) (lf 10939662376) (lf 1335429) (lf 1335429)) (node (lf 64325524299827) (lf 9298140915524447191126) (lf 64325524299827) (lf 64325524299827)) (node (lf 138003407855819) (lf 129754720993336) (lf 138003407855819) (lf 138003407855819)) (lf 139105067245757)) (node (node (lf 15944059559941) (lf 98966515908636) (lf 15944059559941) (lf 15944059559941)) (node (lf 68723570860085) (lf 14966784056) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925283) (lf 7453376426261984362564) (lf 1925283) (lf 1925283)) (lf 3293453)) (node (node (lf 3959660571) (lf 13825343566) (lf 3959660571) (lf 3959660571)) (node (lf 8486430125394151096454) (lf 1004423676739420234) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1639371844329750628) (lf 3293515)) (node (node (lf 319523) (lf 98963563118632) (lf 319523) (lf 319523)) (node (lf 1695945) (lf 9395961868) (lf 1695945) (lf 1695945)) (lf 7986667575) (lf 3383707))) (node (node (node (lf 9463472261) (lf 1116992774085738550) (lf 9463472261) (lf 9463472261)) (node (lf 1098981675520925874) (lf 9127583752) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 15101305051) (lf 129755526299716) (lf 15101305051) (lf 15101305051)) (lf 1056863)) (node (node (lf 13892706443) (lf 14630469672) (lf 13892706443) (lf 13892706443)) (node (lf 16980091037) (lf 15571083368) (lf 16980091037) (lf 16980091037)) (lf 1892455) (lf 3359007)) (node (node (lf 18143888187405) (lf 810733698323644444) (lf 18143888187405) (lf 18143888187405)) (node (lf 110514274869385) (lf 1099008066416705644) (lf 110514274869385) (lf 110514274869385)) (lf 62129856946281) (lf 3293529)) (node (node (lf 57728185999399) (lf 1117012562409111598) (lf 57728185999399) (lf 57728185999399)) (node (lf 133605092909203) (lf 111060607123476) (lf 133605092909203) (lf 133605092909203)) (lf 66527500640313) (lf 13087506460))) (node (node (node (lf 13355835527) (lf 327696) (lf 13355835527) (lf 13355835527)) (node (lf 1107986675685277862) (lf 909804096918732812) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 778331) (lf 134155988795496) (lf 778331) (lf 778331)) (lf 1153058960071049438)) (node (node (lf 10134659219) (lf 100067638165556) (lf 10134659219) (lf 10134659219)) (node (lf 680003) (lf 1004418177570586674) (lf 680003) (lf 680003)) (lf 9076870068535266164902) (lf 3506479)) (node (node (lf 6936696433977169445004) (lf 810733702350274588) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 14698537163) (lf 103363220307976) (lf 14698537163) (lf 14698537163)) (lf 16577880275) (lf 3228003)) (node (node (lf 1941693) (lf 1008905280094470196) (lf 1941693) (lf 1941693)) (node (lf 134154513055892) (lf 103365233573926) (lf 134154513055892) (lf 134154513055892)) (lf 1121531563521933496) (lf 14362894422))) (node (node (node (lf 13422895236) (lf 1116978477548142608) (lf 13422895236) (lf 13422895236)) (node (lf 67623924949035) (lf 909808494965243924) (lf 67623924949035) (lf 67623924949035)) (node (lf 876645) (lf 7453331383668640809016) (lf 876645) (lf 876645)) (lf 3195139)) (node (node (lf 10537312389) (lf 117660227125306) (lf 10537312389) (lf 10537312389)) (node (lf 47834058006599) (lf 1004423676336767044) (lf 47834058006599) (lf 47834058006599)) (lf 136355080077512) (lf 3547567)) (node (node (lf 1826977) (lf 8043744272225569259548) (lf 1826977) (lf 1826977)) (node (lf 1941725) (lf 891787498916200456) (lf 1941725) (lf 1941725)) (lf 16443662517) (lf 3482023)) (node (node (lf 92487031301390908245950482) (lf 9150548940839411433544) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 66526963769431) (lf 127554758180906) (lf 66526963769431) (lf 66526963769431)) (lf 16846250171) (lf 837759151358033948))))) (node (node (node (node (node (lf 90117) (lf 1116982328255512604) (lf 90117) (lf 90117)) (node (lf 133603213631667) (lf 9298140907827865796680) (lf 133603213631667) (lf 133603213631667)) (node (lf 1549304248486510664) (lf 120958225186866) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 68727732084829)) (node (node (lf 9597722763) (lf 963880277192015888) (lf 9597722763) (lf 9597722763)) (node (lf 138001394393267) (lf 122605479329812) (lf 138001394393267) (lf 138001394393267)) (node (lf 1892581) (lf 9002857885863061717048) (lf 1892581) (lf 1892581)) (lf 3318163)) (node (node (lf 3691175955) (lf 138550948364346) (lf 3691175955) (lf 3691175955)) (node (lf 98531217785703672605851654) (lf 945864779774967878) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16040960235) (lf 3293509)) (node (node (lf 1826967) (lf 9298167905236374257692) (lf 1826967) (lf 1826967)) (node (lf 61028197556295) (lf 81373255860236) (lf 61028197556295) (lf 61028197556295)) (lf 16980549861) (lf 3277173))) (node (node (node (lf 1597575) (lf 837768497676632116) (lf 1597575) (lf 1597575)) (node (lf 64325524299797) (lf 1117012562409291866) (lf 64325524299797) (lf 64325524299797)) (node (lf 9224371956933029609626) (lf 115461338054716) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 139104664527069)) (node (node (lf 10537246853) (lf 119857237147676) (lf 10537246853) (lf 10537246853)) (node (lf 1548475) (lf 13288333382) (lf 1548475) (lf 1548475)) (lf 7852597349) (lf 3457297)) (node (node (lf 12550643867) (lf 136353804124246) (lf 12550643867) (lf 12550643867)) (node (lf 57729259987013) (lf 1004423677276291154) (lf 57729259987013) (lf 57729259987013)) (lf 16980484325) (lf 3539279)) (node (node (lf 1466531) (lf 981902372551442472) (lf 1466531) (lf 1466531)) (node (lf 1728595) (lf 882782498684698636) (lf 1728595) (lf 1728595)) (lf 16577880279) (lf 100066497421366))) (node (node (node (lf 1105927) (lf 1135017065582231587) (lf 1105927) (lf 1105927)) (node (lf 30239992635415) (lf 909801897895477256) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832853149) (lf 120959835799626) (lf 14832853149) (lf 14832853149)) (lf 115457138689183988937637950)) (node (node (lf 1224988445433233416) (lf 12080021550) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 516151) (lf 882796792805621798) (lf 516151) (lf 516151)) (lf 7986798631) (lf 3162407)) (node (node (lf 85837127663781805736280084) (lf 1116978477548240924) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 13490495625) (lf 7231754255613330292744) (lf 13490495625) (lf 13490495625)) (lf 1657395039200723048) (lf 3244381)) (node (node (lf 10994736874783047434250) (lf 819754095744565300) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14832787605) (lf 134150351650836) (lf 14832787605) (lf 14832787605)) (lf 113643749955257345633878072) (lf 1597486))) (node (node (node (lf 1122313) (lf 13422362640) (lf 1122313) (lf 1122313)) (node (lf 31339772813353) (lf 1062926485121916940) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827031) (lf 8707691956389057855526) (lf 1827031) (lf 1827031)) (lf 8658034801)) (node (node (lf 14161207443) (lf 12080513076) (lf 14161207443) (lf 14161207443)) (node (lf 1613893) (lf 1004418177973239864) (lf 1613893) (lf 1613893)) (lf 62129453998121) (lf 3408183)) (node (node (lf 8117414157133615890572) (lf 8264979100320919928860) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8634058124478159274122) (lf 120955406614536) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 9224480056519836713138) (lf 3211625)) (node (node (lf 61026049810471) (lf 1008906379606097974) (lf 61026049810471) (lf 61026049810471)) (node (lf 65426915254343) (lf 120957419880486) (lf 65426915254343) (lf 65426915254343)) (lf 8389615675) (lf 917539)))) (node (node (node (node (lf 155655) (lf 98960543219752) (lf 155655) (lf 155655)) (node (lf 8929061900174174208146) (lf 9298276015816687157320) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 67626206978123) (lf 103366441533496) (lf 67626206978123) (lf 67626206978123)) (lf 68727329366077)) (node (node (lf 11476787339) (lf 1117012562409111568) (lf 11476787339) (lf 11476787339)) (node (lf 138001260044443) (lf 1062930883168428052) (lf 138001260044443) (lf 138001260044443)) (node (lf 1876131) (lf 882808886963765308) (lf 1876131) (lf 1876131)) (lf 3211529)) (node (node (lf 12282159251) (lf 123158724870216) (lf 12282159251) (lf 12282159251)) (node (lf 127008023060679) (lf 1004423676470984774) (lf 127008023060679) (lf 127008023060679)) (lf 16846250187) (lf 3227975)) (node (node (lf 2214830097) (lf 98959536537640) (lf 2214830097) (lf 2214830097)) (node (lf 13893198023) (lf 97865930522636) (lf 13893198023) (lf 13893198023)) (lf 2023543) (lf 3449251))) (node (node (node (lf 1089541) (lf 98966986162228) (lf 1089541) (lf 1089541)) (node (lf 134702859460787) (lf 9298276029010826690656) (lf 134702859460787) (lf 134702859460787)) (node (lf 53332555816989) (lf 129754989428796) (lf 53332555816989) (lf 53332555816989)) (lf 9445872513900345000124)) (node (node (lf 1140973579) (lf 138548935098396) (lf 1140973579) (lf 1140973579)) (node (lf 12685107357) (lf 14093639762) (lf 12685107357) (lf 12685107357)) (lf 7852564549) (lf 3195157)) (node (node (lf 12550627467) (lf 138553095848026) (lf 12550627467) (lf 12550627467)) (node (lf 57729259986953) (lf 122610311200856) (lf 57729259986953) (lf 57729259986953)) (lf 7584211023) (lf 3277139)) (node (node (lf 88859811120682653817520134) (lf 1135030259721961512) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12470512451469747699730) (lf 8560280119092047478796) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 16577650871) (lf 10939072528))) (node (node (node (lf 4764852231) (lf 1117012562409111587) (lf 4764852231) (lf 4764852231)) (node (lf 93696104730989123407757334) (lf 122604674023432) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103322218653) (lf 15570108504) (lf 139103322218653) (lf 139103322218653)) (lf 2105567)) (node (node (lf 1204243) (lf 13825065006) (lf 1204243) (lf 1204243)) (node (lf 1515681) (lf 122606687289382) (lf 1515681) (lf 1515681)) (lf 15638257863) (lf 3162411)) (node (node (lf 121506572230805) (lf 1116978477548290076) (lf 121506572230805) (lf 121506572230805)) (node (lf 58829979639883) (lf 81372987424776) (lf 58829979639883) (lf 58829979639883)) (lf 7852679219) (lf 3408225)) (node (node (lf 1053944578863022218) (lf 837768494254080052) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16443482309) (lf 9002839851673342902292) (lf 16443482309) (lf 16443482309)) (lf 141303956283625) (lf 13087719478))) (node (node (node (lf 9740205138888510980100) (lf 15033171984) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416639157) (lf 1004396185324437524) (lf 12416639157) (lf 12416639157)) (node (lf 12987084341976450695256) (lf 7453331375972059414570) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 17249050849)) (node (node (lf 1220629) (lf 109963377180726) (lf 1220629) (lf 1220629)) (node (lf 11953940559313576148996) (lf 1004411581708681284) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 136904835915977) (lf 3522871)) (node (node (lf 221199) (lf 8043681221830785957916) (lf 221199) (lf 221199)) (node (lf 1663117) (lf 747672310840082440) (lf 1663117) (lf 1663117)) (lf 13724936103172250681444) (lf 3260781)) (node (node (lf 11142328850567594819598) (lf 9150593969139103825978) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 118211661586583) (lf 97867943788586) (lf 118211661586583) (lf 118211661586583)) (lf 16980599027) (lf 16644333688)))) (node (node (node (node (lf 1106053) (lf 113260637044776) (lf 1106053) (lf 1106053)) (node (lf 31339638579221) (lf 8265123247394833252438) (lf 31339638579221) (lf 31339638579221)) (node (lf 104576584825608357357961242) (lf 12348751928) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 114852675792889672121417788)) (node (node (lf 7453250302387237781643) (lf 1135043453861691408) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1126003273486385306) (lf 11409285162) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1892515) (lf 8117477222917199183932) (lf 1892515) (lf 1892515)) (lf 3326217)) (node (node (lf 14429905047) (lf 117661569302606) (lf 14429905047) (lf 14429905047)) (node (lf 127007486173319) (lf 111057050468426) (lf 127007486173319) (lf 127007486173319)) (lf 1941613) (lf 3195211)) (node (node (lf 15100813469) (lf 900818886352863272) (lf 15100813469) (lf 15100813469)) (node (lf 16040714383) (lf 108861046964236) (lf 16040714383) (lf 16040714383)) (lf 7986896983) (lf 3416479))) (node (node (node (lf 1409392645) (lf 981884785264377910) (lf 1409392645) (lf 1409392645)) (node (lf 134702591025301) (lf 14965997631) (lf 134702591025301) (lf 134702591025301)) (node (lf 1567305453124927516) (lf 13154058308) (lf 1567305453124927516) (lf 1567305453124927516)) (lf 1056891)) (node (node (lf 5301723147) (lf 12482723880) (lf 5301723147) (lf 5301723147)) (node (lf 12685058205) (lf 14764728412) (lf 12685058205) (lf 12685058205)) (lf 16443613413) (lf 3375389)) (node (node (lf 1286173) (lf 16643981424) (lf 1286173) (lf 1286173)) (node (lf 57730333745161) (lf 134155384815704) (lf 57730333745161) (lf 57730333745161)) (lf 16040943823) (lf 3211609)) (node (node (lf 126455045701766) (lf 927840484519739438) (lf 126455045701766) (lf 126455045701766)) (node (lf 14430134419) (lf 101165002326036) (lf 14430134419) (lf 14430134419)) (lf 66528306077753) (lf 136350381572112))) (node (node (node (lf 11208302727) (lf 136350381572208) (lf 11208302727) (lf 11208302727)) (node (lf 101717107859607) (lf 9396019212) (lf 101717107859607) (lf 101717107859607)) (node (lf 16980353181) (lf 129757136912476) (lf 16980353181) (lf 16980353181)) (lf 2023663)) (node (node (lf 5570224147) (lf 917550) (lf 5570224147) (lf 5570224147)) (node (lf 565315) (lf 882803389875388466) (lf 565315) (lf 565315)) (lf 16577781959) (lf 3359023)) (node (node (lf 121506840682645) (lf 7600869292068403839004) (lf 121506840682645) (lf 121506840682645)) (node (lf 12175328513094792527882) (lf 93467615510536) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16846332147) (lf 3514795)) (node (node (lf 12684976269) (lf 9298059832039456702516) (lf 12684976269) (lf 12684976269)) (node (lf 134155184259268) (lf 93469628776486) (lf 134155184259268) (lf 134155184259268)) (lf 1153058410315284712) (lf 13423370312))) (node (node (node (lf 109960357789828) (lf 810733698323546128) (lf 109960357789828) (lf 109960357789828)) (node (lf 1531963) (lf 1004410478975811604) (lf 1531963) (lf 1531963)) (node (lf 12987084341976450662432) (lf 9002839868166017318962) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 2105569)) (node (node (lf 10182836931262867980292) (lf 12214730806) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1876165) (lf 107758515585092) (lf 1876165) (lf 1876165)) (lf 128108541542600) (lf 3309885)) (node (node (lf 1319067) (lf 9298059818845317169180) (lf 1319067) (lf 1319067)) (node (lf 1810629) (lf 8560136001704948105224) (lf 1810629) (lf 1810629)) (lf 13724936103172250566708) (lf 3375473)) (node (node (lf 32439284424723) (lf 8043708267617806041160) (lf 32439284424723) (lf 32439284424723)) (node (lf 1108007568553853078) (lf 111062083518506) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 16846315739) (lf 89620666974236)))) (node (node (node (node (lf 1597573) (lf 138549404860456) (lf 1597573) (lf 1597573)) (node (lf 64324987412501) (lf 9150593984532266614870) (lf 64324987412501) (lf 64324987412501)) (node (lf 138003407855771) (lf 134152767569976) (lf 138003407855771) (lf 138003407855771)) (lf 141304224719085)) (node (node (lf 1206973497100812292) (lf 100066027552796) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 68723570860061) (lf 12617244732) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990851) (lf 891820484265033796) (lf 1990851) (lf 1990851)) (lf 3326221)) (node (node (lf 6107144219) (lf 136353267253326) (lf 6107144219) (lf 6107144219)) (node (lf 8486466154191170060422) (lf 1062960569982378058) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1639378441399517284) (lf 3342667)) (node (node (lf 352291) (lf 1135006070465789992) (lf 352291) (lf 352291)) (node (lf 1843407) (lf 120955675049996) (lf 1843407) (lf 1843407)) (lf 16712130803) (lf 3441023))) (node (node (node (lf 10000343173) (lf 1135007172595253302) (lf 10000343173) (lf 10000343173)) (node (lf 1098979476296319124) (lf 14966390792) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 123709890977949) (lf 134153572876356) (lf 123709890977949) (lf 123709890977949)) (lf 1007727)) (node (node (lf 13892706439) (lf 15033172008) (lf 13892706439) (lf 13892706439)) (node (lf 12685058205) (lf 15838576735) (lf 12685058205) (lf 12685058205)) (lf 7449944167) (lf 3408159)) (node (node (lf 33537050976269) (lf 900805692213231644) (lf 33537050976269) (lf 33537050976269)) (node (lf 15638012103) (lf 5460866824533992112136) (lf 15638012103) (lf 15638012103)) (lf 70926084186217) (lf 3359067)) (node (node (lf 57727112241161) (lf 1117015860944044078) (lf 57727112241161) (lf 57727112241161)) (node (lf 133605361344659) (lf 9932832788) (lf 133605361344659) (lf 133605361344659)) (lf 113643749955258445950943288) (lf 327715))) (node (node (node (lf 11208417415) (lf 376848) (lf 11208417415) (lf 11208417415)) (node (lf 1107986675685277846) (lf 945832893937762316) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 778327) (lf 134156257230956) (lf 778327) (lf 778327)) (lf 2105473)) (node (node (lf 10403094675) (lf 109963242962996) (lf 10403094675) (lf 10403094675)) (node (lf 1614019) (lf 97862910935090) (lf 1614019) (lf 1614019)) (lf 1908841) (lf 3522863)) (node (node (lf 8117288054694580748428) (lf 7379517370382741323804) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13893197963) (lf 107761266884616) (lf 13893197963) (lf 13893197963)) (lf 16577880243) (lf 3260771)) (node (node (lf 1941645) (lf 9298167918430513791028) (lf 1941645) (lf 1941645)) (node (lf 1098999269451923604) (lf 107763280150566) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 1153058410315186360) (lf 14631067738))) (node (node (node (lf 2885787659) (lf 1134992876326060048) (lf 2885787659) (lf 2885787659)) (node (lf 94905178124558541550665754) (lf 1004413777510744084) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942181) (lf 7748479288848530505784) (lf 942181) (lf 942181)) (lf 3219847)) (node (node (lf 12147990677) (lf 119859250413626) (lf 12147990677) (lf 12147990677)) (node (lf 56630687948871) (lf 1044942872669577284) (lf 56630687948871) (lf 56630687948871)) (lf 1925227) (lf 3178821)) (node (node (lf 1269911) (lf 981870488190664732) (lf 1269911) (lf 1269911)) (node (lf 1810573) (lf 8560199052099731406856) (lf 1810573) (lf 1810573)) (lf 16980582645) (lf 3506545)) (node (node (lf 92487031319405306755432466) (lf 9298122893429356281928) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 66526426882121) (lf 101167015591986) (lf 66526426882121) (lf 66526426882121)) (lf 16846119099) (lf 927831143905607708))))) (node (node (node (node (node (lf 155653) (lf 1135014318951071772) (lf 155653) (lf 155653)) (node (lf 6863008549520194945170) (lf 1008916275210747976) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1549304248956297288) (lf 127555295051826) (lf 1549304248956297288) (lf 1549304248956297288)) (lf 68727732019293)) (node (node (lf 10403029131) (lf 1008916274136809488) (lf 10403029131) (lf 10403029131)) (node (lf 102816351084699) (lf 990873288258060308) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925349) (lf 8707854095871248138296) (lf 1925349) (lf 1925349)) (lf 3326211)) (node (node (lf 5838659603) (lf 113263120072776) (lf 5838659603) (lf 5838659603)) (node (lf 98531217821732469624815622) (lf 1004418178912763974) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16846266603) (lf 3342661)) (node (node (lf 1826959) (lf 1116978477548830748) (lf 1826959) (lf 1826959)) (node (lf 43435743043599) (lf 7231790286609372577804) (lf 43435743043599) (lf 43435743043599)) (lf 16980549813) (lf 3309941))) (node (node (node (lf 1204363) (lf 981883685752750132) (lf 1204363) (lf 1204363)) (node (lf 101716973740181) (lf 9298276025712291807322) (lf 101716973740181) (lf 101716973740181)) (node (lf 9224371956382669815962) (lf 12617187388) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 139104664395965)) (node (node (lf 1155205) (lf 123155772080156) (lf 1155205) (lf 1155205)) (node (lf 12685107357) (lf 14966898758) (lf 12685107357) (lf 12685107357)) (lf 7047258181) (lf 3490065)) (node (node (lf 14698127515) (lf 138552827412566) (lf 14698127515) (lf 14698127515)) (node (lf 40136939708425) (lf 1044950569250971730) (lf 40136939708425) (lf 40136939708425)) (lf 16980484325) (lf 3162451)) (node (node (lf 1368103) (lf 1117010363385823272) (lf 1368103) (lf 1368103)) (node (lf 63227757748243) (lf 8117450174931155845132) (lf 63227757748243) (lf 63227757748243)) (lf 16577880247) (lf 1335312))) (node (node (node (lf 1543577607) (lf 1135017068199903304) (lf 1543577607) (lf 1543577607)) (node (lf 65424633258023) (lf 1004413776705437704) (lf 65424633258023) (lf 65424633258023)) (node (lf 1843421) (lf 127556905664586) (lf 1843421) (lf 1843421)) (lf 2105595)) (node (node (lf 1224996691971784716) (lf 12214255662) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 516143) (lf 1004410480183771174) (lf 516143) (lf 516143)) (lf 6912794663) (lf 3227943)) (node (node (lf 85837127663781805736280076) (lf 1134992876326158364) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15638012041) (lf 630578720528236552) (lf 15638012041) (lf 15638012041)) (lf 1657395039200706664) (lf 3277149)) (node (node (lf 10994736881380117200906) (lf 9297978767246163886132) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16443400389) (lf 6789203541226405904404) (lf 16443400389) (lf 16443400389)) (lf 136905775554793) (lf 12080930868))) (node (node (node (lf 22541129293831) (lf 13825064976) (lf 22541129293831) (lf 22541129293831)) (node (lf 66524279136309) (lf 9932890132) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827023) (lf 7305793449980110340134) (lf 1827023) (lf 1827023)) (lf 8658034785)) (node (node (lf 12013756563) (lf 136351522422836) (lf 12013756563) (lf 12013756563)) (node (lf 1459221259681833026) (lf 909830485197799484) (lf 1459221259681833026) (lf 1459221259681833026)) (lf 66527500509225) (lf 3424567)) (node (node (lf 270363) (lf 9150422815860589019164) (lf 270363) (lf 270363)) (node (lf 1663173) (lf 127552476479496) (lf 1663173) (lf 1663173)) (lf 2007157) (lf 3178861)) (node (node (lf 11142112669538808283150) (lf 9150593966940080570422) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 48934106488855) (lf 127554489745446) (lf 48934106488855) (lf 48934106488855)) (lf 8255332443) (lf 1335408)))) (node (node (node (node (lf 155659) (lf 100066497314856) (lf 155659) (lf 155659)) (node (lf 8929061901273685835922) (lf 8043744299713359953998) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133398212635) (lf 107764488110136) (lf 51133398212635) (lf 51133398212635)) (lf 68727329235005)) (node (node (lf 11476885643) (lf 1135026961187029008) (lf 11476885643) (lf 11476885643)) (node (lf 846779546229620890) (lf 1062972117538930708) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1925351) (lf 8117450201319434911804) (lf 1925351) (lf 1925351)) (lf 3227913)) (node (node (lf 14429642899) (lf 13422690376) (lf 14429642899) (lf 14429642899)) (node (lf 118210990497927) (lf 1044943972181205062) (lf 118210990497927) (lf 118210990497927)) (lf 16846250155) (lf 3260743)) (node (node (lf 6509830173) (lf 109955994992680) (lf 6509830173) (lf 6509830173)) (node (lf 16040714443) (lf 101164465455116) (lf 16040714443) (lf 16040714443)) (lf 8121147507) (lf 3187075))) (node (node (node (lf 872488965) (lf 98963563241524) (lf 872488965) (lf 872488965)) (node (lf 134702322573461) (lf 1135043453861691504) (lf 134702322573461) (lf 134702322573461)) (node (lf 68725718605853) (lf 134153036005436) (lf 68725718605853) (lf 68725718605853)) (lf 9445872513899808129212)) (node (node (lf 1140973575) (lf 376872) (lf 1140973575) (lf 1140973575)) (node (lf 16980091067) (lf 14966997074) (lf 16980091067) (lf 16980091067)) (lf 15906709733) (lf 3277077)) (node (node (lf 14698111115) (lf 15033303136) (lf 14698111115) (lf 14698111115)) (node (lf 57730333745221) (lf 127550328922200) (lf 57730333745221) (lf 57730333745221)) (lf 7584210991) (lf 3293523)) (node (node (lf 127005875298439) (lf 138546787516456) (lf 127005875298439) (lf 127005875298439)) (node (lf 12470512453668770955282) (lf 91269397528596) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 2039929) (lf 98966985670672))) (node (node (node (lf 4765048839) (lf 1135026965952036954) (lf 4765048839) (lf 4765048839)) (node (lf 101717107957927) (lf 1044909887320743944) (lf 101717107957927) (lf 101717107957927)) (node (lf 2072797) (lf 15838576728) (lf 2072797) (lf 2072797)) (lf 2056439)) (node (node (lf 1543675923) (lf 14362001454) (lf 1543675923) (lf 1543675923)) (node (lf 2105529) (lf 882798991828877354) (lf 2105529) (lf 2105529)) (lf 15638257831) (lf 3244331)) (node (node (lf 121506572230797) (lf 1134992876326207516) (lf 121506572230797) (lf 121506572230797)) (node (lf 50033081278475) (lf 6936642379230459625480) (lf 50033081278475) (lf 50033081278475)) (lf 7986896947) (lf 3440993)) (node (node (lf 1548459) (lf 8043681235024925491252) (lf 1548459) (lf 1548459)) (node (lf 14832672917) (lf 9002857866071852417044) (lf 14832672917) (lf 14832672917)) (lf 141303956283577) (lf 13087752250))) (node (node (node (lf 9740205152082650513412) (lf 917520) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16711622839) (lf 1004400583371014164) (lf 16711622839) (lf 16711622839)) (node (lf 12986944728738600517664) (lf 8117414162626811232298) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 2105597)) (node (node (lf 29139004465157) (lf 113261912113206) (lf 29139004465157) (lf 29139004465157)) (node (lf 1459221259480481796) (lf 909834883244310596) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 136904835899593) (lf 3359035)) (node (node (lf 188431) (lf 8265042150715703230492) (lf 188431) (lf 188431)) (node (lf 15906463941) (lf 7231970428395444469768) (lf 15906463941) (lf 15906463941)) (lf 13724936103172250681396) (lf 3309933)) (node (node (lf 1466419) (lf 9298167921729048674362) (lf 1466419) (lf 1466419)) (node (lf 1108007568553951430) (lf 101166478721066) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16980599019) (lf 16644595832)))) (node (node (node (node (lf 1138821) (lf 119857706909736) (lf 1138821) (lf 1138821)) (node (lf 64325255864371) (lf 981902374027870294) (lf 64325255864371) (lf 64325255864371)) (node (lf 104576584825608357357895706) (lf 120958627840056) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 139105067245805)) (node (node (lf 1155085) (lf 10469310492) (lf 1155085) (lf 1155085)) (node (lf 1548349) (lf 14966669354) (lf 1548349) (lf 1548349)) (node (lf 1990891) (lf 1044938474623008828) (lf 1990891) (lf 1990891)) (lf 3178765)) (node (node (lf 963870385950048390) (lf 119860592590926) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8486466157489772093634) (lf 122609103208522) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 68727060930667) (lf 3244363)) (node (node (lf 1843361) (lf 963869282075574312) (lf 1843361) (lf 1843361)) (node (lf 131405532717255) (lf 111060070252556) (lf 131405532717255) (lf 131405532717255)) (lf 7986896951) (lf 3506557))) (node (node (node (lf 4630618117) (lf 1008906383028650038) (lf 4630618117) (lf 4630618117)) (node (lf 134702859460757) (lf 666607518017028104) (lf 134702859460757) (lf 134702859460757)) (node (lf 1567320846287716380) (lf 120959433146436) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 1056887)) (node (node (lf 5301723143) (lf 13422362664) (lf 5301723143) (lf 5301723143)) (node (lf 1548445) (lf 14967079004) (lf 1548445) (lf 1548445)) (lf 16443547845) (lf 3391773)) (node (node (lf 15944730714125) (lf 16912449648) (lf 15944730714125) (lf 15944730714125)) (node (lf 13490512069) (lf 1062970465587028060) (lf 13490512069) (lf 13490512069)) (lf 16040911055) (lf 3227993)) (node (node (lf 1035927981061849222) (lf 1135006070465789998) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16309248211) (lf 103364025614356) (lf 16309248211) (lf 16309248211)) (lf 66528305946681) (lf 138549404860432))) (node (node (node (lf 13355786375) (lf 138549404860528) (lf 13355786375) (lf 13355786375)) (node (lf 135802102669479) (lf 14966423564) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826911) (lf 134155183489116) (lf 1826911) (lf 1826911)) (lf 2023647)) (node (node (lf 5570256915) (lf 16643981358) (lf 5570256915) (lf 5570256915)) (node (lf 581699) (lf 1004410480989077554) (lf 581699) (lf 581699)) (lf 16577781927) (lf 3440943)) (node (node (lf 121506572181645) (lf 8043591149838238384156) (lf 121506572181645) (lf 121506572181645)) (node (lf 12175328519691862294538) (lf 97865662087176) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 16443662547) (lf 3539297)) (node (node (lf 15906349227) (lf 7896134304032744914996) (lf 15906349227) (lf 15906349227)) (node (lf 120960373522580) (lf 97867675353126) (lf 120960373522580) (lf 120960373522580)) (lf 9445854497302812360888) (lf 13826023502))) (node (node (node (lf 109960357789828) (lf 900805692213133328) (lf 109960357789828) (lf 109960357789828)) (node (lf 33539064487979) (lf 891794096455729172) (lf 33539064487979) (lf 33539064487979)) (node (lf 1153045214564941984) (lf 9002857882564526833714) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3162371)) (node (node (lf 10537312403) (lf 136351656640566) (lf 10537312403) (lf 10537312403)) (node (lf 1613957) (lf 122608700555332) (lf 1613957) (lf 1613957)) (lf 1117020816129425608) (lf 3326269)) (node (node (lf 1319063) (lf 8043708243428550230044) (lf 1319063) (lf 1319063)) (node (lf 1941701) (lf 882780299661443080) (lf 1941701) (lf 1941701)) (lf 16712114419) (lf 3441009)) (node (node (lf 63225878470707) (lf 8043744296414825070664) (lf 63225878470707) (lf 63225878470707)) (node (lf 9076798001593970114710) (lf 11409227818) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16846315707) (lf 810737553593761820)))) (node (node (node (node (lf 1138823) (lf 109964249595950) (lf 1138823) (lf 1138823)) (node (lf 33538930286613) (lf 9298276023513268551766) (lf 33538930286613) (lf 33538930286613)) (node (lf 9224371956933029675210) (lf 107764756545596) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 141304224719069)) (node (node (lf 1206980094170578948) (lf 109961632350236) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 68723570810909) (lf 14966816828) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990819) (lf 1044942872669519940) (lf 1990819) (lf 1990819)) (lf 3375377)) (node (node (lf 3959644179) (lf 119861129461846) (lf 3959644179) (lf 3959644179)) (node (lf 8486466157489704943750) (lf 1099000918181838922) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16980484331) (lf 3359055)) (node (node (lf 417827) (lf 981894675969933352) (lf 417827) (lf 417827)) (node (lf 15101190345) (lf 127552744914956) (lf 15101190345) (lf 15101190345)) (lf 16712130791) (lf 3506559))) (node (node (node (lf 10000375941) (lf 981886984287633466) (lf 10000375941) (lf 10000375941)) (node (lf 1098981675319574676) (lf 882780300131205128) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1810651) (lf 13288276038) (lf 1810651) (lf 1810651)) (lf 1007679)) (node (node (lf 113259295359110) (lf 917544) (lf 113259295359110) (lf 113259295359110)) (node (lf 16980091061) (lf 15839518828) (lf 16980091061) (lf 16980091061)) (lf 7986815079) (lf 3473695)) (node (node (lf 51129237020685) (lf 981870486713860124) (lf 51129237020685) (lf 51129237020685)) (node (lf 13490512009) (lf 76974940848136) (lf 13490512009) (lf 13490512009)) (lf 13577380161132323242088) (lf 3391835)) (node (node (lf 57728185999369) (lf 136347495825454) (lf 57728185999369) (lf 57728185999369)) (node (lf 8929206034056095482002) (lf 120956211920916) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 113643749955258445950812216) (lf 1335336))) (node (node (node (lf 13355901063) (lf 12080021520) (lf 13355901063) (lf 13355901063)) (node (lf 1107986675685179542) (lf 1004418175020449804) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 778319) (lf 6567806593440074252326) (lf 778319) (lf 778319)) (lf 8658067577)) (node (node (lf 12013707411) (lf 117659824472116) (lf 12013707411) (lf 12013707411)) (node (lf 1630403) (lf 122607492595762) (lf 1630403) (lf 1630403)) (lf 62129454227497) (lf 3162419)) (node (node (lf 8117414157133615939732) (lf 9150404801462079504412) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15772377291) (lf 108860778528776) (lf 15772377291) (lf 15772377291)) (lf 16846315731) (lf 3309923)) (node (node (lf 15906349197) (lf 1135006070466281524) (lf 15906349197) (lf 15906349197)) (node (lf 134155184144532) (lf 108862791794726) (lf 134155184144532) (lf 134155184144532)) (lf 1153058410180968632) (lf 14631329882))) (node (node (node (lf 5033271307) (lf 98959536488464) (lf 5033271307) (lf 5033271307)) (node (lf 94905178124558541550600218) (lf 945837291984273428) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942183) (lf 8117414170323392626744) (lf 942183) (lf 942183)) (lf 3260675)) (node (node (lf 12147925125) (lf 123157785346106) (lf 12147925125) (lf 12147925125)) (node (lf 47834057990151) (lf 1062957271447494724) (lf 47834057990151) (lf 47834057990151)) (lf 7315742795) (lf 3195205)) (node (node (lf 1269903) (lf 9150566931048665137180) (lf 1269903) (lf 1269903)) (node (lf 1941645) (lf 1044909887320686600) (lf 1941645) (lf 1941645)) (lf 139104933028021) (lf 3539313)) (node (node (lf 102816619602099) (lf 8265123239698251857992) (lf 102816619602099) (lf 102816619602099)) (node (lf 66526963769417) (lf 103366038880306) (lf 66526963769417) (lf 66526963769417)) (lf 9298289549712696230074) (lf 981891931620196380))))) (node (node (node (node (node (lf 548869) (lf 98959536488483) (lf 548869) (lf 548869)) (node (lf 8929061901273753084066) (lf 9150593976835685220424) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1794139) (lf 129754318340146) (lf 1794139) (lf 1794139)) (lf 70926889558109)) (node (node (lf 11476770955) (lf 1117002666804314128) (lf 11476770955) (lf 11476770955)) (node (lf 138001260109995) (lf 1004423673115541524) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990885) (lf 9003002001051137835064) (lf 1990885) (lf 1990885)) (lf 3350935)) (node (node (lf 5838659591) (lf 117661166649416) (lf 5838659591) (lf 5838659591)) (node (lf 98531217821735768159698950) (lf 122608834773062) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16040943819) (lf 3162439)) (node (node (lf 999887088542466190) (lf 1134992876326748188) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 12322920488879339945998) (lf 91268860657676) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 16443547829) (lf 3252619))) (node (node (node (lf 1597587) (lf 1008905283517022260) (lf 1597587) (lf 1597587)) (node (lf 134702591025331) (lf 1117015860944175200) (lf 134702591025331) (lf 134702591025331)) (node (lf 1810525) (lf 120958896275516) (lf 1810525) (lf 1810525)) (lf 9445872513900345131228)) (node (node (lf 1286285) (lf 10469900316) (lf 1286285) (lf 1286285)) (node (lf 16980091067) (lf 13556768842) (lf 16980091067) (lf 16980091067)) (lf 7852630117) (lf 3522833)) (node (node (lf 12550627475) (lf 123159932829786) (lf 12550627475) (lf 12550627475)) (node (lf 57730333745223) (lf 1062964968028889170) (lf 57730333745223) (lf 57730333745223)) (lf 1941733) (lf 3195219)) (node (node (lf 30239724216359) (lf 1008926169741606952) (lf 30239724216359) (lf 30239724216359)) (node (lf 12470512453668972421186) (lf 8560172032700990390284) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 16577781975) (lf 1597456))) (node (node (node (lf 2617319431) (lf 1135020366734786638) (lf 2617319431) (lf 2617319431)) (node (lf 65424633159703) (lf 1004418174752014344) (lf 65424633159703) (lf 65424633159703)) (node (lf 16980386013) (lf 14093582418) (lf 16980386013) (lf 16980386013)) (lf 2105591)) (node (node (lf 1224996691971784712) (lf 12482723886) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1548473) (lf 909818390569893926) (lf 1548473) (lf 1548473)) (lf 16040927463) (lf 3309863)) (node (node (lf 86322065875085) (lf 810733698323693596) (lf 86322065875085) (lf 86322065875085)) (node (lf 1044945627757707400) (lf 8117197971152999383048) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1990771) (lf 3318163)) (node (node (lf 12550758539) (lf 7379535397975390371892) (lf 12550758539) (lf 12550758539)) (node (lf 14161584277) (lf 6936777493816350752788) (lf 14161584277) (lf 14161584277)) (lf 136905775554745) (lf 13087703092))) (node (node (node (lf 22541129293829) (lf 14362001424) (lf 22541129293829) (lf 22541129293829)) (node (lf 66524279136297) (lf 14966489108) (lf 66524279136297) (lf 66524279136297)) (node (lf 1843297) (lf 6936804527508742930474) (lf 1843297) (lf 1843297)) (lf 8657969249)) (node (node (lf 14161240211) (lf 138550545711156) (lf 14161240211) (lf 14161240211)) (node (lf 1459205866317692932) (lf 990895278490615868) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 108807751488355205487820872) (lf 3473719)) (node (node (lf 270351) (lf 7600959364060951412764) (lf 270351) (lf 270351)) (node (lf 1810635) (lf 129751499767816) (lf 1810635) (lf 1810635)) (lf 68727329415221) (lf 3195245)) (node (node (lf 11142328850567594852390) (lf 9298276005921082507318) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 47834326425623) (lf 129753513033766) (lf 47834326425623) (lf 47834326425623)) (lf 8255332411) (lf 917571)))) (node (node (node (node (lf 286739) (lf 102265520603176) (lf 286739) (lf 286739)) (node (lf 1482805) (lf 8265105228598277226574) (lf 1482805) (lf 1482805)) (node (lf 50033349713947) (lf 108863999754296) (lf 50033349713947) (lf 50033349713947)) (lf 68726792364093)) (node (node (lf 13624369291) (lf 1117015860944044048) (lf 13624369291) (lf 13624369291)) (node (lf 1126003273486450858) (lf 1099000914557960212) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1990887) (lf 8560172059089269456956) (lf 1990887) (lf 1990887)) (lf 3260681)) (node (node (lf 12282159239) (lf 136352864600136) (lf 12282159239) (lf 12282159239)) (node (lf 127008023109831) (lf 1062958370959122502) (lf 127008023109831) (lf 127008023109831)) (lf 15772246187) (lf 3293511)) (node (node (lf 6509830161) (lf 113254932529192) (lf 6509830161) (lf 6509830161)) (node (lf 16040714439) (lf 103363488743436) (lf 16040714439) (lf 16040714439)) (lf 8121147479) (lf 3219847))) (node (node (node (lf 1409359877) (lf 837769597188259894) (lf 1409359877) (lf 1409359877)) (node (lf 103916265447573) (lf 1826879) (lf 103916265447573) (lf 103916265447573)) (node (lf 68725987057693) (lf 108864805060676) (lf 68725987057693) (lf 68725987057693)) (lf 9335178535360133824700)) (node (node (lf 3154255887) (lf 12080021544) (lf 3154255887) (lf 3154255887)) (node (lf 139100906021021) (lf 778328) (lf 139100906021021) (lf 139100906021021)) (lf 16443580645) (lf 3293461)) (node (node (lf 14698373275) (lf 136354475212896) (lf 14698373275) (lf 14698373275)) (node (lf 48933166948361) (lf 129749620613208) (lf 48933166948361) (lf 48933166948361)) (lf 7449927727) (lf 3424599)) (node (node (lf 100066766635142) (lf 1135043453861691432) (lf 100066766635142) (lf 100066766635142)) (node (lf 14698602707) (lf 93468420816916) (lf 14698602707) (lf 14698602707)) (lf 70926621122649) (lf 100066497314832))) (node (node (node (lf 9597689991) (lf 1117015860944044067) (lf 9597689991) (lf 9597689991)) (node (lf 101717107957911) (lf 1062924286098661384) (lf 101717107957911) (lf 101717107957911)) (node (lf 1810589) (lf 16375513176) (lf 1810589) (lf 1810589)) (lf 2056431)) (node (node (lf 3422724115) (lf 14630469678) (lf 3422724115) (lf 3422724115)) (node (lf 2105505) (lf 1062942977796333610) (lf 2105505) (lf 2105505)) (lf 16040911047) (lf 3309867)) (node (node (lf 88521223348365) (lf 6715425576528734748700) (lf 88521223348365) (lf 88521223348365)) (node (lf 12175328519692063694914) (lf 8117233999950018412552) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 7718199347) (lf 3473761)) (node (node (lf 1400973) (lf 8265042163909842763828) (lf 1400973) (lf 1400973)) (node (lf 16443482261) (lf 8117450179329202356244) (lf 16443482261) (lf 16443482261)) (lf 136905641238713) (lf 13422362659))) (node (node (node (lf 9195012228) (lf 16643981328) (lf 9195012228) (lf 9195012228)) (node (lf 16711622837) (lf 1004406080929234964) (lf 16711622837) (lf 16711622837)) (node (lf 106390194929471084095537184) (lf 1044928579018358826) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 17249018081)) (node (node (lf 1243008891726479364) (lf 117659958689846) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1646789) (lf 1004413780731969604) (lf 1646789) (lf 1646789)) (lf 1117020816129425608) (lf 3506491)) (node (node (lf 778255) (lf 900805694897848348) (lf 778255) (lf 778255)) (node (lf 15906611403) (lf 846751502642413576) (lf 15906611403) (lf 15906611403)) (lf 13724918087124272316468) (lf 3342701)) (node (node (lf 32439284441139) (lf 9298276008120105762874) (lf 32439284441139) (lf 32439284441139)) (node (lf 999917328870719638) (lf 103365502009386) (lf 999917328870719638) (lf 999917328870719638)) (lf 16980599003) (lf 16912769148)))) (node (node (node (node (lf 1204357) (lf 123156241842216) (lf 1204357) (lf 1204357)) (node (lf 33538661834773) (lf 9150566962934502342742) (lf 33538661834773) (lf 33538661834773)) (node (lf 138003542139035) (lf 127555697705016) (lf 138003542139035) (lf 138003542139035)) (lf 139105067245789)) (node (node (lf 15944059559947) (lf 10469359644) (lf 15944059559947) (lf 15944059559947)) (node (lf 33539064504349) (lf 14966734898) (lf 33539064504349) (lf 33539064504349)) (node (lf 1925315) (lf 8560280145480326545468) (lf 1925315) (lf 1925315)) (lf 3244301)) (node (node (lf 1269787) (lf 123159127523406) (lf 1269787) (lf 1269787)) (node (lf 7896134315035445444742) (lf 990902975072010314) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 68727060930661) (lf 3260747)) (node (node (lf 1335331) (lf 1008905279020367912) (lf 1335331) (lf 1335331)) (node (lf 8781650092016033906830) (lf 115458116829196) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 7986798647) (lf 3359103))) (node (node (node (lf 4630683653) (lf 100066497790006) (lf 4630683653) (lf 4630683653)) (node (lf 846777897163571348) (lf 1004384089891045384) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1567320846489067548) (lf 127556503011396) (lf 1567320846489067548) (lf 1567320846489067548)) (lf 1056879)) (node (node (lf 5301985295) (lf 14362001448) (lf 5301985295) (lf 5301985295)) (node (lf 2072765) (lf 15570108511) (lf 2072765) (lf 2072765)) (lf 1099008067021611204) (lf 3490077)) (node (node (lf 51129237069837) (lf 138555109113976) (lf 51129237069837) (lf 51129237069837)) (node (lf 128106595147973) (lf 1062977062656868447) (lf 128106595147973) (lf 128106595147973)) (lf 131407344877774) (lf 3277145)) (node (node (lf 31338833174537) (lf 1117002666804314158) (lf 31338833174537) (lf 31338833174537)) (node (lf 14698569875) (lf 107762072190996) (lf 14698569875) (lf 14698569875)) (lf 70926621024345) (lf 10940022812))) (node (node (node (lf 11208351879) (lf 10469212176) (lf 11208351879) (lf 11208351879)) (node (lf 828762948696850582) (lf 882782499154460684) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 794719) (lf 129757942218856) (lf 794719) (lf 794719)) (lf 1958111)) (node (node (lf 5570453523) (lf 16912449582) (lf 5570453523) (lf 5570453523)) (node (lf 614467) (lf 1004411580500721714) (lf 614467) (lf 614467)) (lf 15503777959) (lf 3457327)) (node (node (lf 121508719730837) (lf 8264952078723155656732) (lf 121508719730837) (lf 121508719730837)) (node (lf 99740291233317385788735498) (lf 101164197019656) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16443662515) (lf 3162467)) (node (node (lf 1548429) (lf 8265123228703135580212) (lf 1548429) (lf 1548429)) (node (lf 134155184259220) (lf 101166210285606) (lf 134155184259220) (lf 134155184259220)) (lf 1153058410315284664) (lf 14362632278))) (node (node (node (lf 13422895238) (lf 1008892084880637968) (lf 13422895238) (lf 13422895238)) (node (lf 32439015923739) (lf 1004411578487455764) (lf 32439015923739) (lf 32439015923739)) (node (lf 843877) (lf 7231970454783723536440) (lf 843877) (lf 843877)) (lf 3187075)) (node (node (lf 12147925139) (lf 138550679928886) (lf 12147925139) (lf 12147925139)) (node (lf 1630279) (lf 990899676537126980) (lf 1630279) (lf 1630279)) (lf 136355080093896) (lf 3350935)) (node (node (lf 1319055) (lf 8265069172313467502620) (lf 1319055) (lf 1319055)) (node (lf 1613965) (lf 8560172030501967134728) (lf 1613965) (lf 1613965)) (lf 16980549875) (lf 3457393)) (node (node (lf 63225878437907) (lf 8265105225299742343240) (lf 63225878437907) (lf 63225878437907)) (node (lf 53332287348809) (lf 120957688315946) (lf 53332287348809) (lf 53332287348809)) (lf 16846250203) (lf 819744752848519196)))) (node (node (node (node (lf 1204359) (lf 113262784528430) (lf 1204359) (lf 1204359)) (node (lf 64325524332597) (lf 1008926170815397978) (lf 64325524332597) (lf 64325524332597)) (node (lf 8191345281055680184474) (lf 108864268189756) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 141304224719037)) (node (node (lf 10537246859) (lf 113260167282716) (lf 10537246859) (lf 10537246859)) (node (lf 1423171021246464028) (lf 13154115652) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 8929278100447367282850) (lf 1044943972181147718) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408145)) (node (node (lf 10537361555) (lf 123159664394326) (lf 10537361555) (lf 10537361555)) (node (lf 1646665) (lf 122609640079442) (lf 1646665) (lf 1646665)) (lf 16980484331) (lf 3457359)) (node (node (lf 1368227) (lf 1008916274136809512) (lf 1368227) (lf 1368227)) (node (lf 1843401) (lf 134149814779916) (lf 1843401) (lf 1843401)) (lf 16712130775) (lf 3539327))) (node (node (node (lf 13221666949) (lf 1008908582051905594) (lf 13221666949) (lf 13221666949)) (node (lf 1098981675520925844) (lf 1004410478170505224) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 16980353243) (lf 127556637229126) (lf 16980353243) (lf 16980353243)) (lf 974959)) (node (node (lf 9346855575561) (lf 16643981352) (lf 9346855575561) (lf 9346855575561)) (node (lf 16980091037) (lf 16375513183) (lf 16980091037) (lf 16980091037)) (lf 7047274567) (lf 3490079)) (node (node (lf 51131384569877) (lf 1008892084880736284) (lf 51131384569877) (lf 51131384569877)) (node (lf 128106595147913) (lf 6789032397843495747592) (lf 128106595147913) (lf 128106595147913)) (lf 1657386792662171752) (lf 3490139)) (node (node (lf 1400875) (lf 1135043453861691438) (lf 1400875) (lf 1400875)) (node (lf 14832787653) (lf 127553281785876) (lf 14832787653) (lf 14832787653)) (lf 113643491687329514818043960) (lf 548904))) (node (node (node (lf 13356032135) (lf 12214255632) (lf 13356032135) (lf 13356032135)) (node (lf 1107986125593821334) (lf 122604942458892) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1843423) (lf 6936804525309719674918) (lf 1843423) (lf 1843423)) (lf 8658067569)) (node (node (lf 14161191059) (lf 119858847760436) (lf 14161191059) (lf 14161191059)) (node (lf 1663171) (lf 1004423675128807474) (lf 1663171) (lf 1663171)) (lf 66528037642313) (lf 3227955)) (node (node (lf 8117414157133615939724) (lf 9297978754052024352796) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14698504331) (lf 111059801817096) (lf 14698504331) (lf 14698504331)) (lf 16846315699) (lf 3342691)) (node (node (lf 129754989936780) (lf 9150422830154240180278) (lf 129754989936780) (lf 129754989936780)) (node (lf 48934106587207) (lf 111061815083046) (lf 48934106587207) (lf 48934106587207)) (lf 2056315) (lf 15033720928))) (node (node (node (lf 2885902347) (lf 109955994943504) (lf 2885902347) (lf 2885902347)) (node (lf 103916399648939) (lf 1004418175557320724) (lf 103916399648939) (lf 103916399648939)) (node (lf 942187) (lf 8560136028093227171896) (lf 942187) (lf 942187)) (lf 3285391)) (node (node (lf 810733704834072708) (lf 12483166266) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 98531217821735768226848834) (lf 1099000917779185732) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 7315742763) (lf 3227973)) (node (node (lf 1826971) (lf 1008892085954936860) (lf 1826971) (lf 1826971)) (node (lf 1062970471896088716) (lf 8560280116893024223240) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 16712114405) (lf 3178869)) (node (node (lf 133603213615283) (lf 981894677446475848) (lf 133603213615283) (lf 133603213615283)) (node (lf 12691900407449987498056) (lf 107764085456946) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 2072701) (lf 1008895937198424092))))))
set_option maxRecDepth 524288 in
private def p22377 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e7c321475d8f3a190a3adc79b0c851d663cb864289031d6c24047578eb21202360c75709011afe3ae848082e31afc0b846bd8d7a05c235cc6c102e11a1635c817080231a14008467d8cfa004233cc679002119d633a80108d6b063422b84710e961e4c35a811902861e442f186110e921e64376821b04f70b0413d427d858209f2209c45908250fa622d83e8871311741c4435185ae0d421aac2d706a90d3e16b834e875b0b641d6446f88ae11ba235c45708d511b622b846c9aa7067c6a94d79831e34aa69ac5011a69347e2b08d1e99c70b4c6714d038326340a67ec2d519f90e5e2328396883b118420e436385be0d8a658c1a3196106d60cf81b48363067c0d84cb3834232ca102c1a3040908260d18208877b0b841de41af833e06ba18dc2dd06350fd623183f487e7118c1f943f188c60fc2106c1a30419081e0d182068417068c10541cb8342072a18ec2dd06390c6616e8318862b0b7418a431785ba0c5a1f6c46307d90fbe23183ee88eb117c23a442588c21092210c4610841107e230841e884711842114d6385ba358a670c46319c1058e0d181629aef00ec6aa80fe9aeb00dc1754d7381e634bc1754d7181a235626b7c4af09e235b624785888dcb1e2c3724d6b8ade0bac6b4c7030f09359e0678d589acb014c02f83469ac7017c26b831c85d70b4c1754447888e11d26b0c11902852d3e25684f4968f17c4147447388ae11ca5a0c74d0f131e2c3c44b3b96822d1c09f814116752d1e5a7813b168d2d3626684f096832d345a0813d16e1357e0298d5d807601ba6adc6470c9a189a6acc2d3006e03c469782ea9aaf118c2d3830b07e51b4637b86d08047006c011806e9aab007c0374d5380a606d26a8c4d509a219620fcc19d03f1353e2f882909a9b13fc0cd8cf299b319b416846918e8e1a423afc19f099a06c2369c0af058614b43338d070a861a1e66c86d28a9b02bc0f544c389861534122848103561a1c3af4d4b8be20a4a6a4c12302bd351e25284e88d031a0445d4d4587be100a6a1c19b00f6071264fc347071e0c7264dcc9f193a0cac64d4d41995e0d1a64fc331064a327a69fc331094a0baa1c6c38d06c534f632686450bb534ee32f86109a7300d41764d378aa6155c1474d35833602040e24d338aaa0f52176c4a905d919de25484ff05a6066c03d80350ced1c0e3a387028d5f1d1c3574d3185a604f46718cff1a5f1c14358c6f70d6132d6246848f0bf91b3626b8cb48d8b19cc0ca82d08d0322b442c88bd05461efc3dd84570cce063c08184710d02048c0978895085622e2340c45710b2063c45e86670f761efc15188ad020611c434084270526073c0e886a3118210bc44a819102bd1a8e336862c8d0317c42fd88c1085222e2081c18f0cce115c29682c5015e09cc3a4874f0f321de435c86d30f2e1a8c3bb8d2d03d6031406385410a8606fc260804700f600b427f84a1038a1b3c36687470f0e1a043ac86c5002212040d581030b2a05c432181170bbe0a4a696c52d058a02bc0f44d2b88ae199c2384cf7894e33da694c2dd08ca118c18e4d278b92174432c4d258102070a36ec78d0db9348e60681b717b5348661c84a71875347e07483bc84930b0c1244d1d8d161bf2174c03105d1346e3cc86d29a331d2c68bc7930d6905b62c8816c9a2b199c22b852b0712344e2a18cd90e3917ae2f685eb093d344628385368367067c0d94cb5833e32d2687c1d905a13436257857b09e1342e25785cf09e1342629685429a0f14b40d381ea9a0b0afc31747518ea61d420b6c2c3034e14b40f5816d0495340e22f844908e9340623085fb0cb1058e2b080e9041105860b0817302c533ce2408cf30a3533fe10d80cf01e533f6262804d06091a2e3c7868a8bbb0d1403945d98bba191c2ec4cfb8c12146a67cc7070df50b9616982e499ef182c28d4cf5890233ce3b2878d0ead33c6304857099df0b4c1764ced89fe1462675c2e90a36339e37f87698f0e1da2365cce70d9519fe33f87830ae119de0e286cb0cee1bec1764ce98b56044c12d47118e22339e3c686fa99cb007400a807099c712ac01b82ec99c316ac08983f099bf0b642a480d107591a7e30880c70f221e4c34f46ad8ee21ab235dc1710e7a1e4c35d4cdd813a1c443c6869480f317142e5865880ef01e40098076999b1b0c07f476189fa146a361c0db01b2061a318c4e90ec21b0a317c62f0c8a18c2656c05d00511b260d1822d1959001e003800319991a1e34386c88e1f1d1c3874cdb8c86150c3cb8cd98f321dca66bc78d0e211c1e33b87068ec31e343b04cd589fe13f45f94cd38f1a1b2a668c60f0a35333e3848712999313fc664472b8cfe1caa181c4bf06051d8e274867b8cf61d8a384c67b0e11333627e835299970cec2794cc98eca146a663c7110f1a1d92662c65f0a851c6625784b118751a0e34187188dbf1b7c661c7870d99330626084e8997f001c00283aa997b1d3c65dc7790d4532e60868111005132de087810b005132d602f81b49967022c0e54cb1844a03741044caf86360e6418e4cad81ba155c1044cab82ea05ec0af4ca98246080c1464ca782ee05f40af4b7986460cc41968b78994b32946538ca918593296652821f04223022654c21517f9329e6058ca5983608645fd42e785a60b9a651cca3194a00b45c14ca59696328e01780331679) (q (ReplayFast.packedGroup 6 0x3440784e778e0e1bec17546cb8d960baa73ac0dd041939ce72086870a9939c6024806c9cdf12542c44e6d80f6026a735c50f0122072a734c4ff0d81399e28083529ccb1cac3864e6387be248a730c45d016e05c272fc54b1ca9397619082ea9cb712fc17f4e59810214041aa4e5780fa027272ac5b10add394e0748561041939462ab82069c9f01ec04e4e4d89fe350a725c32f05d5392619584bf00920c12723c54f01ae0eaa722c8e111bf237c21488e69c87014c0d74e418a5a150271fc2c10bc61d62707c17702fa383a4e3c95113a60a6c4e343f587720fd22adc55f0ab538f62f186129b9337241a34dd1816e37426dec7510dee11c40b284149a6310a42f08661031a36f414e8d309a3b011c018806d1a3a0b9a656c18701c632b271dc12f0bf6108271cc6690af6175a71bc66f0bad11262248e358cde363a719c1190bc609ea718c5a904bd38be330842908e138b63378d889bdf063c6f74e2b831e11ca2e0c5990212092a29ec74d0e9e1e243bb85c10c7e14f2712c92f12160fec48f45bd8b7a389250ec3fd115126be26f89ae93f728744fd83f9140210a450549fb92d210bc4fd4a1d87fa0fdc50b8429143938a629587589c4f044c1fa48ab885222aa6d4c5e11b5138964838e2387f2243a2dec3fd07ee248a073c58f0b79038e07380e3030d38861fc88a09c3f0ebc1f64e1d868a13da6cfc0b91b3d377e1578dde9bc7048c6a744f98eb2378a27bc4f7090613e265eccbd01891af635e80c49c370ebc1f84e139c2604a41024e198966162270bc0470355384e0b18e13040d38560c68dbc8d6f1adc0a14e138abe1082708c03b00e11c7e38f874e8557029c1558d489c1f029c0ac46eb82121baa706c0dd0409382e08983f29a6334c430846eb88b60b042cc81ef0492190e37586429b5319846d44e079c0e0ebc32684209c130b8416f841e9c0f0ebc20f83f106be32e2702c74908e1379e295869d0d4a1c743bd8de69c07007c07f4dc980c6031a35bc6b70ddd1ad621786b4870f0e241c384bf1b920d52700c11d04f537fe04d8dfd8d361c126fdc67b0df937e62fc81c9052537de01d8df599fe01ba6f9cd3108dd10ee092843b02bd37b60e38dec9be31134351473d8e7a1d2a6f7c0b1018937b610080288e5f04643974deb8a5a341c6f4c6870a81047e08f812100511cbe14d872e9bcf0e2419385429bcb04940af46bd99761af26f1c7730a81378633984749b03138c0348d809bbf048c6a54ddd823e03d40ae4ddb8c8e1934316476f8d361dba6ecc0a70a5235240af862d024217b46ebc1cb03bd37566dd8d789ba7168c32c4dd18a620e1a6e7c5f50522156e2ad86589b9b14c40f44dcb832235226e4c6830d7d371e01a809c9b8b01540384dc38a1a072a6e0c5f9052536fe0ca84478cd6111a675c0af0a5a33aa0fcc29b03f136f6217866108e136ee3a7877719761d2468d80af0a5a34242a681bb018d1cbe2f1827c87d31d6c39783e89b7304946d04d919b221502051c0a301f2056a69fc6671a7e35e26dbc349070d36d665e84729b67346c34e4db1996e09726d7c0b70711165e2fd842483f3178c08c82c1085e19840c684570e921d2c3768d170f0609f413d8143028a184c308879300f613fc2a580cf0a321d9466986dd0d82070c0fc85970a5e1d626ccc52b1b3136b602981b29b570d6420f4da99a7e11c26d3c4cd0365369629583869b47135c18d4da186b2108a6cdc18d1b35367e1ad80929b3b346c0f446378ef6150a2a2c12f0bf6108a29fc5450c6e14fa6cdcd791a3205126ccc0b1070d365e29582f9071136560268d938cea1bea6c8cd8b08e5363e0c984749b1b11c46c5c7510ef5362622284749b0f138c6844d858a6207aa6c1c4cd1aa536060638d7f8efa150a6bec72b0e0135ee2f084129ad703cc006809c9a7f184c698c7830e9534966bc8cbd018d33fe0278051030d33ee25684f099e305c43ae4ceb818a15043bec6a70ef932be00e806e8f3f12ac6b5479d895a2d323cdc42707b91e6618483f28de31bc43aa479781d2158410547938c22129c309438d85be0e323c8c2d319d5130e0cc84c282db099c0b6478f805e03c23c6c4a719e11e2e2538cfa888f117c2234787806234fa2a6c2c50a990bb616982ec85d30b4c1744779806e34c23a9c5011a490c0e16a83028e8f00dc67f41e9858a07a20e2c19b0389070e0cd81c286af0b5c1ab447188ae11c217fc2d505fd0c1616a830484970b0c12541ab833206aa0f5c2c503d5079616281e486a70b5c1a941e7858a079a0fdc19d03f51cfe16e8cae8df300dc17343ab85b20eaa180c2d506010c1e16a8306874f0b641d343a985b20ea2208c4590821105622c8414870f11741c346b98df21ae2378c6f90de11bae37c86ea8db71be436d46a78df21a9a0b8c75302e11ade3a986b68e431d4c39046f78ea61cfa352c7530d49004637b80108deb1bdc37a469b8dee1a6a349c6f70d251ce63a387388d331d1c34c472d8e8e1cb23bbc7790eed1c7e3bc871e8daf1de436b472f8f161cba3c1c7930f211cf63c9873c8eb31e643ac46858f321a1239dc7990e751c763cc871c8ddb1e6437646e18f321b823b8c7710f051d163b887448e6f1dc439b47438f0e1d0a38ac7870e291a5e3c386968e671e3c39946c18f1a1b0233ac78d0ce91c963c687248c87) (ReplayFast.packedGroup 6 0x32c7118d5901de15ec69889109a3f03ac2318461084e10ac1ea80ef0aaa032c1de4b398aae1622599cd2f01e52cc652a813d15692c661138b1896532ad409f8a9c963b2a5c10b8a9c9633155c1268209003e06ba585c4091d3e39fa583c6851c092c1600082ea96030cf45654af980a625d2570c3bd07b12b7e177834695a31a2c3554acb88c611943354a8f91c22a1e1fc88dc94db118c23085b9142f0f7c50b4a478136076c52a4a4588c21194044836293f30c9c1918af48f171c1c67e476b83361284734409b81360da45338abd01363aec55c8a9506ce2ad44fc8aa1078e2ab4558876b07a22b023b5c4a10b6215243c5876b0d6527e65588683158200d427f807b09420cb43c882eb0cee1bec38282730e4a1a6c766809d152e10b474683c91559212e6fd8d468d6718242b5468385a61e2c6738d388c0f009407f46038e0a1a6c73644bd80a601ba25ac0dd01fd0fa614b8e8e820f37ec17541059d8a33ba04dc10514ce0f0c55c809b157a12840838aa909fa12d41e68ac115420fa4558832d0f22182c0e68a9c896b0414207c3cf14cd050e19882e8820f00d41e68aa0815b0b0c2c887588137041453383cd157202b404d84a5154102b601a8aa08137041453384bd0e0a0f3425a86fb15421c043b8872515721a6c1e782d30786109c22a8a9715822ab45178aa9033a035c2a78e8d00fa103c00883ab013a026c056810703161a1455886b30b62050c10c856e897b0f346778aa0896b0f3455c8eb5079e07441f4c46308ca2a845608aad15522a5416984a5006a1524677819b0a021bec36084c1097e29b219ccdfd05d5041604a817902fe12d40828a8702b60f745478ab90c96117c32a8a830ba616c4303833905de075219cc333064e28dc19c8a7683ab25c42158a06820b12d455a81d50c060fa41e38ab90c9619542e98105078e181c204868305de12f2341c333064e291c19c8b048c0f117c23184611442285c17783f70979041622a846114662ccc58f840910961a0c08243e9956a12d40ea8603078e2ae430384a30b622c7c2a48ab913f22b2c26083e893f312fc1f4c3e90d0713f41ba8b308c0f117c231846116662ca420486071d7a284a303c46308c20fe41fe82ef13e9180e55c8b1d0c0e180c2d88b148c0f192c32a85d28c072ae458a82ef097a0ccc1938a4506722c0225ec45f08c6281c71189f8897736d406343e988120b5c73f87170d061cac35f800f07590416204854909460b5c73f87170d061dc439586bf0ad60e9c1d684bb097a12fc3018607020a0fa233ec2d70da2035c33e41d5954212d455a8ab9158207542d88ab083ab29fc0ea4acb88c611945658d63160d2a3601d807580a601d253fc4c1097e29ee231846514db2a446b18aa483ab00d425282d308c611840ea8b1d19de1bec66b8a6d07a60b8468f8ae1033a1b0427e8501167207445684a6f88c611847514a6d88c6118423f85471cfe3a8c59441d5806a129467786fb0e021dc40ea83d294d7037410541d5894a118c23082e11a3e037c1de85470ad6182430684a505a62aa455e8a97153a0674360850103aa2a5225acab915be2a1c53d807d096a2a3453583c514e6129401a8cef0e0a1a6c04e814103b229ba535c37507a91b462048e8c896b01f455c84a109fa12d453f83c514e600d467786fb0e0a1bfc66b869b1cf912d627e82d71572102473f871b0e2e335c368872b0df61d947468d3914da29cc25a8af914d612843b0860f039a29ba57cc5571572128432586551c9a1d8413985ff0c1e29bc11582070b1209b42ed4adf95720f441e48ec9152a01ec0cd8ecf16562c8c58c8af905b21404252803519de1bec3828cd30e4a3b2c7668adf01ae153c1d580110d820f7c02184b91a522c2a767cab907a20f247648a95155214047678af1081239fc38d87170da21cac7468ad51d963b32767c501094a00d467786fb19ae39fc5564ecd8aae0374116820a9d9709cc6a14ec987a202540e8837e9d8f050404e4ec58e0a1a6c04e49799c9e37f41764975807201ba17cc40912ea25e417c896a8cfb1cac33e4ec38e220bb2760c33d0cd5337666e83548673118c23283388cff19fc380433980aa0ce418b4ebf8e020b9a75ec2ef07f627f2078c0f10e093aee23084651d7302442878362816b155c10540b3816602d433a4eb7814e057a722c45f08c2391275ac46308c2363a759c46308c2119418a8317091a00741b1492b8ca2192c294862c9147228c7598927085e24aa759c42b085a24c26e6c0b71b993ac612e82069d5f0634756cea508e13aae69780ee9d531ccc37e4df18a5237c2753c6671af23a966c585429d47037c1de4d8f85c2347a335c055062d112e335844b1b1d3a162fd812f0525368e27e84a91d0922ae02f8da29147228c45588a49d430cb425285b9037213a272ac4a31ca939fe03e8e7e9d3f11fc1d64e9d89960c6274dc5b109cd3a6613f820a9d2f01f427e83529d2b17c43144e178982385a749c24d041103c635880f09c4f16ac7134e91838e04ac1464e8f853615c2746c0d70a9e0eb2745c00d03f51dae3b8876a9d1310241d64e87867613ba742ccef19ce1462741cd7d07553a0622d83aa80e300e40384e7d8ed239f23c5c4ff0f1539fe20483549cfb0d5404e842d0ec139ee03e83528edf02743b787608d9f1b3c34c8e4e9cf3))) (q (ReplayFast.packedGroup 6 0x3c8e07d8eea9e4305d423a4f1f86f61f3a78ec2a905253c6e15b85290d453c66292849e9be30adc6f84ed385523b4a782c1fd1e0a0a42750c04d1d4123ee2f085e311f50c46188806095c310f45704f1781be0f4a78ac7971d9a0f524b0c29912c13c4e74989009be710bc6f94f11838e024a787c0b50f2e0f62786c08d1e053c2e24984990a6d3c264998f0912591ad61fc8a87124a23e435a88a09e130fe44904c958aae08224e9c3b307e127364e989cf08522732645cc8b065a0ccc5b64c8b991e0cbc5b94b6f992a322c1988b6e9e0714240e54e25963e16f2639c21718e52f266418bc9043631c22dec5bd1c49170e77185c2993f155c7814643993e133c1a3408588b6190a041c0850106061a783c013002a02f2765cd8b1d953c160bd825a9e073b841ec4e8385c23a0a780c1131dc2097a5a2c331168938ce71985be9dff0fe44774efd834e170277dc4c709e53be624784950a6d043e12d8259021e06ca77bc3b107e13bd617783dc9de70c241f64ef1876a0d6420e4eef807a03fa776c1fd05213bae22781609dd3067c0d182589347131c27846b788760a6c08c86b68a6b14d44d14ee787623b961f883ed02220c62771c2e105ba0fb2770c1a305c2158424f4c3f987e0c9461b46358ac20f622e1ccb907e516fe2e186350b7d3b7e1d883ec9dbb02f40c34e3d869237426f9cdf31c79190e2f086429db719942394ed9804a007c05e4ed78226097a76ac6490ca6174a769c20d0475190e16185990c861702768c173084119e634586789d9f199c2394ecb8cce11aa64dc6e504952dd664d8b749d930cc41958c2e9d8b1b0c08a4ebd8cae194c12f8285030d161e2c382f385e612da643c60f0c16321a300c6010eb13a8626283069d3f044c12e4e7f81ca39fa74cc4450f9d3a4e33086b49d1f016c0da4e8d84563a62744c79704bd3a0e1d980289ce7017c0d94b7980b639ca5bacb7d16f22dd273fc281041539f621e83af07a51c3e029805104bd1b1e363870f19f939ce12981b4987b30f47398b5b06422d72739c329065e30ba61ecb6118660c9461e4e69805e2d6a730c0dd0411397607183bc867f0cfc02a8e9c9c970d1403b4b41968211ca719c7890ee9388e27e87908cfb067433e438d8a0e0e323c8c4a90f212c8e2d18b229c2f01ec76346b3894e1aca705c03719dd381601a8e5c9b5310a46d44dfb8a5a39ca35ac2990d69378625482e494bf131c52f488d831e223217cc4a505f136e62608ea09b6b00d46774d4789521d8269fc2c51cc1028e22780a29a0f0b146834d398376385a1fac5a307e910ee14d8e328327064c21d4d29888636e268fc2d31a711d4e0cd8752828712940a14b3180f6070e27f81c2965712ac7254b23893a126c65c8029061a0fca58fc5ab1c152c6626384c90cb12c562178d3e849316441244ae388e21c7c1c44a6d84422da218bc05d062d297e28184ad093d292e02c818694672eec10b8c008fb3156c10547d78fae1f6424f40e787f2039a518c7430e5128564dd80af111d268e299849e911b02bc65e8d78911702c429583888f9f06546f047878cd2174a35dc19105a118f62c085d88b6f14ac75344e7831e38ba073c66501cd100e10d8a9685f30c8c6ba404b94f605e40bf84db00960f1420184e714be2c7c04d80eb0796056c26d809b165604f4231846108ca0bbc1b282f91629139e02583c509ce16dc1e58b228b6f29ec1ef8a7b00960c9c23182ef120d139e53d83270806012c27383df084e118c0bc817f0c7a16dc1e8815a8c7b0f7c22f846308c20bbc4fa842b13ed16de177896889cf109c53d83270806012c1e2817902fe136c52e809b027a03ac0ad82ef1139100e1bb804a870b0344744404b95620e1426d804b14ce0f2453d8aa115220bdc2018d5f068d100e5338a7b15220b545468a97155a100c1ef854f01ae3a0a25ec725075510461ef8e4688071e1c51d438589b6012c04d8a550096299c54886c9049a2a6453d84db0096299c1e48a910d9209341b58ab10caa192c2ed8aad155229b4204816b879e2ad2025c04b156102ce1138208812f03440678ad880972a4404b805300c62a8453d89f9094a00dc17587010e6e1c1435886fb0e0e100c1ef80b3009610142dc816b155a2c641e083e70196356458e830383ae2cc20b5cae300de005c1f3404b954200dc53d89f9094a0bac38286b107be02cc1f283f9009502ce07780cb07ce2ab2025caa114f627e4252803705d61bf433d8a7f09ce199c04b86fb0e0e2a44230818d016605ac0258303070a02c4208842f085622342bd888a882311c425e87490e761042059c18d00c6115405984710e921d3c39d8cbb018e12f408d84130c7a1a1225ec46110d102ce075842707aa02cc1f3440394f629fc2318461060a100c200800b009616dc077818d097a10ac4d184e1142912f623184710e9e32ec063886687cf118c23082fd8aaa0ef2059c0170979025e53d82f709b60d1c55089f9094a00dc17587050d261ac437d8a910c96117c231865508c211944838909120a242c3e78d1f1a52025c06580d1019e2c7c56c8e230aae176c2c08e92812f0bf416a845501de02cc33a818d02360d3435d8a3314962c7c03583e7012e1af235dc45507ca0f7c51886bb082134a622f890b08c224242318907006e0bac38286b10aca0f042aa83bd1656) (q (ReplayFast.packedGroup 6 0x102472c41ab898a06aa426c0af031e0312402c18f197a11c23fec7fd109a2012801c18f1b19400622e87d49fff144c2a04ffd82e60b427fdcf471e96183c79c4ff38936122416d82e107aa3fcc1e94ff9831e3642428c19105723362426c84d10a13fde15b862e9feb009c16d801b05c20f541e9858101fd2136215884c909314ac6c848019c2a3a4c0fc47fd8ffa10b421788488ffb200421487fc9fe703ec2c44f2987fa3ca27f8c59f1dc536ce6f78db31b993fbe7f78bc304322ec27f7c21704463022788c12b1e21023e04783629bd710f46f545058a06141432c4edd81063b72780c30b0b563c027f6c2991b513fae2938521093d3fa615d81609cdf12147374fe781d233824e9c59f13a53d0632986490bb530e67a08c39094230da7f2cc4b0b66313a7e9c6711fa53d567aa88ba9fc7167c2d582709d2b19b474a4fe1977e085c60243b985ba0c2c08683f10772127a7efcc170b62306a745c2751d1607126b9c0371ae52cce0678b329fbb167c1f8473d82361cf27edc18d085611c27cacfad1ef93b6e0c78eda9daf16ac76b484b8662212c0a146cf8d9e39321d2c0471f290b6602482d90e0e19d41d28e489f2b06dc0364d2b9f2a1c3218cc38b0631051608c829b02891cf60c6842b1a561cf42094d339a661622763c07d1d8d374e2318dd2876f156c10640c982520edc20f40c38186059c064441588e21cf420a4fd98be21a8a6c5cd8b1af13e9e3388fa69b3b36743b94fd7834e02bc296854d1b66031a7eac26b1c0d3f4e1368fd18b42176a752c52d0cce3a947154fcf891a1254105810e9d8b3b140c34f49894a3d227e6c48d090a13c27e5c493091613c27e4cb1f1bc6381a7e3c5a104b53f1625884cb066e13d27e1c11f02b13f061c5833e9f7f00cc09d809c9f7b13fc28d4dfd9bfa0b9a7ddc19b00f619d27dcc46308ca0cdc7044fb794de0f4a6ffcdff05d13ed60ec837e9f670f7c724441b899a342a1d6c5490759105e20d841707a93ec605786bc9f5f167c1f64fad8afe15d424f4fab858e304a704c4cb062904b60968e089f530ebc20f4fa784da1aea7d2c12f0bf60a423ccc59f0f313826094802886c30ebc7048e1f07de19342d3817b1972127c1b084248b2f04bc2cb45f78be617dc24f4f9f89563e7a7ccc4c90b46127a001c45d08b2000a02cc059063914067cc8f9c86af117422c80810a020d5a7d1c45d08b2116c22b8a1306122842786cf971e1a3e6a001c70b0e0e1c5437d835100060baa7c9c45d08b23e4a7d0c3c314b535f66be82ea9f3f0bac6be8f9d8a92116422d83a69463116422d85491f3628c41d34f9b88b2115c30484309f331c943984f9788ba116427e834e9cb7117422d8e5a9f2b1cdc2004f9380fa0d42219c13d1f1e28c42194f91827a10ca7c7c45908b603441d44f8d86a23c3666b8740823b0124180407f99a601fc0e2811d0ce90d5627e8354816f02dc7864ec98b42196261fc05f1f192d765ae8ec9187d3e3626b831896bb2d945ad832316b93e2e034885c9f13169c1f94f878aba156432c4f85899a06d27c1c5530aa21962778c5f31de1361605b8d849f0314c40d3854c9eff16742cd849e9e33147c78c42b38ce209bc1594f7d8b3e174a159c2b30d753dee2758f7a9c57199c7154f7b89da17aa7bcc6690c4d1a1e2708663015e34243438d069b8b0cf46e24f778b3e0fca1ddc3bb08493dd629680af1b013dce26986589ee32c642774f2789be2662719c4df1c663c9a17ec3dd05fa0f52793c6631e4d3c362988dd11e1a07aa7b7c55704193db6322864d0bad3dae228862e9e53198c7944e8982262c7c6708de31d113da62f788689ecf16143174f2d9b9a3744786c7210db1012e0258ab89def12b424685051a4e13c2757c6671d5d3b7e4d5842d127d38162548e049d3f144c7964e738b463bda704c5a31dbd36be2988dae965700c45954e078b563a7a6f1c4d71ce50fd608683f4855f0abc6f14cad85ba32b26f5ce091c0d37661628dea88a7114c6ec4d419e1a3502321cf0d0c853cae7958ece93ff13842728a0513fe10ac4b74f65989606e45f0446f8cca11ba301c60305d52f8e0dc8be29ec7131c25884f29e033c046704537898e14da7b0c309163d3cfe0298f3e9ebf05ec2104f5d8e861bfa3c5c78b0df53cce79988b49eb72cec0a08f4c9eb304ec5df4f4b9e962d8a7abc4d1036136363338d8d0a813d5645f83f9116d3d4e2d8854b006a1e7a634c4fd09fe31a27a8cc1916ce06dc5f34f479e8e2d9a63fcc5f037631fa645c4cf071e14da5b7cc8b16dd399e0408e669e9f06dc5f44f4d973a06ec5c34f4b98a206ec5f14f49895631626d1c0311b452f7e62281bb17bd3d1e5f381bb18ad364e0ce80cf0102364a7a2cf4316ca2d440dc8b569e873d0c0de81b717c93d0e5eb81bb182d3d0625484a518ad3cfe26881b29e7b00c43cf4f3b986e2f6c0dd8b5a9e732d6461481bb17b13cde2638f35895a13ca756c6671d593cce45d83fd117d34465fc81bb17a50e561ca8d109e6300dc3cf4f2f806a00b45ad4f2d89523482795c6671d493ca676784df1d493c9e26f85429b17362c29f4d918cce3642786c2dd05b60d1a397c0e907b11bc670a86f10e5d3b4e769823e968312cc59c40e78cca0fe45a080e68caf195c28481cb1e1a022c0c341ab809a06aa792c0fb02c1) (ReplayFast.packedGroup 6 0x1f940f181a30342064c5a387c10a5a090c0ef8095046a22343d887a90f560a5c75784e10f5a207c3d94235834208d40f181a303262d1c3e084271e3618bc2f7875b0b0a15ec30982970f521fcc3438802846b08d40f181a30342064c5a3883f0ffe20d414b8277104d08d60f181a30342064c5a387b7046a210441b8297105609de13587a4846b1edc3ee81e3034606840c98b470f92068c010819f00323b5c24c806f1f9608d43d887ab052e3d1413587ac846b1ef433387c10042124c6dd8d791c5605042de87f106ee35020f1c2350fa2078c0c987f70fba1f043d788370cce20346dd84711fb6109c3e9883283c7068c0d08193168e1f040cf81e30f8a203a0f1c19f03c62f62121c5290325078e22487d10fba068c5fe87c103c2078c22b82c504ee07bc3ed82428fbb063c0c687a88fb719943338853103e20aa3e8c235106a1f040cf88170f8b069c5ec42358042006424c806f1f9608d43de47a58326068c3d2444983261f0422487f3102e206429686670f5634b436c8d1b0ea21dcc6bc8fdb0a82109c40a85130bde1a8a224c7df034606840c98b470f82112442087b10a5a199c6968d1b0ee63ffc3e844498042006403781a116a61f040d1848b033e124c0d084491a2213c440f84990fb6069c62e81ef0f891f6e3fb829710411f460d081df0326067c249837b0c5e1fa43e88d0d1a211f460d08b528f4b161411c427d8a5a199c6f48d2c838309ec0e0827c8cf31f845fe44998346067c24c425784b2095c13cc647049305d416841938fde1f9412487e903261f7c13c87a48ce7029c26142798f8214b4330819f015e063c6dd8d791c2a38bc2138673012a33ac06285130d4a3fec3bd82788ce71f6c3db84c383223792124c1930fbe1f040d087ab1032206c0c7852d0492203c33987f3032219e444684c31b1919e62138429102a049475b46738bc6068414d842f02322c546cd84c38a2602540ef42498f421f040d18197034209240818e150fe512661368d34889306845f741938326215440d87fd092e0e7c42286790713138c5b241938916124c22481930ffa0e2411a41938042006424b87f50325125e245849307130e7c27941939032197c3d584490ce606840c987f30712077c28987c1103214b41cf83750736150440888130ef6125c3908dae8713062c3e0852d015e0254062869d0e3a0e7c1bb839b1022204c24b83888327206432f87dd101e178c05381928383070426141938fba1f0440c852d08be0b1424e84990342064c0ef88150bfa144c22c839b1e1613e42c5865888931ef4224881d073e1f42224c6c50042006403787eb103e09b43e287c1033e0a7422487f7034e2d423f5c021003201bc7e587e50fd613845b24c8f9eca304a5f0c19f1f562dce0db8be096db124c2784a0989c2150a11ac19f046a3d1241ec44d1ecd207e0d1826f103d2096333852b1afe37ba13cc4db0a850916177837e848709e4121824519e1207e2c08238903b01a43d247fd804200643fac39f00e51fc60cf87ed9e9a2cf23f4c021003201ba3f0c21b18591f760d181a104911f5e3398d028fab029c0ef47d38bde3c6a237c18d085e11ba3e6c64d0c8e0a847fe82908f97006c2bd864d1ef61e1a3e3ca0912da10b44fe47a7806e1e9a3e1c59d09b11e9e75582ea8eb71fe441f842b107919e640d87b500d22112309c7f5104e10ac41245e989fe00c43c8449b885e184a24bc49716da0cac6474497864a0c8c5b9449189c63a92244c4ab05d5112e1cb83a0882b02c425d42e18ce20ad435d42df8b42097216ec64f1e390b6e33c806c855f1c947234249854a403211ac2c71e71045e14d8d60804f0a3414781730c8a0b42011c1170829006e802802705b6006c16e82df05c21e9c0118ee307de191c326817508ea10741e983d5049203fc2c2823504661ff480a8c1484930b843d382db00460f547f880fb1fe6008c16e82e11c4e126c0138209055e0924161c26110a109260118ff10fda112c16e82e100460fbc3d38ee30ca60b7c0c083970faa1174326841d0202162c71386650f961f743e387cd058617a40f782490dca1d6c29887c288970b74170802307de05d43d38ee30c8e11d43f043fb84c63bf2011c02320221e9c2258ff50fc21fb41fd839f0fa5112e3d384890fc2112c7f944898f4e38d43f040238f4e0b6c17083d309121f4c80887e91fea064415a867105b60b7401144898936122424b849107ee1f5a3f4c3f90fd91b7e2a786de8f73101475482e68f4f11143f4881d0fc21ee421382db05ba0fdc40f834700c61e9c0c78d790e9e32ec06380b1015e1fc240fc3f70fa5207622287e109b61ee421387a71d4e14b42db83f70fe3207c1cc881c8f7340443dc82dd1dc6194c16f82e107de06041cb817b0c9a109480b82c30b163fc422684450fc21fb43ee87d520021fc433285e11fb61fa4714874880470b442e78023068d1ee622787b8a02f0b741708e270f95405613082d0a02716842eb5011892e1244244849b0fad34be69782e6a01f05fc32c4d358b42096236fc0d704ea07ec36f8d349b6b335c37d8db4a01b048c14650099b76040a802c023200a122416d849105ba40242798b74a01706ec5f05009a00a1f4a803c3cf06fd40161cf87e90fc2401471587a6a00b199c16e82db068e136c3a787770a8614ac1cc87d4997b)))) (q (q (ReplayFast.packedGroup 6 0x33ca2c6cab9009615060dd8a3a89f32b641ef8ad6897f2aa42048aac892f299c201c403158110d67db83dc882b118c2308409142d1036023804914f5102e2518ac087cb15242a58af11d6a2b521f1c0a702c1092613587cd1e0a096c3228248870f19c41248fc6869b0054657432b807237d2182cde3163d0bb648d83f912250b662a584a70c1613fc2b8877f19a61b74745427d8956182433f82ec848f0834104822b1d0907063db810d07dd06ae25785cf1671065e0b185968043255c21689d6803300640c9802105622022026c59f0bad00860268019103600840c9839b056a0a8c40b832b0fe504de333854280ff02bc3de404d856e064a010c7c10fca1fa40108387009a063c05786670a5a1c8c38e86db0d4e1d243b98d2d03d6031c0628e2b1c82150c023802d09fe128419981bb0a361db4348806c809b1f94010838704fa1fa40c787c10cce115c2968d991116013403f8d8d1b22102c206824680ff1f041f2834b069a0b5c0578197026e35e43de888d0b6e1d240168049094212fc39d851b19e61d942f2807f05b2104a09bc7c107ca063c215840b081a06ac6f7813719761d3c76741ab85ae063c3e080af0cce115c2968193052a0b140d58ea51d9e105425087491b7600b40248d1b0dda1d6436781c103d506ae17b866708ae1f0429682c50346067c182854319b61dec3b9858b07c634fc68d8101035607aa182c4a1097e0c9c00c87610eca1db43b387070d3219ec72784e900020fe418243e5869a063c05786670a5a34b46d986d91a361d4435287731fb6031c7208543005a12843b7424785ee1f0429682c50346067c6fd854109f21dec2c583e31a7e04040d5c24704be0fcc4184137831e1f04057866708ae14b41628def0d7a1a746f383e51a361d6400c81eb048e06aa026c3870fca008413e8d990fd21f04333852d026e1b643bd8d2d1c82150c250804c84fb09f40c941378f82064c09b827d856e211a09bc18f015e1a9406280c70cce1d442388e2b08ae0b146cc888b00fa0ca424b83e502e204dc21a874119ae0d5472c827c892f02bc29684970ee6346c69681eb1cb2333c67e44978a5a39042a18355199e39221c3c02103260adc3da404d9cb2335c66440218fd2013424b87a90fbe008474987b0809b00643f487e5031e199c3e0804d19d602bc29685410ef61a94063802d0ee6346c3908d8d085e064c14a8da91b2237ec22b82b50fc21fac71f888b0e360f8c19481aa809b01343e0818f0cce38546dd819305460ac4404832b9d26203a026c7c10a5a02bc33387eb0fde18dc3e080af0a5a063c3f786d903d634b428a85170cce115c02687230d4e031c06281bb008e1e84377404d8f8202bc29687ef0db207ac69685150a2e199c22b82c5032e366444582d7010201342c681bb06561bbc6f7888d0d3a10a43028759070e16542c981aa8b1b1f0436c8d2d1b32020416b888b015e14b40f584c10a2a145c0c7866708ae0b140cb84150f7a0c9c2148605003239641c3875d0e2616343b146ef8dde064c14a87c1058a065c01681bb0d9e393c2f186950eba01fc0e047ef8a2a063c3a886a50e4238bc06380c5005a366403e8cdc8fd7064c15a87fa8fd3006474c88168fc3064c15187f88fbf0a8c0c9471b9ba236bc6e68f810652396438d86931ce11f760c1818500c1017602e8a4a8fb713b427580728fa704bc2fd82a91dd91f460d28d51099a012a3e4c0bb00511f16226862e8f7b063c69247b787da2c7c2d182088d8f10e423a81751c3506ae36381aa8f6700bc03647af899e3dca00dc01b1fd51eb600d8f188f57006c7ca47a580363eb22fbc01b0bed0d8600d83608f47006c7cc412d803604b23b5c01b1f85047e00d811e8ceb006c7bd45eb80363dfa29ac01b1b61127e00d8dec8927006c29a448b8036297a0fac01b0bd507ce00d8cb68353006c65c4029803600a2039c01b093d019e22782aa80cb2a3c472401983260b1c00c81a9033e2f5c032819300ce0ac43d5882080cf00640d4819f17ae019413487ab107101960c9826304ce0ac447240198346067c69a87c90352067c5eb801904c600860c982b10f5900660c981d90352068c010819f0342006424982630ed62f4c5ea8be700ca01cc1a28343067a3d945f28bdb03ea2f72032c19f034206a45e9807b032607645f381a317aa065c7a28b5109160194033833b06822f845ee8d2305620a8c16a8e0510461bec0f986748ed7064c0eb81a9033e2e1a0fac4bf05aa381437d8cd30ed607d472644938352067c5eb41a983520ac40c9448b8916124c27941a983260b1c3e081a703261eac3d781a903720ad415b87f7106e20ec2968e99106a08d62178ea683531eac3e081a70f5e1e8c410819303b21e940d481a30042065c0cf81a1003208d47a28073092e1fdc60c8bed17f62e3403d809905de303417686770df607c433a4497856a064a11ac49709b61f040d38193106a0ad415182b70fee08d4749883a8f57068c0cf8019004201bc7a2848b1a6a2db23d2c1d703251d6e6888b528d6b06e45fc4449831a112213bc48704ed0eee01a82e683c7166c0f1412982520eea309c43d1de1126633286b488a72b841ee44498cc237ca13bc48f193d090e15f845283c7123c773419383c6064c0c8866d08a508d63e0883f0f62203c42086d3105d078e0c98dbf0fbe) (q (ReplayFast.packedGroup 6 0x10d477f88f48ca3118c0bf82ef084e118418182fd019612fc75a858d063e2bd456e8a83042603c601b80f105cd0c0e25f83c914de123c32a80750c96175c18144f9842a2b0225fcab102fe109c17783d507a601d40c1865509f2096c7668aad07be117c2318461123e2474214842b097e24944508ebb1bbd13e60bf842705de0f541e984f915220c7c3648d83155a2a8454b8a3b082200c43958ebe89f30bbc18f84f915620f6c55644f9884e0f4c1ea8ab10e0e1bec386872b00ea19540c181a504ba1b2417b865109f22b5456c82e505ce11ec65f46518e1a1cac2088aac86070c0c278431d89960c722c6c075153105fe03a817f153115061ef83db1cca391a274c45f08c616f20bfc0750caa192c558817f0a82163427b84e90bad163655880750caa117c231858d1c7216f22c6c45f08c2151e484890b085224422a0c593154905fe32a80750c96118c22f8ab102f216f42eb85811c72109c0bf8461114639140ad8a6704262a5c6c784f586ee0f52274c32107a22a8221ac0750c9619542c085d6860712bc18143e7807603fa181c427090e12c421a41dd8b7a2ac20aec4cd09e501d60ee8aa106ea0f9c18181dd154205742748a67084e0f5c75a8a97019e2b0436782f505de2af43c6878500ea1abc3c78a3a83bb0c0c1f3815d034a109c17184350a8e2b0453d8ab109560c8417287010ee215c430681dd15390f9e0ae81a50ca2192c1f385410aca1f4402587190b9e2a8417784f48a830f9c2138aa109d20f5c1d183ac89d32ac40ae81a514f60bbc1e38a8d155a28ec1ef83290b190f9e17183e706062b040ee8eb5152e086454e41dd82ba06941718427060610d453d8ab106422b0425582e50e021dc42a384e9157218dc2d886b303ba2af2274c15d034a0b8c2138435090e29ec5588321158212ac17287010ee2151c5a685ad0d66076455e441594fe3a6a181c15d034a0c0a1f3c15d034a109c1e983038836012a0c2c13d1ae50576548815d0a8206145588415154213a455c8acb154a0c8425282e50df61c1c1ed8aad07ce032c1e48a67084e1e9c1818b28882b05742a08acb154a06141e28aad07be16341938ab906ca173c20a8aa88b1b118c23089f506ca12fa2a0ca9102ba061422f846308c228ec0238ab10a822a841e883c514ce2ab4068802f0b7a15ec2e788a315721634099833300da2b440774541956228ec548815d030a117c23185411572173c2de4541865e150468e46278b9e13da2c9c46308ca3822274c1850b9e057427b441588be118c23083df081210541fe8a12898b27e4231846515ea2bac199866b147d07560ea8a0082bb0b1c0ae419981361b6a0aec18502ba16b40cc8ab914fe2a44177831f15422ac425282e50df61bf4383867b09d215042628a67079200ec55683db00de015455244c585de109c07584c507aa3ad458e44c585de0c7c2628eb50b250576163862703322ae40c286511be239bc0ae80eb0792026c52386bd08c22a7452a8abd148a183c25f89a88d7b117c2318461153a2ac452a8abd1e12291430784e1097e28920aecab9084e117c0bc817f08c2299c0ae86bd16521afc377842912fe13844c046ef931213844c346bf92f613844be46bd884e117c2308b29128a24fc353c4291279189e0cc8ab905de0c7c0c2820f0466089c5338593884e2a8454b8b29094a0b9401b8b32898b0bbc18f842714ce2a845568b2901a203ce01b8d2f01e50666177831f030a109c231846103320bf40658a67154200dc37c87050d6213141078231165203ca262c2c705de06142e78427033212bc4958d32833313140ed8198898b06141e482ef063e2a4455e8aa1155a2ac425482e50df61c1c24bc3db08062a921edc3df19f90e160538eee833306141e482ef063e0cec0cc8a91157a2a945508a55155a2ac468f83df0f1506660c282330b9e12bc685848f0a5216220c2c4c5092e0e1417b83db033212b4213845f08ca006472587dd03b60da41d083d3086a0c7c75a80df091e151c27885ad030a05fc0e881d9012600a40158ac115422a5c54e82190f3d13163cd849786ea06621d6c46108c6125c6c78aac870b2a9420183da86ab0d5400683ac83330e143258651084e189c1ed846308c22b045488abd14ce129c35e81990c121a9c2c98aa9098a0b5c35f870308062a943778aa1078e2ab425f8ab107be2862377c2e506422ac2201c46308ca132c201459395822af430486bd094e164c552833b1d65164e35381990b251b6e0eb8a54870b0f6c0758ac115222af425381990c121a9c367838515521b6c552859385aa164a36dc4271dea3aca1c2cac10d9e066455e84c507091b3e2a4854b0c0a2ab2262c46308ca12e42628aa508070cec18a438585ae1a9c56084a70d7e1b04396877f070a1e345568eb508051a9e27e84ff15523aec54a427d8a9609f2348c5ad09ed102e2b8847f19ed0f6e55c869106ee0f6c533840b14fe2b0435386bd15420b4c0e781db152a353455e46bd8a8e15245378aac8d4f18340eb8a9c87b72a84560842701d60f6c2ca8eb50e0a2a5c358874703ae2ca2348c4270ca2192c22f846302f205fc32a84610c6e0bbc5608a55013604f4075815b06ea189c55e86091306174c4fd8ab08c6f109c5608aa114aa026c075877907b6181675a8a968bcb137c27189428b2b12947054593898a) (ReplayFast.packedGroup 6 0x25e57a809700d603c618f8076812f025c03b806a8197123c24384f2812f032c22f8465122e032c04b8aff07ca01ac0258075156a192c22f865508c20d1419e8ab90ba62bac25185b1109e03c4510834b06ce2bba078c2d50ade1dfc3c286c10e720bec1ff40cb812e01ac325865501960d142e940cb80d60d1406540d388c6119417640cb812e2bfc1f2804b08ca2ae425185b10ade1e0433d84151236025c57f8ab90b6221bc035806300ea02c43de409781962a82035c075156a01ac53383cf00d6299c51d8ab101a6025c0258075156a2b0436785b5079a3cf4550406b94762ac40698075156a03ac03580f107823ad42078ac081e328ec04b8ab100d605e455c8aa1005e03ac069804b155a05fc0688d7103f21aa423d858d097901ae51d802f1562034c04b804b00ea2ad419f8aad1cf21aa435587070e4a1a2c39983a500d603c20fdc6cf1e6105e60258075156a2a8425283311ae22ab41e08eb51582090454b4097956228ec0fd8075156a025c078c3cb1581025e54c80d303f60eb40bc83ab055e0fa40258075156a0c0c5608a6715420f041138097155a16340bf8d590d52129438380f0855f0bbc0bc83ab009601d455a83e906062b041e08227155a05fc54b82af0d510fa61198ac08757012c22f846300c907ee54c83ad02f2012c22f846300ca2a641d58225045e03ac36780d3009601d455a845f079a03ec2018a9715422a7406b803116561e7c25586fb0e021b74392877103f6391c1f483f911490eae36784350aca0f640258a67155a00bc068817f0d521abc3928785075639541ef8aa51f722ae2207c40f152d10d603a8ab507860efc0698605081f299c1208aa0881b121c278440380ea2ad455683c314cd05e62d684030b9e034c0258ac10d9e10345338f3d02f22a82206c6cf01a6012c79883411541100e069864b0caa174c03a8ab507822ae402583cb15422ab420784a51ae10eb6069804b0c9619541d684e90ba6160446d43ad9532136c069804b00ea2ad427483ad089e100c13789d112a214ac75744038096117c13789ce875b119448240d380ea2ad4194837301a50cfe03a83bf1569090625584be83f3012c1d286890d1e1c1c35683db1cf2100c53b4199801a3efa0aac0cf01e5050e0fc846e8097066402540d3863e034c55c859314820cbc57540f1892e2ae206ac07506e62ad2069c31f065a1312065c07507962ad2025c0d301aa032c55c804b048201d455a846308ca2ab42078ab107962a8401b832d094a0bac37d870707b63b0455240d594762ac40658ab90666034c02581bb081a01d455a83cf0796299c3d986930e0a050c55040cb81a6032c078820f00ea2ad454b844d0355034e5608a9d01e2083c03a8ab504462a5c53380dd01a6026c52a81551ddd034e21a8aa10446299c0788a9701962ac419f86fb0e0e035454884cd049a354c069433f895603c454b820f00ea2ad42328b2b147600ec19f84b5154a05541908a55006a0baa06acab1075a10d4550846501a60cfc552832107b5034e51d83ad086a2a840788a9701962ac459586fb0e0e034c548824d0ebd034e51d832f092d01ae517854900ea115453d858d009235141d58301080201ac2d780d301aa02c40c78b06886b088c0bc8a66875b2ab4120c075156a0e8c1e083c30759032e0658a9881e303c410c8217081e2b02078c1ed01e22c740ccc0cb058e2a620b5c3270a81055e435886707f221ba078ca9d14ce01d455a83cf03322b040ab83c3041e2ab455881d714aa0f3455084ab006a0774078816b154907760098e0282f301d41e68ab482d70c846be841081972ac403a8ab502f20f04065816b0b1a11940dc81b715722ab451d83df067e2a92065c1790aca098403a8ab508be118c23080cb04820a54312891f123a24942f086610c221e543a884e710cd032e065817983ba13e421a803b041e09840bc84b48b1b2ab41ef8a7a82f301d455a864b02f2055c168443582d628ec0db8a7b00ea2ad40ee83c3155a09a4130864b08c6195455885d71cc505ae21a81dd00ea2ad4560816b14f60f0c55682610c96118c32a8ab10bae0f7c2da89a489f313e454b443582d601d455a83c108c62ac4556843514f5103e03a840f156910d61ef88b682d705ac53381dd041e098412086550306069412e8213152e155c151820683bb2b041108a6682d7098432a8183034a097406584f9041e2b0454b821f1c1a0a8c54e40cb82d601d621a8aa105de032c03a864b08be118c32a85db03b910d621a803701962ae42528ab1065a163417244bf8436359a21ac0cb1572129467782e3097e012c21a8636897f01d454c80cb1572129467786fd0cf612fa2c6c07515321bf433d80cb1572026c52a8435097f36e4558443580ea2a64380877101962ae40258ac10b661b3c359837d15790c7666b872516150086010842f08522552181c303006e00c451b430394e600bc51f42419532299c10e8a9c82ff2ab473c8a668197032c19d817e8197032c55240f188c6119418e40cb8b1a05fc1778075084e060c231865508c212fc75a825b06060bf400f8651019629cc56a8213086a09047c28ac4819712fc75a8a9706061634065821314cd032e328846302fe0bbc213846106060bf400f80cb00ea060c32a84bf1d6a096c2c6831f01e23e145348241086b117c23188d911e2))) (q (ReplayFast.packedGroup 6 0x3dda41ac8db116a098c4754833916a243c13488da90633f240d78de3036204447c4482f899613ca415cb7316c1209e07282929047309410f8c4e90430384105481f8ce21aea3fbc2690fed2076274816301ba0f5a40dc2551e7e36b406a848d101a17c430a8dd68de70a5c14e89ee89df13bc379829e90332e1c09d8bac902f0e7c03b416b98622f6c5ff8c2f02d630da407c4bd18910af60ff813082a70af4407414b8076054c0a58434902b174c1d687da902730ec10c8bfe85433fbc150481190222e9409f8b849023050409d8bce8ffb2e3c5fe8bb5183a1ff4613476b82f61daa407c529107920362418d6c8feb23943fa88ae9013082c77c83e48cdf19bc7e847ff91761ffc44a4803856a05823ffc8af11663a4c46047fd827a05521b1c6170bde0d8c1bf47fb992a038607280e101a51fe647287f9132613844e847f989ca3c9a3fbc26311e901d603a83bc8f4319b43d0450b9df20eaa283c5070a151fc615a84c2869718643f841b5869606d2397c0dd0e5d1fd613388d88b9b1f7c22783e68b8f17342e345258a4a1962315c6690c551fce0bb83968c6b0d342e14485891a121427944538c6a114a3abc0350ead1fc632686450ba51fbe3f78e6a89df04ec27747ef9f4a3ae2206c48f081919f601a807b0cf91fae0d080e91ca6071c01445e58bca261427289408fd32c8c6ab801a8fcb0de477a47e18b5214d23efc0171aa91f7654388e48edb2ffc5db82171839171e2e384030f491dae0ba815885b3086416c46fd83261daa03ac56100e9091e2ab82468beb00d44bc4277892a09da0ffc5f503fd17ce33186fc8167155c059438784da0e1a0d5c2270355157e2af876c821b04344e941298be604a23ecc4d501a91f460188dfe8a7b198c29e449b8cc2126a3e6cf01163d140e2d58e888707140c1c1449f8346127a3e3ce851b1d1d9e0e48ee08e1f1c3c3b347c18432300a3dbc25b1dd207ca273c4250786139a29acee90a691ed67aa85c307e20c3474141ff83fe0a3a3d9ca331849197632e85690b751ec60d483f08f5f26dc0d389e08f5302340e540e387aa038c17e46ab8d560352224c29b08911e9e02d81b28d7f049435f47a39bc63d123d0c5ef01a91e7e327862c8f372d848058c4a8d7f403c09186be8f1f2d640db8bd8837b302c61481bd16b11e366058bd9037230a23c5c18703610c161828ed6897b1f1c25e89730856280a3bcc9a1133e10bc49d412d825a107a3b7c17b012607ca3b6c28901ca08323b3c1f30052034c072825e822b045406945af8b5e2e723b2c8d10ec7069c478475d834e36123abc03717051d1e2d384d88e7301cc34cc5a70d311cce0dc8bda8e5b2f7c5af4723861a00a238ecc4b037a2d8238dc3ab060608f227cc8bb09f222da1fac4e711450ee659183b907e917e62fc85f50fb51c6619f8d0a8dfb199432e8a288ddf12ac74f8c5a8dbb23446e889168db7194c32485d68da33f9c67446cf89963e22361c5eb0ba51afe20185fc8a47148c28e85a88d7b0eac70c4115803a0452025c04b06351abe02d81ae8437306c5fd821b17651ab61bc87ce836b061c0da41c182c60702355cdd30b4e01ca34cc30b09b116a62d485a500e51a3e2c888ee8a17142c06a468b8b8e173406a467996c2312c1988c32822b009408a466b860632c232cc5eb0ba919565d48b451745194616a82d71921192e33486288c6f193432285d48c4b301c10b8bc089173be42454605844230b22d9c0dd005116be5c58b8717262e640b58b968b2717dc20e458d8e4a1b42277c0330d5e1a646b542df85be097426484ee8adf1cdc1ff455b8b3e3b92282c7a5013513e61fb88b485030a0414281de89d30c0c10443638a160d8a273c5f708450a2e14581ca89031e5c2a28d8e86ab129c27e82d7081215243ab84810e2a1cac1aa44c5825a0d7c04944bf971a305409e8bb2897b10bc214896a825704ac093c12700510a8633c8bb484931e8c2e141fd83fa0a84124449784fe1e5a02dc05b00ae034a237c4a31981119604680d288c702c42958d8088c3064409182a502b1117e069811f02fd11562cf85da80bb0cf41f9404b8096017221ac04b1be90cae025832a882b012c3d7440f80963b72201c04b0a090fa60258ec4876f012c1db43e580961f621efc04b1ee1020e0258082875b012c7c343ab80963e0a1c1c04b1ded0d2e0258ec8867f012c58c43038096156a17dc04b1959038e02580e2855f012c6fb41fb8096373a0fcc04b19fd061e0258d508307012c6934079809601e20bfc04b199905e602586c281ab012c32c40d38096061a056c04b1f0e397204dc5eb0bad025e0258147199901d624785591b5a097a035c5571d19012e558806b1c9601d455a837b01a602b41ef8075156a012c533809b07862972025c09701a60c8405683df01aa2ae40258ac10b6207ea06ac075156a0f0455640d380d62c0455240ad81a602b4554807506ce2ad2069c04b0c96118c32a846513aa034c2c0826f0bad02b603a8ab508c61154230838301aa0eac226844f02f2249433088a102fe38543a486ed124624742f080ad0306118c32a825b03da07f421d88f882ff118c22a84610cc238543a48923123a178413580ad815a23ba0bcc45f08c6247a06ac04b08c62374035864b0caa160472585d2812f035404b40d388be118c23280d3141d) (q (ReplayFast.packedGroup 6 0x2bc296853f0df61dec3b98cd70e42346c36e8e5903d1050e24c806511c630cc0a18e2b129912664e4849912863c4c454414391ca14f40a14449912a230434084491165154646088b9085222ea277c6810ffd10562f986610cce28b205cc0b90f9105561bc8154857b09c43d689d31391055620a864f059a0c7c29481d103b2076c0aa84150c9e260c03a83471bc60b3418f852903b2064c0e881db0a260f4c1ee80df075a0da400d84b906160ef42038e8509de083c11282bd135913be240855111de1f0442586511e920b9437d870519ae1a6c27785ae909730a460e8c2d16b216c4425441580ea0d1c1bc84148aa327243d64415859a26bc20a81d9032615444e783d293070de44c149d3849e0a224c1c07503b20d1c166831f0a52064c0e881db1306154432781558d7a083c113823302a9154620a89af0aa2006a4c1c075068e378c3cd81d91e720c7c294819303a2076c1e983dd01be274c2ae836900360c2c1de84071d0a260c10782250579260e26187ed1e723d2c0a0870f0c1a262424c898293a70b340ec8193082a26bc4e7c559003526be2018c8b01a926b66128f391ea91e5e3e387969333064c0b08cab194e03e471881ad08bd263e79c8778816702cc6124747861e1d1a102c52d0a56263a094c1290409204e4098c1c930f30145ea81bb16a920be256882e92bb25744f3829b13bd258e04981a880c30cec030494d989e2d845cc8bf5095601ec3e84811867e33ea144c0d3051220820f9c1f304bd0cc659d894d10220cc45e8813b1755257e7ad8f4a929b2dc46468331192d21ee4d789ac905b18340a08987129a251443d89890d0e257a414c4e11a11112e1b4844a8a7b138429e481b91a2213c0b688f0828727644ac882d13ba272c41481428ffb1afc0af47e589c23a923e0c7c1184d157e0d886af0abe061a3d6c999132e21f44c5852d1ff11c3e5b48c5903762fa236fcb6904322d52157c2c51f6106765df822318b102ce6238bf518821b7c600407580ea02cc13581d90326076c3ef834d05960b34136881b033200ec1f38d5d079e07cc6a4804f016a38c438786530b4a1eb435e4199896614a41bc8d32829730847338bee81e3240c4b14075816609ac0ec819300ee1f7c1a682cb067a2c7c4e9803b07ce0abc0f9814b024a01d41e940b381e202cc0e881d903b606741138233041e0de40aac36901e71ff44bc80f317222fc45db8bff04ea0662079c75701e62e0c0aa8b8a833b0b2c059826f1c3a0d343ef8077041e07640c981d103b614a4791837906d21f941e9803b044a357415780510fd206742038e85057a30b46128c2917fa2e3c7a98c1c857b0af4328cc3318762fc461b8bff186a183413a85b113dd0af67a482e50df61c143808cd70d361dc415e85af09de314462a8e5f180516be5ca8e59171113be01a8141051d0af66208e5917e9067615e83bc833304ec27740f385ce1c1434d819d02760664079419d975e385c5de416b833a1db417387050d3605ac5c7897b13a905ae0ce876d05ce1c1434d8651042e273c09f8c02816707640ed807704e21f7c16582cd1c860cf41a280b307ce04cc0a58d491c1a07640c981d103b6149c29083690d860f240b5867d006a16ba0b5c16b18652756727809d00fa31aa33ec2e70df61c1466b869b051e2e545cb8b9b197a2e22147ce4f013a01f45f940cf97322fd46198c491802310433e8c46816701dc1a2833d1c8609c43ef81d9032607440ed89d30af602cc2e387c306f20da43278161051e033c44c87fd12f320443ab82e70e0a1a6c4bc8651977227545c140cf819e06763ab876c819f275c3288bb5183a2ff46108c1f171e2f64173819d019e01f46ca49d79206275c4e7c2170eda2e2c4e78bea93af1db45dc8b8305ce1bfc34b89d59d8e2ef24b1c9830532258a481c29d052e240a4e9c7e500ed27461ec8163054122064da888113ba276c36989c4939f37f472747c18f8231524e4cc25189e086460049a593b6255c14d89c89327193432986aa92fb0384104497b984e2ed409e8b8e92f304ec09f8b9a909f27944dd8a151a0d14664bc8518884b17dc212431b8636088410a8bc686372f341098c7483f707ec0e4831a88cb022c232431b83f6213a098c0dd07c9012e18d804b003a04c232ac65512f62d241968b4292f70cbc1998ba6817b007c05e80e090ab167442a45fd990e32243068c8486230a1c2fe40bb822202ec188497999ce0baa3b7c1810edd25ae10c822317891fde0c5886a8feb063c0c6885684cb09943fb87f492ab00c45ab46a7885e1a9a4a1c92512620fe449b49419e8a3ccc609493d97fe085461d492b96d208545aa41c9839201ca378c997133624e43788990923b08e473a823e84cb09943fa490986e61f3a2fec50d0bf90c5e61f83169047208c609490587a2401a47cc30d00c123be4ca88e507f2265a46ec4cb00951c463888e6691170cfc039482b9056304a269c5a904b90c5e7038315062e134c12e48558b3e0c6a429c71d1825213e6e0807284f30fb413c83ee908f23ac133890e904b209417642598b520962422c1b706520cbc632484189c2243a41fc4af09e120f63ed85090a1a01e241dc0e1041915be38085b10add15ce13388f08adb15cc23d856c84cb22fc13288b0907312041e9405b80b6369a41bcda7003e3f3a366c6cd1d1e) (ReplayFast.packedGroup 6 0x641b483990b5e02cc1c18f091eaa055c15e80af09b6138429f80631abe1e344ae8dd91fae196c0c482d0823f033c00c863d09da148430940cf85de188403281990a5218840328d6f1c322d042d2880d03620bbc2aa81d103561b140ed8513079e0da41cc850b0cb60b3c06781b30ffd033e2d2801901f232ac08f8e730086033c1c18f091eaa055c0578e411e861dd43bd87730dca1a9468d80c7031e206a310c5270a420064309c6710a0917de0db84be8a0b17ac2ed84eb0a09087e60a8c27043e31522f9cc49184a05045cc45258aba29ac652451f8a3e1884292448b814e122a2d9c6671b0d169e02b81ae8617169c1854561854a372a20ac467082915161538e948347068c2d944e78f6a3cca261c66720110f8e2fb84e68773121c1dc409782e6025a032c1d103b60de403282ef07a600ac11c85611dea03f4293852100320e641b480931b1e151448e86550f3a357c1f140938c260a3a032c6ad06f20bbc01583d31dea07440ed85290a26024c26180651f92099460a8c0b183620b45c644c3904617cc3d640938d5a0bbc015837907a63bd40e881db003232ac26180f9051e363c0498ca5115e17ce2f988e489030ec439c406580ca32942b087c714d5024e1be839f06ea0da477a845f07a603fc6538cab01261fa40328481194919f62ae8e61194919563b784d28ca322943fa88a71092227a309c17b0302258a2d7c5a90b5d181e177802a8c0b029c791411f823e057a00ac0150c0d03d607c80f50051081e1048827040d17ce471885d11c21f9446145c7814a01022d7c76f04b50396104820701ca352a2d2c48f0b4a043a2aec55d0b1a18145da458d843e08745e1455d9816306c1118bb28ab3191c4c941b383ba35dc0d98f448a7f1e8c1a3453d86760e5a277c3831e1237ec0ab431b86362f22262c6471e4101d603a8f3886170c2c1f644538a5614b4465412186ea00aa049c121012503de07b889c82a31cbc229414982a205240fc40679c1a12d40c8806689330f4c22f83bc8917113c40143bb8e220eea1c1c8d1070623520cbc197040d0a462fc829087bf185430d83de88bf3c5c1ee444983221bf21f5c113051e33821f4c6f313120a644b243e3868e0f4c6b183eb051d0e0e1fc88cc86c308947d2431382be35243d4430f806200dc5a540db807a3bbc25a80db05190a3e6ab83b1003505660be817702b10a261c883468433058c1ec41ab9a6e3862015ce99005505ae12782510512403c0694155938e05544b0897282ab0a7414b89e881bf282c14e897080eb1c3c10c86df17aa06ec602404b985230942d88c2c805701d4015831f01be00ac18f83a1009609b41b485210a4e0de40ec82cd059614a403a81db16de07fc0c985eb0caa1b0c2ba85c709261d1c33c87fd063e13e47a5814101ef22941fb88a081bf20bc61e402b809614a403a81d9032607440ed80f705960b34137826d06f20e8446d85270a420da41c0816b0b9e20bc77d83d307ba20741cb80df0f8205f465380b9051a00ac40982e70df6335c0a580f1120605544b9416b87420da40ff88db06f2064c2f586c30aea171c14784930f860c4c3a3816b07220fa41e486bf061e06ac45a430f931e309a0ffcde3035e3d5c02b839682ab10bc44e40f7809609bc02581d903260b3407b85cf07061f6c1bc839907a6122c1d640f78096076413682cd059603dc2948075032607440ed83470a4e14841bc8369073217ac64586c30a160a3c3fe815503fe22bc3f68f4b028222620ffcf39184e266c4cb842f127105560ff8154851f1b240b183d483ff05ac1e484ef03571fb47a581410e5a3cbc147867d0d2a2ffc2c68c3082ab3ce427740f7809609b4079c1af0ebe3592025c15503b60764791836906f2149c079807503260e840d5804b046615e400d84930082064c1ea80f70b7a0c3c1d980b9072d03de27b8c25189603dc32a85e502820cc207bc97912b625244b8887512761a1c4b7404b81e613dc0aa82cb07420da41bc852900ea07640e881db1e46149c0c983dd07a603dc025801b09260f8a025c48f03fe184c1d8804b06c10f8e1ee83d301ee03f405c839706260c3c01484c5077906ae135815581e614a403a81d903a2076c1bc836905960b341d084f704e2055440683d3035616f424089c90ff2312a0d5c30f163d05560c985210a4e16a41b483790036184c0d583e31956329c07c8ca908be010c28185bd02aa2ce42aa80ce82ab13dc0aa83d30a0615842de89c9139a31220d5c4f70892154c4d78e250355112627b83d30aba0ec44d783618b7a06ae5ba880e82ab0f4c2ae8559135e2d720a1c937085e22a2079c31f0a5207640e881db02aa0cec1bc83690732050c6b781ab041e08cc07941438a5233ec26484ad09b607640c981db0a260f740a18f2501fa0b34135881106c212647aa8c4f18923094224860d1355126615e849886c30d846ab85c3196a060478842bd9e120af429f87750ee61b9468d881a8933313c6128c49105a2e6215ec41505da3c240ab85b70162250c217889b1bb2225a0a1c3d3028609c42068cfb09921e747e684ad03b2144c3e6848104be0b2c16681811eaa0af4408414387ba0f4c06f8529081a1e747e684ad09b60c7c03a81d103b2076c289826104e21f341de8481080e3a1426180ff0056050c47089c910262344784815705ce))))) (q (q (q (ReplayFast.packedGroup 6 0x116c5868a4d00920c043868737101d140622e845b10361c3428087fd1619140622d84570b62396c1ff85011605206e22d84570e561cdc7ce83ff0b622c92408c3bf1611203e596845b08ae10023e5c45d08b2115c1cf83990f962842404c3af023d1ff6180804914991fde566835715d9066622d84570b620cb41ff8ea9033115be22d84570add1fc622c84571f211fa66da8f928fcb156470f47d999f2396a2b7c32d0ade12223e8c1db157e07640e8837906ea294c54f8a9315362acc255807b028204123e6c3231cb51f2e73e811e8f9300d425482ea8f8f117422d8049064a0c020fac1f50a991f0e0ec81608bdb17b430c8dd689b3376c26c80cc8f6b16e447247af8f5e2e3236fc6df186d1ec662b81b917cd1ebe5ce81b9170d1eb65ce8f5918511df603281de84ab095404645d19c360ebc7af41a1834220f20a2c42f031a385468c814489d33be41d640bd9012009405e4311816a3b640b5428f88ca072a098c2cb039a1eb4098877d07260c446588399019504c62e88225030604c42f8828e8623093c1268ebd0cad0a3e11280dd09d219ac098828f06211eb611280dd09d20b2c3d6824f059a10347e68a6b050e0a1406a80d3072614da3d6c40d1961067e2cf8e1a830f12cc0cf8557168201cc30a861b030d1ea61ac83968ea70dcc1eb456b8446182c2b546cb89521b2c3a941f9896207e2108c211043a2ec22dcc5b91fca304a2f3c4c10bcd01861a280608da30d047b140e98326073c05280e880bf1b4402f47a3913a287445241079b720cb4083461d89fe127230bc6170c3a061a3cbc1ab0f2d120617783a088df06ec237447f890211fc3c8427584ea02040e2479f90f626823cecea5112d1e1e1bf83991d71102e30584a7081515ae2b8847f0ad51b861bd83dc890312042444571894e15c46b48d1e84a7094c35744a38af6128a201c52d136507d664d86d482db346c370816c83d714b40f541718cc6282209acd5b0f0d033603981f5080618b205fc07b09520b4c27f8139026a00b43c8849d05d21f4432f86fb017e334c598852d0a861dec0b880cd008a3eea3c7c34300ed0ee624a83b88efb142429b40978062025a274c65309d11dbe1538fd885af06343fb412785ae049a3a3cf2513311ce64af8f388987063c2614733841e274228cc8370ebd1276254851883f7064c0fd43638c2a0d8a1dcc49d07710a460c982908e4705dc05180b88e23110c05387f08dfb198c32f8a0a8de71e3c605412d834238ec735812c862f0c5c58f4631818e1df409b457f8afe13b42ec459785621b12287cd3d1e8214420f8c00d01dd065e01c8dc4802307c4008412982c6065c2cb8128829f230449b826711ed051e287807700ca077c0a781470655143e1e883cf069a143c0e785610395143e0e781d10a1e0dfa2fec5fd190631f43048c808bcf06ec3188d3883ef179c0fb8e00820b00d408243df89660f7a377c4a919a11b7e3998c0c860720645ec416b860605aa36ec4ff19ea33b2363c0b50ab918863268647030e1882274c64704a213a234bc67104da404a25dc66507fa01a425d41b59a7a3d040da43a5910e220c1fc888483f3132c19b84f2812f0cbc1d2407180a601c2027c0651e69004e0ee804f0026025c0a781f8813b01ec66186970ed2393404e829b1f791b0e12283991d72077a35fc96b18e62f2a34ac38b068d06ce2e181b30e4511d60c984748757187430b83ab11151a3e7ae8cee8cff38b41d0465b982a2f8c62845b99fbe16e42da8c5882d705ac4be465582c638ec709465184da3f22324c33b1d3911d633a864a838b13fc0e24339806a0ce46e344398c921e7a18cc4cb06760c621b0c439075e1b1c23a864d1da108be11783608c470154708462184aa06c2309c4e31459133e2968e32872b133c1ca431186060c4406a46079d720a32300c6490c9e18a228fc32f065a2d92145c6230a3d0236046900f0a1a0a2a2f2c5e5127625c4270896e8be713fc2b545bf89be16fa2d7c6ef1a41017e0cf805f005103962ab80e48b531b7c5ac456b894e146c6738ce28aab15ec3e2436f86de0f521afc43d06be0dfa1dec99f077a281a29fc4e10f5d14e67f08c2889df2d6c1998c3689471f2c3254481895619fa16ec2dd133d0ece25183b287d70fac62b84a718b10fae25184a118b50ef627284e114090ece2d8856a85bb2674215893a85ab14e430042bd8fea22ea147cd0104a23e92123c66108e507062c7868e836700941d987b083572c7c0e04199894a0b92093c2d305aa326208fc45708b61174507406583b2019208ac3c5083d03a61468e91024d033e4528e21115102ce0d88f57196a1f62056c1cb0f52022c08a40658c0e0192049ce85051a05f40564065819e07440ed811f0a5214842938065003215e400d80b3046e0bbc1bc836907aa03a40cc879d1c96171c0498655048e0ef20ccc0cf03a2076c08f85290a42149c03280190af2006c059823705de0de41ea80e90332394c12383bd10620a3c240817b05b9066606781d103b6047c29485210a4e019400c8579003602cc11b82ef06f20f54074839906d21b147918513063e0fac1de81990a7e0cf40d58f090366069427786630cce197c51541b38b52134c26c817b0c9e108a0d5cc2512f219420cccf550be62252059cf2305de083c07e822d07920c2c01386c50a26) (q (ReplayFast.packedGroup 6 0x186406a40098c6e18aa002c16b0541000e265855b1c1100065578005000600dc000832f08b6115c20087370e020bac254802b03b62aea000ca390056065c0008aa2800b01c454f40038056000c0b781d30007012400183c9000a0e7c002800114ea3e8c0018399101100160028a35065e004c22c845b08ae27dc00489fc8027001451a832f08ba116c1918005146a0cbc001845d08b20e6c19a4009875e000a002c00114ea065c0154003800200ac0018a75032e000c53e800114ea116c22b870d146a00241978a89000a0cec34883fe8013000c3868a7d065a0022005c4af09963a1a004c45b08ae0022001c45b08ae2aac0018a3900620cbc004c401000b116422d87310e6e1c9438083a708f60baa001c00115460cf43114001800a2aac000804907922992000c0030002022455b400380e22bcc0008afb064e396c385871500150006038802b00022bcc00587130e121224561811d028228f2000c02b06d6004c000870b0e2a000c1908b2f1f2e2c4a001c7070df60024385871508ba11640018479069d00266f08b1a800300ac1b584db08ba116422d87c7091205a4190830105fe0024000847705d61bec66b835114860504563407987be185403c401383b600aa005c02b06fa0dac57e8f9715d90016015837700160014579400b800a00ac00587270e1212240388ac3023a004c51e8e5b0072014c2ee8afa80e30ddc015401380560c7c19480711479002e002845d08b2116c7c780d707520e9c005847d060e1c2c38a811f033200ac01e832900920f445698087002628f20ccc16f0055047e015811f02df0ddc538411f80920f4456986c9073a3b32002c45d08b2116c0b7832103320ea41d38005023d066622e845b0e4e1cac384870105fe0c0423b8b0482df066437d870702dd066622c845b03323e3c06b83a9074e001423d82eb063e0c9401580491502292456d803d19ca004e116801303450666393870902df1f1c24487cd02d300ac5248ac9165a05061a28070823f002c23d8e77060100ae01583670f9e047a015ca53028200ac2188a648283111408fc45908ae047c0a089fd0c8205a40b786390331050622c845706c2047e21e835705f20e841ac811f0c8205a40b7863908ae0fbc18a814112da21dc4bf8d81127d0fbe21982e306b23ed218ac02b14a62b945da831515cd0be608f831f05f201941f741418056050452943578866144c171835706fd050609d814115090fbe01583ef14a50d5e1ac835687df2a2c09e8b3486af00ac21982e310120f5208fc02b023e0de43e1411f889e047c1cc843305c6190422c816902de18e422b837f06b227f40ccca1f111236044d3411f8332116422b845d1422047c015843305c60d9c1d783d48333116422b845d1422049408f84431f5100ae1ab819908660b8c02483cf0792107420f864502e624140158d0e86af0d5c22c8457124d0d8622e839914210d5e1cd8049079e0d841ab850083330664024845908ae0f2425584c50a9e0e2c1f683ef0c9a05ec21089268a9f066402483c90956131422e8457122d131622e8459098a0e2c1ab891486c3117422c891486af0d843238356898b0fb426283ee895712ac280c45d08b60e6c48944ab88b2116c22b811f06b2284a1cec04908ba116422d8457079e0f2471d8ce1142628341ce89f48867294c54f804907a20f2c1b283c50956116422b8b1714f210cc58844ab9f261c5c3958a65062a3e3c590443195660c5455343578c8a1742191c39b13e10be622e845705f20e7c1cc897685f3117422b8967073625b20e9ca9f07a201220ccc3cf0091035e2a780d71d01022619187d905f1012602481d30fa2298c0448abf0332296c1df8a611e1a0d9452c4199957e116402481d30332294466f87290e2a01243e881d314c602241b28f9714b1066602487d103a6298c0448abf0332296c1e68a3114c1047622d8457065234ac08e41d386ee022208ec45d08b604720ccc3c701130664280873500621a3c0e9836b0111074e2808735033200c434787d10ade2cd2044cabf095633bc38087450df6335c3e8845908ae02242188b1b0c1a0d5c57481d3159d1cd655f87d115fa140457b8f0d15da01241b58a568333140402487d1157e066452b8afd15ee3c341b58aec833314040cc8ab28adf15bc1b58b1683332abc3e88abb157e12ac7cd81990e821d1466b87011f2e0b941908ab714722a9c7e08aa2811312ac044468f957e12ac02487d114c62984044c68f1f35021e04480870fed1c360188037146915be7618f968a0301243e88abf06f60d9c5318a5714b23e5c38b8cd70e561bec6718a511f3a3e82024cabf0092140401a84a719de1c043a28f9b0ade0d9c559456f894e1fa455345018a022a7c1b28aa68a032afc0248a9f06e6117474b87170e8a3e6c559448988ba116c750431580fa117422c8f8d0fe101263e8804915fa0d9458d807d0fa2012457e8abf08ba11641a887170e561d147ce8b27078e2a2c3f883bf1669012602487d1157e12ac01a8b2f0ade1fa459b8b1b09122c3c7e08315149e2c9c1978f9e89131f4455f832109121bec38387c700ee293a18ac45d08b23f04265838b149e0c541978335875e27ca024c0490fa22aea024c31f157e116c22b87cb066a0d041a18aaf0a0201242d883ff0e621cd438387431cb63e6c408404988ba) (ReplayFast.packedGroup 6 0x1b142e582d102e613ac03281a10af6115c27d85c50a0e37e472885ad063e04640f084db073208c412fc21717f508c6471885d1d4e16dc20141e1863e018460984db18be319c6388c8118f202041188c7d07960f0463b8c7b006e1be424e85410d961bec0f08cd71a2a0d4a118c4af0383109c1fa411980c212bc087811907ea31f208cc06118260f2c63b80370f71043e07889a480030a8c16481d903ae0adc2e584af021e000415882a303b2075c15b806105c2006408585c50b96136c22b8507073e0bbc122833b0732109c09387ff022a238413188f0822b1fd406b87e3114e24d440088fe81af114c756400185620a8c0e681d903ae0adc03082e10032042c3af81150b96171403084eb063e136c1cf82ef01ae0d145d98b570ffe3d445f68b8d1a4617d433b82c10001045615b81d703b20a8c16485cb095e043e77d84f3065a10f433f82d506b205f408a837e821701842e2810b09d6043c77485570fb616042e28061021e155c2e5811904ba05d40c082d10546208208cc5c50b96018428c82a305a205cc6fc410b8b8a0184257815d04ba042c0ba8d350b963bec2c0828305a103a617885c681c708b459c40d78f4a141c48240738d3a1a9468d877b02e204dc427406181c608cc10780610c4e0b1c09082ef00e60c7c612837b012731346198b99177612a428040738b9e12bc27880730c4e0bbc166871901c6268c119822700c20c7c163812107aa024c20c82451c96073c6128c4918660c3c17386ff189a1da466a86ee81270bbc1658121065a024c6ab817b02220a34074878681270bbc1ea8093039e1e1a039c58501c5018631385cf107e0b1c0718fcd073e106c03982270242136c06b828d0aea05ec0be806101d1035e7d2839908f6161417781cf037e0dfc044c42707820c2c0ab8f09070614b46968ea71a3624c43b98cc480e701cc2e78fcc80e70b2c16680e304d6189c1cf8233058e064c11885cf024212bc26d82ef0af21614039871909960cb42ef8417087a1f940ab83d503823c24067818b0832091404a83990112034c05480c50d4a1dec41289170ace24ba044c09502ae062c784810107060b1429680d70112046420a865f13d9038e2e78d6f0c4e0bbc16381930462173c09084af089a15dc33684391bb61a8c3b780cd0f423c5426584cd04e2097c58f81750302042c07180151dde0e641b142318b3a08c42e784511add167616385cf095e13c40c882310b9e09c42188ddd016a029c3a34231846608c40538eea8acf14ac2b3458d8a56344c6d24335866a2eda2bfc52d0acf198c2a1449b84d61d7a210c26b08410a9e3b782a70242336222dc42f093618443c9856708b515d616381de864f0c9c4884491849a157a23ac951128e2564439849112ad0a2e13086c5103e19c4168818911c6197c44c88e1085e21746bc8dbb118501e6032864b08ea18da004c66900123cd479b859d00f2175a004c01903b20a2c004456f8a5211442bd8d04855b0ab46a7456383762d2a2adc4930895131633884c48a9f19c404d4547807218d2292c0b10a560bfa28fc36b072d10c60c884308a1b14a415b85548a13166c2b14203892a080c0e54505914a23f414d8930829300ec037814903b914066ba87050d3604ec7df800d1ae513be107852488e70b1c5c74431814e352210dc59f1de5084e10d843104250c6e239831a898b17ac2ed44bb8c26282a255c8e1113210bc47344a587420ddc1a34307860e30b2251c1cd047d12263578123016511f60c784ba88f7023c30344798cc620a223bc11111f1094e0bd825288e7163435f445d8326128a1dcc5a307710ebe3ab83ae817f14a405f445b83361b7222cc7b118310eae25783aa88af15fc2824433841e19f20b4c1690cf110c610a822117610abe60d82af18b110965d98bbf03722eb2109cbc31812084c10d4421907608f220ec1750302208219bc2c7171a0cdc5cf42bb85761812121c1910cda090a200c2b50ffd0c9619288da87ff0aec792411d8aca197c26d811d0b16174a1f7c76f0a050fb62948f6a87c712342838424820f12940834103820635e21efc1df0efa2d3a0c1c5090a1a060a0d0c57503410cde10a8b8a80070cdc001403180622d6c0168b90875f2e440198bb6875b168429a405f9c0e017c2e1427b8b7a304a0f7c5e303de0a6413d43a98aa201a42a34097812e2caa1d3cbb51816084c5fe439d87420d6c1cb40df81be239204bc7050d26025a1b0cf451e650be630a82f886af072c3be40098af600221a8c0010be90d3e1078270866b00dc734432d996a0cfa193c92507ee24c2192cf8b115d0a0e06a828307c9001610780050ab90c8e6f18f4a8643105423943158fe60e82183cc270c1230aa059c6af024a02ca180c3f107da044432441c1838223d42cc892285ff063c31842f98c360352009c0131019092e0d3854d0c7e092a16ac4cb067e1ea465a4031806a00c459e42bf96ae29b45a542af83722fa2100c33b09ed074e0c7818b1149068e765813683330f4c1d68498832f175431b85a10f1505be135850282d3147c27741418ea60f62043c0871a85047e1f18ea2804b009410081ca817f0afc2288557032219b4168876f044e37741054001800202fa08ec00105a9035e00082ae8113000466d4087800238fa038c0010d09012600086b8805700043ac40138c3e))) (q (ReplayFast.packedGroup 6 0x471b40f796f20f1c7ee40f585de12f206bc3cd0c5d031610181c9041502ee12682cb059a157a04dc24d1c85023e163803e80f3272c4ac89dd028a2762039cd990e3e35e201fc0790ce2026c16881770d8a064c06583a1007e12b4417855a807f00fc0008073013601e403b808f0dc2077a047c4a3039e157404740798136019406283870ce20b440b98291000201cc18d823d00f213b40bb881f0d8a00fc0c984db1eda1b6c1ee854f084e035c0df8e6b03c202ea06bc51106e2077a062c001018a035c34b8e5281af0004039803f07b1031604d800109da13ac33882d102e601cc01f81930bf20a4c3b383d88137048404d81df04de00fc000807307ba109c13680950e663c7c47188e11186223442e409b807e000404d819303061f6c039867107b20e64274409b84de09b40398001007e086413780730002026c150807702420c945b48b5916ce2d5416c8b52813701dc137812100e6000401f81cf0542023e1928b5916ce2da45ad8b3d0ad62d2a039c0010136023c33885d70b361a5c40f8f6d067e013416881770db60d9c06280d7072e1cfc0ee891d11560de42268e4b0d8a01cc340882b1ea20c9c30580e396d23d3c60d40c5811e026c1bc844d0d8a000436d837b0d2e19c42eb859b08663db419f82d102e6207c21384db09da0e640fd81df123a06fc05dc6f1110208c4145810f1815026e047837b007e000409085af1c9609bc0478697078616b40c984db00620b2c0ef81830262026c05d83251392204c19782eb0e021cdc06288b511d6232448686d308090316197886281770cec3ed8faf0a1217e4056409b8d2e16a442e8427089e111400a81cb0176026c4d889c30342270205dc8bd132e262c40588070205026e47188e10da6230a047c0bb013609bc000803f08be0e14090862f0b9219c41bf8507018a0644218867302be0cb4047839909e50316338809b0b9200fc137800108be0e14090837f0a0e09b41e981631c96064c0ee80150632031440a87db076a0e32062c7cf024218bc1d080e3018902ee04d826f000200fc22f838504da0f4c0b187cf024218bc72581930906121c27683a101c6126436680bb06fe0e2c1ad80f5018b03143e08c3d0979038e090867306b23bbc1bf409b800200fc33886c505a201340b9809b09da0e847b686db1b42066204dc67105a205cc000803f032601347b686db0bae026c1e98199067e166c1ae811e818b0c942558b6280e7309437984f8807f07e4039803f1c9619c4258834106ee0dd41b286d109e6077c401833f018a1b1418a82d0818b0004242826f0f9e0e841cb818119663ddc14382a1064a2cec45780f708e901ce01f80730b9e0efc0a0409396b22d2c1118b68807f0f340398377007d0246165840e80e719c425881930002026c1a08484807f1f3c01f8e4b09b604842e7826d04de18bc0ef83c7030604c4165831303f21d7c0bf81dd1f5e05f4659812d0522024c4e488e3064a02440398b6b136a069c4e240938c5e03dc1938091053a0c1a048c32500422d8a044c8bd00e7262c43e8ea5132d002e6008215189d000600c8e4b095e00045a6806109ee3f341a081190122002c12c87e101c6171a005c00109ee0e6408c8061022a1b140328e4b095e2d3426d800b1826053c4158c25117a081462688bb0c1e068a005c01900023f3427b8341095e13c426481191ade02441cc800b00c204540328b4d09b61b1403980e301f6042c16b80c5012a077c3f7890480e71b140ab8383015e3d54784852d00e6122c08582d7018a031c04a81df01120c0c21e85f68017392c000800b095e0c0412483c90b8d02460308119022a1b1400084af09e213dc1a0806509b602841af809103be02260df80890f0d024600081191ade045405084f7041e0d04032831f03be309404889050125046600084af09e2132427b834100ca3f344d18019169a018433682b707561e8419f8cd90d8a06240ba86cf09a60464050878703bd046600084f70682392c2578b4d00c2136c1cc8363012a031441588bd050622ea062cf090706055c7aa852d015e01cc062411580020ac46b7410b819e045445240d78cfe06541d0400180c2136c08580010d8a046406b88bb11e21d94435892d11a2098c29688e10a9a15f468d89310ee6197c6844283840a3caa06bce4b0232042c26d80d705060a3447982630b02238a146c4db01ae0a0c0858119051a217c131858110b90a3626d80d70506042c08c81a1118a098c2c088c2850722f44568859034314b405782fe81af042c3af84db01ae068445e81c1915a3a9442c41a180c220aa08ac8570f3a229a06bc0610032172c06b84570216018400086c50232068406b81150b960b440bb875f095e3bec27984f909960e5c2c08365108a20d208ac0190b96142c3ed83a081af172c030800105a205dc0b981890d8a0b842e284af09b6123424285071bf2078471c80190382035c3f3811483c314cc29e41a18b96018400082d102ea171425786cf19960fca08cc58100c2304c2e5800105a205d436282e10b8a12bc08c807709e62d5c367832501ee38e40308c13064e0a74605411980c2172c00082d102e61b1417080190b8a12bc2bd845702322ecc1e483cf07c6228c60a41198b961714030801909d6115c283857b00020b440b986c505c212bc0e0810b0ebe018400c82e10002) (q (ReplayFast.packedGroup 6 0x62445741c39b7e005c3e2800112ea2be402a87c5089a160c2bb866d050102ae05780ab0385072e25482e5006e364a0e0ce250e39007600e81ca833306647a341358af604d20ccc60b0e1d05ce107880c828b1c6c2104129876e09ac1f2407980d221ba02ec57b025101463458e6e807300d45c6401b83ae2d5c09e82e303820dec60981cf014e25d4028807715f21f7c1a6836b002e00e46e28095033207440b982cf03b211541dc827900ba006c32686531bb6144411884b70b0e0f24149820d0312239403c814509c2305a0eccc1316ae01dc18f8017027a0764287825883b30b8c00b8c391eaa0b9422c865b0f1a1bfc63487690ddd07461a68077002e0b4466c86470ce20174124894308b2196c307878c8383205c5ab41a9841e07720ccce4b16ad04f6606878f16ad00ce09e80331c9d061e2f1869e82bb083c535804e80b7016c29a406d8d421a743728d1b049500b627f807b005a01b416d86890d1a334c360809d03ee07120aac4e1185104a603280091ef2080c1a5407380e60d240cc82448233029c12240f780d221b2004c0f70aaa04840044115898611c2072c2b701c9042e152843081fb05d412940f780ca1172077c6ad002d022630a85ec80bf089c188404f92562d5a00dc5ab00bd00660be825e802f005c02781d103b60194290852700ee093407b808900360ec473980191dc902260ec806500ee076c00b808901de03dc02781d109ae3e2400c83a08113005c032807701ee149c29081d903b607440278089098e132c367820b03020e72044c06500360f7c739801903c5013e00b806500ee04840ec85210a4e022427b85bd10a6013a07bc0fd03c102262c08671007e0842027c1d903b60452013c1c1117500660bd8d9f0351005e032801709ee005c25680190242007e24282828017002c6094017803204842ec801703b232943da401983b214a41ba8121004e000400f804f0c9a154c69e8018804f048403286ad00ee000425980170ce2162440685a504ca06c44a0401f8242005c35681d1004e019403b80010d760b440b9804f07020de41be8369084602245ae838f0d7a035442a859f003e077417e408982aa12f46498c6d17420eec646404f8d5a01941d04017809e022400b8209091e06c2027c089002e08242478c95024203dc02785d881ef1ab404480170412123c090806500ee2d3c1b082651825005e00b801f011206ba00bc01701ba02240b1836d06dd005e1ba81d103b6022409480dd0242019403b801f002e03dc0858f4503b21124362852906f2046419888948217019427b81d9007d03de090806500ee03dc0328089024213dc06581d900023db410340f79e8a22d2044c0650112048407b866f02ba111c28e8219021605d40c3825c82bb022409080f70cde2d04085c12106ea0da41bc839b062e20e207bc121021613da044c2c10242149c044815d05be381c0bd81750302237427b86db0895022616081210bb202240d281d900ee04846f180f71c4a214a044c1210bb2076403b8e071e8a13e413d88bd117e208c41984df01110b0625980010a523f4c59c4115822a03ba001c003183905164c8899b127205144cb4049858a02bc024429184d213840b8863f0cb90a0621c828083930c3c19a4019803207220cac0190329031600c80c4836700640d9428d8032151a145c01909890a0e00c854e80bf006402f42818032136212fc0190e45033600c80cc8257006409541f3803207ca12cc01908ad02e600c80b8849b00642ac42498032139a118c0190d55086600c85228423006432c420b8032092200dc0190035081600c87aa8407006433a41fb80320bea0d4c019035100a600c802883f3110433941e185ea171a08cc11913521a9c4d340e39e8a0004071417982f20e12083c037020d07262598e1909260be20d1c1ab02a1012e165804a811b188413582cb059a169c7ab808c83270f445b7411580ca01dc0d28de301ef019409088bd0a26064c1ba85270a5214845ae84c5131a21fc37e8dfa81df04847a2852906f2019445e81210a261b14077898d10fe267c296900307fe1de2077c1210d8a216407b88bb031e03ba07bc8bd0a5a22b2077c8bd02423ca431e88be809709ac357402f908e22d2001c00306ea30aa001cc250f1e2d640d18c23005e0ca41998377183e30a45c78fc506ca0dcc2d680031842309c1c08e970e2e00043b88115185900be02583cb0346308c02583d1176a03443c78b59005e309c1bb8b8f12f603bc1b286a9063a3082025c1a318460bbc2898193185a0dcc613862f0c12210c02584b106ca30841aa84090972164c501404b985a0dcc61386090346309417783d70a2618bc61185490f1e2d64614804b0766282c3bf87810bb21c1c33d8fb308de307c5ec84d701ee22aa0d1c1a3078e2ed20d1c1c905de30943c78b5901d60f1461683bf184e0ddc5c781a3066607e461441c9878a307c612878f16b20efc613832905de144c616862f0c1224420d1c513084e182409e862f02c225ca006c00d0209067e3638188833302544024195824a067c6f5817501450236129808d01a506261d3821104be2eca003ccc7000d060e01a860282ff0a040694177891e13347584141849e1fea096c10f0779047e3e482e9167d04662038edf0d4e10ac4a241158a921aca087c4df09c622fa085c66f0b42) (ReplayFast.packedGroup 6 0xdcc1a34125889e091201cc5ad0071047649e8c0c823308e465280208027120c24684cd09a213541458012822f08dc0c48020822308ec1098020821b028c16682cb000a051401040ff847a0082077c03f0c79039601f84f68147157411f8020805707f401040198056028c434801910ae10ac216886b1b7e21c2015c0ef01fe21c401580e481ff17c46f8402b90da03bc42d852d058a0a8c05188690bc200643fa886d0cce215c7ed873d0e920e8c015858b01fe21bc01f86711d5a36342ed811d04de34c401040ff8b22163c42f8ce110cd03be00c88571d320b5c430801910ae03bc438886d1d32027c43540ef81de006442b81530a1a0adc010886f0f8a0a5c436800102aa2162051c0a301cb3a6443540a390da0324438865f10b614b400c88570fea38543a687490e9e1e2468d8777013e218409785fb05460a4c0df80e50042216405182910b66342426e81e710be179c4378863037204a2072c0c910e221b400c88570fea027c43082a30bf604bc14981bf1c2a1d2468d87d310be028e436885b0a5a21640d381e6813f38543a587831a2e1d24376842f0bc60a6c749843b022e34ec01081ed01d61594158823c8053054c01040198e2200a400c856f10e100664348029003221b43eb886b0cce005c2f08429013e0e6436c8865056a3e9c42d88590eba217a014c0290e2221a2014c7d7048621c4435801910da199c00b85e1085200a43ca809f889e04641a48dbc80531f5c435824310e210a42f082bb004221bc22781910ad221b469d82990556218200cc7d710d621b4431801910e20b0c15c856f10de0ff41f68565099e216a00cc1330fae218c43582bb004221b43ba8789003221bc2b483fd0b7e09a442c40198ef61c843a880e502ce06443eb886310da21ac3338017005211ac213842910d204940ca88671b2e219400c8359013e03fa014c0e502ca1f5c431886b08d20fdc433810d0b3e1dcc376877b0dee064415d8021089e06544348d7b074633841f8885f02f604440f780a310c200a404f856081cb1f5c431886b02720ff41fb886f10ce04cc3bd87511c5e039209cc7d710d6091c3a787770267218c3eb886b10da21642d9885a81cb065443440219d322174072802111cd039646188e1031e238c33380170a1a23944578dbb0d0e35e471588d9084e0fbc3ee4021918622bc01085ff11c2238c0c786671b7635e415a81f911bd008607280af11c614b4470818f0cce24e47ba802112a21b643bd854d1a0e05c42a181bb0372253c472812984da0342072c8e1031e238c3338e151b7622ba010c8e311c21d4435287211af2385442684270042025400b80e5048a2542072c34906b20392082cd3d00023db2064c5ef087e3c6a039c0b10cce01ca00ccd290c9e110c0928dab06b2028c064801881ff03fc0ad4019803207ec1cb40ff883e0f1c1bf40e590e625646cc895281a300345ab40c196ae003403b40ab864a027614e889c80df1b2476a866a80d7023c27b403989ca030201bc181028100ce296823480370d0c00d833d041e068c109401b867a0d0c2dc85d911ca08ec13b872f02a22c7c769400d80c6003400d8b8c801b018c09e80391766019460c8037063e12a417586ff0df6334c382869b1826003403585650002305c0198bed00de00dc18f84a905d61c1435881f1020901be5d9813b039a302a019c769095200dc27f867719da00cc2fa809d1cda146c29d81390156061a035cbb3006e306425482eb0e021cdc60d806b17da19dc2fa85f31d2615a4202406b839a1572006c06500720c7c60c800d00c604f43ef8bb30952306c6b88c110ad6302c1208bfb05620b8c24b806f1e1d00360328063027a1f7c01c8bb3006e0c7c60c84a905d61bec3928c13001a0f0460880d11ae604ec605806b17f6104419e8c0e80d708ac05a806b00df09cc33b8bec801b02545d98c190952305425f800d030900e66098063027a019418f803b01ca12a46af806f00aa2f5c60782e50df61c0437f87070ee21d143b483db01fe30441e48c1b025200e42058c0b029208a41e18bfb04fa3052094c1d70816302a07fc03b00de01541a68d5f00c604f41718c13041e35dc2e681490266051c1f68ca50bfa0f4c10f8163035610dc1d68467128503960328c1881c323cc42f81a1118903662b988ba80ff2f4c35a8bec809324443cf84e5097501161ac83a0805b199c7ed874f0eee32ec3a486ed1a361d5408d842b031e14b4057804903d634b4426807f1b76390475380450982128401640c1821e22f2003c4fd1a8e001c3c840bd86662272052c7c90dfe1da4382869b0df6334c2538683030639347278fbd01821ada050c1d70107029422681c31b7e005c00485ff0c5e10e46ed8f670b0615dc00080d904e219b43b787a1059603340418281014204a407083910179028605081f2810709c41658001039e005c05d8de301fa06b458f80830052377407283d116ba0d1c48685bd18920b740ea84e1194231bc64e85e916f9039656f85bd0f660c943fc8b7c81b302840e188511b7e005c7b38ddb039e002407280d901fe378c3cb84f481ff1edc0c482651766226460a813f1815036625a80ff03ba036412d81ae81cb005c31785651ece376c00480e30a6a22fc15e80e504ca2d5c0e880290366062406c8249182506ce19289970366039c4ca41d183ba)))) (q (q (ReplayFast.packedGroup 6 0x1b643a880cc81af01cc00c80af016e24cc08d807f00d2031c65d874f0a1a24d4066c0b11c5e385449481f9114d01b605b89330b3e01cc03f87990612086c7b0810102ea23cc00c80af023614343388935016200fc16885d304c201b41e28dc8816f03242d6807308ce005c03f8019015e11f448680d7019a3c247e4883100e223cc06081a718c60e6448c8481016e368c63040cd81ae006403f8073015e11f4064811b1db6304c3a4874f1a3632ec06381b71b0a033448c40d78192035c48c8073003202bc33280e1012a02844028935085e029c45340e18192006403f8073015e11f4486866508ce005c0708103837e15d2070c531003202bc2338017023607a479686d906921d4423884270489035e064801900fe01cc057847d019b0e6448640c9819201fc27080730a5a119c00b811b08f23ab43bd8773084e1a9468d80190ede34b442681bf012a158445182a31d09032608d80730a5a3ca403f84e10cca16b4233801708f23cac756877b0ee60fe421386a50e42346c0b68019015e153442681a1012a03240668503120e09141cc83490b1a0bb2066c07f034a0064039801711d604141388f42819301cc00c884d012a14b42a681a502363ab42138467002e032447588e9020a0ac41ff8f671852226c14d88f68193109c23380171faa0ac41ff8f67114210bc49240bf83f20ad4053844f0d85027e1388dbf002e0fb422880a1017e15dc2c18ddb0e8e033203fc023117a006474c88bb02361efc3dd807f0a1a230406488951c2a027c45982a3098601ca064c07f0a1a230433888b500ee22f474c88bb0cce0acc17082b500420984035826d0d0201cc45888b30a5a0a642f186eb116e035c053880303263df2043c26b004101fe01388b4806b038403b83430ce201dc2ed858b063e075c14a80530192073403f807b1d32005c22c84ff00e6018c61c86df006a0ce40c187c90c3a1e440c580af018e1bec296865f0d3a334c04340538ce2014c0da40e1856219c47a281971fa6004c0d840c988e61eba016c5850041008e1cf831f00e622ec01187bf0f7622f400c80c9117200b4121889480470e7c01182a305621002011c8bd073e22ec08d8073118200643df87bb00460aec44a8e15013e130c4594023918222f445d86670236005c06b80e103221c4405381250ac2057c45c855111f60d2401140e1918222f400c88bb0cce046c3df87bb112a1ffc217811481af22f400c88bb0f7e1eec2138103089e1ffa061c1d3003102c615182b1056a23fc0108e93114d01ce03988ac813336fc00b83d101ad01ce070850d11ae3a6409b80190246234c4688515027235e43a780731976232c05880c3073201dc46484e316fe113c1b38373112e2dec5bb80991d8639ea058c073119601a41cc88c880e73a64468813902360064469865f002e04dc231852b0162232457187bd025201ca091c0e11d32005c09b88d1023604cc44b82e105661c4413680210246233c7f688c6826700644698e9911a2046c2178d8b1b1a138c29581331191048e0c8812302161abc7a3832b0b9a1182070c0e111a904de07088d51d32234401f82b100420a8c15a850d11ae225c74988c6821f18f401040e181c2043c4688069073e2322087c10f11ae04dc09cc42f0852225c38888ce826f038409b8018821f006412188970272109c215810e8273038409bc8d300d2232427085b702670e64465410f9e3617bc46740e18b5a038401388c881c30e6446984e1021e234400c85251195036606c826701c1043e09985ad073e043a099c5ad09ca0e7c4db84e11219046e0c78018822f13dc03284790d0e1dec3528721020a080458f41058a5a007c26d88f11d4e2134213809501f70e641bf8e3d11d903e62968d1b0ee615fc09b892e81bb03ec02dc0650002016c15a87d480b703e4026805b039a046202dc40d14d6398413f81230d76064432381c700b5013601f80dd000213b4032801f020a073436d86710506013424a851106ba3a8c1b383d281bb0374000801f01460444154833b02a23ebc58f8e5281bb0004088801f0676068a00fc3410962000400f40c5899210740bb401f80d6007c27b4071917a24cc13388f28093066479c403981ba03141c2877c804f3a6418f80490072043c0248039063e01c40348026821f01dc27b8b6481ef0ac40104079822e028a034c069003101c607b88bc804f3ccc0134049826622fc00b831f09ee01c40c882b500ee01e42de8b591266043c5c0844f04860aac15d8b7f0a06183c0244071926604e445f810f027e28544dd888f13020b14296806903163f5c0638d8113ca1a74319865f145604f439d888f0316046c209807107460f846708a1a827f199c09f88791296063c7ba413f9d5e14b446a4139917e0c7c27b813f021e04e209fca27130a10ac2178a23019228b209cc13f0cce11a409c88791eea252a09cc667084e10ac21781411eea04e20a0c8931ed23c6a09fc427002e28544dd888f130214b40c58d810cbe28ac15b876f185227ac14b8028827b03245104139937e03244dc4133917e04cc087831f09ee01dc03c8b7c8267005c51389bd112202bc034818f018e32ec3a7832108da19b415b84270c5a17bc511842b04862612024c8bf145a279c0248a2b11261b4c4df412985ee018c09441179ede045a092c0a7024904be15d80208253) (q (ReplayFast.packedGroup 6 0xb1c0258043189a30ac14e87a28087244448682c7041e098403f827100a2010c58f860f06450146486891100a230a46128043025a179445a83a5084e063404a807280a3083c06f829d0ad221d44b68969031e039a021cc29184e04b421785e4806f0b341658d88802b2d9c62b8c4d18560a7405e4005802a012c10782c7006e02c416387df03f20b2c107800512ea0cac02a814d06860bf47f1828c800b0b1c1a684610ed605640b08451059a0b2c163820f03be0d5c6e1865700a2001201bc0150096083c6bb82c7002a0c7c025820f006e25d40e7804300aa0bbc1bd8c3907aa0dac3cb81270a721db402b82e501021bfc3b480af0c4900de00a807f059a0b2c163804b041e01742ba805f00de00dc3d98539073e005c03a826d1dae022c7844075875e0c7c3b680170f66083c13885ad0f7100de3ef8037192a094406380b480df1f7c10782a10e660944787824f018d017e16682cb058e083c79f8e43013636b412a80fd04da0a84246828f055a2032003cc57186e001c622405d8686005616380bf002901660bf8820807328a414e897e802b0b3416380150176012c01c805900de01fc1e7807480b300e416682cb058e005405d804b041e01fc1e681dd04e20f0c1e78ce100ea190c25a816b05123c1a01cc2cb058e005405d804b041e0164136807f013200e43fd8c9507960a2476c4059859a0b2c163801501760c7c025820f00fe09c47a3809900720f2c1a381c91e7601642ff83671c461cb202cce6f101a322c1e0816b19c20e4402c40399e720674049870f0376088c5d640158f9e0b3416380bb063e012c00a826d00ba01fc7a38ffb007201bc03a83d118723cec6f086ff0ed2024201ccf4b041e02640b1865501ea0f5200ac7cf05960b1c05d804b041e017c03f8271002a1e6c7fd803912863fdc35182a70142022201cced7022633846ab83c905e600e2048c7611f7a1cb43ad86950fdd017e16682cb058e02ec025807f0f363fec79c809901223fdc21c82a70732017a048c20f04e2093c3e780b7128606ac7b0830d01d204ac24f80910ae9026679c8539130e085c04c40b781e202dc1f440bb85de378c1a34099969606ec5d6408d925a022e270892e809701fc01082c700961f540e78f228097012c010826b00ee01cc0318017073e006449680c31fae23c202bc00318562fbc5da8bfd03963082025c02101ee015c11282330096073c0468f470fda261c024870f0a9615c479d826f004e026405d404b8042015c119822501ee012c7a38f390eb6261c16c870e809703dc01081df04d6012c6f18f5702fa3c7c28f84a480af03dc0108057039e02347a3808b044e09bc135802701ae1fb479c8f3b0f921c1434d86f501c21cb473587ef04e61a5414f890d0f5a14fc40c40e18fda3ce4651807d1cae3efc3d685631031035e0e780d70f36242417783cb0e721e8a045c057004203dc046808b0f3502ee1778910811702343878049059a09bc135807301c215143008629021a022c6e1405781ee00840ef80bb044e03bc61c81690392039413580571e763d1c3ad898705d613fc37d879119a63fec13a83710e59015e78f80f3035e3d5c6f183a100ae147a072c003176a359c5fe40bb81ee077c01080f7047a09bc135807301760392077c0f706ee077a072c79b00921c3c05080e181c22f940d388f681c316c449b40d980d201fa06bc3cb1fd101be7e9806e81a7103402680ca819b163c2dd40c7850e0a1406a80d307263c1c21a40b180ee01943ef80bf07cd01c6038807301b224bc0d0886e815f3354668408198a62ef461a8bf71886165404086fb0dfe334c3b481c50532351a04ac6671ba9005e039806d08ce005c00c80af0ef61dcc3528d1b109a34b404a8102815f01b400c807300fe046c3338dbb1af2109c0578f750a5a02dc233801701621b643528721109a025406380d706fe36dc06640d7816e01fc036866700e6046c00c8f75018e0bbc48740c780da199c00c807300fe046c6dd8d7901621b64352884d1a1202bc06381bb012a1c8436a86e5084e3dd41308467002e09b407085c111d60bbc06b40e180da006403f80730cce342426d811b1b7635e42138467002e04d413680b10db21a9442680af018e018c04a87211eea03841b280e5074224442ba81ff039a3fea072c01906ca01cc08d86671b7635e42138467002e0912070c06d003201cc03f811b0cce36ec6bc842708ce005c09a806306fe0d246cc80e501e60382072c0450751038600c80730236199c6dd8d79084e119c00b837f0ce20d1c1cc83951226167c34c85070409035e07d88ea816301b400c807f00e602bc23380171a5a341c0df80b10ae903364878399123502c605b806d003201cc03f811b0cce36ec6bc80cd014202c2066c50d04da23dc70a80a7113502c6053814280db02dc03f89330a1a24d40368261019a008413188f31fa6013405880e4819b0984066406d816e24cc03680c1804209bc066406d816e24cc28689350ce201b4039807f01ae03041708069114e243414e804d006a3f4c69e878b18fd035e28689350cc2006405789210fce09b447981a7021216641fd81f50dd21b8c373863b0a5e1d443c186d703ca035c453829d08b5035e08d82b503f238bc49440cd856203ba036c0b71266035c486806d123201cc08d807f0a1a194449a88f30eba) (ReplayFast.packedGroup 5 0xb341a7824f04a200240e782a1003e0f6419d80568013000c00f806503be010402c8025051e02e4143853701a90016001801f00c21b84001801f00e6005c1cf8065058e077c0df80410042018407f808709b60f640a887eb08ee02a4036892f0a5a36742bf40038006001415a80910076020435d81471abe0d3432381190a6a012c0974005800600140288090800b01f4001809100a2000c048806501ee00140068d5f00fe11643c6800f001200b41e782570cb6183c0a7400f88b20c7c1f585b9055e182c2b687850e060d0c17286de8007122c0408091001a003c001805300fe109401a821d0f19000e0408091003600340078065063e008c13487df1152004c6478425043a03b400182a3056e0d0c48089370dbe3a4c3dc40139b5a004c0b986170ede01ba007c08100e6043c02e80f700ca0c7c045802d00fe0244006806d0686003c0158fc900c610943c68c8f08b2250c06781570c1e141409d888c80c70d346d68af9091a0d5a007cc3900da1f7c031807f1c8601e40a784250f1a116436f865f00e2356430782d30032030c046800f02290246040807f01763d12036c06d1259022e040808981ee028a040c065000901f60328007021d000e6128bb51852000c0838bd880b3083c02c40218936008202dc20f00b501d610780c48027083c009406f841e067a033c20f02f1017e107838480bb165c0104057841e1e5a02ac22f004101461078d768097083c0334049841e036a022c20f1065010e10784b48073083c73f4037841e29aa004c22d0041001e0028077058e001c0048037000e0b3416580391d3209b403f80d916ca138c039848900da2d440d389e28073009c0034037800e0b1c01b80098012009a01bc007058e012c74c807f01b22d641c4801580da00e2003c2cd05960b1c0258007002a0024107809e802b0014488804b000e0b1c00a807f05960b341368489009200dc1e7820f0132383c3fd4037800a001c1638911002a01fc13682cd0596042c0598ffa802b001c2278005000e244408582cd05960b1c025820f00fe09c405381df1ff6057c65584651e060952003c037002a010c16380090bfe00141d0837306ce005c1c083bd000d010e1638015001200dc16580050096083c35182a70bde01fc138816f0b7a312c62489ff121d0056022807f000a09b40218911006e2434163804b002a145c1bd83a106e60d9c0ff872d1e721fb479d807d053a0ce2022c043000a244401b82cd05960b1c025820f04c201fc138805119c20c1424883c10091010e0028911006e0b1c025820f008609b403f8ffb00aa12f41d0804503fd015661380ab16c5010e0028911006e))) (q (ReplayFast.packedGroup 4 0x174039804d001e01b403f8fcd09b6019400981df0106005c07186f31ea2182c0084017834a006429680f90a99004e02684db037e004c071882b0b6a21bc07c8d2c802713346d381b100560072007c003000a019400f80f7001d004603f88711262046c06481430129002600280110006002403f811101a6028c15f82a3059200e40db80750f4e2eb41108be8801300140518073058a0014001801f09b601940e681d7001100460028088801f0c7c60689551816306460d860b08fd003601885af063e034460c8c0d18362e345f6811f17ae0b4c0cd8677014a01ec38280470021002618f80d1176630646068bed06a22e32002c003068a000c04782cb058e000c030801f00ca0c7c2d7800500120e7c00681cf007a029c033805f0092010c76c845f0b52204c050838106e20ba405b86fb19ae052a006c009069e00141cf82c700e6000c030826109b601940ef8017037e04c44e4830500da24bc0ab8d2d0cc61f1436a8931123e1e242b480cc80130194001806100120e7c039802100fe021c16380a1002e1d8c4988be717b2182c5f4400980ca0b1c0ef800300e6001403f80871f9a0b2c1cf80170052002400c892f022e24b2004c261015a0154497806d1262198c296892711e21d8c042891e800b0014163800300c20a842068fcd0596) (q (ReplayFast.packedGroup 3 0x14170850d1d32000401f81bd002a002c04e8910801701a41c4400180e63a64286800505c2000c004807f00ee00d415184db0002032c005806900da227448888630066242a005c15d057d002603f800300ee001406084f7004e3d14003802f00ba378c0e04007921a13dc03f8841182d0016090800700d6000e001834500060004004800f000a000c02d80d3009a019400586c5104610cc277807f1f9215140d489431b4e038c379860b1ea1002e004800f000a000c02d80d301d6007c032831f054607340eb803700620cdc005804f023a01fc0d48da701c63d440068215012e029462e400f8012001400180dd01ee) (ReplayFast.packedGroup 0 0x1400180090002009c02280068003002403f800300ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22377 : (runProg 6 (evenMask 217) (s22377,get4 s22377 0) p22377).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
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
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h12 h18 h76 h82 h84 h86 h88 h96 h102 h104 h106 h108
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u86 Z1210 86) 88) 96)
  have u72 := (R u96 (R u88 (R u86 Z1222 86) 88) 96)
  have u120 := (R u96 (R u88 (R u86 Z1223 86) 88) 96)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s22377 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4176,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1273,Z5781,Z1273,Z1273⟩,⟨(R (R Z2264 u12 12) u42 42),(R (R (R Z7222 u18 18) u82 82) u108 108),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,Z3182⟩,⟨⟨(R u1 Z213 1),(R Z4825 u72 72),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1479,(R Z6151 u108 108),Z1479,Z1479⟩,⟨(R u49 Z2524 49),Z7641,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3325⟩,⟨⟨Z512,(R (R Z5000 u12 12) u76 76),Z512,Z512⟩,⟨Z1787,Z6572,Z1787,Z1787⟩,(R u49 Z2719 49),Z3637⟩,⟨⟨(R u79 Z751 79),Z5188,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1977,Z6881,Z1977,Z1977⟩,(R u106 Z3007 106),Z3843⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4370,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1304,Z5864,Z1304,Z1304⟩,⟨Z2344,(R (R Z7240 u18 18) u82 82),Z2344,Z2344⟩,Z3217⟩,⟨⟨(R u102 (R u86 Z283 86) 102),(R (R Z4915 u12 12) u76 76),(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨(R u96 Z1527 96),(R (R Z6196 u18 18) u82 82),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u49 Z2542 49),(R Z7846 u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3394⟩,⟨⟨(R u79 Z646 79),(R (R (R Z5044 u12 12) u76 76) u120 120),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1820,Z6659,Z1820,Z1820⟩,(R u102 (R u86 Z2789 86) 102),Z3686⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5276 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R u104 (R Z2081 u72 72) 104) u120 120),Z6988,(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R u104 (R Z2081 u72 72) 104) u120 120)⟩,(R u127 Z3051 127),(R Z3907 u84 84)⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4502 u120 120),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1343,Z5996,Z1343,Z1343⟩,⟨(R u106 Z2381 106),(R (R (R Z7267 u18 18) u82 82) u108 108),(R u106 Z2381 106),(R u106 Z2381 106)⟩,(R u63 Z3244 63)⟩,⟨⟨Z364,(R (R (R Z4936 u12 12) u76 76) u84 84),Z364,Z364⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6232 u18 18) u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u49 Z2598 49),Z3467⟩,⟨⟨Z691,(R (R Z5070 u84 84) u120 120),Z691,Z691⟩,⟨(R u104 Z1856 104),Z6720,(R u104 Z1856 104),(R u104 Z1856 104)⟩,(R (R Z2883 u24 24) u40 40),Z3742⟩,⟨⟨Z1038,Z5517,Z1038,Z1038⟩,⟨(R u106 Z2168 106),(R (R Z7051 u18 18) u82 82),(R u106 Z2168 106),(R u106 Z2168 106)⟩,Z3096,(R (R (R Z4062 u12 12) u76 76) u87 87)⟩⟩,⟨⟨⟨Z139,(R (R (R Z4739 u12 12) u72 72) u76 76),Z139,Z139⟩,⟨Z1394,Z6087,Z1394,Z1394⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7333,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u65 Z446 65),(R (R Z4975 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6448,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2665,Z3572⟩,⟨⟨Z722,Z5128,Z722,Z722⟩,⟨Z1917,(R (R (R Z6759 u18 18) u82 82) u108 108),Z1917,Z1917⟩,(R u113 Z2958 113),Z3793⟩,⟨⟨Z1141,Z5615,Z1141,Z1141⟩,⟨Z2193,(R (R (R Z7183 u18 18) u82 82) u108 108),Z2193,Z2193⟩,(R u63 Z3127 63),(R (R Z4108 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4198 u84 84),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1285,Z5785,Z1285,Z1285⟩,⟨Z2300,(R (R Z7226 u18 18) u82 82),Z2300,Z2300⟩,Z3194⟩,⟨⟨(R u65 Z227 65),(R Z4894 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1492,Z6159,Z1492,Z1492⟩,⟨(R u113 Z2528 113),Z7687,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3351⟩,⟨⟨(R u15 Z531 15),(R (R Z5016 u12 12) u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1796,Z6587,Z1796,Z1796⟩,(R u113 Z2739 113),Z3644⟩,⟨⟨Z758,Z5192,Z758,Z758⟩,⟨(R Z2002 u40 40),(R (R Z6902 u18 18) u82 82),(R Z2002 u40 40),(R Z2002 u40 40)⟩,Z3013,Z3860⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4409 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1320,(R Z5870 u120 120),Z1320,Z1320⟩,⟨Z2351,(R (R Z7245 u18 18) u82 82),Z2351,Z2351⟩,Z3225⟩,⟨⟨Z300,(R (R Z4919 u12 12) u76 76),Z300,Z300⟩,⟨(R u86 Z1531 86),(R (R Z6204 u18 18) u82 82),(R u86 Z1531 86),(R u86 Z1531 86)⟩,(R u49 Z2547 49),Z3412⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5048 u12 12) u76 76) u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1827,Z6672,Z1827,Z1827⟩,(R u102 (R u86 Z2799 86) 102),Z3701⟩,⟨⟨Z923,(R Z5306 u84 84),Z923,Z923⟩,⟨(R Z2105 u42 42),(R Z7028 u108 108),(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R u127 Z3062 127),(R Z3978 u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4696,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1364,(R Z6011 u108 108),Z1364,Z1364⟩,⟨(R u106 Z2387 106),(R (R (R Z7283 u18 18) u82 82) u108 108),(R u106 Z2387 106),(R u106 Z2387 106)⟩,(R u127 Z3250 127)⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R (R Z4956 u12 12) u76 76) u87 87),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u96 (R u88 Z1646 88) 96),(R Z6275 u108 108),(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,(R u113 Z2622 113),Z3506⟩,⟨⟨Z703,(R Z5092 u87 87),Z703,Z703⟩,⟨Z1871,Z6728,Z1871,Z1871⟩,(R u49 Z2920 49),Z3758⟩,⟨⟨(R u86 Z1058 86),Z5528,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u106 Z2172 106),Z7107,(R u106 Z2172 106),(R u106 Z2172 106)⟩,Z3106,(R (R Z4070 u12 12) u76 76)⟩⟩,⟨⟨⟨Z160,(R (R (R Z4746 u12 12) u72 72) u76 76),Z160,Z160⟩,⟨Z1409,Z6108,Z1409,Z1409⟩,⟨Z2467,Z7426,Z2467,Z2467⟩,(R u127 Z3291 127)⟩,⟨⟨(R u65 Z452 65),(R (R Z4979 u12 12) u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1735 u38 38),Z6527,(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2671,Z3578⟩,⟨⟨(R u15 Z730 15),Z5151,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R (R Z6763 u18 18) u82 82),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,Z2978,Z3813⟩,⟨⟨(R Z1153 u24 24),Z5671,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2214,(R (R Z7187 u18 18) u82 82),Z2214,Z2214⟩,(R u63 Z3140 63),(R (R (R Z4112 u12 12) u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4214 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1289,Z5828,Z1289,Z1289⟩,⟨Z2317,(R (R Z7232 u18 18) u82 82),Z2317,Z2317⟩,Z3200⟩,⟨⟨(R u65 Z239 65),(R (R Z4901 u72 72) u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1496 u95 95),(R (R Z6172 u18 18) u82 82),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u113 Z2532 113),Z7697,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3357⟩,⟨⟨(R u79 Z556 79),(R (R Z5020 u12 12) u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1809,Z6607,Z1809,Z1809⟩,Z2750,Z3661⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R Z5223 u84 84),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u104 Z2010 104),(R (R Z6907 u18 18) u82 82),(R u104 Z2010 104),(R u104 Z2010 104)⟩,(R u63 Z3025 63),Z3874⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4446,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1327,Z5930,Z1327,Z1327⟩,⟨(R (R Z2369 u38 38) u42 42),(R (R Z7251 u18 18) u82 82),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,Z3229⟩,⟨⟨(R u15 Z309 15),(R (R (R Z4924 u12 12) u76 76) u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u96 (R u86 Z1537 86) 96),(R (R (R Z6216 u18 18) u82 82) u108 108),(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,(R u113 Z2570 113),Z3420⟩,⟨⟨Z669,(R (R Z5053 u12 12) u76 76),Z669,Z669⟩,⟨Z1834,(R Z6684 u108 108),Z1834,Z1834⟩,(R u63 Z2826 63),Z3725⟩,⟨⟨(R (R Z965 u84 84) u87 87),(R Z5418 u87 87),(R (R Z965 u84 84) u87 87),(R (R Z965 u84 84) u87 87)⟩,⟨(R u106 Z2112 106),(R (R Z7040 u18 18) u82 82),(R u106 Z2112 106),(R u106 Z2112 106)⟩,Z3085,(R Z4002 u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4720,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1371,Z6031,Z1371,Z1371⟩,⟨(R u106 Z2393 106),(R (R Z7287 u18 18) u82 82),(R u106 Z2393 106),(R u106 Z2393 106)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4962 u12 12) u76 76) u87 87),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u96 (R Z1655 u95 95) 96),Z6348,(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,(R u113 Z2633 113),Z3525⟩,⟨⟨Z709,Z5105,Z709,Z709⟩,⟨(R Z1893 u38 38),(R (R Z6748 u18 18) u82 82),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u113 Z2940 113),Z3762⟩,⟨⟨(R u88 (R u86 Z1106 86) 88),(R Z5548 u120 120),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u106 Z2182 106),Z7167,(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3115,(R (R Z4082 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R (R Z4750 u12 12) u72 72) u76 76),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R (R Z1444 u76 76) u84 84),Z6131,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R Z2478 u40 40),Z7567,(R Z2478 u40 40),(R Z2478 u40 40)⟩,(R u127 (R u96 Z3297 96) 127)⟩,⟨⟨(R (R Z483 u12 12) u42 42),(R (R Z4987 u12 12) u76 76),(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨(R u106 Z1753 106),Z6548,(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R (R Z2695 u84 84) u120 120),Z3596⟩,⟨⟨(R u15 Z741 15),Z5155,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1959 102),Z6835,(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R Z2990 u42 42),Z3823⟩,⟨⟨Z1241,Z5762,Z1241,Z1241⟩,⟨(R Z2238 u108 108),(R (R Z7192 u18 18) u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u127 Z3154 127),(R (R Z4120 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4242 u84 84) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1295,Z5856,Z1295,Z1295⟩,⟨Z2338,(R (R Z7236 u18 18) u82 82),Z2338,Z2338⟩,Z3210⟩,⟨⟨Z258,(R (R Z4907 u12 12) u76 76),Z258,Z258⟩,⟨Z1507,(R (R Z6188 u18 18) u82 82),Z1507,Z1507⟩,⟨(R u113 Z2536 113),Z7733,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3378⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5033 u12 12) u76 76) u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1814,Z6616,Z1814,Z1814⟩,(R (R Z2776 u22 22) u38 38),Z3668⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5232 u84 84) u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u102 Z2057 102) 104),(R (R (R Z6912 u18 18) u82 82) u108 108),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,(R u63 Z3037 63),Z3881⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4462,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1336 u82 82),(R (R Z5963 u18 18) u82 82),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R u106 Z2375 106),(R (R Z7255 u18 18) u82 82),(R u106 Z2375 106),(R u106 Z2375 106)⟩,(R u63 Z3235 63)⟩,⟨⟨(R u79 Z341 79),(R (R (R Z4932 u12 12) u76 76) u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u96 Z1542 96),(R (R Z6224 u18 18) u82 82),(R u96 Z1542 96),(R u96 Z1542 96)⟩,Z2594,Z3460⟩,⟨⟨Z682,(R Z5059 u84 84),Z682,Z682⟩,⟨Z1848,Z6712,Z1848,Z1848⟩,Z2860,Z3730⟩,⟨⟨Z979,(R Z5501 u87 87),Z979,Z979⟩,⟨Z2125,(R (R Z7045 u18 18) u82 82),Z2125,Z2125⟩,Z3091,(R (R Z4052 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R (R Z4734 u12 12) u72 72) u76 76) u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1389 u95 95),Z6071,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7291 u18 18) u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 (R Z3263 u95 95) 127)⟩,⟨⟨(R u65 Z434 65),(R (R Z4966 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6428,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2645,Z3542⟩,⟨⟨Z718,(R Z5112 u120 120),Z718,Z718⟩,⟨(R u102 Z1899 102),(R (R Z6753 u18 18) u82 82),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u113 Z2952 113),Z3769⟩,⟨⟨(R u88 (R u86 Z1117 86) 88),(R Z5581 u120 120),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R (R u106 Z2186 106) u108 108),(R (R Z7177 u18 18) u82 82),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,(R Z3121 u108 108),(R (R Z4100 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R Z4766 u72 72),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1465,Z6139,Z1465,Z1465⟩,⟨(R u49 Z2510 49),Z7635,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3319⟩,⟨⟨(R u106 Z503 106),(R (R Z4996 u12 12) u76 76),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1770,Z6556,Z1770,Z1770⟩,(R (R Z2699 u84 84) u120 120),Z3620⟩,⟨⟨(R u79 Z746 79),Z5178,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z6851 u108 108),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,(R u106 Z3001 106),Z3830⟩,⟨⟨Z1259,Z5777,Z1259,Z1259⟩,⟨Z2248,(R (R Z7199 u18 18) u82 82),Z2248,Z2248⟩,(R u127 Z3165 127),Z4142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4182,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1274,Z5782,Z1274,Z1274⟩,⟨(R (R Z2266 u12 12) u42 42),(R (R Z7223 u18 18) u82 82),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,Z3183⟩,⟨⟨(R u65 Z221 65),(R Z4862 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1480,(R Z6152 u108 108),Z1480,Z1480⟩,⟨(R u113 Z2525 113),Z7642,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3326⟩,⟨⟨(R u15 Z524 15),(R (R Z5001 u12 12) u76 76),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1788,Z6579,Z1788,Z1788⟩,(R u113 Z2727 113),Z3639⟩,⟨⟨(R u79 Z753 79),Z5189,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1989,(R (R Z6884 u18 18) u82 82),Z1989,Z1989⟩,(R u106 Z3008 106),Z3847⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4374,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1307,(R Z5866 u120 120),Z1307,Z1307⟩,⟨Z2345,(R (R Z7242 u18 18) u82 82),Z2345,Z2345⟩,Z3220⟩,⟨⟨(R u102 Z291 102),(R (R Z4916 u12 12) u76 76),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u96 (R u86 Z1528 86) 96),(R (R Z6199 u18 18) u82 82),(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,(R u49 Z2543 49),Z3395⟩,⟨⟨(R u79 Z647 79),(R (R Z5045 u12 12) u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1821,Z6660,Z1821,Z1821⟩,(R u102 Z2796 102),Z3688⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5298 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2083,(R Z6996 u108 108),Z2083,Z2083⟩,(R u127 Z3056 127),Z3923⟩⟩,⟨⟨⟨Z88,Z4585,Z88,Z88⟩,⟨Z1355,Z5999,Z1355,Z1355⟩,⟨(R u102 Z2383 102),(R (R Z7268 u18 18) u82 82),(R u102 Z2383 102),(R u102 Z2383 102)⟩,(R u63 Z3247 63)⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R (R Z4952 u12 12) u76 76) u87 87),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6255,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u49 Z2609 49),Z3498⟩,⟨⟨Z694,(R Z5071 u84 84),Z694,Z694⟩,⟨(R u104 Z1857 104),Z6721,(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R (R Z2884 u24 24) u40 40),Z3745⟩,⟨⟨(R Z1046 u22 22),(R Z5518 u120 120),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u106 Z2169 106),(R (R Z7052 u18 18) u82 82),(R u106 Z2169 106),(R u106 Z2169 106)⟩,Z3097,(R (R (R Z4064 u12 12) u76 76) u87 87)⟩⟩,⟨⟨⟨Z141,(R (R (R Z4741 u12 12) u72 72) u76 76),Z141,Z141⟩,⟨Z1396,Z6095,Z1396,Z1396⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7341,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4976 u12 12) u76 76) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1712,Z6472,Z1712,Z1712⟩,Z2666,Z3574⟩,⟨⟨Z723,Z5134,Z723,Z723⟩,⟨Z1923,(R (R Z6760 u18 18) u82 82),Z1923,Z1923⟩,Z2961,Z3794⟩,⟨⟨Z1142,(R Z5647 u120 120),Z1142,Z1142⟩,⟨Z2197,(R (R Z7184 u18 18) u82 82),Z2197,Z2197⟩,(R u63 Z3128 63),(R (R (R Z4109 u12 12) u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4199 u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1286,Z5788,Z1286,Z1286⟩,⟨Z2303,(R (R Z7227 u18 18) u82 82),Z2303,Z2303⟩,Z3195⟩,⟨⟨(R u65 Z232 65),(R Z4896 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1493,Z6163,Z1493,Z1493⟩,⟨(R u113 Z2529 113),(R Z7692 u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3352⟩,⟨⟨(R u79 Z550 79),(R (R Z5017 u12 12) u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1799,Z6588,Z1799,Z1799⟩,(R u113 Z2743 113),Z3645⟩,⟨⟨(R u15 Z760 15),(R (R Z5208 u84 84) u87 87),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 Z2004 104),(R (R Z6904 u18 18) u82 82),(R u104 Z2004 104),(R u104 Z2004 104)⟩,Z3018,Z3861⟩⟩,⟨⟨⟨Z35,(R Z4410 u120 120),Z35,Z35⟩,⟨Z1321,Z5871,Z1321,Z1321⟩,⟨Z2352,(R (R Z7246 u18 18) u82 82),Z2352,Z2352⟩,Z3226⟩,⟨⟨(R u15 Z302 15),(R (R Z4920 u12 12) u76 76),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u86 Z1534 86),(R (R Z6211 u18 18) u82 82),(R u86 Z1534 86),(R u86 Z1534 86)⟩,(R u49 Z2549 49),Z3413⟩,⟨⟨(R u79 Z658 79),(R (R Z5050 u12 12) u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1828,(R Z6676 u108 108),Z1828,Z1828⟩,(R u63 Z2814 63),Z3703⟩,⟨⟨Z941,(R Z5309 u84 84),Z941,Z941⟩,⟨(R Z2107 u42 42),Z7031,(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u127 Z3063 127),(R (R Z3982 u72 72) u84 84)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4701,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1366,(R Z6012 u108 108),Z1366,Z1366⟩,⟨Z2390,(R (R (R Z7284 u18 18) u82 82) u108 108),Z2390,Z2390⟩,(R u127 Z3251 127)⟩,⟨⟨Z406,(R (R (R Z4958 u12 12) u76 76) u87 87),Z406,Z406⟩,⟨(R u96 (R u88 Z1649 88) 96),(R Z6276 u108 108),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,(R u113 Z2623 113),Z3517⟩,⟨⟨Z704,(R Z5100 u87 87),Z704,Z704⟩,⟨Z1885,(R (R Z6731 u18 18) u82 82),Z1885,Z1885⟩,(R u49 Z2921 49),Z3759⟩,⟨⟨(R Z1075 u87 87),(R Z5529 u120 120),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u106 Z2179 106),Z7117,(R u106 Z2179 106),(R u106 Z2179 106)⟩,Z3108,(R (R Z4072 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z4747 u12 12) u72 72) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u96 Z1421 96),Z6112,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R Z2475 u40 40),Z7436,(R Z2475 u40 40),(R Z2475 u40 40)⟩,(R u127 Z3293 127)⟩,⟨⟨Z459,(R (R Z4981 u12 12) u76 76),Z459,Z459⟩,⟨(R Z1736 u42 42),Z6536,(R Z1736 u42 42),(R Z1736 u42 42)⟩,Z2681,Z3579⟩,⟨⟨(R u15 Z732 15),Z5152,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z6774 u108 108),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,(R Z2986 u42 42),Z3814⟩,⟨⟨(R Z1154 u24 24),Z5703,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2230,(R (R Z7189 u18 18) u82 82),Z2230,Z2230⟩,(R u127 Z3151 127),(R (R Z4114 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4222 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1291,Z5853,Z1291,Z1291⟩,⟨Z2318,(R (R (R Z7233 u18 18) u82 82) u108 108),Z2318,Z2318⟩,Z3201⟩,⟨⟨Z244,(R Z4903 u72 72),Z244,Z244⟩,⟨(R Z1497 u95 95),(R (R Z6175 u18 18) u82 82),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u113 Z2533 113),Z7708,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3359⟩,⟨⟨(R u79 Z557 79),(R (R Z5030 u12 12) u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1810,(R Z6611 u108 108),Z1810,Z1810⟩,Z2753,Z3663⟩,⟨⟨(R u79 Z788 79),(R Z5225 u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 Z2013 104),(R (R Z6908 u18 18) u82 82),(R u104 Z2013 104),(R u104 Z2013 104)⟩,(R u63 Z3030 63),Z3875⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4450,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1330,(R Z5934 u108 108),Z1330,Z1330⟩,⟨(R (R Z2370 u38 38) u42 42),(R (R (R Z7252 u18 18) u82 82) u108 108),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,(R u63 Z3232 63)⟩,⟨⟨(R u15 Z315 15),(R (R (R Z4925 u12 12) u76 76) u84 84),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u96 Z1538 96),(R (R Z6219 u18 18) u82 82),(R u96 Z1538 96),(R u96 Z1538 96)⟩,(R u113 Z2572 113),Z3451⟩,⟨⟨Z671,(R (R (R Z5054 u12 12) u76 76) u120 120),Z671,Z671⟩,⟨Z1838,(R Z6688 u108 108),Z1838,Z1838⟩,(R u127 Z2846 127),Z3726⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R Z5423 u87 87),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u106 Z2113 106),(R (R Z7041 u18 18) u82 82),(R u106 Z2113 106),(R u106 Z2113 106)⟩,Z3086,(R Z4042 u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4722 u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1375,(R (R Z6035 u18 18) u82 82),Z1375,Z1375⟩,⟨(R u102 Z2394 102),(R (R Z7288 u18 18) u82 82),(R u102 Z2394 102),(R u102 Z2394 102)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u1 Z421 1),(R (R (R (R Z4963 u12 12) u76 76) u87 87) u120 120),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6411,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2634 113),Z3536⟩,⟨⟨Z710,Z5107,Z710,Z710⟩,⟨(R Z1894 u38 38),(R (R Z6749 u18 18) u82 82),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u113 Z2943 113),Z3763⟩,⟨⟨(R u86 Z1110 86),Z5550,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R (R u106 Z2183 106) u108 108),(R (R Z7173 u18 18) u82 82),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,(R Z3118 u108 108),(R (R Z4084 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R Z4754 u72 72),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1447,Z6132,Z1447,Z1447⟩,⟨(R Z2479 u40 40),Z7577,(R Z2479 u40 40),(R Z2479 u40 40)⟩,(R u127 (R u96 Z3300 96) 127)⟩,⟨⟨(R Z484 u42 42),(R (R (R Z4988 u12 12) u76 76) u120 120),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z6551 u108 108),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,(R (R Z2696 u84 84) u120 120),Z3603⟩,⟨⟨(R u79 Z742 79),Z5156,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6836,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,(R Z2991 u42 42),Z3826⟩,⟨⟨Z1247,Z5763,Z1247,Z1247⟩,⟨(R Z2240 u108 108),(R (R Z7194 u18 18) u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u127 Z3162 127),(R Z4122 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4250 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1298,Z5858,Z1298,Z1298⟩,⟨Z2340,(R (R Z7237 u18 18) u82 82),Z2340,Z2340⟩,Z3214⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z4908 u12 12) u76 76),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1510,(R (R Z6191 u18 18) u82 82),Z1510,Z1510⟩,⟨(R u113 Z2537 113),(R Z7736 u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3380⟩,⟨⟨(R u15 Z622 15),(R (R Z5034 u12 12) u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1815,Z6623,Z1815,Z1815⟩,(R (R Z2778 u22 22) u38 38),Z3670⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5234 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u102 Z2058 102) 104),(R (R Z6913 u18 18) u82 82),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,(R u127 Z3045 127),Z3883⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4466,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1338 u82 82),(R (R Z5964 u18 18) u82 82),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2378,(R (R Z7256 u18 18) u82 82),Z2378,Z2378⟩,(R u63 Z3238 63)⟩,⟨⟨(R u79 Z344 79),(R (R (R Z4933 u12 12) u76 76) u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u86 Z1543 86),(R (R Z6227 u18 18) u82 82),(R u86 Z1543 86),(R u86 Z1543 86)⟩,(R u49 Z2595 49),Z3462⟩,⟨⟨Z688,(R Z5063 u84 84),Z688,Z688⟩,⟨(R u104 Z1850 104),Z6713,(R u104 Z1850 104),(R u104 Z1850 104)⟩,Z2870,Z3733⟩,⟨⟨Z980,(R Z5504 u87 87),Z980,Z980⟩,⟨Z2128,(R (R (R Z7048 u18 18) u82 82) u108 108),Z2128,Z2128⟩,Z3093,(R (R (R Z4053 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R (R Z4736 u12 12) u72 72) u76 76) u87 87),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1390 u95 95),Z6079,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7292 u18 18) u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3264⟩,⟨⟨(R u65 Z437 65),(R (R Z4969 u12 12) u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6431 u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2647,Z3543⟩,⟨⟨Z719,Z5117,Z719,Z719⟩,⟨(R u102 Z1901 102),(R (R Z6754 u18 18) u82 82),(R u102 Z1901 102),(R u102 Z1901 102)⟩,(R u113 Z2953 113),Z3771⟩,⟨⟨(R u88 (R u86 Z1118 86) 88),Z5583,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u106 Z2187 106),(R (R Z7178 u18 18) u82 82),(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R Z3122 u108 108),(R (R Z4102 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4767 u72 72),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1470,Z6140,Z1470,Z1470⟩,⟨(R u49 Z2511 49),Z7637,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3320⟩,⟨⟨(R u106 Z504 106),(R (R Z4997 u12 12) u76 76),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1782,Z6559,Z1782,Z1782⟩,Z2700,Z3632⟩,⟨⟨(R u79 Z747 79),(R Z5184 u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6860,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,(R u106 Z3003 106),Z3831⟩,⟨⟨Z1260,Z5778,Z1260,Z1260⟩,⟨Z2250,(R (R Z7215 u18 18) u82 82),Z2250,Z2250⟩,(R u127 Z3166 127),Z4158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4188,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1282,(R Z5783 u120 120),Z1282,Z1282⟩,⟨(R (R Z2268 u12 12) u42 42),(R (R Z7224 u18 18) u82 82),(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,Z3185⟩,⟨⟨(R u65 Z225 65),(R Z4864 u72 72),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1490,Z6155,Z1490,Z1490⟩,⟨(R u113 Z2526 113),Z7683,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3327⟩,⟨⟨(R u15 Z525 15),(R (R Z5013 u12 12) u76 76),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1789,Z6580,Z1789,Z1789⟩,(R u113 Z2731 113),Z3641⟩,⟨⟨(R u79 Z755 79),(R Z5190 u120 120),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1990,Z6891,Z1990,Z1990⟩,(R u106 Z3010 106),Z3848⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4402,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1317,Z5868,Z1317,Z1317⟩,⟨Z2347,(R (R (R Z7243 u18 18) u82 82) u108 108),Z2347,Z2347⟩,Z3222⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R (R Z4917 u12 12) u76 76),(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨(R u96 Z1529 96),(R (R Z6200 u18 18) u82 82),(R u96 Z1529 96),(R u96 Z1529 96)⟩,(R u49 Z2544 49),Z3397⟩,⟨⟨(R u79 Z648 79),(R (R Z5046 u12 12) u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1822,Z6663,Z1822,Z1822⟩,(R u86 Z2797 86),Z3697⟩,⟨⟨Z917,(R Z5301 u84 84),Z917,Z917⟩,⟨Z2099,Z6997,Z2099,Z2099⟩,(R u127 Z3057 127),(R (R (R Z3974 u12 12) u72 72) u76 76)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4586,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1356,Z6000,Z1356,Z1356⟩,⟨(R u106 (R u102 Z2385 102) 106),(R (R Z7269 u18 18) u82 82),(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,(R u127 Z3248 127)⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R (R Z4953 u12 12) u76 76) u87 87),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6256,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u49 Z2610 49),Z3501⟩,⟨⟨Z695,(R Z5072 u84 84),Z695,Z695⟩,⟨(R u104 Z1863 104),(R Z6726 u108 108),(R u104 Z1863 104),(R u104 Z1863 104)⟩,(R (R Z2885 u24 24) u40 40),Z3746⟩,⟨⟨(R Z1048 u22 22),Z5520,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u106 Z2170 106),Z7095,(R u106 Z2170 106),(R u106 Z2170 106)⟩,Z3099,(R (R Z4066 u12 12) u76 76)⟩⟩,⟨⟨⟨Z147,(R (R (R Z4743 u12 12) u72 72) u76 76),Z147,Z147⟩,⟨Z1398,(R (R Z6103 u18 18) u82 82),Z1398,Z1398⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7353,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u65 Z449 65),(R (R Z4977 u12 12) u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1733 u38 38) u42 42),Z6503,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,Z2667,Z3575⟩,⟨⟨(R u15 Z726 15),Z5136,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R Z6761 u18 18) u82 82),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,Z2965,Z3810⟩,⟨⟨(R Z1150 u24 24),Z5648,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2198,(R (R Z7185 u18 18) u82 82),Z2198,Z2198⟩,(R u63 Z3136 63),(R (R (R Z4110 u12 12) u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4202 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1287,Z5823,Z1287,Z1287⟩,⟨Z2304,(R (R Z7228 u18 18) u82 82),Z2304,Z2304⟩,Z3196⟩,⟨⟨(R u65 Z237 65),(R Z4897 u72 72),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1494 u95 95),Z6164,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u113 Z2530 113),Z7693,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3353⟩,⟨⟨(R u79 Z551 79),(R (R (R Z5018 u12 12) u76 76) u120 120),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1800,Z6591,Z1800,Z1800⟩,(R u113 Z2744 113),Z3647⟩,⟨⟨(R u15 Z762 15),(R (R Z5212 u84 84) u87 87),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 Z2006 104),(R (R Z6905 u18 18) u82 82),(R u104 Z2006 104),(R u104 Z2006 104)⟩,(R u63 Z3019 63),Z3866⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4411 u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1324,(R Z5872 u120 120),Z1324,Z1324⟩,⟨Z2358,(R (R Z7247 u18 18) u82 82),Z2358,Z2358⟩,Z3227⟩,⟨⟨(R u15 Z305 15),(R (R (R (R Z4922 u12 12) u76 76) u84 84) u87 87),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u86 Z1535 86),(R (R Z6212 u18 18) u82 82),(R u86 Z1535 86),(R u86 Z1535 86)⟩,(R u113 Z2568 113),Z3417⟩,⟨⟨(R u79 Z659 79),(R (R (R Z5051 u12 12) u76 76) u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1832,(R Z6679 u108 108),Z1832,Z1832⟩,(R u63 Z2815 63),Z3704⟩,⟨⟨Z963,(R (R Z5311 u84 84) u120 120),Z963,Z963⟩,⟨(R Z2108 u42 42),(R (R Z7037 u18 18) u82 82),(R Z2108 u42 42),(R Z2108 u42 42)⟩,Z3071,(R Z3994 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4708,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1369,Z6019,Z1369,Z1369⟩,⟨(R u106 (R u102 Z2391 102) 106),(R (R (R Z7285 u18 18) u82 82) u108 108),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4960 u12 12) u76 76) u87 87),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u96 (R u88 Z1650 88) 96),Z6311,(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,(R u113 Z2624 113),Z3521⟩,⟨⟨Z706,(R Z5101 u87 87),Z706,Z706⟩,⟨Z1886,Z6737,Z1886,Z1886⟩,(R u49 Z2927 49),Z3760⟩,⟨⟨(R u88 (R u86 Z1104 86) 88),Z5546,(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u106 Z2180 106),Z7127,(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3110,(R (R Z4076 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R (R (R Z4748 u12 12) u72 72) u76 76) u120 120),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u96 Z1427 96),Z6120,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2476 u40 40),Z7440,(R Z2476 u40 40),(R Z2476 u40 40)⟩,(R u127 (R u96 Z3294 96) 127)⟩,⟨⟨Z476,(R (R Z4983 u12 12) u76 76),Z476,Z476⟩,⟨(R (R Z1737 u38 38) u42 42),Z6539,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,Z2687,Z3589⟩,⟨⟨(R u15 Z735 15),Z5153,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1956 102),Z6829,(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R Z2988 u42 42),Z3816⟩,⟨⟨Z1235,Z5704,Z1235,Z1235⟩,⟨(R Z2236 u108 108),(R (R Z7190 u18 18) u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u127 Z3152 127),(R (R Z4116 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4234 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1292,(R Z5854 u120 120),Z1292,Z1292⟩,⟨Z2319,(R (R Z7234 u18 18) u82 82),Z2319,Z2319⟩,Z3208⟩,⟨⟨Z247,(R (R (R Z4904 u12 12) u76 76) u84 84),Z247,Z247⟩,⟨Z1500,(R (R Z6176 u18 18) u82 82),Z1500,Z1500⟩,⟨(R u113 Z2534 113),(R Z7724 u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3372⟩,⟨⟨(R Z562 u76 76),(R (R Z5031 u12 12) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1812,(R Z6612 u108 108),Z1812,Z1812⟩,Z2755,Z3665⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z5229 u84 84),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z2015,(R (R Z6909 u18 18) u82 82),Z2015,Z2015⟩,(R u63 Z3031 63),Z3878⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4454,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1333,Z5959,Z1333,Z1333⟩,⟨(R (R Z2373 u38 38) u42 42),(R (R Z7253 u18 18) u82 82),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,(R u63 Z3233 63)⟩,⟨⟨(R u15 Z318 15),(R (R (R Z4927 u12 12) u76 76) u84 84),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u96 (R u86 Z1540 86) 96),(R (R Z6220 u18 18) u82 82),(R u96 (R u86 Z1540 86) 96),(R u96 (R u86 Z1540 86) 96)⟩,(R u113 Z2575 113),Z3452⟩,⟨⟨Z676,(R (R (R Z5055 u12 12) u76 76) u120 120),Z676,Z676⟩,⟨(R u104 Z1845 104),Z6695,(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u127 Z2849 127),Z3727⟩,⟨⟨(R Z967 u84 84),(R Z5430 u87 87),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u106 Z2115 106),(R (R Z7042 u18 18) u82 82),(R u106 Z2115 106),(R u106 Z2115 106)⟩,Z3087,(R Z4046 u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4726 u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1376,(R (R Z6036 u18 18) u82 82),Z1376,Z1376⟩,⟨Z2401,(R (R Z7289 u18 18) u82 82),Z2401,Z2401⟩,(R u127 Z3258 127)⟩,⟨⟨(R u1 Z424 1),(R (R (R Z4964 u12 12) u76 76) u87 87),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6412,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2635 113),Z3539⟩,⟨⟨Z715,Z5110,Z715,Z715⟩,⟨(R Z1896 u38 38),(R (R Z6751 u18 18) u82 82),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u113 Z2946 113),Z3764⟩,⟨⟨(R u86 Z1111 86),Z5560,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R (R u106 Z2184 106) u108 108),(R (R Z7175 u18 18) u82 82),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,Z3119,(R (R Z4092 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4758 u72 72),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1452,Z6135,Z1452,Z1452⟩,⟨(R Z2503 u108 108),Z7587,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3317⟩,⟨⟨(R u106 Z492 106),(R (R Z4989 u12 12) u76 76),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z6552 u108 108),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,(R Z2697 u84 84),Z3604⟩,⟨⟨(R u79 Z743 79),Z5167,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z6843 u108 108),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,(R u106 Z2994 106),Z3828⟩,⟨⟨Z1248,Z5774,Z1248,Z1248⟩,⟨Z2241,(R (R (R Z7197 u18 18) u82 82) u108 108),Z2241,Z2241⟩,(R u127 Z3163 127),Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4332 u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1300,Z5862,Z1300,Z1300⟩,⟨Z2342,(R (R Z7238 u18 18) u82 82),Z2342,Z2342⟩,Z3215⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4911 u12 12) u76 76),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1519,(R (R Z6192 u18 18) u82 82),Z1519,Z1519⟩,⟨(R u113 Z2538 113),(R Z7760 u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3392⟩,⟨⟨(R u15 Z630 15),(R (R Z5042 u12 12) u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1817,Z6628,Z1817,Z1817⟩,(R u102 Z2787 102),Z3680⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5272 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2061 104),(R (R Z6914 u18 18) u82 82),(R u104 Z2061 104),(R u104 Z2061 104)⟩,(R u127 Z3049 127),Z3885⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4494,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1339 u82 82),Z5991,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u106 (R u102 Z2379 102) 106),(R (R (R Z7260 u18 18) u82 82) u108 108),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,(R u63 Z3240 63)⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R (R (R Z4934 u12 12) u76 76) u84 84) u120 120),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u86 Z1544 86),(R (R Z6228 u18 18) u82 82),(R u86 Z1544 86),(R u86 Z1544 86)⟩,(R u49 Z2596 49),Z3464⟩,⟨⟨Z689,(R Z5068 u84 84),Z689,Z689⟩,⟨(R u104 Z1851 104),(R (R Z6714 u18 18) u82 82),(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R Z2880 u40 40),Z3735⟩,⟨⟨Z990,(R (R Z5506 u87 87) u120 120),Z990,Z990⟩,⟨Z2135,(R (R Z7049 u18 18) u82 82),Z2135,Z2135⟩,Z3094,(R (R (R Z4054 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4737 u12 12) u72 72) u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1392 u95 95),Z6080,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7294,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u65 Z440 65),(R (R Z4973 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6432 u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2660,Z3553⟩,⟨⟨Z720,Z5125,Z720,Z720⟩,⟨(R u102 Z1905 102),(R (R Z6755 u18 18) u82 82),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u113 Z2955 113),Z3773⟩,⟨⟨(R u86 Z1122 86),(R Z5585 u120 120),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R (R u106 Z2188 106) u108 108),(R (R Z7179 u18 18) u82 82),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,(R Z3123 u108 108),(R (R Z4104 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4770 u72 72) u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1471,Z6147,Z1471,Z1471⟩,⟨(R u49 Z2515 49),Z7639,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3323⟩,⟨⟨(R u106 Z505 106),(R (R Z4998 u12 12) u76 76),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1783,Z6563,Z1783,Z1783⟩,(R u49 Z2706 49),Z3633⟩,⟨⟨(R u79 Z748 79),Z5185,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z6875 u108 108),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,Z3004,Z3832⟩,⟨⟨Z1262,Z5779,Z1262,Z1262⟩,⟨Z2259,(R (R Z7216 u18 18) u82 82),Z2259,Z2259⟩,Z3175,Z4172⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4197 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1283,Z5784,Z1283,Z1283⟩,⟨Z2295,(R (R Z7225 u18 18) u82 82),Z2295,Z2295⟩,Z3189⟩,⟨⟨(R u65 Z226 65),(R Z4866 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1491,Z6156,Z1491,Z1491⟩,⟨(R u113 Z2527 113),Z7684,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3328⟩,⟨⟨(R u15 Z530 15),(R (R Z5015 u12 12) u76 76),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1791,(R Z6584 u108 108),Z1791,Z1791⟩,(R u113 Z2738 113),Z3642⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z5191 u120 120),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R Z2001 u40 40),(R (R Z6901 u18 18) u82 82),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u106 Z3011 106),Z3854⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4406,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1318,(R Z5869 u120 120),Z1318,Z1318⟩,⟨Z2348,(R (R Z7244 u18 18) u82 82),Z2348,Z2348⟩,Z3224⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R (R (R Z4918 u12 12) u76 76) u120 120),(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨(R u96 Z1530 96),(R (R Z6203 u18 18) u82 82),(R u96 Z1530 96),(R u96 Z1530 96)⟩,(R u49 Z2546 49),Z3399⟩,⟨⟨(R u79 Z656 79),(R (R Z5047 u12 12) u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1826,Z6667,Z1826,Z1826⟩,(R u102 (R u86 Z2798 86) 102),Z3699⟩,⟨⟨Z922,(R Z5303 u84 84),Z922,Z922⟩,⟨(R Z2104 u42 42),Z6998,(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R u127 Z3061 127),(R (R (R Z3976 u12 12) u72 72) u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4646,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1361,Z6008,Z1361,Z1361⟩,⟨(R u106 Z2386 106),(R (R (R Z7278 u18 18) u82 82) u108 108),(R u106 Z2386 106),(R u106 Z2386 106)⟩,(R u127 Z3249 127)⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R (R Z4954 u12 12) u76 76) u87 87),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u96 (R u88 Z1643 88) 96),Z6263,(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,(R u113 Z2621 113),Z3505⟩,⟨⟨Z702,(R Z5088 u87 87),Z702,Z702⟩,⟨(R Z1868 u108 108),Z6727,(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2912,Z3756⟩,⟨⟨(R u86 Z1057 86),Z5522,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u106 Z2171 106),Z7096,(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3101,(R (R Z4068 u12 12) u76 76)⟩⟩,⟨⟨⟨Z153,(R (R (R Z4745 u12 12) u72 72) u76 76),Z153,Z153⟩,⟨Z1403,(R (R Z6104 u18 18) u82 82),Z1403,Z1403⟩,⟨Z2454,Z7423,Z2454,Z2454⟩,(R u63 Z3272 63)⟩,⟨⟨(R u65 Z450 65),(R (R Z4978 u12 12) u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1734 u38 38) u42 42),Z6519,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,Z2668,Z3577⟩,⟨⟨(R u15 Z728 15),Z5149,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R (R Z6762 u18 18) u82 82),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,Z2972,Z3811⟩,⟨⟨(R Z1151 u24 24),Z5652,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2204,(R (R Z7186 u18 18) u82 82),Z2204,Z2204⟩,(R u63 Z3137 63),(R (R (R Z4111 u12 12) u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4206 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1288,Z5824,Z1288,Z1288⟩,⟨Z2313,(R (R Z7229 u18 18) u82 82),Z2313,Z2313⟩,Z3197⟩,⟨⟨(R u65 Z238 65),(R Z4899 u72 72),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1495 u95 95),Z6168,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u113 Z2531 113),Z7694,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3355⟩,⟨⟨(R u79 Z555 79),(R (R Z5019 u12 12) u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1808,Z6595,Z1808,Z1808⟩,(R u113 Z2745 113),Z3649⟩,⟨⟨(R u15 Z767 15),(R (R Z5214 u84 84) u87 87),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z2009 104),(R (R Z6906 u18 18) u82 82),(R u104 Z2009 104),(R u104 Z2009 104)⟩,(R u63 Z3024 63),Z3868⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4422,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1326,(R (R Z5886 u18 18) u82 82),Z1326,Z1326⟩,⟨Z2364,(R (R Z7248 u18 18) u82 82),Z2364,Z2364⟩,Z3228⟩,⟨⟨(R u15 Z308 15),(R (R (R Z4923 u12 12) u76 76) u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1536,(R (R (R Z6215 u18 18) u82 82) u108 108),Z1536,Z1536⟩,(R u113 Z2569 113),Z3418⟩,⟨⟨(R u79 Z660 79),(R (R Z5052 u12 12) u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1833,(R Z6683 u108 108),Z1833,Z1833⟩,(R u63 Z2824 63),Z3719⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R Z5312 u84 84),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u106 Z2110 106),(R (R Z7038 u18 18) u82 82),(R u106 Z2110 106),(R u106 Z2110 106)⟩,Z3083,(R Z3998 u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4713,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1370,Z6023,Z1370,Z1370⟩,⟨(R u106 (R u102 Z2392 102) 106),(R (R (R Z7286 u18 18) u82 82) u108 108),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4961 u12 12) u76 76) u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u96 (R u88 Z1652 88) 96),Z6343,(R u96 (R u88 Z1652 88) 96),(R u96 (R u88 Z1652 88) 96)⟩,(R u113 Z2632 113),Z3524⟩,⟨⟨Z708,Z5102,Z708,Z708⟩,⟨(R Z1892 u38 38),Z6744,(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u49 Z2932 49),Z3761⟩,⟨⟨(R u88 (R u86 Z1105 86) 88),Z5547,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u106 Z2181 106),Z7133,(R u106 Z2181 106),(R u106 Z2181 106)⟩,Z3112,(R (R Z4081 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z4749 u12 12) u72 72) u76 76),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u96 Z1433 96),Z6128,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2477,(R Z7480 u108 108),Z2477,Z2477⟩,(R u127 Z3296 127)⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R (R Z4985 u12 12) u76 76),(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨(R u106 (R u102 Z1749 102) 106),Z6540,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,(R Z2694 u120 120),Z3595⟩,⟨⟨(R u15 Z739 15),(R Z5154 u120 120),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u102 Z1958 102),(R Z6834 u108 108),(R u102 Z1958 102),(R u102 Z1958 102)⟩,(R Z2989 u42 42),Z3817⟩,⟨⟨Z1236,Z5707,Z1236,Z1236⟩,⟨(R Z2237 u108 108),(R (R Z7191 u18 18) u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u127 Z3153 127),(R (R Z4118 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4238 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1294,Z5855,Z1294,Z1294⟩,⟨Z2331,(R (R Z7235 u18 18) u82 82),Z2331,Z2331⟩,Z3209⟩,⟨⟨Z249,(R (R (R Z4906 u12 12) u76 76) u87 87),Z249,Z249⟩,⟨Z1506,(R (R Z6184 u18 18) u82 82),Z1506,Z1506⟩,⟨(R u113 Z2535 113),Z7727,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3375⟩,⟨⟨Z618,(R (R Z5032 u12 12) u76 76),Z618,Z618⟩,⟨Z1813,Z6615,Z1813,Z1813⟩,Z2764,Z3666⟩,⟨⟨Z811,(R Z5231 u84 84),Z811,Z811⟩,⟨Z2029,(R (R Z6911 u18 18) u82 82),Z2029,Z2029⟩,(R u63 Z3036 63),Z3880⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4458 u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1335 u82 82),Z5960,(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R (R Z2374 u38 38) u42 42),(R (R Z7254 u18 18) u82 82),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u15 Z320 15),(R (R (R Z4931 u12 12) u76 76) u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u96 (R u86 Z1541 86) 96),(R (R Z6223 u18 18) u82 82),(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,(R Z2593 u82 82),Z3456⟩,⟨⟨Z680,(R (R Z5056 u12 12) u76 76),Z680,Z680⟩,⟨Z1847,Z6703,Z1847,Z1847⟩,(R (R Z2855 u87 87) u120 120),Z3729⟩,⟨⟨Z978,(R Z5471 u87 87),Z978,Z978⟩,⟨(R u106 Z2116 106),(R (R Z7043 u18 18) u82 82),(R u106 Z2116 106),(R u106 Z2116 106)⟩,Z3088,(R (R Z4050 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4733 u12 12) u72 72) u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1388 u95 95),Z6063,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7290 u18 18) u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4965 u12 12) u76 76) u87 87),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6416,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2636 113),Z3540⟩,⟨⟨Z716,Z5111,Z716,Z716⟩,⟨Z1897,(R (R Z6752 u18 18) u82 82),Z1897,Z1897⟩,(R u113 Z2947 113),Z3765⟩,⟨⟨(R u88 (R u86 Z1116 86) 88),Z5577,(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R (R u106 Z2185 106) u108 108),(R (R Z7176 u18 18) u82 82),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,(R Z3120 u108 108),(R (R Z4098 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R Z4764 u72 72),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1464,Z6136,Z1464,Z1464⟩,⟨(R u49 Z2509 49),Z7633,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3318⟩,⟨⟨(R u106 Z495 106),(R (R Z4990 u12 12) u76 76),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1765,Z6555,Z1765,Z1765⟩,(R (R Z2698 u84 84) u120 120),Z3613⟩,⟨⟨(R u79 Z744 79),Z5168,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6845,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,(R u106 Z2997 106),Z3829⟩,⟨⟨Z1254,Z5775,Z1254,Z1254⟩,⟨Z2247,(R (R Z7198 u18 18) u82 82),Z2247,Z2247⟩,(R u127 Z3164 127),Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4340 u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1301,(R Z5863 u120 120),Z1301,Z1301⟩,⟨Z2343,(R (R Z7239 u18 18) u82 82),Z2343,Z2343⟩,Z3216⟩,⟨⟨(R u102 Z282 102),(R (R Z4913 u12 12) u76 76),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R (R Z1521 u22 22) u32 32),(R (R Z6195 u18 18) u82 82),(R (R Z1521 u22 22) u32 32),(R (R Z1521 u22 22) u32 32)⟩,⟨(R u113 Z2540 113),(R Z7788 u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3393⟩,⟨⟨(R u79 Z645 79),(R (R Z5043 u12 12) u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1818,(R Z6656 u108 108),Z1818,Z1818⟩,(R u86 Z2788 86),Z3684⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5273 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R u102 Z2067 102) 104),(R (R Z6916 u18 18) u82 82),(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,(R u127 Z3050 127),Z3886⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4498,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1340 u82 82),Z5992,(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨(R u106 Z2380 106),(R (R Z7262 u18 18) u82 82),(R u106 Z2380 106),(R u106 Z2380 106)⟩,(R u63 Z3241 63)⟩,⟨⟨Z354,(R (R (R Z4935 u12 12) u76 76) u84 84),Z354,Z354⟩,⟨(R u86 Z1546 86),(R (R Z6231 u18 18) u82 82),(R u86 Z1546 86),(R u86 Z1546 86)⟩,(R u49 Z2597 49),Z3465⟩,⟨⟨Z690,(R Z5069 u84 84),Z690,Z690⟩,⟨Z1854,Z6719,Z1854,Z1854⟩,(R (R Z2882 u24 24) u40 40),Z3739⟩,⟨⟨Z1023,(R Z5508 u87 87),Z1023,Z1023⟩,⟨(R u106 Z2167 106),(R (R Z7050 u18 18) u82 82),(R u106 Z2167 106),(R u106 Z2167 106)⟩,Z3095,(R (R (R Z4055 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4738 u12 12) u72 72) u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1393 u95 95),(R Z6084 u108 108),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7332,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u65 Z441 65),(R (R Z4974 u12 12) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6436,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2664,Z3557⟩,⟨⟨Z721,Z5126,Z721,Z721⟩,⟨(R u102 Z1906 102),(R (R Z6756 u18 18) u82 82),(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R u113 Z2956 113),Z3774⟩,⟨⟨(R u86 (R Z1127 u82 82) 86),Z5596,(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2191,(R (R Z7180 u18 18) u82 82),Z2191,Z2191⟩,Z3124,(R (R Z4106 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4774 u72 72) u84 84),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1478,Z6148,Z1478,Z1478⟩,⟨(R u49 Z2518 49),Z7640,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3324⟩,⟨⟨(R Z506 u76 76),(R (R (R Z4999 u12 12) u76 76) u120 120),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1786,Z6568,Z1786,Z1786⟩,(R u49 Z2707 49),Z3635⟩,⟨⟨(R u79 Z750 79),(R Z5187 u120 120),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1975 102),Z6878,(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R u106 Z3005 106),Z3842⟩,⟨⟨Z1268,(R Z5780 u120 120),Z1268,Z1268⟩,⟨(R Z2263 u42 42),(R (R Z7217 u18 18) u82 82),(R Z2263 u42 42),(R Z2263 u42 42)⟩,Z3177,Z4174⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22377 ok22377)
