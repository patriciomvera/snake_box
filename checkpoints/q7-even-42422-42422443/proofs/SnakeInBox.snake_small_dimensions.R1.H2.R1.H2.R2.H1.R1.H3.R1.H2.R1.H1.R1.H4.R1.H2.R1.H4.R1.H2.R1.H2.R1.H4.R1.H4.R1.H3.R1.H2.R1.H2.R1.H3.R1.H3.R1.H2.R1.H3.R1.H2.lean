import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s17683 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7516618768) (lf 57349) (lf 57349)) (node (lf 96218744414351) (lf 1062972117002059788) (lf 96218744414351) (lf 96218744414351)) (node (lf 16443547813) (lf 1062939679261245476) (lf 16443547813) (lf 16443547813)) (lf 3490135)) (node (node (lf 11745222791) (lf 963853888912998424) (lf 11745222791) (lf 11745222791)) (node (lf 66524279136309) (lf 105014769680426) (lf 66524279136309) (lf 66524279136309)) (node (lf 66528306044981) (lf 8707809059874974351416) (lf 66528306044981) (lf 66528306044981)) (lf 13086867472)) (node (node (lf 3959660571) (lf 1135024765116842070) (lf 3959660571) (lf 3959660571)) (node (lf 96718788228421268288241712) (lf 115461539430482) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 1153060609606975724) (lf 11275624544)) (node (node (lf 417827) (lf 102262098362426) (lf 417827) (lf 417827)) (node (lf 122060220809366) (lf 8707691942095406694412) (lf 122060220809366) (lf 122060220809366)) (lf 3490077) (lf 10939531342))) (node (node (node (lf 1597579) (lf 117655261069328) (lf 1597579) (lf 1597579)) (node (lf 62126769446929) (lf 1062930883168428052) (lf 62126769446929) (lf 62126769446929)) (node (lf 7315742795) (lf 93464394334250) (lf 7315742795) (lf 7315742795)) (lf 3375473)) (node (node (lf 1220629) (lf 1116985077034582044) (lf 1220629) (lf 1220629)) (node (lf 136902151184537) (lf 14966030384) (lf 136902151184537) (lf 136902151184537)) (lf 8121147447) (lf 89620398637080)) (node (node (lf 85837127663781805736280084) (lf 7896071250339426730030) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 178125514752004) (lf 81369766199304) (lf 178125514752004) (lf 178125514752004)) (lf 2105567) (lf 1116988376039227438)) (node (node (lf 10847144912192639614982) (lf 138546787385422) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1126021967331868826) (lf 81368424251412) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3359023) (lf 1135026965952036954))) (node (node (node (lf 11074183301) (lf 819747501359153176) (lf 11074183301) (lf 11074183301)) (node (lf 33538661834789) (lf 1004413778584485924) (lf 33538661834789) (lf 33538661834789)) (node (lf 16980484325) (lf 1062950674377408560) (lf 16980484325) (lf 16980484325)) (lf 3187075)) (node (node (lf 1237015) (lf 1116978477548830748) (lf 1237015) (lf 1237015)) (node (lf 9224227823600260169882) (lf 122607895101496) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 13872528070710259286072) (lf 1116999920173121560)) (node (node (lf 778255) (lf 105558351282228) (lf 778255) (lf 778255)) (node (lf 14698504331) (lf 97862440861704) (lf 14698504331) (lf 14698504331)) (lf 8658034801) (lf 837769597188259894)) (node (node (lf 102816082649227) (lf 12818186248) (lf 102816082649227) (lf 102816082649227)) (node (lf 12987084341976450695200) (lf 765702099828031524) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3350935) (lf 819738698689216528))) (node (node (node (lf 11476787339) (lf 963853888912785432) (lf 11476787339) (lf 11476787339)) (node (lf 93091568025198314593337364) (lf 860288695038050342) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7852679251) (lf 1062964968028782640) (lf 7852679251) (lf 7852679251)) (lf 89620666875920)) (node (node (lf 48929945329673) (lf 100066833203254) (lf 48929945329673) (lf 48929945329673)) (node (lf 4094074909) (lf 111057050353732) (lf 4094074909) (lf 4094074909)) (lf 16846315707) (lf 89620667564060)) (node (node (lf 1318945) (lf 138546787385396) (lf 1318945) (lf 1318945)) (node (lf 16309215443) (lf 8707601870102859120652) (lf 16309215443) (lf 16309215443)) (lf 3260681) (lf 107214866874426)) (node (node (lf 7315218445) (lf 666609717040283660) (lf 7315218445) (lf 7315218445)) (node (lf 1990891) (lf 6789203550022498926628) (lf 1990891) (lf 1990891)) (lf 3227975) (lf 11274928144)))) (node (node (node (node (lf 90119) (lf 100063074762768) (lf 90119) (lf 90119)) (node (lf 1071961176664260750) (lf 1004393986301149204) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 2023655) (lf 1098968476817227812) (lf 2023655) (lf 2023655)) (lf 3277149)) (node (node (lf 10035244966473436872716) (lf 963853890657894424) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 35737953542169) (lf 105015708942384) (lf 35737953542169) (lf 35737953542169)) (node (lf 13724936101522781798452) (lf 129749620408380) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 13087014928)) (node (node (lf 10537361547) (lf 11275206752) (lf 10537361547) (lf 10537361547)) (node (lf 106115624272032) (lf 129757338239064) (lf 106115624272032) (lf 106115624272032)) (lf 139105000128748) (lf 136350717468792)) (node (node (lf 1466531) (lf 963875879816708160) (lf 1466531) (lf 1466531)) (node (lf 53332287348761) (lf 1062926485121630220) (lf 53332287348761) (lf 53332287348761)) (lf 3440927) (lf 136352529055822))) (node (node (node (lf 872488965) (lf 138546787385360) (lf 872488965) (lf 872488965)) (node (lf 92487031301390908245950482) (lf 1004396186398179364) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 15906726091) (lf 93463052255274) (lf 15906726091) (lf 15906726091)) (lf 3482023)) (node (node (lf 10182836931263069331474) (lf 85768349843484) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1116998273120780440) (lf 860288695843356722) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 16712130775) (lf 837759151089598488)) (node (node (lf 88521223348365) (lf 963865985285799982) (lf 88521223348365) (lf 88521223348365)) (node (lf 56630687948871) (lf 90163980304392) (lf 56630687948871) (lf 56630687948871)) (lf 2056415) (lf 105564055535668)) (node (node (lf 8486322024707362447522) (lf 138546787516512) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 53332555816989) (lf 1098959680723877908) (lf 53332555816989) (lf 53332555816989)) (lf 3195187) (lf 136352529055840))) (node (node (node (lf 4765048839) (lf 981877087944785944) (lf 4765048839) (lf 4765048839)) (node (lf 64324987412517) (lf 122606553071652) (lf 64324987412517) (lf 64324987412517)) (node (lf 7584210991) (lf 5906071600) (lf 7584210991) (lf 7584210991)) (lf 3416479)) (node (node (lf 10268893331) (lf 95668786823214) (lf 10268893331) (lf 10268893331)) (node (lf 4094124085) (lf 122607895248952) (lf 4094124085) (lf 4094124085)) (lf 16712114361) (lf 783715955829489692)) (node (node (lf 1319055) (lf 105560632983604) (lf 1319055) (lf 1319055)) (node (lf 15906463885) (lf 129749620326408) (lf 15906463885) (lf 15906463885)) (lf 8657969217) (lf 100066497790006)) (node (node (lf 1053937981793255562) (lf 105015708942344) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 942181) (lf 765702102512386084) (lf 942181) (lf 942181)) (lf 3473729) (lf 83569326358544))) (node (node (node (lf 1155085) (lf 1116976278525083672) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407855638) (lf 122606687125542) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16846332147) (lf 129749620588592) (lf 16846332147) (lf 16846332147)) (lf 13087604752)) (node (node (lf 84628054252200188107210772) (lf 105564391194688) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1564735) (lf 129755190755396) (lf 1564735) (lf 1564735)) (lf 2072701) (lf 1134996726765027356)) (node (node (lf 6509830173) (lf 864791191529979958) (lf 6509830173) (lf 6509830173)) (node (lf 16443400341) (lf 6789167508031340363788) (lf 16443400341) (lf 16443400341)) (lf 3457297) (lf 1135014320964337722)) (node (node (lf 4094042125) (lf 105012756086796) (lf 4094042125) (lf 4094042125)) (node (lf 1990819) (lf 828752495416639524) (lf 1990819) (lf 1990819)) (lf 3162443) (lf 136350717116432)))) (node (node (node (node (lf 1138821) (lf 105558351282192) (lf 1138821) (lf 1138821)) (node (lf 3288719377) (lf 860288693830090772) (lf 3288719377) (lf 3288719377)) (node (lf 16711999657) (lf 91264163119142) (lf 16711999657) (lf 16711999657)) (lf 3440993)) (node (node (lf 5570453523) (lf 83570400690200) (lf 5570453523) (lf 5570453523)) (node (lf 11511056563710617616408) (lf 14965768240) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 16980549875) (lf 1099008059235991612) (lf 16980549875) (lf 16980549875)) (lf 136352529055760)) (node (node (lf 12550627467) (lf 138549740404848) (lf 12550627467) (lf 12550627467)) (node (lf 1153027620231119008) (lf 134155384815708) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 1007735) (lf 95668450787374)) (node (node (lf 125355601207458) (lf 1116998268757999680) (lf 125355601207458) (lf 125355601207458)) (node (lf 1549304248486510616) (lf 738671706776043540) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 3195173) (lf 117660831318102))) (node (node (node (lf 1409392645) (lf 702645108243398680) (lf 1409392645) (lf 1409392645)) (node (lf 1089973376620322978) (lf 1004400584444756004) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 16846250187) (lf 1062942977796276266) (lf 16846250187) (lf 16846250187)) (lf 3277173)) (node (node (lf 86321931657363) (lf 819740901605031964) (lf 86321931657363) (lf 86321931657363)) (node (lf 33539064487979) (lf 122607492448306) (lf 33539064487979) (lf 33539064487979)) (lf 16577781975) (lf 107212584894488)) (node (node (lf 87971467575436) (lf 837769590141796404) (lf 87971467575436) (lf 87971467575436)) (node (lf 12027736550504384708614) (lf 97859890708488) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 2023615) (lf 10939531316)) (node (node (lf 11342766245) (lf 122604941836296) (lf 11342766245) (lf 11342766245)) (node (lf 794719) (lf 81369766526996) (lf 794719) (lf 794719)) (lf 3408183) (lf 136352529055856))) (node (node (node (lf 1188959098322862084) (lf 1134999475275661336) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 64325524332597) (lf 1062972118612672548) (lf 64325524332597) (lf 64325524332597)) (node (lf 131407344877742) (lf 5906137136) (lf 131407344877742) (lf 131407344877742)) (lf 3383707)) (node (node (lf 12282159251) (lf 11274928180) (lf 12282159251) (lf 12282159251)) (node (lf 8389107771) (lf 12818350140) (lf 8389107771) (lf 8389107771)) (lf 8389615707) (lf 878301993364799516)) (node (node (lf 1269903) (lf 136347495546932) (lf 1269903) (lf 1269903)) (node (lf 12322920488879339913230) (lf 6125057699778824273932) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 17249018049) (lf 1135007172595253302)) (node (node (lf 4094042155) (lf 14965833736) (lf 4094042155) (lf 4094042155)) (node (lf 1925349) (lf 90163980402724) (lf 1925349) (lf 1925349)) (lf 3178821) (lf 92369445945360))) (node (node (node (lf 85771370446980) (lf 9150404799263056248856) (lf 85771370446980) (lf 85771370446980)) (node (lf 7010591510958326464662) (lf 122606687289382) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16577880243) (lf 1062947375842558002) (lf 16577880243) (lf 16577880243)) (lf 100066497314832)) (node (node (lf 101715631349909) (lf 105564391473216) (lf 101715631349909) (lf 101715631349909)) (node (lf 516143) (lf 14965997638) (lf 516143) (lf 516143)) (lf 68727329235005) (lf 11275624500)) (node (node (lf 4362346513) (lf 963870383332311094) (lf 4362346513) (lf 4362346513)) (node (lf 16376283284) (lf 828739301008605196) (lf 16376283284) (lf 16376283284)) (lf 3277077) (lf 105564055797824)) (node (node (lf 7315365925) (lf 76972189843468) (lf 7315365925) (lf 7315365925)) (node (lf 7852564549) (lf 90164651589668) (lf 7852564549) (lf 7852564549)) (lf 3440975) (lf 864786790262095888)))) (node (node (node (node (lf 1138823) (lf 105560632983568) (lf 1138823) (lf 1138823)) (node (lf 62125695688721) (lf 122605479182356) (lf 62125695688721) (lf 62125695688721)) (node (lf 1876137) (lf 1062940778772791334) (lf 1876137) (lf 1876137)) (lf 3539297)) (node (node (lf 14161191059) (lf 783718704608559132) (lf 14161191059) (lf 14161191059)) (node (lf 136901614297257) (lf 111063492804656) (lf 136901614297257) (lf 136901614297257)) (lf 16980549861) (lf 92369916723224)) (node (node (lf 51129237020685) (lf 95665028235310) (lf 51129237020685) (lf 51129237020685)) (node (lf 680003) (lf 76969840574472) (lf 680003) (lf 680003)) (lf 115457138689183988937637950) (lf 107214061289518)) (node (node (lf 1368103) (lf 1117010363385823310) (lf 1368103) (lf 1368103)) (node (lf 67626072694859) (lf 747678906030800916) (lf 67626072694859) (lf 67626072694859)) (lf 3162407) (lf 119859854442586))) (node (node (node (lf 4630683653) (lf 702645111196188696) (lf 4630683653) (lf 4630683653)) (node (lf 33538930286643) (lf 105014366863396) (lf 33538930286643) (lf 33538930286643)) (node (lf 7584194661) (lf 1098976173398310960) (lf 7584194661) (lf 7584194661)) (lf 3424633)) (node (node (lf 10537345173) (lf 9150449837458353291292) (lf 10537345173) (lf 10537345173)) (node (lf 855786745484361882) (lf 1099000916571226162) (lf 855786745484361882) (lf 855786745484361882)) (lf 66528305946681) (lf 107212585041944)) (node (node (lf 270351) (lf 864793387331960884) (lf 270351) (lf 270351)) (node (lf 12175256455500754599946) (lf 5905973256) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 8658067577) (lf 136350381572148)) (node (node (lf 1400875) (lf 122606552645640) (lf 1400875) (lf 1400875)) (node (lf 1827035) (lf 1062930883168370708) (lf 1827035) (lf 1827035)) (lf 3211577) (lf 702645106632753168))) (node (node (node (lf 9597722763) (lf 819738698689445912) (lf 9597722763) (lf 9597722763)) (node (lf 33538661720085) (lf 105014500917286) (lf 33538661720085) (lf 33538661720085)) (node (lf 13577380161132323242032) (lf 129749620408368) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3506559)) (node (node (lf 14429905047) (lf 136350717116468) (lf 14429905047) (lf 14429905047)) (node (lf 68723839311925) (lf 14966030396) (lf 68723839311925) (lf 68723839311925)) (lf 16980599019) (lf 963877533110681628)) (node (node (lf 1564823) (lf 1117012562409111604) (lf 1564823) (lf 1564823)) (node (lf 12470404365078690807826) (lf 738667308729532428) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 3285391) (lf 963877535123947578)) (node (node (lf 2885984269) (lf 14965997576) (lf 2885984269) (lf 2885984269)) (node (lf 1925351) (lf 90165859450916) (lf 1925351) (lf 1925351)) (lf 3293509) (lf 1116978477548142608))) (node (node (node (lf 5301723147) (lf 864774697781821464) (lf 5301723147) (lf 5301723147)) (node (lf 9076653868811560468630) (lf 93464864096298) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224480056519836713138) (lf 1062950674377441336) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 105557411520528)) (node (node (lf 101165338640532) (lf 138549740404814) (lf 101165338640532) (lf 101165338640532)) (node (lf 1564847) (lf 111063492919370) (lf 1564847) (lf 1564847)) (lf 114852675792889672121417788) (lf 11275624526)) (node (node (lf 12953329821) (lf 8043645209526441345082) (lf 12953329821) (lf 12953329821)) (node (lf 65426915254355) (lf 76971988353036) (lf 65426915254355) (lf 65426915254355)) (lf 3490073) (lf 1116998271643877440)) (node (node (lf 26941189349415) (lf 1004418175020449804) (lf 26941189349415) (lf 26941189349415)) (node (lf 2007269) (lf 1062939679261163556) (lf 2007269) (lf 2007269)) (lf 3277139) (lf 1116988373152940048))))) (node (node (node (node (node (lf 90117) (lf 136347495333904) (lf 90117) (lf 90117)) (node (lf 131403384971431) (lf 860277698713649172) (lf 131403384971431) (lf 131403384971431)) (node (lf 7449927719) (lf 945846087607533604) (lf 7449927719) (lf 7449927719)) (lf 3277145)) (node (node (lf 26939175854093) (lf 1116976278525296664) (lf 26939175854093) (lf 26939175854093)) (node (lf 35737953558553) (lf 122606955724842) (lf 35737953558553) (lf 35737953558553)) (node (lf 13724936103172250681444) (lf 1062950674377703480) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 117660831105040)) (node (node (lf 6107144219) (lf 119858042503258) (lf 6107144219) (lf 6107144219)) (node (lf 96718788228421268288241696) (lf 122609640079442) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 1153060609606975724) (lf 13087604832)) (node (node (lf 1351843) (lf 1135009369001033786) (lf 1351843) (lf 1351843)) (node (lf 1108007568553951382) (lf 76970377838604) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3522845) (lf 13087014990))) (node (node (node (lf 1335443) (lf 1117010363385823248) (lf 1335443) (lf 1335443)) (node (lf 11216124835161333678096) (lf 860278799299035172) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 7181262891) (lf 1062942977795948586) (lf 7181262891) (lf 7181262891)) (lf 3408241)) (node (node (lf 29139004497941) (lf 783712104586002460) (lf 29139004497941) (lf 29139004497941)) (node (lf 136901614182553) (lf 129755190755376) (lf 136901614182553) (lf 136901614182553)) (lf 7986667575) (lf 107212584681496)) (node (node (lf 85837127663781805736280076) (lf 864786792409727022) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1459221259480481796) (lf 1062930883167813640) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 2105535) (lf 1116999921649516590)) (node (node (lf 100617059377319) (lf 117655261151318) (lf 100617059377319) (lf 100617059377319)) (node (lf 1126021967331803290) (lf 81369766428692) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3457327) (lf 10939662432))) (node (node (node (lf 1105927) (lf 864783497632940056) (lf 1105927) (lf 1105927)) (node (lf 33538661834773) (lf 945860936114782244) (lf 33538661834773) (lf 33538661834773)) (node (lf 138554371817700) (lf 1098979471933243440) (lf 138554371817700) (lf 138554371817700)) (lf 3219847)) (node (node (lf 3691192343) (lf 1134992876326748188) (lf 3691192343) (lf 3691192343)) (node (lf 35738222026805) (lf 1004413779926663224) (lf 35738222026805) (lf 35738222026805)) (lf 16712130805) (lf 1134996726496591896)) (node (node (lf 86441664369572614215221262) (lf 963875879145439284) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1053962173196812426) (lf 1062947375842476040) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 8658034785) (lf 963870386754863158)) (node (node (lf 129205167022219) (lf 14965669896) (lf 129205167022219) (lf 129205167022219)) (node (lf 12987084341976450662432) (lf 6567806592340562624548) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3375425) (lf 864774695634010128))) (node (node (node (lf 11476885643) (lf 981868287690702872) (lf 11476885643) (lf 11476885643)) (node (lf 1499191) (lf 1004403883113906214) (lf 1499191) (lf 1499191)) (node (lf 7852679219) (lf 6174736432) (lf 7852679219) (lf 7852679219)) (lf 11274575888)) (node (node (lf 48932092846101) (lf 100066833334326) (lf 48932092846101) (lf 48932092846101)) (node (lf 8389107765) (lf 122609640030276) (lf 8389107765) (lf 8389107765)) (lf 16846250203) (lf 107212853608476)) (node (node (lf 2214830105) (lf 136347495825460) (lf 2214830105) (lf 2214830105)) (node (lf 14430134419) (lf 6272640659568023879692) (lf 14430134419) (lf 14430134419)) (lf 3293449) (lf 1116994973108994106)) (node (node (lf 4094042149) (lf 860277698176778252) (lf 4094042149) (lf 4094042149)) (node (lf 1925315) (lf 801730897652367396) (lf 1925315) (lf 1925315)) (lf 3260743) (lf 117659019165712)))) (node (node (node (node (lf 155655) (lf 1116992771199516688) (lf 155655) (lf 155655)) (node (lf 1071961176664227982) (lf 105013292957716) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1892519) (lf 765703200144965670) (lf 1892519) (lf 1892519)) (lf 3318163)) (node (node (lf 1204243) (lf 9298122867041077215256) (lf 1204243) (lf 1204243)) (node (lf 66524816023605) (lf 122607894986800) (lf 66524816023605) (lf 66524816023605)) (node (lf 13724936103172250566708) (lf 6174736444) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 10939662352)) (node (node (lf 12550643867) (lf 136350717116512) (lf 12550643867) (lf 12550643867)) (node (lf 140750441922744) (lf 134153237332056) (lf 140750441922744) (lf 140750441922744)) (lf 140754468897004) (lf 136352529449080)) (node (node (lf 1351717) (lf 963875880890449984) (lf 1351717) (lf 1351717)) (node (lf 66526426882073) (lf 1062926485121859596) (lf 66526426882073) (lf 66526426882073)) (lf 3473695) (lf 981902379597906006))) (node (node (node (lf 1409359877) (lf 136347495825424) (lf 1409359877) (lf 1409359877)) (node (lf 102816619585683) (lf 105014366699556) (lf 102816619585683) (lf 102816619585683)) (node (lf 15906726059) (lf 93464662868010) (lf 15906726059) (lf 15906726059)) (lf 3506545)) (node (node (lf 10182836929063844724740) (lf 85769423585308) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1116994424628641944) (lf 1004403883919212594) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 16712130743) (lf 878304192119652376)) (node (node (lf 720662262378037388) (lf 95665028595758) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 47834057990151) (lf 90165859352584) (lf 47834057990151) (lf 47834057990151)) (lf 2056383) (lf 117660831105076)) (node (node (lf 8486322021408760414342) (lf 1135043453861691504) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 68725718605853) (lf 801722101559345172) (lf 68725718605853) (lf 68725718605853)) (lf 3309875) (lf 138549404860512))) (node (node (node (lf 11208351879) (lf 92369178066968) (lf 11208351879) (lf 11208351879)) (node (lf 64324987412501) (lf 105014367060004) (lf 64324987412501) (lf 64324987412501)) (node (lf 7449731119) (lf 6174507056) (lf 7449731119) (lf 7449731119)) (lf 3506557)) (node (node (lf 10268893319) (lf 1116988376374771758) (lf 10268893319) (lf 10268893319)) (node (lf 33539064504349) (lf 122607895281720) (lf 33539064504349) (lf 33539064504349)) (lf 17249018041) (lf 89620667072540)) (node (node (lf 1564833) (lf 1116998268757737524) (lf 1564833) (lf 1564833)) (node (lf 1941645) (lf 129749620555784) (lf 1941645) (lf 1941645)) (lf 8657838145) (lf 107214598438966)) (node (node (lf 1053944578863022218) (lf 122607894986760) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 942183) (lf 8707628904894762926116) (lf 942183) (lf 942183)) (lf 3506497) (lf 83570400100368))) (node (node (node (lf 1946296333) (lf 1134990677303001112) (lf 1946296333) (lf 1946296333)) (node (lf 93696104730989123407757334) (lf 122606687141926) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16443662547) (lf 1099008059235991600) (lf 16443662547) (lf 16443662547)) (lf 107214061027344)) (node (node (lf 84628054252200188107210760) (lf 963875884648546368) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 532543) (lf 129749620613188) (lf 532543) (lf 532543)) (lf 70926889558125) (lf 1135014318951071772)) (node (node (lf 2214797329) (lf 9150449851752004452406) (lf 2214797329) (lf 2214797329)) (node (lf 1999058) (lf 765688906493804556) (lf 1999058) (lf 1999058)) (lf 3490065) (lf 107215269249088)) (node (node (lf 7315365937) (lf 1004400582834143244) (lf 7315365937) (lf 7315365937)) (node (lf 8929278100447367282850) (lf 8707691955289546227748) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3195211) (lf 138549740404752)))) (node (node (node (node (lf 1204357) (lf 963875879145439248) (lf 1204357) (lf 1204357)) (node (lf 7583703087) (lf 1004403881905946644) (lf 7583703087) (lf 7583703087)) (node (lf 1892521) (lf 801731999043043366) (lf 1892521) (lf 1892521)) (lf 3473761)) (node (node (lf 10134659219) (lf 1134990677303361560) (lf 10134659219) (lf 10134659219)) (node (lf 106115288719529) (lf 12818350128) (lf 106115288719529) (lf 106115288719529)) (node (lf 139104933028069) (lf 129749620555844) (lf 139104933028069) (lf 139104933028069)) (lf 138549404860432)) (node (node (lf 14698373275) (lf 1135043456814514296) (lf 14698373275) (lf 14698373275)) (node (lf 565315) (lf 1099008066416705644) (lf 565315) (lf 565315)) (lf 1007727) (lf 819750800632234030)) (node (node (lf 1026913085091496068) (lf 1116998268758130752) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 51133398278219) (lf 8707601874500905631764) (lf 51133398278219) (lf 51133398278219)) (lf 3260709) (lf 1117010366271782998))) (node (node (node (lf 2483134469) (lf 7084252369413516525592) (lf 2483134469) (lf 2483134469)) (node (lf 1089971177395601554) (lf 860288694903832612) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16846250155) (lf 828760191729549360) (lf 16846250155) (lf 16846250155)) (lf 3309941)) (node (node (lf 10268876947) (lf 7084387479601361141788) (lf 10268876947) (lf 10268876947)) (node (lf 32439015923739) (lf 1004418177570586674) (lf 32439015923739) (lf 32439015923739)) (lf 16577781943) (lf 963859940656201752)) (node (node (lf 86321998758028) (lf 864791188308672564) (lf 86321998758028) (lf 86321998758028)) (node (lf 1663051) (lf 101158828245000) (lf 1663051) (lf 1663051)) (lf 1958111) (lf 13087014964)) (node (node (lf 12416524455) (lf 105013292728328) (lf 12416524455) (lf 12416524455)) (node (lf 778331) (lf 81370034962452) (lf 778331) (lf 778331)) (lf 3424567) (lf 138549404860528))) (node (node (node (lf 1188963496369373188) (lf 783709901536215064) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 31339638464533) (lf 1098983323445657636) (lf 31339638464533) (lf 31339638464533)) (node (lf 1657395039200723052) (lf 129749620391984) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3408255)) (node (node (lf 14429642899) (lf 117659019165748) (lf 14429642899) (lf 14429642899)) (node (lf 68723570860061) (lf 14965850172) (lf 68723570860061) (lf 68723570860061)) (lf 8389615675) (lf 837759151358033948)) (node (node (lf 1564827) (lf 117654187327540) (lf 1564827) (lf 1564827)) (node (lf 1728595) (lf 6272631652368769122316) (lf 1728595) (lf 1728595)) (lf 3162371) (lf 1135014320695902262)) (node (node (lf 3288686605) (lf 14965850120) (lf 3288686605) (lf 3288686605)) (node (lf 1990885) (lf 90164517273636) (lf 1990885) (lf 1990885)) (lf 3195205) (lf 864776894657298448))) (node (node (node (lf 1171471) (lf 7084387477402337886232) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651925158) (lf 1062954526560845862) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16846315731) (lf 1098976173398392882) (lf 16846315731) (lf 16846315731)) (lf 107214597963792)) (node (node (lf 828750302635278484) (lf 1116998271979421760) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1581247) (lf 14966030406) (lf 1581247) (lf 1581247)) (lf 68726792364093) (lf 102265857007674)) (node (node (lf 6509830161) (lf 100063075106870) (lf 6509830161) (lf 6509830161)) (node (lf 1998996) (lf 76969840869388) (lf 1998996) (lf 1998996)) (lf 3293461) (lf 107215269396544)) (node (node (lf 7315169293) (lf 76972189859852) (lf 7315169293) (lf 7315169293)) (node (lf 7852564517) (lf 909817289648865316) (lf 7852564517) (lf 7852564517)) (lf 3457359) (lf 963865983540641808)))) (node (node (node (node (lf 1204359) (lf 1116998268757737488) (lf 1204359) (lf 1204359)) (node (lf 4362477585) (lf 105013293285396) (lf 4362477585) (lf 4362477585)) (node (lf 2039977) (lf 801734195516145706) (lf 2039977) (lf 2039977)) (lf 3162467)) (node (node (lf 14161207443) (lf 864783497901375516) (lf 14161207443) (lf 14161207443)) (node (lf 136901614297241) (lf 122609103093808) (lf 136901614297241) (lf 136901614297241)) (lf 1135043461982863588) (lf 107213659242520)) (node (node (lf 51131384569877) (lf 1116988373152989230) (lf 51131384569877) (lf 51131384569877)) (node (lf 1663171) (lf 76970377445384) (lf 1663171) (lf 1663171)) (lf 2105595) (lf 981880387217866798)) (node (node (lf 56628540137479) (lf 119853210615886) (lf 56628540137479) (lf 56628540137479)) (node (lf 104576584825608357357961242) (lf 801722100888240148) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3211559) (lf 119857707090010))) (node (node (node (lf 4630814725) (lf 9150287705672744402968) (lf 4630814725) (lf 4630814725)) (node (lf 31339638579237) (lf 122606552907812) (lf 31339638579237) (lf 31339638579237)) (node (lf 8389533805) (lf 101159096746032) (lf 8389533805) (lf 8389533805)) (lf 3449251)) (node (node (lf 10268876933) (lf 9298023790048298139676) (lf 10268876933) (lf 10268876933)) (node (lf 1126004372998078634) (lf 105015708975160) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 13872528070710259515480) (lf 89620399128600)) (node (node (lf 221207) (lf 102261024309300) (lf 221207) (lf 221207)) (node (lf 12175328513094792527882) (lf 129749620228104) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 8658067569) (lf 136352529055796)) (node (node (lf 3959808043) (lf 105014500835336) (lf 3959808043) (lf 3959808043)) (node (lf 1827031) (lf 6272640672762163413028) (lf 1827031) (lf 1827031)) (lf 3359035) (lf 92369177477136))) (node (node (node (lf 10403029131) (lf 837753097467363352) (lf 10403029131) (lf 10403029131)) (node (lf 64325524299813) (lf 122606686961702) (lf 64325524299813) (lf 64325524299813)) (node (lf 1657395039200722992) (lf 111056580591664) (lf 1657395039200722992) (lf 1657395039200722992)) (lf 3539327)) (node (node (lf 1253401) (lf 138549740404788) (lf 1253401) (lf 1253401)) (node (lf 4362575901) (lf 129757338239036) (lf 4362575901) (lf 4362575901)) (lf 16980599003) (lf 981891931620196380)) (node (node (lf 1826967) (lf 1135026961187029044) (lf 1826967) (lf 1826967)) (node (lf 12470512451469747699730) (lf 738667309266403340) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 3350935) (lf 102265520914490)) (node (node (lf 7315218469) (lf 14966030344) (lf 7315218469) (lf 7315218469)) (node (lf 1990887) (lf 90166127886372) (lf 1990887) (lf 1990887)) (lf 3342661) (lf 95668786282512))) (node (node (node (lf 5301723143) (lf 864774698855563288) (lf 5301723143) (lf 5301723143)) (node (lf 1515577) (lf 860288695306485802) (lf 1515577) (lf 1515577)) (node (lf 2007157) (lf 1098979471933276216) (lf 2007157) (lf 2007157)) (lf 105564055535632)) (node (node (lf 101165808427158) (lf 117659019247702) (lf 101165808427158) (lf 101165808427158)) (node (lf 1581121) (lf 122609103208522) (lf 1581121) (lf 1581121)) (lf 114852675792886373586534460) (lf 13087604814)) (node (node (lf 12953329817) (lf 9298023806540972556346) (lf 12953329817) (lf 12953329817)) (node (lf 103367511432038939215151126) (lf 1062926485121531916) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3375389) (lf 1116999922857476160)) (node (node (lf 25841409253391) (lf 105012756414476) (lf 25841409253391) (lf 25841409253391)) (node (lf 1876133) (lf 1098968476816998436) (lf 1876133) (lf 1876133)) (lf 3342675) (lf 100059182432272))))) (node (node (node (node (node (lf 155653) (lf 864791188308672528) (lf 155653) (lf 155653)) (node (lf 855780147877691534) (lf 1004392886789505044) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6912794663) (lf 90166128214052) (lf 6912794663) (lf 6912794663)) (lf 3391835)) (node (node (lf 26939175854089) (lf 8043744270026546003992) (lf 26939175854089) (lf 26939175854089)) (node (lf 66524816023607) (lf 1062972119015325738) (lf 66524816023607) (lf 66524816023607)) (node (lf 13724936103172250681396) (lf 9003074058645175894072) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 119859854393360)) (node (node (lf 6107389979) (lf 119858042634330) (lf 6107389979) (lf 6107389979)) (node (lf 96718788228421268288176160) (lf 1062972121699680338) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 140754468946164) (lf 11275624560)) (node (node (lf 1368227) (lf 1116994970223247418) (lf 1368227) (lf 1368227)) (node (lf 135254830145686) (lf 76970512056332) (lf 135254830145686) (lf 135254830145686)) (lf 3359007) (lf 10939662414))) (node (node (node (lf 1597587) (lf 7516979216) (lf 1597587) (lf 1597587)) (node (lf 1466419) (lf 1004393987374891044) (lf 1466419) (lf 1466419)) (node (lf 16040960235) (lf 801734196187250730) (lf 16040960235) (lf 16040960235)) (lf 3441009)) (node (node (lf 29138736029701) (lf 837755296490618908) (lf 29138736029701) (lf 29138736029701)) (node (lf 864792845495894168) (lf 134153237332016) (lf 864792845495894168) (lf 864792845495894168)) (lf 16712130803) (lf 819744752580083736)) (node (node (lf 85837127663781805736230924) (lf 864786793483468846) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1459221259480481796) (lf 90163174998024) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 2056439) (lf 1135002774548742190)) (node (node (lf 127005338443943) (lf 1117010363386036310) (lf 127005338443943) (lf 127005338443943)) (node (lf 9224371956382669815962) (lf 81370034864148) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3309873) (lf 13087146080))) (node (node (node (lf 2617319431) (lf 92369177919512) (lf 2617319431) (lf 2617319431)) (node (lf 64325524299827) (lf 1004418176631062564) (lf 64325524299827) (lf 64325524299827)) (node (lf 1957999) (lf 4563894320) (lf 1957999) (lf 1957999)) (lf 3375485)) (node (node (lf 5838675991) (lf 819750800967778350) (lf 5838675991) (lf 5838675991)) (node (lf 4362575931) (lf 1004418177973239864) (lf 4362575931) (lf 4362575931)) (lf 16712130745) (lf 92369916755996)) (node (node (lf 1319067) (lf 981890277923356724) (lf 1319067) (lf 1319067)) (node (lf 1941707) (lf 1062950674377408520) (lf 1941707) (lf 1941707)) (lf 8658034753) (lf 963877534855512118)) (node (node (lf 837765199679471754) (lf 105015306240008) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 843877) (lf 6789167521225479897124) (lf 843877) (lf 843877)) (lf 3408193) (lf 83568118398992))) (node (node (node (lf 13624500363) (lf 83569326587928) (lf 13624500363) (lf 13624500363)) (node (lf 31339772796967) (lf 105014501015590) (lf 31339772796967) (lf 31339772796967)) (node (lf 7718199347) (lf 129749620555824) (lf 7718199347) (lf 7718199347)) (lf 11275624464)) (node (node (lf 48932092846089) (lf 1116992774421282870) (lf 48932092846089) (lf 48932092846089)) (node (lf 68723570810909) (lf 14965997636) (lf 68723570810909) (lf 68723570810909)) (lf 16846250171) (lf 1116982328255512604)) (node (node (lf 2214830097) (lf 138546787516468) (lf 2214830097) (lf 2214830097)) (node (lf 16309182611) (lf 747674507984289804) (lf 16309182611) (lf 16309182611)) (lf 3326217) (lf 1116999922454822970)) (node (node (lf 3288637453) (lf 1004392886252634124) (lf 3288637453) (lf 3288637453)) (node (lf 1925283) (lf 801730899531415588) (lf 1925283) (lf 1925283)) (lf 3293511) (lf 11275075600)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135007169977434128) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8781505959233624260750) (lf 860285395295158292) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040911015) (lf 91263492030502) (lf 16040911015) (lf 16040911015)) (lf 3375457)) (node (node (lf 3422724115) (lf 981868288093667352) (lf 3422724115) (lf 3422724115)) (node (lf 66524279119897) (lf 12818284592) (lf 66524279119897) (lf 66524279119897)) (node (lf 139104933028083) (lf 129749620555836) (lf 139104933028083) (lf 139104933028083)) (lf 13087146000)) (node (node (lf 14698127515) (lf 138549740404832) (lf 14698127515) (lf 14698127515)) (node (lf 1153027620231119008) (lf 134155384815704) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 1056879) (lf 138549740724348)) (node (node (lf 3557072901) (lf 9150548936441364922432) (lf 3557072901) (lf 3557072901)) (node (lf 66526963769369) (lf 738671705970737172) (lf 66526963769369) (lf 66526963769369)) (lf 3490079) (lf 117660831187030))) (node (node (node (lf 2483101701) (lf 138546787516432) (lf 2483101701) (lf 2483101701)) (node (lf 133603213631667) (lf 122606552743972) (lf 133603213631667) (lf 133603213631667)) (node (lf 16040943819) (lf 1062942977796046890) (lf 16040943819) (lf 16040943819)) (lf 3539313)) (node (node (lf 10182836931262867980292) (lf 1116978477548339228) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1116998273120665752) (lf 122607492366386) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 16577880279) (lf 864780748853870616)) (node (node (lf 720662262378037388) (lf 1116988373153480750) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12027736550504854511682) (lf 1062939679260966920) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 2023663) (lf 119857706909748)) (node (node (lf 8486322024707295297670) (lf 12818571352) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 68725987057693) (lf 9002812830075578630164) (lf 68725987057693) (lf 68725987057693)) (lf 3391797) (lf 138551552344160))) (node (node (node (lf 11208417415) (lf 92369178198040) (lf 11208417415) (lf 11208417415)) (node (lf 33538930286629) (lf 122606553104420) (lf 33538930286629) (lf 33538930286629)) (node (lf 16040943791) (lf 129749620326448) (lf 16040943791) (lf 16040943791)) (lf 3539325)) (node (node (lf 12282175639) (lf 100066832859188) (lf 12282175639) (lf 12282175639)) (node (lf 68723570860085) (lf 1062972119954849848) (lf 68723570860085) (lf 68723570860085)) (lf 1153058410315284664) (lf 107212853116956)) (node (node (lf 1826977) (lf 1135012667535654964) (lf 1826977) (lf 1826977)) (node (lf 15839346828) (lf 134148203937800) (lf 15839346828) (lf 15839346828)) (lf 17249050873) (lf 1116992774085738550)) (node (node (lf 8633913991695749628042) (lf 12818350088) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 106994141370981130044981282) (lf 801730896981262372) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522881) (lf 1116976278524854288))) (node (node (node (lf 10537246859) (lf 7084369463003828371480) (lf 10537246859) (lf 10537246859)) (node (lf 101717107957927) (lf 1004413778718703654) (lf 101717107957927) (lf 101717107957927)) (node (lf 16443662515) (lf 828760191998033970) (lf 16443662515) (lf 16443662515)) (lf 10939170832)) (node (node (lf 84628054252200188107194376) (lf 981890283158061120) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 516155) (lf 134155384815684) (lf 516155) (lf 516155)) (lf 68727329366109) (lf 95668787241006)) (node (node (lf 4362346521) (lf 9298023804341949300790) (lf 4362346521) (lf 4362346521)) (node (lf 1720468) (lf 8707628891700623392780) (lf 1720468) (lf 1720468)) (lf 3522833) (lf 963875884313002048)) (node (node (lf 7315267597) (lf 1004403881369075724) (lf 7315267597) (lf 7315267597)) (node (lf 7852630117) (lf 9002839860469435924516) (lf 7852630117) (lf 7852630117)) (lf 3244363) (lf 95661001654288)))) (node (node (node (node (lf 1335429) (lf 981890277923356688) (lf 1335429) (lf 1335429)) (node (lf 35737416622097) (lf 105013293121556) (lf 35737416622097) (lf 35737416622097)) (node (lf 2040037) (lf 828753594928267302) (lf 2040037) (lf 2040037)) (lf 3490145)) (node (node (lf 10403094675) (lf 1116976278525575192) (lf 10403094675) (lf 10403094675)) (node (lf 136902151184567) (lf 14965833776) (lf 136902151184567) (lf 136902151184567)) (node (lf 16980582645) (lf 1099008059235991640) (lf 16980582645) (lf 16980582645)) (lf 138551552344080)) (node (node (lf 1286173) (lf 837765192095268910) (lf 1286173) (lf 1286173)) (node (lf 581699) (lf 738667307118723080) (lf 581699) (lf 581699)) (lf 974959) (lf 837765199141748782)) (node (node (lf 1026913085091496068) (lf 1135012667536048192) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 67626206978123) (lf 9002749779680795328532) (lf 67626206978123) (lf 67626206978123)) (lf 3309861) (lf 1117010368419266646))) (node (node (node (lf 4630618117) (lf 7895909108658213191704) (lf 4630618117) (lf 4630618117)) (node (lf 1089973376418857106) (lf 1004403882979688484) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 15772246187) (lf 97860561813552) (lf 15772246187) (lf 15772246187)) (lf 3252619)) (node (node (lf 10537312403) (lf 8043618171436002656284) (lf 10537312403) (lf 10537312403)) (node (lf 67623924949019) (lf 105015306551346) (lf 67623924949019) (lf 67623924949019)) (lf 16577650871) (lf 963877532842246168)) (node (node (lf 87971467526284) (lf 100063074762804) (lf 87971467526284) (lf 87971467526284)) (node (lf 58829979607051) (lf 4026925064) (lf 58829979607051) (lf 58829979607051)) (lf 1958079) (lf 10939662388)) (node (node (lf 12416524453) (lf 122605478772744) (lf 12416524453) (lf 12416524453)) (node (lf 778327) (lf 1062930883168141332) (lf 778327) (lf 778327)) (lf 3506487) (lf 138551552344176))) (node (node (node (lf 5033271307) (lf 7084333434206809341976) (lf 5033271307) (lf 5033271307)) (node (lf 64325255864357) (lf 1099000915631702052) (lf 64325255864357) (lf 64325255864357)) (node (lf 13577380161132323242032) (lf 134148203774000) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3441023)) (node (node (lf 12282159239) (lf 11275075636) (lf 12282159239) (lf 12282159239)) (node (lf 4362575925) (lf 12818513980) (lf 4362575925) (lf 4362575925)) (lf 8255135803) (lf 878304192388087836)) (node (node (lf 1826971) (lf 1117010363385823284) (lf 1826971) (lf 1826971)) (node (lf 50033618214931) (lf 738667307924226060) (lf 50033618214931) (lf 50033618214931)) (lf 3187075) (lf 864793393975787578)) (node (node (lf 7315267627) (lf 111057050353672) (lf 7315267627) (lf 7315267627)) (node (lf 1876163) (lf 909817289648767012) (lf 1876163) (lf 1876163)) (lf 3227973) (lf 85768349646864))) (node (node (node (lf 3154255887) (lf 9297996766251510611992) (lf 3154255887) (lf 3154255887)) (node (lf 9076653869361651925142) (lf 1098983323579875366) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16846315699) (lf 97862441009202) (lf 16846315699) (lf 16846315699)) (lf 102265520603152)) (node (node (lf 87971199107220) (lf 1135012670488936512) (lf 87971199107220) (lf 87971199107220)) (node (lf 1564859) (lf 129757338239046) (lf 1564859) (lf 1564859)) (lf 114852675792889672658419772) (lf 105564391891008)) (node (node (lf 6510092321) (lf 1116992771199991862) (lf 6510092321) (lf 6510092321)) (node (lf 1761367) (lf 76970377740300) (lf 1761367) (lf 1761367)) (lf 3326229) (lf 105564055928896)) (node (node (lf 7315365901) (lf 1004413776973873164) (lf 7315365901) (lf 7315365901)) (node (lf 6778560549) (lf 90165859549220) (lf 6778560549) (lf 6778560549)) (lf 3490127) (lf 95663954444304)))) (node (node (node (node (lf 1204363) (lf 6443089936) (lf 1204363) (lf 1204363)) (node (lf 7583834161) (lf 122605479329812) (lf 7583834161) (lf 7583834161)) (node (lf 136354878750888) (lf 828755793683021866) (lf 136354878750888) (lf 136354878750888)) (lf 3244397)) (node (node (lf 14161240211) (lf 963862689703706652) (lf 14161240211) (lf 14161240211)) (node (lf 106115288604825) (lf 5906096176) (lf 106115288604825) (lf 106115288604825)) (lf 2023543) (lf 783715955561054232)) (node (node (lf 51131384569869) (lf 819750797209681966) (lf 51131384569869) (lf 51131384569869)) (node (lf 1728707) (lf 81367081844744) (lf 1728707) (lf 1728707)) (lf 2105591) (lf 107214061436974)) (node (node (lf 10846928735012479320070) (lf 7516979278) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1126021967331868874) (lf 828743699055116308) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3309863) (lf 1117012567442522202))) (node (node (node (lf 10000375941) (lf 9297861658262689251352) (lf 10000375941) (lf 10000375941)) (node (lf 31339638579221) (lf 122606552924196) (lf 31339638579221) (lf 31339638579221)) (node (lf 13429788193594314408036) (lf 101159633616944) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3506553)) (node (node (lf 10537312389) (lf 85768350056476) (lf 10537312389) (lf 10537312389)) (node (lf 1126004372998078618) (lf 105015709040696) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 13872528070710259515448) (lf 107212585173016)) (node (node (lf 221199) (lf 1116994970222805044) (lf 221199) (lf 221199)) (node (lf 12175328519691862294538) (lf 134148203610120) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 8658067553) (lf 138549404860468)) (node (node (lf 3154468875) (lf 122606686879752) (lf 3154468875) (lf 3154468875)) (node (lf 12987084341976450695256) (lf 747687702123823140) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3391803) (lf 783709901133381648))) (node (node (node (lf 11476770955) (lf 864774695634239512) (lf 11476770955) (lf 11476770955)) (node (lf 64325524299797) (lf 860285396503117862) (lf 64325524299797) (lf 64325524299797)) (node (lf 1657395039200706608) (lf 1062960569982206000) (lf 1657395039200706608) (lf 1657395039200706608)) (lf 89620398407696)) (node (node (lf 48929945346057) (lf 864791195288076342) (lf 48929945346057) (lf 48929945346057)) (node (lf 8389140541) (lf 134155384815676) (lf 8389140541) (lf 8389140541)) (lf 16980598971) (lf 89620667432988)) (node (node (lf 1826959) (lf 7516979252) (lf 1826959) (lf 1826959)) (node (lf 12470512453668770955282) (lf 738667309400621068) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 3178761) (lf 107214866743354)) (node (node (lf 4093992973) (lf 129757338238984) (lf 4093992973) (lf 4093992973)) (node (lf 1892547) (lf 1062939679261065252) (lf 1892547) (lf 1892547)) (lf 3162439) (lf 11274715152))) (node (node (node (lf 5301985295) (lf 9150449835259330035736) (lf 5301985295) (lf 5301985295)) (node (lf 35737953558581) (lf 1004403883382341674) (lf 35737953558581) (lf 35737953558581)) (node (lf 66528306159669) (lf 1062950674377506872) (lf 66528306159669) (lf 66528306159669)) (lf 105557613084688)) (node (node (lf 101165808427156) (lf 117659019378774) (lf 101165808427156) (lf 101165808427156)) (node (lf 35738222010417) (lf 1062960569982378058) (lf 35738222010417) (lf 35738222010417)) (lf 139105067245805) (lf 117659019796566)) (node (node (lf 303139) (lf 102261024473146) (lf 303139) (lf 303139)) (node (lf 103367511432038939215052822) (lf 1098955282677366796) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3391773) (lf 1135012670153392192)) (node (node (lf 61026049810471) (lf 76972190007308) (lf 61026049810471) (lf 61026049810471)) (node (lf 16443613413) (lf 90165859614756) (lf 16443613413) (lf 16443613413)) (lf 3359063) (lf 105557411659792))))) (node (node (node (node (node (lf 286725) (lf 100062001020944) (lf 286725) (lf 286725)) (node (lf 1071961176664260774) (lf 860278798225293332) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1958119) (lf 1062939679261392932) (lf 1958119) (lf 1958119)) (lf 3490139)) (node (node (lf 26939175837705) (lf 963853889584152600) (lf 26939175837705) (lf 26939175837705)) (node (lf 66524279136281) (lf 105015306240048) (lf 66524279136281) (lf 66524279136281)) (node (lf 13724918087124272316468) (lf 129749620391996) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 10939531280)) (node (node (lf 10537361555) (lf 1117012565630582874) (lf 10537361555) (lf 10537361555)) (node (lf 96718788228421268019740704) (lf 129755190755416) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 140754468946156) (lf 13087604848)) (node (node (lf 1400995) (lf 105560633098304) (lf 1400995) (lf 1400995)) (node (lf 66526963769431) (lf 76971720015884) (lf 66526963769431) (lf 66526963769431)) (lf 3408159) (lf 13087146062))) (node (node (node (lf 7158066364012550996100) (lf 136347495694352) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 32439284441139) (lf 860280998322323492) (lf 32439284441139) (lf 32439284441139)) (node (lf 16846266603) (lf 828755793951522858) (lf 16846266603) (lf 16846266603)) (lf 3457393)) (node (node (lf 10182728842672787832836) (lf 864776894657495068) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1116998273120780456) (lf 134155384815664) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 16712130791) (lf 878301993096364056)) (node (node (lf 86322065875085) (lf 9150449847353957941294) (lf 86322065875085) (lf 86322065875085)) (node (lf 1459221259480481796) (lf 828752495148040200) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 2056431) (lf 102265520603188)) (node (node (lf 100617059360903) (lf 136347495825504) (lf 100617059360903) (lf 100617059360903)) (node (lf 68725987057755) (lf 1062930883168043028) (lf 68725987057755) (lf 68725987057755)) (lf 3162419) (lf 136350381572192))) (node (node (node (lf 4764803079) (lf 963862689435271192) (lf 4764803079) (lf 4764803079)) (node (lf 29140480991253) (lf 105014367027236) (lf 29140480991253) (lf 29140480991253)) (node (lf 7584211023) (lf 111055640952880) (lf 7584211023) (lf 7584211023)) (lf 3391869)) (node (node (lf 5838921751) (lf 864786797241565230) (lf 5838921751) (lf 5838921751)) (node (lf 68723839311931) (lf 105015709204536) (lf 68723839311931) (lf 68723839311931)) (lf 17249018101) (lf 107213659275292)) (node (node (lf 1319063) (lf 105559559241780) (lf 1319063) (lf 1319063)) (node (lf 1663117) (lf 1098979471933243400) (lf 1663117) (lf 1663117)) (lf 8657969249) (lf 107214598307894)) (node (node (lf 1053944579064422562) (lf 122607492284424) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 876645) (lf 765702100633337892) (lf 876645) (lf 876645)) (lf 3440961) (lf 963853888912556048))) (node (node (node (lf 7453250302387237781643) (lf 83570400329752) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 30239992635415) (lf 105014501081126) (lf 30239992635415) (lf 30239992635415)) (node (lf 16577896691) (lf 134148203937840) (lf 16577896691) (lf 16577896691)) (lf 11274838032)) (node (node (lf 84626873552489231146975240) (lf 1135007172930797622) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8389107741) (lf 14966030404) (lf 8389107741) (lf 8389107741)) (lf 16846119099) (lf 1116999920441557020)) (node (node (lf 4362346525) (lf 1135043453861691444) (lf 4362346525) (lf 4362346525)) (node (lf 8929206034056095482002) (lf 765688905688498188) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 3375377) (lf 1135009371618508858)) (node (node (lf 7315267621) (lf 1004396184787566604) (lf 7315267621) (lf 7315267621)) (node (lf 1990851) (lf 9002812838871671652388) (lf 1990851) (lf 1990851)) (lf 3342663) (lf 11275206672)))) (node (node (node (node (lf 1106053) (lf 102262098051088) (lf 1106053) (lf 1106053)) (node (lf 4362477615) (lf 1004400583371014164) (lf 4362477615) (lf 4362477615)) (node (lf 2040039) (lf 91264028901414) (lf 2040039) (lf 2040039)) (lf 3408225)) (node (node (lf 5570207763) (lf 9298140881439586730008) (lf 5570207763) (lf 5570207763)) (node (lf 66524816023577) (lf 6375833648) (lf 66524816023577) (lf 66524816023577)) (node (lf 16712114419) (lf 134148203937852) (lf 16712114419) (lf 16712114419)) (lf 136350381572112)) (node (node (lf 12550627475) (lf 136350717116528) (lf 12550627475) (lf 12550627475)) (node (lf 140750441922720) (lf 129749620613212) (lf 140750441922720) (lf 140750441922720)) (lf 1056863) (lf 138551552704636)) (node (node (lf 10773348927598900822020) (lf 105560633245760) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1549291054346977304) (lf 6567779561946705330196) (lf 1549291054346977304) (lf 1549291054346977304)) (lf 3522847) (lf 117658683834454))) (node (node (node (lf 4630585349) (lf 756690509505986584) (lf 4630585349) (lf 4630585349)) (node (lf 837769598262853778) (lf 860285396368900132) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16040943787) (lf 1098971775351881770) (lf 16040943787) (lf 16040943787)) (lf 3178869)) (node (node (lf 10182836931263069331460) (lf 1134992876326256668) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1531963) (lf 122607492431922) (lf 1531963) (lf 1531963)) (lf 16577880247) (lf 878307490654584856)) (node (node (lf 87971467575444) (lf 1135002771931398190) (lf 87971467575444) (lf 87971467575444)) (node (lf 12027664488512300269574) (lf 1062940778772611080) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 2023647) (lf 119859854393396)) (node (node (lf 101716168335525) (lf 76972189384712) (lf 101716168335525) (lf 101716168335525)) (node (lf 1567320846489067548) (lf 8707691946493453205524) (lf 1567320846489067548) (lf 1567320846489067548)) (lf 3359031) (lf 136350381572208))) (node (node (node (lf 91269532598407) (lf 1116985076766146584) (lf 91269532598407) (lf 91269532598407)) (node (lf 33538930286613) (lf 1062954526426628132) (lf 33538930286613) (lf 33538930286613)) (node (lf 16040911023) (lf 134148203708464) (lf 16040911023) (lf 16040911023)) (lf 3359103)) (node (node (lf 14429659287) (lf 105564391079988) (lf 14429659287) (lf 14429659287)) (node (lf 4094124061) (lf 1099000916973879352) (lf 4094124061) (lf 4094124061)) (lf 2056315) (lf 819744752848519196)) (node (node (lf 1269911) (lf 6443089972) (lf 1269911) (lf 1269911)) (node (lf 12322920488879339945998) (lf 666609713886167052) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 17249050817) (lf 1116999922186387510)) (node (node (lf 3288686629) (lf 6375899144) (lf 3288686629) (lf 3288686629)) (node (lf 1892581) (lf 828752495148138532) (lf 1892581) (lf 1892581)) (lf 3547567) (lf 1134990677302771728))) (node (node (node (lf 10537246853) (lf 819738702581776408) (lf 10537246853) (lf 10537246853)) (node (lf 101717107859607) (lf 1004418176765280294) (lf 101717107859607) (lf 101717107859607)) (node (lf 16577880275) (lf 9002839868166017318962) (lf 16577880275) (lf 16577880275)) (lf 13086654480)) (node (node (lf 101715094462613) (lf 105564391342144) (lf 101715094462613) (lf 101715094462613)) (node (lf 516151) (lf 12818513990) (lf 516151) (lf 516151)) (lf 68727329366077) (lf 107214062026798)) (node (node (lf 6509830169) (lf 100062001217590) (lf 6509830169) (lf 6509830169)) (node (lf 16376283284) (lf 801717702841729036) (lf 16376283284) (lf 16376283284)) (lf 3195157) (lf 963877535526600768)) (node (node (lf 4093943821) (lf 105012756250636) (lf 4093943821) (lf 4093943821)) (node (lf 7315693637) (lf 90164517371940) (lf 7315693637) (lf 7315693637)) (lf 3359055) (lf 819750793317302288)))) (node (node (node (node (lf 1597573) (lf 105559559241744) (lf 1597573) (lf 1597573)) (node (lf 62126769446959) (lf 122605479165972) (lf 62126769446959) (lf 62126769446959)) (node (lf 16711983273) (lf 8707691956389057855526) (lf 16711983273) (lf 16711983273)) (lf 3514795)) (node (node (lf 12013707411) (lf 1134990677303492632) (lf 12013707411) (lf 12013707411)) (node (lf 101717107875993) (lf 6375915568) (lf 101717107875993) (lf 101717107875993)) (lf 16712114405) (lf 734172511369134104)) (node (node (lf 33537050976269) (lf 864786790262145070) (lf 33537050976269) (lf 33537050976269)) (node (lf 614467) (lf 76969035268104) (lf 614467) (lf 614467)) (lf 909407) (lf 864786796906020910)) (node (node (lf 125355399856260) (lf 117654187327566) (lf 125355399856260) (lf 125355399856260)) (node (lf 51133398212635) (lf 747678905225494548) (lf 51133398212635) (lf 51133398212635)) (lf 3326245) (lf 1135024766928781398))) (node (node (node (lf 2483200005) (lf 8043483061248158040088) (lf 2483200005) (lf 2483200005)) (node (lf 8929061901273685835922) (lf 105014366797860) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1941613) (lf 97861098684464) (lf 1941613) (lf 1941613)) (lf 3375481)) (node (node (lf 86321931657349) (lf 9297996768450533867548) (lf 86321931657349) (lf 86321931657349)) (node (lf 94905178124558541550665754) (lf 122607492595762) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 2039929) (lf 981891931351760920)) (node (node (lf 270359) (lf 1116992771199516724) (lf 270359) (lf 270359)) (node (lf 12175328519692063694914) (lf 4563795976) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 9445859000902036996286) (lf 13087146036)) (node (node (lf 101166412513444) (lf 105014366601224) (lf 101166412513444) (lf 101166412513444)) (node (lf 778319) (lf 1098959680723976212) (lf 778319) (lf 778319)) (lf 3522871) (lf 1135043456478969976))) (node (node (node (lf 5033517067) (lf 783709905562746904) (lf 5033517067) (lf 5033517067)) (node (lf 64325255864341) (lf 860280998456541222) (lf 64325255864341) (lf 64325255864341)) (node (lf 1657386792662171696) (lf 5906153520) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 3473791)) (node (node (lf 14429642887) (lf 11275206708) (lf 14429642887) (lf 14429642887)) (node (lf 35738221977629) (lf 14965997628) (lf 35738221977629) (lf 35738221977629)) (lf 16980599027) (lf 864780749122306076)) (node (node (lf 1237135) (lf 1135024762163740724) (lf 1237135) (lf 1237135)) (node (lf 12470512453668972421186) (lf 6789140486433576091660) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 3219847) (lf 102265520767034)) (node (node (lf 4093992997) (lf 122609640030216) (lf 4093992997) (lf 4093992997)) (node (lf 1876131) (lf 945846087204601892) (lf 1876131) (lf 1876131)) (lf 3260741) (lf 85769423388688))) (node (node (node (lf 5301739535) (lf 7896071238244798824472) (lf 5301739535) (lf 5301739535)) (node (lf 9076653869361651826838) (lf 105014769352746) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16309182643) (lf 1062947375842787378) (lf 16309182643) (lf 16309182643)) (lf 107214866432016)) (node (node (lf 828750302635278484) (lf 11275206734) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1564855) (lf 134155384815686) (lf 1564855) (lf 1564855)) (lf 114852675792889672658288700) (lf 107215269986368)) (node (node (lf 10805813401) (lf 1135007169977909302) (lf 10805813401) (lf 10805813401)) (node (lf 48934106587207) (lf 76971719917580) (lf 48934106587207) (lf 48934106587207)) (lf 3424537) (lf 107215269527616)) (node (node (lf 1433647) (lf 945832893937762316) (lf 1433647) (lf 1433647)) (node (lf 1941733) (lf 90166127984676) (lf 1941733) (lf 1941733)) (lf 3162451) (lf 95665028186128)))) (node (node (node (node (lf 1335435) (lf 117654187327504) (lf 1335435) (lf 1335435)) (node (lf 7583703057) (lf 122605479362580) (lf 7583703057) (lf 7583703057)) (node (lf 1925227) (lf 93462515286058) (lf 1925227) (lf 1925227)) (lf 3285391)) (node (node (lf 14161436819) (lf 92369446633500) (lf 14161436819) (lf 14161436819)) (node (lf 136902151184553) (lf 6376063024) (lf 136902151184553) (lf 136902151184553)) (lf 8121147479) (lf 878297595049787416)) (node (node (lf 85835946946058649289785356) (lf 837765195719196718) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 178127595151426) (lf 828743699054886920) (lf 178127595151426) (lf 178127595151426)) (lf 2105583) (lf 107214061568046)) (node (node (lf 10847144907794593103878) (lf 136347495694414) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 999919527894007962) (lf 81367887380500) (lf 999919527894007962) (lf 999919527894007962)) (lf 3326247) (lf 1135026963804553306))) (node (node (node (lf 11074117765) (lf 92369177706520) (lf 11074117765) (lf 11074117765)) (node (lf 64325255864371) (lf 909832139095752740) (lf 64325255864371) (lf 64325255864371)) (node (lf 16980484331) (lf 101160975794224) (lf 16980484331) (lf 16980484331)) (lf 3539321)) (node (node (lf 702645114753925252) (lf 85769423945756) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1126004372998013082) (lf 122607895085112) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 113643749955258445950812216) (lf 1116982327987077144)) (node (node (lf 778267) (lf 1135009369000722484) (lf 778267) (lf 778267)) (node (lf 15772377291) (lf 828760191729549320) (lf 15772377291) (lf 15772377291)) (lf 8658067521) (lf 138551552344116)) (node (node (lf 7181033515) (lf 122606955347976) (lf 7181033515) (lf 7181033515)) (node (lf 106390194929471084095537184) (lf 8707610890496253411364) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3506491) (lf 83566373568528))) (node (node (node (lf 13624254603) (lf 83568118628376) (lf 13624254603) (lf 13624254603)) (node (lf 64324987297813) (lf 1004400584578973734) (lf 64324987297813) (lf 64324987297813)) (node (lf 1990771) (lf 115454627168304) (lf 1990771) (lf 1990771)) (lf 107212584452112)) (node (node (lf 31337759285257) (lf 963870387090407478) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723839311901) (lf 14965850180) (lf 68723839311901) (lf 68723839311901)) (lf 16846315739) (lf 107212853477404)) (node (node (lf 8191210140627507527822) (lf 136347495694388) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14698602707) (lf 738667310608580620) (lf 14698602707) (lf 14698602707)) (lf 3211529) (lf 102265521045562)) (node (node (lf 7315365931) (lf 134153237331976) (lf 7315365931) (lf 7315365931)) (node (lf 1892515) (lf 1098968476816900132) (lf 1892515) (lf 1892515)) (lf 3211591) (lf 105564391079952))) (node (node (node (lf 11745222795) (lf 9298023787849274884120) (lf 11745222795) (lf 11745222795)) (node (lf 31339772813337) (lf 105014769516586) (lf 31339772813337) (lf 31339772813337)) (node (lf 68727597867061) (lf 8707773031077955321912) (lf 68727597867061) (lf 68727597867061)) (lf 107215269134352)) (node (node (lf 1269787) (lf 1117010366607327318) (lf 1269787) (lf 1269787)) (node (lf 96716463925156082222497824) (lf 1062972121162809418) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 141304224719085) (lf 119859855032410)) (node (node (lf 319523) (lf 9298140900131284402234) (lf 319523) (lf 319523)) (node (lf 135254830145746) (lf 828739301277106188) (lf 135254830145746) (lf 135254830145746)) (lf 3440925) (lf 117660831105102)) (node (node (lf 91277957943850287122169870) (lf 122604942458892) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15906676901) (lf 1062939679261229092) (lf 15906676901) (lf 15906676901)) (lf 3424599) (lf 6442876944))))))
set_option maxRecDepth 524288 in
private def p17683 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x325a181c2eb06050c06175830085ff0bac17f435b80720c8218cc31906b50cbe18a832e86af0c641ab435986320d621a7c3b7069d16262e785888b9b173c2e645b78b9e16da2b6c5cf0ad9050e30b81428b03185c2c045f58c2e17d22e0c6170c0d15ae30b856a8b2f17042cb45658b821592313c6290c4d17ce31485f28b4718a42d145ff8c7617fa318c6490c8d181632486048b7b19242de45ad8c9216b22c6c6510b19154e32885528bfb19442fe45ef8ca217ba2ddc6510b7516be32885ae8c3f187c31846098c3e1822301c61f0c0517b631a85ec8b73190c2dc43cd8c820f32006c641001917de32085f68a33195c28c46538cb61462327c6530a31186e32c85188b1f195428c458d8c9e14621e6c61b0799050e2c681428b17162c0a145898b1e050a2c2c5890285154e2c28142801b154c00642b785da0ada1cdc3b307350dee1da837a86fb0ed41be4351876e0d4219cc31706710cf618b833c866f0c5c19b435d86320d721dfc3b1077d0ef61d883bc9a3b0bd468e4cb7877232da186c2f3061934061dd8d008bbf0bd42ef4d2382e6337a662c54b1989336e23b8cda8b3f060c2cf4cc1862a3302103c2f9040d083617c820c8323060c0c841c5830e07120e4c1870391071e0c381c6873b0ee41ce434386360d0a438c18910e109ce17b827284ef0bdc13b427985ee09e2160c2f505810aee17a82ba85730bd415c41ab830a06aa0d6c1850359072e0c381ca845f06241174233831208ca1b3c31d06cd0e161dd838487070eec1c1427185ee09c213ac2f704e932ae17a8caa846f062411b4231831208c211ac189046907360c381cc86ff0eec1bf438187760e02185c2f306150c261798308874b0ee41d243a187720e821cfc3b9073d0e8e1dc83a285370a6c6914d0d830e343269dc40101f933960bc8ce4997b0eec65e4135831204d2137c18504dd34e61fc849a9a6f03a469ac6110aef18ec2bb4d33817203d22c3c587028534c667983269a5f0fe420e83db0935180630b86008b6718ec2d94d2d890e0c9c695c5d90c6534a60bc830e9a4f05ec1874d25810201fc0134d2385ee12ac0668274974b2e94625811716f134860b486190242160e2e785829a3f086c10e87e69a3b137415d43c387620f0a68dc2f7019a09c268cc6110c7318ec31c4d178816107268ac1950ba1344e28e85250a010c961898039015633cc19242bd877612c41c2422985ea0af20c0c181045134460bb80f2924f0864493460b83d607d45aa45df89ba0af2186c54f0619158e30585628353061420581a88b43177c2d042bf85ea137415f4d0f821604c2686c43500ca072a685c53908fe13da105c2f90415342617981790611065e0c18401032d341e1038b33889e11341f54933973a2ccc0708c3e90db21b46838d0912660a3c49b4d0985060a1c4a54d0790da21a442c828510b9341602080be9a0714ec27b4d01819e0e0a191c035064533fe0a2814f01e933f617a846908da0aea67ac18319e933ee235836c8bb3182c2ec4cf9828a053c07d4cf78802126a2b9c60b0ae533d601f819699e7176c2bac5c10ae933c61fb840b09ad33be1d4884899db153c2834ceb8c2633a6314862708b5339e22482f1043201d40ff4ce58a9e0c3a182c53d05d605d416e830499c7112421d845899c314fc1814cdf8762151c1e0432387de0c8a66ec4d70a9a14da2d3c4c5099614da0cac6410b4d03f60c18041032903e607c814701f9336e04f836684d30bbc13445d38abe174a66cc3fb032533161758cc499af00bc1914cd587f600fc0c94cd38b86334632885a0999f183c2bec6490af9135e26c84d707d5064e0c1819286230bcc2a8829506213336179831099970fe424a841c99930fe4264841c998f172c30ac6170c2933160ba8306998700f40498026826b11dc04f8232826704cc0a281349983101402483308b2316442afc6430abd0c7e189831e864f0c4c1934cbf80e2049c094815e8c3b18d430e45e98bd219042e84cbd896a03641c145718c3e15c265dc4c3098e14da2bcc5790c2e18f265cc149028e082c2968276996f136c1d0459f87f60642285c05d00e109be20581b304de01340d54095812a03c405f40958126057c07780be800f001c002859e81270254049815e84130be410445098a12146c2854ca38312328a2cfc4630451156e2ad859e8bcb182c2f245f98a32116c32785df8ca218822eec6410bd115562aa85dc8ab315642fc45578aae177a65ac02f005a00a45ad459b8c86166a102c2f90409166632085989967060c0cb4cb18c2615a6314856881af034c06b802681ab03540688026995f032c0648026861f0bcc1874cad89b604341d04cab82f20c3a4b5c2eb060921c604b823290db21c44b5828d050221b24b5c87112d609fc43e4871851609f4144887099532db45b381f318452db60f381e5039e2db2653cb5517ba07845e04ca5980e2f640f68b5e9947025c23682329943051c0a7813098df033407d4bed829205440984be197c22fb46378bfb047631ca5f0cbe104a208e41268be6993f327c128824d17bd31ee291851b02160af2637c23f04aa2f8a5f6cc7b17c32fb4122825b17c12fb65f6824118dd327e5e7825b188531ee5f48c6d049231ea64ec04b009a057a64dc21704421fe2190c313064132660ef81eb03e22f0264bc1750605) (ReplayFast.packedGroup 6 0xa1c06184a104d52e2e6528b8b03e6079c5bb4b8b98ca07945c5483d874e20f2670c4d119c1360624f84be813b030c6ba409b813a026c0af4d7f870e20d26bac54302de0e346ba4d7d82da0b6429f8289060534ce086833f0745032e0bb80cb1a6513e62a3843b09a20e9c27c4d7b97a22dcc0ec8c1e97ab031c5ea4d5580ba246e21581c88b1705d46aa45858216177a2bfc3d107fe00441a1834c8aa732c404440bb8a8e05cc48d40b3816602ec01340e78b160222042c35f0705020e08082ed02ca021408f8083010e16142bb80e6810b15fc2bd85770aa602140734d7987fa126a6b5c20502ae09e26b1c1210276039a6adc0a302c604822dfc5bf02412cf61248b3c9a9b0d3c2f9c5f30c25351611382b69a6b025c1174d0f819e0e12678c5b70ca5338629e8cf092d725ac1af8525074132fe18e831b073d2f5e1138c348ca311b41b840cb829e032c0648d5f025a19425eac4a304d125ae1af839f07060d0406b4967803602fa4b1c53b02ca10ec32cc06b0cb125461498ccd0a3a147c4a845bf8b0216fa4afc03d0a15256601e807092ab0ccc1d149518346082c0ab827682470b6c091494b8802064249ec3fb19e91816302860e824725ac09185810b9524de03b80889237111c03b8658900721a4099473b87f606d407e45fd82920c3a0d3c5fd0c1a0f0a084c1a70456009a083c1070212009a2c5c5690b1518b608582be81db0f0c69a80ec8acf1474292850680df01bc401821f12c511c60dd8c1e860b06c469d41ff895a14da0e0c44b069d065e2388536827b112c0ff406f92be258c0e08547027a200c39d830512ce33944a5856700de0d1c1a585090c5a0b1449e810b09ba08a41d18507032e256428e893703e2317463483931236318249bc9590e762f6c5ea839317ae246e66d81350e7303641c2462d8c5a33822b3c13d060a259c2a388030c5a2dcc0998951088e01dc32c84370c1611766698508860b10ec1828347069631a462683a705a2256449e810d08b90c165b982dd05a2252c49e81791a1d0706401862d0ace258c4af813d0e761ce4034830512ce33944a5813317da24dc4aa893d0216137411482bf012e07046a28cbf03de35341a284410746256405e8cb3004e2f541c98bd706d204d428281a7123535362848cd317b932fe2a38d550b92189c65f4d45886e07cc0fa850917a2334e020819692ab151c15782c51aaa172431389551a1a32dc65fc459088e254265bc0691ab125561048c1f088a078422c49379a9a07d40f78c6917b61104434c04119650c16034895f12c6151c401862d027a24dc4a582dd060a21a46a6493792c610ec4af8547027a05e4187851b1ac5246e28f820a90d321a42e586358c2a0f0a316c17312bd159e48d8963100601d409e895f0a8e18d44a5862d011224dc6b5856719a2077c673462d8c6a252c2a3844912aa1164310862d19a2173467381dd1aa925560fa81e11aaa334c6734869994232dc1d3814502ee2564434838912aa0d7c1d08525070518d62a38ce512ce18d4034843b126d18d6672896702f232dc69186130c4e18d265bc3a7197e04c249bc0750892196246cc52d041922b61d6853d067504f6456813d11b10e962a78d26827b257c401813d12960b6c40189630442257c2a581651aba172c2e485f50c4e356c0348ce0827b0e940a2817b10d204f44b3854f06160a4c4b1893701860bbc4a88d45020604044ac893d196e04d42ef4d4580ee111c1d881650b16154c2f9860d069e348c19983a91a8904f64b182e702790e961d88165061e0c2428d854f053a0a4c4b1896710d224dc1d682ef0186348c30685ef12a2111c03b8553069e03fc08181010666256449e83a5026a08a26bbc42b038d02de31885c4816302dc058802699c333846b44d3d9a7a11626adc80312c6257c2a38951088e01dc1a78d5b08b135d61e18d3501d504b603780bd02591136102820b089a072a6b9c3f51ae300ec6b7c31f031e165c2ed413d875a04f26b6c4e7074935460bd829d199904f60b4821f00d6348c6a88613027a15a40444d49888e35226b5c21500ea35a64b5856b011119366a084588b0f15f42c345838b0619326b3c4910a013596066827699e333c419d4d63900625440b98077088e116431586150bea0cec1a783a7066625646b0c10d074535460b48d509abf05dc05c812c9aa7111c6a9834e8a1b044c22ec4e70745115e22e850d08ad35762a4896a9ab70ccc6acc437069915ae2b585ca9aaf0eec1af8cac9aab152c4b54d5386660d326a8cd231a9f333c0914d4d8a9625ac6a5ccc70675352603b834e9a8f34f422d4d2b9a560c7a6a2c9591a87136c1d14d418b9a18b269ecd3d078534fe19d8d3d8c2a18aa2b6c56d08b534b62ac85d69a0f055c07d4cf189f2338e318860e99c301dc4a84cd78082336265fc10d12b132e60bc8ccc992f0fdc20e465b8286186a32cc08908b215b62b6862c8caf0fc4696465587ee345a328c06d004d19265e983f117bd191e285807100fe0812321c09f08ee08d2320c03d197d18ee17c8d068c6b14ec671460b83e2182a314c18519e1185e1758ce08c0f0c4c66b43c1829632e2183c2eb060d07fe17881fe86770ec41e0432d862a0cb2198c315066109ae177826a834305fc0d0419f82fe067a0cec17f03390c5e18b833a831f05f40c745cf85d6)) (q (ReplayFast.packedGroup 6 0x8c451c89e3033a28dc5198a2f0a56148c17b82f30b5208e416682b1044e0b0c513896d039a141a11cca37048a294c29582f50a46054c179836914860e8452585ab0172174c2dc8507047225e416b88b48ba70bd417982d905ca22ca2dcc97f13060ea445b45ab85ee0bcc26482a88b530bd451b8231145e278c4628a270562063c17c859b9366245211cc34914960e4c51f419d945e063c13289e3033a0fbc5278239039a289c2cd82b1146d166e17a82f7126106765178651140608e40ce80db04f6148c17b853105e636640c7826506d2290c04889c4847308e451b419d940609ec2918531033a0244521836914a6291c2668da685230c9c2e98052833b280c0c78265033a0a444e28a528523063c13284630b5506760c782650002271452980070b52166c2dc8a2b033a083c14849c586d2290c23281811a2a0c7a328ca2f031e099432849b78ab6176a328c18f014209ec0cc815902960bdc4db80f3036e037c42045ab830236d42d54231813e0bd417b8d350ca208c24d9c1f9145516460228590924b0bd417b8a568b2b0bd417b8d3489df011402941cd85ea0be421581cc845f01541c9833c8353084410d8924831f13bc17b82f9035206c420581b3035a010c4e2818f136e28cc5018a6701be37246e580530ac215c4055418f938a13bc17b82f9035206cc117818f07ea2a4c51184ee845f08bc2ca8a11048e2aa22cac2531419063e17b84ef05f206a40d889c5136616540c749b3806e299c4d94595938a16542ec89c9136600dc19389cc939316542ec860709de27144e482f705f206a40d98dbd1579272617b82f9081606b40218da91429271617b84ef05f206a40d981b1138a37041f989df139a27246e682551add277e6e0802d138a0fcc2778dbf04aa063c2ca85d90c0e277a6dfcdc105ee13bc17c81a9036636fc5444dc1938a13bc17b82f9081606b402181a9036228dc4db8a2b14720fc46e683270bb615940288dcf1b893666266886c938b271427782f705f206a40d88a3913bf288c54949c589de0bdc17c81a9036606c46e68d9907ea37044e489df1946271411d8d6e9b8336641fa82f709de0be40d481b11b9a102c0d68043064e176c2b2859700a6063c1178dc101ca08ec55a4d9985ee13bc17c81a90362373420581ad008626dc6e88dc51b3201426e8c2f709de0be40d481b1146e0bdc27782f9035206c45158dcf869607ac5274dcd807600bc4db4a23839e288c53f4a0d847608bc5064dcb847a08bc5174dc9811a023c517809f1485371e12a818e9b8b28ac04389e29b8700bc19385d300a1370617b82f9035206cc54481b1146636fe0e78a2314f536f617b82f9035206cc4e481b1146600ec1fa840b035a010c5088dbd0b2a063c123822f155136f62b1805301c22b1a6ddc56500a5288e17a82f705f2071c51181c49b7303146c08db78af203a2141c283119936be02380529b5300dc06f859094eb0f8424d4a73808e037c029422f85ea0bdc17c8231045e0f6c00d81ac839b01740e6461b886a01940e641af8c02186a07ec1af01f9299e016802b140518d631a85b494cb15642f14a6187e62976124818e903f0e2c1c6881e9047208c3e68389104d29661db807d0285288e1ec80190359281e07280529377015c211833c813f0bd417b809f08ee08da462c2f505f236ba2b9c2f505f235da277ca5909de281c5328a5d0ae6288c46281b514c226ec0ac814b05e609ec17e80df01e6217252ec2f505ee09741218a7514ba295e2368230927f0ffc67a44ef94ce0bdc17a8d3514ba15cc511804105f232cc1e883ff038e29cc52b843714ea14ac17a852314ca140c12284ef056224fa533c57319a6288a2b9c57314ba36a453389bb005a0fd46b74db58bb20c9a6d9c8a7114a0b1c4574daf80ba07126d5c0470661369e25c806e9b47119404883188b27219443183a710d515ce17a82f705e608c41178d3508da022c5038a7504be00dc1f9818f0b2a164c2b9861f0156369c06d84b7055221b453048c59b460bdc17c82f311ba23141078a589b4f0bd417b823108be11b42438a749b470bdc17a814b05e636bc152815901ea34d452e8da71376132453a84631b56288c1f9802d096e368c0c78db18b26187c2434daf94c2368c17982831b5b05640a580fa850720fc14188ce9b57335c6d582f705e60a940ac814b01e936ae6d18cd7140e05640a58a61137603cc06f883e9b4f368c17b82f300de0a9c5308285119d368e6d18a5d1b4e288c6d4c24114c9369e6d18a5d05ee0bcc6d38a75049608fc5038a6101fa10541534da79b4629740ac814b05ee0bcc69d8a07047a29846d2c0f50549064e20081929b470bd417b8231045e34d41e9846d0026281c0c98a7504be288a6c5c38b1b15185e16c86169b4315240b882211ad111d60c38185040d065e23a81969b3f124424c8b32838301f40e04d4d82e601dc6a683c29b3b05ec184459180a616440c74d9b808a00bc0298d998ba60c826cbc11309ce0e826cac54d092a13322b5c56b060d364e08084d3056d364625982789b1f14f41d3833a926f05cc49b4d87853e361a6c6c20b089a147c6554d8b818a127c1bd4d8990a210ec4264ce387ea0c9a27dcce309f5361e2a88ccc9b0b16dc30c4cc380ba061c6614d8389420a1c25e4d4f82d2040c1d48d4f077d0276143809c994b) (ReplayFast.packedGroup 6 0x3a4195802b00a1035e06b838486f70dec5ea8353044a11e2618c3611a01113e227809508392f261b0837e96db0d8465e45118c22183c31c8631097e1444685458396da2f22090c4d1020613dc2c1812096db073c0f38c3096c32db45b04d4f8f7a083c3e14d4d9b6e12fa463c27b052612fc25087c081db0a342a1838d01d91f7e1c6854307851f6e46387db041e1f7a463c21b0422231a678c0d904f11eee10f87ba89f70eb445682e509f5255625082ef0a3e11146558ce5130226a411384d30a7233c454248b1871a150c68f88b101db0b84076411f888a2552076c16f0786183c2be80a30fa203b409d8087023d3486690833a92ab0e342bc47ed8426087c3f648f78fba149c22287e71212243c47b889f05c201ac2a1838d1a9e35344aa89048fc3087c3f047e5843e1f9247fc38911fd34566e98211123a345448f4dd39012203c68ac0c31a2937466e88b57039e2da26e8c1e503a62f126e7c825042224aa3fcc213043e1fe23f7c213043e1fba6e6c21f04261fd22f2c5e5033d372e3e5821b10f537260f181e916bd15e60b785789b8b02841b84dc1829e09e26dfc0c3150925a6404821b12d1352e2a58d4b0b9d358e4c9887b131e150c6b14dbd893e0df26b1c16f0c6932962a383c2877b151c1de4635994a0e3431a409587ee02522bcc54708a60f0a075c38d0a8603ac2bc84be934b16640cf450381b209da04ac4190129067e202819e812b140c04a89a4999f05941d688ad024a184430780870aee15f46b147dd8fba235a4d2c1e303ce07945c440959186147c18580950a0504961d688ad199e049229ac63709790256461851f061e34a40a28147029202541fc8535134a235a29ac9a50fb9025629a85330c8200f400e8094934b078c0f38c9104be2ed23eec21f0fb91fee4d38895071226923f8c7fb043e1fc26dccce11b6b087410f881a9b5324b4108882a8ff736a43fd87bf05021f023fdc287051a1fea6d4c80b00de09fc3e64da78fd2087c4874d99909a364e487828d11ad1fc63f8806f126a0a1c43347f18fe20a34140886e8fe325d413f8894835306a410e821f04261fc26b4c04d03552d866b48b6099c320ac10d89929193232410f82130fb5230e461821d19c135be1c687ca9793301c0ea8bc896c32f2c0e98b609ad307b40ea8b52930f086c4c78987132605cc03b854306a217cc1e148c98fce08444644d379002084448c4d359292086c4004d1f82de347a0d4c1a91032083c3fb4d1f871a128406185431a3d230e46187e69a5b0d7c1b54d1f87861844125c5770b6618e41254d198ff61efc3ff806f0942151c1c6816f12c9092e54280e9049612fa68ac2271509196e25080c30cb533a62a1816f071a0f0a2f2c59d0bca33024d9c353034d265605187d19a6e0f0a049c093017d140e28187d092cb26cc1e145cd83461732281c3f903d6140a260c4a1098122ae2508cf08a070fec293851f0a062fec20c88ab122213b45fb48c3843623c2455c21f08761faa3e8c3f90832149c28f8503118622ac28f8ce90fa1114e309862708a5230e1fd8bf89157230c17182dd05ce22ac69489489187259417082d5118634a44ca4cf399e607ac0f48b6099e72d640f68bf88fa3087c3f582e70fa133a668f8d2911e2338610f87de99b70e2c6dc40ed82de03b2084c189021132b60b88d6894070fb45014b1b874e3382589c2110cc91ad620386b4834f0e1c0d34a5985e229622e6c0cd0b9900ce01d803296230b4c6c948ad82d222b2191c3130645173e2a585ce95ff0ee46564abd87e20c9a226c44d03891ce625a87389553101c2048536950b12841344a7386be0e8608683a08d6b10941fb83ea8d671acc35a83ea94970e1c52547a78f260e243d34261844e0982091c1690a96048a533c43b0a76116252bc05d039518fe2a8863e94a705a40904a4b8a8636020c0c4630301069e2a1816f034e362a521c3771b4528fe235836684db11b41364a3988da126a51bc01d002601c2517c393110915be0158a728abf157c2b74037806e02aa513c5990ab9218602e81c88b2300b42c8483790c220dc4324861870e0e34430405f8772017c1a149f593ce254c4fa4a238aaa330250acb13162213cc56e4a1195fe0e4c5824a0d81ca366a501c4ed0905278e0f981d91509277e21581ca86ab0d54195800c872f0e5c1ca865a939b0eec1dc883c939310ac2214091872602424e2c3211a5a024203dc55900f526661c6899893673464260498387de0c7a4bfc571015525e6274849a92a70ee4032c065086a0d0a449c09708da08d22b8c57100f7175c190407980f201ec006488f8442254a200c40119e9164e1dc8592911b0eec1dc86508ba70c3c154413d8ba604f444683ad111d04f61d483ab112501f603e813c92db33cc05349538a92111c0b88931860e245667485c88c2f05d42a584d1074e0b6430b88b5816e13da41ec09906cd20de1c589528ca30c7466d462f87fe21a2003c3f10c5e18cc0ca85d9000e0c9a31fc17b054233322e9c837107a20e22e6c29704ed16e640f8822833f01240cf45ab89b60e722d4c05508420c5a136c26d046500ce019802d16351196696832681230244232835c8b37231453f452b81c2014a11cc3f500760c9a0e6c5cd0c7d06761188a2f13c606745018a370486063c17a82f9118a289c158859a833b))) (q (q (ReplayFast.packedGroup 6 0x3b406c80eb00f2150c1d8821105e2147c2228d370fae20b4464828d02f232ac666880f0526134c68a88ab101103b606c821101d601e41c6854302de20b469b828d077d036603c80d901d624aa06cc0d919ca01e407680eb114503b603c80eb0fee03b448c40d9826e09ec06c413781d601e428f844502c204dc49588a3125e24741d8816f0a860e3465582ef0942247c2698d37034e163a0b0c1370a3e34a428f80a5113104de495892f071a376469b40eb80f21fe46e681a91192147c23b87ef014b0a4c185407981d6029403c811f931e086c41240eb843e08740528079102d029607580a500f22242075c0a500f2087c3e440a580f202944d3821f014a01e441340a580f20294075899d076e047c4b989511211047e28f895d02f2333413d80c312a903ae07580a500f22572075c0a500f203ac4a8811f051a025428f87a5117e1e8c4ce882512e62ccc05182e1076e030c04181371301047e07580a500f2254414681f7088a22fc4ce89a9104a25cc0b180a30a7211fc03b84a10186336c1358d8281d7029403c8908814b087c03c80a50d0e03aa052c0a50a3e34a2052c0a512a21fc403c8541043e147c29688070ffe1f540b180a3023e058440f411f9a9a11ec23f8511105103ae10f8079012a1a2459940a580f21f9204ec1d5178d01e628f8079013a02941858ce0814b027403c851f014a1f2c10d830b10f50296052809d0cde047c4b4828701d6206469a8287071a05bc2a181a705aa171c2e7411f80f20362074c809050e028c19a8d4c81b3147c18540a5813a01e433780a50f96086c426895110f5029605288c3034634d414680d8814b147c6668951028a05e447b409d80f219bc28f852d043e02946da8da7199a25440a387cd101601bc04e8dd31045029610f821d00f2147c052830b0f85029605287f1014a047c33740a5843e087405287bb12a21f0a052c21f043a19bc22280a506520a343fe40a592a21f74146832a80f319bc1d8851f04f603a403c80a519c220ac4ba8895018601bc69488c105c2028c0418ccf130a26ac09bc30f028a177c2368510814b03a405282a881d7150c0fb8445043605cc43d8d630fbe0e343088ddd130d02962a1807901d209ec33781f705f604dc3e588091002088c0b7838d0942030c2d285630496208419a8d4d149603ac052863d00a21804023837c866b11ec23f85111059092e1b0836b06da11ec0508d4c834f030c250824a826f01e4074827b0cde14b409b886f066a0e1c0d343358a8614b46f1861106f6069e5e48888826f0e340b9854304f614b43ef86110c7213040b987df0c2218e449a88b119ca25dc23f8a4b179225c203cc0e904f619bc28f852d043e01e46da87cd1016346404e8161104502762a389951a521f6203cc547043e0874074827b0cde07dc22281370f86201433c88110cfa05bc1c680c3013a1f7c31a87d1008a1844306802b0b660dec2f78051150a17941a8855d011a01e209bc547043e03a419a827b0cde147c296811f026e0e1c3e3816186c20e0c0a3830e826f1f0413d851f026e1f1c1bd86110786058418741378f8212843e287bf04f607dc2228375026e231c23d847f0a221f3a09bc63d0c2a0f0c09c813704d5047e10f8d19023e347c21b843b1ace2032074c33512a236e419a866f12a2068c13d84450652372c06ccd350a8605bc1c680d910320b542e785c70aee17fc31c8b6d104203146c58d810fda03a206cc38d02de150c296821b0fbe184431c80d9131603140d38d810fda1f42194c54308be087410f87c30cf220443fe867d02de0e343ef86110c1a17fc31c85ef16da0ca44094335855609ec195884d04f60cac3ee8da70cde2db43f3838d0a86230c6f180ed11fa184444f849f0c72339425f847f0fd50cae3ee8da70a8619bc22f8445043e1f843dd86630cce05bc1c687df0c2218342ff86390bde2db43f18329893e03140d3847906fa36046ba87d1011e1574194832b090200ac2fb8079079a00341ae8335069d19be6f480950a3e37b46f78b331be219bc6fa821f0e960a1c35e4df58ce60a1c32f4df18f62087c348466f8cde1d2c35e8d1f0e6d19be10f86730cbe347c3374def830e061410281491be237cc666827b1bdd37ce6f9868b04361dd26f9c21d043e19ea6f8c7af043e1a3a6f7cdef0e6a1d2468f86ba9bdf087c33686711a3e19726f6c52d12a235ac5998deb9bd61ddc10d868c9bd7087410f867e9bd302546f58de91186147c0c38185040a05241558ccc9bd714b46b58de99666379e334821f0e0d35ae0c38185031235aa3f5c911043e1faa6f2c51f061d378e0b983c288a30f6c1f084509a9b030c2508d4c9bc30a240374ddf822207226eec37b0bc9376e0a2830e9bb314e40b483be9baf149c28f85069acf149c28f8d669bab00f405f4dc5884a110a3f6c35308f6371231bc185031209ca2dfc42f10c11446293851f0a090efe17283ad08fe14441df4407880e1072169cb1105a604042df4477850e347c3f6426b8c7a18dc2fa85af06a2179413540d981b211dc65e437b8c720dec23d8d8088ef11dc13c4995818605bc13f89949ba70d841c14db7863a0dfa247c48f07d5342e0c4831d08ee0faa4a8c29312a2068c1e04d01850a13021bdc4a3018e149c29685ff0b660dea23cc16f0fbe18442ff8577071a127c062837d1aea) (ReplayFast.packedGroup 6 0x3946d74153808a281a095c38f0bc5045e124825b04be2eaa062c0c5048e096463940c5976e09045d640ab853a367204fc1690752337c302839a812b33ec24d405580aa14e2047cdb3012a0d444594055811e015455a8925013e0dba02ac055160e2b542b98a810562023c50d80ab00d20bd40a5815315aa04ac08b408f80aa2c1c317808e81570154583808f127e27ea047ca4715aa015458382f9011e27ec6aa81d71501023e0f78a4680ab02ac02a8b0b011e1004523408f811e076c54040ab811e2014540408f85f20bd430d88c51ab101561f7831305ea0be44008a810c362be421088c513f600d419180550ba2176c2eb85dd0aea187c19e85a90b2a286c047825d15a9023e2fb8421031e05fc4d682e903022ad404f8b0108c2023c18c847707320c541e684870156127c06284eb080606ba0c0c19502fe118c04683cd001a066c0c04595831e05fc2ca8ab508c60f342028aee9003076c523880119ea20160f089fa90030f441fd8a4705ea0be40ed81c7150107fe1dd81fe8ff70d7c6cb47f784420d822dec43b0b79162617780c30b111fd60a782288fe701dc6d047ef89ba33b21e7c3cf192d1fb6166813a8fd70864224854719d61bf23f3c411082e0faa3dec3d907a210722cdc3dd07aa1072106c1870419045e1218117114914e629c8ae9152607b40ea859b13dd14e65498ad10ae6074453f411d803a004405f411b823a2d3c08d8b728a6b00d4190405395ce276c01783210bb6159429a8a4d13b60fec0c88869143e14e429a8a4d036a014c06f8aca8b5f0fec4344539808e2bca18bc317047114d656c81e3154102be29f821d08761ef4057413b8502089c25084d30a7211fc29a85af0b7604ea3ddc6fd198e1eea3f2c147199912f6254837e891f125c24743a188d211ac1d041cd839a12f23f1c3b1076e0ed46968996867f0cfc1ce47e1822635b226fc4df09c60faa256c409095a0faa001c3b7076617842aa85ed0ba20ce4001832688fb11f41e647df876e0ecc2108336871f180c1c747db808e0cba3ecc54f06151f5e01480508fa705d46a547d185ee12ac29b4473993a06b203fc07f040d11be239846f0a6d01fe03f81ca8f8b06d42cf47c188d2119c29b465982ca1962253cac9158e057a252c4a7094a0faa3dec51309e91eee1108306818b03141c58dbc8cfb103c33e46fd8a8e378a33ec41509ad19e62a685008a2b15046f186110c2618e431384bb0a2a116a337c4a9070908360c2820c8ccf0c6c1a6466391b209e2327c373147e0db22b5c56b0111193606680f28c930f8443843cf879e0f64221463d85b214fc45a8d7c8603109c22140af8a92193418040a9815e0014054411d823204745cf463580560c9a2b1cb610ac518061438dbe8bff00bc55e4503896a140a1cbc4e31a650d561d98396862b0c541aa45f1997e25aa1e1c3c319490efe0ef83be8ac7329c2bb8ca903b22dea0efc56303ea077c0f88b528ac7158c5ac81db16d5158e0f985628bcb242c47d838b1095173651185d08b8f2d440ee8bba877b0ef44c845bd8a8e34fc22c45b98b72213c1c388468b730e3447f437b86f60c1a229c54708a60cea2d2c1751a8d15de65381db1951158e0f081f5178d0dee6a0837a898307bc0eb8b62897f1a6437e83890e01120632483f307ea315223ccc2103b6319223bc46109110c5e2f4831688ab011c0228c10889f113c64c8c2303ae2f72227cc1f189a076c5e843c38a8e33aa1dfcb89185a07645fc43078a920c1a1dec989071621e21cac5471a790df60ba854b0786331c2c5437b8a9211521b0c54908aa35046ae42b79a3a377c2ef413b950a04ec15b435d844e193c2de8b10834301240d0435185960b3445d43358a86127c1c38964842f085c19a881b051a1f0a19ac28905161f3210bc06f0ffa0a3c3df4215842a085c3f9432b866a0caa10ac35d043208544c5433586a2088419a435d92420884494432b8656209210bc813042e20821a8c98f042a24aa194c32906a2264c10a892c86a3326c4934329865220aa19ac21912450cae3fa8217102d0ca664d881a8607036c2dc426b81320daa125c64311260db2111c46b19ed05862a2830282731fec0b08139112105861c6838b134504e61c3888881af36dc06b409585860b5c16c88b680b70fbc6e1405980b601640af4079812a113c04a851f00f2349c3ed411f844e2f5204ac0950a3e01e46a88df3035237ac599852d0b9a04e410d821d10562024400811f02c20e1c618882082c30a1410e824b023d04e604a851f00f235446f981a91bd62ccc29685cd0446087c6da8811100a205c3fe8139070e058209cc28109420bbc1db8543043e149c222826b06f617c4308858f194a0ef409c8169069e1f4c19983951ac22052135c21f0a5a0582111c0950a3e01e46a88df3035237ac599852d0b9a264c4c789691a6a20641358387044509ae14085431bc618441bd822284970b542e785c70c72152c68042238a5a1ddc4c58c311665069e64a8255180d05866188812826f079c61640ed86da0dcc235849a81d70c741b540e9851a233a052c151058101e605280790422084c3e5407980f202943de821f10ad03666a7821104362152052c07901d606a46d480ed01b2084407580791b9e0e342a18ce50fae058c464851f1a6e029407440ed81da03ac03c8dce81db)) (q (ReplayFast.packedGroup 6 0x9400b86b90f521d1c143836b06da11ec0508ca302421eb405f87330b0a1d741138a850b6216b413082c319ca1652090c31d01d616ac1b583e707aa25e2075c0eb0f4a03ac1c581210ae61eb4399856907ba1b7c16983b507ce009418d831d0a2a14ec09287e1073a1d7411a84cf05361d1c251835c824b03ac09085730f5a14ec28a83dd0dbe1ccc172831d06d611ec2b482d3076a08243cc810309a2340c32586450b820de42c6412181d61ccc09282d30242127c07583dd07160f9c1ea831d06d611ec24d86df0cce05ec2ca816705ae0a2c0e6816082f705ec14e830c824b03ac38141218f5203ae16983dd07160f9c1ea831d070e03ac373836b06da0284037849b09d61e7423c81030242152c23b41218b2a153c6a8870a81d70f74075841b0d8d03ae1c580eb05be18fc2ca82d70ae61cfa075c0eb063a0dac23d836d014204841d4810314a615f4307857302d2337c3da4121875205a429e812081d70e2c07581250a960a12092c49508f60e2c18e836d0142049423283ad08361c3a092c16906361e843978125196e13ea232c0a108f60c6c18e87e1197e0e7444980ff099e0a6c529857b0b0216ec32584f70e7e1da46a2875285a70f741c5831b063a1b641b5836d08f60284395878d02d2119424a8797075a14f417281210f161f843ac889305a60a6c113874488cb0f7436c878d02d20c741b6872b01420dac1f383d50f2a126c2a184eb0f16040c1d482e11a410f761ee838a87c7111c3fb43dd863a02e41b6438b87ba1e342d4838b09761ae439982890d121e94447858287bb0f741c4858708361a6a1eec31d06d611ec1f383d507c60f74359838d0f2a16a424a84b50f2e1cac3c583a708ca12ee2ca817909750e2e35c838b0f51161e1c383890d81160e3c185870d610b7e16f82848ad30bac17880210e391456223878289771544187447985ae0e942ca446587ce0f541f183dd0d661e2c3cb84d10c79116e2c1847917b1024601d83f508ca0242211c4ab04e50fb62cc81a087830fc41f68c928733042c15c43959a56121a142c63f0b2908be2a8830a835706c40d541c187de181a03ec66908360c7433382850f4a1a343d88de302e6184431c807d1a021d2c65e8791066a0a2c39b407d8d1a106c33387870f4a378c30985690c1a17bc66880210e3e0704108831d1672314462f893700fa00bc2118c63045e17a419042858cd2106c333867307320a14010866b0e3216e438e42858cd219cc62b8b39008e314420d866707820a14340868900b6111c0ba839487831e243d484470b490a161cc86690ce6315c59c804718a2116c3c183c1050a223a22dc171005e1eec28a828f07e20a421e0c7830e3a1d1c44781a304f60a3c1e08c6f0d710e66334867318ae2ce40238c510836199c224845b0c4a18e41cc86911b8619dc1f884ba8733112422d862119a20c6c62d831d18be2a7c54e87eb19ce1ea40dd875d0fc21e641cc85f9093a127c6db878c8ce719cc10f82130cd519de24e849f1b6e1a0a339c21d004119a638186690e0e1bec2a38173194a1fac22386130dde189c010822108b5197e292851b099916e637e844719d5068620281a08b3726dc190457780d20e6e21b857686f30de41cd42098b7208243754453888e114a2c3c38d07121e242d5877e8107030c17785871ab500862ca8021010618fc2a88d290b51020e340868d088e0edc34885410b362544339808305de12842c6860d0d1233a4055865e81070f9c012831b063a133c1ce868509aa134433b869504661812010c5950106339401046678cce1ea42a387b08ccf15042a187a480430f541f184430cce25440bc8d871a120f9c14e802504660c3c63d827b07aa00841f180171966072c227821f0f4a1cdc3a587b11a3e1af2333c4b507aa0f8c221831b063a1c1c38786ff1bce10ec62e8c61072631a230dc3e707aa0c7424d836a8c1705e418640838b2a020c010801700e1082610487ac8b53009400b831d0b51020e041866707aa0f8c221420987521e82041c54f01060f743ec830f029208242f2ccc90a09082601083e30a4e13740e5820881070c6c1a6860b12a20f9c01283d507c6005c3a587870dc6110c1db854f04661cdc6a8860505c202fc35e87610bca030c051827f0105182e4a883e7004a0f5401083e3002e199c221854f196608cc6a880bf0c0a072c10f85e50d9a1b54368822718362dbc0ec8bcc8c0b153c6ed85de8bcb01ac08d8b788b7316e41d583ad0f3116e636f83a70db516ae2548db68b5302fc1b645958eee19fc10f87770ed619fc37b841b0ee6151c0b984470ef61654067876f070e351a067c31d019e0e022cac77b0ee6151c22386af19d633a22b9c49501d513ae18d831d0b5512d60868cbe862331ec6944295852a12ac13a81470621124e5da8bf904be3242122c24504b60312122c493172a09145c74493848609745f3409f8202027a23bc16907523482201c4030e091186144827f11b9109e1fe8442884b1094213853688071bd41108664879b09541268c8e871f2fd40f28b8686df0f4453a436384a635ca1a8c48d09260faa19ec87f059a21ca174c36305d10c562dc85e485d312a41c141af885606ba158cd6f104906be4ef81c700c2082a04fc4d5013d02a669880a88337066c0f18cf28337182c5ee81ef16f5065625a8cf08303) (ReplayFast.packedGroup 6 0x1a8403a84a102d6031408b872709a604dc09f85190ca6168c2db8ce70566180209bc09d089201d40b5821905e22a3c32d4117813a0bc40c4818702260aec15c82a10e59031611080c505ce1b2a062c189030e0312052c0c1053a0a7c1eb83e9093606240118183030e00540528245017e03161cc8136814b0304110829d053e0f5c1f4849b0106027405282190312061c0628399022e11fc627411783122f5c3b140c58312008c0c18015017e031423f81170dca1afc0518b90814b06240118187002a0294347813b08fe19d40628399017d020e39a868b013a01d40c481870d761ebc0b587ed0ebe044c1cc82b90f361b8407f83b307560b940414221818209c4349875104420a7415787b2844308841f4818903060f5c24d8be10e7909c60c48185052609c2157c6c302d608843db8541013a112403a8287055e031c3d542af8a82027422482f10312061c08982bb05721e7c150c4cf01fe0ecc32d4221853e08ba060c09d03060f5c1f281871626110c22740bb8da601ac33a40a58312061c33682cd05ca19d41cc8660813b029404e80bb01821dc205dc0bb013a02943c08183030e11d434384450f4605c410d87f30aee1fda05dc0a5013a0a843ad8221058a1dc2052c0bb01490886060809c841b083416482e10da5083639382cf0d9504de09b872705a21cf209bc2e305921d9a060c185030e11d4102851f0bf9029604e80c1014a1bd415082c50de5030605280c10dea02ee05280bb0e09047e2a384470ada24da05dc11f043e151c04e80a507be1be403b84470176153c09b843706961964362860b17da083429385e4826f111c03b854702e604dc034856d011102ee223807707ae0f9438684430876299c05d82af0c55047e05286648183152c0ba80a5013a06140c38475040a111403980c1023e32b403487050306061c1cd8360823f027423a844505961a2a060c2fb0805029608f80a50a8e027423a844505d6088415a8189013a11d42938187030a08140a882c10442030416942eb8312027423a8527030e061410281510582111408f80a50cea0b14165c21d0a8e0ad2060c09d01821fcc16282d505421c9a060c44702ea151c06081f5056b24542c540c180d20bec04e8189030606140c3836106f60b1418680c103ba07bc1508bed19422f0c33182650e810abe03485f51aa5047e04e84750a5a047c33d8173059609ec15786ad08361de419a8d0f0ed90abe04e84750a5a35ac06d82ea823f027423a852d1ad6061c0c282050292147c6668d511b0e09ec08f831b0ce1047e0c38185013a08140a484750a3e361c6a881890a4e0544160852d1ad6029400f801502e6047c35086a90d4a1afc11387ed0d8633940388697043e01ac5b7411f830e061404e8205029211d428f8ccd04f6361c0c4852702a20b042968d6b02ae01cc2228547070a0abc3a6876300de1e9c3c98ca51b0a047a157c0c7066a1d0a063cce90c2216cc30c860d07620bbc68f84a10c02162439382b50b19029604e8185030e1a2c23a82050a5a147c0a48d6b0e9202943ba8ccd1aa2361c13d86bb0f5e347c39a40a5813a0294157878505f6031a18dc65d0d1e347c33642eb88360aa2165c185030606da063c2cb00ee05cc0c18185030e11d4102852d088a149c0a881571ad61d24063827b036d031e2a582eb0b9e1f4c2e585f5069e0ccc1c283a30f1e1e6c25180c706a902960c48185030e11d41028527014a1d7a186c2a1061a1b5c1678754861b0b1416d86d285bf1df4168875485a70b143ab42cb8eea0b143af42a18312061c15c82bb02a2149c106426181720ab209bc183030e158a04ec2610306061c139834b089e02740e78136813b060c0c3809d17f109ce0c1818704e60a1414dcb5903a62f1a142c1cf03ca2daa139c183030e35ea130c2610e2e0b54388426184e61c4c14d82610e2a06240c181870e22089c5f18c25039e30d2139c28503120614138c27304e214743f2429b84c21c5438882cb059a1c9467286c8850b0a4c37642618312061c1cc86c907d20f5c3888d1d05720aec392814502a2055428d82e5199a098414280c509360a6c15080a30d3903160c48183018a2fea14dc189030e0e6468e82b9028a05440aa82bb0a36333414287250d921c4417281130e360eac5d9428585e60054049829d0dd90986364871105ca06240118183002a11fc39082a10d3a02fc05181171721058605083728227044c0b0400788c6001c2434235802e19f2104c229057210cc430412182ea111c09041cd90ce10ec435417b807225b4193411b82362e920b0c189030e139c160412581be038c59c41218a9224c2082cbd918ca07c462440eb805e0a42067c5250a09030626085c680fb087c22c4017802e01f2010cdd10041009660e8bcf03b63102010cc1d179e07645b84017804a005c18e80eb019e0db405080bf01d616ac30d80eb019e16ac18e8cbd07ce0094119836b0b0a11ec010827b0c1621b2010c121063a03ac1c08db7019e0c6c2c18525073a030424e85ab197a0494360874f0f3a01bc3b2816f020a089c13485b50b6229642d6872304c20b0c010412582420c7407583811b6e033c18d8583076e14941ce80c1093a32f41c685430d4e1adc35186ab05de13541138a850b6216cc2d6858f04c2112c16180210d3d048618e80eb0702030406785ab197a)))) (q (q (q (ReplayFast.packedGroup 6 0x2b141b484cd159e345c0d88a611469098e0c8818b00462afc0aa815d02b6053425383bb0a5e0ee4328836b158a328c1bb8277060a28d411c85d10aaa17dc4e5804706620f2c1ab83931586254c1a3834514fa27b40f08acc8323008c560418b80462b040118abf14260d6c2ed85650072008c0aa815d02b6053425382b51b5e272a098c37705a229946d140fd95ca2adc059c3f5047635c2056c3f90321008e01180b3004609cc0d983d31a2e117c098826301fa12dc3ee8033015a195c54a413184c6008c1dd8373036609cc1e980fd031614a429082a3017214142c9834b1a2e04c425b896112ae0e2415942a384c614a429083b906961404098896112b60ea4457426386d6223407e82cb15ba090455c419187a609ca098c2a3142903f607e8191147503f6098802306e609cc1e980fd14aa0fc418f85d70c3e0f8422f81b31a2e12dc2418a0309d2110c5284131804602ce1fc84c90366345a056cd7315d9013e01c85710159008e16684c9009e0fe404a852f02b60db4446827907760ee4327802308d614a4290814d0a0e10fc0638413061e0a9a027c04f06960b341b48191016628945288a3b148a29241f7831f0ba215541688a3c816702cc09882390ba217dc2aa804f059a0da4264834705a6011c1318a6f14e229b41bb839306620f2c1ab4263847217442cc8521029a366c0d080db04c6174a169c9d9137a275c168c377198104c6166836914d22b8c5728049080a0ddc19885e70bc6156c2ac8da3155e328c13181a081672bd40f88ad2809f0b341b48191009e0d344a980b313c628040ed89e6816728945288a3d147627945228a4906460ddc2e6404f809e005416684c907f214840a6813101660b44248843f018e0c3c20982ac85a30b34264836f05a104c60ae8533041614840a6815500220074098830f017e036c0d48a5b152a366c4e142d1884e0b32159c27308be2c3457282b314910b2e12482ca859b06441688aa7145a0b3412d8a9085a30574299820b0a42053418781a8859b12045168d7115290b2e12d8aac85830fcc1248d70832306d41dc819119b233542bf42b98826031a15ac0e101c6272a159c03b0cad0abe559837715610a8e27684f115b50a8615082a312a6278c52881e114510a8e50881f305310a8650089e513f2076c1c989f4853329041c98a44850f0da457d8393160502465248ae5156e2c0c0488afa84e70dcc4e6836a84e3243423f890a84cf12546894245887e11040c4422f845e220c1c38880845f0e244cc422787f2132451c422198aa092461b420f98862f3c1248c32811305cc044420d964a2cf4598404f82b6057402741fd87ee110a0fdc415081e031a015c02b0a55005e00b835083f3005c3f341df802e123a0dfc01709bd06f600b84ac820f005c0834189802e12920c1c0170d69059e00b8d9e8197005c06540b1802e02c2059c0170165050e00b8cc2827f005c5994109802e042209dc0170c7504de00b8628822f005c66e4113802e135a06ac01701a903fe00b8cae804f005c01340c7802e0faa061c7f91b5102ee41b806e814b005c65d8433091d027626d850080fb005c0fb809d1a4901d629e84fa803f111c2bc4015802a01d4672807d003e02740c38df308e101f600f8189030e01d468e809d030619d4108875f00fa1d5408b844f04e6307c0b88437069206fc0de83e3188a0c5c623408396ce075c5aa401f802a01d4672801e80fb01d46728014803f007c162801f0312061c03a8d1d05aa1c9a00fc189030e01d468e875505921ca200ac0150312061c03a8d1d041a061c0c1844f069609ca00ac01503a2073c08b401580fa06240c380751a3a027400f801500e219d405d821116cd01f60c3809d0306007c00a807103be020c36e86610dc211242a38ce70b4201f2041c2cf04e501d60c3807503060614052834b010601d40c1818701862f1c61681e7089d030e04e8183030e07e422740a584e601d605280750312061c16e82e705be0e6436b40a580ea06240c3877d014a0b1416d876707321ba2052c70d013a0fa40c4818307ae061c39e80a50ece06ec6128bc7044e09243a88c2f018e126a052c09d00ea1df41078187183e04dc13d80750efa02741078189030e0ae408586e902ce0bfc2e185cb02261e7c1d980a50ea203fc15d84cf05e2061406182a30f6e1514250858d03fa3032061c0750efa1ba40b3873d013a0bc40118185002a1b0c05f80c30146050c0fd8b98826f027403a877d041e06240c3813b03761d9c08982b9014a042c3cf80ff0ea21ba41d981670e7a09f409b85cb05fd04ee03a877d031206140c38c0b184a309c1328751018e346c3db828f0d8504de04e82f1031206140c3827d18da3054613826703f6050a08bc09d030606140c38bd1178e07e45de40c78312061414c8422818b04346af40c18aa60cea052c189030a061c15d82b90a4a3702041cc0b177a076c60c4075813a06241eb83e5030e0304138822100ea1d2404183990e82110c21d82d1037630b2041c22100ea030413886cf03060f5c00f83e5030e0054221807105ce0efa03ac0c10106088405280750e69029604183e90312060c1eb8be1045e126a03ac53b013a1124336873100ea05cc185855100de029405586a0814b0a1c08b80c681070884060809d05e20a7414f8083089214ec052866d00de) (ReplayFast.packedGroup 6 0x21841ec83d1086602b420e40d983ca079c0f182851712246c21583f7003a071c058c9c911920a7c149807905e6153c07b8604801f02c400781a1119203645948419083606a46ce8d090fb227246798bf910c201741f089591722037c24d81cd04ae2fea06cc8c90162003c0d081e703ca10640d48d090fb227245c4805d12b22ed41b18c86816302c40078bc703a62d640ea834b17f102c600788c90342106c0f381cf185a0a140d480c31b3a3424184830b0fb2051428d834918560e8c614813d051a35ca007c1e903a2078c0078b5303d60d2c5e5400f801e10ac0d487d903f9003e46481bf033601740e2886107b207ac0f18a4f034200540db8b2d03b2003c06c80df1726256401e81270412012c0cc8108801f003c03880ff0216344402580b0801f003c01e864d035907660cd805d03d6078c52782fd028e05240598b93049e1ff41088916837f066c02e81eb03c606846ce8d0912b22e4c596824f01be1efc1088852834306840f181d103d607a45e28beb1aaa2d5a0d5cdc9071d06865f481cf03ce07946138c791aaa2dfa0ccc22b0386009a0cbc21b043e25220c8c1bf073906162b181851a19062e29885230999014e0ef8052830b365c03240f781ee08ca0afc431068505760df83a282b7190c286865082ab096412d8ba882232f3c1278b8c821f04440878026829b0d7c19f404b809a012c02f413789ba1412083c06300bd024e02f8107012502961fb81370601001e00380a48127001c0494143800e109202cc00700b104c6003846e822f001c3e04109800e11ca07ec0070fa103ee0038aa881ef001c0cb40bf800e050a04dc007013502ce0038640815b001c2d340a7800e045a048c0071975019e003853680bf001c0af405383121332027c007085e0292024c10308ed010e1e9841c807300b427740378f921f1c1c387cc8047003c4b34007800e014a00dc945128e0e9c4a64007806e006c024802307760ee45788adf000e010c01c865106d6064451e803b0472176c4e98565140d00e600d8adf15e200dc02480231562013c6b98a3d03222bdc25c83f108c60e52003c03700360124011800700722ac4027c23f04762bdc0c88a3c8073001c00d80370092008c1dd83b90ca20dac0c88a3d049a2b4a003c01b15be00dc024802307760ee40038ab10ca20dac0c88d731479001e00d8adf15e200dc024802302b614bc11282751ae628f40c880ad15ee29ac25c83f104ca001a01bc01b00920eec1dc864f06da022c4468adf14322ac411e809115e1006e024802302b60eec0a6852f0772017c446827500ce03dc327808b0036013c01c8a17155e038c11e885904ca29a405689d1147600dc2af856e8073013c1dd83b900ce193c045837300be223402480b3141e038c01c835b0122094c2ed8a310aea1004053811913d502ce02783bb0772019c327801b02b6008c297805f111a09d402480b3047a08ec50280ad141228344da40b3809e0eec1dc80670c9e006c0458023029a056c07b852f00be223413a80491ae6024450280ad1412099442c80e5136902b620581aa8123038c03dc03912fd013e1dd83b900ce193c045837300be22340248ae5156e287411e804f023227fc20080fd1491019e02f888d06d214bc0118521099a056c13a8049029a03ec0118521029a062a02fc049015a008c1b6836b026206440338a4914e22b940c2840b047217442ee807b12a62a0c048805f03b227fa048c953150610a40ed8b0880f729241b5836d01222bec143846d1376031c541842b161207c456b4067809202cc0338ae3007608e42ed85650302275a033c0b3015a0db41b580490262008c0c88199030a102c0ad852f00f609d423680c711260eec0a683b906ee03ec0338953068e0d1405f80e50542221205fc9dd137e07844d84067829a05541dc8067025a00f41a6842b087e04f407289bf03b226c2033c15b004614bc13a80970a420eec1dc80bf1972019c084821513862a6c0728a2e80cf05740aa81c300da019a059c36d06d60124011819102b614bc03d8275112629141bb802302b60eec0a683b901f626e40728887110a0e9c1d48299111620d44a9862c80f70db41b580490046064465180b3148a28ec51889b9148600bc03d40b383422b8c0598ab28343068455789d114860394023802d1b7617ea0d0c03b047217442ed85f70aca290c0c089c68333008c0ad852f04ee29bc5128a69194608e452f85d10bee290a0c8c15b0a4205342978d3b060a106c13b80fb03173334436413186d60db4011815b0a5e066413b8ca3026233040c582d1055e2b8c13281a10b3a176418f82390a6a0fbc52289f9127e2c120c5c36d06d6008c297815b033209dc6518ae5156e09940c5831f07da17420c5cae506d60db41fa8cd3149104c61b5836d0aaa17440988ae5063e08e429a83ef149227fc49f8b08826315542e885e30ab2008c297815b033209dc6518131055e2abc559831f06420f2400283188263179c2ad826503410126011815d02b605340aa84a70322098c555827314c601240988ac48093008c55f818b06d22b3c1f8831f0ba216642978521099a06441398a63009205540ae815b029a129c1dd80fb139604e40cf8dc304322a2a139c02304c62aac0ad852f0322062c55f815502ba053425380ad0a42272c01783210ba2176c2fb85971486)) (q (ReplayFast.packedGroup 6 0x73c24e865f01b203f42cf890911c2098c31285b304d208945f0409783160364207841504921a64425884d1086025c42880c3014d0926007824911aa235c467812111a1092606c840f082a09242a684cd095212fc061c26701850926007824902de0e2412f88f1122223f466285cb0c2a363c696890484bf197c12f813d11ea0b8c21d88e908a62c6c1d688ed14e6226a139c7390279097e007812111f2025e00780971989092600788ef121224340b68307012f17243138262809f2c9c5a3824904be2cfc04b8b1e804b013c01240af801e33142e28631015d099e21f826684df35a4337426d997220ba131c00f0876115a123cb4d04aa095c5958cd71641069e6c9843b034e335c03c423f801e30fa11ec43b188108e611f8bcc845708ac13f8d888457238c21d88e682eb003c428884d10962114421843b02ea111c1b04221879a2fd41288c08843f09545e841c5801e071210ecc9f187507ce1f081f2843713fc27e803a843321dc1c3887c838307045c64213908209f4421421187fa050c27e844284130e2403a882e82bf136c0af834c840f09fc472420384b2091c61a4201979e2e741238c3283b3153c0ec4051885a01420ffccc90a9e13f407d41c184ba2f7a074c1c101d20a3c6f040e981d223ca0fbc38911a506860d08bd0814b0bdc255814280770bdc0524035807600d2021c3db008507ce1e98442827f04fc1054035806a2d520f6cbd11ae631120f5c00f17b22ddc0f78c4883d300b452e4123801e048a0e8c2d503a1079e0078a668277005409d414d89c6053209bc54f026d034e06982e883cb003c32c41e3843e258a057c2dd015d041600781048187030c00b818a83b7005c266409b86da026c3274087810e019a0ecc4db00cd02de29f84f5016e35f20ebc22d0549075616788a683a72aec53d81d71465074616282db114904f609e88ee839f24044288389121907361108bd28357003c227408f8356023a0e2cc3b179e07c462041c1907e210c145884e837f236c428828d122506b65b88c4103ea30ea0d5c2db05ce0b3c4bd41a1973e097c627419f801e29dc0eb8a2a8107003c0cf808303de07745e04083801e020a0cfc00f1af5066e007819b17a22dcc0f98c4c83332f646b98c50804b003c012419782d61f520bec15704de082a011c0191b1a008a0bdc05b04f104f6421838911d5042627284e103f50366296851f099902c60a1844281570ff41b78442814b016c033409d8a9a03f2043c1ff0962031a03cc0a51646038c5a540638a9a027202dc4b3095e031a01bc303006d01462188066809b1264063403f8856031a019c06313bd00460728050801f003c2cf80330022003c1fd8802806724f4007401181b2003c01f80ab07f606d420d8309061601e40a281470292147428d820b04ee33d46598011002601343f88032809b11340e4822907c208ca01fc0d9001e0fec0da8413083601e40d482f9007e082c10381510292055c43480f3010e016c0264087810e36e410b828d032d016e4348079002a10ac058805b035d00fe01f864681ef017410481c481b3003c0d8859e817f18bc09940b187fe2722026c04d03d607a45c04033806607440f48b68810f021c10e8dca814b039406f8bb8810f1f0c10f887a80a3037c5d8404d96fe07b463c403396fe074c613400f809a0144019800f03ee02940f58b2917de2ef41f786070ba2166404340a597fe2cb45df802f1802166c0cf40518696014202dc0c70bbe02c468583708057038431a817b0bb6002c2b2802a809b0144019800f05f20d2c02d81d103d62f2c5968bff040200bc0268b930642176c6038c010aca03846d7404d80ba01344ac405b80a20d1c1a5803316522fe45f78bf317ee0fbc01784210382176c2ea85650c3a102c5fa8bf1008e016c10f843d030213b45f48bfb03663322043c19f17e10146019808703d233cc1fb810908562d6c221800f05f207dc58a8b5f16ba00bc19085d10bb616642b2819f03022d445ab8203081602940d98050810f00cc05f8bbd001e2d640fb8b2917e2011404387d7144e067a05fc0330212003c1018cf308560be400a83f70816031c052844300a2030c0588bf50a0a06cc5fd854f17d212e46dc403383ce078c0e78033185a07945c4800f03ee02fc60c8c87007632240cf859d0bb2338a05fc2f904022d246438c8d1912011c02e82391ae6176c06c8565009a00ac5da404d80ba02cc094804d017d0366038895900262ed42498253048e31e41368c70812f025c07b40c38312029a019c34b006502c627f811680a3230c64b80ad0fb100ce02881e503c6003c17c81f7163200cc5c181ab170a08e42e885db0b3215940cf818116ca2dfc10180a5081606cc0568c9680a3078c1a58284801f06a406c800f119206cc20d80ab018602c409e81eb165a2efc5ff802f180e30040288211043e24ac1c6885680a3011402882b10aba084c4d2413d8162232400781b301b22ca45de8bf9008a2fbc5f881c100b6174410889a48163232400781a908320364058834b02130a6c0e881e916a502c621581c71236007405840d983ce078c00781a901b2042414f81b30696321c6448b49183210140e781e703c630b44308433083e030c09e8c9119da0dba09ec3f5062605f42ff8d7308fa1742084c00f0352036417981e7039e078c1a58c2d0b7e) (ReplayFast.packedGroup 6 0x9e05e80b5004d048621581fc81f7003c07d410988560adc6bb410797be313c0f78b7c809b05bc02640ff83a2075449c40fb81f603fc5d4824f189d03fe1288257173d03f6453828f106103ee61d8c4304ba2e7207acb7701c22c5a074c36b01920d9a06cc1bd1a1d034e2c88c0e819f042411440c984d60dca061c05b045a37042ef407d82760d9403e820481330dcc1b580991a0902de1218203179902ce1b7817b0551023e0478c0d166a366c62240af867a0b0c16c8874814f147406740a381aa09e2043c51d010d027642d886b058e2172048c10d073d021e292852d010d01ee4388233019203d203cc45505210186030810680b301644ac407588ba04ca02ac1650f9101360b981690f710126248804c807724cc01d8048803b01ac5b94017801e06b2003c055003a001c07c8dad00ea005400b8cd70105005e1fb842b139206242a684cd042203ec00b407586960156003807500a9007600380f900f2007466b834b010501e600e800700ab03e466b81aa803b001c02a8cf9030e010c03a83cf0caa325c0c181af0416102448d8d650bbe00741194075800e03e402a807519ae066a03ac187007a017446280ff016501560a48d06809f327c10e821f189d012661f8125174501066b98b24807703940718b1c804b023403d401f885e10cc048401189160f242424007800e009402a8d990022235400f87d901d1007e41f8d99003e06fa008c00700aa01e407480250022213c01d860b105e0b84027894b0082094c5fa4041976220bc1b48499009201045958c03180a2ff45f283a9005e2712020c23b008101264498d9719de322a020cb4118ea366c68b8c12807706fc171843b08fe323c0558c8c8023001c02a807900ea03a4012828d013a153c30588a105c2028c00884990e12151c3f480490fd6241c46584db02ce1ef401d4011851a03a430588a105c2091c1108cd90082004204ec1bf079e34bc0d34055847e00960038055062a009439c807480f3242c146884a80eb01d44278281108101d6146820680ab01bc46a838d107d00962cf8007062a003c012805519961024205850306fe0da409a820080ab001c18a8739000e009418a85090b3e325c204837f026a2f8201cc147057900961e78d2f00720094487891305c610ec63c4025871a2134428847f004900e64848271121a009621d8c84800f1054207800f004a015401c800711aa1bc441f88d702de01e42618075014e11141e14075882a01e426384c311ae015400788db016201d203cc00f0cbe036403c8283119e027446d82dd06f901e632f86f10aa213340c48079087e19e203cc8d7107e236c00fc43b003e2342003c039004a015420784150b3e001c05784ab0c6e02dc26380c3091a029c00b818300f1030e02a800f0162030c425884305aa0df2061c00f051223c403a88f4816f00e4012804e815f1184109409782b60daa003c039004a013c24a80250072013c261855100aa003c20a80b1000e2134428807588763192003c055098610542a880b1081e167c03a8637012e001c22d4097898618dc02a84150aa202c42cf829508da07ec03cc42f08b501d61158c0700f208ec6518c76809f167c1104039847e00960128039009e235441f828307121ce4469404f801e01d4027884b109a210c16a858b0b92189c24a826310a101d632f80d9009e210c13e82d5108202740ba404f88c20a241394039804a103c20a82f30aa200e446a86f1107e235c1c480e511a612a402980d31b2a0f840a1873911b609bc466823308762d0c1328b2e8073154420a8039092a133425484bf04ce062201cc55105e6009420a859f007211ec26180b1009e212c4268851087601d4136404f81ca025c1c480af0e72013c47e40af845601e45968ca304762d0a027c0e5009e073a04bc0e512122434027c2e308762d2201cc5510cbe036426680fd095212fc0e7818905c600e4425884d04c618ac31186150c6222b427c882f072e212201cc27f11c20e2446f4025882a167c027847b0986131c01288d511ae125446d843b015e233c17980b117d635cc63e4025809e12540128097009e11ec01c884d108602bc4284039804a025c027847b081e0e2401c870511e2244447e81df0c2e05344824039812e0094027847b001e00e405b88f5024223e205bc4c7098610542cf80c31392074c0584039827a02bc0e74025809e1254012884d05e6025c02784c70986103c20a859f096e2144058843b17d62d1405b83750e7209bc60b80390ac2180c1c840b7887611ec4238cb904110096027849505e6013c26384c3081e10542cf80b1016e1c1401240b785e6013c2618415098e02c4207859f016e030c3868025804a077a061c43b168a03845d78369097902de17984c3098e02c4007823d039d025e027847b1096242404b88ef016e125448640b782da0b54007843b016e144c1bd4097809e125417989091096013c26384c3081e1054058890d08762d140708baf19061c041b481df190201440c88c7f0726240a027c415012e154426684a9097e0624027884b109a030c13388508187098c3158615115a09b2027c0970aa21334254804f03ee2352027c415012e154426684a9097e0624133859f0316036432f80970aa203f402780dd099a12a40e780c3071223f4131862b0c2a22b465c889c8187025c2a884cd0952))) (q (q (ReplayFast.packedGroup 6 0x2b2046c20f011a08e45ef40c3846a03fa057c0af0bfd02de1f98255097236c401640af8bb61594091406789fa019a046c255015d019e27f8066810f003c5ce40838e72193a03ac15d1079018641d8833051620c2004ccb10df900166728005001200e40038495055900fe5c68ba703e20332004c00500ea002466980868013001403a83fd002a02340998ca1010610ac030846d194600fc083805b081a0022030c075000a13f427f80150b0a0424030816700cd018621583fd0a5a119c030803e811b0d2c03ac00519ca13a408a8039092a003c03a808d033601a405b80bb027200dc05282d50fe62f446258c45031a0c842eb8609045e0eba05bc08d000a125401c8ce5016e071439c886c816f001424a803919ca1ce415440a5877a08641c4838d131902460528562811b02340024075812201d45c54091800a100408240018002039a046c40100e9022e02581b6807302e40654011811602dc0088b8c800b00e4002408787fe33d409940398a12021c05c841b007100ce093810b0065021e003800d0a1100260068276800b14241a5813280070fe408180c6800300040078a968003000404385eb0aae04aa000c005068e024400085550ba200242f085ed076e0ecc00183c7066d00264c18afc800300141a383b707660ed4092832f065a002400083c5064e17442ee833913a9021e002834b068e04dc575400587660ec41db899b001e030c00283b7076222f404683450682021c0f0813500f229e2046c131069a023409a839c810f021c0028a2102322c3a061c133010f04c41b480c3197a0edc1d983b112de266c3c08d97029a25f40438131076e0ec424b8499129e267c3f689a0825704944e7400593e227cc09e85550ba2178c2ac812b13c204c41d983b506d227dc1ab835907920014193413d824a26ba095c9fd135e27cc1da83b101c204ac09241378fbe2b8209ac35f018504c61db83b307621f8c4cd4091886e145c1db83b30282143c1d8834513362674061881d03ca22f41af8090824b0edc1da87da822f05c42b5407f801e16f2030c1a500fd00d601a8060822700d40894087806a021a00fc035003d023601a808c80a300d4028409b806a026a025c0350095040e01a8116815b00d40564067806a019a02fc03500bd024e0818092816b00d4228813080ff01fc05a40df9676037c5d34053882e014a042c4a9010903ce27f8b3b166a07c40fa8b2508022c5a066c00f173d00d6007803505ea0be45468a771aee231455181f513d100d60668035001e2a3450581351512093c0ac82f502960be44e080f301be049201ac1b90069033600780cd151a07744f44135836a05640a582f705e61cec6d2412f966a0384624412590b606ec4294113818e044c0a18506819300540644123805e054a02ac16900a902ce51c80b2821f13f40af40cf802a033a02cc0cd00b1041e1fe821a81ff125433c4061838e072c0be806081fb106415c40b1801e2ea2057c23b01610276057809c806b003c01a4045981a2cd40228b35189a311406cc3ef01d5034e1958215070e0ca2066c069046214e4066893d033a003c55282c1150d0336669800f118a00d2065c17719fe04ba064c10f057d021e043837e805b0fcc0168dc68163003c61c40a7834205540e040a580ca0d32047c54d048a10fc0ed4031811e251a014c02900622c72019c19b0066020a049c3a90245023e16d88a8811b149428d821080f7049407f40799b2e34340e584e3073901560b1805480af015c62a4035833e2a32008c2411735003603d80110922003400a808c8023003420d800f001a004406d829706e60dac3178135069606cc240808f039a083401a8078811f010465a84550522034c5e9408d887e024a03dc00d03e601ec20d8d7880f7003420d808d03e6003400a800f06e6029420c89c90602004406d8297019603c403d82bb011d0046008800c814b06cc00640978c5e0dca046c00d053a0a7c01c408b973e080c5e8404180822cda02bcd7317bd003604b801509921314265800d046a1412006c3f703fa07cc05889c90852029417982f905ea063c29c81a902fe0c4c55289c114ee2a6402285ff005e015c2e885db001a165c0458237150e02340538a0b0c5e28aa04bc01501920f3c04b83fd0f7a101c10d82a6812f03f40648015054e03341fb87bd192e195406c8d91068a025a07ec2ad0193032417981ff079d032601c83a5079d030e1d883b5076e265a05fc8391afe20ea05ec0fd00dd02d600a813e814f0fcc0f4408185e6076201fc187007d008e0408022807302d4179801506d6032405e843f0882153c053851103b20c3c098803906cd02f600883ce816b004415680068023004404c8011127e02fa049c3f70571004606180150696003c008829306e60dac09a80830856024c08e89df026e07f2049c2f302f22fb465080bd016a0064049401183d6013c0f68481020e04f46b9831f17b62f3c2eb84f10972187c008413d82922f4a061c34b027a020c21582a9002a0dcc1b5815b023a246c4ef81a307ee104c0fe80c3018d056e1a5813d01062fb421583f7082606cc0fe815b1a16082c084413d801e013c03781ed027a07ac25c8106807300e4063415b8a223712083c00f020d052662281ef16e904f65e781ef06962dc209dc06b1151049617081d1059222ca05ac31113bd) (ReplayFast.packedGroup 6 0xa400683c104ae314400280a88013004c3e283fb0b3e06c400780150026002443480b1163a2e8404380af172d00560098009001e334c4a58b4f001a00b40148b1d17420fbc19385db0aca003c3e281b1010e054c5cb40098012004e006819a80130584001c94b014200041b6800308d6088c02884c3098e004a002c001001e01ac002800d005900163e7843b0f950006004801d001a005c0028001002a007c26e80ff00de02ec3fd8025071a25743ff80310fe6253a012c83110ca024c431401f800200740068017000a003c03d850916e610040f64001801200740068017000a003c3f7804b00de02ec017801f146e10046ea836d06a60d7c0128037071a1ffc454893b05da04044a7807700020374020402590ce20c4432885b013e218a00fc24b001e0d345ba8b6f1a1a158c6698b4f01ea0092004c017003e1efc433800f003a2194004807710bd007e00e8005001e2ddc51b8dd506e6003c008803a803b003401c8005002e00740028017007a0e3400f849500dd00f63df806b106100e6007802d03ea312200fc04b000a005c034800d0132158c5c580bb069a0dac1af8064803b04ec3ff4017805e0034008803d0802125401c8005001e005c3ec824f042e007400f403d801e00e401e803f00222f3a01fc00f007200f412c8011187500f6127825317a100e60028039023a2564017800d06d2334c2b18079012100e601c800f010e00f40738b8c807b00fc24a8039010e00140078401007a010c08d801e807b00fc01e80cc807f00e407d403d801e00b40fa802108022d3a01cc011005f0034284402d805a2cea011c023007a16bc28581aa805b31640238c53005e00e463583f101d60c9c2ed8597007e310406f802d0b5e2f7201fcc530f8a2f746b9825b189900e6023802f0022310463280e5030203ac2ae8565078a15542ed8dab06b60ddc5d3836918c100d600880068037008408280e30389005600d894d002a229c4a380350752251401f89410ffa2524007811e806b25244a38547128200343fe8077006a0ccc1a68069001e015200dc015114e1ff44a4894100ee111c0f14015809a251c002894d0ffa00e442e816b12822524223804f003600544a1838900923292027c947000a25343fe803910ba05ac4a08949088e01fa026c06f129225042238005129a00e442e894719d20126309862703cd00fe034800d128e018c037803f114e03146ab8aff10ba26cc4a1403f80d61ff201bc0db00990086007803e80130024044400d806e000c010843f001a1104007804f006e0dac209848109d20124685845f011a066402b84890c66176418f8bd3187a02dc59b404f806e000c04b4021801e0d2c0908053015600341b9862f0042013c02b806f09720662029c41b006f00340034015802a00da025c0150095014600a81f8809300540634045801e2cd2021c00d0fb100ae1fa802a806f043404285f1028e04b201acd490be6348a00fc0bd00c20a3406540198822131c0088187003e014a009c051069900460098cfb099200440028d38802300640098cff0021006600c83f90992126c0088a37002600342b383471a86343c32740198f8a00340cd4013802202e401b83690f8a00340c2834c80230044006810509920fe40da873b032600641558013083a101c6978739081202043274019836a0ab2008c0150992003400882ad0366104c01a80190086012404e800f0089010e00880350032132415681b305520164006836f0086375c125819504f202ec05280bf02fa0b5c06980448033132415681b50552003402f81ab033610d400c850d002600f404140358992004415681b500b200d402f800d00b604744ac819a80bf13241568413036600541fc80fd009211a423687f50165016e006836f09b2141c00780f301c200fa00cc1b300b2132402d836f00e200640e180c880b700541fc80fd00b611b467e805d014500d62648011055a06d402c800d00f6003c09781ab0336257c06640118992003402f82271a720dbc235846908ce34bc0da80110706053c0a380670452114401a81aa8023132402f8d2f036606d469c846906de089c02c800d017606ac008806d045205140a8830f0a3e082c0e44011823a003c008406d801a132402f8d2f036a06ac1b781ca80cf051c6f2817c80bf005402c84c9001a0fe4248854f1bae159c67687ef02260204125841308160aac13c8739028e055c068809b023a37540874059899200143e283f909360e8400680590046024202cc4c9000a0fe404a405582e60302026c055009a065a001c41b015613fc00a841300b2019c021800280b3106c05580150922060a025c0c3081e00340474043887e159a01bc0f101de0162011c06d004604a4093804b004f005401340238b5e010c01b8293002a02e41a581ab00ba017c011802680bf017409380f70c92072201bc0750086106c05c82a900da00540938129017200f4034827b01aa003c39c805f027200dc0528073014d01d62d7834b0209010e0948127002a01b4013804b008613241b5803d098a035c207841509960d1c056807500fa02d2021c03d00da00541308d290a3a035c28d8043000a34e407483471ac102b600a8127025202e426580ad14ae0c3c0fd81d7019d029e2a481168023004411380a680c7125403140e7849a0332065c83b051222e2056c42f0866)) (q (ReplayFast.packedGroup 2 0x4445928bd3064a002c06c4015801e00b40f883631889001e1b98003800600140d5805d0012008c0198129004e022c00340138026005400880f8802b0dcc009c0b9001a0026002819b12be06aa002c93d0007004c00787c5000a334c07c800900062e8a002c5af0f8a003c07c803b00122ddc11f8c671746) (q (ReplayFast.packedGroup 1 0x8408a800f005a002c00881f109e62f6a008c00f000a2f44022802b1889002e0038005001e00b400980010022071400180210036225c21c801517a2) (ReplayFast.packedGroup 0 0x3400280030012004c00081ab000e00d41fc801901d9000e0018005020a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17683 : (runProg 6 (evenMask 217) (s17683,get4 s17683 0) p17683).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h20 h22 h86 h88 h90 h94 h100 h102 h104 h106 h110 h116
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u116 (R u104 (R u100 Z1850 100) 104) 116)
  have u108 := (R u116 (R u104 (R u100 Z1861 100) 104) 116)
  have u68 := (R u116 (R u104 (R u100 Z1863 100) 104) 116)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s17683 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4823 u72 72) u90 90) u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1167,Z6096,Z1167,Z1167⟩,⟨(R u113 Z2576 113),(R Z7263 u99 99),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3722⟩,⟨⟨(R u79 Z343 79),(R Z5030 u103 103),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1398,(R Z6330 u108 108),Z1398,Z1398⟩,⟨Z2980,Z7676,Z2980,Z2980⟩,(R (R Z4020 u72 72) u103 103)⟩,⟨⟨(R u15 Z621 15),(R Z5302 u20 20),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1628,(R Z6654 u108 108),Z1628,Z1628⟩,(R Z3224 u110 110),(R (R Z4238 u20 20) u112 112)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5702 u112 112) u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z2237 u99 99) u108 108),Z6980,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,Z3456,(R (R Z4634 u103 103) u112 112)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4891 u72 72) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1202,Z6163,Z1202,Z1202⟩,⟨(R u49 Z2706 49),(R (R Z7406 u88 88) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3826⟩,⟨⟨Z459,(R Z5071 u20 20),Z459,Z459⟩,⟨Z1439,(R (R Z6388 u88 88) u110 110),Z1439,Z1439⟩,(R u63 Z3025 63),(R Z4066 u90 90)⟩,⟨⟨Z694,Z5458,Z694,Z694⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z6743 u68 68) u108 108),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,(R u127 Z3251 127),Z4362⟩,⟨⟨(R Z941 u20 20),(R (R Z5834 u103 103) u112 112),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2344 u110 110),(R (R Z7085 u88 88) u98 98),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3536,Z4708⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4924 u20 20),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1293,Z6204,Z1293,Z1293⟩,⟨(R u102 Z2796 102),(R Z7510 u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3866⟩,⟨⟨Z512,(R Z5190 u120 120),Z512,Z512⟩,⟨Z1499,(R Z6460 u99 99),Z1499,Z1499⟩,(R Z3096 u52 52),Z4116⟩,⟨⟨(R u15 Z739 15),(R (R Z5534 u90 90) u103 103),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u102 Z1906 102),(R (R Z6813 u68 68) u108 108),(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R u63 Z3269 63),Z4422⟩,⟨⟨Z1063,(R (R Z5974 u68 68) u88 88),Z1063,Z1063⟩,⟨(R Z2478 u40 40),(R Z7188 u88 88),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3613,(R Z4738 u72 72)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4973 u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1311,Z6246,Z1311,Z1311⟩,⟨(R u49 Z2920 49),(R Z7555 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R Z3978 u72 72)⟩,⟨⟨Z580,(R (R Z5243 u20 20) u112 112),Z580,Z580⟩,⟨(R u22 Z1517 22),(R Z6539 u98 98),(R u22 Z1517 22),(R u22 Z1517 22)⟩,(R u127 Z3163 127),(R Z4178 u120 120)⟩,⟨⟨Z758,(R (R Z5583 u90 90) u112 112),Z758,Z758⟩,⟨(R u106 Z2112 106),Z6915,(R u106 Z2112 106),(R u106 Z2112 106)⟩,Z3355,(R Z4504 u120 120)⟩,⟨⟨(R u22 Z1086 22),Z6031,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u113 Z2534 113),Z7215,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3645,(R (R (R Z4776 u20 20) u72 72) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4835 u72 72) u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1179 u88 88),Z6108,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z7286 u108 108),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3746⟩,⟨⟨(R Z377 u40 40),(R Z5044 u120 120),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1406,(R Z6354 u88 88),Z1406,Z1406⟩,⟨(R Z2990 u42 42),(R (R Z7703 u94 94) u99 99),(R Z2990 u42 42),(R Z2990 u42 42)⟩,(R (R Z4036 u72 72) u112 112)⟩,⟨⟨(R u79 Z646 79),(R (R (R Z5307 u20 20) u112 112) u120 120),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1653 u88 88) u94 94),(R Z6684 u108 108),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,(R (R Z3228 u94 94) u110 110),(R Z4246 u20 20)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5739 u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2249,(R Z6990 u94 94),Z2249,Z2249⟩,Z3463,(R Z4644 u103 103)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4900 u72 72) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1259,Z6176,Z1259,Z1259⟩,⟨(R u113 Z2732 113),(R (R Z7434 u94 94) u98 98),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3830⟩,⟨⟨(R Z482 u42 42),(R (R Z5111 u90 90) u112 112),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R Z1443 u90 90),Z6402,(R Z1443 u90 90),(R Z1443 u90 90)⟩,(R u127 Z3050 127),Z4074⟩,⟨⟨Z708,(R Z5496 u120 120),Z708,Z708⟩,⟨Z1782,(R (R Z6753 u68 68) u94 94),Z1782,Z1782⟩,(R u127 Z3255 127),(R Z4378 u90 90)⟩,⟨⟨Z965,(R (R Z5870 u112 112) u120 120),Z965,Z965⟩,⟨Z2352,(R Z7094 u88 88),Z2352,Z2352⟩,Z3555,(R Z4716 u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4932 u20 20),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1297,(R Z6216 u108 108),Z1297,Z1297⟩,⟨(R u63 Z2815 63),(R (R (R Z7517 u88 88) u94 94) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3875⟩,⟨⟨(R u79 Z539 79),(R (R Z5219 u20 20) u120 120),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u22 Z1505 22),(R Z6476 u108 108),(R u22 Z1505 22),(R u22 Z1505 22)⟩,(R u116 Z3112 116),Z4130⟩,⟨⟨(R u79 Z744 79),(R (R Z5539 u90 90) u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1960 102),(R (R Z6837 u68 68) u94 94),(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R u63 Z3273 63),(R Z4458 u120 120)⟩,⟨⟨(R Z1072 u86 86),(R Z5982 u68 68),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u49 Z2511 49),(R Z7197 u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3617,(R (R Z4747 u72 72) u112 112)⟩⟩,⟨⟨⟨Z247,(R Z4977 u90 90),Z247,Z247⟩,⟨Z1364,(R Z6256 u98 98),Z1364,Z1364⟩,⟨(R u113 Z2943 113),(R (R Z7562 u88 88) u110 110),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R (R Z3984 u20 20) u72 72)⟩,⟨⟨Z588,(R (R Z5260 u20 20) u103 103),Z588,Z588⟩,⟨Z1553,(R Z6562 u98 98),Z1553,Z1553⟩,Z3177,Z4186⟩,⟨⟨(R u15 Z762 15),(R Z5605 u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u106 Z2172 106),Z6934,(R u106 Z2172 106),(R u106 Z2172 106)⟩,Z3395,Z4512⟩,⟨⟨(R u22 Z1090 22),(R Z6046 u88 88),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨(R u113 Z2538 113),(R Z7227 u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3661,(R (R Z4782 u20 20) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4851 u72 72) u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u22 Z1185 22),Z6122,(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨(R u116 Z2682 116),(R (R Z7311 u88 88) u99 99),(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3760⟩,⟨⟨(R u1 Z426 1),(R (R Z5051 u112 112) u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1415 u20 20),(R (R Z6360 u88 88) u94 94),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R u106 Z2997 106),(R Z7732 u94 94),(R u106 Z2997 106),(R u106 Z2997 106)⟩,(R Z4044 u72 72)⟩,⟨⟨(R u79 Z658 79),(R (R Z5311 u20 20) u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1657 u88 88),(R Z6700 u110 110),(R Z1657 u88 88),(R Z1657 u88 88)⟩,(R u63 Z3237 63),(R Z4314 u90 90)⟩,⟨⟨(R (R Z912 u86 86) u90 90),(R Z5748 u112 112),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z7042 u94 94),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,Z3489,(R Z4684 u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4907 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1283 u90 90),Z6184,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u113 Z2743 113),(R Z7481 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3847⟩,⟨⟨Z486,(R Z5124 u120 120),Z486,Z486⟩,⟨Z1452,(R Z6416 u99 99),Z1452,Z1452⟩,(R u127 Z3061 127),(R Z4092 u103 103)⟩,⟨⟨(R (R Z721 u94 94) u110 110),(R Z5509 u90 90),(R (R Z721 u94 94) u110 110),(R (R Z721 u94 94) u110 110)⟩,⟨(R Z1789 u36 36),(R (R Z6793 u68 68) u88 88),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u127 Z3259 127),(R (R Z4406 u90 90) u112 112)⟩,⟨⟨(R u116 Z1000 116),(R Z5956 u68 68),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7123 u94 94) u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3574,(R Z4724 u120 120)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4936 u20 20),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1301,Z6228,Z1301,Z1301⟩,⟨(R (R Z2855 u103 103) u120 120),(R (R (R Z7526 u88 88) u98 98) u108 108),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,Z3881⟩,⟨⟨(R u79 Z550 79),(R (R (R Z5227 u20 20) u90 90) u103 103),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u22 Z1509 22),(R (R Z6494 u94 94) u98 98),(R u22 Z1509 22),(R u22 Z1509 22)⟩,(R u63 Z3127 63),Z4140⟩,⟨⟨(R u79 Z748 79),(R (R Z5564 u90 90) u103 103),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2002 u40 40),Z6901,(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u127 Z3297 127),Z4466⟩,⟨⟨(R u22 Z1078 22),(R (R Z5992 u68 68) u98 98),(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨(R u113 Z2526 113),(R (R Z7204 u88 88) u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3632,(R (R Z4751 u20 20) u72 72)⟩⟩,⟨⟨⟨(R (R Z294 u72 72) u86 86),Z4989,(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1388,(R Z6276 u108 108),Z1388,Z1388⟩,⟨(R u113 Z2953 113),(R Z7586 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z3998 u72 72)⟩,⟨⟨Z603,(R (R Z5265 u20 20) u120 120),Z603,Z603⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6584 u99 99) u108 108),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z3196,(R (R Z4198 u20 20) u90 90)⟩,⟨⟨(R u15 Z766 15),(R Z5640 u120 120),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R u106 (R Z2187 u98 98) 106) u110 110),(R Z6947 u88 88),(R (R u106 (R Z2187 u98 98) 106) u110 110),(R (R u106 (R Z2187 u98 98) 106) u110 110)⟩,Z3417,(R Z4538 u112 112)⟩,⟨⟨(R u22 Z1094 22),(R Z6063 u98 98),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R u49 Z2549 49),(R (R Z7239 u94 94) u99 99),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3683,(R Z4802 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4856 u72 72) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1192,(R Z6136 u99 99),Z1192,Z1192⟩,⟨(R u116 (R u100 Z2689 100) 116),(R Z7351 u94 94),(R u116 (R u100 Z2689 100) 116),(R u116 (R u100 Z2689 100) 116)⟩,Z3764⟩,⟨⟨(R u65 Z441 65),(R Z5058 u20 20),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1429,(R Z6370 u88 88),Z1429,Z1429⟩,(R u106 Z3008 106),(R Z4054 u20 20)⟩,⟨⟨Z689,(R (R Z5428 u90 90) u120 120),Z689,Z689⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6720 u68 68) u94 94),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u63 Z3247 63),(R Z4340 u103 103)⟩,⟨⟨Z917,(R Z5826 u103 103),Z917,Z917⟩,⟨Z2312,(R Z7057 u94 94),Z2312,Z2312⟩,Z3498,(R Z4696 u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4917 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1289,(R Z6194 u98 98),Z1289,Z1289⟩,⟨(R u22 Z2766 22),(R Z7500 u88 88),(R u22 Z2766 22),(R u22 Z2766 22)⟩,Z3860⟩,⟨⟨(R u106 Z498 106),Z5146,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R Z1494 u94 94),Z6448,(R Z1494 u94 94),(R Z1494 u94 94)⟩,Z3087,(R Z4108 u112 112)⟩,⟨⟨(R u15 Z728 15),(R Z5521 u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1893 u38 38),(R (R (R Z6801 u68 68) u88 88) u108 108),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u63 Z3265 63),(R Z4414 u90 90)⟩,⟨⟨Z1023,(R Z5964 u68 68),Z1023,Z1023⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7165 u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3582,(R Z4733 u72 72)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4966 u90 90),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1305,(R Z6238 u88 88),Z1305,Z1305⟩,⟨(R Z2883 u40 40),(R (R Z7537 u88 88) u99 99),(R Z2883 u40 40),(R Z2883 u40 40)⟩,Z3885⟩,⟨⟨(R u79 Z557 79),(R (R Z5233 u20 20) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1513,(R (R Z6520 u94 94) u110 110),Z1513,Z1513⟩,(R u127 Z3152 127),Z4168⟩,⟨⟨(R u79 Z752 79),(R Z5579 u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z2105 u42 42),(R Z6906 u94 94),(R Z2105 u42 42),(R Z2105 u42 42)⟩,Z3324,Z4492⟩,⟨⟨(R u22 Z1082 22),(R (R Z6012 u68 68) u108 108),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u113 Z2530 113),(R (R Z7210 u88 88) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3639,(R Z4766 u72 72)⟩⟩,⟨⟨⟨(R u15 Z315 15),(R Z5008 u112 112),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1393,(R Z6295 u88 88),Z1393,Z1393⟩,⟨Z2961,(R Z7641 u94 94),Z2961,Z2961⟩,(R Z4005 u72 72)⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R (R Z5291 u20 20) u103 103),(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6610 u108 108),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,Z3201,(R (R Z4222 u20 20) u103 103)⟩,⟨⟨(R u79 Z787 79),Z5658,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2192,(R (R Z6955 u88 88) u110 110),Z2192,Z2192⟩,Z3437,Z4546⟩,⟨⟨Z1130,Z6080,Z1130,Z1130⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z7246 u94 94),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,Z3703,(R Z4811 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4824 u72 72) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1168,Z6102,Z1168,Z1168⟩,⟨(R u49 Z2607 49),(R Z7278 u108 108),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3729⟩,⟨⟨Z356,(R Z5034 u103 103),Z356,Z356⟩,⟨Z1400,(R Z6332 u108 108),Z1400,Z1400⟩,⟨(R Z2986 u42 42),(R Z7683 u110 110),(R Z2986 u42 42),(R Z2986 u42 42)⟩,(R Z4028 u72 72)⟩,⟨⟨(R u15 Z622 15),(R (R Z5303 u20 20) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1629,(R Z6656 u108 108),Z1629,Z1629⟩,(R Z3225 u94 94),(R (R Z4240 u20 20) u112 112)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5704 u112 112),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z2238 u108 108),(R (R Z6982 u94 94) u98 98),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3458,(R (R Z4636 u103 103) u112 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4892 u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1207 u20 20),Z6170,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u49 Z2719 49),(R Z7409 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3827⟩,⟨⟨Z471,(R Z5099 u120 120),Z471,Z471⟩,⟨Z1440,(R Z6394 u88 88),Z1440,Z1440⟩,(R u63 Z3037 63),(R Z4068 u90 90)⟩,⟨⟨Z695,(R Z5460 u112 112),Z695,Z695⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6746 u68 68),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u127 Z3252 127),Z4364⟩,⟨⟨Z948,(R (R Z5857 u112 112) u120 120),Z948,Z948⟩,⟨(R Z2345 u110 110),(R (R Z7090 u88 88) u108 108),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3540,(R (R Z4710 u112 112) u120 120)⟩⟩,⟨⟨⟨Z88,(R Z4926 u20 20),Z88,Z88⟩,⟨Z1294,Z6210,Z1294,Z1294⟩,⟨(R (R Z2801 u86 86) u120 120),(R Z7511 u88 88),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,Z3868⟩,⟨⟨(R u15 Z518 15),(R Z5191 u120 120),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1501,Z6464,Z1501,Z1501⟩,(R u116 Z3099 116),Z4118⟩,⟨⟨(R u15 Z741 15),(R Z5536 u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1923 u103 103),(R Z6816 u68 68),(R Z1923 u103 103),(R Z1923 u103 103)⟩,(R u63 Z3270 63),Z4446⟩,⟨⟨Z1069,(R (R Z5976 u68 68) u88 88),Z1069,Z1069⟩,⟨(R Z2479 u40 40),Z7189,(R Z2479 u40 40),(R Z2479 u40 40)⟩,Z3614,(R Z4740 u72 72)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4974 u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1341,Z6248,Z1341,Z1341⟩,⟨(R u49 Z2921 49),(R (R (R Z7557 u88 88) u108 108) u110 110),(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R (R Z3981 u20 20) u72 72)⟩,⟨⟨Z581,(R (R Z5244 u20 20) u120 120),Z581,Z581⟩,⟨(R u22 Z1518 22),(R Z6548 u98 98),(R u22 Z1518 22),(R u22 Z1518 22)⟩,(R u127 Z3164 127),(R Z4180 u120 120)⟩,⟨⟨(R u15 Z759 15),(R (R Z5584 u90 90) u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u106 Z2113 106),Z6917,(R u106 Z2113 106),(R u106 Z2113 106)⟩,Z3357,Z4506⟩,⟨⟨(R u22 Z1087 22),Z6034,(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨(R u113 Z2535 113),(R Z7216 u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3647,(R (R Z4778 u20 20) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4836 u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1180 u88 88),(R Z6114 u88 88),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z7296 u94 94),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,Z3756⟩,⟨⟨Z406,Z5046,Z406,Z406⟩,⟨Z1407,(R Z6356 u88 88),Z1407,Z1407⟩,⟨(R Z2991 u42 42),(R (R (R Z7723 u94 94) u108 108) u110 110),(R Z2991 u42 42),(R Z2991 u42 42)⟩,(R (R Z4038 u72 72) u120 120)⟩,⟨⟨(R u79 Z647 79),(R (R Z5308 u20 20) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z6686 u108 108),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,(R (R Z3229 u94 94) u110 110),(R Z4248 u20 20)⟩,⟨⟨Z864,(R Z5740 u120 120),Z864,Z864⟩,⟨Z2252,(R Z7029 u108 108),Z2252,Z2252⟩,Z3464,Z4676⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4901 u72 72) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1273,(R Z6178 u88 88),Z1273,Z1273⟩,⟨(R u113 Z2733 113),(R (R Z7440 u94 94) u110 110),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3831⟩,⟨⟨(R Z483 u42 42),(R (R Z5112 u90 90) u120 120),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R Z1444 u90 90),Z6404,(R Z1444 u90 90),(R Z1444 u90 90)⟩,(R u127 Z3051 127),Z4076⟩,⟨⟨(R Z718 u94 94),(R (R Z5503 u112 112) u120 120),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1783,(R (R Z6759 u68 68) u108 108),Z1783,Z1783⟩,(R u127 Z3256 127),(R Z4400 u90 90)⟩,⟨⟨Z967,(R Z5872 u120 120),Z967,Z967⟩,⟨Z2358,(R Z7096 u94 94),Z2358,Z2358⟩,Z3560,(R Z4718 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4933 u20 20) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1298,(R Z6218 u110 110),Z1298,Z1298⟩,⟨(R u63 Z2826 63),(R (R (R Z7518 u88 88) u94 94) u110 110),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3878⟩,⟨⟨(R u79 Z543 79),(R Z5220 u20 20),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1506,(R Z6480 u110 110),Z1506,Z1506⟩,(R u116 Z3115 116),(R Z4134 u90 90)⟩,⟨⟨(R u79 Z745 79),(R Z5540 u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R Z6876 u68 68) u108 108),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,(R u63 Z3274 63),(R Z4460 u120 120)⟩,⟨⟨(R Z1074 u86 86),(R Z5984 u68 68),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u49 Z2515 49),Z7200,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3618,(R (R Z4748 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u22 Z261 22),(R Z4978 u90 90),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1366,(R Z6260 u99 99),Z1366,Z1366⟩,⟨(R u113 Z2946 113),(R Z7566 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R Z3992 u72 72)⟩,⟨⟨Z590,(R Z5262 u20 20),Z590,Z590⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6563 u98 98),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,Z3188,Z4188⟩,⟨⟨(R u15 Z763 15),Z5606,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R (R u106 (R Z2183 u98 98) 106) u108 108) u110 110),(R Z6935 u94 94),(R (R (R u106 (R Z2183 u98 98) 106) u108 108) u110 110),(R (R (R u106 (R Z2183 u98 98) 106) u108 108) u110 110)⟩,Z3397,(R Z4524 u103 103)⟩,⟨⟨(R u22 Z1091 22),Z6052,(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨(R u113 Z2540 113),Z7236,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3663,(R (R Z4783 u20 20) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4853 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u22 Z1186 22),Z6124,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨(R u116 (R u100 Z2683 100) 116),(R Z7327 u108 108),(R u116 (R u100 Z2683 100) 116),(R u116 (R u100 Z2683 100) 116)⟩,Z3761⟩,⟨⟨(R u65 Z434 65),(R Z5053 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1425,(R (R Z6362 u88 88) u98 98),Z1425,Z1425⟩,⟨Z3002,(R (R Z7761 u98 98) u108 108),Z3002,Z3002⟩,(R Z4046 u72 72)⟩,⟨⟨(R u79 Z660 79),(R Z5312 u20 20),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6712,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u63 Z3238 63),Z4318⟩,⟨⟨(R Z913 u86 86),(R Z5750 u120 120),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z2300,Z7051,Z2300,Z2300⟩,Z3493,Z4686⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4910,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1285 u90 90),Z6186,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u113 Z2744 113),(R Z7489 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3848⟩,⟨⟨(R u106 Z489 106),Z5127,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1464,Z6428,Z1464,Z1464⟩,(R u127 Z3062 127),Z4098⟩,⟨⟨(R (R Z722 u94 94) u110 110),(R Z5510 u90 90),(R (R Z722 u94 94) u110 110),(R (R Z722 u94 94) u110 110)⟩,⟨Z1871,(R (R Z6794 u68 68) u88 88),Z1871,Z1871⟩,(R u127 Z3260 127),(R (R Z4408 u90 90) u112 112)⟩,⟨⟨(R u116 Z1005 116),(R Z5958 u68 68),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7124 u94 94) u110 110),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3575,(R Z4726 u120 120)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4952 u90 90),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1302,Z6230,Z1302,Z1302⟩,⟨(R (R Z2880 u40 40) u52 52),(R (R Z7529 u88 88) u98 98),(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩,Z3882⟩,⟨⟨(R u79 Z551 79),(R (R Z5229 u20 20) u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1510,(R (R Z6500 u94 94) u99 99),Z1510,Z1510⟩,(R u63 Z3128 63),Z4142⟩,⟨⟨(R u79 Z749 79),(R (R Z5573 u90 90) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2083,Z6902,Z2083,Z2083⟩,Z3317,Z4468⟩,⟨⟨(R u22 Z1079 22),(R (R Z5996 u68 68) u99 99),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨(R u113 Z2527 113),(R (R Z7205 u88 88) u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3633,(R Z4757 u72 72)⟩⟩,⟨⟨⟨Z300,Z4991,Z300,Z300⟩,⟨Z1389,Z6286,Z1389,Z1389⟩,⟨(R u113 Z2955 113),(R Z7587 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4000 u72 72)⟩,⟨⟨(R Z612 u68 68),(R Z5266 u20 20),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6588 u99 99) u110 110),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,Z3197,(R Z4206 u20 20)⟩,⟨⟨(R u15 Z767 15),(R (R Z5647 u112 112) u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R (R u106 (R Z2188 u98 98) 106) u108 108) u110 110),(R (R Z6948 u88 88) u94 94),(R (R (R u106 (R Z2188 u98 98) 106) u108 108) u110 110),(R (R (R u106 (R Z2188 u98 98) 106) u108 108) u110 110)⟩,Z3418,(R Z4540 u112 112)⟩,⟨⟨(R u22 Z1095 22),(R Z6067 u99 99),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u49 Z2550 49),(R Z7240 u94 94),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3684,(R Z4807 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4857 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u22 Z1196 22),(R Z6150 u108 108),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨(R u116 (R u100 Z2693 100) 116),(R Z7398 u88 88),(R u116 (R u100 Z2693 100) 116),(R u116 (R u100 Z2693 100) 116)⟩,Z3765⟩,⟨⟨(R u65 Z447 65),(R Z5062 u20 20),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1430,(R Z6372 u88 88),Z1430,Z1430⟩,(R Z3013 u90 90),(R Z4056 u20 20)⟩,⟨⟨Z690,(R Z5429 u90 90),Z690,Z690⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6721 u68 68) u98 98),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u127 Z3248 127),Z4350⟩,⟨⟨Z937,(R (R Z5828 u103 103) u112 112),Z937,Z937⟩,⟨Z2318,(R Z7082 u88 88),Z2318,Z2318⟩,Z3500,(R Z4698 u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4919,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1290,(R Z6196 u98 98),Z1290,Z1290⟩,⟨(R u22 Z2768 22),(R (R Z7501 u88 88) u94 94),(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3861⟩,⟨⟨(R u106 Z500 106),Z5147,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R Z1495 u94 94),(R Z6450 u94 94),(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R Z3092 u52 52),(R Z4110 u120 120)⟩,⟨⟨(R u15 Z731 15),(R (R Z5528 u90 90) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1894 u38 38),(R (R Z6804 u68 68) u88 88),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u63 Z3266 63),(R Z4416 u90 90)⟩,⟨⟨(R u22 Z1025 22),(R Z5966 u68 68),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7173,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3589,(R (R Z4734 u20 20) u72 72)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4967 u90 90),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1306,(R Z6240 u88 88),Z1306,Z1306⟩,⟨(R (R Z2884 u40 40) u52 52),(R (R Z7541 u88 88) u108 108),(R (R Z2884 u40 40) u52 52),(R (R Z2884 u40 40) u52 52)⟩,Z3886⟩,⟨⟨Z565,(R (R Z5234 u20 20) u90 90),Z565,Z565⟩,⟨(R u22 Z1514 22),(R Z6528 u94 94),(R u22 Z1514 22),(R u22 Z1514 22)⟩,(R u127 Z3153 127),Z4172⟩,⟨⟨(R u79 Z753 79),(R Z5580 u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z2107 u42 42),(R Z6907 u98 98),(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z3328,(R Z4498 u112 112)⟩,⟨⟨(R u22 Z1083 22),(R (R Z6016 u68 68) u110 110),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u113 Z2531 113),(R (R Z7211 u88 88) u110 110),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3641,(R (R Z4769 u20 20) u72 72)⟩⟩,⟨⟨⟨(R u15 Z318 15),(R Z5009 u120 120),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1394,Z6302,Z1394,Z1394⟩,⟨Z2965,(R Z7642 u94 94),Z2965,Z2965⟩,(R Z4006 u72 72)⟩,⟨⟨(R (R Z616 u68 68) u108 108),(R (R Z5299 u20 20) u112 112),(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨Z1606,(R Z6612 u108 108),Z1606,Z1606⟩,Z3203,(R (R Z4224 u20 20) u103 103)⟩,⟨⟨(R u79 Z790 79),Z5662,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2212,(R Z6957 u88 88),Z2212,Z2212⟩,Z3451,Z4548⟩,⟨⟨Z1141,(R Z6082 u108 108),Z1141,Z1141⟩,⟨(R u116 (R u113 Z2571 113) 116),(R Z7247 u94 94),(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,Z3706,(R (R Z4813 u72 72) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4827 u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1176 u88 88),Z6104,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u49 Z2610 49),(R (R Z7283 u108 108) u110 110),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3735⟩,⟨⟨Z359,Z5042,Z359,Z359⟩,⟨Z1401,Z6344,Z1401,Z1401⟩,⟨(R Z2988 u42 42),Z7687,(R Z2988 u42 42),(R Z2988 u42 42)⟩,(R Z4032 u72 72)⟩,⟨⟨(R u15 Z634 15),(R (R Z5304 u20 20) u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1630,Z6668,Z1630,Z1630⟩,(R (R Z3226 u94 94) u110 110),(R (R Z4242 u20 20) u120 120)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5705 u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z2240 u99 99) u108 108),(R (R Z6983 u94 94) u99 99),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,Z3460,(R (R Z4638 u103 103) u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4898 u72 72) u112 112) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1235,Z6172,Z1235,Z1235⟩,⟨(R u113 Z2727 113),(R Z7412 u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3828⟩,⟨⟨Z473,(R Z5103 u90 90),Z473,Z473⟩,⟨(R Z1441 u90 90),(R Z6398 u88 88),(R Z1441 u90 90),(R Z1441 u90 90)⟩,(R u127 Z3045 127),Z4070⟩,⟨⟨Z697,(R Z5461 u120 120),Z697,Z697⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z6750 u68 68) u88 88),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,(R u127 Z3253 127),Z4366⟩,⟨⟨Z950,(R Z5860 u120 120),Z950,Z950⟩,⟨Z2347,(R (R Z7091 u88 88) u110 110),Z2347,Z2347⟩,Z3550,(R (R Z4712 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4929 u20 20) u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1295,Z6212,Z1295,Z1295⟩,⟨Z2806,(R (R (R Z7512 u88 88) u94 94) u98 98),Z2806,Z2806⟩,Z3873⟩,⟨⟨(R u15 Z519 15),(R Z5209 u20 20),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u22 Z1502 22),Z6472,(R u22 Z1502 22),(R u22 Z1502 22)⟩,(R u116 Z3106 116),(R Z4122 u20 20)⟩,⟨⟨(R u79 Z742 79),(R Z5537 u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z6827 u68 68),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,(R u63 Z3271 63),Z4448⟩,⟨⟨(R Z1070 u86 86),(R Z5978 u68 68),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u49 Z2509 49),Z7190,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3615,(R (R Z4743 u72 72) u103 103)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4975 u90 90) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1343,(R Z6250 u94 94),Z1343,Z1343⟩,⟨(R u49 Z2932 49),(R (R Z7559 u88 88) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R (R Z3982 u20 20) u72 72)⟩,⟨⟨Z585,(R Z5245 u20 20),Z585,Z585⟩,⟨Z1519,(R (R Z6552 u98 98) u108 108),Z1519,Z1519⟩,(R u127 Z3165 127),Z4182⟩,⟨⟨(R u15 Z760 15),(R (R Z5585 u90 90) u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u106 Z2119 106),(R Z6921 u94 94),(R u106 Z2119 106),(R u106 Z2119 106)⟩,Z3359,Z4508⟩,⟨⟨(R u22 Z1088 22),Z6036,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R u113 Z2536 113),(R Z7222 u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3649,(R (R (R Z4780 u20 20) u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4837 u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1181,Z6118,Z1181,Z1181⟩,⟨(R u113 Z2633 113),(R (R Z7309 u88 88) u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3758⟩,⟨⟨(R u1 Z414 1),(R Z5047 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1410,(R (R Z6358 u88 88) u94 94),Z1410,Z1410⟩,⟨Z2992,(R (R Z7725 u94 94) u108 108),Z2992,Z2992⟩,(R (R Z4040 u72 72) u120 120)⟩,⟨⟨(R u79 Z648 79),(R (R Z5309 u20 20) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1655 u94 94),(R Z6688 u108 108),(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R u63 Z3234 63),(R Z4250 u20 20)⟩,⟨⟨(R u22 Z881 22),Z5741,(R u22 Z881 22),(R u22 Z881 22)⟩,⟨Z2261,(R Z7039 u88 88),Z2261,Z2261⟩,Z3465,(R Z4680 u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4902 u72 72) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1274,(R Z6180 u88 88),Z1274,Z1274⟩,⟨(R u113 Z2738 113),(R Z7442 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3832⟩,⟨⟨(R Z484 u42 42),(R Z5113 u90 90),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R Z1446 u90 90),(R Z6408 u94 94),(R Z1446 u90 90),(R Z1446 u90 90)⟩,(R u127 Z3056 127),Z4078⟩,⟨⟨(R Z719 u110 110),(R Z5506 u120 120),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R Z1786 u36 36),(R Z6762 u68 68),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u127 Z3257 127),(R Z4402 u90 90)⟩,⟨⟨Z969,(R Z5935 u108 108),Z969,Z969⟩,⟨Z2364,Z7106,Z2364,Z2364⟩,Z3564,(R Z4720 u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4934 u20 20) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1299,(R Z6220 u110 110),Z1299,Z1299⟩,⟨(R u127 Z2847 127),(R (R Z7520 u88 88) u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3879⟩,⟨⟨(R u79 Z544 79),(R (R Z5222 u20 20) u90 90),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1507,Z6488,Z1507,Z1507⟩,(R Z3120 u108 108),(R Z4136 u90 90)⟩,⟨⟨(R u79 Z746 79),(R Z5541 u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R u102 (R Z1975 u98 98) 102) u110 110),(R (R Z6877 u68 68) u108 108),(R (R u102 (R Z1975 u98 98) 102) u110 110),(R (R u102 (R Z1975 u98 98) 102) u110 110)⟩,(R u127 Z3291 127),Z4462⟩,⟨⟨Z1075,(R (R Z5990 u68 68) u98 98),Z1075,Z1075⟩,⟨(R u49 Z2524 49),(R Z7202 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3619,(R Z4749 u72 72)⟩⟩,⟨⟨⟨(R u102 Z282 102),Z4980,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1369,Z6264,Z1369,Z1369⟩,⟨(R u113 Z2947 113),(R Z7567 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R (R Z3994 u72 72) u90 90)⟩,⟨⟨Z591,(R Z5263 u20 20),Z591,Z591⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6568 u98 98),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,Z3194,(R Z4194 u20 20)⟩,⟨⟨(R u15 Z764 15),Z5607,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R (R u106 (R Z2184 u98 98) 106) u108 108) u110 110),Z6944,(R (R (R u106 (R Z2184 u98 98) 106) u108 108) u110 110),(R (R (R u106 (R Z2184 u98 98) 106) u108 108) u110 110)⟩,Z3399,Z4530⟩,⟨⟨(R u22 Z1092 22),Z6056,(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨(R u49 Z2546 49),Z7237,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3665,(R (R Z4799 u72 72) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4854 u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1190,(R Z6130 u98 98),Z1190,Z1190⟩,⟨(R u116 (R u100 Z2687 100) 116),(R Z7332 u94 94),(R u116 (R u100 Z2687 100) 116),(R u116 (R u100 Z2687 100) 116)⟩,Z3762⟩,⟨⟨(R u65 Z437 65),(R Z5054 u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1427,(R (R Z6364 u88 88) u98 98),Z1427,Z1427⟩,⟨(R u106 Z3003 106),(R Z7848 u108 108),(R u106 Z3003 106),(R u106 Z3003 106)⟩,(R Z4048 u72 72)⟩,⟨⟨Z671,(R Z5419 u90 90),Z671,Z671⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6714 u68 68),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u63 Z3241 63),Z4322⟩,⟨⟨(R Z914 u90 90),(R Z5751 u120 120),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z2303,Z7052,Z2303,Z2303⟩,Z3495,Z4688⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4915,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1286 u90 90),Z6188,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u113 Z2745 113),(R (R Z7490 u88 88) u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3854⟩,⟨⟨(R u106 Z492 106),Z5133,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1466,(R Z6430 u108 108),Z1466,Z1466⟩,(R u127 Z3063 127),Z4100⟩,⟨⟨(R (R Z723 u94 94) u110 110),(R (R Z5518 u90 90) u120 120),(R (R Z723 u94 94) u110 110),(R (R Z723 u94 94) u110 110)⟩,⟨Z1891,(R (R (R Z6795 u68 68) u88 88) u94 94),Z1891,Z1891⟩,(R u127 Z3261 127),(R (R Z4410 u90 90) u120 120)⟩,⟨⟨(R u116 Z1011 116),(R Z5960 u68 68),(R u116 Z1011 116),(R u116 Z1011 116)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7126 u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3578,(R Z4728 u120 120)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4955,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1303,Z6232,Z1303,Z1303⟩,⟨(R Z2881 u52 52),(R (R Z7530 u88 88) u98 98),(R Z2881 u52 52),(R Z2881 u52 52)⟩,Z3883⟩,⟨⟨(R u79 Z555 79),(R (R (R Z5231 u20 20) u90 90) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u22 Z1511 22),(R (R Z6514 u94 94) u108 108),(R u22 Z1511 22),(R u22 Z1511 22)⟩,(R u63 Z3140 63),Z4144⟩,⟨⟨(R u79 Z750 79),(R Z5575 u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2096,(R Z6903 u88 88),Z2096,Z2096⟩,Z3318,Z4470⟩,⟨⟨(R u22 Z1080 22),(R Z5999 u68 68),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨(R u113 Z2528 113),(R Z7207 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3635,(R (R Z4764 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u15 Z308 15),Z5001,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1390,Z6290,Z1390,Z1390⟩,⟨(R u113 Z2956 113),(R (R Z7592 u98 98) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4002 u72 72)⟩,⟨⟨(R (R Z613 u68 68) u108 108),(R Z5267 u20 20),(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6596 u99 99),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z3199,(R Z4210 u20 20)⟩,⟨⟨(R u15 Z768 15),(R Z5650 u120 120),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2189,(R (R Z6949 u88 88) u98 98),Z2189,Z2189⟩,Z3420,(R Z4542 u120 120)⟩,⟨⟨(R u22 Z1096 22),Z6072,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u49 Z2551 49),(R (R Z7243 u94 94) u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3686,(R (R Z4809 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4879 u72 72) u103 103) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 Z1197 22),(R Z6152 u108 108),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨(R (R u116 Z2695 116) u120 120),(R Z7399 u88 88),(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩,Z3813⟩,⟨⟨(R u65 Z450 65),(R Z5067 u20 20),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1437,(R (R Z6381 u88 88) u108 108),Z1437,Z1437⟩,Z3018,Z4062⟩,⟨⟨Z691,(R Z5440 u120 120),Z691,Z691⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6734 u68 68) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u127 Z3249 127),(R Z4356 u112 112)⟩,⟨⟨(R Z938 u20 20),(R (R (R Z5832 u103 103) u112 112) u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z2342 u110 110),(R Z7083 u88 88),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3505,Z4704⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4920,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1291,(R Z6200 u99 99),Z1291,Z1291⟩,⟨(R Z2774 u38 38),(R (R Z7502 u88 88) u98 98),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3863⟩,⟨⟨(R u106 Z503 106),(R (R Z5168 u103 103) u112 112),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R Z1496 u94 94),(R Z6454 u98 98),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R Z3093 u52 52),(R Z4112 u120 120)⟩,⟨⟨(R u15 Z732 15),(R Z5530 u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1896 u38 38),(R (R Z6805 u68 68) u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u63 Z3267 63),(R Z4418 u90 90)⟩,⟨⟨(R u22 Z1026 22),(R Z5968 u68 68),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨(R Z2475 u40 40),(R Z7177 u94 94),(R Z2475 u40 40),(R Z2475 u40 40)⟩,Z3591,(R Z4736 u72 72)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4968 u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1307,Z6242,Z1307,Z1307⟩,⟨(R (R Z2885 u40 40) u52 52),(R Z7544 u88 88),(R (R Z2885 u40 40) u52 52),(R (R Z2885 u40 40) u52 52)⟩,(R Z3974 u72 72)⟩,⟨⟨Z574,(R Z5236 u20 20),Z574,Z574⟩,⟨(R u22 Z1515 22),(R Z6532 u94 94),(R u22 Z1515 22),(R u22 Z1515 22)⟩,(R u127 Z3154 127),(R Z4174 u112 112)⟩,⟨⟨(R u79 Z755 79),(R (R (R Z5581 u90 90) u112 112) u120 120),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z2108 u42 42),(R Z6908 u99 99),(R Z2108 u42 42),(R Z2108 u42 42)⟩,Z3351,(R Z4500 u112 112)⟩,⟨⟨(R u22 Z1084 22),(R Z6024 u68 68),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R u113 Z2532 113),(R Z7213 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3642,(R (R (R Z4770 u20 20) u72 72) u90 90)⟩⟩,⟨⟨⟨(R u15 Z320 15),Z5010,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1395,Z6304,Z1395,Z1395⟩,⟨Z2969,(R Z7650 u98 98),Z2969,Z2969⟩,(R Z4007 u72 72)⟩,⟨⟨(R (R Z617 u68 68) u108 108),(R (R Z5300 u20 20) u120 120),(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨Z1617,Z6623,Z1617,Z1617⟩,Z3208,(R Z4230 u20 20)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5683 u103 103) u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2214,(R Z6958 u88 88),Z2214,Z2214⟩,Z3452,Z4550⟩,⟨⟨Z1142,(R Z6083 u108 108),Z1142,Z1142⟩,⟨(R u113 Z2572 113),(R (R Z7252 u98 98) u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3716,(R (R Z4815 u72 72) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4834 u72 72) u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1177 u88 88),Z6106,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z7285 u108 108),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3739⟩,⟨⟨Z365,(R Z5043 u112 112),Z365,Z365⟩,⟨Z1404,(R Z6350 u88 88),Z1404,Z1404⟩,⟨(R Z2989 u42 42),(R (R Z7695 u94 94) u98 98),(R Z2989 u42 42),(R Z2989 u42 42)⟩,(R (R Z4034 u72 72) u112 112)⟩,⟨⟨(R u79 Z645 79),(R Z5305 u20 20),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1631,(R Z6682 u108 108),Z1631,Z1631⟩,(R (R Z3227 u94 94) u110 110),(R (R Z4244 u20 20) u120 120)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5729 u103 103) u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2248,(R (R Z6987 u94 94) u108 108),Z2248,Z2248⟩,Z3462,(R (R Z4640 u103 103) u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4899 u72 72) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1236,Z6174,Z1236,Z1236⟩,⟨(R u113 Z2731 113),(R Z7423 u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3829⟩,⟨⟨(R Z481 u42 42),(R Z5104 u90 90),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R Z1442 u90 90),(R Z6400 u88 88),(R Z1442 u90 90),(R Z1442 u90 90)⟩,(R u127 Z3049 127),Z4072⟩,⟨⟨Z702,Z5462,Z702,Z702⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z6752 u68 68),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,(R u127 Z3254 127),(R Z4374 u90 90)⟩,⟨⟨Z960,(R (R Z5869 u112 112) u120 120),Z960,Z960⟩,⟨Z2351,(R Z7093 u88 88),Z2351,Z2351⟩,Z3553,(R Z4714 u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4931 u20 20),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1296,(R Z6214 u108 108),Z1296,Z1296⟩,⟨(R u63 Z2814 63),(R (R Z7514 u88 88) u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3874⟩,⟨⟨(R u15 Z531 15),(R Z5211 u20 20),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1504,(R Z6474 u108 108),Z1504,Z1504⟩,(R u116 Z3108 116),(R Z4124 u20 20)⟩,⟨⟨(R u79 Z743 79),(R (R Z5538 u90 90) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z6828 u68 68),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,(R u63 Z3272 63),(R Z4456 u112 112)⟩,⟨⟨(R Z1071 u86 86),(R Z5980 u68 68),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u49 Z2510 49),(R Z7191 u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3616,(R Z4745 u72 72)⟩⟩,⟨⟨⟨Z244,(R (R Z4976 u90 90) u120 120),Z244,Z244⟩,⟨Z1355,(R Z6254 u98 98),Z1355,Z1355⟩,⟨(R u113 Z2940 113),(R (R Z7560 u88 88) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R (R Z3983 u20 20) u72 72)⟩,⟨⟨Z586,(R Z5246 u20 20),Z586,Z586⟩,⟨(R u22 Z1520 22),(R (R Z6556 u98 98) u110 110),(R u22 Z1520 22),(R u22 Z1520 22)⟩,(R u127 Z3166 127),Z4184⟩,⟨⟨(R u15 Z761 15),(R Z5586 u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2135,(R Z6932 u88 88),Z2135,Z2135⟩,Z3392,Z4510⟩,⟨⟨(R u22 Z1089 22),Z6044,(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨(R u113 Z2537 113),Z7226,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3651,(R (R (R Z4781 u20 20) u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4846 u72 72) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u22 Z1184 22),Z6120,(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨(R u116 (R u100 Z2681 100) 116),(R (R Z7310 u88 88) u98 98),(R u116 (R u100 Z2681 100) 116),(R u116 (R u100 Z2681 100) 116)⟩,Z3759⟩,⟨⟨(R u1 Z415 1),Z5050,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1413,(R (R Z6359 u88 88) u94 94),Z1413,Z1413⟩,⟨(R u106 Z2994 106),(R (R Z7726 u94 94) u108 108),(R u106 Z2994 106),(R u106 Z2994 106)⟩,(R Z4042 u72 72)⟩,⟨⟨(R u79 Z656 79),(R (R Z5310 u20 20) u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1656 u88 88) u94 94),(R Z6695 u110 110),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,(R u63 Z3235 63),(R Z4252 u20 20)⟩,⟨⟨(R Z888 u20 20),(R (R Z5747 u112 112) u120 120),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R Z2264 u36 36) u42 42),Z7040,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,Z3467,(R Z4682 u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4904 u20 20),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1282 u90 90),Z6182,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u113 Z2739 113),(R Z7443 u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3842⟩,⟨⟨(R Z485 u42 42),(R Z5114 u90 90),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1447,(R Z6412 u98 98),Z1447,Z1447⟩,(R u127 Z3057 127),Z4080⟩,⟨⟨(R (R Z720 u94 94) u110 110),(R Z5507 u120 120),(R (R Z720 u94 94) u110 110),(R (R Z720 u94 94) u110 110)⟩,⟨(R Z1787 u36 36),(R Z6777 u68 68),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u127 Z3258 127),(R Z4404 u90 90)⟩,⟨⟨Z998,(R Z5955 u68 68),Z998,Z998⟩,⟨(R (R Z2374 u38 38) u42 42),Z7116,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,Z3572,(R Z4722 u120 120)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),(R Z4935 u20 20),(R (R Z139 u68 68) u99 99),(R (R Z139 u68 68) u99 99)⟩,⟨Z1300,Z6226,Z1300,Z1300⟩,⟨(R u127 Z2850 127),(R (R Z7521 u88 88) u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3880⟩,⟨⟨(R u79 Z545 79),(R (R Z5224 u20 20) u90 90),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u22 Z1508 22),Z6492,(R u22 Z1508 22),(R u22 Z1508 22)⟩,Z3124,Z4138⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5562 u90 90) u103 103) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2001 u40 40),(R Z6887 u88 88),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u127 Z3294 127),Z4464⟩,⟨⟨(R u22 Z1077 22),(R (R Z5991 u68 68) u98 98),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨(R u113 Z2525 113),(R Z7203 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3620,(R Z4750 u72 72)⟩⟩,⟨⟨⟨(R u102 Z291 102),(R Z4988 u120 120),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1375,Z6272,Z1375,Z1375⟩,⟨(R u113 Z2952 113),Z7577,(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R (R Z3996 u72 72) u90 90)⟩,⟨⟨Z594,(R (R Z5264 u20 20) u112 112),Z594,Z594⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6582 u99 99) u108 108),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z3195,(R Z4196 u20 20)⟩,⟨⟨(R u15 Z765 15),(R (R Z5628 u103 103) u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),(R Z6946 u88 88),(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,Z3413,Z4532⟩,⟨⟨(R u22 Z1093 22),(R Z6062 u98 98),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R u49 Z2547 49),(R (R Z7238 u94 94) u98 98),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3680,(R Z4800 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4855 u72 72) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1191,(R Z6132 u98 98),Z1191,Z1191⟩,⟨(R u116 Z2688 116),Z7341,(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3763⟩,⟨⟨(R u65 Z440 65),(R Z5055 u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1428,(R (R Z6367 u88 88) u99 99),Z1428,Z1428⟩,(R u106 Z3005 106),Z4050⟩,⟨⟨Z688,(R Z5420 u90 90),Z688,Z688⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6717 u68 68) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u63 Z3244 63),Z4326⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R (R Z5824 u103 103) u112 112),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z2304,(R Z7054 u88 88),Z2304,Z2304⟩,Z3496,Z4692⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4916,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1287,(R Z6190 u94 94),Z1287,Z1287⟩,⟨Z2753,(R (R Z7491 u88 88) u98 98),Z2753,Z2753⟩,Z3858⟩,⟨⟨Z496,Z5137,Z496,Z496⟩,⟨Z1470,(R Z6432 u108 108),Z1470,Z1470⟩,Z3071,Z4104⟩,⟨⟨(R u15 Z727 15),(R Z5519 u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1892 u38 38),(R (R (R Z6796 u68 68) u88 88) u98 98),(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u127 Z3263 127),(R (R Z4412 u90 90) u120 120)⟩,⟨⟨(R (R Z1017 u68 68) u88 88),(R Z5962 u68 68),(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7127 u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3579,Z4730⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4963 u120 120),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1304,Z6234,Z1304,Z1304⟩,⟨(R (R Z2882 u40 40) u52 52),(R (R (R Z7534 u88 88) u99 99) u108 108),(R (R Z2882 u40 40) u52 52),(R (R Z2882 u40 40) u52 52)⟩,Z3884⟩,⟨⟨(R u79 Z556 79),(R (R (R Z5232 u20 20) u90 90) u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1512,(R (R Z6516 u94 94) u108 108),Z1512,Z1512⟩,(R u127 Z3151 127),Z4146⟩,⟨⟨(R u79 Z751 79),(R Z5576 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2104 u42 42),Z6905,(R Z2104 u42 42),(R Z2104 u42 42)⟩,Z3320,(R Z4482 u103 103)⟩,⟨⟨(R u22 Z1081 22),(R Z6008 u68 68),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R u113 Z2529 113),(R Z7209 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3637,(R (R Z4765 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u15 Z309 15),Z5006,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1392,(R Z6294 u88 88),Z1392,Z1392⟩,⟨(R u113 Z2958 113),(R Z7625 u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4004 u72 72)⟩,⟨⟨(R Z614 u108 108),(R (R (R Z5289 u20 20) u103 103) u120 120),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6600 u99 99),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z3200,(R Z4212 u20 20)⟩,⟨⟨(R u79 Z785 79),(R Z5651 u120 120),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2191,(R (R Z6954 u88 88) u108 108),Z2191,Z2191⟩,Z3434,(R Z4544 u120 120)⟩,⟨⟨Z1129,Z6079,Z1129,Z1129⟩,⟨(R u116 (R u113 Z2568 113) 116),(R (R Z7244 u94 94) u110 110),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,Z3697,(R (R Z4810 u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4890 u72 72) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u22 Z1198 22),(R Z6156 u110 110),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2700,(R (R Z7400 u88 88) u94 94),Z2700,Z2700⟩,Z3823⟩,⟨⟨(R u65 Z452 65),(R (R Z5070 u20 20) u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1438,(R (R Z6383 u88 88) u108 108),Z1438,Z1438⟩,(R u63 Z3024 63),Z4064⟩,⟨⟨Z692,(R Z5451 u120 120),Z692,Z692⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z6736 u68 68),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,(R u127 Z3250 127),(R Z4360 u120 120)⟩,⟨⟨(R Z940 u20 20),(R (R Z5833 u103 103) u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2343 u110 110),(R (R Z7084 u88 88) u94 94),(R Z2343 u110 110),(R Z2343 u110 110)⟩,Z3506,Z4706⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4923 u20 20) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1292,Z6202,Z1292,Z1292⟩,⟨(R u102 Z2787 102),(R (R Z7507 u88 88) u108 108),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3864⟩,⟨⟨(R Z506 u90 90),(R (R Z5187 u112 112) u120 120),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R Z1497 u94 94),(R Z6456 u98 98),(R Z1497 u94 94),(R Z1497 u94 94)⟩,Z3094,Z4114⟩,⟨⟨(R u15 Z734 15),(R Z5531 u90 90),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 Z1905 102),(R Z6806 u68 68),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u63 Z3268 63),(R Z4420 u90 90)⟩,⟨⟨(R u22 Z1027 22),(R Z5972 u68 68),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z2477,Z7186,Z2477,Z2477⟩,Z3595,(R (R Z4737 u72 72) u90 90)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4971 u90 90) u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1308,Z6244,Z1308,Z1308⟩,⟨Z2912,(R (R Z7552 u88 88) u108 108),Z2912,Z2912⟩,(R Z3976 u72 72)⟩,⟨⟨Z579,(R Z5241 u20 20),Z579,Z579⟩,⟨Z1516,(R (R Z6536 u98 98) u99 99),Z1516,Z1516⟩,(R u127 Z3162 127),(R Z4176 u112 112)⟩,⟨⟨(R u79 Z757 79),(R (R Z5582 u90 90) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u106 Z2110 106),(R Z6912 u108 108),(R u106 Z2110 106),(R u106 Z2110 106)⟩,Z3352,(R Z4502 u120 120)⟩,⟨⟨(R u22 Z1085 22),(R Z6026 u68 68),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R u113 Z2533 113),(R Z7214 u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3644,(R (R Z4773 u20 20) u72 72)⟩⟩,⟨⟨⟨(R u79 Z340 79),Z5011,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1397,(R Z6310 u98 98),Z1397,Z1397⟩,⟨Z2978,Z7665,Z2978,Z2978⟩,(R Z4008 u72 72)⟩,⟨⟨Z618,(R Z5301 u20 20),Z618,Z618⟩,⟨Z1627,Z6624,Z1627,Z1627⟩,Z3214,(R Z4236 u20 20)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5701,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z6971 u94 94),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,Z3454,(R Z4628 u103 103)⟩,⟨⟨Z1153,(R Z6084 u108 108),Z1153,Z1153⟩,⟨(R u113 Z2574 113),(R Z7255 u98 98),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3719,(R (R (R Z4822 u72 72) u90 90) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17683 ok17683)
