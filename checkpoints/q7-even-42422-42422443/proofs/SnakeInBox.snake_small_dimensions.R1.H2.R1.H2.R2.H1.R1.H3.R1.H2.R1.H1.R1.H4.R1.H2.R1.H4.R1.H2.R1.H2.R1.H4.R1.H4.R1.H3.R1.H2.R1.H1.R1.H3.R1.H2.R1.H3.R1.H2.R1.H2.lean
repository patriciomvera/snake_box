import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s12418 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1098993765584617520) (lf 90119) (lf 90119)) (lf 963883583311200390) (lf 3490145) (lf 91262686642184)) (node (node (lf 9731956871) (lf 8707854102468317904964) (lf 9731956871) (lf 9731956871)) (lf 1753300) (lf 837764099630121004) (lf 990868890009862156)) (node (lf 1368103) (lf 16443580645) (lf 774698307187736592) (lf 1044942872669356052)) (node (lf 62125695688721) (lf 1693419988264583272) (lf 117655261069352) (lf 1098992669294493732))) (node (node (node (lf 2483101701) (lf 9002893911361545863218) (lf 2483101701) (lf 2483101701)) (lf 7315480589) (lf 3252619) (lf 120952453464072)) (node (node (lf 14161240211) (lf 1099008065410072684) (lf 14161240211) (lf 14161240211)) (lf 6241869853) (lf 107214866432054) (lf 1062963870664851468)) (node (lf 57727649128457) (lf 66528037642313) (lf 79173159616528) (lf 1062970465587003412)) (node (lf 7852236851) (lf 3187075) (lf 94566053969964) (lf 8560090982201348735014))) (node (node (node (lf 9740205152082650513412) (lf 9003056040948131495986) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 14027440272) (lf 878287698908119056) (lf 129749620326408)) (node (lf 1286173) (lf 778319) (lf 13087244360) (lf 1044926379994693652)) (node (lf 59927477723179) (lf 8389533805) (lf 954848889352650780) (lf 1044925280483147812)) (node (lf 12550815898) (lf 3227941) (lf 981901273442500692) (lf 9002920928561263624234))) (node (node (node (lf 3020136461) (lf 134154378182716) (lf 3020136461) (lf 3020136461)) (lf 46734814781461) (lf 94568939094056) (lf 1098955282677137420)) (node (lf 6509830173) (lf 1925315) (lf 13087244408) (lf 990889780730806292)) (node (lf 95119165653132) (lf 1657386792662138928) (lf 95665833492520) (lf 114360215633956)) (node (lf 1614019) (lf 3178821) (lf 108856348934152) (lf 945863679390810160)))) (node (node (node (node (lf 1138821) (lf 1099005860212703280) (lf 1138821) (lf 1138821)) (lf 40136939708425) (lf 3195235) (lf 945847186716147720)) (node (node (lf 13892706439) (lf 1044949476047650886) (lf 13892706439) (lf 13892706439)) (lf 121510733373595) (lf 94568939651116) (lf 882782497342455820)) (node (lf 126455515504802) (lf 15906676933) (lf 783705503623921680) (lf 1098987168514752532)) (node (lf 62125695639569) (lf 8389615731) (lf 8322285608) (lf 9003056033251550101540))) (node (node (node (lf 11074117765) (lf 9002902918560800620594) (lf 11074117765) (lf 11074117765)) (lf 7315628045) (lf 3506553) (lf 97860561813512)) (node (node (lf 5838921751) (lf 9003074078436385194076) (lf 5838921751) (lf 5838921751)) (lf 53332555767837) (lf 13087211574) (lf 90163174998036)) (node (lf 102816082665643) (lf 108807456308923179341512744) (lf 954848888546983964) (lf 1099008059235991572)) (node (lf 4093943829) (lf 3211529) (lf 95665565597742) (lf 8560172046994641551398))) (node (node (node (lf 9597722763) (lf 114362363183164) (lf 9597722763) (lf 9597722763)) (lf 102157552558725185994768402) (lf 878304191582781456) (lf 1044942872669356040)) (node (lf 85837127663781805736230924) (lf 193520556818464) (lf 113262784905294) (lf 107756703318036)) (node (lf 59926672416805) (lf 110016824881924623630630956) (lf 85769960947740) (lf 7231925407792333471780)) (node (lf 8389107771) (lf 3227943) (lf 8322482288) (lf 114361155076144))) (node (node (node (lf 95117487743109) (lf 1099008059235991612) (lf 95117487743109) (lf 95117487743109)) (lf 64327672045589) (lf 107214866432040) (lf 8560027917512914272268)) (node (lf 352291) (lf 1876069) (lf 6862891436130552741904) (lf 107756703416340)) (node (lf 1433647) (lf 2007157) (lf 102261024309288) (lf 7305793448880598712356)) (node (lf 1613893) (lf 3211591) (lf 747687700647411720) (lf 1098986069003108400)))) (node (node (node (node (lf 1204359) (lf 1044932977064640562) (lf 1204359) (lf 1204359)) (lf 981897982089117834) (lf 3309929) (lf 1098969576328445960)) (node (node (lf 10035244966473436872716) (lf 1044949476316086346) (lf 10035244966473436872716) (lf 10035244966473436872716)) (lf 120960977617050) (lf 95668450803758) (lf 7453367388276404027404)) (node (lf 22542605918217) (lf 15369543845) (lf 783705508053106704) (lf 1098989367538040852)) (node (lf 3959873587) (lf 68727329366077) (lf 783720897994670124) (lf 91263492030502))) (node (node (node (lf 4764803079) (lf 945870282903142450) (lf 4764803079) (lf 4764803079)) (lf 114912858300559) (lf 3391869) (lf 990889780730806280)) (node (lf 10537361555) (lf 6241820701) (lf 981891933633462330) (lf 891802890870751252)) (node (lf 8633913991695749628042) (lf 1908966) (lf 774704905331245084) (lf 765702099828031524)) (node (lf 11437260579116744491030) (lf 3457297) (lf 981886981401952314) (lf 9003056034351061729318))) (node (node (node (lf 11476787339) (lf 1098986069003108412) (lf 11476787339) (lf 11476787339)) (lf 8929188018558074372242) (lf 107212048171024) (lf 1062958370958917640)) (node (lf 14765236364) (lf 1990885) (lf 119859854442586) (lf 127550328537108)) (node (lf 33538124849165) (lf 15906717868) (lf 954857684640038952) (lf 7748434241857140441124)) (node (lf 8389107741) (lf 3211569) (lf 1044912086343319560) (lf 108856349261872))) (node (node (node (lf 702640716170477700) (lf 8117477227315245695044) (lf 702640716170477700) (lf 702640716170477700)) (lf 16443482325) (lf 119859854393384) (lf 8560036924712169029644)) (node (lf 1466531) (lf 7047258149) (lf 79169669365776) (lf 120952453562388)) (node (lf 11745444006) (lf 16443654372) (lf 116553870278696) (lf 9002893903664964468772)) (node (lf 125358554259650) (lf 3162451) (lf 882795691481792520) (lf 990902974870536240)))) (node (node (node (node (lf 1597587) (lf 7453367409167124955186) (lf 1597587) (lf 1597587)) (lf 7315480645) (lf 3457393) (lf 4026925064)) (node (node (lf 13959831692) (lf 9003002010946742485066) (lf 13959831692) (lf 13959831692)) (lf 6510321755) (lf 95668451278894) (lf 8707745985290935238668)) (node (lf 57727112241161) (lf 1908841) (lf 79172353982480) (lf 134154378182676)) (node (lf 133052920774802) (lf 1007735) (lf 94565516771372) (lf 1044926379994775590))) (node (node (node (lf 108862792384647) (lf 9002956961756329164850) (lf 108862792384647) (lf 108862792384647)) (lf 113813011087502) (lf 3359103) (lf 108856349261832)) (node (lf 12550627475) (lf 14832844956) (lf 107214866972730) (lf 1062939679260966932)) (node (lf 26941055131661) (lf 15906726059) (lf 85768350007324) (lf 90163980402724)) (node (lf 94905178124558541550665754) (lf 3522845) (lf 116556554731592) (lf 882798990016872490))) (node (node (node (lf 1155085) (lf 1044946171204288572) (lf 1155085) (lf 1155085)) (lf 51132995625029) (lf 107212853018652) (lf 1062977062656868360)) (node (lf 86441664369572614215221262) (lf 1990887) (lf 13087211616) (lf 891810587452260372)) (node (lf 95119232770189) (lf 7449731119) (lf 94566321848360) (lf 9002812838871671652388)) (node (lf 1597507) (lf 3359035) (lf 3221389320) (lf 134148203708464))) (node (node (node (lf 3154255887) (lf 1098992671441977412) (lf 3154255887) (lf 3154255887)) (lf 12618104422856248573974) (lf 13087211560) (lf 76969840869388)) (node (lf 94569074278532) (lf 7852564549) (lf 79173159026704) (lf 891820483057057812)) (node (lf 26941189365777) (lf 8121147479) (lf 8322089000) (lf 9002902910864219226148)) (node (lf 47834058006599) (lf 3375457) (lf 1044925280483049480) (lf 127557308317744))))) (node (node (node (node (node (lf 155655) (lf 1044956066809086000) (lf 155655) (lf 155655)) (lf 1035941177349128326) (lf 3514795) (lf 91263491948552)) (node (node (lf 11745239183) (lf 9003002007648207601732) (lf 11745239183) (lf 11745239183)) (lf 1794139) (lf 927848737165393964) (lf 1044912086343614476)) (node (lf 30239724216359) (lf 15638241477) (lf 774698308261478416) (lf 1098986069003108372)) (node (lf 26941055115281) (lf 206716307161204) (lf 119854284357672) (lf 8560280132286187012132))) (node (node (node (lf 4630585349) (lf 7453376416366379712562) (lf 4630585349) (lf 4630585349)) (lf 7315628101) (lf 3375481) (lf 127550328537096)) (node (node (lf 14161436819) (lf 9003002015344788996178) (lf 14161436819) (lf 14161436819)) (lf 68725718605853) (lf 117660831105078) (lf 8560280119092047478796)) (node (lf 1400875) (lf 66528037642281) (lf 774704900767809564) (lf 1098999263142838292)) (node (lf 3422855189) (lf 3219847) (lf 94566322405420) (lf 882796790993616934))) (node (node (node (lf 9740205152083120300036) (lf 9003074055346641010738) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 1712272) (lf 107212047712272) (lf 134148203708424)) (node (lf 85837127663781805736280084) (lf 193520556818524) (lf 113262784675918) (lf 93462515236884)) (node (lf 59926403964941) (lf 68727060930605) (lf 981870487116922908) (lf 1062939679261065252)) (node (lf 12550750362) (lf 3309861) (lf 116556286525524) (lf 8707908131370195288106))) (node (node (node (lf 80999653353768227677749252) (lf 1062970465587003452) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 64327135158293) (lf 107213926793256) (lf 738667307924226060)) (node (lf 6509830161) (lf 1925283) (lf 702640709391581200) (lf 1044932977064558612)) (node (lf 129753983303844) (lf 7852679251) (lf 4832280616) (lf 1044925280483246116)) (node (lf 1630403) (lf 3195205) (lf 13958807560) (lf 990899676335603760)))) (node (node (node (node (lf 1204357) (lf 1099008059235991600) (lf 1204357) (lf 1204357)) (lf 57729259986953) (lf 3342691) (lf 990883183660941320)) (node (node (lf 13892968591) (lf 8707908146763358076998) (lf 13892968591) (lf 13892968591)) (lf 120410684874907) (lf 107213927350316) (lf 1044912086343712780)) (node (lf 1035923583015338118) (lf 15906676901) (lf 783705504831881232) (lf 990902974870536212)) (node (lf 11216124826914795126824) (lf 8389615707) (lf 8053981224) (lf 9003074047650059616292))) (node (node (node (lf 13221601413) (lf 7748542335944778924082) (lf 13221601413) (lf 13221601413)) (lf 1695823) (lf 3539321) (lf 882803388063301640)) (node (node (lf 1269787) (lf 9003074085033454960744) (lf 1269787) (lf 1269787)) (lf 8389402717) (lf 13087244342) (lf 801730896981164052)) (node (lf 129205167038635) (lf 15638249700) (lf 85768349745180) (lf 747687701318516772)) (node (lf 7852236837) (lf 3293449) (lf 95665834033198) (lf 1044949473900167206))) (node (node (node (lf 10403029131) (lf 990899676335603772) (lf 10403029131) (lf 10403029131)) (lf 102158438020455122562727954) (lf 107212047974416) (lf 1062957271447273480)) (node (lf 121506572230797) (lf 106994141370981130044981282) (lf 117660831187030) (lf 108856349163540)) (node (lf 33538393350157) (lf 15906717924) (lf 94561624227880) (lf 7305712384087305895972)) (node (lf 68723570860061) (lf 3195179) (lf 747674506507681800) (lf 1044932977064558640))) (node (node (node (lf 95118293082253) (lf 936857587298123844) (lf 95118293082253) (lf 95118293082253)) (lf 64327135043605) (lf 113262784528424) (lf 8707601870102859120652)) (node (lf 1351843) (lf 7315726437) (lf 702640714223419408) (lf 108856349261844)) (node (lf 26941189349415) (lf 8389599349) (lf 102262098051112) (lf 936856485638996004)) (node (lf 5704851525) (lf 3342663) (lf 90163174998024) (lf 1044943972181000240)))) (node (node (node (node (lf 1597575) (lf 1062947375842558002) (lf 1597575) (lf 1597575)) (lf 1053955576127045770) (lf 3178861) (lf 93462515236872)) (node (node (lf 114908697059469) (lf 1062963874825601098) (lf 114908697059469) (lf 114908697059469)) (lf 120410617757850) (lf 837765199141748782) (lf 936856484028383244)) (node (lf 57727112241189) (lf 7047274567) (lf 783705508321542160) (lf 120960238452756)) (node (lf 133603213598867) (lf 14020088513050675216444) (lf 94565516623916) (lf 882796790993518630))) (node (node (node (lf 11208351879) (lf 1098992670234017842) (lf 11208351879) (lf 11208351879)) (lf 113813078204559) (lf 3416479) (lf 1044932977064558600)) (node (lf 10537361547) (lf 8389369885) (lf 107214866743354) (lf 909817289648668692)) (node (lf 1417261) (lf 1908964) (lf 774704906136551452) (lf 765702100633337892)) (node (lf 11437512784544503578662) (lf 3326229) (lf 102262635364410) (lf 93462515286058))) (node (node (node (lf 11476885643) (lf 114362497417276) (lf 11476885643) (lf 11476885643)) (lf 8929206032956583854226) (lf 107212048302096) (lf 127557308317704)) (node (lf 270363) (lf 1876163) (lf 119859854573658) (lf 134148203610132)) (node (lf 59927477723173) (lf 15906668716) (lf 94564442800168) (lf 8117369123332002562084)) (node (lf 516155) (lf 3244337) (lf 1062926485121237000) (lf 13959135280))) (node (node (node (lf 774698310208405636) (lf 8707773037675025088580) (lf 774698310208405636) (lf 774698310208405636)) (lf 16443416773) (lf 13087014952) (lf 765688905688498188)) (node (lf 1351717) (lf 7852630117) (lf 79171279978512) (lf 127550328635412)) (node (lf 11745443982) (lf 16443654356) (lf 6443040808) (lf 936857585150640164)) (node (lf 116561454579844) (lf 3195219) (lf 891802890870751240) (lf 1062960569982206000)))) (node (node (node (node (lf 7158066364012550996100) (lf 936856486578520114) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 5033730061) (lf 3482023) (lf 107756703318024)) (node (node (lf 1204243) (lf 9003056054142271029322) (lf 1204243) (lf 1204243)) (lf 68725987057755) (lf 95668451344430) (lf 936859782563315724)) (node (lf 26940786647049) (lf 62129454243913) (lf 79172890853392) (lf 990907372917112852)) (node (lf 1089973376418857106) (lf 974959) (lf 94566053642284) (lf 1098969576328527910))) (node (node (node (lf 40133315338247) (lf 8560280139982768406578) (lf 40133315338247) (lf 40133315338247)) (lf 1712334) (lf 3383707) (lf 111055640952840)) (node (lf 14698111123) (lf 14832795804) (lf 116553870278691) (lf 1098968476816801812)) (node (lf 59926672416811) (lf 15772246187) (lf 85769423749148) (lf 882795691481890852)) (node (lf 94905178124558541550600218) (lf 3522847) (lf 119853210615880) (lf 1044928579018129450))) (node (node (node (lf 1946263563) (lf 1062960569982206012) (lf 1946263563) (lf 1946263563)) (lf 64327672045651) (lf 107212853608476) (lf 1099005860212703240)) (node (lf 1269903) (lf 1892547) (lf 13087244384) (lf 909824986230177812)) (node (lf 130303739125925) (lf 62129722695729) (lf 95662343831592) (lf 882795691481989156)) (node (lf 565315) (lf 3506491) (lf 97859890479112) (lf 891820483057057840))) (node (node (node (lf 5301739535) (lf 8117513256112264724548) (lf 5301739535) (lf 5301739535)) (lf 14430134471) (lf 13087244328) (lf 882782497342357516)) (node (lf 125355869642914) (lf 7852564517) (lf 774698304369164304) (lf 114362363183124)) (node (lf 62125695688749) (lf 8121147447) (lf 116554675683368) (lf 9002920925262728740900)) (node (lf 98531217785703672605851654) (lf 3408225) (lf 1062939679260966920) (lf 129756331606064))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1062970465587003440) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1035945575395639430) (lf 3539297) (lf 882796790993436680)) (node (node (lf 13892722831) (lf 8707908145663846449220) (lf 13892722831) (lf 13892722831)) (lf 51133398278219) (lf 94568939520044) (lf 1062926485121531916)) (node (lf 88859811084653856798556166) (lf 15638241445) (lf 774698308798349328) (lf 1044943972181000212)) (node (lf 62125695672361) (lf 206716307161192) (lf 7516979240) (lf 8707854084876131860516))) (node (node (node (lf 4630683653) (lf 7748524321546269409330) (lf 4630683653) (lf 4630683653)) (lf 6241689613) (lf 3424633) (lf 129749620228104)) (node (node (lf 5704491029) (lf 8707908158857985982556) (lf 5704491029) (lf 5704491029)) (lf 6510321749) (lf 13087014966) (lf 8707854071681992327180)) (node (lf 90068884478223274941366282) (lf 62129453998121) (lf 783712100156768284) (lf 1062977062656868372)) (node (lf 7852154917) (lf 3326211) (lf 95665028399150) (lf 1044926379994873894))) (node (node (node (lf 2885787659) (lf 891820483057057852) (lf 2885787659) (lf 2885787659)) (lf 1728595) (lf 878296495001272336) (lf 891820483057057800)) (node (lf 85837127663781805736280076) (lf 1585320401457348640) (lf 113262784806990) (lf 97859890708500)) (node (lf 33538393350181) (lf 7584194605) (lf 981870488995971100) (lf 1098968476816900132)) (node (lf 4094124077) (lf 3326245) (lf 119855089713242) (lf 97860561813552))) (node (node (node (lf 95117487743115) (lf 1062977062656868412) (lf 95117487743115) (lf 95117487743115)) (lf 64327672045637) (lf 95668450738216) (lf 738667308729532428)) (node (lf 303139) (lf 1990851) (lf 6346382602065745772560) (lf 1062947375842476052)) (node (lf 129753983303820) (lf 16443662515) (lf 6442893352) (lf 1062939679261163556)) (node (lf 1663171) (lf 3342661) (lf 127550328307720) (lf 1044942872669356080)))) (node (node (node (node (lf 1597573) (lf 882803388063383602) (lf 1597573) (lf 1597573)) (lf 57729259970569) (lf 3178857) (lf 1044926379994693640)) (node (node (lf 1187857) (lf 9003074066341757288518) (lf 1187857) (lf 1187857)) (lf 120960977617098) (lf 94568939749420) (lf 1062926485121630220)) (node (lf 126455045701766) (lf 16443547845) (lf 783705506442493968) (lf 1044946171204288532)) (node (lf 91882494582086001678942224) (lf 8389615675) (lf 8322416680) (lf 8707628905994274553894))) (node (node (node (lf 13221798021) (lf 8560199075189475590194) (lf 13221798021) (lf 13221798021)) (lf 12322920488879339913230) (lf 3187075) (lf 909824986230177800)) (node (lf 3959660571) (lf 6510321693) (lf 927848738104918074) (lf 90163980304404)) (node (lf 8633859947400709554314) (lf 15638249700) (lf 85769423487004) (lf 936839992964333604)) (node (lf 7852236821) (lf 3326217) (lf 102262098165818) (lf 8560280133385698639910))) (node (node (node (lf 11476770955) (lf 1044942872669356092) (lf 11476770955) (lf 11476770955)) (lf 102158438020456222074355730) (lf 927848735286345744) (lf 1098986069003108360)) (node (lf 10537353356) (lf 1892581) (lf 117660831383638) (lf 13959036948)) (node (lf 59927477755949) (lf 130307833233580) (lf 837764092583575592) (lf 7453286336677250744356)) (node (lf 4094009373) (lf 3326251) (lf 76969035268104) (lf 1098976173398310960))) (node (node (node (lf 95118293049477) (lf 8707755023276515573828) (lf 95118293049477) (lf 95118293049477)) (lf 16443416787) (lf 116561319460904) (lf 9002749775282748817420)) (node (lf 1368227) (lf 7852597349) (lf 774698303698042896) (lf 111055640952852)) (node (lf 91277957943850287122169870) (lf 8121131093) (lf 102262634922024) (lf 8560172045895129923620)) (node (lf 97926681115941660810297348) (lf 3359055) (lf 801730896981164040) (lf 1098987168514752560)))) (node (node (node (node (lf 1204363) (lf 1098976173398392882) (lf 1204363) (lf 1204363)) (lf 1053962173196812426) (lf 3260781) (lf 1062942977795899400)) (node (node (lf 9731948684) (lf 8560280153176907939914) (lf 9731948684) (lf 9731948684)) (lf 1810525) (lf 963877534318641198) (lf 8117450174931155845132)) (node (lf 26940786663433) (lf 7047274535) (lf 79169669480464) (lf 127557308317716)) (node (lf 102266595197074) (lf 14020088513050138345532) (lf 837764096207568940) (lf 114360349753382))) (node (node (node (lf 13355835527) (lf 8117513246216660074546) (lf 13355835527) (lf 13355835527)) (lf 936862535504150670) (lf 3506557) (lf 1098976173398310920)) (node (lf 12550643867) (lf 121510733455517) (lf 107214866939962) (lf 114360215437332)) (node (lf 26941055131685) (lf 7315742763) (lf 783712104586002460) (lf 8707628904894762926116)) (node (lf 11437512784544503578646) (lf 3391773) (lf 116555749425224) (lf 1062942977795948586))) (node (node (node (lf 13624369291) (lf 1044943972181000252) (lf 13624369291) (lf 13624369291)) (lf 8929206034056095482002) (lf 107212048367632) (lf 134154378182664)) (node (lf 270359) (lf 1876131) (lf 119859854671962) (lf 97860561813524)) (node (lf 59926403915789) (lf 7584211023) (lf 94565516541992) (lf 8560090981101837107236)) (node (lf 516151) (lf 3359031) (lf 90162369560584) (lf 127550328635440))) (node (node (node (lf 774704907278172292) (lf 1044949475913433156) (lf 774704907278172292) (lf 774704907278172292)) (lf 1098999269653364932) (lf 10939662376) (lf 765688906493804556)) (node (lf 3020234789) (lf 7315693637) (lf 79172353720336) (lf 129749620326420)) (node (lf 11745411214) (lf 134706416615636) (lf 7516782632) (lf 8560181053094384680996)) (node (lf 125357547602052) (lf 3424599) (lf 114360215437320) (lf 1098989367538040880)))) (node (node (node (node (lf 1089541) (lf 8117450195821876772914) (lf 1089541) (lf 1089541)) (lf 7315628107) (lf 3506545) (lf 108856349163528)) (node (node (lf 5570207763) (lf 9003074068540780544074) (lf 5570207763) (lf 5570207763)) (lf 6241869909) (lf 107214061633582) (lf 8117477196528920117260)) (node (lf 57727649128485) (lf 66527500754985) (lf 79173159288848) (lf 1098993765584617492)) (node (lf 4094058533) (lf 14093861976347205419070) (lf 94566322077740) (lf 801731997163995174))) (node (node (node (lf 9740061023700435124228) (lf 8707854092572713254962) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 14027440272) (lf 3506559) (lf 13959135240)) (node (lf 14698111115) (lf 794719) (lf 13087014984) (lf 91262686642196)) (node (lf 33538124898341) (lf 1941613) (lf 85770229055516) (lf 114360215535652)) (node (lf 102816351084699) (lf 3178789) (lf 8322285640) (lf 1062942977796046890))) (node (node (node (lf 24740957921293) (lf 127557308317756) (lf 24740957921293) (lf 24740957921293)) (lf 51132995624981) (lf 107212853674012) (lf 738667307118788620)) (node (lf 1261710) (lf 1892515) (lf 13087211632) (lf 114361155076116)) (node (lf 130303739125901) (lf 1657386792662171752) (lf 95663954444328) (lf 891802890870947876)) (node (lf 581699) (lf 3350935) (lf 4026695688) (lf 909834881834975280))) (node (node (node (lf 5301985295) (lf 9002956971651933814852) (lf 5301985295) (lf 5301985295)) (lf 14430126278) (lf 94568939175980) (lf 909804095509233676)) (node (lf 125355399856260) (lf 6778560549) (lf 6862963493724590800912) (lf 945863679390810132)) (node (lf 26941189333009) (lf 7986667575) (lf 116555749425192) (lf 1044949473765949476)) (node (lf 98531217821732469624815622) (lf 3440993) (lf 1098968476816801800) (lf 134154378182704))))) (node (node (node (node (node (lf 1106053) (lf 1062977062656868400) (lf 1106053) (lf 1106053)) (lf 57729259987013) (lf 3162467) (lf 909818389160312840)) (node (node (lf 11745222791) (lf 9003056050843736145988) (lf 11745222791) (lf 11745222791)) (lf 121510733439179) (lf 107213927219244) (lf 9002812825677532119052)) (node (lf 95668720124038) (lf 16443613413) (lf 774698309066784784) (lf 1062958370958917652)) (node (lf 62125695672337) (lf 206716307144808) (lf 8053850152) (lf 8707908128071660404772))) (node (node (node (lf 4630814725) (lf 8117459203021131530290) (lf 4630814725) (lf 4630814725)) (lf 7315431437) (lf 3449251) (lf 134148203610120)) (node (node (lf 10182981046450943836164) (lf 9003056064037875679324) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 68725987057749) (lf 10939662390) (lf 8707908114877520871436)) (node (lf 90068884532266470469812234) (lf 66527500509225) (lf 85766739132444) (lf 1099005860212703252)) (node (lf 7852154901) (lf 3178761) (lf 95665028595758) (lf 1062940778772791334))) (node (node (node (lf 5033271307) (lf 909834881834975292) (lf 5033271307) (lf 5033271307)) (lf 102158438020456222141603906) (lf 107212047826960) (lf 114362363183112)) (node (lf 85837127663780156267462668) (lf 1585320401457348640) (lf 113262784872526) (lf 4026925076)) (node (lf 26941055082509) (lf 8389500973) (lf 85770229252124) (lf 801730897652367396)) (node (lf 4094124061) (lf 3162407) (lf 8053981280) (lf 882803388063301680))) (node (node (node (lf 86321394720901) (lf 1099005860212703292) (lf 86321394720901) (lf 86321394720901)) (lf 51132995510293) (lf 13086670888) (lf 7231862344203410636812)) (node (lf 319523) (lf 8929278100447367282850) (lf 6420169578360718196752) (lf 1098976173398310932)) (node (lf 129753983254668) (lf 16309182643) (lf 102259413696552) (lf 1098968476816998436)) (node (lf 1728707) (lf 3162439) (lf 134148203380744) (lf 1062957271447273520)))) (node (node (node (node (lf 1138823) (lf 114361155158066) (lf 1138823) (lf 1138823)) (lf 6107553867) (lf 3211625) (lf 1062940778772611080)) (node (node (lf 26939175837705) (lf 990906280787542090) (lf 26939175837705) (lf 26939175837705)) (lf 990912328639266970) (lf 107213927448620) (lf 1098955282677465100)) (node (lf 26940786663461) (lf 16443547813) (lf 783705507516235792) (lf 1062960569982205972)) (node (lf 1466419) (lf 8255135803) (lf 8322482216) (lf 801731996492890150))) (node (node (node (lf 2617319431) (lf 9002920932959310135346) (lf 2617319431) (lf 2617319431)) (lf 114912858300615) (lf 3219847) (lf 945853783786012680)) (node (lf 6107144219) (lf 68725987057693) (lf 963877535123947578) (lf 882795691481792532)) (node (lf 8633913990596238000266) (lf 15638249700) (lf 85769960357916) (lf 8560036937906308562980)) (node (lf 7852040213) (lf 3293453) (lf 102262903472186) (lf 8707908129171172032550))) (node (node (node (lf 13624254603) (lf 1062957271447273532) (lf 13624254603) (lf 13624254603)) (lf 133605092909203) (lf 981891930814890000) (lf 114362497417224)) (node (lf 14765236378) (lf 1925349) (lf 117660831416406) (lf 115454224236564)) (node (lf 59926672416781) (lf 130307833233580) (lf 94562832187432) (lf 936846590034198564)) (node (lf 8389107757) (lf 3359023) (lf 76969840574472) (lf 107756703416368))) (node (node (node (lf 6346382602072256233604) (lf 936859786321412164) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 14832804037) (lf 117660831105064) (lf 747674507178983436)) (node (lf 1400995) (lf 7047258181) (lf 837748699420753936) (lf 13959135252)) (node (lf 96218744414351) (lf 112434676557187077582389332) (lf 113254932742184) (lf 8707745998485074772004)) (node (lf 125908377182341) (lf 3440975) (lf 90163980304392) (lf 114362765885488)))) (node (node (node (node (lf 1597579) (lf 7305793456577180106802) (lf 1597579) (lf 1597579)) (lf 6241738821) (lf 3285391) (lf 97859890708488)) (node (node (lf 13959831694) (lf 8707854105766852788298) (lf 13959831694) (lf 13959831694)) (lf 53332555817045) (lf 107214061436974) (lf 8560172032700990390284)) (node (lf 57727649128487) (lf 15503777959) (lf 837748700360425488) (lf 129756331606036)) (node (lf 133053390676130) (lf 14020088509751603462204) (lf 954857684640268332) (lf 990883183661023270))) (node (node (node (lf 13356032135) (lf 8560235103986494619698) (lf 13356032135) (lf 13356032135)) (lf 114363102445710) (lf 3539325) (lf 107756703416328)) (node (lf 14698127515) (lf 14832845012) (lf 102265521143866) (lf 1044925280483049492)) (node (lf 33538393350187) (lf 15906726091) (lf 837755297430192156) (lf 801730896981262372)) (node (lf 94905178124558541550665770) (lf 3490077) (lf 116556286296136) (lf 7231925411090868355114))) (node (node (node (lf 13624500363) (lf 990902974870536252) (lf 13624500363) (lf 13624500363)) (lf 1744981) (lf 107212048400400) (lf 1044956066809085960)) (node (lf 221207) (lf 1925351) (lf 13087146080) (lf 882803388063301652)) (node (lf 59927477723149) (lf 7584210991) (lf 94566053412904) (lf 8707664933691781955620)) (node (lf 516143) (lf 3424567) (lf 91262015406088) (lf 129749620326448))) (node (node (node (lf 1171471) (lf 1062963874422947908) (lf 1171471) (lf 1171471)) (lf 1761367) (lf 13087146024) (lf 8707628891700623392780)) (node (lf 88255274378863047984037892) (lf 7315693605) (lf 79172890591248) (lf 134148203708436)) (node (lf 26941189365801) (lf 16443539668) (lf 8053653544) (lf 8707755005684329529380)) (node (lf 1026937276495052932) (lf 3318163) (lf 990882084149297160) (lf 120960238452784)))) (node (node (node (node (lf 872488965) (lf 8560172053591711318066) (lf 872488965) (lf 872488965)) (lf 6241738765) (lf 3277173) (lf 13959036936)) (node (node (lf 12013756563) (lf 1099005866386817128) (lf 12013756563) (lf 12013756563)) (lf 8389369947) (lf 95668451377198) (lf 8707773006888699510796)) (node (lf 57727112224777) (lf 62129454227529) (lf 79172891181072) (lf 1044956066809085972)) (node (lf 4094058517) (lf 3162371) (lf 94565516967980) (lf 7231925408891845099558))) (node (node (node (lf 79791760605864921497911300) (lf 9003001997752602951730) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 14027440272) (lf 13087211555) (lf 127550328635400)) (node (lf 14698373275) (lf 778327) (lf 13087211592) (lf 91263491948564)) (node (lf 59926403964965) (lf 8389501035) (lf 8043735265026314502172) (lf 990882084149395492)) (node (lf 12550815914) (lf 3195173) (lf 8322416712) (lf 8707746001783609655338))) (node (node (node (lf 1946296333) (lf 129756331606076) (lf 1946296333) (lf 1946296333)) (lf 64327135158341) (lf 107212853706780) (lf 76969840640012)) (node (lf 2214830097) (lf 1990891) (lf 13087244400) (lf 945853783786012692)) (node (lf 130303739076749) (lf 1657386792662171696) (lf 95665565057064) (lf 909817289648865316)) (node (lf 680003) (lf 3547567) (lf 107756703088648) (lf 114362363183152))) (node (node (node (lf 9731956875) (lf 8560280149878373056580) (lf 9731956875) (lf 9731956875)) (lf 1761493) (lf 107213926875180) (lf 114358604922892)) (node (lf 1026915284114751620) (lf 15906709733) (lf 774698305577123856) (lf 990899676335603732)) (node (lf 62125695688745) (lf 1693419988264583272) (lf 116556286296104) (lf 1062963872275464228)) (node (lf 118211393151111) (lf 3473761) (lf 765703198936973320) (lf 1062964968028782640))))))
set_option maxRecDepth 524288 in
private def p12418 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x243e0cc8828921b066441741dd87760e8400e800b03be0b1c02381990012001c417821504260a0c115824904ee0814414820b03b9242e484890b10cf1e240d48866921706bc0d6876292131c9c35b81ab0de5003e16782cd045e080c00782128793039c0c683d30791005600a8072920f0604073418b82d6062a482c03f08220ca2481c3130651240616f81308753008c0ed83a9007d23fe16b834a91fb0b6408448fb85be0dc247cc33b00ae04c21d2c335074923de16b8212877f0efc07b48f5845e0f9a479c287115d23c618681f086230cdc1a541f7805a0c440fb410584160c4c018810491df0c3c07e48d986ae2362476c1d3071a0ed221cc43901ed23ae07780ed02e1093e127827c872b0e341ca48e980be037c062436186ae06041b0488f86720d2a148c0bf052101fe03f808100350a6e14d88c8841f0a64107888e8fd7038c16447e5855e0312201c7650c82046c3eb439b8fd608243f2439788060e5a1aec3fd07fe1094204838507360d72473c3210b1d225e1bc838290e31a440fe8871044e225a050c0a101b9151615582ad05321512472c2390475238e003800f00e9238605a80dc91bf0ce4096443d86ca0dd2199c18300ba198a198c331059a0cca1d8c07b01be10f41d88090860f0c1c1b848dd84861fea46dc0e1087923660c0835e91a706240c38556919b23242018392851f079c0f2828e9183022c0ba48bf816a033a2d8c0bb01b910be1c6838b0b610f6e21780c4876f0edc1ed40c3855e030a440c08b02e51fc620188c88d37036c04b46818d361f7a07dc30f01f506ee03388c0816702b40dd40b1816202cc00d41bb839606ea33ec3510fad19ee340867b042e19f23eec7f1044a087c3ee47f18fc6086c3f8443d855e2322218c1290386036c21841bb871a06ea21dc02b03e510e61e283e4886f01a4032801a88670b440cc4431825205ca217c3b9086d10b618481f0884f0c2c07d4421862e081220cc41906bd107e0418172883b031420dc8bf11911066164841788021072207c30303e1102e46483950807101c1fd43cd82321d021cfc3cd073d0fde18280fc87bf097c36443dd8baa098c2fe41fd844222020eec1dd081d04960748124820b07740fe40e781ce04120d9c1d5036506c60ea81b0836f074c0db41fb83ba07ea123c1df048d09360ef824c8493077c12440d987be03621dbc403076d00161ee8004878b0f741e243ad87ba0eb21d7c3f7075d102620d841887eb109c1fa4407886610c21dac43b07690fb621d83ec87b310ec1ec43d588760f521f8c417083d0f4e21083d287a310bc1e843a5885a0e92163c42d058d0eee21683f0873b10f41ce43b588720e72165c40905950e9620382ca873f102c16540d987760362002c3a500090b1e1cf80048187038415e82c707f610cc1da80ad018610c41c6839307f210ec1ec81a70373074c0dc41bb83a606ea13cc2bf04f108b6160822c8497077c12542c3857a0b0a07cc0eb01f1230e07188c8917b079446148af83ca22f2334c0eb0cd11a860f286a0914700ac45840fd81d603f207dc0eb01f504b6077812c83e707840f941f183c207c2108c1e504210436076810c821303b4084419581e206520ccc0f1033109560f38254820f03b4083420583c608120cbc0f1032d066e078819a826303bc098420383c6080a100c1e30401084e0f28212842b079410a425383ce094a441c1e5115d19ce1858672825f03bc097487b81d6234a1b3c0f106cd07d601581f490030b641b843d7884e0f5a3f4c0b5019907b60838109000e0b3407e41db83b607b2352c00d05a603fa34fc26310f50ee61ef83b885930af4164469d87fa10962138424858b0af407082a905891a5618888cc8cf31c8c4418261114519de3f486d304c22002339c02902be03fa1e6c3dd079909460f38250882310441d5c3f7075504be19d8057025d055e1b58392828305040ab867502761a320abc157026e19da0a0c6730cf205043424139829604e2093c0e9008a049a348c6910d3a1a5410c86a48d3b1a4434e82170d311a7610e86918d3e1a7411186908ce3048408a867091af183c31281170cb11e4e3c981190fc9220610f821b110123561b281be91a70c4401680fc81f300a407c48d184e20dca467c3e507670f741d948cd805a03fa1bbc31706ed232e05280c282db0d5c0eb818100f205b2464c2bd058d06d60ea81b487530ea41f148c7860a03fa462c02901fd230e02782109183006c05880dc879f10ec1e748bf87f6224e21983b490df020c04b410b81da042a350c04f04250dde07683768d371fec10c87ee8d271a6c43b869310dd1a6e34d821b04321a8234dc893044e1a6a349c22104321a4a45ec04f04291006201840086cf0d9c05181989177020c04a48b981ee22de01f83bf877e0ea621783a8916b047c07b469787aa10ec2114669860a03ea1f3c1e50676015c10943c78cd20f1a1d0c3a107cd19a6216840c881f0c4c0fd43a38746103a1f4c3a307d107d60f0830303e907de0f081f68ccf1a5c33383030cd122ce21683c6916307840fa40ff81d603fa34bc30506221a5a1d8c3ff06a7106c1d8435186a60b3c1a84377806e04321b9c37705a20dca09cc14f02721ef2457c0b3016e085207bc0e501ed22b605a81c08e6300cc06e415782ae05340a0867282a705040a681530e61) (ReplayFast.packedGroup 6 0x32a0f6c2af083607b20a0c13b0e6504e609c81408a0b0a5413a44438886061c23b43c987921412272c4e50b3906163218185030e13e21e1c69707850ebe0df83af03810276070809c8cb702b40e388ca890f1a741c3409d83a20abc1b5809c890b121424382e68197032c03a42c98592010a329c77504121db2306c321064e15521f0c3e10b410e563f88394821f0474087860c8c9f193c329409d919a0e6404e46538efa043c3d5464f823a045c39646478242045408d872e8c8b046c35b439786d60e5a1afc33f06be082c0214397855e236c0e883968a0b141429646438b1a060c29045058a62060c27544e587c2061428242c98242046c164433f867e0b2627286430f11010e02182c88b3b162c0c1851e87c70f8c0c2859c8c87069c0d7875489cb0cfc35b435f86be1392319c20d04161da22fec5f50ed608343be45ed806200fc48145e9804204941058031116d179e32c88850412222a2dcc7c30c2a08343df40d3816a06640e0404381e6010c2f381a30c6903262dc85e4818f031c06980c88b73068c319459d8a9e061c27843c98b3a06141e4459d89c6061c291450589ee061c2c544ff8f0e17ec106876e89cb1de435881a70e9512ee219857502ee1692219c17b030a156a210c3470b7d042e01b810a878f17a408b85f881cf0c5407383c706510b2602185fc808f0dac02382c8882f15d40c1851888230dac1c143f3868216721f2c3e50efd0fa6137843a87cb0d6c3be43e38a9e062427f43a980620ea213cc1f904f10f86469850487bb082c106886c807f104401f43d38242235a1e4c18909c90f0e1bd838487831a7416443bd8f62045432d43bb8aaa155c190854e8767013403943ad81b60252125c023041a00bc073824b007d0e8e1d1814d029619aa1d1c665029e1d920a8c02f07c20f941f188b3075a0e8c0a843af80a604b2122c17f0b3107b607087e481870724061414381d607b2022c143008904960108244808b011419a812487570a1c10a43a786f606d21d2c2db05a60caa174c03501b90b2e1d282cb05d2082c43a42cb8596191a1d2c3a5059619121d2c2e910d50d7e1af81a503461c221afc6d9035e20a219fc33f108206bc371433f834a068c39342e9841a082444442cb8ca6081c32742c7810a037215dc2bb0446086442b42bb9096087442342b780aa0a2410a429b81c60a6a062c0e101890a0e1b28198849722cc1d34249809a04b2074c0e905d60e92123c16b0791039e18a802f0232039a122c2f1116907be20b835e83bb0c24451418d84de07c2053c8cf014d05a606a82c882a30ca4483803e81ef02fc0e140e58fba19ea04ec2ab0706018e34e88c880b700dc21040478d3a0e0a021c043034a069c2ea40438bb606bc2f6403d85b2043201dc2d7021500b619d8214800700ac016801d00120c3418481ef0606001400182630002016c1ee400180120074001800104c60772000c009003a000c131886700021e2c16782210ef6084c115803b02421d1201dc781001e1de4105803103f60fac1d6824b007d0006004801d0006098c43382cf05d2047c000803b113a084c115803d01ee0ef41d081fb111a08bc450403b84c600ec01ec147101500ee023826304ba22a408f80e5013a00740ef80f7077a0f0c16383ab075e00ec021808f101500ee023803b00c6030415d400180120074001826310ce047c174815501ee0ef41e183c107420eac1d783d304c609741678151042608ac0fd8169014a00f4000806282d3023c0b4800f0fd905460a88221113105a604787fc82a3054404782210fe9054611087f506b608843fa818d02d20aec0608063008a1f040b3812c8007242412482cf05d20cfc123815100061aec388811f02aa084c07b822b077a0e840fd8709045e1c62001c2cf05d2000c3598213050608ac122428382421aa2122c6b5001e1ac4105803103f60fac1d680408007000c12d8244849b0adc05b82ba848b1c2c12282b7057608ce05b82928007047c0aa80f7077a0eec1b1821504260a0c119800307660932125c08d048508ce08f815501ee0ef41d0822b03f60f0c1d5825b0466092c01e4233845e08cc389828901b9054635c870f02a2084c1de822b074207ec383822f0e2d091e11082ca82a3047c0a84005803a002448580050492091c19fc65d0cc206ac32f4247848e0b2e39486b903561bd20a8c0f702a21bd2123c2cf05d2091c35d86b505961ac400782210d650b2e1b181df0626082c25d82210d66084c11581fb07d20b2c19f85b8848f047c0aa80f7077a0e84123871904421c44109822f045607ec3844247848e08840d586ec848f0d8c08f815501ee0ef41dd82150506091c1d9c2770501092e04786ca849317542f381ab0bb900160058009000a09240d781ad0bdd09261248433035e0d8c04e83b3034e0b3c3a7824b07e60fa4110874d042608bc115874b03f70c4c105803103f5092e1258283042a08843a643b3834e1d5a093c3350286049a124c1af035a1992002c00503bb19b40d4868e800b00143c581a910d1001600285fd00b706a43214005813a0b4416782e9059a007400481df03ba1e04110877b0426003c11587790626082c01881fb09760fac1d9800500b6029a0eec09d003a002c004800701ca055408f80f7077a0eec0d181dd0062243c102827704920a0c10a82211219)) (q (ReplayFast.packedGroup 6 0xb6c086806f095e0f6c266406f85a6003407e82db065e09fc087846d0cb611a2030c2d305b6003423d80fd065e043a02ec01900ba017c23180610312122a030c2530906123c17282d305c20b6c1d8848480bb00640608017001a01bc35282d305c20d3402e8061030e198c342834301ea11ea030c26308ed0066228845308aa0a5400c844101c2094c22688c908020d5416080610892074c062839d06f6111a062c38d08ad018600c8441086211140f381e50692113c057829501c223241fd8893052a073403080c48033094c22682c1052a0b9400c844703aa11541bd845306aa0b0c1fc83b50306034c224418383ca079c1c78233089d03960728253074a112c0f081e304820b2a072c1fd04a2094c0f181e701ca10c40c1846b08ee11ec238846908e611e4160835505360e2c0e98401073a0de413e846e830709440f28261047e060c0c284d3098a083c26b418583120d043fd418383ca132426a820f09b5039616982e1069a039424784df030a0d1414340e584a20a140f081e5051e122c0c1822b01c90a3e128828505a60b841a6818906820a1e0f081e50fe6201410b87e6850b0b4c170834d03ca079c23b847b08e2118c22183430fe61ffc142880483fb005c006807104c207f213bc3550831098e07a833284a7078c0f2823c84a302dc14741fd83c207940fe423d811608e2115c017001a01ca0f7c34103dd085637a8765035e21a2109c213035606da109c2130d7606843554213833e06b43ac421182fe142a022c0450b1505560aa8584840715d42bb85730af20efc29341fb8a4e030c2b341f38ace0f6c2bc418b85320ab4152853e800b170c002415589e606042ae4125859a23fa013c2fd004d041627283e0811f0b3c47d4027804e10e40ed40458abe060427b401f82b20922007c7cd03461b4a002c3cd0ee1000600082270f8e007c3cf8221103208a440e800f103601143db833b07ce0adc1188004808b045c1ad814f008a0f2c1e8818a803f003c11082270002206440d8125102e1f1c00f862a80770854082803a803f007c0474125845e0c5a082c02d11020842002c1750009003e11380010662207a002c1c111f100061148001000a1b8c1ec86e0800b00041108229000a0bfc13786e0800b0bac000887b000a082c36e86ab02aa047c0b58125011a07ec115823c800b000411086db0db21b74001c00f045e22c4003800911ee080a000c001000a09cc43d8002800b09bc000400384521d4c0d7883e8003000400581f280030e8414381f7044208a419e80590002084c1ec810503e223c40f980051062000c415421380020e841438221045201640fb833d04ee041418c81f111e207cc002883480030e8414381f7044208a419e8059020a084c41a827706320002109c28704420cf402c83d904a207c418680031066098c4184003859e07dc00781f30012000c1098837104a08ac10583d684a307dc415800183e223c400081f2820b07dc128827b020a09dc129882d07b30c0c0c64277881e20ea082c1050416209c1298822820b0bac1288277020a094c1ec8752820b0bac3a6810510450f664138105823e049408243d785d61d44412811f024a07ea143c22104520bfa129c28704a50bfe0f881f3059e18c4316800900060eac31741b9834a06ac0d786d4836f06dc0d181a9102906de37b819d0dcd05ae08f85e8808b05ac02241b185fe0d2a06bc19107fa0fe41eb83d9037206dc06b8123036204040b8440b85a20d2a1f5c1a70e890f6e0e483a6879b03cc2e1882103461c0a196c2ef07990b7616e82d506590f1617182d50695098617082d30695023e047831284bf0984373825f0dbd0986135826110710e9e0c8837b071a102c1ea83d9074d02f6070841c817702f405d439387b60e4a1d0c2d103e102ee05d801a869302fc1494237810a08da02ac055042904961f583a1078a1034092834512050bce1c882f3069100b602b802c862f00dc18b4015801600522e1c5c3035e069436b45eb8bd618cc3294317862e080a2f5c5f90be2081c2f945c38d5e069c3a443b785ae0b3c19740b3815a02cc1db88e88aff15fc2b8405b80b605d22e0c7e3041a18822bfc57f064215f2189c03106b60bac090831304162412085c3170215000612b80008223193c08843df85420ab42e041698c3a0f7c33b4113844a1f7a088c73d0ff2044c3ca410f821e044204cc099075a05a21e3c327064a170a087c647021e0f1a1e6c2f90f11092e08c824a8223044431186010bd5044608883cd0e55044608f81110f31187633b826304d61f82300c11f022618022cec61f0ff208343ef40358d36025c163803487370e6c311861d040e186a1cdc39b041608343ed453784fa0a020a9c63d10ba0834424413f81c214da09ec13f02a61ed409e8742827f1ecc3eb813f0e7114de1a2841888371c6c12f86fe83670dec0d943df87be1b3a0f7c1ef1191011e1bd804687830f0444b43a7874e035c0dc41fd8d2221c40fe8229044a21ca20bc1a90e31102e211841087eb0dec20843bf86820e5a01cc1ff007101061df804087df072429b4395855e0e521f6c71f0f06068c41d42798682102a11ac085046902060408038845b00c40fcc021117105a6163823a809707e411683ef07da0fd41fc816904f10126025804901b90f8e1f18416806b00d410140cb8096) (ReplayFast.packedGroup 6 0x231206bc0a70976042c041801502661a5400c814d01dd029e00a81330cd2035c041801502661a5405380f90099035e06b80a7802a04cc05380f91175035e041801502661a5407c807c810700540998426809b039c026407d829a052c34c85d3041a1a9a01fc137029a16e401f405180fa014406b820d010503be2f383dd0c96081c32840e781ae053c345820d0d11035e432820d109d006600c80e71089020e09d87ba807f04dc0a6878d0f86185401f87be80fb190409d861280a31ee409d884e809b19040a785ce807f05140bd803e802b0054121816e802b01440418175026a014404180d700fa013400a8133030e064c19885ef00de1d8c0bc820b0eb61d7401580ee8327061c09a80510106035c03e804d002a01bc099814d066217ec3c384ff041600ac3bb80ef80ea00dc07741878662035c00a81870bde1d943b1812106b615d20c3c0d7002a05342fd87870242073c2bc416f81ae00540e987608293036c067407d802a071403e4147841617b209ac01501ae0e8a00ac051002a020c09a8174828b00fc0c3824a826b05240a2813501ae1ef4028816f0dea08540d1881306ca065c0de80dc802b05240a280d70266051c34680150dea08540d182831025039e42a820d0c7103660c980d880f706ec4304057823a046c31f405181ae01ec02881330746015c09b814d01ce1cd202bc05100ad01ee028813301ae0e8c0ea8137029a1cd42fd87870492048416788a309fe01ea0eac05101ae015e1d181330eca04ec399805704921d7c16788a304321d6a0e9c14d0efd071609b814d0e6905e63b1820d0bdd00fe01783150242008c177803e80a304cc0a281350292051c02880d70f7a1a34073c3b7049101460a48135028a04cc02880d70f7a2194201864104920b3c451884f041a01ee219857480a3051c0a48145026601ec34688df00a2014c06e403f81ce0ca40bc803e81af04cc1a8400f81ae06bc00741bb835e1bba0dcc1a903561b4a0dbc08301b901ce05480730d590546090831502a103d607a8740834b06940db871d04ca1bf20dbc25904b61c0a0d2c41b0e4506460c883f30b3106461a28420830b056407c40e986c603a20c1c2d906e905de19083250a5d02461ff8353012105b6184834e82830814165409181c60242093c6d30d8a0694354405780ae0cec09641038116016a039c0730ecd02b615a80ac81ff0aac0f740bb839e055a006c00d017503be00681ba81630034058407f801a01fa072c00d086d006e006801a81b3003417340d787d61cda069c0e10729031e07081ec818b0bf419640af84e623c2053c13307c501e615883de80df03c407781bf00f202bc03780c508c2040c07880ed0902029c0c8879c818b0b541718079069a0312057c0c705aa0b8c03c834d015d031e16a82e300f20d3403780eb01de11d42448177027902be03780eb01de02ba062c06f01d603bc253847d015f05ec09e40ad816e033a053c0a70392073c24040a7891a071425b406f91d601ba03ec1410ec901ee09a81470ce901be248849900de124c24d819108ca01ec078832305ba204203dc06f0926072424f407981d603bc1e2816280e7069c3a3406f81e203bc0df40618276091a02ec5bd0a720a8c2dd404b804a029c0ed4019803218dc105884c80330824103863e802f0be40ed400d83ce00340f1853680270aec42d884f042e218a006c00d09c20b94169837104fe133c1bc81e103ce136c260801300f20e12009c32109bd003613f800d002613341be84a8802709fc1bc837b09450036006827f002e0b9416983710026104421484010031004e006827f002e133425f801306b201f40254013801a09fc00b84bf05ca0b4c1b8801907fe10241a9843f00c20af40ec84c700ba115400980e309ba0f3c0eb8357030205b41b088d9076a23b40488127066a0c7c18d8389073d01760f181e500ba08d2030c00d04fe005c17282d306e20fe400cc1e103ce01ca00bc1d709b2132c03084bd06d60afc00b801908460dfc19084d6802f005c26b401983ca079c1da88ed07160062006c2e505a60dc40f081e704fe01bc1b5800d092a125c44b807988521004039c505058501be006849c80c30dec252401388aa131c03c801280bb078c0f2823b0486021411c401989a20d24259401786aa0d5c2618253092d004e129849c801b0034041817500260b6c086400d81ca0174030807b00320a540f281e7015a0034218823308f6005c1ed8468802f136425a842f1186072406b400d85a60034129801705c208fc1a7807300dd02b600982db021a0b4c00680fd074a043a054c1b9036d01ee00c845b08b2062422f845908b60b94169845d074a0dc4191836b1011018603080e480df07840f2869280c3006414a82d3001a018407f847f05ca0b4c25581cf06e212a4233836b01ea1d9a030c431094a230c1fd840709561284254838d0392055a02ec05d01c9017e02f80c680bb0174218801904a6018403d84c9095a01bc1ed84c680c301742188019052a0184037c0df052a01bc25484ab09420dac1c681cb00be0e4a037c0ad09410186129806f086207940f38061015602bc0568293096101be15e82c109850186218801305b601bc202842b015203140868060818b072c1d388db09b102a625c83f5096901be0ea843101be004c16d83b901b202a408680610026))) (q (q (ReplayFast.packedGroup 6 0x5cc097805d00c208aa0dbc331003a026413f81b7038b1a6c02882ca836f0cc4049807d06a2007c1bb805b021e04f40af818703c602fc15c413d80e6023c12483af027a07120bbc099003a0cc4028807d036e0b2c0418193021e15cc2ad85270aea03840f3416f8776076c30681ee827f156c29385750ae604fc2a740c382ee05bc19283270b9216cc06185c682df05bc0fe80c3013a15b20ecc8650e4a06b4455415f81b6076205cc191017104c611d815f11820a44098412f852204bc146401d90f60074139807a803b09cc04c887b1146024c168801c827f0d5c09f405381ba075c0294089810a08dc0448238820f07943a781070ec108f63c28721034620f20d3c851101a069c374421b805203f2103c1191011012e43b804b0e2d04de0968137040e086431d812110b10806100884c8417096409081170c15081e103864d0242221a103c2070242207c0d0884c840f18ac0d086368403221c0d0881e83ab067436241cb8d8e075439c41c58a9a15642a583db0aad06ee2e681190cdd018603083ec836318fc08a87a482bf057c2a28547053e150a0c5c11d02421752017c115005d057e156815e80a7014c0e2402f86b600ba04fc199013e065a0c3c1d70329057e159825482b7046435e403386ee08f401941258bb21b4410586ca81a710b400b400b801600f40cc40c5840e03143b882ed0ed9021e2da83230b6d01461638050802f06c40698017010e0b2c092803481a7021c069815f0126061c0c5801c81a70264043408b837615842c6818109f1021e0d880d280b7016c043808b0401034e12180d302be062c03d40d381a6005c121815301a2234413040d3802e090c2ce815b039601140a9833d01a6086c130c20f035a097637d8715041a178a069c0d3037607240e8817509d1096e2e0880284b3195c08a87ac8397220412081710595034e09581cb0fd6034c190835c82b7056c00b82430bfa054c0d5818b041d005e0d8801684ab0a842e241b1876e06c2129c09311c907960f281a9033a1b720fdc57903f615ca128c2c9001d070e0e181c6849f065c1278194848b1e543fc81190c3d05d60c4825082bb045c090861080c3048408e85f6802f0cf400b812500c2057c0ae806b083e042408780b98af215dc2b983970a4d018604c8016803b07ac0394017848604940c3818b02a2057c185806101fa0c440cb8007003a02e4122810d109221840ba80170ddd08ce122823282a3090c03d409181220b0a00bc1a7002e0be43ce881102a218a2030c15b061606fc030819884a314d40be852c849706240be85a6848f2204016823c83e7067c0ea87368317061c1834079831607cc03c417191020c5c0b84245848a1b740d68832848b067c0d0871882271fdc089867e846b036c0664233901e1bbc0d3886084571cfc401811f0c41086e46a8306838f071c1f7853c838f07440e385ae842f163c0e8852e820f067c35a40338216041c019823883c7078c13a40278df6009c35a420f913e21e410686548397072c2714089856e0222103c0c505f60bc44434205802204320fec8e70b1901e60c5807883e70a741588542839713e40e584ee83c70d9c039407b80f6078c3c081ad0d69009631d820d10b1008e01280230bb9022611880dc8073022401c41ef864a16820f6c575068615e20f5c1d70331079e1ab8418813f027c0e1419b83ae066a053c2b9014e09d20f2c80f03461bba0f1c1ab082d01ee03d876080f301e42a04073842601ca0f0c2cd1001049e09386a8834b0d6c2c0404d8ac607cc2bb404380860694134804c83b7153c2cd83230b3105e60f5817883b30a0c0ebc09f01b907560d481a30f89074e366873d03521f4a093c1ad0e89039e0738738801f003c09341c5837a24040cd41c1851609d20c9c0090b2209142a7417782ee1524193852c808b064c02241bb837605fc0c48512837714840be85aa81a714b42c6858501a615aa0c9c19302fe062428841938b5205f428f418785be102a0c1c1830352067437141839022068c379417b8da21d040d187ca827f002409f40b3856602ca01fc159007d02ce0e580b281731f7c3f7821b0cfd018605c806082f31b2439d81a30f8d05d6430884904d61bba06bc0d700af015c2f781210ec5036611187f6809b0974026887c80c301bc06c81c2805f00bc18a806082df15942c4858707b615a2095c58903a214aa06cc12b01b2070200ac00d00360ae400a413180a604c2021c67900861a7c0d240d38396034a00fc5eb003e06a400c414f86da121c162414d841617d202ac00d00a9052e15682a50a51051e36681a70f9105161668182827b002409e413b861a22c209cc84f0c82083443241378f4e190408c8864826b1f5430c820d0f9d04b63ea861902321e4206bc7390faa186408f80d681df1ce43ea811f0c31039e36381af0fb1035e39c87d50c321f441788021028d01762a2805c814f028412a4075809201d2041c731020d01f604980dc80a30ba4100404d84ce0692021c1a504d619e201fc0290765007e00f87010bca0824382401f803e083410385e0803f177c10586f8800b0014021820d067d00560508274801304cc00a8083014e007c18288c7118a002409c83b70259007e05384bb010600540998695007e014400f804c807f035c05384bb010600540998695007e01f400fc01f059e) (ReplayFast.packedGroup 6 0xc3748021011a014c37a85dd0046005432f806900ca056436386c3062600bc10c86eb0d7e1bb43778019045e22f404985b0802b014c37a8003044e1ba2001c02100061bcc181887b11460052001c0530dea02140108133011a1bbc00186eb10f61ab40b585dc80431b1c02986f50bba1bbc01086ad00621ba411182270de2197c01480cb00f900c62ee805d00430234377802100a61bd417b80610dd600c418980510de6082437481f507b2197c11486f080c3014c37a80610dd2000c042c6ed0442087432f83e90de1018602986f504320184376405d90f61ab2029c05d03ba21ec02981610612223a029c05d03ba197c18481f104de1bc410f80530dd9020e12186ee81030bdc1788806807310541f8841305da0d8c01c831d06dd01fe121823280f321ec024407584e210f2038c075043201e403887010352213203cc3e900e201d41108219043a21fc351843b04e61c7c0d788a680e301d410c821d00e221fc43d878280e301d410c80790eda1c0403a8219109a06b40cf888700e2207a03cc075044208641f48667031901d602a889080e309c4187843c802b059c00a816080df1df40a68772802b0d4419c8015069501ae057801680cf14642d2817d0ae90186117823a80bb005c1a840578e3201560028242806b047c01a4053866e05b2028c009023607e2025c301065500060008072806b00c401a400190f60004024c017084d0006000802907ee210402480051086000431a802904360b3c3e6812106b6088c10c883f105e013c47988af00e2097c15a857c8003210c0008686809321ec410404382ba0ef2020c0e70372049a01dc2d1059a08140cc403983be03a201bc531000a14cc1a083c906a2237201ac021008100ce3e58617023e1cda012c3d3004900760d88121022e180a00ac309002d003604486c8800b0cc400e8015000a00340a28034801b026400a800d00d603e403d401d800a0dcc006809900d603e400a800508760b2c033806f000a025c437801d00fe064c0b480a300e5005600a8099001a024c470800d013201ac07c8093030e01ca013c399070100762cb801d0ae1006e368815b0bb100360068015800a0dca006c0150132006c0ac800d00fa086c00fc2d1013e08ca00dc099001a01f403d400d8d36005406d802700360eb40ac8069000a07dc0758331050208ec440821b0286093416782d1007201540f580e5001a028403c8043003e080444a8219114900b640481a10f95009e00280d28037036c00d81d7002a009c07888bb01ca21bc0028281047607fc4408129049d009e06d801b03ae03c400a8005075a1a6c072823b050200e447e81988037001414083ad00b200b40558331049a009c021827b04a2084c1af801a805b036c002843b0129009e198833f003f15fc1e38086802b026400a802900e90056198801f0d3621bc0418015000a043c2ab85510a46152c1b6837b070610a420082c50aa5005600f869b10de026403a802b0662020c08780090b3a025c04280090029007e04c80f9003e026403e8049000a238c198823b02de00b4013810e805b155c2a88523029e154a00fc09900fa012402c800511c601d401583310476007c013c377006600ec1458536803f0a0400480ab021e230409f839b04f6007c0b4815f02f1007e2bd85290296073405e401d801216dc2da832301e9006e2b98579018e149a00cc0ed006e006a00ac1ed0a4e15d42b7857301c209da002c005013201ac07c801d01320014035806704fe030412b833100de005404b869b00fe033c028809b04e20b2c1a880c50322012a00ac005015a01bc04c806b00ce09fc049823b00fa2384058818706a20054123808104a6042416b8882802b0cc41bb805b021e04f2009c659022e183a002c27f01320174099801d04ae023400b80050662004c04b886f0d3602140418051002a00640ac83e7022215d4013868103520f9200cc08d04ae007402e8017000a0cc4009827f0d3601440e180158fa618f400f812110b9004e19880050132017400e80930476005400c81590026071c10181e1086204240874019802a026402e8093000a007400b827f00d2058c47780dd01fa071c05f82d1014d005604c805d01260cc4002801502b2037400c81cb00ae080a00ac09900ba08ec0498331000a007400b806500de01a40b1888111de037407e8143002a0b440088081033208bc0df813703f5007e424863d10be214c17a83a8803306f40c3400584fe007419881c5003a017404c806500d2024c11d800502b2007c00c4025900e196408a87ae803f08ec44088ef0662005c03780fd02860b4406e801503d606fc040822f018607641008219113606b438640198662005c0468135003204e41bb822f00c2086401240058132017411d8093003a005c13f816301ba0014009815f04da09c41b4801702c60cc4047802d06ee007a016c331021e04c4095825b05860ff4212823d042e0fb444b81a4802703740168033002500b601682890381004e46080530425001600e809900ba005c0b1823b01260cc413f8019020623d4029800504e2004a044c6d1041a1762030c84d0c6e1e8c01787b880bb026407c8331003a026413f81b700ba21bc34d808302ee043c0f6854e80bb0cc405c810f06ee01f4049805d02be07ac0f182df011208ea02ec10f00e609c413681e10212)) (q (ReplayFast.packedGroup 6 0x2c004400f80720cc4039800f0022004c01d890a8013002411d400380aa000a007c027003d000e001806e801b016c00f40099182007a001c0390012000c00a4009805200fc004811b023a0032004c029007e0024079800f0066047c0184003801203cc01680a9000600fc00c835b0012060a007c00901e6003c01f817a8007067400140198012204c0d486e4801b0324004c009005600e40798034801303cc0048039003600fc0068013004a0ddc0d480190041003600d803f001200bc011800d0a9d00be01c801b06ca007c0138196805303cc01780410236012200dc03d007203cc0178041004a00a400d8214801b04d40d4800c807b03cc01f805500f5007e00f8004804f04a4013816480130024002403b808e005201ac1670075009e0b1802b000a05640134025804a03ba00ec20f04ba06b40a94001803a0004014820d0091009e00f8881002e0cc40b8804b0595007e0228331004e008c00f805f006a005402e818100b20744014835b072d00d6011805f003e0cc4013817f02fa004c027810b0286074406b4027804e00d41258050806b01140138023003e017c1b58035009a015c029832301c20abc1bd8042806b008c02f801f008a009c04e8174804f008c01a855d002a007c292805f11b607441cb82af08020d6c1b58429086a009c0ab4011832a065c008803c804b01240908028800b0014012405f800a022a02ec00502a90116002804480b300142714057800a139a029c0050a110146002850c809f0014275404d800a143a025c005047d012602a863c8007068c0014037800a005c012c243004900a602a885c802f00140118017005213c40c0855b0862013200bc0230052005c0c48431009100a600480370aea005c02588810aea0cc4009803902ca058c120802911de002c119404b8b7e146400480370aea005c21885ad0246007c059853a8093145428d851707b61472023c321064a00d200dc35b002900060d3801b000206b436b404380c60e0201fc1e1009500ee00282430046009201cc005048600e4012806b004500e603c807a802b163400a857d007214b42c2803b0b060a5c00284f501c600d446483fb080e007c01b838b017500ee00284f5007214b42c280150afa02dc2c682a7019a016400f8023012201dc06e40398b1a161400a857d014a0744154800509ea037c46483fb1126017a00ac0350b1a0dac00284f50b0a038c13f83c10b01002e00a8007001500de2cf80050a06168c2d080e3008e164a00fc005003e03443f48235030e234403f401f800a01b4121801f117e05240c3810711de08ca00fc005048601b4468807b01fa00fc00f40358b0e163c01a8557039e00d42ab8347004619f201ac0390b16163c00284f701c600dc01a855e8073001402280378b16163c218856d071a072400284f701c60aac13c403586ae03fa018c1a30bb1009601a80310ffa09cc0e98271004a044a018c36900621b3201ac6cd00621b3401b803503a500de18681f70e7a068c21e87c8806b1b3401a8031061e01d401b40358d9a051c3fe803504e200de01b80258ce6009201ac7fd061e10f401a4037806e0c3c3e9803904e6044a01cc43d033e1f2201bc30f00ea00d63e4819f0fa500c63fe81ad0fa500ae002887b005604ec0a8402f835206ac02b4023804600242ac802300120014276855301c60414023854a8047001400480230312140408283230a0e0dac0178037070e10a4211840107aa13ec004837b07b613f445680b5031e06d406a80cf052a2322017c009004606240028507020a0274280402380121554004802f0b42168c01188ad006e002404e859e804700242d08593031e0cc40b780130202008a017c0090b4216542d183db0b2500660c58018805b072c0f981d50d5100963fd80d90fbd008e1e181b28043049435486cb0da217640408034803b006c00081ad0dae176c10686e28037067c0d08056803319142f2401780ce06241084013802e006c0128019021e089c03c8012802f009400d8019021e00740218121022a07a4010801701f5007600c8121022a1b040d6801c8043089c3d7401b804a00640878021003600b408b80230b9609ac01488ef008500b600d80250042006408785d1005223bc021826b0bc9009600c810f004a048408a887b0f51009600c810f004a045c43d8604804b043c43d86488043006400d801d00421794011c019022e175a010c01b003200240878021022e172c3398029030a086c01288ef0bfe0b3c1ad82190446010c19a82f30c0e082c1c88039009e0eac30440218036006408785d1005223bc0d680428037006408786710242045433980290f4a1ebc07e88ef030a0b3c168804303421e843d580710d4200844574019821e006400d86830ce60614014821b100e04b447782cf05a200b403886a1115e0914010c23101ee066a00dc019021e21ec00d8049100d006e011810f10f6089c3c94019803600bc0108018805f008c087887b0f260464187821b037604b40cf878f044a01d43cb4023821e008c31380fb10f600bc00b8624805f188c08780230c4e23bc01481bb10f6089c30d4023803600860d6812c8033189c103879a802b00ec07e400381061b1c2ee8021002a014c0b180030dd21ab437a82f50266023408d86ef0032082411640198dd6086447a86ec802b005419886f2802b) (ReplayFast.packedGroup 1 0x1401183310002001400b81e106e6000c43d88ef04fe001c08680090281000e0008373000a005c198827f001a000a000c037001e21ec1988001003a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12418 : (runProg 6 (evenMask 217) (s12418,get4 s12418 0) p12418).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h40 h76 h88 h90 h94 h96 h100 h102 h108 h120
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u96 (R u79 (R u76 Z790 76) 79) 96)
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u92 := (R u96 (R (R (R (R Z1653 u80 80) u88 88) u94 94) u95 95) 96)
  have u128 := (R u96 (R (R (R (R Z1656 u80 80) u88 88) u94 94) u95 95) 96)
  have u124 := (R u128 (R u108 (R u92 Z3116 92) 108) 128)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u112 := (R u128 (R u127 (R u96 Z3300 96) 127) 128)
  have u75 := (R u108 (R u92 (R u76 Z601 76) 92) 108)
  have u74 := (R u108 (R u92 (R u76 Z607 76) 92) 108)
  have u68 := (R u108 (R u92 (R u76 Z611 76) 92) 108)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u96 (R u92 (R u76 Z1426 76) 92) 96)
  have u84 := (R u96 (R u92 (R u76 Z1437 76) 92) 96)
  have good : Claims4 f s12418 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z7556 u88 88),(R u1 Z8 1),(R u1 Z8 1)⟩,(R Z1813 u100 100),Z3762,(R (R Z6765 u68 68) u88 88)⟩,⟨⟨(R u79 Z331 79),Z7764,(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R (R u108 (R Z2289 u100 100) 108) u112 112) u124 124),Z4266,(R Z6955 u88 88)⟩,⟨Z917,(R u113 Z2569 113),(R Z4795 u112 112),(R Z7134 u74 74)⟩,⟨Z1192,(R (R Z3093 u28 28) u64 64),(R (R Z5300 u84 84) u120 120),(R Z7277 u40 40)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z7596,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u38 Z1934 38),Z3854,(R (R Z6802 u68 68) u88 88)⟩,⟨⟨(R u65 Z450 65),(R Z7832 u40 40),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u38 Z2357 38),(R Z4424 u91 91),(R Z7020 u40 40)⟩,⟨Z989,Z2664,(R (R Z4902 u120 120) u126 126),(R Z7168 u74 74)⟩,⟨(R u26 Z1295 26),Z3318,(R (R Z5415 u120 120) u124 124),Z7329⟩⟩,⟨⟨⟨(R Z165 u12 12),Z7631,(R Z165 u12 12),(R Z165 u12 12)⟩,(R (R (R Z2081 u100 100) u112 112) u120 120),Z3980,(R (R Z6837 u68 68) u94 94)⟩,⟨Z671,(R u63 (R u15 Z2421 15) 63),(R (R Z4588 u100 100) u126 126),(R Z7065 u74 74)⟩,⟨Z1085,(R u38 Z2767 38),(R Z5174 u112 112),(R Z7212 u88 88)⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),Z3491,(R Z5843 u112 112),Z7467⟩⟩,⟨⟨⟨(R u38 Z267 38),(R (R Z7717 u40 40) u94 94),(R u38 Z267 38),(R u38 Z267 38)⟩,Z2145,(R Z4190 u84 84),(R Z6900 u74 74)⟩,⟨(R u15 Z762 15),(R u113 Z2535 113),(R (R Z4732 u124 124) u126 126),(R Z7103 u74 74)⟩,⟨(R (R Z1123 u88 88) u94 94),(R (R Z2884 u40 40) u64 64),(R (R Z5221 u84 84) u126 126),(R (R Z7241 u40 40) u94 94)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z3632,(R (R Z6739 u68 68) u74 74),(R Z7525 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z7565 u88 88),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1822,Z3767,(R Z6773 u68 68)⟩,⟨⟨(R u79 Z344 79),(R Z7779 u40 40),(R u79 Z344 79),(R u79 Z344 79)⟩,Z2330,(R Z4302 u120 120),(R Z6982 u94 94)⟩,⟨(R (R Z965 u84 84) u91 91),(R u113 Z2573 113),(R Z4800 u91 91),(R Z7144 u74 74)⟩,⟨Z1201,(R u63 Z3125 63),(R (R (R Z5309 u84 84) u112 112) u126 126),Z7291⟩⟩,⟨⟨⟨(R u65 Z67 65),Z7604,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u38 Z1944 38),Z3863,(R (R Z6807 u68 68) u94 94)⟩,⟨⟨(R u15 Z531 15),Z7851,(R u15 Z531 15),(R u15 Z531 15)⟩,Z2361,(R (R Z4464 u91 91) u124 124),(R (R Z7039 u74 74) u88 88)⟩,⟨Z1051,Z2670,(R Z5066 u84 84),(R Z7172 u74 74)⟩,⟨(R u26 Z1305 26),Z3352,(R (R Z5506 u120 120) u124 124),Z7359⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z7690 u40 40) u94 94),(R u65 Z221 65),(R u65 Z221 65)⟩,Z2105,Z4004,(R Z6845 u68 68)⟩,⟨Z697,(R (R (R Z2479 u40 40) u44 44) u64 64),(R Z4648 u126 126),(R (R Z7085 u74 74) u88 88)⟩,⟨Z1089,Z2775,(R (R Z5190 u120 120) u124 124),Z7217⟩,⟨(R u26 Z1507 26),Z3501,(R (R (R Z5872 u120 120) u124 124) u126 126),(R (R Z7494 u40 40) u88 88)⟩⟩,⟨⟨⟨Z285,(R Z7732 u94 94),Z285,Z285⟩,Z2155,(R Z4208 u84 84),Z6914⟩,⟨(R u49 (R u1 Z830 1) 49),Z2541,Z4756,(R (R Z7118 u74 74) u94 94)⟩,⟨Z1129,Z2965,(R (R Z5254 u84 84) u112 112),Z7248⟩,⟨Z1712,Z3644,(R Z6748 u68 68),(R Z7530 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z7585 u94 94),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1919 u102 102),Z3799,(R Z6778 u68 68)⟩,⟨⟨(R Z377 u40 40),(R Z7800 u40 40),(R Z377 u40 40),(R Z377 u40 40)⟩,(R (R Z2344 u111 111) u125 125),(R Z4318 u91 91),Z6993⟩,⟨Z973,(R u113 Z2577 113),(R Z4811 u124 124),(R Z7151 u74 74)⟩,⟨(R u26 Z1236 26),Z3195,(R Z5317 u100 100),(R (R Z7309 u88 88) u94 94)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z7612 u40 40),(R u1 Z92 1),(R u1 Z92 1)⟩,Z2007,Z3874,(R Z6814 u68 68)⟩,⟨(R u79 Z645 79),(R u38 Z2366 38),Z4496,(R Z7044 u74 74)⟩,⟨Z1075,(R (R (R (R Z2698 u84 84) u100 100) u120 120) u124 124),(R Z5085 u120 120),(R Z7188 u88 88)⟩,⟨(R Z1362 u28 28),Z3395,(R Z5700 u124 124),Z7396⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z7696 u94 94),(R u65 Z232 65),(R u65 Z232 65)⟩,Z2133,(R Z4036 u112 112),(R Z6854 u68 68)⟩,⟨(R (R (R Z723 u74 74) u80 80) u94 94),(R u113 Z2527 113),(R Z4696 u112 112),(R (R Z7092 u74 74) u88 88)⟩,⟨Z1093,(R (R (R Z2803 u102 102) u120 120) u126 126),(R Z5201 u84 84),Z7221⟩,⟨(R u26 Z1519 26),Z3546,(R Z6728 u68 68),(R (R Z7513 u88 88) u94 94)⟩⟩,⟨⟨⟨(R Z295 u102 102),Z7744,(R Z295 u102 102),(R Z295 u102 102)⟩,(R u108 Z2174 108),(R Z4236 u84 84),Z6929⟩,⟨(R u113 (R u65 Z857 65) 113),(R u49 Z2545 49),(R (R Z4774 u84 84) u100 100),(R (R Z7124 u74 74) u94 94)⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R (R Z3013 u90 90) u124 124) u126 126),(R (R Z5270 u84 84) u100 100),Z7256⟩,⟨(R (R Z1759 u100 100) u102 102),Z3697,(R Z6754 u68 68),(R Z7542 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z7589,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u38 Z1930 38),Z3829,(R (R (R Z6795 u68 68) u88 88) u94 94)⟩,⟨⟨(R (R (R Z405 u68 68) u80 80) u88 88),Z7814,(R (R (R Z405 u68 68) u80 80) u88 88),(R (R (R Z405 u68 68) u80 80) u88 88)⟩,(R u38 Z2350 38),(R Z4358 u120 120),Z6999⟩,⟨Z980,Z2647,(R (R Z4865 u100 100) u120 120),(R (R Z7157 u40 40) u74 74)⟩,⟨(R (R Z1285 u90 90) u91 91),(R u63 Z3237 63),(R (R Z5379 u100 100) u120 120),(R Z7317 u88 88)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z7622,(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,(R (R Z2029 u111 111) u119 119),Z3880,(R (R Z6830 u68 68) u94 94)⟩,⟨(R u79 Z656 79),(R (R (R Z2398 u102 102) u112 112) u126 126),(R Z4512 u126 126),(R Z7051 u74 74)⟩,⟨Z1079,(R u113 Z2733 113),(R (R Z5153 u100 100) u112 112),(R (R Z7204 u88 88) u94 94)⟩,⟨Z1470,Z3458,(R (R Z5773 u100 100) u126 126),(R Z7434 u94 94)⟩⟩,⟨⟨⟨Z247,(R Z7709 u94 94),Z247,Z247⟩,Z2141,(R Z4124 u84 84),(R Z6881 u68 68)⟩,⟨(R u15 Z741 15),(R u113 Z2531 113),(R (R Z4716 u112 112) u124 124),(R Z7098 u74 74)⟩,⟨Z1108,(R u63 Z2826 63),(R (R Z5207 u84 84) u126 126),Z7226⟩,⟨Z1659,Z3589,(R (R (R Z6734 u68 68) u74 74) u88 88),(R (R Z7521 u88 88) u94 94)⟩⟩,⟨⟨⟨(R u15 Z308 15),(R Z7753 u40 40),(R u15 Z308 15),(R u15 Z308 15)⟩,(R Z2214 u44 44),(R (R Z4248 u84 84) u124 124),(R (R Z6948 u88 88) u94 94)⟩,⟨(R (R Z911 u84 84) u90 90),(R u49 Z2549 49),(R (R Z4783 u84 84) u126 126),(R Z7128 u74 74)⟩,⟨Z1185,(R u63 Z3024 63),(R (R (R Z5276 u84 84) u100 100) u126 126),Z7264⟩,⟨Z1770,Z3758,(R Z6761 u68 68),(R (R Z7549 u40 40) u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z7561 u88 88),(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1814 u100 100),Z3763,(R (R Z6768 u68 68) u94 94)⟩,⟨⟨(R u79 Z334 79),Z7765,(R u79 Z334 79),(R u79 Z334 79)⟩,Z2295,Z4284,(R Z6956 u88 88)⟩,⟨Z922,(R u113 Z2570 113),(R Z4796 u120 120),(R Z7136 u74 74)⟩,⟨Z1194,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z5304 u84 84) u120 120),Z7287⟩⟩,⟨⟨⟨(R u1 Z39 1),Z7597,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u38 Z1941 38),Z3858,(R (R Z6803 u68 68) u88 88)⟩,⟨⟨(R u65 Z452 65),Z7839,(R u65 Z452 65),(R u65 Z452 65)⟩,Z2358,(R Z4448 u91 91),Z7031⟩,⟨Z1023,Z2665,(R Z5057 u84 84),(R Z7169 u74 74)⟩,⟨(R u26 Z1296 26),Z3320,(R (R Z5416 u120 120) u126 126),(R Z7343 u94 94)⟩⟩,⟨⟨⟨(R Z167 u12 12),Z7632,(R Z167 u12 12),(R Z167 u12 12)⟩,(R (R (R (R Z2082 u100 100) u102 102) u112 112) u120 120),(R Z3984 u84 84),(R (R Z6838 u68 68) u94 94)⟩,⟨Z694,(R (R (R Z2475 u40 40) u44 44) u64 64),(R Z4636 u112 112),(R (R Z7071 u74 74) u94 94)⟩,⟨Z1086,Z2768,(R Z5183 u112 112),(R Z7213 u88 88)⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),Z3495,(R (R Z5850 u120 120) u124 124),Z7486⟩⟩,⟨⟨⟨Z268,(R Z7728 u94 94),Z268,Z268⟩,Z2146,(R Z4192 u84 84),(R Z6903 u88 88)⟩,⟨(R u15 Z767 15),(R u113 Z2536 113),(R Z4751 u84 84),(R Z7104 u74 74)⟩,⟨(R (R Z1124 u88 88) u94 94),(R u49 Z2920 49),(R (R (R Z5237 u84 84) u91 91) u100 100),(R Z7245 u94 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z3633,(R (R (R Z6741 u40 40) u68 68) u74 74),(R Z7527 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z7566 u88 88),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1828,Z3774,(R Z6775 u68 68)⟩,⟨⟨(R u79 Z346 79),Z7794,(R u79 Z346 79),(R u79 Z346 79)⟩,Z2339,(R Z4304 u120 120),(R Z6989 u94 94)⟩,⟨(R Z966 u84 84),(R u113 Z2574 113),(R Z4803 u100 100),(R Z7148 u74 74)⟩,⟨(R Z1204 u32 32),(R u63 Z3127 63),(R (R (R Z5310 u84 84) u120 120) u124 124),Z7292⟩⟩,⟨⟨⟨(R u65 Z68 65),Z7606,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1977,Z3864,(R Z6808 u68 68)⟩,⟨⟨Z618,Z7852,Z618,Z618⟩,(R u38 Z2362 38),(R (R Z4468 u91 91) u126 126),(R Z7040 u74 74)⟩,⟨Z1058,(R (R (R Z2694 u100 100) u120 120) u124 124),(R (R Z5069 u84 84) u112 112),(R Z7174 u88 88)⟩,⟨(R u26 Z1306 26),Z3357,(R (R Z5507 u120 120) u126 126),(R Z7380 u40 40)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z7693 u94 94),(R u65 Z225 65),(R u65 Z225 65)⟩,Z2108,(R Z4012 u100 100),(R Z6846 u68 68)⟩,⟨Z706,(R u49 Z2524 49),(R Z4680 u112 112),(R (R Z7086 u74 74) u88 88)⟩,⟨Z1090,(R (R (R Z2800 u102 102) u120 120) u126 126),(R (R Z5195 u84 84) u91 91),Z7218⟩,⟨Z1510,Z3519,(R Z6715 u68 68),(R Z7498 u88 88)⟩⟩,⟨⟨⟨Z287,(R Z7734 u40 40),Z287,Z287⟩,Z2156,(R Z4224 u84 84),Z6915⟩,⟨(R u113 (R u65 Z847 65) 113),(R u49 Z2542 49),(R Z4765 u120 120),(R (R Z7119 u74 74) u94 94)⟩,⟨Z1130,(R u26 Z2978 26),(R (R Z5255 u84 84) u120 120),(R Z7250 u40 40)⟩,⟨(R u38 Z1723 38),Z3651,(R (R Z6750 u68 68) u88 88),(R Z7536 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z7586 u94 94),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1920 u102 102),Z3810,(R (R Z6782 u68 68) u94 94)⟩,⟨⟨Z383,(R Z7801 u40 40),Z383,Z383⟩,(R (R Z2347 u111 111) u125 125),Z4322,(R Z6994 u40 40)⟩,⟨Z974,(R u49 Z2597 49),(R Z4812 u126 126),(R (R Z7154 u40 40) u74 74)⟩,⟨Z1280,(R Z3200 u64 64),(R (R Z5349 u91 91) u120 120),(R Z7310 u88 88)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z7617 u40 40),(R u65 Z126 65),(R u65 Z126 65)⟩,Z2016,Z3875,(R Z6815 u68 68)⟩,⟨(R u79 Z646 79),(R u38 Z2368 38),(R Z4500 u112 112),(R Z7045 u74 74)⟩,⟨Z1076,(R (R (R (R Z2699 u84 84) u100 100) u120 120) u124 124),(R Z5087 u126 126),(R Z7191 u94 94)⟩,⟨(R Z1363 u28 28),Z3420,(R (R Z5705 u120 120) u124 124),(R (R Z7400 u88 88) u94 94)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z7698 u40 40) u94 94),(R u65 Z237 65),(R u65 Z237 65)⟩,Z2134,(R Z4040 u120 120),(R (R Z6866 u40 40) u68 68)⟩,⟨(R u15 Z726 15),(R u113 Z2528 113),(R Z4700 u120 120),(R (R Z7094 u74 74) u88 88)⟩,⟨Z1094,(R (R (R Z2805 u102 102) u120 120) u126 126),(R (R Z5204 u84 84) u112 112),Z7223⟩,⟨(R u63 (R u15 Z1569 15) 63),Z3547,(R Z6729 u68 68),(R (R (R Z7515 u40 40) u88 88) u94 94)⟩⟩,⟨⟨⟨(R Z296 u102 102),Z7746,(R Z296 u102 102),(R Z296 u102 102)⟩,(R u108 Z2176 108),(R (R Z4240 u84 84) u112 112),(R Z6932 u88 88)⟩,⟨Z864,(R u49 Z2546 49),(R (R Z4780 u84 84) u112 112),(R (R Z7125 u74 74) u94 94)⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R (R Z3014 u90 90) u124 124) u126 126),(R (R (R Z5273 u84 84) u100 100) u112 112),(R Z7258 u40 40)⟩,⟨(R (R Z1760 u100 100) u102 102),Z3699,(R Z6755 u68 68),(R Z7544 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z7590 u40 40),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u38 Z1931 38),Z3830,(R (R Z6796 u68 68) u88 88)⟩,⟨⟨Z406,Z7816,Z406,Z406⟩,Z2351,(R Z4362 u124 124),(R Z7009 u40 40)⟩,⟨Z982,Z2653,(R (R Z4866 u100 100) u124 124),(R Z7159 u74 74)⟩,⟨(R Z1286 u90 90),(R u63 Z3241 63),(R (R Z5380 u100 100) u124 124),(R Z7319 u88 88)⟩⟩,⟨⟨⟨Z148,Z7627,Z148,Z148⟩,(R (R (R (R Z2077 u100 100) u102 102) u112 112) u120 120),Z3881,(R (R Z6831 u68 68) u94 94)⟩,⟨(R u79 Z657 79),(R (R (R Z2400 u102 102) u112 112) u126 126),(R Z4561 u100 100),(R Z7052 u74 74)⟩,⟨Z1080,(R u113 Z2745 113),(R (R Z5154 u100 100) u120 120),(R Z7205 u88 88)⟩,⟨Z1471,Z3467,(R (R Z5779 u100 100) u112 112),(R Z7441 u94 94)⟩⟩,⟨⟨⟨(R u38 Z256 38),(R Z7710 u94 94),(R u38 Z256 38),(R u38 Z256 38)⟩,Z2142,(R Z4180 u120 120),(R Z6882 u68 68)⟩,⟨(R u79 Z748 79),(R u113 Z2532 113),(R (R Z4720 u112 112) u126 126),(R Z7099 u74 74)⟩,⟨Z1109,Z2872,(R (R Z5212 u84 84) u100 100),(R Z7238 u94 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z3595,(R (R Z6735 u68 68) u74 74),(R Z7522 u88 88)⟩⟩,⟨⟨⟨(R u15 Z309 15),Z7755,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u108 Z2217 108),(R (R Z4252 u84 84) u126 126),(R Z6949 u88 88)⟩,⟨(R (R Z912 u84 84) u90 90),(R u49 Z2550 49),(R Z4786 u91 91),(R (R Z7130 u40 40) u74 74)⟩,⟨Z1186,(R u63 Z3025 63),(R (R Z5294 u84 84) u112 112),Z7271⟩,⟨Z1788,Z3759,(R Z6762 u68 68),(R (R Z7550 u40 40) u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z7562 u88 88),(R u1 Z18 1),(R u1 Z18 1)⟩,(R Z1815 u100 100),Z3764,(R Z6769 u68 68)⟩,⟨⟨(R u79 Z335 79),Z7766,(R u79 Z335 79),(R u79 Z335 79)⟩,Z2300,(R Z4298 u112 112),(R Z6957 u88 88)⟩,⟨Z940,(R u113 Z2571 113),(R Z4797 u124 124),(R Z7142 u74 74)⟩,⟨Z1195,(R (R (R Z3096 u28 28) u44 44) u64 64),(R (R (R Z5307 u84 84) u112 112) u120 120),Z7288⟩⟩,⟨⟨⟨(R u1 Z44 1),Z7599,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u38 Z1942 38),Z3860,(R (R Z6804 u68 68) u88 88)⟩,⟨⟨(R u26 Z478 26),Z7849,(R u26 Z478 26),(R u26 Z478 26)⟩,(R u38 Z2359 38),(R (R Z4456 u91 91) u112 112),Z7032⟩,⟨Z1046,Z2666,(R Z5058 u84 84),(R Z7170 u74 74)⟩,⟨(R u26 Z1297 26),Z3327,(R (R Z5470 u100 100) u120 120),(R Z7350 u94 94)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z7688 u94 94),(R u1 Z200 1),(R u1 Z200 1)⟩,Z2083,Z3988,(R Z6839 u68 68)⟩,⟨Z695,(R (R Z2477 u44 44) u64 64),(R Z4640 u120 120),(R (R Z7082 u74 74) u88 88)⟩,⟨Z1087,(R u38 Z2769 38),(R Z5186 u126 126),(R Z7214 u88 88)⟩,⟨(R u26 Z1505 26),Z3496,(R (R Z5865 u112 112) u126 126),(R (R Z7490 u88 88) u94 94)⟩⟩,⟨⟨⟨Z276,(R Z7730 u94 94),Z276,Z276⟩,Z2153,(R Z4194 u84 84),(R Z6906 u94 94)⟩,⟨(R u49 (R u1 Z821 1) 49),(R u113 Z2537 113),Z4752,(R Z7105 u74 74)⟩,⟨(R (R Z1126 u88 88) u94 94),(R u113 Z2947 113),(R (R (R Z5243 u84 84) u91 91) u112 112),(R Z7246 u94 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z3641,(R (R Z6745 u68 68) u74 74),(R Z7528 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z7578 u94 94),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1834,Z3793,(R Z6776 u68 68)⟩,⟨⟨Z353,Z7796,Z353,Z353⟩,(R (R Z2342 u111 111) u125 125),(R Z4310 u126 126),(R Z6990 u94 94)⟩,⟨(R (R Z967 u84 84) u91 91),(R u113 Z2575 113),(R Z4809 u112 112),(R Z7149 u74 74)⟩,⟨Z1205,(R u63 Z3128 63),(R (R (R Z5311 u84 84) u120 120) u126 126),Z7305⟩⟩,⟨⟨⟨(R u65 Z71 65),Z7609,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z2002 u40 40),Z3866,(R Z6810 u68 68)⟩,⟨(R u15 Z621 15),(R u38 Z2363 38),Z4484,(R (R Z7042 u74 74) u94 94)⟩,⟨Z1072,(R (R (R Z2695 u84 84) u120 120) u124 124),(R (R Z5070 u84 84) u120 120),(R Z7181 u40 40)⟩,⟨(R u26 Z1307 26),Z3359,(R (R Z5669 u100 100) u120 120),Z7392⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z7694 u94 94),(R u65 Z226 65),(R u65 Z226 65)⟩,Z2109,Z4020,(R Z6847 u68 68)⟩,⟨(R (R (R Z718 u74 74) u80 80) u94 94),(R u113 Z2525 113),(R Z4688 u124 124),(R (R (R Z7088 u40 40) u74 74) u88 88)⟩,⟨Z1091,(R (R Z2801 u120 120) u126 126),(R Z5196 u84 84),Z7219⟩,⟨(R u26 Z1517 26),Z3525,(R (R Z6717 u68 68) u88 88),(R Z7500 u88 88)⟩⟩,⟨⟨⟨Z290,Z7739,Z290,Z290⟩,(R u108 Z2165 108),(R Z4228 u84 84),Z6916⟩,⟨(R u113 (R u65 Z853 65) 113),(R u49 Z2543 49),(R Z4768 u84 84),(R (R Z7120 u74 74) u94 94)⟩,⟨Z1153,(R u26 Z2981 26),(R (R Z5256 u84 84) u124 124),Z7254⟩,⟨Z1736,Z3680,(R Z6751 u68 68),(R Z7538 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z7587 u94 94),(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1922 u102 102),Z3814,(R Z6791 u68 68)⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),Z7812,(R (R (R Z400 u68 68) u80 80) u88 88),(R (R (R Z400 u68 68) u80 80) u88 88)⟩,Z2348,Z4348,Z6997⟩,⟨Z976,(R u49 Z2598 49),(R (R Z4828 u91 91) u100 100),(R (R Z7155 u40 40) u74 74)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z3201 u64 64),(R Z5360 u120 120),(R (R Z7313 u40 40) u88 88)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z7619,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z2025 u111 111),Z3878,(R Z6817 u68 68)⟩,⟨(R u79 Z647 79),Z2381,(R Z4508 u124 124),(R (R Z7046 u40 40) u74 74)⟩,⟨Z1077,(R u49 Z2707 49),(R Z5099 u120 120),Z7200⟩,⟨(R Z1364 u28 28),Z3452,(R (R Z5771 u100 100) u120 120),(R Z7409 u88 88)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z7702 u94 94),(R u65 Z238 65),(R u65 Z238 65)⟩,Z2135,(R Z4044 u124 124),(R (R Z6868 u40 40) u68 68)⟩,⟨(R u15 Z727 15),(R u113 Z2529 113),(R Z4708 u126 126),(R (R Z7096 u74 74) u94 94)⟩,⟨Z1095,(R u63 Z2814 63),(R (R Z5205 u84 84) u120 120),Z7224⟩,⟨(R u63 (R u15 Z1572 15) 63),Z3572,(R (R Z6731 u68 68) u74 74),(R (R Z7519 u88 88) u94 94)⟩⟩,⟨⟨⟨(R Z298 u102 102),(R Z7751 u40 40),(R Z298 u102 102),(R Z298 u102 102)⟩,(R Z2187 u74 74),(R (R Z4242 u84 84) u120 120),(R Z6935 u94 94)⟩,⟨(R u26 Z875 26),(R u49 Z2547 49),(R (R Z4781 u84 84) u120 120),(R (R Z7126 u74 74) u94 94)⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R Z3015 u90 90) u124 124),(R (R (R Z5274 u84 84) u100 100) u120 120),Z7262⟩,⟨(R (R Z1761 u100 100) u102 102),Z3719,(R (R Z6757 u40 40) u68 68),(R Z7545 u88 88)⟩⟩⟩,⟨⟨⟨⟨Z35,Z7593,Z35,Z35⟩,(R u38 Z1932 38),Z3831,(R (R Z6797 u68 68) u88 88)⟩,⟨⟨(R u1 Z415 1),Z7817,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u38 Z2353 38),(R Z4364 u124 124),Z7012⟩,⟨Z983,Z2656,(R (R Z4867 u100 100) u126 126),(R Z7162 u74 74)⟩,⟨(R u26 Z1293 26),(R (R u63 Z3247 63) u64 64),(R (R Z5381 u100 100) u126 126),(R Z7321 u94 94)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z7628,(R Z162 u12 12),(R Z162 u12 12)⟩,(R (R (R Z2078 u100 100) u102 102) u112 112),Z3885,(R (R (R Z6832 u40 40) u68 68) u94 94)⟩,⟨(R u79 Z659 79),(R u63 (R u15 Z2411 15) 63),(R (R Z4576 u100 100) u112 112),(R (R Z7054 u74 74) u88 88)⟩,⟨Z1081,Z2753,(R (R Z5156 u100 100) u126 126),(R (R Z7208 u40 40) u88 88)⟩,⟨Z1490,Z3488,(R (R (R Z5785 u100 100) u112 112) u126 126),(R Z7442 u94 94)⟩⟩,⟨⟨⟨Z261,(R (R Z7715 u40 40) u94 94),Z261,Z261⟩,Z2143,(R Z4184 u124 124),(R Z6884 u74 74)⟩,⟨(R (R (R (R u79 (R Z757 u75 75) 79) u80 80) u95 95) u111 111),(R u113 Z2533 113),(R (R Z4724 u120 120) u124 124),(R (R Z7100 u40 40) u74 74)⟩,⟨Z1112,(R (R Z2880 u40 40) u64 64),(R (R Z5218 u84 84) u112 112),(R Z7239 u94 94)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z3613,(R (R (R Z6737 u68 68) u74 74) u94 94),(R Z7523 u88 88)⟩⟩,⟨⟨⟨(R u15 Z320 15),Z7758,(R u15 Z320 15),(R u15 Z320 15)⟩,(R (R (R Z2241 u75 75) u111 111) u123 123),(R Z4262 u91 91),(R Z6951 u88 88)⟩,⟨(R (R Z914 u84 84) u90 90),(R u49 Z2551 49),Z4787,(R Z7131 u74 74)⟩,⟨Z1188,(R u63 Z3037 63),(R (R Z5295 u84 84) u120 120),(R Z7275 u40 40)⟩,⟨Z1789,Z3760,(R Z6763 u68 68),(R (R Z7551 u40 40) u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z7564 u88 88),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1821,Z3765,(R Z6771 u68 68)⟩,⟨⟨(R u79 Z343 79),Z7767,(R u79 Z343 79),(R u79 Z343 79)⟩,Z2326,(R Z4300 u112 112),Z6970⟩,⟨(R (R Z964 u84 84) u91 91),(R u113 Z2572 113),(R Z4798 u126 126),(R Z7143 u74 74)⟩,⟨Z1198,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z5308 u84 84) u112 112) u124 124),Z7290⟩⟩,⟨⟨⟨(R u1 Z45 1),Z7601,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u38 Z1943 38),Z3861,(R (R Z6805 u68 68) u88 88)⟩,⟨⟨(R Z481 u12 12),Z7850,(R Z481 u12 12),(R Z481 u12 12)⟩,Z2360,(R (R Z4458 u91 91) u120 120),Z7034⟩,⟨Z1048,Z2667,(R (R Z5063 u84 84) u100 100),(R Z7171 u74 74)⟩,⟨(R u26 Z1298 26),Z3351,(R (R Z5503 u112 112) u120 120),(R Z7351 u94 94)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z7689 u94 94),(R u1 Z201 1),(R u1 Z201 1)⟩,Z2104,(R Z4000 u91 91),(R (R Z6841 u40 40) u68 68)⟩,⟨Z696,(R (R Z2478 u40 40) u64 64),(R Z4644 u124 124),(R (R (R Z7084 u74 74) u88 88) u94 94)⟩,⟨Z1088,(R u38 Z2773 38),(R (R Z5189 u112 112) u126 126),(R Z7216 u94 94)⟩,⟨(R u26 Z1506 26),Z3498,(R (R (R Z5869 u112 112) u120 120) u124 124),(R Z7491 u88 88)⟩⟩,⟨⟨⟨Z284,(R Z7731 u94 94),Z284,Z284⟩,Z2154,(R (R Z4204 u84 84) u91 91),Z6907⟩,⟨(R u49 (R u1 Z827 1) 49),(R u113 Z2540 113),Z4753,(R Z7106 u74 74)⟩,⟨(R (R Z1128 u88 88) u94 94),(R u113 Z2958 113),(R (R Z5248 u84 84) u100 100),(R Z7247 u94 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z3642,(R (R Z6747 u68 68) u74 74),(R Z7529 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z7581 u40 40) u94 94),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u38 Z1873 38),Z3794,(R Z6777 u68 68)⟩,⟨⟨Z365,(R Z7799 u40 40),Z365,Z365⟩,(R Z2343 u111 111),(R Z4312 u126 126),(R Z6991 u94 94)⟩,⟨Z971,(R u113 Z2576 113),(R Z4810 u120 120),(R Z7150 u74 74)⟩,⟨Z1235,(R u63 Z3140 63),(R (R (R Z5312 u84 84) u124 124) u126 126),(R Z7307 u88 88)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z7611,(R u1 Z91 1),(R u1 Z91 1)⟩,Z2004,Z3868,(R Z6812 u68 68)⟩,⟨(R u15 Z622 15),Z2364,Z4492,(R Z7043 u74 74)⟩,⟨Z1074,(R (R (R Z2697 u84 84) u100 100) u124 124),(R (R Z5071 u84 84) u124 124),Z7185⟩,⟨(R u26 Z1308 26),Z3378,(R (R Z5671 u100 100) u126 126),Z7395⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z7695 u94 94),(R u65 Z227 65),(R u65 Z227 65)⟩,Z2125,Z4032,(R (R Z6849 u40 40) u68 68)⟩,⟨(R (R (R Z720 u74 74) u80 80) u94 94),(R u113 Z2526 113),(R Z4692 u126 126),(R (R Z7089 u74 74) u88 88)⟩,⟨Z1092,(R (R Z2802 u102 102) u120 120),(R (R Z5198 u84 84) u100 100),(R Z7220 u40 40)⟩,⟨(R u26 Z1518 26),Z3536,(R (R Z6720 u68 68) u94 94),(R (R Z7512 u88 88) u94 94)⟩⟩,⟨⟨⟨Z294,(R Z7741 u40 40),Z294,Z294⟩,(R u108 Z2173 108),(R Z4232 u84 84),(R Z6918 u88 88)⟩,⟨(R u113 (R u65 Z856 65) 113),(R u49 Z2544 49),(R Z4772 u84 84),(R (R (R Z7121 u40 40) u74 74) u94 94)⟩,⟨Z1167,Z2986,(R (R Z5269 u84 84) u100 100),Z7255⟩,⟨Z1758,Z3683,(R (R Z6753 u68 68) u94 94),(R (R Z7539 u40 40) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z7588,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u38 Z1929 38),Z3823,(R (R Z6793 u68 68) u88 88)⟩,⟨⟨(R (R (R Z404 u68 68) u80 80) u88 88),Z7813,(R (R (R Z404 u68 68) u80 80) u88 88),(R (R (R Z404 u68 68) u80 80) u88 88)⟩,Z2349,(R Z4356 u112 112),Z6998⟩,⟨Z977,(R u113 Z2636 113),(R Z4839 u100 100),(R (R Z7156 u40 40) u74 74)⟩,⟨(R (R Z1283 u90 90) u91 91),(R Z3203 u64 64),(R Z5375 u100 100),(R Z7316 u88 88)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z7620,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z2028 u111 111) u119 119),Z3879,(R (R Z6829 u68 68) u94 94)⟩,⟨(R u79 Z648 79),(R (R (R Z2395 u102 102) u112 112) u126 126),(R Z4510 u126 126),(R Z7050 u74 74)⟩,⟨Z1078,(R u113 Z2732 113),(R Z5128 u100 100),(R Z7202 u88 88)⟩,⟨Z1469,Z3456,(R (R Z5772 u100 100) u124 124),Z7413⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z7708 u94 94),(R u65 Z239 65),(R u65 Z239 65)⟩,Z2136,(R Z4048 u126 126),(R Z6878 u68 68)⟩,⟨(R u15 Z731 15),(R u113 Z2530 113),(R (R Z4712 u112 112) u120 120),(R Z7097 u74 74)⟩,⟨Z1096,(R u63 Z2815 63),(R (R Z5206 u84 84) u124 124),Z7225⟩,⟨(R u63 (R u15 Z1573 15) 63),Z3575,(R (R Z6732 u68 68) u74 74),(R (R Z7520 u88 88) u94 94)⟩⟩,⟨⟨⟨Z300,(R Z7752 u40 40),Z300,Z300⟩,Z2189,(R (R Z4244 u84 84) u120 120),Z6944⟩,⟨Z887,(R u49 Z2548 49),(R (R Z4782 u84 84) u124 124),(R (R Z7127 u74 74) u94 94)⟩,⟨Z1183,(R (R (R Z3017 u90 90) u124 124) u126 126),(R (R (R Z5275 u84 84) u100 100) u124 124),Z7263⟩,⟨(R Z1762 u100 100),Z3756,(R Z6760 u68 68),(R (R Z7548 u40 40) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z7594,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u38 Z1933 38),Z3847,(R (R (R Z6799 u40 40) u68 68) u88 88)⟩,⟨⟨(R u65 Z449 65),(R Z7831 u40 40),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u38 Z2356 38),(R Z4366 u126 126),Z7014⟩,⟨Z986,Z2659,(R (R Z4901 u120 120) u124 124),(R Z7167 u74 74)⟩,⟨(R u26 Z1294 26),Z3317,(R (R Z5412 u112 112) u120 120),Z7322⟩⟩,⟨⟨⟨Z164,Z7629,Z164,Z164⟩,(R (R (R Z2080 u102 102) u112 112) u120 120),(R Z3966 u124 124),(R (R Z6836 u68 68) u94 94)⟩,⟨(R u79 Z660 79),(R u63 (R u15 Z2420 15) 63),(R (R Z4584 u100 100) u124 124),(R (R Z7057 u74 74) u94 94)⟩,⟨Z1083,(R u38 Z2761 38),Z5173,(R Z7211 u88 88)⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),Z3489,(R (R (R Z5787 u100 100) u120 120) u126 126),Z7451⟩⟩,⟨⟨⟨(R u38 Z262 38),(R (R Z7716 u40 40) u94 94),(R u38 Z262 38),(R u38 Z262 38)⟩,Z2144,(R Z4188 u126 126),(R (R Z6890 u74 74) u94 94)⟩,⟨(R u15 Z760 15),(R u113 Z2534 113),(R (R Z4728 u120 120) u126 126),(R Z7101 u74 74)⟩,⟨Z1121,(R (R Z2883 u40 40) u64 64),(R (R Z5220 u84 84) u124 124),(R Z7240 u94 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z3620,(R (R Z6738 u68 68) u74 74),(R (R Z7524 u40 40) u88 88)⟩⟩,⟨⟨⟨(R u79 Z328 79),Z7763,(R u79 Z328 79),(R u79 Z328 79)⟩,(R u108 (R u76 Z2272 76) 108),(R Z4264 u91 91),(R (R Z6952 u40 40) u88 88)⟩,⟨(R Z915 u90 90),(R u113 Z2568 113),(R Z4789 u100 100),(R Z7133 u74 74)⟩,⟨Z1189,(R (R Z3092 u44 44) u64 64),(R (R Z5296 u84 84) u124 124),(R Z7276 u40 40)⟩,⟨Z1809,Z3761,(R Z6764 u68 68),(R Z7555 u88 88)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12418 ok12418)
