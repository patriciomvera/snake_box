import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s32669 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440943) (lf 891820483057057828) (lf 57349)) (node (lf 59926403964941) (lf 1080966176089964602) (lf 59926403964941) (lf 59926403964941)) (node (lf 102158438020456222074355730) (lf 9150485876150976970798) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 139104127590573) (lf 1044946171204460618) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13490004103) (lf 3375457) (lf 8117459203021131530290) (lf 13490004103)) (node (lf 64324987297813) (lf 774698306382430224) (lf 64324987297813) (lf 64324987297813)) (node (lf 12691900407449987498068) (lf 1117015860944044116) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 112434676557187077582389332) (lf 6789167505832317108232) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1812111379) (lf 878304191582781456) (lf 7969939304621831503942) (lf 1812111379)) (node (lf 1597507) (lf 8043708243428550230044) (lf 1597507) (lf 1597507)) (node (lf 778319) (lf 122606955347988) (lf 778319) (lf 778319)) (node (lf 9187586568371679461560) (lf 6789203536828359393292) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 85837127537679366701088780) (lf 16912769148) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 128107668906121) (lf 117661166649416) (lf 128107668906121) (lf 128107668906121)) (node (lf 7047274535) (lf 909820589593149482) (lf 7047274535) (lf 7047274535)) (node (lf 8657969249) (lf 1062950674377408532) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1204359) (lf 3547567) (lf 972892974139195428) (lf 1204359)) (node (lf 16040452267) (lf 1080977173353726030) (lf 16040452267) (lf 16040452267)) (node (lf 51132995624981) (lf 963869282075836468) (lf 51132995624981) (lf 51132995624981)) (node (lf 16040911055) (lf 1044953867785855064) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624500363) (lf 3342697) (lf 7453367412465659838520) (lf 13624500363)) (node (lf 101717107957927) (lf 981863889644453904) (lf 101717107957927) (lf 101717107957927)) (node (lf 67626206978123) (lf 1004379691844468744) (lf 67626206978123) (lf 67626206978123)) (node (lf 8121147507) (lf 8707691939896383438856) (lf 8121147507) (lf 8121147507))) (node (node (lf 10182981059645083369476) (lf 878301993364799516) (lf 9003002010946742485066) (lf 10182981059645083369476)) (node (lf 1630279) (lf 98967589650476) (lf 1630279) (lf 1630279)) (node (lf 843877) (lf 122610311200788) (lf 843877) (lf 843877)) (node (lf 16846315707) (lf 8560181039900245147660) (lf 16846315707) (lf 16846315707))) (node (node (lf 1826971) (lf 878300895061114926) (lf 1826971) (lf 1826971)) (node (lf 1663173) (lf 119861129461846) (lf 1663173) (lf 1663173)) (node (lf 66528037642313) (lf 891813887665029176) (lf 66528037642313) (lf 66528037642313)) (node (lf 3285391) (lf 1044950569250865172) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630618117) (lf 3244363) (lf 8117369124431514189862) (lf 4630618117)) (node (lf 32439284441139) (lf 1008926174237950042) (lf 32439284441139) (lf 32439284441139)) (node (lf 1761367) (lf 927851480038883400) (lf 1761367) (lf 1761367)) (node (lf 1974511) (lf 1099008059235991647) (lf 1974511) (lf 1974511))) (node (node (lf 11611021453) (lf 3342709) (lf 8117540271112959230008) (lf 11611021453)) (node (lf 1515703) (lf 10469670940) (lf 1515703) (lf 1515703)) (node (lf 9224371956382669815962) (lf 1044909887320743944) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2039929) (lf 8560280116893024223240) (lf 2039929) (lf 2039929))) (node (node (lf 14429642887) (lf 11543273516) (lf 9003056061838852423768) (lf 14429642887)) (node (lf 8486466154191170060422) (lf 11677630510) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876131) (lf 115455096930340) (lf 1876131) (lf 1876131)) (node (lf 139105067245789) (lf 97859890610196) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10773348923200854310916) (lf 900818886352986164) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1062970471896088716) (lf 7379508371979579588652) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7315742795) (lf 1004413780731969604) (lf 7315742795) (lf 7315742795)) (node (lf 3457297) (lf 945847186716147748) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9597689991) (lf 3539287) (lf 8117450191423830261802) (lf 9597689991)) (node (lf 3825639475) (lf 98965710602256) (lf 3825639475) (lf 3825639475)) (node (lf 9076798002144061571222) (lf 981897974504915022) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16846332147) (lf 990866690986377224) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892968591) (lf 3473791) (lf 8117477227315245695044) (lf 13892968591)) (node (lf 3959857197) (lf 8264952078723155656732) (lf 3959857197) (lf 3959857197)) (node (lf 12839492374438441811996) (lf 909804096918732812) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 136905775554793) (lf 945832893064970252) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10537361547) (lf 13826023502) (lf 10537361547) (lf 10537361547)) (node (lf 110514274869385) (lf 109963377180726) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852630117) (lf 1004410480183771174) (lf 7852630117) (lf 7852630117)) (node (lf 2105595) (lf 828755793682972692) (lf 2105595) (lf 2105595))) (node (node (lf 90068884478223274941366282) (lf 107214598209590) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16175079631) (lf 963864884029325356) (lf 16175079631) (lf 16175079631)) (node (lf 62129722662957) (lf 1004418178912763974) (lf 62129722662957) (lf 62129722662957)) (node (lf 3195173) (lf 909824986230177828) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 548869) (lf 3162419) (lf 990899676335603748) (lf 548869)) (node (lf 7315234829) (lf 927851487487967304) (lf 7315234829) (lf 7315234829)) (node (lf 133605361344659) (lf 7379535397975390371892) (lf 133605361344659) (lf 133605361344659)) (node (lf 1957999) (lf 1099000918181838922) (lf 1957999) (lf 1957999))) (node (node (lf 1138699) (lf 3490145) (lf 7969939293626715226162) (lf 1138699)) (node (lf 134152768102578) (lf 6862999522521609830416) (lf 134152768102578) (lf 134152768102578)) (node (lf 15101272279) (lf 9298140915524447191126) (lf 15101272279) (lf 15101272279)) (node (lf 112434676557187076642734132) (lf 8707628889501600137224) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 3422773267) (lf 963877532305375248) (lf 8117540278809540624454) (lf 3422773267)) (node (lf 680003) (lf 1008892084881096732) (lf 680003) (lf 680003)) (node (lf 1827023) (lf 122607894986772) (lf 1827023) (lf 1827023)) (node (lf 8389615707) (lf 7969822179145682452492) (lf 8389615707) (lf 8389615707))) (node (node (lf 14765236378) (lf 878300894926897196) (lf 14765236378) (lf 14765236378)) (node (lf 50033081278475) (lf 136352864600136) (lf 50033081278475) (lf 50033081278475)) (node (lf 15638257863) (lf 882803389875388466) (lf 15638257863) (lf 15638257863)) (node (lf 2105597) (lf 972885277557686292) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1335435) (lf 3260741) (lf 1098993765584617508) (lf 1335435)) (node (lf 131403384971407) (lf 119857706909780) (lf 131403384971407) (lf 131403384971407)) (node (lf 51133264076869) (lf 1135006070466052148) (lf 51133264076869) (lf 51133264076869)) (node (lf 1974385) (lf 1099000919121363032) (lf 1974385) (lf 1974385))) (node (node (lf 15944059559941) (lf 3309933) (lf 8560172056890246201400) (lf 15944059559941)) (node (lf 135801968418983) (lf 9150548910053085855760) (lf 135801968418983) (lf 135801968418983)) (node (lf 104576584825608357357961242) (lf 122604673597448) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 7986896951) (lf 8117450172732132589576) (lf 7986896951) (lf 7986896951))) (node (node (lf 3691175955) (lf 927848736091652124) (lf 8560262143176444936274) (lf 3691175955)) (node (lf 47834057990151) (lf 113261241024556) (lf 47834057990151) (lf 47834057990151)) (node (lf 876647) (lf 129757338238996) (lf 876647) (lf 876647)) (node (lf 9298289549712696230074) (lf 8560235083095773691916) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 2214830097) (lf 927848737299611694) (lf 2214830097) (lf 2214830097)) (node (lf 14832722117) (lf 138552827412566) (lf 14832722117) (lf 14832722117)) (node (lf 13282196222757368004680) (lf 1004418177973239864) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3178761) (lf 1044953867785797652) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9463472261) (lf 3359055) (lf 8117396146029278461990) (lf 9463472261)) (node (lf 92487031319405306755432466) (lf 1080987068958376032) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 103367511432038939215151174) (lf 981894675970031688) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1974509) (lf 6272523563778688778248) (lf 1974509) (lf 1974509))) (node (node (lf 6346382602072256233604) (lf 3449251) (lf 8560280143281303289912) (lf 6346382602072256233604)) (node (lf 16711622837) (lf 131951865233436) (lf 16711622837) (lf 16711622837)) (node (lf 53332555816989) (lf 76972189450252) (lf 53332555816989) (lf 53332555816989)) (node (lf 70926621122665) (lf 76968230027276) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14564139159) (lf 12080021539) (lf 9003074085033454960744) (lf 14564139159)) (node (lf 57729259987013) (lf 138550143057966) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892515) (lf 120952655151140) (lf 1892515) (lf 1892515)) (node (lf 9445872513900345131228) (lf 111055640756244) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 30239724199943) (lf 963877534721294388) (lf 30239724199943) (lf 30239724199943)) (node (lf 12322920488879339945998) (lf 8043591158634331406380) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7181262891) (lf 1004421477313478724) (lf 7181262891) (lf 7181262891)) (node (lf 3277077) (lf 801734195516096548) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208351879) (lf 3293529) (lf 8117513241818613563434) (lf 11208351879)) (node (lf 7852171315) (lf 113259361976336) (lf 7852171315) (lf 7852171315)) (node (lf 53332287348821) (lf 8265105228598277226574) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577880243) (lf 801715503818375176) (lf 16577880243) (lf 16577880243))) (node (node (lf 1224988445433233416) (lf 1597475) (lf 8707809066472044118084) (lf 1224988445433233416)) (node (lf 8389091373) (lf 837755298235498524) (lf 8389091373) (lf 8389091373)) (node (lf 16980353243) (lf 1004421473555382284) (lf 16980353243) (lf 16980353243)) (node (lf 136905775325369) (lf 1062926485121433612) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14698111123) (lf 14631329882) (lf 14698111123) (lf 14698111123)) (node (lf 128107668906183) (lf 123157516910646) (lf 128107668906183) (lf 128107668906183)) (node (lf 7852564517) (lf 1004418176765280294) (lf 7852564517) (lf 7852564517)) (node (lf 2056439) (lf 891810587452260372) (lf 2056439) (lf 2056439))) (node (node (lf 102816082649227) (lf 1135014320695902262) (lf 102816082649227) (lf 102816082649227)) (node (lf 1974497) (lf 1135001672419541036) (lf 1974497) (lf 1974497)) (node (lf 13429788193594314407980) (lf 1004423676470984774) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3326245) (lf 1044932977064558628) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 286739) (lf 3359031) (lf 972886377069330468) (lf 286739)) (node (lf 15906218125) (lf 1008916280780783688) (lf 15906218125) (lf 15906218125)) (node (lf 1089990970752647314) (lf 900818887158333492) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7584210991) (lf 1004423677276291154) (lf 7584210991) (lf 7584210991))) (node (node (lf 9597722763) (lf 3228003) (lf 8117540267814424346674) (lf 9597722763)) (node (lf 1499191) (lf 8855247882485865283600) (lf 1499191) (lf 1499191)) (node (lf 136904298930377) (lf 9298276025712291807322) (lf 136904298930377) (lf 136904298930377)) (node (lf 139104664461493) (lf 9002812823478508863496) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12013756563) (lf 10469269532) (lf 9003002008747719229510) (lf 12013756563)) (node (lf 1728707) (lf 8265123215508996046876) (lf 1728707) (lf 1728707)) (node (lf 12986944728738600517664) (lf 122608834625556) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 8255266907) (lf 9002839847275296391180) (lf 8255266907) (lf 8255266907))) (node (node (lf 270359) (lf 927836092177694764) (lf 270359) (lf 270359)) (node (lf 12175328513094792527882) (lf 136353267253326) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16577781959) (lf 972875382422962226) (lf 16577781959) (lf 16577781959)) (node (lf 2105569) (lf 1098986069003108372) (lf 2105569) (lf 2105569)))) (node (node (node (lf 7158066364012550996100) (lf 3211591) (lf 1098997064119549988) (lf 7158066364012550996100)) (node (lf 1433745) (lf 131954482479188) (lf 1433745) (lf 1433745)) (node (lf 48933972254741) (lf 9298140896832749518900) (lf 48933972254741) (lf 48933972254741)) (node (lf 1657386792662171752) (lf 1062972122370768988) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9887652997285959254020) (lf 3441009) (lf 8560181064089500958776) (lf 9887652997285959254020)) (node (lf 1107986675685179542) (lf 9298275985030361579536) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 121510733439131) (lf 1004410478170505224) (lf 121510733439131) (lf 121510733439131)) (node (lf 16712130775) (lf 7969885227341442498568) (lf 16712130775) (lf 16712130775))) (node (node (lf 5838921751) (lf 981874339434151964) (lf 9003002015344788996178) (lf 5838921751)) (node (lf 98531217821732469624815622) (lf 123156845821996) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 876579) (lf 97860763140132) (lf 876579) (lf 876579)) (node (lf 68727732019293) (lf 9002983962463372509196) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 319523) (lf 1008913530592428078) (lf 319523) (lf 319523)) (node (lf 1810629) (lf 131956428636256) (lf 1810629) (lf 1810629)) (node (lf 136905372803273) (lf 990893079467360312) (lf 136905372803273) (lf 136905372803273)) (node (lf 3326217) (lf 1062970465587003412) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1105927) (lf 3162451) (lf 8560235097389424853030) (lf 1105927)) (node (lf 102816485367955) (lf 1135039060579942512) (lf 102816485367955) (lf 102816485367955)) (node (lf 135804250415315) (lf 8043744296414825070664) (lf 135804250415315) (lf 135804250415315)) (node (lf 2105585) (lf 8559919828922833928200) (lf 2105585) (lf 2105585))) (node (node (lf 3154255887) (lf 3219847) (lf 9003056044246666379320) (lf 3154255887)) (node (lf 3959840811) (lf 6862963500321660567580) (lf 3959840811) (lf 3959840811)) (node (lf 68725987057749) (lf 1004393985764278284) (lf 68725987057749) (lf 68725987057749)) (node (lf 70926621024345) (lf 1062926485121302540) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 14497022102) (lf 13087719478) (lf 14497022102) (lf 14497022102)) (node (lf 57729259986953) (lf 113261777895476) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990851) (lf 129749620613156) (lf 1990851) (lf 1990851)) (node (lf 1139548161054703836) (lf 127550328438804) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 819750800901554310) (lf 1080962877555081268) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16040714439) (lf 7379535393577343860780) (lf 16040714439) (lf 16040714439)) (node (lf 15906726059) (lf 1044957722250641476) (lf 15906726059) (lf 15906726059)) (node (lf 3490077) (lf 945849385739436068) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13356032135) (lf 3490139) (lf 9003001993354556440618) (lf 13356032135)) (node (lf 3825639461) (lf 123154966773776) (lf 3825639461) (lf 3825639461)) (node (lf 66526963769431) (lf 981902372551442516) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007157) (lf 945830694041714696) (lf 2007157) (lf 2007157))) (node (node (lf 9731956873) (lf 119859854393379) (lf 8707836088069808390212) (lf 9731956873)) (node (lf 8389042205) (lf 7896107269240841109532) (lf 8389042205) (lf 8389042205)) (node (lf 15101304989) (lf 1044957718492545036) (lf 15101304989) (lf 15101304989)) (node (lf 136905641238713) (lf 8707610877302113878028) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 8043618171440365453450) (lf 15033983072) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15638012101) (lf 109963645616186) (lf 15638012101) (lf 15638012101)) (node (lf 15638241477) (lf 1004423674323501094) (lf 15638241477) (lf 15638241477)) (node (lf 2023647) (lf 1098976173398310932) (lf 2023647) (lf 2023647))) (node (node (lf 8633913990596238000266) (lf 927848738104918074) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1728595) (lf 8265123224305089069100) (lf 1728595) (lf 1728595)) (node (lf 16175177963) (lf 1062972120894373958) (lf 16175177963) (lf 16175177963)) (node (lf 3309863) (lf 891813885987192868) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204357) (lf 3277113) (lf 1098987168514752548) (lf 1204357)) (node (lf 11142328850567594852366) (lf 113262784577614) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327403610195) (lf 8855337974269622157364) (lf 64327403610195) (lf 64327403610195)) (node (lf 16175194319) (lf 1098993765584724050) (lf 16175194319) (lf 16175194319))) (node (node (lf 11476787339) (lf 3178857) (lf 8707908135768241799218) (lf 11476787339)) (node (lf 65424767508503) (lf 900799095949033488) (lf 65424767508503) (lf 65424767508503)) (node (lf 1117015867454570696) (lf 14965792788) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1117027414004498612) (lf 7748461248061741924360) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 46732801187861) (lf 774708756574732316) (lf 8117513259410799607882) (lf 46732801187861)) (node (lf 11953940559313576148996) (lf 9150593952646429409308) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15101305049) (lf 122609640030228) (lf 15101305049) (lf 15101305049)) (node (lf 16980599019) (lf 8117450174931155845132) (lf 16980599019) (lf 16980599019))) (node (node (lf 188431) (lf 981891932693938220) (lf 188431) (lf 188431)) (node (lf 13893197963) (lf 15033172052) (lf 13893197963) (lf 13893197963)) (node (lf 1908841) (lf 1044957721042681906) (lf 1908841) (lf 1908841)) (node (lf 3219847) (lf 972888576092618772) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483101701) (lf 3342663) (lf 1062977062656868388) (lf 2483101701)) (node (lf 1974445) (lf 1008923977362178134) (lf 1974445) (lf 1974445)) (node (lf 64327672045589) (lf 9298059835337991585850) (lf 64327672045589) (lf 64327672045589)) (node (lf 132507192107241) (lf 1062977070374420584) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11610988683) (lf 3539313) (lf 8707773031077955321912) (lf 11610988683)) (node (lf 171527639580724) (lf 100066027552796) (lf 171527639580724) (lf 171527639580724)) (node (lf 9224371956933029675210) (lf 1004418174752014344) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16577781975) (lf 8117513223126915891208) (lf 16577781975) (lf 16577781975))) (node (node (lf 1761431) (lf 1080953531236483100) (lf 8560280160873489334360) (lf 1761431)) (node (lf 127008023109831) (lf 98967723868206) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892581) (lf 122608700391460) (lf 1892581) (lf 1892581)) (node (lf 8389566557) (lf 8707908114877520871436) (lf 8389566557) (lf 8389566557))) (node (node (lf 1400995) (lf 878301994975412276) (lf 1400995) (lf 1400995)) (node (lf 1810573) (lf 138554572243056) (lf 1810573) (lf 1810573)) (node (lf 1117020816129425608) (lf 1099000916973879352) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3293453) (lf 1099008059235991572) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4764803079) (lf 3424597) (lf 7969822195638356869162) (lf 4764803079)) (node (lf 8929043885775664726162) (lf 7379400270195359711248) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 118211661586583) (lf 9298167929425630068808) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852679219) (lf 828737101985120264) (lf 7852679219) (lf 7852679219))) (node (node (lf 11745222795) (lf 3359103) (lf 8560181070686570725444) (lf 11745222795)) (node (lf 102816283967642) (lf 6641611578635998052380) (lf 102816283967642) (lf 102816283967642)) (node (lf 12839492374438441861204) (lf 882782499154460684) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 113643749955258445950812216) (lf 801717702841630732) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 3959660571) (lf 13423108168) (lf 3959660571) (lf 3959660571)) (node (lf 57730333745161) (lf 123157382692916) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315726437) (lf 1004396186532397094) (lf 7315726437) (lf 7315726437)) (node (lf 1056879) (lf 828753594659684372) (lf 1056879) (lf 1056879))) (node (node (lf 8486322024707295297670) (lf 837769597188259894) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1695945) (lf 8855337969871575646252) (lf 1695945) (lf 1695945)) (node (lf 15772246187) (lf 1099000917779185732) (lf 15772246187) (lf 15772246187)) (node (lf 3473695) (lf 1062942977795899428) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9740205138888510980100) (lf 3277149) (lf 7748515314347014651954) (lf 9740205138888510980100)) (node (lf 64325255864341) (lf 6641602564839673528336) (lf 64325255864341) (lf 64325255864341)) (node (lf 66526426865737) (lf 1135024762163740756) (lf 66526426865737) (lf 66526426865737)) (node (lf 68727597867061) (lf 1062924286098178056) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1187981) (lf 13087408144) (lf 9003002007648207601732) (lf 1187981)) (node (lf 516151) (lf 9150485866255372320796) (lf 516151) (lf 516151)) (node (lf 1826911) (lf 6375637012) (lf 1826911) (lf 1826911)) (node (lf 136904835801273) (lf 7969759128750899150860) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1946329101) (lf 16644333688) (lf 1946329101) (lf 1946329101)) (node (lf 128106595131529) (lf 136351925076026) (lf 128106595131529) (lf 128106595131529)) (node (lf 1099008067021611204) (lf 1099000915765919782) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 8658067569) (lf 945857082320945172) (lf 8658067569) (lf 8658067569))) (node (node (lf 24741897609229) (lf 981886984287633466) (lf 24741897609229) (lf 24741897609229)) (node (lf 102158438020456222141603906) (lf 9298167914032467279916) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175177957) (lf 972888576562495562) (lf 16175177957) (lf 16175177957)) (node (lf 3260715) (lf 990893079265738788) (lf 3260715) (lf 3260715)))))) (node (node (node (node (node (lf 90117) (lf 3457327) (lf 909834881834975268) (lf 90117)) (node (lf 3020201997) (lf 1080971125435793466) (lf 3020201997) (lf 3020201997)) (node (lf 133605361377491) (lf 9298059828740921819182) (lf 133605361377491) (lf 133605361377491)) (node (lf 15906676909) (lf 1044957722653294666) (lf 15906676909) (lf 15906676909))) (node (node (lf 13490004101) (lf 3408225) (lf 8560181060790966075442) (lf 13490004101)) (node (lf 134702591025331) (lf 8264916043329066860560) (lf 134702591025331) (lf 134702591025331)) (node (lf 12691900403601495457864) (lf 1135030259721961556) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 112434676557187077582258228) (lf 7231889363602151653384) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 3422724115) (lf 900827137522073616) (lf 8117513257211776352326) (lf 3422724115)) (node (lf 565315) (lf 8265069172313467502620) (lf 565315) (lf 565315)) (node (lf 1843423) (lf 97862910623764) (lf 1843423) (lf 1843423)) (node (lf 9445854497302006923448) (lf 9002812825677532119052) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 121506572230797) (lf 16912449603) (lf 121506572230797) (lf 121506572230797)) (node (lf 8560262138234951729288) (lf 119860189937736) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 6912794663) (lf 990885382885965866) (lf 6912794663) (lf 6912794663)) (node (lf 17249050873) (lf 1098979471933243412) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1335431) (lf 3178821) (lf 990907372917112868) (lf 1335431)) (node (lf 11745419407) (lf 1135020368882270286) (lf 11745419407) (lf 11745419407)) (node (lf 64327135158341) (lf 981883680853753908) (lf 64327135158341) (lf 64327135158341)) (node (lf 16040911023) (lf 1044957723592818776) (lf 16040911023) (lf 16040911023))) (node (node (lf 7453250302387237781643) (lf 3178861) (lf 7748515317645549535288) (lf 7453250302387237781643)) (node (lf 101717107957911) (lf 1008885487811330064) (lf 101717107957911) (lf 101717107957911)) (node (lf 67626072694859) (lf 74773166194696) (lf 67626072694859) (lf 67626072694859)) (node (lf 8121147495) (lf 9002839845076273135624) (lf 8121147495) (lf 8121147495))) (node (node (lf 83418980840616371454885892) (lf 837759151358033948) (lf 9003056054142271029322) (lf 83418980840616371454885892)) (node (lf 47834058006599) (lf 100067101294636) (lf 47834058006599) (lf 47834058006599)) (node (lf 876645) (lf 127550328922132) (lf 876645) (lf 876645)) (node (lf 16846250203) (lf 8707754992490189996044) (lf 16846250203) (lf 16846250203))) (node (node (lf 1237135) (lf 878301994572759086) (lf 1237135) (lf 1237135)) (node (lf 1810635) (lf 123159664394326) (lf 1810635) (lf 1810635)) (node (lf 108807751488355205487820872) (lf 1004411580903374904) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3293443) (lf 1062964968028782612) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483200005) (lf 3260747) (lf 7453313359374526644262) (lf 2483200005)) (node (lf 30240126951443) (lf 1008926176385433690) (lf 30240126951443) (lf 30240126951443)) (node (lf 48934106587207) (lf 7896134315027861192776) (lf 48934106587207) (lf 48934106587207)) (node (lf 16175177961) (lf 1099008066416705644) (lf 16175177961) (lf 16175177961))) (node (node (lf 95118293049477) (lf 3252619) (lf 8560262128882793775160) (lf 95118293049477)) (node (lf 16711622839) (lf 117658213859356) (lf 16711622839) (lf 16711622839)) (node (lf 1810525) (lf 1062924286098661384) (lf 1810525) (lf 1810525)) (node (lf 66528440393833) (lf 9003001974662858768392) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14429905047) (lf 13087637548) (lf 9003074076237361938520) (lf 14429905047)) (node (lf 8486466157489704943750) (lf 123156980039726) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925351) (lf 122609640030244) (lf 1925351) (lf 1925351)) (node (lf 141304224719085) (lf 101158828146708) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10773348927598900822020) (lf 900827139937992756) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1695823) (lf 7600869300864496861228) (lf 1695823) (lf 1695823)) (node (lf 7315742763) (lf 945863680263340100) (lf 7315742763) (lf 7315742763)) (node (lf 3490065) (lf 972868784883023908) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10134560903) (lf 3178841) (lf 8560172049193664806954) (lf 10134560903)) (node (lf 31339638579237) (lf 100065222246416) (lf 31339638579237) (lf 31339638579237)) (node (lf 9076798002144061472918) (lf 1008919572671791182) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16443662547) (lf 1044909887320129544) (lf 16443662547) (lf 16443662547))) (node (node (lf 7600842263877932630150) (lf 3506559) (lf 7969939303522319876164) (lf 7600842263877932630150)) (node (lf 3959857181) (lf 8855247889082935050268) (lf 3959857181) (lf 3959857181)) (node (lf 15101305051) (lf 945832893937762316) (lf 15101305051) (lf 15101305051)) (node (lf 136905775554777) (lf 972854491231846412) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 12550643867) (lf 1597524) (lf 12550643867) (lf 12550643867)) (node (lf 14564270279) (lf 113261912113206) (lf 14564270279) (lf 14564270279)) (node (lf 7315693637) (lf 1004411579695415334) (lf 7315693637) (lf 7315693637)) (node (lf 2105591) (lf 1062942977795899412) (lf 2105591) (lf 2105591))) (node (node (lf 90068884532266470469812234) (lf 963877534855512118) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1843401) (lf 981879282807242796) (lf 1843401) (lf 1843401)) (node (lf 68727060930605) (lf 972886377539240006) (lf 68727060930605) (lf 68727060930605)) (node (lf 3227941) (lf 945853783786012708) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 90119) (lf 3227955) (lf 1044942872669356068) (lf 90119)) (node (lf 11611234445) (lf 109964249694280) (lf 11611234445) (lf 11611234445)) (node (lf 1089990970954113218) (lf 7600896326860307644468) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7584211051) (lf 972892974609006674) (lf 7584211051) (lf 7584211051))) (node (node (lf 2885787659) (lf 3514795) (lf 8117513246216660074546) (lf 2885787659)) (node (lf 134152768102578) (lf 7379508356586416799760) (lf 134152768102578) (lf 134152768102578)) (node (lf 136903762043081) (lf 8855446081551400173658) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905641320629) (lf 7748434226463977652232) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 5570453523) (lf 981891930814890000) (lf 8560262136579375169606) (lf 5570453523)) (node (lf 1614019) (lf 1116978477548601372) (lf 1614019) (lf 1614019)) (node (lf 1843297) (lf 107758515421204) (lf 1843297) (lf 1843297)) (node (lf 8389615675) (lf 8117396131735627300876) (lf 8389615675) (lf 8389615675))) (node (node (lf 120956816408716) (lf 837764099630121004) (lf 120956816408716) (lf 120956816408716)) (node (lf 58829174300683) (lf 138551887888456) (lf 58829174300683) (lf 58829174300683)) (node (lf 15638257831) (lf 1004410480989077554) (lf 15638257831) (lf 15638257831)) (node (lf 17249018081) (lf 990899676335603732) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1597579) (lf 3293509) (lf 990910671452045348) (lf 1597579)) (node (lf 131403384938639) (lf 119859854393428) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327672078421) (lf 8265105214304626065460) (lf 64327672078421) (lf 64327672078421)) (node (lf 62129856946281) (lf 1044956066809110620) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 24740957921293) (lf 3342701) (lf 8707746009480191049784) (lf 24740957921293)) (node (lf 828762948696850582) (lf 8265123208911926280208) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 104576584825608357357895706) (lf 1004393985495842824) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 7986667575) (lf 8560172030501967134728) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838659603) (lf 89620667334684) (lf 8707836095766389784658) (lf 5838659603)) (node (lf 98531217821735768226848834) (lf 11543412780) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 942183) (lf 134155384815636) (lf 942183) (lf 942183)) (node (lf 2072701) (lf 8117540246923703418892) (lf 2072701) (lf 2072701))) (node (node (lf 6509830173) (lf 107214061338670) (lf 6509830173) (lf 6509830173)) (node (lf 15906463941) (lf 123159932829786) (lf 15906463941) (lf 15906463941)) (node (lf 132506789404873) (lf 972878680957845560) (lf 132506789404873) (lf 132506789404873)) (node (lf 3211529) (lf 1062968266563715092) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221568645) (lf 3440975) (lf 7969876236634862157862) (lf 13221568645)) (node (lf 102816619602099) (lf 1117015865977405536) (lf 102816619602099) (lf 102816619602099)) (node (lf 103367511432038939215151126) (lf 1008916274136907848) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17248952553) (lf 6789032397843495747592) (lf 17248952553) (lf 17248952553))) (node (node (lf 1171471) (lf 3473785) (lf 8707854095871248138296) (lf 1171471)) (node (lf 16711622837) (lf 136349911810076) (lf 16711622837) (lf 16711622837)) (node (lf 68725718605909) (lf 122604941901836) (lf 68725718605909) (lf 68725718605909)) (node (lf 66528306077785) (lf 828739301008375820) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14564139145) (lf 12080930868) (lf 14564139145) (lf 14564139145)) (node (lf 40136939708425) (lf 100067638165556) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990891) (lf 122610311200804) (lf 1990891) (lf 1990891)) (node (lf 1153060609606975724) (lf 115454224138260) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10847144907794593103878) (lf 981891933230809140) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12322920488879339913230) (lf 8264952087519248678956) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040960235) (lf 990899676537126980) (lf 16040960235) (lf 16040960235)) (node (lf 3293461) (lf 828755793682972708) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13355835527) (lf 3342681) (lf 8117540263416377835562) (lf 13355835527)) (node (lf 29140480991253) (lf 9664364560) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106603593) (lf 9150548944137946316878) (lf 48934106603593) (lf 48934106603593)) (node (lf 16846315731) (lf 828737101985251336) (lf 16846315731) (lf 16846315731))) (node (node (lf 1224996691971784716) (lf 107214866432035) (lf 9002956971651933814852) (lf 1224996691971784716)) (node (lf 8389091357) (lf 9150422815860589019164) (lf 8389091357) (lf 8389091357)) (node (lf 14832853149) (lf 990868890211549196) (lf 14832853149) (lf 14832853149)) (node (lf 141303956283625) (lf 1098955282677268492) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12550627467) (lf 15033172003) (lf 12550627467) (lf 12550627467)) (node (lf 119310502125705) (lf 131953610063926) (lf 119310502125705) (lf 119310502125705)) (node (lf 6778560549) (lf 972868785353195558) (lf 6778560549) (lf 6778560549)) (node (lf 2056431) (lf 945853783786012692) (lf 2056431) (lf 2056431))) (node (node (lf 6862972516324592599178) (lf 900822190994817082) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1843345) (lf 8043744281021662281772) (lf 1843345) (lf 1843345)) (node (lf 13429788191944845590572) (lf 1044943972181205062) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3162407) (lf 1062947375842476068) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 990900775847247908) (lf 77978150488493595035746308)) (node (lf 129753983303820) (lf 1080973874818842696) (lf 129753983303820) (lf 129753983303820)) (node (lf 8929206034056095482002) (lf 7896107282434980642868) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7449731119) (lf 1044950569250971730) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403029131) (lf 3260771) (lf 9002983983354093436978) (lf 10403029131)) (node (lf 31339772796967) (lf 9297969740255699828752) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101272265) (lf 9298240000213807661152) (lf 15101272265) (lf 15101272265)) (node (lf 1135043461982863588) (lf 7231952413996934955016) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14161240211) (lf 10940022812) (lf 8707908146763358076998) (lf 14161240211)) (node (lf 1613893) (lf 9150566931048665137180) (lf 1613893) (lf 1613893)) (node (lf 106390194929471084095537184) (lf 111057050353684) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8255266875) (lf 7305793435686459179020) (lf 8255266875) (lf 8255266875))) (node (node (lf 270351) (lf 963864889196724268) (lf 270351) (lf 270351)) (node (lf 12175328519691862294538) (lf 138552290541646) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16577781927) (lf 1004421476105519154) (lf 16577781927) (lf 16577781927)) (node (lf 3162371) (lf 990900775847247892) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1089541) (lf 3227975) (lf 1044956066809085988) (lf 1089541)) (node (lf 1974447) (lf 136352529055828) (lf 1974447) (lf 1974447)) (node (lf 64327403610133) (lf 9298167918430513791028) (lf 64327403610133) (lf 64327403610133)) (node (lf 1657395039200723052) (lf 1098999263142862940) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 86321394720907) (lf 3457393) (lf 7969903268128231079992) (lf 86321394720907)) (node (lf 1107986125593821334) (lf 94568469331996) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 138003407855819) (lf 891787499385962504) (lf 138003407855819) (lf 138003407855819)) (node (lf 16712130743) (lf 8117459179931387346952) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237139) (lf 981891931620196380) (lf 8707908153360427843666) (lf 1237139)) (node (lf 98531217821735768159698950) (lf 131952938975276) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 942147) (lf 122607492284452) (lf 942147) (lf 942147)) (node (lf 8389615725) (lf 8560280119092047478796) (lf 8389615725) (lf 8389615725))) (node (node (lf 352291) (lf 1080971124630487086) (lf 352291) (lf 352291)) (node (lf 1941701) (lf 136354475212896) (lf 1941701) (lf 1941701)) (node (lf 9150666052579048063176) (lf 1044936275599810616) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3178765) (lf 1098999263142838292) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1006706695) (lf 3227987) (lf 8560280133385698639910) (lf 1006706695)) (node (lf 133603213615283) (lf 85771570872336) (lf 133603213615283) (lf 133603213615283)) (node (lf 119311441748119) (lf 8265105225299742343240) (lf 119311441748119) (lf 119311441748119)) (node (lf 1990771) (lf 8707493781512778776584) (lf 1990771) (lf 1990771))) (node (node (lf 5301739535) (lf 3375485) (lf 9003074058645175894072) (lf 5301739535)) (node (lf 102816351084699) (lf 8043555121041219354652) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555767837) (lf 765688908842614796) (lf 53332555767837) (lf 53332555767837)) (node (lf 66527500640313) (lf 1098955282677137420) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 118759605059720) (lf 12483584058) (lf 118759605059720) (lf 118759605059720)) (node (lf 57730333745221) (lf 12080283700) (lf 57730333745221) (lf 57730333745221)) (node (lf 1990819) (lf 129757338239012) (lf 1990819) (lf 1990819)) (node (lf 1153060609204256988) (lf 129749620129812) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1035927981531652258) (lf 1080971125033140276) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 13893165199) (lf 900814489111822380) (lf 13893165199) (lf 13893165199)) (node (lf 16040943787) (lf 1062957271447494724) (lf 16040943787) (lf 16040943787)) (node (lf 3359007) (lf 972870983906312228) (lf 3359007) (lf 3359007)))) (node (node (node (lf 7305658333200028598407) (lf 3539291) (lf 8707908131370195288106) (lf 7305658333200028598407)) (node (lf 3825639445) (lf 131951059927056) (lf 3825639445) (lf 3825639445)) (node (lf 66526426882121) (lf 1008923970718318676) (lf 66526426882121) (lf 66526426882121)) (node (lf 66528306159701) (lf 972852292208590856) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1187983) (lf 123158389325859) (lf 9002983993249698086980) (lf 1187983)) (node (lf 8388976669) (lf 8043681221830785957916) (lf 8388976669) (lf 8388976669)) (node (lf 139103322218653) (lf 1062926485121916940) (lf 139103322218653) (lf 139103322218653)) (node (lf 136905641107641) (lf 6789167508031340363788) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1286173) (lf 16107462768) (lf 1286173) (lf 1286173)) (node (lf 13490495625) (lf 113262180548666) (lf 13490495625) (lf 13490495625)) (node (lf 16443613413) (lf 1044926379995160614) (lf 16443613413) (lf 16443613413)) (node (lf 1958111) (lf 882806686598234132) (lf 1958111) (lf 1958111))) (node (node (lf 8633913991695749628042) (lf 107214866645050) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 50033618231379) (lf 9298140892434703007788) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980484331) (lf 1098987168514957382) (lf 16980484331) (lf 16980484331)) (node (lf 3326247) (lf 909828284765110308) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335429) (lf 3326265) (lf 972888576092618788) (lf 1335429)) (node (lf 11142328850567594819598) (lf 963883583041880142) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48933972369429) (lf 9298059832039456702516) (lf 48933972369429) (lf 48933972369429)) (node (lf 16175194287) (lf 1099000918718709842) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624270987) (lf 3211625) (lf 9003056040948131495986) (lf 13624270987)) (node (lf 65424633258023) (lf 9150485859658302554128) (lf 65424633258023) (lf 65424633258023)) (node (lf 1794139) (lf 122606687084582) (lf 1794139) (lf 1794139)) (node (lf 1135041812513980596) (lf 7969822176946659196936) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10182836931262867980292) (lf 878297595318222876) (lf 9002956974950468698186) (lf 10182836931262867980292)) (node (lf 97926681115941660810297348) (lf 9298167905236374257692) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 17248821469) (lf 118753631862804) (lf 17248821469) (lf 17248821469)) (node (lf 16980599003) (lf 8560172032700990390284) (lf 16980599003) (lf 16980599003))) (node (node (lf 86441664369572614215221262) (lf 1008900885470511148) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15772377291) (lf 16107044948) (lf 15772377291) (lf 15772377291)) (node (lf 66528037642343) (lf 1099000916571226162) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227907) (lf 1098989367538040852) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630585349) (lf 3424585) (lf 1099005860212703268) (lf 4630585349)) (node (lf 1974417) (lf 1080981571400237142) (lf 1974417) (lf 1974417)) (node (lf 64327135043605) (lf 9298086856935755857978) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175194349) (lf 1099005860212703295) (lf 16175194349) (lf 16175194349))) (node (node (lf 86321394720901) (lf 3195253) (lf 7969939296925250109496) (lf 86321394720901)) (node (lf 1405189058262908980) (lf 102265050841116) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 8191345281055680184474) (lf 972852292678778888) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16577781943) (lf 8560235080896750436360) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159251) (lf 1080971123422527516) (lf 8707854113463434182744) (lf 12282159251)) (node (lf 8486466157489772093634) (lf 100067235512366) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1925349) (lf 108858027065380) (lf 1925349) (lf 1925349)) (node (lf 8389501021) (lf 9003056020057410568204) (lf 8389501021) (lf 8389501021))) (node (node (lf 1466531) (lf 837768497676632116) (lf 1466531) (lf 1466531)) (node (lf 1941645) (lf 138555109113976) (lf 1941645) (lf 1941645)) (node (lf 1117024664621465800) (lf 891820484734795844) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3326221) (lf 765703198936973348) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4764852231) (lf 3408215) (lf 8707691958588081111082) (lf 4764852231)) (node (lf 8929061900174174208146) (lf 7895909104260166680592) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 135804116164759) (lf 9150666034429723279432) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986896979) (lf 882780298318872584) (lf 7986896979) (lf 7986896979))) (node (node (lf 13892706443) (lf 3383707) (lf 8707755023276515573828) (lf 13892706443)) (node (lf 137451504287914) (lf 7379481341585722294300) (lf 137451504287914) (lf 137451504287914)) (node (lf 12839366271999406669852) (lf 1004410478438940684) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 113643491687329514818043960) (lf 828739301008506892) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 6107144219) (lf 13422362691) (lf 6107144219) (lf 6107144219)) (node (lf 12101532535098123534344) (lf 131953475846196) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7852597349) (lf 1004400584578973734) (lf 7852597349) (lf 7852597349)) (node (lf 1007727) (lf 882796790993436692) (lf 1007727) (lf 1007727))) (node (node (lf 1400875) (lf 878304194132918326) (lf 1400875) (lf 1400875)) (node (lf 1843407) (lf 9150485875051465343020) (lf 1843407) (lf 1843407)) (node (lf 1941613) (lf 909835982755938374) (lf 1941613) (lf 1941613)) (node (lf 3490079) (lf 828760191729549348) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9740205138888510980100) (lf 3293533) (lf 7969876243231931924530) (lf 9740205138888510980100)) (node (lf 3557072917) (lf 6715389541134645952528) (lf 3557072917) (lf 3557072917)) (node (lf 66526963769417) (lf 1008926169741606996) (lf 66526963769417) (lf 66526963769417)) (node (lf 66528306045013) (lf 1098953083654012936) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1187977) (lf 878297594512916496) (lf 8707908145663846449220) (lf 1187977)) (node (lf 516143) (lf 9298059818845317169180) (lf 516143) (lf 516143)) (node (lf 794719) (lf 14965571604) (lf 794719) (lf 794719)) (node (lf 9445854497302812360920) (lf 8117333081340843999244) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 51129237020685) (lf 16643981379) (lf 51129237020685) (lf 51129237020685)) (node (lf 15638143177) (lf 138550948364346) (lf 15638143177) (lf 15638143177)) (node (lf 1892455) (lf 882798991828877354) (lf 1892455) (lf 1892455)) (node (lf 8658067553) (lf 972878680487821332) (lf 8658067553) (lf 8658067553))) (node (node (lf 59926403964965) (lf 981891933633462330) (lf 59926403964965) (lf 59926403964965)) (node (lf 102157552558725185994768402) (lf 9298276000423524368428) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16980517101) (lf 1004421477716131914) (lf 16980517101) (lf 16980517101)) (node (lf 3309867) (lf 1044936275599491108) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 155653) (lf 3506479) (lf 945863679390810148) (lf 155653)) (node (lf 7315234853) (lf 1135009371618508858) (lf 7315234853) (lf 7315234853)) (node (lf 120410953375891) (lf 7896134300734210031662) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980484269) (lf 1062960569982378058) (lf 16980484269) (lf 16980484269))) (node (node (lf 13490069641) (lf 3440993) (lf 9002902918560800620594) (lf 13490069641)) (node (lf 12349513906) (lf 7379481334988652527632) (lf 12349513906) (lf 12349513906)) (node (lf 12691900407449987498056) (lf 1135043453861691476) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 112434528969722038816768052) (lf 7305676339897124077576) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 5570207763) (lf 927848735286345744) (lf 8560235114981610897478) (lf 5570207763)) (node (lf 581699) (lf 963856087936303132) (lf 581699) (lf 581699)) (node (lf 1827035) (lf 122607492284436) (lf 1827035) (lf 1827035)) (node (lf 9445854496202495295672) (lf 7231952416195958210572) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10537353356) (lf 16913031292) (lf 10537353356) (lf 10537353356)) (node (lf 1663051) (lf 123158724870216) (lf 1663051) (lf 1663051)) (node (lf 16040927463) (lf 1004423674591936554) (lf 16040927463) (lf 16040927463)) (node (lf 17249050865) (lf 891820483057057812) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1597575) (lf 3195205) (lf 1044950569250865188) (lf 1597575)) (node (lf 16040452263) (lf 117653516222531) (lf 16040452263) (lf 16040452263)) (node (lf 46734814781461) (lf 1008905279020630068) (lf 46734814781461) (lf 46734814781461)) (node (lf 16040714415) (lf 1062968266563772504) (lf 16040714415) (lf 16040714415))) (node (node (lf 1155085) (lf 3244397) (lf 7969876246530466807864) (lf 1155085)) (node (lf 135802102669491) (lf 1116971880478834704) (lf 135802102669491) (lf 135802102669491)) (node (lf 50033349713947) (lf 122604673466376) (lf 50033349713947) (lf 50033349713947)) (node (lf 8121147479) (lf 7748515291257270468616) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182981059645553156100) (lf 878304192388087836) (lf 9003074068540780544074) (lf 10182981059645553156100)) (node (lf 56630151028807) (lf 102266124582956) (lf 56630151028807) (lf 56630151028807)) (node (lf 942181) (lf 127558314950676) (lf 942181) (lf 942181)) (node (lf 16846250171) (lf 9002902897670079692812) (lf 16846250171) (lf 16846250171))) (node (node (lf 1826967) (lf 878304193596047406) (lf 1826967) (lf 1826967)) (node (lf 1941707) (lf 131955757547606) (lf 1941707) (lf 1941707)) (node (lf 13282196226605860044900) (lf 909828286174543928) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3318163) (lf 1098993765584617492) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 3293515) (lf 7748461264554416341030) (lf 4630683653)) (node (lf 63225610018867) (lf 1080983770423492698) (lf 63225610018867) (lf 63225610018867)) (node (lf 65426915254355) (lf 8043708267617806041160) (lf 65426915254355) (lf 65426915254355)) (node (lf 16175177961) (lf 630578715964833800) (lf 16175177961) (lf 16175177961))) (node (node (lf 10537246853) (lf 3375481) (lf 8707836081472738623544) (lf 10537246853)) (node (lf 16711622839) (lf 119857237147676) (lf 16711622839) (lf 16711622839)) (node (lf 53332555817045) (lf 1098953083654496264) (lf 53332555817045) (lf 53332555817045)) (node (lf 66528440295513) (lf 8707908112678497615880) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12416376969) (lf 11678277678) (lf 9003056064037875679324) (lf 12416376969)) (node (lf 1646665) (lf 131953073193006) (lf 1646665) (lf 1646665)) (node (lf 1990887) (lf 118753631862820) (lf 1990887) (lf 1990887)) (node (lf 141304224719069) (lf 107756703219732) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 88255274414894044026257412) (lf 927848737702264884) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 61028197556295) (lf 810742496564248620) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449960523) (lf 1004418178778546244) (lf 7449960523) (lf 7449960523)) (node (lf 3522833) (lf 990883183660941348) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11208302727) (lf 3211609) (lf 8707746001783609655338) (lf 11208302727)) (node (lf 3557187621) (lf 102264245534736) (lf 3557187621) (lf 3557187621)) (node (lf 9076798001593970114710) (lf 1117005965339295822) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443662515) (lf 1098953083653881864) (lf 16443662515) (lf 16443662515))) (node (node (lf 1187857) (lf 3539327) (lf 8117513256112264724548) (lf 1187857)) (node (lf 8389091381) (lf 9297969746852769595420) (lf 8389091381) (lf 8389091381)) (node (lf 139103322218715) (lf 1004418175020449804) (lf 139103322218715) (lf 139103322218715)) (node (lf 136905775456473) (lf 990868890009763852) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14698127515) (lf 14362894422) (lf 14698127515) (lf 14698127515)) (node (lf 15638012103) (lf 12214501430) (lf 15638012103) (lf 15638012103)) (node (lf 7315693605) (lf 909818390569893926) (lf 7315693605) (lf 7315693605)) (node (lf 2105583) (lf 1098971775351734292) (lf 2105583) (lf 2105583))) (node (node (lf 102815948431499) (lf 981891933365026870) (lf 102815948431499) (lf 102815948431499)) (node (lf 1974473) (lf 1008900880974118956) (lf 1974473) (lf 1974473)) (node (lf 13429788193594314408036) (lf 1004421477447696454) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3260709) (lf 972875381952888868) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 155655) (lf 3277107) (lf 1062957271447273508) (lf 155655)) (node (lf 15906218155) (lf 963880284506996808) (lf 15906218155) (lf 15906218155)) (node (lf 981902380672499858) (lf 837768492375031860) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7584211047) (lf 1004421478253002834) (lf 7584211047) (lf 7584211047))) (node (node (lf 5033271307) (lf 3539297) (lf 8560235103986494619698) (lf 5033271307)) (node (lf 16376045746) (lf 810727103401459728) (lf 16376045746) (lf 16376045746)) (node (lf 14564384969) (lf 9150593986731289870426) (lf 14564384969) (lf 14564384969)) (node (lf 139104933028021) (lf 8117369107938839773192) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12013723795) (lf 1008913528579162128) (lf 9002983994349209714758) (lf 12013723795)) (node (lf 1630403) (lf 1134992876326518812) (lf 1630403) (lf 1630403)) (node (lf 70925010313249) (lf 122608700391444) (lf 70925010313249) (lf 70925010313249)) (node (lf 8255332443) (lf 8560117989505461846028) (lf 8255332443) (lf 8255332443))) (node (node (lf 14765236364) (lf 900814494413422636) (lf 14765236364) (lf 14765236364)) (node (lf 12175328519692063694914) (lf 13825114190) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040911047) (lf 1004411580500721714) (lf 16040911047) (lf 16040911047)) (node (lf 2105593) (lf 1044942872669356052) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1335443) (lf 3342661) (lf 1044953867785797668) (lf 1335443)) (node (lf 1071952929991475342) (lf 123156241842260) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 51133264076821) (lf 8855401024664405458996) (lf 51133264076821) (lf 51133264076821)) (node (lf 70926084186217) (lf 1044957723861254236) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9887580933094851559428) (lf 3285391) (lf 9002893914660080746552) (lf 9887580933094851559428)) (node (lf 1107986675685277862) (lf 9298140877041540218896) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 121510733439179) (lf 828737104602660872) (lf 121510733439179) (lf 121510733439179)) (node (lf 16712130803) (lf 8707745983091911983112) (lf 16712130803) (lf 16712130803))) (node (node (lf 3691175943) (lf 107212853379100) (lf 9002984000946279481426) (lf 3691175943)) (node (lf 98530627489893313900199942) (lf 117659287601196) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 942187) (lf 122606686879780) (lf 942187) (lf 942187)) (node (lf 68727732084845) (lf 8560262104693537964044) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 6509830161) (lf 963877534318641198) (lf 6509830161) (lf 6509830161)) (node (lf 13624713357) (lf 131956025983066) (lf 13624713357) (lf 13624713357)) (node (lf 136904835915977) (lf 1004421476508172344) (lf 136904835915977) (lf 136904835915977)) (node (lf 3227913) (lf 1098997064119549972) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221601413) (lf 3457359) (lf 8117450189224807006246) (lf 13221601413)) (node (lf 100617462112403) (lf 1135030264486920288) (lf 100617462112403) (lf 100617462112403)) (node (lf 103367511432038939215052822) (lf 1117002666804412488) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17248952553) (lf 7231754255613330292744) (lf 17248952553) (lf 17248952553))) (node (node (lf 1140973579) (lf 3506553) (lf 9003002001051137835064) (lf 1140973579)) (node (lf 2039993) (lf 138548935098396) (lf 2039993) (lf 2039993)) (node (lf 51133398294557) (lf 76972189581324) (lf 51133398294557) (lf 51133398294557)) (node (lf 66528306077753) (lf 882782497342128140) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12349259912) (lf 12080144436) (lf 12349259912) (lf 12349259912)) (node (lf 57730333745223) (lf 102266661453876) (lf 57730333745223) (lf 57730333745223)) (node (lf 1925315) (lf 127550328922148) (lf 1925315) (lf 1925315)) (node (lf 1153060609606975708) (lf 118753161674772) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10847144912192639614982) (lf 1008905283517022260) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13893198023) (lf 8855247897879028072492) (lf 13893198023) (lf 13893198023)) (node (lf 16846266603) (lf 1004423676336767044) (lf 16846266603) (lf 16846266603)) (node (lf 3326229) (lf 882798990016725028) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11208417415) (lf 3359067) (lf 8707836073776157229098) (lf 11208417415)) (node (lf 64324987412517) (lf 117657408552976) (lf 64324987412517) (lf 64324987412517)) (node (lf 66526426882133) (lf 8265123242996786741326) (lf 66526426882133) (lf 66526426882133)) (node (lf 16846315699) (lf 882780298319003656) (lf 16846315699) (lf 16846315699))) (node (node (lf 1224996691971784712) (lf 13086916643) (lf 8117540277710028996676) (lf 1224996691971784712)) (node (lf 3557138461) (lf 7600959364060951412764) (lf 3557138461) (lf 3557138461)) (node (lf 139103053766813) (lf 1004423672578670604) (lf 139103053766813) (lf 139103053766813)) (node (lf 141303956283609) (lf 6272640659568023879692) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14698111115) (lf 15033720928) (lf 14698111115) (lf 14698111115)) (node (lf 128106595147913) (lf 136351656640566) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906709733) (lf 1004421475300212774) (lf 15906709733) (lf 15906709733)) (node (lf 2056415) (lf 972875381952888852) (lf 2056415) (lf 2056415))) (node (node (lf 8633913991695816810658) (lf 900827140340645946) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1974417) (lf 8265105209906579554348) (lf 1974417) (lf 1974417)) (node (lf 13429788193594314358828) (lf 1044957722384859206) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3211559) (lf 1098976173398310948) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1106053) (lf 3473719) (lf 1044943972181000228) (lf 1106053)) (node (lf 1433647) (lf 1117002671837872200) (lf 1433647) (lf 1433647)) (node (lf 51133264076883) (lf 8043681235024925491252) (lf 51133264076883) (lf 51133264076883)) (node (lf 16175194347) (lf 1044957723190165586) (lf 16175194347) (lf 16175194347))) (node (node (lf 11476770955) (lf 3309923) (lf 8560280139982768406578) (lf 11476770955)) (node (lf 31339772698647) (lf 7896026197850478526480) (lf 31339772698647) (lf 31339772698647)) (node (lf 16711950553) (lf 9298276029010826690656) (lf 16711950553) (lf 16711950553)) (node (lf 9298276040563618513076) (lf 7305739390291907379208) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14161436819) (lf 10469531676) (lf 9003056051943247773766) (lf 14161436819)) (node (lf 11953940565910847266882) (lf 9298140883638609985564) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 12987084341976450695200) (lf 122609103093780) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8255135803) (lf 7748515293456293724172) (lf 8255135803) (lf 8255135803))) (node (node (lf 221207) (lf 963877534184423468) (lf 221207) (lf 221207)) (node (lf 99740291233317385788735498) (lf 14362001492) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15503777959) (lf 1004423675128807474) (lf 15503777959) (lf 15503777959)) (node (lf 3187075) (lf 1044943972181000212) (lf 3187075) (lf 3187075)))) (node (node (node (lf 872488965) (lf 3260743) (lf 1062970465587003428) (lf 872488965)) (node (lf 16174669969) (lf 138551552344148) (lf 16174669969) (lf 16174669969)) (node (lf 64327672045637) (lf 9298239976024551850036) (lf 64327672045637) (lf 64327672045637)) (node (lf 1657395039200723048) (lf 1099000919389798492) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 95118293049483) (lf 3482023) (lf 8117477220718175928376) (lf 95118293049483)) (node (lf 1515577) (lf 95667980976156) (lf 1515577) (lf 1515577)) (node (lf 120410684874907) (lf 1004411577682149384) (lf 120410684874907) (lf 120410684874907)) (node (lf 16577880279) (lf 8707754990291166740488) (lf 16577880279) (lf 16577880279))) (node (node (lf 1237127) (lf 1008895937198424092) (lf 9003056058540317540434) (lf 1237127)) (node (lf 118211393167559) (lf 136350985551916) (lf 118211393167559) (lf 118211393167559)) (node (lf 942115) (lf 122607894986788) (lf 942115) (lf 942115)) (node (lf 68727329366109) (lf 8707854071681992327180) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 417827) (lf 1116999921649516590) (lf 417827) (lf 417827)) (node (lf 1613965) (lf 138553498501216) (lf 1613965) (lf 1613965)) (node (lf 1117024664621465828) (lf 1062950674377728056) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3244301) (lf 1062977062656868372) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1543577607) (lf 3277139) (lf 9003074048749571244070) (lf 1543577607)) (node (lf 6863008549520194945170) (lf 6641530507245635469328) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804250415303) (lf 8265123239698251857992) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986913395) (lf 74769206771720) (lf 7986913395) (lf 7986913395))) (node (node (lf 5301985295) (lf 3391869) (lf 7969885260326791331908) (lf 5301985295)) (node (lf 138001260109979) (lf 8264916049926136627228) (lf 138001260109979) (lf 138001260109979)) (node (lf 68725987057693) (lf 1004400582834143244) (lf 68725987057693) (lf 68725987057693)) (node (lf 113643749955258445950943320) (lf 747674506507878412) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14497022088) (lf 13087752250) (lf 14497022088) (lf 14497022088)) (node (lf 48933166948361) (lf 117659824472116) (lf 48933166948361) (lf 48933166948361)) (node (lf 8929278100447367282850) (lf 134148203995172) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1056891) (lf 134148203511828) (lf 1056891) (lf 1056891))) (node (node (lf 1035923583015338118) (lf 1135006073083625524) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040714383) (lf 7896107278036934131756) (lf 16040714383) (lf 16040714383)) (node (lf 16846250187) (lf 1062972120760156228) (lf 16846250187) (lf 16846250187)) (node (lf 3408159) (lf 990885382684229668) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1122313) (lf 3178845) (lf 7969822200036403380274) (lf 1122313)) (node (lf 7852204085) (lf 136349106503696) (lf 7852204085) (lf 7852204085)) (node (lf 53332287332425) (lf 1080981565829988436) (lf 53332287332425) (lf 53332287332425)) (node (lf 68727329415221) (lf 990866690986508296) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 9731940489) (lf 878287698908119056) (lf 8560280149878373056580) (lf 9731940489)) (node (lf 1423205655460020252) (lf 8265042150715703230492) (lf 1423205655460020252) (lf 1423205655460020252)) (node (lf 16980353181) (lf 1098955282677751820) (lf 16980353181) (lf 16980353181)) (node (lf 141303956185305) (lf 7231889365801174908940) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 18143888187405) (lf 16107724912) (lf 18143888187405) (lf 18143888187405)) (node (lf 128107668906181) (lf 123157785346106) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906676933) (lf 1062940778773078054) (lf 15906676933) (lf 15906676933)) (node (lf 1153058960071049438) (lf 891813885987192852) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 1417261) (lf 963872585778118714) (lf 1417261) (lf 1417261)) (node (lf 63227757764691) (lf 8855446056262632734764) (lf 63227757764691) (lf 63227757764691)) (node (lf 15906726061) (lf 1099000917913403462) (lf 15906726061) (lf 15906726061)) (node (lf 3162411) (lf 945857082320945188) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1597573) (lf 3277117) (lf 1044946171204288548) (lf 1597573)) (node (lf 11745452199) (lf 981897981551394894) (lf 11745452199) (lf 11745452199)) (node (lf 51132995625029) (lf 927840484922605620) (lf 51132995625029) (lf 51132995625029)) (node (lf 16040943823) (lf 990910671653404760) (lf 16040943823) (lf 16040943823))) (node (node (lf 11476885643) (lf 3228009) (lf 9003074055346641010738) (lf 11476885643)) (node (lf 93696104730989123407855638) (lf 9298059812248247402512) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398278219) (lf 122608834625599) (lf 51133398278219) (lf 51133398278219)) (node (lf 1135043461982748852) (lf 8117396129536604045320) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 10182981046450943836164) (lf 810737553593761820) (lf 8560262138778398425162) (lf 10182981046450943836164)) (node (lf 11953940565910645915652) (lf 9298275991627431346204) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 17248821465) (lf 122610042732564) (lf 17248821465) (lf 17248821465)) (node (lf 16980598971) (lf 8707745985290935238668) (lf 16980598971) (lf 16980598971))) (node (node (lf 1269911) (lf 1008913530458210348) (lf 1269911) (lf 1269911)) (node (lf 14698504331) (lf 16643981396) (lf 14698504331) (lf 14698504331)) (node (lf 66527500755017) (lf 882806688410271800) (lf 66527500755017) (lf 66527500755017)) (node (lf 3252619) (lf 972892974139195412) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1409392645) (lf 3162443) (lf 1099008059235991588) (lf 1409392645)) (node (lf 131953073684624) (lf 1117010368419266646) (lf 131953073684624) (lf 131953073684624)) (node (lf 102762974726248130400632900) (lf 1116994970223018042) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16175194345) (lf 1099005860212703327) (lf 16175194345) (lf 16175194345))) (node (node (lf 95118293082253) (lf 3277173) (lf 8117513249515194957880) (lf 95118293082253)) (node (lf 12416639157) (lf 109961632350236) (lf 12416639157) (lf 12416639157)) (node (lf 9224371956933029675162) (lf 990866691188293640) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16577650871) (lf 9002956938666584981512) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429642899) (lf 1135014318951071772) (lf 9003002018643323879512) (lf 14429642899)) (node (lf 7896134315035445444742) (lf 102266258800686) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1990885) (lf 122608834625572) (lf 1990885) (lf 1990885)) (node (lf 114852675792889672658419804) (lf 9003074034455920082956) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10773132750418740527108) (lf 878304193998700596) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15906611397) (lf 6715425585324827770924) (lf 15906611397) (lf 15906611397)) (node (lf 1117024664621449416) (lf 1004411581708681284) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3375377) (lf 801731996492808228) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4764917767) (lf 3424599) (lf 7305793452179133595690) (lf 4764917767)) (node (lf 8929061901273685835922) (lf 94567664025616) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798002144061571270) (lf 9298276015816687157320) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7718199347) (lf 891787497707831304) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745222791) (lf 3408255) (lf 9002902928456405270596) (lf 11745222791)) (node (lf 137451504287898) (lf 7379508363183486566428) (lf 137451504287898) (lf 137451504287898)) (node (lf 12839492374438441861148) (lf 891789698409218060) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 113643749955258445145505848) (lf 882782497342259212) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 6107389979) (lf 13423370312) (lf 6107389979) (lf 6107389979)) (node (lf 13490512069) (lf 136351522422836) (lf 13490512069) (lf 13490512069)) (node (lf 7047258181) (lf 1004403883113906214) (lf 7047258181) (lf 7047258181)) (node (lf 974959) (lf 1044926379994693652) (lf 974959) (lf 974959))) (node (node (lf 32438747504683) (lf 900827140072210486) (lf 32438747504683) (lf 32438747504683)) (node (lf 1974479) (lf 9298059827641410191404) (lf 1974479) (lf 1974479)) (node (lf 68727060930667) (lf 1004413780866187334) (lf 68727060930667) (lf 68727060930667)) (node (lf 3522847) (lf 882803388063301668) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1188989884648439812) (lf 3342685) (lf 8560172053591711318066) (lf 1188989884648439812)) (node (lf 7852171301) (lf 6862963493724590800912) (lf 7852171301) (lf 7852171301)) (node (lf 103972048137830297584173128) (lf 1117012562409111636) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 66528305913909) (lf 6789149491433807593480) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1204243) (lf 878300893047848976) (lf 9003056050843736145988) (lf 1204243)) (node (lf 2105529) (lf 927827290783072284) (lf 2105529) (lf 2105529)) (node (lf 778331) (lf 91265840758804) (lf 778331) (lf 778331)) (node (lf 9445854497302812360888) (lf 8560054939110678544396) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6241361941) (lf 16644595832) (lf 6241361941) (lf 6241361941)) (node (lf 14564270217) (lf 113263120072776) (lf 14564270217) (lf 14564270217)) (node (lf 7986815079) (lf 1004410480452206634) (lf 7986815079) (lf 7986815079)) (node (lf 8658034801) (lf 990893079265738772) (lf 8658034801) (lf 8658034801))) (node (node (lf 3020251149) (lf 1008908582051905594) (lf 3020251149) (lf 3020251149)) (node (lf 102158438002440724053245970) (lf 7379508373079091216430) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175177901) (lf 990902975072010314) (lf 16175177901) (lf 16175177901)) (node (lf 3326251) (lf 1062950674377408548) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 286725) (lf 3522863) (lf 972885277557686308) (lf 286725)) (node (lf 59926403915789) (lf 1135014320964337722) (lf 59926403915789) (lf 59926403915789)) (node (lf 133605092909203) (lf 819754093865517108) (lf 133605092909203) (lf 133605092909203)) (node (lf 9298240007368016167084) (lf 1098989367538212938) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 900799099506311300) (lf 3473761) (lf 9002920932959310135346) (lf 900799099506311300)) (node (lf 134152768102578) (lf 6715425569931664982032) (lf 134152768102578) (lf 134152768102578)) (node (lf 136904298930391) (lf 8265123247394833252438) (lf 136904298930391) (lf 136904298930391)) (node (lf 112434676543674628493180980) (lf 8560054936911655288840) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 5570224147) (lf 107212048072720) (lf 9002956972751445442630) (lf 5570224147)) (node (lf 614467) (lf 981870486714220572) (lf 614467) (lf 614467)) (node (lf 1827031) (lf 101161445556244) (lf 1827031) (lf 1827031)) (node (lf 2056315) (lf 7748461250260765179916) (lf 2056315) (lf 2056315))) (node (node (lf 120956816408716) (lf 810742501865848876) (lf 120956816408716) (lf 120956816408716)) (node (lf 58829979639883) (lf 131954818023496) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577798375) (lf 1062972119015325738) (lf 16577798375) (lf 16577798375)) (node (lf 17249050849) (lf 945863679390810132) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1204363) (lf 3227973) (lf 1062964968028782628) (lf 1204363)) (node (lf 16040452239) (lf 117660831105108) (lf 16040452239) (lf 16040452239)) (node (lf 64327135158293) (lf 1080962874132299828) (lf 64327135158293) (lf 64327135158293)) (node (lf 8855513644349823500462) (lf 1098997064119607384) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 15944059559947) (lf 3260781) (lf 8117450199120411656248) (lf 15944059559947)) (node (lf 135802102669479) (lf 1134986279256752144) (lf 135802102669479) (lf 135802102669479)) (node (lf 104575551798932480008470554) (lf 74773166325768) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8121147447) (lf 7969876220142187741192) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237015) (lf 900827138327379996) (lf 8117540285406610391122) (lf 1237015)) (node (lf 56630687948871) (lf 109962706092076) (lf 56630687948871) (lf 56630687948871)) (node (lf 827459) (lf 129749620613140) (lf 827459) (lf 827459)) (node (lf 16846119099) (lf 8117513225325939146764) (lf 16846119099) (lf 16846119099))) (node (node (lf 122056126677134) (lf 900827139535339566) (lf 122056126677134) (lf 122056126677134)) (node (lf 1663117) (lf 136353804124246) (lf 1663117) (lf 1663117)) (node (lf 13282160193960349040712) (lf 945857083193573432) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3350935) (lf 990910671452045332) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3342667) (lf 7969822193439333613606) (lf 4630814725)) (node (lf 92487031301390908245950482) (lf 1135026965952036954) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 65426781003847) (lf 963880277192114248) (lf 65426781003847) (lf 65426781003847)) (node (lf 17248952557) (lf 630578717038575624) (lf 17248952557) (lf 17248952557))) (node (node (lf 11611119757) (lf 3424633) (lf 9002983986652628320312) (lf 11611119757)) (node (lf 1515701) (lf 123155772080156) (lf 1515701) (lf 1515701)) (node (lf 68725987057755) (lf 1099000913752653832) (lf 68725987057755) (lf 68725987057755)) (node (lf 66528440295481) (lf 9003056017858387312648) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14563860617) (lf 13087653934) (lf 9003074078436385194076) (lf 14563860617)) (node (lf 48933166964805) (lf 136351119769646) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892547) (lf 122610042732580) (lf 1892547) (lf 1892547)) (node (lf 139104664527069) (lf 108856349065236) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1368103) (lf 107214463991860) (lf 1368103) (lf 1368103)) (node (lf 43435743043599) (lf 7896017206044386557996) (lf 43435743043599) (lf 43435743043599)) (node (lf 8255266891) (lf 972885278027612228) (lf 8255266891) (lf 8255266891)) (node (lf 3178773) (lf 1062940778772611108) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13355786375) (lf 3277145) (lf 8560181056392919564330) (lf 13355786375)) (node (lf 3557187605) (lf 109960827043856) (lf 3557187605) (lf 3557187605)) (node (lf 1777753) (lf 1135020364117213262) (lf 1777753) (lf 1777753)) (node (lf 16577880275) (lf 765686706262540296) (lf 16577880275) (lf 16577880275))) (node (node (lf 10035172900632860393480) (lf 107212852977692) (lf 8560235113882099269700) (lf 10035172900632860393480)) (node (lf 3959791645) (lf 7379535384781250838556) (lf 3959791645) (lf 3959791645)) (node (lf 123709890977949) (lf 972854491702034444) (lf 123709890977949) (lf 123709890977949)) (node (lf 136905775456441) (lf 1044912086343516172) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12550627475) (lf 14631067738) (lf 12550627475) (lf 12550627475)) (node (lf 13490512009) (lf 117659958689846) (lf 13490512009) (lf 13490512009)) (node (lf 7852564549) (lf 1004413778718703654) (lf 7852564549) (lf 7852564549)) (node (lf 2105567) (lf 882803388063301652) (lf 2105567) (lf 2105567))) (node (node (lf 129205167038635) (lf 1008913531129298998) (lf 129205167038635) (lf 129205167038635)) (node (lf 1646737) (lf 1116987273641623596) (lf 1646737) (lf 1646737)) (node (lf 13429734148749317144620) (lf 990900776048754758) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3309861) (lf 990889780730806308) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 155659) (lf 3309875) (lf 1098986069003108388) (lf 155659)) (node (lf 130303739125901) (lf 981894683016511560) (lf 130303739125901) (lf 130303739125901)) (node (lf 1089988771729391762) (lf 8043618184630142189620) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7584211023) (lf 990907373118521426) (lf 7584211023) (lf 7584211023))) (node (node (lf 5033517067) (lf 3162467) (lf 9002956961756329164850) (lf 5033517067)) (node (lf 16376070325) (lf 7896017190651223769104) (lf 16376070325) (lf 16376070325)) (node (lf 16711885015) (lf 9298167939321234718810) (lf 16711885015) (lf 16711885015)) (node (lf 136905641205941) (lf 8560090965708674318344) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14161207443) (lf 1135014318145765392) (lf 8560280150977884684358) (lf 14161207443)) (node (lf 1663171) (lf 8265105201110486532124) (lf 1663171) (lf 1663171)) (node (lf 12987084341976450695256) (lf 108858027065364) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 8255332411) (lf 8707691942095406694412) (lf 8255332411) (lf 8255332411))) (node (node (lf 270363) (lf 900827139401121836) (lf 270363) (lf 270363)) (node (lf 12175256455500754599946) (lf 123159127523406) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040911015) (lf 1004418177570586674) (lf 16040911015) (lf 16040911015)) (node (lf 2105585) (lf 1062957271447273492) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1597587) (lf 3162439) (lf 1062968266563715108) (lf 1597587)) (node (lf 1433773) (lf 123158389325908) (lf 1433773) (lf 1433773)) (node (lf 64327403610181) (lf 8265123228703135580212) (lf 64327403610181) (lf 64327403610181)) (node (lf 13577380161132323242088) (lf 1062970465587028060) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9887652990688889487364) (lf 3375473) (lf 7969885253729721565240) (lf 9887652990688889487364)) (node (lf 1107986675685277846) (lf 9298167898639304491024) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 138003542139091) (lf 882780300131205128) (lf 138003542139091) (lf 138003542139091)) (node (lf 16712130791) (lf 9002893888271801679880) (lf 16712130791) (lf 16712130791))) (node (node (lf 5838659591) (lf 963877533110681628) (lf 8560280157574954451026) (lf 5838659591)) (node (lf 98531217785703672605851654) (lf 119858310889516) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 876611) (lf 93464864047140) (lf 876611) (lf 876611)) (node (lf 8389615733) (lf 8707836057283482812428) (lf 8389615733) (lf 8389615733))) (node (node (lf 303139) (lf 981891932828155950) (lf 303139) (lf 303139)) (node (lf 15906463885) (lf 136354072559706) (lf 15906463885) (lf 15906463885)) (node (lf 132506789388489) (lf 990893079265796152) (lf 132506789388489) (lf 132506789388489)) (node (lf 3293449) (lf 1044956066809085972) (lf 3293449) (lf 3293449)))) (node (node (node (lf 107761535877253) (lf 3490127) (lf 8560172046994641551398) (lf 107761535877253)) (node (lf 133602945179827) (lf 1117024662070427760) (lf 133602945179827) (lf 133602945179827)) (node (lf 119311441748167) (lf 1135017065582329928) (lf 119311441748167) (lf 119311441748167)) (node (lf 1974505) (lf 7305541231908302716936) (lf 1974505) (lf 1974505))) (node (node (lf 1140973575) (lf 3187075) (lf 8707908139066776682552) (lf 1140973575)) (node (lf 1531963) (lf 6641602571436743295004) (lf 1531963) (lf 1531963)) (node (lf 68725718605853) (lf 122604942032908) (lf 68725718605853) (lf 68725718605853)) (node (lf 66528305946681) (lf 945832893064839180) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14496743560) (lf 13087703092) (lf 14496743560) (lf 14496743560)) (node (lf 48933166964745) (lf 109963242962996) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925283) (lf 127558314950692) (lf 1925283) (lf 1925283)) (node (lf 1153060609606910172) (lf 120952453365780) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 127005338427527) (lf 1008913530995081268) (lf 127005338427527) (lf 127005338427527)) (node (lf 13893197967) (lf 9297969755648862617644) (lf 13893197967) (lf 13893197967)) (node (lf 15906726091) (lf 1044942872669577284) (lf 15906726091) (lf 15906726091)) (node (lf 3391773) (lf 909820588183601188) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355901063) (lf 3391835) (lf 8707854088174666743850) (lf 13355901063)) (node (lf 64324987412501) (lf 119856431841296) (lf 64324987412501) (lf 64324987412501)) (node (lf 53332287348809) (lf 9298167932724164952142) (lf 53332287348809) (lf 53332287348809)) (node (lf 16309182643) (lf 891787497707962376) (lf 16309182643) (lf 16309182643))) (node (node (lf 1224996691971768328) (lf 117660831105059) (lf 8560262135479863541828) (lf 1224996691971768328)) (node (lf 8389042221) (lf 900805693018800156) (lf 8389042221) (lf 8389042221)) (node (lf 16980386013) (lf 1044912086343999500) (lf 16980386013) (lf 16980386013)) (node (lf 136905641238745) (lf 6789149493632830849036) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14698373275) (lf 15033172035) (lf 14698373275) (lf 14698373275)) (node (lf 14564270277) (lf 138550679928886) (lf 14564270277) (lf 14564270277)) (node (lf 16443580645) (lf 990883183862710310) (lf 16443580645) (lf 16443580645)) (node (lf 2023663) (lf 1044932977064558612) (lf 2023663) (lf 2023663))) (node (node (lf 8633859947400709554314) (lf 927843788759089210) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1080987069697294480) (lf 9150548925446248644652) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 139104396091627) (lf 1062958370959122502) (lf 139104396091627) (lf 139104396091627)) (node (lf 3227943) (lf 882806686598234148) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1138821) (lf 3522871) (lf 1062958370958917668) (lf 1138821)) (node (lf 11142328850567594852390) (lf 1135017070347386952) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 48933972369477) (lf 8265042163909842763828) (lf 48933972369477) (lf 48933972369477)) (node (lf 16175194343) (lf 1062964968028889170) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624254603) (lf 3342691) (lf 9003001997752602951730) (lf 13624254603)) (node (lf 65424767508519) (lf 9297996761853464100880) (lf 65424767508519) (lf 65424767508519)) (node (lf 16711885001) (lf 9298276037806919712880) (lf 16711885001) (lf 16711885001)) (node (lf 1135043461982863540) (lf 7453313342881852227592) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 945853788618670227) (lf 13087506460) (lf 9003074066341757288518) (lf 945853788618670227)) (node (lf 11953868501719538221060) (lf 8855446047466539712540) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 12987084341976450662432) (lf 115455096930324) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 16980599027) (lf 7969876222341210996748) (lf 16980599027) (lf 16980599027))) (node (node (lf 221199) (lf 981879287706239020) (lf 221199) (lf 221199)) (node (lf 14698537163) (lf 14630469716) (lf 14698537163) (lf 14698537163)) (node (lf 9076870068535266164902) (lf 1044932977064927282) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195139) (lf 1098987168514752532) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409359877) (lf 3293511) (lf 1098999263142838308) (lf 1409359877)) (node (lf 1417361) (lf 981902379597906006) (lf 1417361) (lf 1417361)) (node (lf 51132995510293) (lf 8265042167208377647162) (lf 51132995510293) (lf 51132995510293)) (node (lf 1657395039200706664) (lf 1062977062656868447) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 10537246859) (lf 3506545) (lf 8560199078488010473528) (lf 10537246859)) (node (lf 66524279136309) (lf 98966515908636) (lf 66524279136309) (lf 66524279136309)) (node (lf 138003407855771) (lf 909801897895477256) (lf 138003407855771) (lf 138003407855771)) (node (lf 16577880247) (lf 9002902895471056437256) (lf 16577880247) (lf 16577880247))) (node (node (lf 1499287) (lf 1008913529384468508) (lf 9003074072938827055186) (lf 1499287)) (node (lf 127008023060679) (lf 138550008840236) (lf 127008023060679) (lf 127008023060679)) (node (lf 106994141370981130044981282) (lf 107758515421220) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8389566573) (lf 9003001976861882023948) (lf 8389566573) (lf 8389566573))) (node (node (lf 1368227) (lf 1135014320159031342) (lf 1368227) (lf 1368227)) (node (lf 1941725) (lf 136355548954736) (lf 1941725) (lf 1941725)) (node (lf 1080992019110461640) (lf 1098979471933562936) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3260685) (lf 1099005860212703252) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2617319431) (lf 3342675) (lf 7231952432688632627242) (lf 2617319431)) (node (lf 8929061901273753084066) (lf 6862891436130552741904) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 135804116164807) (lf 9150593976835685220424) (lf 135804116164807) (lf 135804116164807)) (node (lf 7852679251) (lf 801715503818244104) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731956871) (lf 3416479) (lf 8117459212916736180292) (lf 9731956871)) (node (lf 138001260044443) (lf 9297933718055750565916) (lf 138001260044443) (lf 138001260044443)) (node (lf 68725718556701) (lf 828739303625916428) (lf 68725718556701) (lf 68725718556701)) (node (lf 113643749955258445950943288) (lf 765688905285795852) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1269787) (lf 13422362659) (lf 1269787) (lf 1269787)) (node (lf 57729259970569) (lf 119858847760436) (lf 57729259970569) (lf 57729259970569)) (node (lf 1876069) (lf 134155384815652) (lf 1876069) (lf 1876069)) (node (lf 1056887) (lf 801731996492808212) (lf 1056887) (lf 1056887))) (node (node (lf 1035927981061849222) (lf 1135014320561684532) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8781650092016033906830) (lf 8265042159511796252716) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846250155) (lf 1098986069003329604) (lf 16846250155) (lf 16846250155)) (node (lf 3440927) (lf 1044928579017981988) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1188959098322862084) (lf 3244381) (lf 9002839868166017318962) (lf 1188959098322862084)) (node (lf 31339638464533) (lf 138548129792016) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526963769429) (lf 1117010363385823316) (lf 66526963769429) (lf 66526963769429)) (node (lf 68727597867093) (lf 1044909887320260616) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9731940489) (lf 10939924496) (lf 8707854102468317904964) (lf 9731940489)) (node (lf 516155) (lf 8855337961075482624028) (lf 516155) (lf 516155)) (node (lf 1135030266232520860) (lf 1099000914021089292) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 141303956185273) (lf 7305676342096147333132) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 51129505521677) (lf 16643981347) (lf 51129505521677) (lf 51129505521677)) (node (lf 119310502109321) (lf 131953878499386) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443547845) (lf 1098969576328912934) (lf 16443547845) (lf 16443547845)) (node (lf 8658067577) (lf 909828284765110292) (lf 8658067577) (lf 8658067577))) (node (node (lf 3020251173) (lf 963877535123947578) (lf 3020251173) (lf 3020251173)) (node (lf 63228026200147) (lf 9150593961442522431532) (lf 63228026200147) (lf 63228026200147)) (node (lf 139104396091621) (lf 945866978798223434) (lf 139104396091621) (lf 139104396091621)) (node (lf 3244331) (lf 972878680487821348) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 1098989367538040868) (lf 1138823)) (node (lf 11745452175) (lf 1008919579315667022) (lf 11745452175) (lf 11745452175)) (node (lf 64327672045651) (lf 7896134304032744914996) (lf 64327672045651) (lf 64327672045651)) (node (lf 16040943791) (lf 1004423677678944344) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624369291) (lf 3309929) (lf 7305793459875714990136) (lf 13624369291)) (node (lf 93696104730989123407757334) (lf 963849490866536464) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51133398278171) (lf 630578720997998600) (lf 51133398278171) (lf 51133398278171)) (node (lf 2023543) (lf 8560117987306438590472) (lf 2023543) (lf 2023543))) (node (node (lf 10182981059645553156114) (lf 878300893853155356) (lf 8707854105766852788298) (lf 10182981059645553156114)) (node (lf 1026930679425286276) (lf 95669054717996) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1153045214564942040) (lf 120952655151124) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 16846315739) (lf 7969885229540465754124) (lf 16846315739) (lf 16846315739))) (node (node (lf 1269903) (lf 1135001675037114412) (lf 1269903) (lf 1269903)) (node (lf 8634058124478159274122) (lf 16912449620) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 66528037642341) (lf 1004410481391730744) (lf 66528037642341) (lf 66528037642341)) (node (lf 3260675) (lf 990907372917112852) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483134469) (lf 3195211) (lf 8707628905994274553894) (lf 2483134469)) (node (lf 1466419) (lf 1135024766928781398) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632852) (lf 9298167921729048674362) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175194345) (lf 1099005867393450088) (lf 16175194345) (lf 16175194345))) (node (node (lf 10537279629) (lf 3309941) (lf 8707809059874974351416) (lf 10537279629)) (node (lf 12416639157) (lf 113260167282716) (lf 12416639157) (lf 12416639157)) (node (lf 9224371956933029609626) (lf 1004423672310235144) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9150697582724241866934) (lf 8560262102494514708488) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12282159239) (lf 11544059948) (lf 8707908156658962727000) (lf 12282159239)) (node (lf 8486430125394151096454) (lf 109962840309806) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876163) (lf 111057050353700) (lf 1876163) (lf 1876163)) (node (lf 139105067245805) (lf 93461307228180) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10773348927599370608674) (lf 900818886352863267) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 14832672909) (lf 6862999537914772619308) (lf 14832672909) (lf 14832672909)) (node (lf 8255283307) (lf 909834883244310596) (lf 8255283307) (lf 8255283307)) (node (lf 3440913) (lf 828753594659684388) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4765048839) (lf 3490135) (lf 7969876238833885413418) (lf 4765048839)) (node (lf 1482805) (lf 95667175669776) (lf 1482805) (lf 1482805)) (node (lf 8191327264458147414166) (lf 963883575726997582) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577896691) (lf 945830694041583624) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892706439) (lf 3441023) (lf 7969903274725300846660) (lf 13892706439)) (node (lf 137451504222362) (lf 810733700471226396) (lf 137451504222362) (lf 137451504222362)) (node (lf 12839492372788973043740) (lf 1004411577950584844) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 113643749955257345633878072) (lf 909804095509135372) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10537361555) (lf 13825761358) (lf 10537361555) (lf 10537361555)) (node (lf 119310502125765) (lf 138550545711156) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047258149) (lf 882796792805621798) (lf 7047258149) (lf 7047258149)) (node (lf 115457138689183988937637950) (lf 1098969576328445972) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 90067113590792198824411146) (lf 927848737836482614) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695889) (lf 927836086876094508) (lf 1695889) (lf 1695889)) (node (lf 62129722712109) (lf 945864779774967878) (lf 62129722712109) (lf 62129722712109)) (node (lf 3178789) (lf 891810587452260388) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1188989885118226436) (lf 3318163) (lf 9002893911361545863218) (lf 1188989885118226436)) (node (lf 7852171285) (lf 7379472327789397770256) (lf 7852171285) (lf 7852171285)) (node (lf 12691792317210438565960) (lf 1135026961187029076) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 68727329169461) (lf 8117315064743311228936) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1543675923) (lf 878301992559493136) (lf 9003074065242245660740) (lf 1543675923)) (node (lf 2097336) (lf 7896134290838605381660) (lf 2097336) (lf 2097336)) (node (lf 778327) (lf 122606686879764) (lf 778327) (lf 778327)) (node (lf 9445854497302812229816) (lf 8707628891700623392780) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 6241361933) (lf 16912449571) (lf 6241361933) (lf 6241361933)) (node (lf 15638012041) (lf 13422461000) (lf 15638012041) (lf 15638012041)) (node (lf 7047274567) (lf 1004411579963850794) (lf 7047274567) (lf 7047274567)) (node (lf 8658034785) (lf 1044936275599491092) (lf 8658034785) (lf 8658034785))) (node (node (lf 7315234859) (lf 1008913531397734458) (lf 7315234859) (lf 7315234859)) (node (lf 102158438020455122562727954) (lf 9297996778346138517550) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16980484325) (lf 1004423676739420234) (lf 16980484325) (lf 16980484325)) (node (lf 3359023) (lf 1098979471933243428) (lf 3359023) (lf 3359023)))))))
set_option maxRecDepth 524288 in
private def p32669 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46c42cc81bf0af10e661cc90c50aea42941818ff7035e001c0448027003e46c486385570a7e14e46d691a510461e5441e888f037e3c2404b8095216641642e4853707260e442c0849b0786411c2bf90af0686150429f853d0a72075c208919c837f155c8d890c70aea42948d2882b0f4a1f9c7fb81bf040645321ccc3991fed474e29f853906ce0cfa1ccc5db000e46c42cc857923560e628e2c8a3119e223a1ccd1b1000e46b486390b3012e3c2401f8399208e1e843fa87950fbe46ba3d0c0072166028482c85c3235a06bc044801f0a8214e40f0821503a90e6600380971e1200fc05090590b8616642ed91b10af246b40d7801f0aae14fc29c8581229a1f7c3ca888f0a6e0c14857836107320cfa003d1b1218e001c2a0853f238a429402580310f42195c32c90bb022a41d23d0cff71ef6010c8d890c704fa06bc2ab81c30fca1e8445e91c5214a15d486291d3076243028e9c73508721a1a8e8c1af007e081c0e251cf8b82179a8e2cff7008e06bc8d890c70aae469441587a50fce470a8dfc1af04fa07dc0e2482f8e6e17a2003c82f037e001c86241bf8aea3fdc02390a4800f46fc82c882f00ce42bc2bf8065208e01440108ff703fe170c00181b12362431c2ab85410a7a09f40df87df0f2a1fac3fa8809039a078c0038291059e097483a51bf905e019482381b12362431c2ab8ff7008e09f48528575218a46fc10281be905f20bc8e28ff6a39b0c648e5c5eb2393209c8e3c8c3114947160329047036246c48638557238709f40e141c18362155c2ba8ff703824312417cff70042014403390af105e42942ba90c50fbe1e5444787f50fd6019482381b10afe0c148d890c70aae150429e81cd0522470c82c85c303f614dc32c907504ba0b3c0f1808b011e3c241d690b2905f1f9c3d2882b0fbe1e54417857f060a46c486385570a7e14f41a4833106361104211840f2175470e03390af0afe019482387df0f2a1fac02881b1039608542a0853b03de46fc30190c4a37f14ec2a08067215e15fc03290470fbe1e543f580510362072c10a81ef2362431c2cc85570bb615e40fa87e30f3a22941d08737231e42ca8d8c5570aee3fdc8528303008e46c48df91c18fce1e944158318a37f3fdc2bb90a5008e155c8df914ca36b46d43fa51bf9fee15cc8ddc205218946c67fb8577214a011c0d78573218a155c29f8539068a0d241ab90af1d36019c19f83cd216617048d881c1840a0702192c345064946e641587a50fce45328d8cf7b0fce1e9441587df0f2a20f47fb8577214a011c181856f2186155c29f8539236242cc18e8319086e0d141a48357218242bc74d8067067e0f0c1c8808d07723c228d8c577214a46c421b83a3218146c67fb8577214a011c181856f2186155c29f853906360d141a48357215e3a6c1e68067067d46be0d7855704fa071233ac6bd02860aba192c3252166028404b90591e1219d40fc8ff68ceb0c9485991af10561e943f3855723610c968dd83030aae14e4044802b003e46e4411882710561e543ce87a5107a223c45287e7237e430c2b6856f1fee431486381af235a17042f581c5072219d41e18537067e0c9485751bf803e005c1ab8e9b237b03ec04351bb808a3dea8dcc3030aae14e4044802b003e469486385730ade43148618ff70b820d248d690af067e0f0c1c8883d0f2a1f7c8a651af8606155c29e802b004e025c7848041063a46bc8578349218615bc86384350846430485d84ad082146be29c802b003e46ba8dbc83d236b233c41151b38f3a22948bc51b1812e3c2402080a120b206cc0e08ff6a35f0f3419f51ad83f6081c82c80951e1146ae2ba90c50b820c1c7fb8577218e155c29e80890056009c1da8f09040e0ec48608735231e228c3ca883d0726126c24e8411217546a600f8017010d469e41e88cf0fbd46961818f7b2347159c022843b0639468621381050245467e2b482810389467635e814308c1466e09191998fca1f2645687c8a32f20f446787b2a32b1b843758774a3271c6c25e5191812a03222f6c6e50dea1dd22f4c5ed0a4617a28c7c5c10bd546362aa86270cc21dd28bdc09522eb08740f75173a2f645d23f9c5090c4a0f5a3a9c1ff1fa91d463a887610ea50026004800322e51e9e3d387f2a3171fc441bc87f106d45ae8b587f4a3131d7c31a88d9230f236c4575185919e20f28bbc795105d001e003800504d245da8c1c5c30b823f3a8c0c8cf0fe945fe418883ea2fb04e40d3481b8f4e206a42ac7a110a9226e2bf832e8f331e6444d517b876a00ec01c80371e8945e639b85eaa2ef0b4432c8248901b1e8440648318f3220c28bac039006a00dc76451738b820e428b8c30b063d45be2f5916d907a45ae46788a28fdb23443f651698c9e16da422c7a51089459e3be86d8a2cb233c3f5480b9016458e46187f6a2c316042d4515f81de4576443915b916a1f028acc13d028200c28abc13f027600c28aac135026600c234ec07103ad1a5e34e853d0d2d2a965528aa308e22a7a8a9d153082a10a48515153a14a107485d5151833a062a8a7d0cd04fa3fe2758c34906ae0d4c758514d835e07020f2c76103ca0b7a83bd07704ea09841388feca0ef41dc134827d1fb541de7ff826520ed452e1818431062d39168a58e45006a00e47644e45a296395401f8e44a29700dc01e80431c8d) (ReplayFast.packedGroup 6 0x74e0db81d283b306dc0ec41f1837207c212ac1bb04a909660dd825888270c44209440d862210320e8c1b703a10d06186834088cb141c23244638a0e118a230c50708c109760dd825c84af06ec12b425b8376096a0f9c1b903e50d0e1868342867f0c3419f433b861a0cea19ec30d06791046188841088bb141c22e445f8a0e117a28fc5030a3d130628284c0897b141425e44bb8a0a12ea25fc505097d49861869260a4bb0b1492e4337891a0cda90cc3112431480e0dc92028feb06ec3fa41d58b2a07523eac7d5033549d6022831aa4e7048c938d1e7063549be1dd818ca4db151434a522f827248bc0a7485f9116217a409c8c9102549ae0b18184a4d31a1445fc31b105622fa933c1032465499610f809903dd498e0328071070508ae3ba822b034d498603885950685037606e80d900610c6e181831aa4bf151c0129074a4bb1acc92dc137055d07960b581e4a4b3496420c8433085e3e1a92cd259084e108c7c452599f3a10ec871440f8622103a19bc139066d495e21390e4a4ab10ec21390e6a4a71dfc27f924f07e621b443788db11ae220442d87f70322112a928c56d0b71493e0ae871507e612a2926c71d05b5492e90990051e8a1084804451789f6145a924c47708da2e8a18fc04b063d491e2838503093149162c585b88c2b185c30a8554a48706ac269924189f61dfc3fb923f8daa48f644288c79192231a91dc4fb0356134c28952398b1616d291bcf9121e6106c87552359f6643e42129130a4670c0c022812123ce0c6a207c66f081d48c60b080b503090cde28386b9066e118a917c5070d3a486c35c8462a45b34ac70d84251bb1103e08a840ea457056c1f984a6a453082c8c85227833a0532912c4930a3d1ff640f87fca44706940a65221829a487e0ce8188a43b097401881e902d60b7a90dc06503ad486628285070815485e2c9858f0ee9091e0da8246a42b1c7416e5213a4263d2c20e8f4ea42710dc2129022907b1e1441e52118f120bfa907c311081d227e2bf80590b5201f444f87af90fe1eba906c1370561461e0db858b03a51ffe8c387fea417034410d520989ea4812903c71d05bd48160b1818aa407176405081f0a40315742d4431786060c5a8ffc1b30116078a8fec38307a20d0a885d10b21de0d4486a510b86ae0d2c88551fb86ae157418d51f9a3021eca8fbc7690ec21c0a8fac13908c147ce02091eaa3e306740a751ef8cc2199416d51ed8366023c0f151eb8ac60c72415c87f105547a60ce81528f974664090464d90fe1f2a31fc64d0c7e1dd28f3c82d0f9b207c3e651e59d723b0c2118ea88e53150c2a28728a3c714ec29e87288d3b165434e51e18ada162c86347f788ee144a3f7c79105fd1f063c4874e8d5306b43c084fb0c220bec06882cf1102221c46d88b50fa61ffc46c87c11166477c10d80eb01da18cc31a81db0b02015c04580350b8615640f187fb0fee21fc46187a311221fbc0098537039a04a4354819b0ebe055c38382dea3bf184417d80d10431477630885e30c65476e27d87810a290e662b08039073145e62b09178a3b315942e181b3011647440f091d7a3021f7a8eac8090f8d471686387830ee91bde18685090a0e0d0a373c6e70dee1dd28e1c08f03c120264678808a38347042b4856521fd47068068561201d46ce08a8412853b0be414e407980760c6403c8535104946c601d831883ab06dc038822503a946be150869ca35b236c3ff51ab89f614540c088830f9f235c3e7519d8272054a8bad1871091431e38c87170aa941d60db81d48d3b06dc34e4dad8ade1bc42da48a58e3613b43a7488991162222392c725107b18543ba47f58cde045412c47eb8cbe155435786988f5714dc8e285ea8f4b157c0e1479d8b06017c198407b80f61e563f0853591a21eaa0e0c0f706fe021a003c557000e430c7fb856d218a15bc8638571214a011c0e08399835e0c9613e8205038907063f387a51056001c8618571214a0c0c7fb80470ade431c2ab83250639001e2ab91b1218e001c74d8535073242cc7fb81af038242948e18357060e47020e0c0071d363fdc29a8399216646c486385570aea43142e081c1229a46cc3f141c18aea43140038e9b0f3a411c02b85811fee06bc29a85410a7607d40fd91ad20b207040f787df042a1e543f581ca8f43016403e479d800e3a6c7fb85350aae1e842ba90c50fea45343f1879d114a0e6485991b1218e1cdc8c747f58a8214ec0fa81fb235a45d482c47a1800e3a6c7fb81af0a6a46c486385572386001c74d90a506ae14d41cc90b3060e155c8e04705842a039411e47018e3a1dd22bcc7050ec61c0229ac0391fed0e661cc83a1214914ce8e387e2873346c41898599074a15e2192c43b1ef506fe39a85ea800f46c486385410a7e14f429c8007003e009c04483990a5614b429a86570cb242ec83a81bf214a15d47fb90c5235a0c9485980a1012e4164784803f235e1f7c3ca87eb0fea078c3d082cf208e097414881cd00be42bc1b0834108b2115c1584325800e06fc8d590a4837f46c486383990cae42ec299852d000e022401385570a7e14f48ce90c1086a0c9418a88230f2a20f40df8f09012e36b4859519da33a0e8c85951a5a2ee208a8cec0072362431c1cc8657217614cc2968089004e14fc29e91a510461e5441e8dad8726126c20841bf8626)) (q (ReplayFast.packedGroup 6 0x147c3b18462a68f1a9423986d4a593035496453458272053a1e4c1ad01a60f2428b5343817e062a9a0c07d0f2a070a25ec16f0e4e12f299fc78b0a3d4cf63bd84c70a294b9e0d692e6a67706b428b47dd8fd21f7299cc4d5173d4cde2b5831aa2af455c018824d055d4cd63078632a667133c2668c82a6631a9c14f532fa65e433c3679148a65f1b2c36990d297e74cbc5f984c915ad4cbe26384d515a54cb62d08bbaa657050c23253298d4a1b62993c15f03094c96089810f034d4c8e1bf85baa6430b1c0a6531f82c6069a98ec16305bd4bfe97f8318a63717440f7531982c64852279c4f324094b6e0cf926505bd16f644992da8b7716ec29c85bca573034c0d492b9262f457407552dda5ba03aa98ac04901914c4e2b98694a4fb015c0e648df83564ae209dc13b05552136068927d11bd0f261e4884d110d4c460638184902f04c440b530f8286118a986c13908c5205e27f82f70d56090414e881711b94c2e188830f09754c260b18188873b0e740b684bea60f1de40d485e3256302ac45c484ba562212a982c1310d5647ea981c15b09514c063dd882ca5ff16a497ec7991049063e0c784a8a5f703540ed92c6a5f304dc0a852f782ca139c0c552f582de0b72979c1ef25e314ec2a58698a5df1c640f852ed8ade1a62975c86f11054ba616087eea5cf034c07552e5a55e0c6a971c13908c91e7e406879ea5c3057c0b08030a5bf05940c552dda2b61f6296dc8af0c654b660b19206a5af15dc34c52c58c2203444408887235a456c45991df258a03aa96ac7630ed21d3a969c7bb11554b460638605240a062c3a781610e3207cc10952cf8e3a1d3a966c5fb0e9d4b2e35a8774a593184c1e446698cd21dd2963c61304314b161008632a58716a43cc87e0a583010405852bf8e3613943a752bd81a2184445c52bba4f603aa95cc4d50ef6145295bc6050e3a1e1c277874ea56b17440f652b38aee45c28bec50722f94ac642e844ca5134a2431952af8fd220b2956d15d0a2d4aae0d1814ca5531c9c26052a78d5604c422652918c1e4a42952c1a3029d4a8e0329074a543059425f529f8b2a0d0294ec70909554a6e2b29299840e474494bc5330bd51d660b78727097d18de3b784628c6318dc3ac8630a52b077410c529391122012948c0d307914a3e2b785b8a51b1c6c25f528b8c1e0c8c1e55289a4fe145a943c063010d4a160ad870925070fcc25452818a2a49fe44488b6a4fb1f14076527b90921ef2934c58b2435494e42a8828a49f1c242545243a4ee457407652418032483a91bc319245f20ac3ed522b91262202031c06100c6069a90ec0130fb5482e2b685b4a2bf457c93b51fb8336225a45cc0eb0c661f163e288b8a3d7159c93451e18ada48e28eec33508c5476606980eca39b1dec26a8512a3870454337825aa37f06ec90e51b1860647328d5c1b7245d467e3529252a2f711dc920489f86a2227a8a5c1ab235501e6181807891cb11dc92148e3a4b248da470c4fd24551fde3bf87f691bf1de48ee41bf8ac206fa46dc4fd249d235e01d91fa907b1c6441e48d585f6482a468c1b723c1233e18191ea9193081c8ec48c3860646c245ac5c92385226e182889a9117010c8cf487f8ad246fa3d2c1af0f49070602481c090e306e48bd41bd835e06f210cc2fb0431078e0d981e283c306cc0f04395860e0e5228ac4fb0a290cae182832a86630c14198429f85f20a7a0e6c1b10399072e0d881ca84370bec10d4391860e0e4210bc2fb042d070e0d781c283bf06cc0ef41c5835e0712124c1b504910c661818318904301148a5431586060c5218ec30306390ff618483fc865b0c14196432f860a0cba199c30506650fe618483f888030c2420043fb86120fea253c4fd094d12ae27e84aa879314041e447d790421f5a40bc821102d201e41088068f8b20843e2419b9116066a3e8c88b0fa1213e445884e903f222c43847c391161f0a3f4c81f0fd11eee40f87ba8f63207c3d8401390fe004a43dc87f10f521a643f88688f7321fc3dc48b3916a22ca426c8b51099200e45a880290b3232442c485d9192217241dc8c9107522f646b88d490df235c437489391b6224a3d1c8db0f4521b646d886c9093236c424481191b62042456c8ad117921e6456887890cf22b4433481d915a207240cc8ad103121de46188769083230c42047b591861ed2432c8d110c9223e467888e8f27233c3c94851919e21423afc8e10ebd2376472875e91b323743af489791c61d7a44ac8df0ebd224e46c875e8a6f224c29b4891912214da447c88f0a6d1f7644b85368fb7225429b419b8fb6066a3ecc7d903351f5e3ee819a8fa71f5c0cd47a38fa6066a009c7a300251e7e3cf80128f371e6c00947978f2e004a3c9c79300250c960d78561064912a627e84a8889313fc224444b89fe112a226c4ff08990f2e28083ca871f0c1c1c74393860e0e4a1c6c30707190ffe18483fe8a2713ec289450f89f6143a288c4fb0a2149960dc9264863f0c2c18f51938a0a464a912c5032449486e0db921aa3eb141c8fa5209817e482293cc2c705fd46be2ca91aea4ef06b48ed51ed8b9247b28d9c66f2365468e18191a2a3a315948e851d380ce474a3cec3050f390f5e28483d683d706e40f541ef837207ba0f6c1b903d912e628284b8873f0c3c1cf440b8622102a0ebc1b703ad) (ReplayFast.packedGroup 6 0x1edc1db8e2d28963854a248d24a8bb019c1b0833ca89302940d0850502f6061c24e8421160d1ede71c87b7076e38b23dbce3f28ae380c0468e3928be5124692817b01621edc3e4945ca8bf01041d98dd0a8bb00f40bd843904fe04920dfc201037d516e2a58412a80350044165457a8ae0e9c67854598a0614145868c7f0992320aa2bd455074a38e40528d4f040e084c1d18e39014a1db43b381a11c5a1d3c0c5873b02fe2b5aa2ac5050a12514e05085d9073d5136332825aa58f1cac27b51e7803e0322644c5070a0a5112512c04723720c72472c0d5258d02b647280ad144a38b40d28d2502a2488c21c84371c7e4d746e84c7987761d3a512c3b11ba22aa4056438986d650f2056c389015a37441d883898a0a141c638850318e61db43b381a11c5a32242648c79160a0e24701849d1c2a4864331818707761d221c4ce2d0a0e1414638850318e6132458281a1074e062a056c0ad0746380a056c4c30a0a141c638850318e6142462f8a250712479c63a860f076e0ee471c8cf123e6010441687bb28a21e04056943383564c46a278514a3cf18a41db83b91c7233c4020931091cb239431491e7076e0e8c1d883b91c72380c6e88cf100822aa4988c20928652aa65548d24a3cf18a4716931107760ed41d38e391ba2380c2b191e70b82514c64485e5115220aca26831ca8a7140c2838c73289b10dc69253119c5a140c28381a10a0a4c446438c73099a062c58753119c5a1db43b38c89259a31e2644c5070a0a131c2688c7098f3141c2828c79098a32228f3c0471a9d30168f3811c90cb11fc412c86510492aa621d84251c7e296ea258e1491cb51342838ba50a06141c5d1822f14b608dc16682c10eda1d9c28393110c0a1d2c3e08671098613d4a2888e494b7141c28486110c1e3012472ca951552296c54f86a711c951463c09277289f49fc31a5311858e0684988850716aa2b0c1788ba8a89b141c596944d1c7208146a7544d877633c4a24c2031a9d50fe239847b08f231caa1dccf1287e1574a248ccb008a513418d88250f3250ec3608045289a0c6c41687cd289e33dc13f8b52a89f15cc34b86990e8e198c3328ced19ca33540be810504ce048aa24d449008a332aa24d44919e1513621d842519ee3394a25c6632431512612f943f0aba4ecc667544790560c62a22c3112365510e14081c2a883337c9308cd0a87f141c284834506ae0d246508cdf287b019c19e543b8aba141c284920119be498466885810b520d141ab833d00ce3282a1ccb0d286f131c58354358e4e05bc16f54338b8247262b191c8a53f01c494f543189f6134433b87f7247a1b62380c7850e014756081865904de04848ea8248a85f15741f78629285b0c54a15d2fd0b4d50a6992920ea84f017c0e553c5811a4f12445c20711155096a12826d04de3952a12ce57050239a2a11c52d07fd50862c4833ea837080ca0d519ba3364742a0fc27d04060712a0ec71b0971506e13d817923360712a0cc6cb0b45505e1e19410a82b05240d3541382ca1302a08c08d2819503e2bf835100b20cbaa06c5c10721502e2e1820123fd502615081d6a80f1c743a5527d8b0249f23f6c7ed0f2d50160bc8122a8070a8412c54018f9a04823e5c7cb23a14ffe09c845ea7fb0d1c18c532b8d7a4caa8ebc08b03f2078c8eb93fb808e07128b7c08d0b8245bc1c853f9807e00e472647f980860b4408181e30ff2460440687df049214940e253f7a4a60c729fac7ed0fc14fce023856b06394fc62b486590386091c40487dea7df042c32e83fea7db1d1c9f5c5730d35022604481f2a7d3040c08d42bb85260aea9e8c56b008e4f429f3d3c903894f962e185eaa7c71f9c326811aa7c314ec34c53df8de61a5a9eec53b27b7152c34953d986ca16ca9ebd16503954f562e185e6a7a7151429e85b8a3930c748e485e6918323043f481c2a7a34f240e153cf80ae01f29e6c0f7010d4f2e212831ca7931f9c415831ca78f081c8a641bf8b8606fa9e2c49d07254f0e29985e6a78300e48a653bf8afe169a9dec7b3277746141c853b9802a45c29dbc663241d4ea62e093a8a76b1cec9c353b383864abc18c53b18a9607ca9d7c6ef0b654eb636085b2a72700ec9c953ab80764e528dad1b506314ea631485e6a74f15cc3a38692a74b12b420553a38876499a9cdc0472736070a9d0c05926814e7e3668b5ca73b152c34a539b8fc21e649005399a5ca070a9cbc02103b14e5618c9393905a1ec403e47958f2a45329c8c5c907214e3e12f8256a6e7156c1379372a71b215441a52c38abe4b0c3d247958f2a01f29c5c79522994dce32c9372a713004c3f353878aca0714299918ea70b15bc8b45383811a4e063f387b901614dfe2bf832aa6fb113c9bdc06706814de604785c907254dde04680b0a6eb15dc1b9831ea6e71b2c2198684a6e3198c349536f808604829b6c1150cde09729b3d367015d4dae3328256a6d3022c05853678f6a1f8a9acd35903854d961a8857f00b20cc29b1c577063d4d860219199824246640e15201869215fc900535f8cba042c1fe535d8aee4d6e1bb831ea6b31a1445687e4a6af13d43a7535588ce053a2b8c3790ae20c7a9a9d15d26754d4603281d0a69f1844319534d85ee1c2c449534b833e4c42604cadd18360bac60444078a8a0cfc20384648cd319b433453498272))) (q (q (ReplayFast.packedGroup 6 0x51d62cc812aa8e7488ca398c890afe0e246f0946f28f251d4082852102421f243f281c3070d0dde1bb87670ee24d7437e9246a8f315fc2c08425084e51ac9ae9464a8eb010c1c35473834a1dc4157857f0b0215ec91183892436358a65ac5070a1232d49308caa9b47141c2848da324c23572a20c5070a125102a38d1650f514e4e0239398870f141c2848386a68302540f74d878a0e1424a1e4b0780220eec5834d2980ae4d02095c011199604ac1dd8d288fb70a8412b412b8022332ca3980ad0022332c3ed812b28e91f6e67d81af1b0e51c46959393015a51bc2af83070fb620aca3c8d0d28f7011c18c547980220ed466554718022332c0569471025651e42bb8d0c812f14142848097073d361e2e085c31b0e3452a3cc34502563434a3bc04d22e151c667d8011199602b4a389475876a3432a39c3a71a2951c62af804728d30c6441687e9287708148a653938a0e141432b865925fb3464a228d04a3af0d341a48dc8a2bf0ec466d4d01835a457a583d43b0766336a008c011074a2c1a64cc1fd18fb05fc0584b07802202b463e8c9928aa34042ac83a91a1a01040958b07063132660568c7d002251546808d211932170c1008559008204ac39d91b09c47133c26a8c7a960f170c100808b00822c1a6f6d2fd063131f66a98ad198fa2b446944c9987423432095c12b06923442568cded0022515463e8c99007e02b42af8ad102e64da43dc87e7278d2b460088c7d1bda170ca2a8c99015a157c052876d0ece068410982df07420e8c3a78ad102fe388c6e685eb05e20bac8eb4ad1807e4da45688ad70f720b943f391d09c47228c45591810fd2502c17191d09bdb00446c3d4551a01326610381f91b0d31f61d2801098a30c7498080b0960f140c2828b0695ff140c28287e70fc61ee457f4be386ae230a583c82d104e1eec57fd1c7016217ac430c173258d1b260b984f68d03160402b81ca8b8b157c8a6453186ae4e4a286c5d103e10e1e2c0857f065334b49308d3c82ef0d4c18c4109a6020c62008c0111a2a04241d88d0d008202b42ae834906320edc694808d104e471c2818505065205cc27b872b02ed0ca61db8d291a1a0104056855d069237b418c4109802204240088d151a2202b40528503034214142ae804102560c641db8d2906521cac197c18509ed0ca641391c70aba05de104918e8257141c284834506ae0cf40338ca482130ec46864011814a02b428381a10a12388c6908d15030e34ac2ad80111a1a010421a831d105a1ec463e81091a2249841c48cff194a015ca3641099a56348468684350ab6010418e8823230a023405281a1030e119c19783930b8e1714298852d071e51bc8bb83070a0e14141a483c7025604241988c5100b20df46524109886a156c020831d10460ca40848792825734ac6908d0d086a0d2405281a1030e14145838c4917c60f9c0558aa0821304ac21a855b00820c744148879115a326428384f90a0a346418891b31a0a04240bb86a50d0105de225886110ba1f5c44a81770a1a136a197d46f086a156c020831d105222b44119177060e326428384f90a0a12742508d19062246cc68281b50cb251a436186c9111e17141c3889710be2bfc224844b069201741974aff8a06141c2848c6909922bfaa37c5070a1216042bf8cff24c23442a34c6590d031ce43404c7d9a5634846868435015a1d9c28187710a0a347437d86cb28de31f2008cd2b015a1d9c28187710022347437d86cb085651a4a37cc8109922c2a008c55b28de346432b841f06de51c4688857f002151c62838509067615ec008c01107661704694546f8a0e141490c840d0a7a517600c945c8713141c2848388a8db0d5c03e52ad81a606b495680ec8023127418393c51086211442a87db00220ffaa35c5070a1216042bf8d6124c236f2a34c50518f9519e28385091ada49846f254658a0e14246bc92611be9518e07d83eea8c3141c28485810afe515e6b892611bd14fbe2e88606a6b71e0423392889c47512c05281a10a0a348468a81871a3212747118b07083a10546868d1d1c7f4d74a304e2382fe34825f1c49d0a0614147118be315a6134c5f84e23893a388c69485590b824f148c288a31c5b1cec8c74e2382fe140c2828b07162213443028b149c2b157c01f81c49c0712749f74dd18ad64fea6ccd3692602233a6a7c6d5118e2252692c05f0b060cba678d23d0db91f4e42e87d294b746dc46740ad815a353a3dbc5c110a6215442088290726000c46740ad94b637440568e2d19e2385420e94571c061edc2b185c1008e233c41391c70e7608142f54cf1815a38b43db8a5b1ba2141c2828311236636646928045086e040c467882d0f9a05f408e4aa980ce1bda056ca5b1ba22aa42818505015a13dc0b98a5b1ba20ee4678804128ae380c04687b7119e37b641687bb041202c2056c3b919e21cac52d8dd10082515c701808d0f6e158c2e085db015a1db43b3874b0412512c2f58e15114622a48c2882b07260fcc4674a5b876237b470a8a5b1c7e1edc2ed94571c061db43b385051c5a1d2420f849d0e6a31fa6f6c1a50a0e14142069219003214f48b8837306de053a52dca5b0aee37b4711935b28c3488c379945f86de491aa2ec36f22e137b605681a508ce110c6f6814f1c73141c284945c8f6f1edc67883bb1c711ede71c94571c06) (ReplayFast.packedGroup 6 0x15741d4807f069a141c0ec831b105222b42518d690886311a251c5070a0a128a252c5070a0a04140818d69288a356a1fec0471a590f1e000831a87530ea46b0855d0b4a359c03f834d0a0e14141e38cd1077235c42148315105222b41fe8d690886127463843fd8a0e14142cc83112366512c6ad83fd02550f1e1d48d610aba01fc2cc85a51ace0d3464d80530a06141c27c85050a12004401e817703b2208c414917710a222b41e38d6909470c448d9944b1ab60ff69b98d78878f04142218c7318e2317c19883fd07ce0f9425284a3078e0f1402e865b153e31d40d6878123f51bde1da8cd08b4b0e8c2cc83a719a200446b894551ab201fc1a681d9075235842ae804506360e9c4168cd10afb1eec1fac08b19310ea623381a506e6053a1c5c04b03b201fc1a684670ece1dc42cc92b30df631346bc86cb1ad90ca60e8821d05bd0766194827b07160ca4021855f03b201fc1d483f519620d449d043f5a896010c2af842506924e8465c43a98716512c194855f00fe140c28383f508621094706939b0d820ea21fac38b28960ca4021855f03b2371420d8dc9038615f436083f48afb1f843cc855f00a6140c28485a90b4a0d14314946287eb140c28383a986fa12621c5c3290086157c0d781d900fe0c1402985070a0a14241d48d611bb20a042138dc5062246cc20692191b1603f401380210a8a194c2a5839f1b820e2c658921b052241d4123880d0a6e08742e48d7c87530ca4021855f03b201fc283850508760d249168d79062246cc20692191b3603f401085450ca609ac1d482470522075a1c5c55f035e0c1402c81c30fbe45dc3c9888f0716503a1d4d447101d0ca60ec83291a7210ec6ab43298652512c6a1432983b2109469c41d983b214f490c857707620ea20ecc3b103b20ca471f83a9875238d42138e10875310e42108e1a86530764283850528ba10320ecc1d928960ca471a84331c3d0ca621c842d1c5107660ec842d084238320ecce110836387a04bc74b09ed01fe03f85070a120ca203fc5990256025c65a80390abe141c28483f528ce2aa403f9479084e1094210946503b249846b0835f0aee4ee419e41d99b7a37a41df83a9077a51046ee8df1040e4f1c04685c115fd01fe2be85070a0a0c448d9944b081a486403f946500421514136843927e210ec37b8de9052236f46b183bf03b20ef4a208215043a37c44648d7e955315f404b8cb50072157c438c27b233115f608281030afa51e4337807e87eb025c1bbc1a526a9025e1c383770a8634f41fa944101ee01242af8d6300ca15140298599010e0d141b98dbd012e011ca348df08ff346e418c43f586ee15142cc855f1551025e04b8ddd060e06bc6b185070a0a08445838871008615f413d8d7f03ee172404781c50ff21f7c3f3807f111e1934644812128f20fd41fb8bea95532b442be827b0086080c0bc859da7c607122bec5070a0a03f4082841328f10e1e1b38d8686ef2aa469e838700fe15f46d182710b3204ac554838700fe157c64494790086070c3f3882b06ee4f2c6de4377870e01fc64494790afa010c2af81c30fce19342ce94670b320dda2cec105083604821c3caa91ac601940d28771047e0e1c15781d6870f2aa46b1921b254634f4a3a855f04d60e1c10a8d6300ca08746bf859d2882202602493cc8b3b010c2ce4387870e51d22cec1f9011607143ef9181101207842969398870f0d14135855f02060df41b994671b7a10c491940538b0215fc2ce838700a6099403f40538af616042bf8053196a499c2becaa92811014e029846700ea14ae0d2814e80a716742bf858100a6519413e838680ff141c284947c80a715fc2c0946728de3634a358357007632742be85210a5613e4a259479084a041418d8823105a21443e687b107fa0ffc08e815b00fe01f40d4805500a61f4c2264d8d8afe16046c692679b46167413883869b1b1664095857b26b2167412f857f0b02499ca3286f30aee1a6433282671b19499e13f859d8afe16042cc947326de519c0a58cb5025615fc2c0926728ca15ec9b794670b3a51ac9ac8d6328e6148429585070a0a00dc1c381c30fbe1f9c404864d273251fca3c9461081951fe082842702414d66283850906be0cea933c57f0b3a51ac2c0936f1c7e519a2cec57f0b0251d42ce843b084a51fca32459da8ea15fc2c085210a0e14249ac859d24c2499c6ad8c89290251e22ced475008a1484a39857f0b021674a3293590636208c404852b0af6358c9cc92671b1a1994141825928c300840eb539985220a846c68103048d4d662bf858126de519ca398357029632d22ced475008a16741c34c9d8a0e142464e92611935167629093990a4214ac2ce9358a6df15fc2c0936f28ca1b2c23387710b321d9c37d9461173950266b1806528114dbe2bf858126de51fea259478a6df51fca309483070e16042bf8cb506b2518429085990072070c3f3864d0f5e01f4006936f00220ed4a205483a8e615fc2c0852b0af6166471c8d6324360194a0482911b1a0e1c0858247101e19349b7812aa8ff51aca30852128fe0e1aa40c105246551862bf858129025194a25946128f2105ca3554818b3210cc09554618afe16042cc944b28f2106c20a801128c20efca20547f808e0d4c9cc547d9b1a49846ad5473834a51cc0a854798a0e14246b492611bc1)) (q (ReplayFast.packedGroup 6 0x6444088d5ca91719f433c8b9ea91302640f744c1a41e1302a43cc5d189e19f460d548581aa0f2e09883caa90719fc5ae54818cf219dc5a943cb86461aac1e552a189da4a82a3fc77f0a2d3afe013802101c50ace0a182b2993331d464c83511d7d51f6098844aa84b0b0c37e4f478efe2eda63acc751e8e51f481d4ebfa84a3afa317c5a10c5d51f613782811fd1212e3bd84d10a250f2e42583ca8f2f14d43cb547b897e12e40b4920ea8f31e0428b54758f02143a7a3cc751ea1205e38a8816993332647a3547389ca12faa37c813053d442e0cc83ca9d4f442c753546b86ae0d4480051ffa30247fa396c72d112551a62c18332a8cf05bc0b38410a7eb4fd40e1546582860ac29ebd3d70fbd444e76290fb0696444a3fcc0470ff1039e8ae80e6a84f160ca1354618df216eaa12d4251cca09ac748545da34e0e4aa24c37f07dd511e140843b153d510603681d6a87340e473c8357201950c616685ba9e8f40647a3826f1fbd50be3bf93c6a85301c483a4ec780ae01e275fd4251cf53ac63538d609d4f3afc7588ea69d6f3adc76383491d5d508e7c68c9d1f6d506e2088464a3cf00548f35409909e2332a02ce7b06964062317c77d0c5d4ff601b8e6ca7f71a9c36c50db86a20d5c86d53f98d9a450a9f8c37d0a320fba9f3c71524554f365e28be90cf22f9a9e5c02701914f1e23d8cf199e2145a9dcc6a70db94e861b6806728414e6e91e85168c5f1a9c31786dd2733231c458538b910e22cc317536f90562f8a9acc67f0cfa2fea9aac067067d4d26a158318a667048c00780b0a61f007c0f74077807201da8cdc03f23351f2e01f87caa50b512ca1451b18ac646c2429c41d10a50ff626283fca4eb01149e54177808205da933c04127f9498601f941a9ac31ddc6b0519f88e2467a5d0c1ab17412e560d68b94953f15ac54f522d807e4f1a32dc0430cb501762ae805c911706bc445521980820c728f9c563231d46ce2649332a333133494248e1899a23823fbc4fb0fed38fe2b5947a9b1f08046c74e03807217126fdc04727f13776244934891af0c0c8f948b58606235a0d9c1b3116936a63c4927897c715745f14da38ad610dc54f4d8f8116170c0f04d8d86aa10c418d4d7f8aba35c602381c29adb1af49874d698ade1bbc1c092449acf16142c387749ac7199414186988577098c15d4d6188ee50c26aec6a70539356e88e9139093a44a26acc5470a7e16ca696c06f0679101e010813d080d33462c6833e996b01ac0d34cab99563db41328f4c995709ec1338fe4993b10d421d8fae993716040e54c99993209b41358f9699333da4140908498eb31d484d82811edd31d6136826b1f6d01de9c5807698e319a412d4beb836e0c342ca90c697431324289438b88e20e2a429c49d1c06137c43b88528c3b18742aa4b9581a24c5c93b4b078bc61de43194aff81a6183c1e54ad18f22147a554c6650d252a7e02393e6952b02540f848c98c1e5142406d15502991f2616581508def106c21984310dee37621fec46911b64bac288438b8efe4ca2194c659048d061e140826f1a6501761a4927480b70ff402d944b065201746748e0d076216640088e1f28920e846fd405d80b6512c02e8187076238420c3c07f00b6110c1d8859902560764194805d0a0e0684676818702f22c1202ec07f0652017420a84430986141c0d0838b030e2c121c5c4150886140c283880d099231ca02ec3290b32512c672801103b205ec01e838b00ba1f243f28d43101f09ec1018e14901b141c2828443082a31c2194c3b500b71664095805b065116961418258865307642d2855d07fa01fc8eb83291b26040c919826b1a8d0ca62d281d907fa01fc8eb855d191238346a3810504f648ca02dc38b101a01d42d281d907fa01fc8eb855d008a0c6c4148867105a1f34411917701f6016c22186d10652512c6a18d8f020609ac91946d1834a054202ec125023a097c07e8103101e363c6a1866504b209dc1508da880b7076403f80530a0e1414198848308fe003402e805b0da21b14369811d035623242648ba0919306942838515110a221c409915b053e03b454a889f85820542438cb9508e22e62407c5070a0a198c209480d87fa14aa37bd44b1b891a56332869487fb0ff471f85a59a72157ca3a81d90086512c6e2810510e1128ea1c8b0887fb128c37b83fd28ea01fc1a4855d03b20114082831b105a1f343f4865b199e09cca0244a38946011c03f83490aba166409581d9063620b43f485a489470ff46678d3500fe0d242ae8599002200f40ec831b105a1ec40a584a28def0ff403f83490aba512c2cc8ce5002200f40ec831b105a1fa42cc80110aba512c6a1827b04064fea32dc27703850ca6141876d03421994150825904ae008419443fd80fe0d242ae80530a0614242cc83fd0256011418d882d0f621fa42d280f9285e0df425145a584f6070a252c095043a07aa251c7a119510ff62cc81d902550e2e2cc812b071635b403f81d9094a128c6b0855d06920ff418d882d0f6248cc69682771aba052c3d08caa89f31274a1193c489470e2c6b68e3f1af2156c1c58d6d00fe1d9c28185070ee216641da836f19a2126401e86c10dfa052c44f8caa8753141c2829219081a14f400c9170871706942cc84670752128c6b084f90716053a27cc0110ded128e2cc812b07fa) (q (ReplayFast.packedGroup 6 0x19fc5dd54f18b422d6aa59c1b7045952c60c58161073d4f8e901822ca68f1684a588e8ea26b18447474c078b42184460393468fff184410d87ff1d1d448e8919145093a44d2035c06b09e206329edc6110c661ffc10d4e8f8efa53c2226c60f0efa168431a88b1116e21742264c99826e0532607c04327c6070a226c84f08992f262b993db0c0d2dce331840a96db15142d94b63aa2643f2011c5490045263e2358a32931b26344c7803080d713c4568806b0a3a49e240bc66504b9090629c85430c0d01ae1ed806b0f22553a035c241018a124c0358495091202dc2788503169e53245c08b8912b22df44ae877d0c1e45540a681a7263e0ad4160816516e22d8440b8b82919740e41e5c1ff1fad09061f48493170e01ae24983e9092a16ec2448467018e02fc05b84f10a0608f43c8927907b60eec1da806b2a9e487ca64954d029a4c7c0d382b5058205940af840d17921d4433888cb193252cc1e58b9116c62dcc1208e8e8797034c607860f16da0f2c5d354b396660b845bb4c9994ea29a45398c0f8c1e16843be94b3180f4e6431a48cb856a2d745ad85a10efa1b6c46588b30c6a183c5a84bc98d2e32645ae8bc9181e30746038c21184e2a349e3c60f278d553e0a582feaa9b532498f814d034e0b040af8254a993067c0c44c0f96be53241748c0ea993132c33b923497932f345e78bc9178a132ca64406ba1064a7c19d8d2d067a150c035931f03e208b2aa5c067010d55265ce85a11735551e2e68606a9e71df4a7955458e3629baaa1c05b015904962b58425020a4d8208fc125000a047aaa0c58906da16daa19c56d0a86173437385b4a71306bc02b938903794ebe3c09432a0f3041408190788b0b16149d7553b861a54eaa9fcbab176a133c5634ac589a62b126c6c0371b1905de2ae8176a4cf158c933519f898a467aa8dc56b2a3553e62ed94f8a8e71c6ca3942538e4e094a203c6b5080d54f601c87a4a9cf159491652a18e364a82a32c6bd28c950a62ca9428a5a313d496851fda9ce47f2a84c76b0eca1614a82874b0d225422a1fd43f2a0533461e88cd0aa0b18e4a82553b8b1a1552a9cc77f0a2554de51d8a4507e628c276bc20903fe081476b51d585a24752a9ac06719a154ce0a281a68c4f1614313553191c6496421884171f4954be2ba831eaa2f0194a8b552d863a136443bc877104d4ece2b580472765549676a81fd1f753bd677a9524aa2744d42128fb69deb07dc1018ef49e973d2ca898f549e97108c21d8f4a917f159c022843b117e1a22a95c4d3099a2eaa2c7c58f03a54a063c092810c6554a61018efeaa4f0edc0c64e51886a0c72727ce4f0692394288ac357069644529c8c08f272154967e681fd1db93bb610181f71dd939260fb8e489d7b10d420e8ebc958b13145625523886a2a7aa90c1fd1ccd4b966e8856b008e4b92a8fc56720755476082842524654abe6e892af1c7d546e2b1855d207154662af85650ad643eaa8bc58f20e9545601d91eaaa27109481455118cb21a1aa87c6570d0d54368db8390aa1740147a28427201d542634685b8aa0f11cc23c8a26aa0b16142b685b680ef015c03b54bfa5c61262988c781262150fea1f94beaa072e249248b7eaa032e245bf8477170901ee02b803900f6070a832d00d03ee4192a7fc045087647aa94bc207252d537633794dca9fb010c72d54fb8aca070aa7cc563238153de3b587650e9d4676246919ca3d312648f454f5829a055409c8498a9e751e42d0944ea9e3168431a54ef9f3e108c7c554ed8ad61fe2a75d47524ff49fc3184f2186963c82944c781251152ae92694ab242953a6a5a9138a9cf0c3418583828d2b15cc34a438b8efe11c49cd838aa99706740d180a322a91dce3b985d303e6532c04c81a6839b017c0e6481590062052a72c48902a1538e1dc8ad0a9c318143e054df917a1cf2073c0e70a2933c63bf86a508e233c2a6ec1150821536e2728748a96f092ca5b82dca8d3017ca3454d9835a50ba573c2e515cd535e2e191b0a9ab42bc86183492149534e7d7903304d64252a65c09d2995534602380431f11533e34c8748a96752cc63a54cd8cca096206bc0d700e5532e2e981f2989313242698c48a107163419d507d8a72532a747c5a1210641f41a58e8e8dbf526c36f51fda3fa16341c154cb8a76189aa64c5a11d82531e887834b21e953160498091034d530e02680c8a217005400b80e2889b1a94191910b089953062e981eea97f2ecc2378ba6a97b02740d354bba4fe51d2a5cc48d261952de0ce82aea96b1b3489e54b38ce21b6a9f3c4fb27ce2e82758c1ad1d6152c69cc86daa95f174c0f654ad931e26342aa402380460cfa97ac5450a96189a129c25325e904fe15782ad027e41d2a55c16b03dd52a62e58606a94f06dc0dd82aca94b48f436d54a38ed61d943a548d990de2362a50c5850b651876310861ca93f1ddc33b86d8a93b3e8c20b8f8ea91f523c5ea8bdb08da2f4a0a0c46108ba050419f549b86220c3422e549983760c443378554933b266c4ce8554a92f09fc818549584de3f92a49c71502ba12a2a48d49117ee11bc5f7549188f611cc5f6548fa91e11cc2358be6a91f2f8423c8beea91b40541a5900aa78f034c1e547578b422cca36fd15908c51b6e36f87570db523160b284109023038c0d341918d4e4ee412093c7118a) (ReplayFast.packedGroup 6 0x4d22af9cffb0d963ffaaf8cee702f63d429c9c56b2725118609c86b1091e1182ae3c15b2b8d57be0d584c90a2957b68d28e3e841f17441078a94a8ff06b4a3f5441826e5102938d271023d0ace35e82b2abd712b4a6e41918b420642af4c3cd1a59579e07e8441082557961e6905cabc755b42085585ab0a20d2af0c5450a7a16caaefc64f0b755776006811cabb7198c2568410abb309ec1328f70a917097ca45429d8d660a72aeac46d0db945ae0ff85eb22d647b2ae9c78d2b814d5e3c49356ab8f06ac26491db25d612a2addc53b0a961a6a63ec08d18f9547e21a9218a83f0114a0052cb8a0e4b2a0c9c569283d03be2b5921881d303a40c980ee832311ec3c08190a97b1d2c926820d295552cea598439085a40c2a59d037086640aa63cc19d05b913ce38e878718f213ca255c51525d612aaa4ec71d0f815216120920aa90314e42a2869aa61f074c0e88543261d515e3c682fea89f49fc93b53a98f1a571a452c165254213b445283af03154c0627a8750a58b07ac04c94bca4c30af4a3242c385861acc381512b8c2244363c0944f2abd43c63c092c52abd42ee257840a827f150c2a5825b027d3bfea408b5e9c733ba40fb8efe9c6b56ec1434e3184123b6a70fc56b0abe42a2708c55d2a3d37fe85290bb084a3dea6f4c5430a7616d26e6d10d21a936562a3853f0b69361e2a1853b0b6536160dc94b28fdb4b840c241cb8fda072a6a5c3cd2741348601e8179016133b62b293c329cd169e2c085a6997f1bbc94747f98ff23eac878842522551fe6a4e8431083643a2182c61329090766969936882074c0418b40139a96040c6e683b50025040e08187f9197d040e2b580471b2a040c056914d0fce20ac18c83450692361c6f44103802602be281850901ee0dfcaea40139a42373400983a11bfd004e6908dcd002615941d98e30802733b40468d85197e34846e68e391bd20c1401f8d95035e45343f387e30f72471c05781030026017c70881d90ae202b2057c08d0a0614240088379015e03941d983ef275238c2708c10324c134866c28cbf19da00fc6ca856b229a1f9c415831d0a061dc42848d211c6a512c7088425082e004470f93a107021bbca5f4d21887634826c2cced007e36540d785070a0a515caed8e350ad257646ff94551b0a022c8a687df0fce20ac1d08dcd0606574c18d8793084603f42068e10abb3576c71a856919da02341839457007e36540d785030a1245343fc87df0fce37343c987b90206004405780e52bb1576eaed94578a0e142402b805928ad576e67695dd1bfe51546c2808b0ff23734a258e110612576aaeecced060e02343fc8dcd2bb7576c0818d20abb700fc6ca81af0a061424009879b0fce1ed470180af01ca02b4aecc64f06e20fba3fccd950ad6574c3fc55d786ce50f2aeac64f07dd574e1a285070a120d5c1a580ad2b9637a2460c5691182543a6cac203040a33b41dd8e30820704140818d9519123842886d10d08464402ae8c105084e0ffe32b83fea11f423c7b884231ed5423e21d8425211d573e2b583550ff14f5e9eb914cab9b132c46d5303899a4c0a42dc86f10b5572e2c4833a8807198c8fa416d82da100a38fc87709b5173e38f85cf097d57268bb832aab8f0b0c17f55c382de4aa420795c2ab8b05bcae1c72705b9570616682feab7f385c2128dd2ab7b16249bd51dd8d62122c8ee55bb8a82154c34955b98aee45c400d8554ab6f15bc34955b59ba64d7466145cf861e15cc2e7440382d200c20a0c4030d6a0502ad9c1a308c94aa60b792a88e4713f427d8c7a8e3f1c7c3918554ab631fa4a7355af8a0213f463055ad8a0213ec63155ab843a50a2001c50109fa000aad4c4351c39569eac195a582f6210cad1c87909b521ae3f4886a8b9f173c2aa55a18082560c8db8318ab3f09f454f559d889e376aacdc63b0ee94df61b5937cab33140427e808f0b920e522f2c5c12b0e45b42f2557bab0e55ecac5559780960d84aa5559589fa13ec27584f118a9564e1029178905f08244174003906645dc4208823071e000c18c55838a0213f4ac15591886a562e27e84fb2b15563e27e84ff0cae0fe2ac6c0950061562e39a84d8ab1313fc27d841b08fe55fc4288862ab0f140427e85c107194dfe28084ff26fd5616433847eab0702341c75253a4a655faac0c17b09b555fe27e84ff020a0feaabec38f2af7461443a557980b20cb2abbc4b10822103435a930caaeb107454f55738b820e4a298c0570a61555636086770d2e4502a46c48f2aa9418e3598774a0bb01c4aba4f1f8d621bf2741d05d20c60d447414f179e2e3c7c1a48f2ca8d755cca35948caaeb165419f55739cee39b41a48e6eaae31ae4231556f8a8614ec2dc54878cd2095a626d4872906304433c8c4ca90719dca41556d8cd6199c3ba556b8d6a1dd43358464aad3107c80255678846408aab2c43508763d3a958c6610cbe1dd239ec70909961cf2357c1a925611ab635786ad0aa9558e3c682c905fd558616585ba853b0b14906424384860a72aafc781267555763c18748aab70d9caa555598efa4cec4428887118e22cc36a875d0c69555e22c806f068155563588462aa9355245bf55538b221dd2a89cd670b65533e29d854b299d522ea459512aaa311cc226478b8f16125428f54cf8e32533aaa6cb6324aa508aa89cb5d173a))))) (q (q (q (ReplayFast.packedGroup 6 0xc2c1878311058a270c4c4891f0182275c17589bd25522b44b1892af21d90306185830f2c4a18144e583c1014a03041f183d907ca23f44e789c513a606a426480d30f02039a4a1c30b1f110b16047827b04fa09c42238551005e14fc6558f7b1f5a1a641628258908b0c447ce47b3811e0c2c18788450f66437c71f882d0fd2374413d8f98908b0c2c18890e31c7e20b43f48dd104f63e723d9c08f088e1ecc42289c309d6271c4e583f32c522722422c27d04f6154429f84f50ff71a6c7d647b386160c3c98587b3093a266450780c707820f8c3028a43148e13444b147b3861643b471f882d0fd2374413d8fa6811f00ac2a6808f1fa61ecc16481ee8f671fec1889021061e406c1859007108a3b8c04687b31a423d323d9c7b30f76461441683190a464f14753902a908b023c1058fd28ff70c2cb319006811f0c3c80d84470aa200bc04787fb23da0b3c12d82d11fc9023e187901b0b92023c18890210616401c4158845072612748158ea72c0a0c52223c943088e5984b31c0451e9959864a183112042111c12f830b1e9a58140829169a8020c5a753c563076e40ba4a1c44704be4aba223c447128536561bf85b691f303ec15644478616401c0d7831121c60c3486a8dc7055a0094180801d045e08e411b80872c52574c1638da90fde293c4b8894712ea261447c896512fa51fc30886a9088e22049a6895498f300e42b293c3229925762c193d6855b365429f830b0a8e0c344ae91691d4d0aae12582ad05561da463c495d9b2a2572b2fca0d2c8a0fcc505565d8ac6230ab2dc56b229959668d2831aacaf1da43b086fe9b2b0c3418583830c9e574c6ca5655893a4de20e6c5830399594e185831124b243ccb28cfad084a44b2a5ec7690e9527a64f4932b147d26d617c82fb134508ee28582c9004a00ac11d80e302e658943c483450592154401780250a7e00ac2a6830b0a8e00741868311010e16e475394bf093236a43b4932b22fa096434c94bd02e108ee164823b2ca226cc4da860f29e559464ba96510b4225f2b28c613275d56cead983d6aa63119ca98564f81a2591e0d680ea888b11142545317835a4c5c28a563b8272591a975c4d503561dec234919925d6144ab18d6312c7624f2b26c4e52c6d0b2611882c8a63b0c2c18780bf09ea0f02164d621263a23e4164964d0466245cb2789d32ca222dc11789d3138a183c4c48b0709ea275ab28c4c3111249dc27889ceac9f08bc4a184f505de2612b26cda92ac60b1c2a8853f0d260a3ab25c2c113cd59260d69280ac670b0490842c9859208bcb195647861a0c44244845eac67250c1199632ac8b0c3c18889ed2552283ab19d63305e62942b19c8f92c422584b198984ac870b1c3f742c9a63a23e426184ef045e08cc908894303525884055964314422924973915b110e145452782c905da274ab21c0ab2c4225844b892e722ba49dab20c9e7265628e2b1fc5db0c6523fe47f932b121158663bf850f08f611c448196291211443e185830d0622443c86c841d22094c7698e9618949f58fc5258781149d58fe3be877f149158f60d69288a63b58f49088551005e009429f854705fe1d8c3b0878d0d2658fc10e81d7263a496c147825aac7f1d8c2a8853f0d261544017828f243e0624b1f82b102c60972b1ec22f2c8200942a3963d005615340c68189033e058c0f8822d0ed60eec9ab564185824c24017855104ba14fc2a896412ac61a4c14656418a7e154434d963faa7e253ab1ec2c103ad5866015801d2c3208bc064563bac762932b1cc921265624bab0cc2332c72586429f854d045e181ab1dc4c9148d58e6b0c8605122e36a44a782ed128539267248e46ac6f0c3c188941cac6b183c944563381a6183c9835631ac62133c26a8a42ac6324dc2638932ac5f58bc26b84d5145d58be49684d1126d526e358949aac5b092c143562b84124b9aaa6c5510a7e0c2c18886992a99139e273930aa9e711eca795629861a0c44b13c139091a117ab12c30f06221c6c27484b8ac4713ac98556218c4a0c3418780e107ad3e4e18683111f5e0d247c94fafa25e10947d7513da24e43b4211913ca0df0c4423a847908d6292c2308a388ea741bc3a99034ac3b0c2c18891272c3a43b2837c1f7040a41bab0fc0c7078158762128fa69f27440c2128f92a6170594985561b86a2435ab0cc30b061e0f02b0ac30d061e034406996148fe703843f9561793c24cac513561594321fcc4d555d98cd6102aa80d5012bb22ecc23c8b98abb311ec23a8b9caa7f54fc13e95d8aa7f54fc7aa82691e8154fe133827f1fd92b16562953eac2711ec61256118b220ac235ec3d3221516462c886bd26f5583e1609464ac1b1644358937aaa6b1864a9a45cd8b9617343ba4811a98a20428dcc56b23713db67d68f4d04da3db2b05c6030bea1552b04cb5908ee2d4ab03c7830e0552cea598f4ca73b14ec9ce5605a00e40842128f4cac0709dc2189392aa37198c20855198ede1d94381500daa32546c8068559201546e602391b90635580681686cd20614fe69fc913e85871e3416140d981b2027c0d34ba788ee11a45d354078f12501aaffcf9108563e2aafed5fd1f5610bc7dc55fd886210ec8a155fb8bae0b72a15c3150b0250aaac6c1b900ce0c34024958c9ea33d441338fe8abf32aa414255f7808a0c62afac55d0b02) (ReplayFast.packedGroup 6 0x25f40c7830107ee28ac4788a4310de13ec1fe8a1d2c420f7c4d7890b0c2206b4aaf906f22562204944859b0b3e224c38787130f550ff627d886f05ee183c1fe91ad11261c1c351893305c636a44e546a38c1e1a8a42fc59f0f551a8e27a82c9135e538406a929513310ff6307818f110222bc91d955f1266242cb1f931c87ef293c17b897d09fa1c541fb8a4b13ba224c45786a307fa592c90843fd89fa293c4ee897d1496225c42f8893115e28bc0c788fb1472277447f83e707f923feb1483ee91f70fcca3e46a393ba0f641fece8f14210fde52783f707fa0f7c351860f0c220b244d446a38d46258a477c6a50d4e585a351ca4f0e2a13f417b897d031e467c262850f1102224c35389508957224c440850e87fb1c5427e82f712fa241c8cf84c511fe1a9c1fe8893110258621fec60f0c222414b1088fa87ef057438a84fd05ee25f40c781ad2abe22041fb86a507fa12aa1fbc18f2abe220427e897d061a0c441fb8a272656278435384ab9126183c3088ea714310fde0c7955f110221b40d684fd0e56131425584a907ee269c47786a30d4e224c3078611143658844d646a3831e557c44388b311020c048cc88930c66514435185c10b3e1eac83782c91429269e0c7955f111a22040d6830d0622269c8cc88930d3e119409387d701a2034c8bd51998c1e18448bdc9df2c4228524d3c18f2abe220435388930c1e184416486a7035a269c2d0917b0cfa26866d489a09367183c30989b290df0c3418886a50d4e21ba78ccf191e4e108c79b4ec1831e143a759cea91d660d2476050f1861a0c3c18887690ed656ca4ebc551005e1534a5589d724212e863bf8ba08f9f1dfc5d088830f9e06ac264815b04e60602603c77d180d27a618683110d4a27a2837c1ad21e13e9e160925f24193e76187831111264d343848a3c93730c3418886a50d4e26e27ccc24b05093dae2a8802f0592497c16382ff05121d8c906825c9ed3292c7d5818f13ba16846a74dcd8f1e0bfa525c30d06221a943539640946713fc27e8a369193034c06888c893bf0c3418889df2656286a47fc30d062223fa4f4c6a713d12856186831113464cac4d64951861a0c444b2932b12a1274e18683110d4a1a9cb1c49c785b626c63b082fe90e7031c0c6486f946e4cac4f2446ba9be220a0c7c467138e574c0c7887307c621bc235818e931f1c743a6486f831e11a44b1418f944e063c233886f15a228e2439c873142a11b4505487388e6263a0c7c3b9031d092632e8248904b0614222c19d02a108fe4128316831f063c1f28f6b1f4e111411f83e5031d11ae6e68a4a831f11147ce846b10e6063c11fca331421063e2228f9d08d621cc7d58f6b09fe274c11f846706160c341c183e707b20edc03a890d143e034c0c78a4d1ed258940d48a2f148611b40ad8a4b24ba03b44f387bd02621e8a0c7c0d3088a3eac4ee8f6b09fe274c11f84c30ef226c449b84eb145e290c23683f30e12292c92e89e70d56224c44b87bd103e063c07649b1859206a406989dd0aa214fc2a6854713624c1c076899d0f7a46b47cc82189f570bec16489b090e73dac261846706160c342348fa707060f9c03a8873035a49dc443915b01da032cb0a4fa788de11a45054f9d888a3dac524846914613e660ed821288d711142358970947b290c95489fe946741bc51749dd8c1e1844464ca1f2c4226c2235c5991ed6130c235887328a21844464846f08d2269cb108a18934f26a41ec89a690e711a4483446b9ed611bc23483e7141511161f18f6b13a613bc11f887308d611cc2618a33146a13c4271925d1f3228f44f083eb07d20f6c0ad870905f204c44838a31143206a43bc80d30c1e1112439c4ff09de13c42718a1714163e6451e919908da056c4398a1524ba27741f583db05f204c44818a090352034c3eb4f99924e11ac4964f6b88ce271c4b2486f88ee21ba7b4c4f5126d28f6515846b141d274e4e98a3d08da11cc50583e313a628f42388dcd88da28ba51ec9d31b9a28f451c8477144d28f6a8383e31419274e6e6886f13a628f2753d6211355274e2a8802f0fde3a9c12f89d313af0b0412c49d393a609ec4eb4ea7aba60b1c5ae4a3d9b9a21bc51e95d3146528f623495d3149521beae98a3c8fab080c972444589fa066c3ea889710de11126e6c467138d35c63088a20944b27dc9548a3693af0c341888fe308863f7a4e9c30d06223dac2218f68938f0c3418893fe846b08d404349c383421dd24dcc9b9265627224dec0f72629039e185831101ce5874210843721c5250e1038f0881cf0c2c18783111f123e647ce8fa7093a1074073480b8ad635c2124c10b05a2092440591ec923f058c16c48fda0220d2481647fb86160c341888dcd069244a42119140880313fc27e84008fbb0be415c47b38d820aea0d7c1af0aca17043ee81c4888f021c15642c58ad62892073c30f062228acb1b930b097228d43b0851f2c5d023e0478345055a03ec1568025003a021a060c27d04f63eb2047c08f088e1ecc06080e704fa09ec4a18e3f104e471c162827b04fa154429f87fa858b0c3c3958fad1f321d1c8f98faa81cf154429f830b0622270c4c480e72c4a18144e589c729a2594c3fc86990aca526c0e289c90fce0fcc4158e3f21c5039e48f830f0622275c17589bd25520f8c27b40c18f66023c22382ad00ea)) (q (ReplayFast.packedGroup 6 0x23e073897d061a0c3c18889630ff6023c1558a07149a4aa452384e7147e0fcc1f483e314a2356450b85a106464412273c2ab011e58ec52642ab92c6039c155888309ae139c35182ab1106258c26b806b12651a8e4b184cb11050aae398896312fa19dc3bb808f0ff614042a8853f0d26039c186830f062227fc7d58a4b2552290c265873d0556234c7ce83c50d460edc8924731811e258c073830f0622220c2658a3d1106258c265873109ae25f433b87770ff614042a8853f0d26039c0c783e907c63564b2284e710de291430785a11c76353a273c30f06224aa42738924912b0c3c1888a24910722544b1897d0cee258c2a8853f0d26063c18583111106594a44ac08f12e1220e28c9234903f058c164c3b90309023e164808e855744441db9116811f023c44a818f12fa258c4c284d10a8e221446382ab293e26e415e881e8557023c44a80e7056a497c4aa82ab129d207e18683112656039c4be869f0d4a26e44fb824b24b5023e0738955031e25f44b1898509a2151c444877f0ff6140418783112552023c17c86a70592207c44b870912d1207e3098946811f0c4418792a913ca0b242a8853f0d26207c4be877f130a258c0c784d10a8e220c45e873d0e12023c444850b0ff614041868311136a268c30988970d3e1a94a5f962913c522560c7897d12c626142688547110246b444288c70ff6039c2a8802f04be0b2444a825911b2268c4ed82f112424bec48f48d98d4e0adca4f489585920b0417f87631f4d207e4be89630cee26123fdc96312fa207c3fd8677144623c452647fb903e039c4be830f062225843fd89ff1f56292c52683dd07b24aa43bb8a491422290c4ee85a109fa1c248c447fb92c2207c4b185510a7e1a4c073897d031e0c2c3bf88f109a223642a388851106231c45e873d07ba0f6444a8d592c8a1fec87948f1ac4225f40c789b707be0f741ec890f14a2285c46dc5a1225523660c7897d12c613442a38885118e258440f85510a7e1a4c04783d9112a258a047c18f011e0814818489592fa063c1868311297e1a7c3b188d890b70fcc2258195249d207e3cb834512c6154429f869301ce25f40c7830f06220fa41ed8a211ab2288c4f885a10cee4aa48a08a1d0a32448a3cbc3e307b62822389c82323451a8e185830f0622438488c84232241151e3bf850e87fb1da43a640e787fa01ac07383fd8f2e245a073c71307fa4c2c0738a2f1486132c2a340e787fa258c985897d0e26154429f80e70d260b3c017802b0a9a19dc26888db059209740f9909705a241c21fec4c312fa1c4c3bb870b05ee063c1fe86a3145e13ec47843fd898613ac42d897d0e260c34188854707fa1a7c97143fd8986207c27d87770e160ff240fc2c909861ddc0c7830d061e0c44304881f112a0f5c0d1850f08ca22143b188c711b3527c15a82fe912b26cc6b889a8903f207c17282e90472262240fc78f24f1151e389897d0cee216c38585510a7e039c349830b061a292c52184fd02ba151c254929d103e29241ee8a1f112a0f1486e84251f2d22563bb870b05ee063c44a88c7293e0ad46e6481f8cee1ddc7b496291421151e52587770e160bdc2a8853f0a9a151c40f889713ba0ba452482391339216e46d871312fa063c48288d91472292c52189e711f6216cae648d991b22416519897d0e261ddc38582f7031e241246dc97d0e261ddc38582f7031e0c34188932b1466236c482c6a3145e23c64788a19120a225c30982c913552416444850e91e3063cb1083df07ba26ac4838a312abe184491548db861a0c449958a3312fa1c4c3bb870b0aa214fc073869305ee0c3c33b88db1472292c52195cd07e6207c88d9107112e0f144ee8a1f07ba292246dc30d06224cac46cc8d90e26154429f80e70d260b3c1728f6b1391236638985510a7e039c34982cf12fa467c1728f6b13951c4e0738797127a23c40738797127a23644be89e9146a0bdc27d877f120a291c26288db1102224c4858a232c421c4a485c613059226da482c0e70f2e588c49e48f180d62932389c713136d236e3bf8ec091b30c3c18887070e2a504c523479781ce0bac4c247138c26184451183dd14a1039eb1280e689571e5c03e40e785ee25f407384ab09fa1c5438983e907c623643518a0b11e228c246cc0e709561c4c4be890507c60fa4266963b12161c5427e82f7142628343be860f0d4a236446d490b81ce12ac48283e309de0fa4b1d84cd1ab23e4c4be830b0622439487a85a12a6d241638980e712fa13bc1f483e31ab22414035892d1276249c49785a10646443a482d63b01cd23fe185830f0c0a587a478c77d0c1e16848c4471381ce1c4c1ed88ef80d624a2389c4ab01ce25f418587131432133427783e907c628846ac8a090b423e4c87a471387b6039a387c3f314351a8e4be830d062223ba255c97d0956291451580e709de0f8c1ed8d59141e28742d0910f064658ec51b44ab87d2039e073896887ef3bb4a9240e787ee25c40738962847706ac0c7823a81cf17ec25583e509ea063c186831126ae1da4a5f80e6895713144be877f07ba1c5427e82f7031e1a8c4e989290592246c30984aa8d470b244be82e3233e0f744d0897d0efe0bdc0c786a313be184c9f38da913711a8e0c7877f05ee1a9c9f386131b5227121fbc3f712e90ff617b818f09550fde527872b05ee) (ReplayFast.packedGroup 6 0x6e42e388590426029430f8b9511ed187e3fd86af0986187ca70485990b21fea437c2390ff5217e6d489d090b31814357461f8e36187a3fdc93f0ff6171c0ee88448ff71fec42c8239127d21663fd86af0b8e24fc489896d12e608dc308878111ee477c40291ad111222bc93b95ef0c66130c4b385db0e361f02425c2e31b5227323fdc7fb108b06ec0dc86af249a254a3fdc2e712251f4e0dc95291fb11f3e01c93888f2f17248b5473d80824da2398c0c725bd1abe4c095d30e621abc4a54731837606e417282f112a6247c48945c7aba6171c357c1bb058e36a471a45c7928a1abc2e385530a821cc43c4873d09ea570493786990ea11cf639e879713160bb4491479785c20b8c48c473d930e26ec173891c8e631cc44c389bb05d22752398c73105ca0bbc4c54731933e0b84502470f82725232357c22f12891a8e23b884a8c3f1a8c520861f12691a8e3518931098a24aa351c4c909a628a230fc4cd1459171e0dd81b905b20b6c0cf876b1b0916463be86ae8aa3183c9ad454d8c0a084a273c48f09cd14fe30f822c89e70b34163869689cf04e4166815089531d8c17f44a794ea29b42388a70889b113c94f444b85ba0b642eb934088931b8c3768774888f469418c443fa49221c221ecc5915ea133c62a4419a53e16449064415886e109485e4327808a301418d4311a4b2238ca989650861f012c043430d807646c2185c42f08324392180c42b0852105487542ad899a135c2698c8e8557159c18d423b9fee43140fd9058811f12540474195835a4af20c7c351213d04be74a83491d3d039e1a583572161023e277933e80f30f5c1f7401daba60072017c1f5047900ae3b5874c804b0d5c833401d803a0f9c0479625003a0d1401780e712fa063c015854d06160c341878311004a13d447f896300f223ac4ff89fb12020ab40f8877f098a06b4b1491192206439483487f713ee172444288810d4a2174436844b032a12a4386823b08763e7a03cc08f004a13d49844025811e5894017802500f228ac49684c9145d01e603c84c509a624ca03cc937099a290a012c08f2c4a0074017897d031e009403c82ab1f56292c486893714862324097815b035213f418089e711f604c43e94301ac66023a155c18f0efe1fdc91d81ad11e901e6017897d031e28ac4968ba1145d00964b182ab004a0fcc03c42ab85560072156c08f2c4a007407389f313f60fccb1489f6804b039c01289548477231c42c897d031e0c0411d4025803a0094155d62912c904beb148a38804b22044368885118e216442e808f2c4a00741a2802f12fa063c18086a50892112c0988025145e23cc49b8a4313ce238498185c70eaa1c34097823b8daa10fc21e857f0aba011491b412f805e28bc4be86710cfa273c15f962c804b009403cc08f2c4a25a2012c97d0efe063c442885d0d4a112c0ca888110da00741a2808f0e560c4425384a90b8e1c34012823b055601e4366812f06f60df48978ebb076e0ee401d91331e5208248d8412f831e0c44156837f225101e621d897d0cf6063c442885d0d4a112c0978449118e57542bf8845003a0d14047872b06020c441be8f9f1cbe0edc1dc803b00f22f8c7d18ecf104646c444780ab11cd0aae188830b21ca25f433d867d011e1cac1db83b921d23c5494c900484772204436818f110a21744be86a508960654254870d094e171c224888722b6231c00e8345011e1cac180830b062223b4483892d0476439487183e506f60f641db8a3121ce2864874857f2c56217a11dc8ed12fa1dfc352808f0e56063c1808567062a208c4149185111e22b42bf83270d0e1b741c8808d0f9d0096440886d031e221442e897d0d4a112c0ca84a90e1a129c2e3877f0892231c00e834506021b542bf802511da08ec2ae922f062908ee04785510a7e0c2c188844d21d500960c7897d0d4a2214463877f10ba112436a857f110221b4225819509521c3425385c710b20c0421f843d008a157418c882311d2223a00ec01d004a023c1558605047608c46d489d68557023c11d802f061a0c4415594bf0ec636a4047871d0aa214fc34c874a8557063c47c423b87be023c01780e713e627fc49289ed13e2134c11d4025803a00bc04780e712fa063c18792a107be482498e83ed13e627fc4fd89ed140627c42ed8a4f098a51d42d0860f27150076017818f004a00741558499088d0aae04785510a7e0c34188813908ca1d8c3b482ab076e1d2c226cda90d310aae1868311027211943b48763011e4b341868311027211943b78763005e0c3c1f7962121e20f5c0cf82ab005e039c4be818f13fe27b4501890111b62692155c02f07de5884047802b0a9a481c3a7860503dd00beb1d802f0556023cb26897d06220f6c3cb84ef07d20f8c50c88ef143a28846ac84cd0b4244ba155c02f011e59341ed8a190e1e2872017c08f2c9a25f40c7802f09de0fa41f195371ab20aac273844d144d139e4be85a1011e36a4aa642ab81ce597a017c2ab011e039c01780250056007418883eb09de0f8c5059645120627b403592b70192249c4c684cd01563c9a155c08f01ce25f4015801d068a0aac1918a27112a27dc95b83eb09de0fa44ca890909e6356451d892f0192168426680ab1e650aae188830d031e440428c9103068a023cb26897d07d201ac6ac91050b4228c452284cd1275))) (q (q (ReplayFast.packedGroup 6 0x24e621d8425198e512c65c493780fe34e42ae83572a3a350ca258c891aae09bc699493586ae01fc9d949338fc21e649df4931876232c2497c53d0b6924b6283850525f924ae37b8d2b0dee10bc686492780fe140c2838c110596540a48cc0391a5109be2b3826e920f0ab41db801291c70ab41dc80128edb0dec2dd40978342061415680130eda1d9c2818505012d0dde2a2869886eb140c28386f906ea1262134c34506a6241a0c3c20729d901fe495892d1232249c03f82691a66199412f892b0256061caa182ad00264fb44928d430296351c20d85070a12575c6a18d3d1aa634e41a388e30ac60114b2c407f80fe32a413d8ca480ff24ac1bb807f125b09ec095407f815a249c03f8187123209a46998d430256351c01b86f3248e358c1a2857700fa34e43d88425105a22d2495c927123209a4378856f1256358c699492b924e15bc48c86f104d2358c13d8d04924f249c6ab827b1a5524a601c93ce924f09f413f8cfa830f0fc4a2581869243157493a48f9869253b2134c92104d2099c1328d571a6a04ac37888ef0256351c37888f8924b0ab41d8801291f3140c28388f9087e248e5d38bb292430ad448c491f84023662137c26f274513e68c2885109f124763229484923707ec9f24919923209ec1388d08923334d41398cfa922f110c471938d26bd244e2c585b6921f014ca0c490da8b60e7a485c21d041608f2484c6452415241e8eb85070a1237246de8359287a32c2471c4430f39061e2828507030e51144718d1887ff55cc00783fe84db15a41369510920b3704a2a8d7c9207170c3d546878cae19644818d428a5b1a1c29691789207322469949018fd2202a47fc5a1159523ee2ae8045063923aea0f91a28753193c281850906fe518a156c2ad11d6140c28283a891f3140c283843f173923de5848b0508e22c2a1d4cac1173213245cb42ad8eda0ab43b384c307521d3a3a4c53117c50eae0088ce487530ea4a2583ab11f60ea4a2583ab086e34621d5c3b3084210741d582ad0c0a23ac2828dc1093a34e43a483bb19b51d26101817f15a50eae1d58d0c87531d9c3b684c3055a0ea43a442ad91d60ab447b9458855b140c28282ad11f213142658b1a91f3141428182ad162a134458843a991f223fc21c83a891ff34ac21b83b31bb123ee1d98dc491f323ac261876d0ece23dc3a6945891ef23ac281850511ee50dc58448f78a06141471148b981a6183c2f188b8875323dc0958d2b083e10d468c8d0d06ea0ea247bc42b1a3923d628185072a0611ec479c47318e523c637788ef86f6491a476c88722b6591a475c4c303420622474caa109a22ab2473cd0902561be468e48e39c360a046a14187830e34ac67d826d1a09061e0c38d9b04d6355a03fc05700b201fa470c6570cb237146448d8a91b711dc91d46ab8d5651f2323c2bd1f3117e6323959a8be317c42fc85488d1f0274a99468b8d1e1a2c2a4445da86a097209ec45d027a117a16ec16f0e4e50d416e80a111b31fd49544191856e0642469c7810c69234606888709193153c0a748bd8ade1a6a2ecc56d0c0d01be0378cb4897b05bc39384bd081e0b72050c0a10bb207ba44ac4f50311220e27a887289db489c0c240df82ca13b40c440bb81be00c2059c19d030a02cc05d854e90e306b4921445d88ba35b435a825882430004006812090df1c6c3a5485f8a9220f42d948598b163652429c03700f921162c695528113459464d8793042a0222406d18b284d007600e960a8fdb0074adc45cf803a173a0b6c01d02d91fae00e87ec8fa7007497046ad803a1ab238ac01d10191abe00e94ca8c3b007430e466b803a455a30ac01d0c29187e00e91be8c27007446845c7803a47122c2c01d0fd5155600e90c68aa700748c6454f803a45522a6c01d22b100c600e80308a9300742aa436986d216da185c4d528a10c16215830a828315140a042438252090a159c56f0b090a6e237830483bb011cb2d41938cd642ea072c03f032503762b3951e81ab15ac70840bd8582326203dc55f0cb500b600e82150b8e0372014c6632509006e05e854d00f606ec0dc86af249a262c309861f09ea4d0c0b289970e2a0fac4cd878109f602fc8a885c70c220bec2a9802d0a8200a42a7854907be0f9c4c88023073e52b406a801b0bb618cc2de88b70d3e213c945941b1325006e30986af09ea150400d9171078101ee14d82e10b8e077430f80e50c2606dc0dc80bf1dae0fdc3e983df07ce0e941d980231dea0acc101856b1dee03ec724834b00f50ace30986af09ea4d0c0b281730e56154c0dd802d03723f247e78fd510a610447e8429b8b8e1534308861f0c2606ec0dc86af249a0bec0db80bf07d613d49a18ed707ee27f40b283df07ce13ec3c089f913de27ac31980d5116e22bc42791ad25924a2c47289f503ee07f41598ed91dca2764250829b0b7915364b983ed0c3d02f6309861f017a1abc0dc854c8c3f1abc30f87850472211449f82e124f2252a30fc5c70c260854357878925a208f20cac7810329184e48988450c260b9c49f46138d5e181430f86af04721fbc15a85c70372084ca7184ef07c6119c3a883db0ce21bcc4af897312b225e4309934690971e1c95f47fb84ca3d5a30fc1bb03721abc926861f13fa212c49a461f8c3e21bc0dd81b90d5e4934500893905c6217a30fc7fb046e) (ReplayFast.packedGroup 6 0x122c38143238d2601bc32f8661064501be5b686928023004403746698022211232cc0110d1d194e008885e8bf300442fc44498022112231fc011290d036600880d88bdb004440845cd802217322e3c0112bc5154e00885ec8a670044a0a450980224b12283c0112ad514160088c708a070044a89444380225312206c0112ad90fce00892b08757004494343a9802250ca1c3c01120c50ca60088d668647004431f430980221c02165c0110cd10ab6008931e84df004499240638022018a115c011045509a6008883c848f004490b41b580221b9a0d3c0110b8d0696008919483430044392412b8022154a090c0110ee902be00881a6815b248c5ce4097a6da0e843ac40858d5a1bfa03fc01100de0cfa02dc03f007a3d0a029c58926f9004e43c84d88023014c00985090a0e025c0088345287a09a403f87670ee204ac05680450692491c0a586fd28963784212810528022482029c011068a025c28185090c9e518a009c05b00220d1413483130a12141c04b943d1bca475c1d480ac8023016c134809700fe014c057837f015a15740428e0d2a3a0ab40098011077233a2042c05b015e021468e40af80a60df404b405380a602bc281850709321b42057c05b024202bc68e41218296025a057c269008a016c04b814b015e0484714843b055620b441487cd115a06840428e0c834309a421d804500fe0ab400985030a0a4684430950e824302bc134807f2896547470640af84d215ac6a3408584d2512c6448e2904de364a029c05b012e01fc0d08053056a052c16588e711c633a40bc818515b9014e360826900fe0ab40098053015e0214a8e85630ace0edc721408584d201fc69584230cae238c04240af812e1dc43b380530dfa1b042848507287a016c134830300fe069428280af1912103420582af01fa009c329854b24d20e7c1238d2b11ce34444968cff1a2a238c0da829300be332c19480410241091e2848507012e50f4134830300fe0114a7f8df51b72366c6bc8e0911c606d4149805f19ee091c090c08d0f3d02be134807f055a004c28185051c3634642b388bf008a10ec39586c924e1014e360805b04d202bc05680530aba04ac02292fe815f512c03f85070a0a1bbc7068309182630541f98c10810b332c02091ea80b704843b884670ece09a4042834700b6110c191944b015e0e1c16686fe870f09a4189944b1256025c1bf807f0a0e141499193d30c86104c07e92330ac6159c72140af84d20c4c191944b125602bc04b837f00fe140c6658d2b125a010432c91eb08e21b3c60b8d090c9e5582191cd19012e0dfc13483130dee0c8a1bac64f26450c8e233807f0a06141ca818309182102be05780968243238c0958269010a0d1c02d844306460484056807f00ba20a445683870756355c3658374875709a4042834700fe1f52090d44b0242350a1c3cce52896322467b937319a902161568013010a0e1c1dc8cde870f0e1c04b4085810a025c1c380ad04d20d4c05283231a7a0486134807f272502161348097055a004c28493a10242238c66f83b71be2021446b412184d20c4c49584171271021604b8509274201fc41687e923a234f202dc05b08ce01fc2838509183e0c2428385090a0631a4635847718bd016e0428269068e140c283950304d20d1c04b807f055a004c1dc837f015a014c2ae8323062a208c416882922ee1f34433879d0662120c02d81210d9634aa191c269062624ac20b86f728960eaa042c269068e119c04b807f0a06141c1848c1318560214547832307ca30b2184c1a50f9109a64928d3904d237244718cdb012e0df41848dd900fe0ab400985030a1215a434283ef07460edc3148dc11baa47441038533239d1a1607d80968a57474401f936688df151429e85b6865f305c2388c128647025c03a82ad065d09a6184892b08ce3764470809700ea01fc15687670a06141c3b88509064602b437d855b0d9609a43428c8118ca540c45d80850f322a94487832f81a621c2191c3091256025c03f85070a124e846de837f065e1a1c295832305963082191c5030a1211bc1918c628a57140c28388f50a551a1e184892b08ce37643b385030a0e1dc46cf86ff0d9e14ae640838988de31da197c4670ece140c2838771124e1bfca814309924a0c244718cda861324946868925055a004c052850303421414184832f1ba90c2649283091b921bdca258dc5020a01fc3e58d38861324941c488f1002200f41844389811a022c4824309a89624946e28105012e0e246de88f12a86017c0a58d9f015a06c418487930fbe01ec69c43758d0e53fa04bc52b06ea23bc69c945f06ea488c29588ef1a72238c49d86f3012d23be4718375199e32a4295922300fe23bc36086f90de602b40088d5706ae1a1c21d951491df0dd4654852b120e23bc056432f8e8e0cba483ccfb062624da1bac52b244624c41ba8907126a02b2483c90711dd24e6a258de0920f00e403f86c10df202b4029835725850dd62959223120e04ac1ba8d0c920f238c4988907055a004c8af82ad002624e41d88dd4927300e403f91d1040e1f9c32687b9127205cc058800f023524e6156801307620ab400985030a0a4b1c03f91d10fc6471c2b2891b253635f42e094551b8124c61568013127224c249dc2ad077a004a49ccca511c6328403f893901de20b43f482031ba1)) (q (ReplayFast.packedGroup 6 0x181a524d13921da0d2488448ff91fe2b22523d0fd087243d2522d4b3255e10ca521c27b04ca3dba520cfdd04ce3d1251fcacf179e0bac5df4a3d84fa4aba47ec31311f9214e1aa88528fd7006c3f5491b8aca246a22ec66508b902ce00d80b2923f010448f49c98efa272251dc1ab2399169633285a4931f1e244c74a39808e4cda393c66d0e4d28de1b695bc946b0dcca974a338b260482518c4ff2609072e0d881ca945f081c67645cb822655da1d4c5cb075119aea53866a945709ec13e8f82937310a44dc4433945610ccaff4a2d808a45a2515d0ed21e610e47c4441b94563dcc20d90a283cf4db40f394988cb3026432c42bf857e48324dcc42f137128ae20b84311ef128a631e864b1385289e210898721d528962a1801f20e9288e1a7909e91e723cc6404a218eee19e436b49ab9356316250fcb59176a0bc45634a17942e47d250ec09d03e51c3e91a898524ae1b221c4c47508f60e222e3c26f0b8d11ae3bd846b0a29054e3878139091e4e840a946158c2a04824bec97d0241286e3c2874e943351ac13d86ba942f1da44be46fb8d5a1bec39f8120942b01b483a45af8b5e152246dc77f0cfa529446d4a1187e64bb2183c30714222f5c23c8bf6942311d423b8bda941f1c6c0904469941e11a45fb846d17d911a6508846917dd283e5f38a0f17c9284ea149610942311dc507c47117c10c1e5e98be708f62f920d0c5430a961afc0d041af860e06ba506cb8b170a135455e4a0b82da12ea504cee503fa3f52503c20303ee3bea091c4210245281699c8ac09407103c188472785aa044412e416785be059c29b82da89831c9c2604a0194023be40fb8ee2940307f41018fd28b4715746f685a293ff134c2688acc8dbf19dc5bf45078a0e55c42a446b5808a3b222f8c6b90b2d15362a686df2ae21ad42f843cb840a0f2a42fc9ff1cf110f621e885f18922bea4f5c9eb1f8d27be10289ee93ff07dc74449fd808e57d24fdc20503fe399a4fcc25f0d2d27de71c81fd04063f62471c8e31dc527d629c85450d2527ce2b58ec693e307dc83649ef83fe3eea4f6c1f720b527ae0fb903e93d3175c0f649e78bae0482470c8e1205d27967258e6b040e3a824f1c2031e1d2786103902c85372d545a58b3916b20a6c5a849df841207fc77e4943a18a250c7fb49dd85ae270a4edc3f305960a324eccb5d2c2630424ebc6b724b527560d1815093a700841e980e291d710ec47549d18efe48fc99d49cf813a07c24e6c56d1369272e1948dac8dbb1df436e49c98efe1ddc64949c58ace15aca7c903c93770fcc34c49b988663eca4dbc5892ae11bee35686fa936b173430349b3821a14da4d7c573273a181a342c78d0d0926b60088342935730dc1728c1693533cb43668f30934f02ac571468f8f1a1a3a4d2c011068110fe1f986990a721afa056c43f0159268e03681d093434e5c12c499f8d6e04824cec06903ad266e24693449323264472783571e4126662a2920e932f0edc5684995848e075a4c9c1ab035229c24c8cf131e360d44726498d8fea04f24c5c437087641c24c4c437087640da4c3c4370d912616364843b246925f696586b90a9123f64be88fc917f3db445f9495206126062a581f092fb25f4800834d201525f61a98347202925d6a38807c91d323a426284c7154d25ce79586d31e6525c699793f892db10344b4c26f241d259e78486cb1e1925964b28437087242b24b2d0a7087643324b1c4351ef925866408c8509aa2c2a4afcb1d09a22c62219c431086610b487c49598cd20cfa35dc6bb1f1a398c1a58f948d771aec1ab83491cb91aee72d83511f091ade35d86b70a9112fe0b684be92ab07c42a5825c92a73fbc7fd83491fe12546739902d06ae401a4a7d0071e9a10dc815494ba226436c75683491d690096741894b004a3a124a5c34906963a1a37ec6ad0df9112e04a844b03d5251e04980c8927724ec30349458ed21d8437e493f830602ba429c4311b1a0c9c416800d0f62214a49ec57f126924ee35681a69273153c15649378e860fca49ac55d269124c60a28442925b0514057492b828e02ba493c7d3015d24964928ee90ab23b9a492c55f0aca3ce2491c78b07dd24862a78150921f24143f344138042104a483c17d0e762b92482c03d0c9a1ee499948f5a70206f2478d0bd02f63c1a477c5690086510a473c5650ad23ee2448c86708f91f1e1978b5c8bab1704a2e453785960962295d20d053a161c2dc439f8baa0e7a25bc4b7138513e639d85e8893b0b5c0f84123820a05ec01e84f90f8e048a239c08d0a550ffe2b085c1060e127432b88910a6e210442a83fe865f11cc19748e3840a23861018f2e88e711ec2398c2a917f3db4140826b212522ee76d8ff902f63d0a430d49117b62f542388bd690bf13542638af2908b05ac0b38030907b2d645a98eb11695204609b80ae8fab50d4a6e47cb8c8615b4aa044e58f0e139428f47c988ae12bc2588121002233423cfc78709de147a3c9c13929c91dd6016822c8ee30874050444d86c61132036c06d00d202ba3b3c1150cde500a392c35727251c0602c835110a51bde2ad91608dcf0dfc32794308da31bcc29c86988d931b243688fa5086a3e1a368c41d083e3e42364d4ef1f651ace04e80ae8d1f1acca1246138ada184caa346878ae64facadd865f0cc217e430346858d62) (q (ReplayFast.packedGroup 6 0x1e0464b40bb81b602ea5f0c1ad2c6900ae3b2802a942f3b9c9e88f1a87fb1d8c1fe424984924abc5f049d391c6492a16dd5d305b60b1c3028696933f0ce42f847db8ada307a357c27b04fa3e4216dc3b705b5180634e81d5133d165e2aa874c85ab02bc16a8c128a0b1c6caec449181aa15a42af90fc85b732c403582da8623355c50b8d5885b70b6c188801b041a0844027814f074a1aba16dcd351a860b6c658823705fa08bcb21849115822e7c1788b528923006c300898f0e9a1da43b587170aaa14143ed8c130b2e009c4e944878922121c19e4d4385b60a34182d53f16a50b6e10682db1ace0af46a142db99620834182964305b654fc55b8b5f05d62d326a9d32d17710c1665882fd0e9a1dac6a9430186020c126b3ca510d913566ab4900e9aaf40dcab390089aa71c6c28f848914461b22527cebd1d4a107c7574a459852131c61143018602293c21a8a44949f0c0452790f2986313142688c30940b28145cc4d4f868a16da182d13d060a43e420b91309a8f0e9403c4cb1858e32c26a1c7d50d9134f612c8133029d294652894dc996308bc11b85db2ba632c469ccb5d2c12293269ac37b28c132c61608605041a08446584d339366053a658c18d2a7e1f543648ac105e22e7a58ac35729d92946a1a91c29347074c4d18727048d29365ad8b5914c22ce4308963c85b70b6c16c872128ce1b2250bc435083a40a2479c3b70f150c460a589970621059e0b3825725ea18fa0b3c2df02ce067c97a8cda849340847e9901b04923f92081c8e3142e290418b882d0f7623cc133810302fa3f9a471c27b11c523ce7a488f31d91285e55086b51481040e13d826714823b640818fc891e731f47a748e384ca53b47b345078fea54fa081c10326d10c46160831087131da43b7897c8623141c1a2814b059a50c416382fd003608440fa86050c0617d427988e32a7e1fd41db8311031a2b04699838927fe294450b4389871223ca471c34515ca2d7447184791629238e4ec88e28a0f0b0416385069407289434e87f28a0f280c07d8211076e06340a581450c0a07d417e82cd09e6141c0338cd12a96006429b953f149a3042522c41f21c5280e1638a028fab1f549b64a0385fa0d9c1be8211059a051404180810fd6141e00d821103ea181430183b70bea1a5c2838a03196229145a94a03aa7e280c56080ad1a670304771817f205534ae5b192551f42108c7c64d299d6e445486e835121f9127604e849c9a3b006c0c74d19a9163bfc5ae4d1582de571412884c09a23135c5634d0d94ea298c15b8a6092cb1b3c3698f3a8e2b1dfc9cd86b78efe1b520c7c18f09d91ace35b920c880f162465f418f818602d438a409981321aca0b8c019279504be06280b70a9d01fe203807f067e007c0b840e7831e039c09748bd917a3a6c4b290a493f7252c01281fb28d50b26164818890bf27ec42f4cf78b8633da4b2c34b215d20364068d2492c725947b989631f05279e4f38a94831f42a40c78e929a13170c8e44d05964233ee67d8b5e99ff2b1c1798bb495d70bcc1748aea991b133c6464cfb85e62ada4f1d0a727663fe2375c6eb13c533de2b293c30389288e206840a917b22f45118e9299db4294a768ff680db00840364ce987622b42672cb89170211b45bf4cdf970e178c5c54a15848e285222dc45b12d1336e5828258880704e44be85070ede100ca9d483d96be20f45304cd5887e0482667c357030d332e102894a998f04e46b6957103ad1a2e2c483d6834f06e44f6868b034d32e659a8b23056e2c8265acb8916c20adc5a74cb196aa2d742388b58995318943f980e127c532967fb92af2149328625b80ae993b0ca42a44c99a6362802649c68126de1fc2512c625144930b61ee833e93e330b410289f0985b30b48174a2581c208b20f6c21d1926191c0f68a2503d5324e10e930e9913048433486be80db007c0b8806c8dd707fc1028fca8dc315bc37086eb0d1a26d24f6c5d30bae06924f1c9ed1ff91a2634489e31ff932060fe8fca98ef2c1412e489190521b2c4484689840a38c2341c6890a4a1a0a638d33522ea2bfa4b3c9671e2131ae908869698d31ce4a754c6595fe034c95d4c59812a312611094c0986f49fcaaf4c2d83fe3f4a0d3c6eb0dc2069a45ec355068e3a520d3c1a707e622f2615c6112511307e2c485b6982b044416f4c13960a096a4dcd1bb1fed10ce4dc8432980b080c79c49e193c244fa525c54b14952fbe87a8a9f2065238e8778a9f20592386470820911c52fb67a5950a93ef15a48a4493b9dae27da29fc543243614fa2d6c56d0b5a24ea30fcb050c3d2f8683d90e321be092482f4bbf9fd24d7c8124ba78eca08b25d0c19d03092db613d8dd0944f14e4936470f808a49ca364c70f0d9210e45134b1596ba2b945a9955516bd2bce57994d48b8f15cc2e6873f0c0d0e7e3a0871b073e0f0225bc4b70b8d2c46a668b05822204340574ae596ba53c45a74a47a8462b945234a0f8f12283a4cad2f507e50e1e1c389948c6f1d1c4d745078c6e141a579caf321520d1c8584af3869a0d4c84f4aa1808e2a82572d423193a10dc8a247838f061bf2569c2d3155b4ec412e4aa58a8614ec2db46b580821ad2550c03f00863b3250ec163143929460338cd0925f15144974a4f883a44b2526c433255e55944c48f548df71e0c37d4a4b8a7a) (ReplayFast.packedGroup 6 0x5242c88509131e03cc2998a512a7e34122c8c14901e614cc5c6953f0b222d4a5c6c3df02cd260604e82d31302304a16ac5770d2e1d1416a4b7ba95626549f04b198cca364a569c2c115a312a49064a5185a635c2527cb2705da2af2526cb8d27dd0096a35802503f22642522ca431ea10cde19b8d04946739b41ac900a944741cc79c8fb52292426401e91d493670bf44d9943f1956288a4a5cd290e6e252a04fc113013d28c63ab94d2921b067c4864a2395ca2d745ac8ab716aa06ac67845c78ed21d842e3490d960a169225ad46b0406264204fc09f096a2432507d0c91efe05ec78647278da652d20b3c3ed058208c417e84a30e4e059a4ffc2f1166d0a6e14d8b4e8cdb19b469e49f784123b9a3abcb350eae2c9a4d9cd3d25ea26ca0e1c1c329f627da251c0af160a128a4c6ccdb2912095a21ec43d1aa6263447f49e397e62c62396c62b0e59263626784d517551dee17082ef16f5141e3bd851687370e6c2a444339ada26320f4c5070d9105ae22786c8822f006c01881170191028e0b581e90145100e1f28a4a82070b340814337982a0bbc566413d95820bcc5cf410382060bf409e83370e8e2b4416380d50e7e15cc324823d068a006c4ff84330a9624dc33186650776100c1d28221015a278a4ffc57306ed278e6558d9e8867006c2f98548866f04f417e810300360b0416383b70bfe00ac1fe898f0e9a283c31f8555066e54fcaec830116a504f606a86491792192408182c1058e0354a42824107c60edc1ec83bb135a06346dc836708662d4ca9f87f5027a02b24e8d60916b9040e06a85db068a192411e816d0ae60e941ec83b707c60b1c2798d630d3224dc3318221249a0eec0c681032496164447188c985da0b8455d459196422adc5ac84d3140d040e0c68b530b22040a394c42121451bfe4ff8d1117691bf604088c88b1f125c34b424983a6163c3948a3281ab0354095c5fd1acd03561f186fd01aa180c302812b04be08340fa83452ba61a4c9b88aa90cbe47d41d983a5015a092237ec28f0255035609586030c0a125c2fe82112bf20352356d5f9051d04ae09585fd0c0a1a5c3f7822f0bb628ac69c412b845e180c2fa85fd0c0a006c3c686ad0dfa04ac37f46fd86f6006c2fa86030f1a1ab411785fd0c0a04ac37e499f86fe05524c3d14f04ea09c481b4985801a01f24b8ca45186230cc2658c2e825717342b9948107b204aa08bc7d3022d22e63bc88b88867119c21944a3813a2b4a188c4a309860c42239c20708e51886310899e81b7142c06d443f8c9e34d2114c5d3045102260d88088883f1d8c21f43ff883e0ffa191c56f0645236e17c8a308b9f15cc2e748d98e56555235fc47711b513060b784c089470c4c4c243118626261a182c47b13a10b5e15a897082db0eec06ac3b3091a035418882c705820bf40b685ff076e366c1fe898f141e288c31f86c9060905b6249848d01aa08f418882c702960b041208a4b076e0bf435f89b5009e052400d8363074a128c10f821d044214cc039812102da0b5c8f144a3831a128c46c953f19f5236646c89e289472c840c68bf086230edc06a9211290a549c17f87611496123424983450bb60f641be8363074a51ec20584a30b222b14646831089472fc425149e3958a281a06ac20d05b60a3c06a44a3958a128c527831123ca0164a7690d68947278c5ce40d598fe0edc16d82ff0ec218140fa849308ce0d142ed837d06c60dec1d28a4d01aa41dc52884b9158a522c251911100b23b0a63fc3b710e5128ea458d8d04e239ec8078eeb006a4e52248c491094646cc0558c6118fe4ae463d4db981823412522ca45184936b6902818b02c214325f8cb3705e22aca58ccbf917e2133c56a4b13915a1a0a1cec7590e360e74286496192c22c6458e84c71625367e5008248991b080c78c4a0989aa2f924f1c9e3191a2fba503ca07141132363668c8d21f1366e01594a8992305fc0be8eca83c3022c9b491f903c123d601f88f4982b0bc41768b3697970b8c5924acf979e2b3c26a8bca92c3258426a84c91921095e12c8c1504ad32061018c80971b1744a5592b48b232e345608a6b17362e74069860f0b21366655b8b2105ce2d324d6d1f107064d144d64d9586c61fca6c9c25904ae04449034229845252226c6cfff29da42b2515ca2b1b1709c413a82731ea928ae5158fff04fe3d0a6c2c0831afb020401843898ec60e22527c3111bf606f43f387af00fa293c8f24d79a19a430436590c89ae32c1412a40c18182525c7a64d6787660b6a4afc065061d23a65638acb08e22b0a034c69d0fe601a2248c8e912bd035624880d5201e156c8054ca188a611446504d59835a0e2a6abc1130061350e86a942720953256033836719a12b165628a0480db01b483a48d991b2095a646d4ed206d19b612a866d05bd317639f874313952aae39f87430a052a8e3ad9280949b08bc52649ff93fe28124afc95f154525866468c9492bf2abc2658aaa91db25844af84d309ae3252287c8ed0a1d30e63bf86d883bf0b440ef4c099ece4d7c7c34afb8076011472a40b5816a030c4644af98e860b564ca8698854b067c0c242a385460a9416a89c3015d2b9e6048af915ce2bea57cc2f105c630e20e8cc5d05e22be2034d42903a2163c03483d6996307448c39262992f0bc455e4c1f8c22225a06dc9c90ef6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x313c83f8e3f08de3a441a5908506aa424c5f1909b068a4fcc7b8908f086e113c84b95cb032614641e88553093111be6469087037a1f9c4158fed189e41fc71f834527e6327484e87df230a11bc84d83530692424c8428f71211e10dc2279097287a0ee41e194111e0511be07d81bd0fce20ac7f68c4f20fe38fc1a293f30c9e16ec23780871932424c2188f709933123c907908e991b3fb4627907f037a1f9c41593f307463262627cc4f193a42746468fed0aca06f43f191c70fbe46141d083b1210e425c046918f0516133cab94c9d876641fc0de87e710563fb41db93f31933425c21b8f70837b3fb464c8f03007e3274a9f81bc993b3fb464c82031e0532667f683b520fe07747f6820507764272646cfed076a3c0c10383b32139313e1da8f02987b0194404411780ca06dc02480f5028a24c408b8d57015d24ce2af8e0306a224ca619c373061d2f7e1a88a8180b206e23dac645286102c604591630f6a471ca0580b105d64f92501c56f0dde25ccadb4585824211249788584939f1d8ca5e49c981660352346c7450e821a3419485b492e71d143a083f31939258602b81b890ef0df41d545759cfe0d5c8264541809203dc1d544bf87b6514a248c87706390a2e01f93830a9d04f63798d62814730bc1d280b30c9215d40518103132e0fbc3f980e10bfe0edc41d85730a7a14ec29c813d2aae0a2ca3380ae851703841608a03139e02ba09ec301027a2caa051c0a30166192429c8155074a1fbc1f7823d0fe623dc9bd40a38fde17fc61785730ada15e441d83bb0a820edc1d2849102aa0d9c0518b5d0102020c17f89870ec212fc4b040a38ae615d42b681550a8214f404189d512422f3c0518579051635b45028c3d16160bac642428b84ba0a2a248c49111ef04e40a844918c920f641d283b7107602cc1dd85750ae615b42a0853d02aa0204041879502aa01d44e48301141615e42488bdf15022f9423492ac892315e42488d7912e653a425380ab11ed30c6af986d30d9e40ea617c649184302cc11e4a05a41e0c0249bc17f156520ee1dd952685470a8c66d47bf8f0a15bc39f85ef0c7224dc64e470382b64a0a37fc6ff0f023d1a37fcbb10efa2eca35acc9911c11aae1b2942087ff16041ff42db946a0b6a0f1c5c303c517661d485d88213010408492c08a232a8435a4507a14a0b147fb406f8ade01ba1adc6ff1409055e5ac8a61035a2d2c03a835b16720344076815722b62d54443947f09ce2d721adc23316b229840d6807516b61e04a3c92ad110e2d448ad835b01d21fcc1d283a3014a08bc59080ab156e4814901893a86b7221442e883b068a2d2c03a832106b64a9c2cc8ae516aa5834247878d059a1c0a24fd15d01d1055e09884fb05f206b407687bf0f7a456c42e87a3110e1aac0ab85110a0e0fc4261849f16be464c5ab4c1d883a4fca3cad20f021e05422a7c03f229906e601c8794805b06e42a781f103de00b41564c138dde0dec1914c118c9e1db25fac4f503192fce1b88102810f0064010808681c7018407145f1889e17c25e8c1a911710a9e15381d2960b0ecc0814a2397062dfc2668abc93bf39241019520934343ec89f83551d891c8642883fa8df3175c0f7452f8eba50ba293cd7119b6058c390854b05bd114e29c853d1341104e39a8c4e87bf0a8466d434397822f741728bd08493114c4b441eb8a5e149c2f540f388260d0a06bc6ef03d502fe3778b04816703cc05f80fb01ae02cc0a740d787da035c1f385bb01e61be427641eb925e4bb2059c0b301e5035e07d80f901ad062e5728a4682cf11e45ae40d7aba603cc5f983e701e6035c91394f50a32062a06bc2c702920f9c07983ed031a0614152851902c205940b1849907be13d41d883b70d2e0b0411b823105fa059c12481eb01ae113c5fa8d2b1656277c51140d781e6035c02787ea97eb1d5c3bd8ae497e702cc0a74bcf8266054220dc41b1bfd2f2ea4495fb0a1126ce2b2929729cd03ce07d80f28d3715e4b03869a81e726cc0798154936703ec1f383df07d60b1c079814f026e4d1415a83ed059a08c44d94a4f949e2d3a2e5cddd0b964ffa5c6c35506a639da5bdd549155204645724b05abc24bb257cc4a304252b5e91e86dc81e708dc0794ad5811a55ca554c8ff157928c65ae8c2718423074aa88c1094233d748288425209d03ce07d80f29397520c9ac8bce8ed71dac26984d115ad03ce07c80f28a974d04225854b19b5270e3a28741138527164e291c0932b109475c49558aee2aa23b5cbf909ae2b5235fcd9911922f2c5594637a14e10547be40f387d603ca2c8c6ef0b750a7614e849881e70f9c07995d329e90dde29c837685ab1c6ca3d42d397ea16845fb40f387d60b1c079409d813a2c14169895481e705241f682c1059a08c417e85910ed61a5c31b82d5127614241ef899516f603cc66d42d585fa0fb43b58591059a1a5c3a089cb04620b0415a8b2107be1a5c3a082d5132a1a6483e8121083e11542468a190eae2acc5ed8bd30d7e2f5a3b5c59104620b040a4876b0a120b7427b83b7280d1dae07985330b2205241db893b16422e34a9f459185fa08c416685910d2e2be43a7871d13d21644166869705fa08c457c874f0cc21dac50882c11b2628c257cc69707da15cc1ef8af894630fb449d83e716421d5c5598a432be228c22c8c2310582) (ReplayFast.packedGroup 6 0x324478581791ef91dae77381fd1fad1b962ff855512f91b46559876b14122fa22fec4771619175607687c511a5170e2a286d08997082c93243938066032472242c3a6a6591a08ec1d52821028618c882d0f9a0424007811c80e33d540388fad01423ee41618f9107261af42658e6487273edc1618f9100e23eb41a980a11f720e4c7aa44cb840a573a038c0711ea90c4602b856306ae4eaa038c0711cca0b0c7c880a11f72158c188834506c63e5c02c93aa862302847dc831107270b0c7c8836b840a53b2188c3111f360b0c7c880711cca00ec0508fb906ae0d2c7db8f970b120dac76983b91f660e4c0508bee872717042b1914d058a1f7c3f19185238e47cc36484cb089e0e341e1833a86d702847dc85c105863e442b18207011a077c2a789b305163ecc3ef872b02e614648c284f7093655ca188c0711cca02847dc82c31f220dac7db839306963e5c2c483cd06760e9c1d1844f1da60c441d6c20705890e4e1618f9101423ee42b18e3f105a1fa41d3922d1da50dae0508fb905863e441c98357030e53b476981fb189e3d92038c37d00e23b4c07b80491eaa1af47db82c31f22052caa58f97069227ca038cf5505863e440508fb90ac601c47d981df1f3601c40508fb91eaa081c35e8fb706fa0b0c7c894ed058a0d243648f97089e0f34a1e407186fa146403883a31f3501c60508fb91eaa081c1618f91008e1af47db807103aa50441e19462861f0f349aa42db8dca2472050c0b305b639940508fb7061e3e0c5f987b4861f0eec76983a51f3602341db8fb31eaa362c101817f11e902861dd8ed31eaa0b0c7c883570142362c9d942db9eaa0b6c1dd83b71f663b4c0c68203126d0b6e35e8fb705863e447aa856b00e207d416d80d5042208347698f650a9e1f7c8c2830f11f23e5a187c071061e50f43c983ee861f0f0c1e693911f350b0e7aa83a11f360ec47d983b31f720ed476988e703bd0a2607d80d483bf0234a7385d50b82081c14584cf1365075642387e90b8902867c183930abe02840fa820d1c063d943ef808b230207545ef8f9683ab50a48d7821503be06f2050c55f072607547cb835104062a02038cf550c923ee40508f650b8601c4732862903f631e2050c6491f7201c473286290c9e3edc7aa83932b563e5c102893280e301c40338f97127a28d41448f550d7a3edc03880651ebe019c7cb857f00a2157c3148fb905863b4c01f8a2f040e4f5c2e185c1042a0282161c07100ce3e5c1da893c851317f40fa8f550d7a3edc03880651ebe019c7cb893d0c523ee4161834d1f5a052c7c183b505123b4a161c55f0b4e228444e87e9238e153c8e78ed3075a3e6a038c0711f2e24f41b980711f2e2be449e40a19eca02847cd42358092556a038c36707da01c41878f9080e30fb40388ed3009208d41a2954a846b3d5402386bd1f6e18a449a89fd0af63d7c5098235254501c635e8fb70c520b0c7d6835300e10b0e1b595350c520b0c1b58f550d7a28bc10385c1058a3e6c1e695e526aa0cf41d185f1062101c67aa86bd1f6e53b40c389fd03ea3ee40388f5e99270124aa5493d9eaa3e4402386bd1f6e18a41a4893c858719247dc41d5ab563d94a14821500e239940ea8fb703f2380c3ef918103660e947cd407183aa3edc038859514264a8c9bd91bd1eaa08740eb80491eca3b4c0fc86490eae123c1614af9809646f20eac6bd0c8a184c8f081d50aa7154c0da81549427284c57c4c5184660b049a84a1386fa3d5435e8fb7062603ec6288fb90206284c45087e9145635fa509c6bd1f6e0c4c07d8c511f72040c7c18fad0da648045094c5198a208147aa4c51868a53b47aa4af986e63e42509c3671f2d27ce51593b28e0b56c442346bd8c9e574c99142bb87461fca144c207007e17143ef918101f60ad41be814704721c147cb954b2b2e3e440c382892c22284c10e82151b1e3d92144c207007e17143f28819056a1a747af86bd051206f413194f105751af605285db045e1af457c4705828e0df4103803f0b8a1f7c8b280a50bb61c147c88349030d1c1607d895f18663d7c0309427039a0854148829315f206f21c9cf5f0e0a0e4c76989f3076a3e421c9c705007217143ef91850abe31447dc8393199e3e421c9c3a11f361704046828b13660e4c1d884cf1f6531467af870513e60ecc7c849f38abe0d5c4b047059ebe07d46288ed3040e3ee432483b31f220d5c649870513e5314610283bb1f712fbe1028fb8979b08e4593499da9a62fba157c1a3055e2672345d4a10d1616ca5e3c5c30e7646c23b4c7630ed21dbc2c2406f8dde01ba5e1c4eb03192aae0208c508f7f15cc3df8aaa939b15b412086e50b6518e63b2876f0c7227325dec433081d29e65e08bc314f22ef45e693c7178d02d600d80b49b3f031c6ccc01b030a4c9c6c291f09afb006c0c4818d23e2024c0af80491af936360b183ab009249aa4f6c151104a1bd600d812e8dcb1bd437289cc903f43a487f84271f1d189e40f9308834f193c4f681a707a208843134d57962232aa151c2cb054534e610282031de134d6a268a2a9a23075c2a28c7699e302cc208840b010e4d1264ec6c12bbd326623c8b52854f1da43b18247054d32366e6823c870f47dca8c8386989f087410580a09627468c13c8b13105111be13b812486db03ec1b6954a837b06f43f3882b1fda)) (q (ReplayFast.packedGroup 6 0x504208eccc50b0633d401f82070aca140408e8e3d0ae2375c36f83a31c0e50448b788470f761fa49bb82f11ba11b7e2b88dd70b0633d410385db09fe13ec71983c11a9637cc36f8e270852499c1a388648dbf052c6db807104ee368a364c3b1074238cc0ef8e06823b160c67a803f040e14043648e330746047470346c98b0633d4361c4fd09f61cec0bf84dd2b6221f22c1c583076a375a2c1c5830d470e9c7034583809203dc28084fd09fe17041c6883f230a20c44118e3f068a556c4048df300a2019419985831aed1986ab793d3003656dc2b792ed2a1225ca2e1c91d11a916d62b786ef0b691676a02900e8b0b082c50e8184803f005400f86fc8aaf010c2ce4531830a05846cc41838092060c1d540b5a3e202d40c2452f876a0e0a282c5e3250113be69c8ed4899b52e4234440d80361efa1f5c64f0de216ea0e1c7a503850e4e8228eef1eb2410c091904885cb0d142dd424b8122024c49541eb8092060c40a41b7844a545a06dca9917a602ac57740d997d606da047c3970fe502263c2871b065101fe0338808805b082c03f95d30d5a00b403f95d327ba2a544fa85570ae615bc0598095262a0e4ca6180b323ce0a1412581d704be590ca7a835b068a0ee4044808f1d524024826820512c1023e9d98319206639d42988fc4811343dc9d99034805b01fcae993dd152a0254062802d04a20a1203fc0b3012a1a5cadd8a950c4e4c540aa86ed05fd01de5c28b8b170e2e240598a67035a01dc5b8808923b6221c04788b319be2c1c3ad86df08d501de06c8b850166299c0d68b891716036c03f80a500ee1a8c5bf407797122e1403b8881235a22243858a67035a2e1c27d81eb07d611ac172862b169e4d3435286a717022d8493081c7045e235459f43eb8986131c96f8b8283d71c2c5c386c3183e08bc59f40d98166299c5c38b8b170a2aa417988df011e0bac5b8408f964e256c4ab822f0d522cfa044c4d116fd01fe5c28b8b05d62aa45c3807f167e0ba459387311706131c5ca823714cd01fe1178b8b00ef0ba43ab406d886e36e2017d2f50819009603f83e907d600bc3c883eb0f3e0f6c36484ef004a1d3c42594f700fe01dc17f949d07c60fa404792790112198434c85570e32170c3f6867128c201b452280d90676052caa48a1913a50366244879e80ef14146508ebf2a3501b63c8874f0e32212ca4e806b0e5601b4244850480db2d743c882ff056a119c0a5806d15ca01dca0486da8113513475f82a280ef2b943c882ff28c2142c0448b532496284406c807712322d445ad8b3901a24a2a06cc1eb01b10e7e04c81f28113022406c81eb2a922a7c73b41eba49607ac4ca8e6083d7368caba8e5e81b33aac72d8ea91d4a1084aa44089a01a03641cf8039038a1f7c3f387e50fc6214443d881d238e14bc2668f8b209a43d487b907900ae07ac9f2808920c1133617a817d099a3e345c18bad0b422eba297d549133a30240be84e0873f492c7a2900902fa2b0206cc03b01b2492caa493f7177d036601d8a9f038a4abc3f387e506ae20ac40e8faf183a0bd40be8fa080ff1e4417f82c707d60f8c035879f07b6023c3c882ff0d9213bc012949d0e9e08bc96a8661091201fc0a5871929ee0fa4a3084670b861fb419d92e9029203644f3839f14f227ec5a7439f948a23243ab40d9873e03641e0407f85824daa012c79f0f220bfc1f186c9011e0f6c1f5801b09de01ac1f483b3074a0eec2ff8605058e171c09e86990b0a14bc33191ef283a009403f9082804b1e4417f814b28c2119c035848925d21d3492580251432238c5118a06804b29e40128b4e8e9b55245228a1714f22a340558ade8d9313bc3a8879105fe0b1c1f483b30f3e0f8c04783db09121e44015874d131e141497486c90c7e54fc51848779b264932297c2211499141ea7985a10a5d106e20d85068053113c014436180960d8240ac0b310ed0c0e24a8692848b08349f741b38ac646d40d941318b06017c02381b10ac60c0c71f89fd192253b49d988230bbe07ec8bb9165111e226c1989427039a239415b8245026220546ae4dc18ac60c62586c03b161936f603a81549b7310d40384d8b9b16080c104903c9b173bac1028f3c84c309c413082731e81354e05480a72439307e17d8c1e986330c4b008ff69a2b157c0fc854e999f19f461cc6a7187132462ae92fe98f31cdc94d42478e821d141234c4f889e4eda619ce3f063215747fd4bf397e608140fb8f6297e73d4c0ff8f3e926724cc8324a1394263b440bf8fb097df11c4a9c47978ac61e5a5efc2090b8202348bc92d31a412c361ab95f4942705f40bc8f348a5b08242964a099aa62e2a287c7810a1d27ce1e083d928a526ee06d8514927b05f40bc8f368a5b1cdc2b0852c926f1574a15410387ce040a49ac08708210d860338361237924ce10281ff1f992476a378800913b391c1048e788437184410d476f8afe0d342d4441f8ede107a0efc56503bd1e1e2b191ce8e07133438145cb8912172a1cec605073918563c3889c8c0303ec619430f86ce0c3a288c3130a2116c600d87850c2901fe2a2807e8b5b16c42d641b7836e180247cc57713750e7e39f839e8a9b006c2a6439d89d20e72473c2531a29116e0d1845a914302cc52e473189d61cc244ec71b29b51dde17c87770d4e1d7a3e2c09903dd03ce22780f28f6b) (ReplayFast.packedGroup 6 0x38dc0298e25055614b2029c58301de011424887a51c6e0dfc61e8d750092014c6f7876f22ee1c4a029c01b085613f427d8d4b00a6019c51b8a0b091231ea3d2c04901de0114248801b0b061e943f68e251bde019c0a3814b088636d4018827901fa23aa3cfccf90b0603bc02384911a4d1c8e077842b037e33ac21a8615008e3332364c3a71bf912462b384908cff0d8c008461581de159c0df858319e633ac248c4912b15158601d804519450f1e28084ff09f60d1c23f886310ce45dc41483c68a5b0db46f744ad94b6561a215c1bf0b060ee41d18cf319c21704ac39185114606fc66681bf0b0633ccac980ee84ff222c140890e837f12b40df80ef08561584425827f0a5a0e8c689455b8a0213ec62583db188114b60208561063a20a443c958b105a1fa40728d4884ff03bc21584ad037e01042b0831d104e471c41488ad04fe14b20dfc4ad085603bc33f81bf07420ec469f8dfd1a26562c3cf888a837f19fc6df84ad0856160c07785010ab6372c39a958b10f2229c0df8d7b0d9212fc30a839718cd1b2639183972b59156e2ad867f895a03bc21585012822210c43c958b0cfe372c28084fd0d92138c4cec3db18c11b2627e84fb18f613a439b8c828cff0ec42809411108621e4ac58d490a02504442387e91116347a2adc3a31b7d12b6077842b0ac214042ad867f0d9212b41d1899d1b7d12b633f86c901de10ac2b0850108760e8c256499d841245ba3b7c50109fe51a2364c55b0d9203bc3518dca8cff03bc39b842a8ab71b2421580ef0ede19fc1d885011a9247443ef91852822156a3b7c42b01de1584364850107620e846a4842f1bf91b260778435087210ac07787350ac2342c1d08501095b33e4689842f840e45ba215c58301de10ac6e9842f076238bc21c8d26869f023428084fd2afa25ca02cc50109fe13ec1a780592b0a0cb2217c5830856374c1d08e05011a160c2158dd30a0213f41c7884310f2349c4b983b11c5d10ae215858301de159c02084ad1c4a10bc3d2884b1c6e3814155809f813e37ba155c0ef085e13fc27d834710ca0aaa04fc5011a960f3466183551881004622783cd067a027c00844ad808203bc2b38583095a385c21193f72b1d12b62c180ef0ace1b247178519095a10ec69344ad89fa13ec4258c7b095a3812364c58301de13f427d80dd086a20a443c84db02f6349a2adc3a11bf910ae1a285830d9210ac1b7837b06c60df46e98dbb1b9e32bc9bf88390fd2246469b442b8d920d142c180ef085638946e9835d06e237bc71b937f0ab61b2c8bb88990edd10ae364834501de140427f842b123a26741b883731bd6330402c832d10662104a0883a11c01267648e83450a0213fc6dd8dcf06fe32bc02c832d10721fa401a83251a6d24761ae83651b9d10ae364834501de140427f84fb133a1b2c4fd835d123a10ac6e583a31b7e50444e9884293f703bc364899d0d960d1428084ff09f627ec6dd89fd08fa218c8c294110742376a4fec0ef08560ec46f349fb933a1b2c1a284ff09f64dfc41a89d390ce12124cec3451b8e0d741b98de319764dfc41c87e91a8a24661038e028d931b2448c49958f7e3702364c6c9068a03bc2b395a10082160c4ca8e051bde1fb421a83a31c5d26562b395a100823704411882922ee21e49bf8ddb074656446f349198d9201041a2858312320dec1be8deb1c6e33046e091a50e9924661a280ef0ace568448c891d8a0213ec1f183d918c51b261a280ef0ace5684020858306ca0d8c48e82ab0d9220a471b8e0110f2562c1d18e2a923b03bc48cc42f11220e8c6fc46c981de159cad080410b060aac36488291c4a37e443c958b074638723d2c42f0d91160e1d9858301de1e941dd8cd92b06211c3f480e51a6d226e6e78351195d160e3d280ef0ace160c42583b70d45160e2c183bb1991224621795a8911f2a9430343c7878e0cb23d2c583074a344a2c1c3b3074a0eec07784fd09f624742c18dbf08762242364c4ff09f61e922c1c0ef07660eec2c183a50d92156c48e888f12321b242ad891d111e226a4b9c4fd09f6560248ec4fd09f6336421d83b7234633ac464c82910f205f426d46c9923a232466c8ce119de15b432183b7234633ac4118829230a21e4acc86c919a61cac9f748c9923a13f427d88c91b7e22461db91a31bfa2244414491d8876246621c83b71b95232644d85671095226e27e84fb076e560cad28dca912305ecad1488f8876212a43fc4fd09f632dcad38cbc9097560c8db92188fdb0d2415587bfa34a4dfa3d2c35311220aaa2c1c3bb0b0603ba3cfc7e910f9160e10681f5076e0e941d9812b0f3e160c66c8cd719d609c4a914583807e1efc3d28dfd0b06360a3dfcd7b1b7e160e2c1887e8f4b10d4acf479f999a34dc6978d490ace022c21a86fd82fe2aaa364c4fd09f61362351c4350876347a08ec34926fd03be6aa811d1c820ecc6eb86a31c0e0edc1dd8e3319ea560c8c2882300da03ba351c11d074a39022c1d1a72b3104766aa811d0d92375c2c18df3069657b43a645838d4633d43648dd7030e1a8c67a85010dfa160c70346fd823a1b246eb83571c7a16241aa8e27068a1a8c67a8207079a0e8c19d8e33089e0b1420e8e188d471bf43ef91852b0e1a8a3a6c50109fe01641a5832c8dfb047401c856528751b2636483b519e91b7e28085838e0a))) (q (q (ReplayFast.packedGroup 6 0x13f44ce417782ee0fc21a8c1a706a2344a1f8c3290a0213f41ed84f1160105de1948519034e02fc029879f1a26346cac18417230a345c1ed83b71046198c2088d2702ee499c0108d230d56343a194c32909fa13ec5d543298e460edc1d180bf0c961e7c194872309d20edc1d186a3017e069c020850109fe13ec5878b030c2a2c2458d840507ba2c5c2f186c90ca610946fb43298e4613a41db83a30d46069c029850109fe13ec1f886690f4a2c3c581861516122c6c20283dd162e1b2421886c300de0ca23d2c723076e0e8c05f864b0f3f05e405f46698e460edc1d186a3017e0d1430a8179034e02fc6898d270ac6568219ac3352c4d15262b987430be619a42a447238d4613ec5638713817e05e40bf8d1e8dbf02fc693817b1c5d1a8ea93871307ba0f640b981a70626014c27e84ff09f61a8c1d184eb09ea56546438c8b191e31ec3648431084a1b0c60983291c6e56fc1a4844f1bdd0ca605f81a70082178c3298e011bee0ca4ace46c3817e069c0208e250d8637e2364c0bf034e01046898d270d87178c32946a38e26069c18984fd09f60f041cb8baa880b069c18980531a4e56fc21884051c4a313c6098def09230d2471b442f834e349c21b8e2e86a310c46fc4329817e069c02083491329069e05f842f0652069c02983a1076612449ba83508cbb1974693435186a2192e6898d270dbe33e21a8c3b106a221fc32e864b069f35241a78d3e8cbb38bc1a78e048c9713f427d86df123237f43f3817b10f6136a1a8c0530aee0d148b8801906a237f46a486df1c5d0d46029842d0842192c3518663241e1b0c227865d06a256d436f8cb68d8737e436f8e248d4737dc36f8e168cbb37bc36f8dda8c97014c6538d451a820d44331920f089e34ea248ce011c6e1b7c6a641a786520e8419480bf034e0ec42488d271c0a284c01e865304063542248c3b30651069e194842f017e014c2bb83450762192c327891300a6344c6fe8d65007a05f4248820910ea21f48bb87bb0ede4da46ed8d810b12069c2d9464b80a6140427e84fb28221b7c4218cf91a9221e40bd834f09ba10b43958c131a8916e632780530ade353a2c1d4a908922f2226cc4212afd0ca61948dcb017e34dc01f85831ba6080c1d284d91b7d160e3618d36865319742c141a58ade192c0d283290b71197605f83a31b7e1b7c69b442f8cba0f6436480bf085e197435187138a0213f427d8bc318d91b261f1865c8d47342c1f1850109f60f640bc8b028d17314c1ed8c428cbb10bc68580bf0cba1a2c6e5817b0c291a2e28084fd0d160f6c2718c448d17197427d842f1a1602fc0bc8af48cbb13f427d806b17863152217c3b1031a10ba329d583232e4dda217c0bf085e05e430ac50109f618541f183d9160510be32983b107420ecc2808d1f1a4e344cac1883f10620aac687835d0c2a156c26b8cf90aca10ba329c0530ca64dd4651465387620e840299375197a21fc0bd842d0c2a0dbc65d4059885a016230ac50109f62bb41ed8af48b070edc6e9452d879a2df226cd583108e1eec63e449189fa13ec0bf873b09b910069bf82ab198102fe05f8cc887331484ae48862837f16241b2938500a5042e32e810b080103be1a9855d063502fe02980ef19d606fc1cc8cef06f615bc60986ef0e561034679842b19b24dd41d08025199a33842b285e5016618a405f83ef0d165584955442b89fa13ec21b80450ac654b21ccc0ef19d60e6466e842b19b210dc02e442b80a614049ba8c9f07660e84a078cf319c220cc4209586873306fc0778ceb00a60d8c1cc8421086e338c66c8663089e490495943998732327c01b81bf06c610ac66c83a1076633846668cf32b0e08140ea442b86ae156a1ccc1bf06c603bc675805309fe13ec9ba8cd9086e23ec41188512afe338c227943d07b631ca0dfc0ef19d613fc27d8ce7085a06fc66c8045073233bc211c55d06a6219418d439981de33ac673842d07320dfc1b28c9f00b233721cccce7037e336402280ef19d610b4211839919ba0d1c2ad442399ce06fc66c80ef19d610b427f8c9f06aa4d1462343999a96338425687cb19e506fe0778ceb085a014c27f84fb26ea15dc64f805919ba0d741d0917119c20ecc00a855b19e60d64ac38cef10861624a10886707ba4eb424040ef81de0ec466c40ef81de014c21280450862338c67386630a3206fc677837b0ade304c37787410e8a1264194801b08a2194a0dfc51900a615741db83a319e63384ac3918510460c645f183450692327c66e8c95089e064c224849880bb0d243df805c81df0ec466c8045074633841db84ad19e5014e0df8053073203bc1d88cea81df06fc1cc8cc90b0633cc02980ef087255ec1d08ce087330ed402942ab8a0213fcabc4053837e160c0778053055633646e98d3708461f7c1cc4423a30a0e9c18ed5871b7d0aae15580530856160c0778435084622447178e0f1a920e643ef9177230a1d34ac38de70cfe37f2155c42b0556014c01d86150b060e9c18e8e2f095a37f218ec0ef0ace0c74414887909fa13ec39c84d8855710ac0df858301de33646e984911b95014e21581bf0b0603bc0298cd91ba6372c1558491aaf60e9c6df42ab80a610ac6e580ef0872342a029c42b01de1a8c391842b0b06014c7178d49008e12b436440538e46160c077879f008a124466180490f4a) (ReplayFast.packedGroup 6 0x56b2002c01319460d5401184fb000a312c077c3b9069d00160098ca306aa03bc0008d0f000a140427e811d188a31041a7851b0f9104760008d0f00460f3468983bb1a4e042eb2e91b72b0d03be28084ff09f61a2a02cc3eb00a5004e0008d0f046a008a002c4fd09fe13ec68b8417002603bc691835300b211fc002872110c503be0008d0f06ce16246a58a3719f2344c2308047095a494469340139a2e105c0008d0f09fe13ec2b08ca301de0d54691801306ca327423e40ef8ac2345c1a9805880df014c27e84ff116a208c8b2885107f6042c07e8d030b4a0a44150817680bb15bc2c493d8800713fc27d800280b313fc27d841708fe004e27e84ff10c6219c428882907f2149418d400390ca28e2000c00100ba348c02c811d00de0d1c02c8013004602fc1dc83a7000501be02c8001002638841a4811d22ee35144118e3e80bb01640008013004601bc710805d013f10dc0a0406f80b2140427f84fb068e10c423f8399078d01660008013034e373c6e3834d06664dfa000c013034e008c1dc80011b8e372c18e883f10621dbc6af8d0b00b201bc657400180460e9c1dc80bf00260004419884100060d1c71295871bf1000e8bb88230006027c6fc40039066210428084fd0006148c1c6409f9c0a37f42b184290629000601183a70b32004c28084fd09fe1d343b7809f068e0cb4195800b0002148418c8823230a0e3c65b806f1ac9004e1cd805301de304c39580bf004613f427d83b9055610047178d691aea349c3b78437002620d2155c02307720aac1cd834b00a603bc609872b062e0d142b18405085e1dbc41988412b0e37f42158d12885f35bc2158cfc880b014c377856f1ad2162c65b85b30c5217921cdc05301de1bbc15583450ade069c18e883f10621dbc9228d5e81df0aac01180ef0776069c1cd40ef855610140d380ef081b373c0a58d9d1a6e342c03d84078fbe461418e40ef80460aac2028317068a0d247009587107e20c43b780ee880b10141a4834b198110160d3889a8803069c20080bf1ba51006155834b017e330a1cdc4911ba50ca618b8df706a20ca46a0435180460eec70b4329ab0e46dc71f43118dde3042155c1a706220ca465782ab066720cc420831d80460eec1d3831d1ba50ca618881a70046014c1dd83a71ba636fcac3883f10621dbc9bf8d5f1ad2373a188c311106645dc42088231c7e02fc6a895871c7e34fc18bc3a700450c46011850109fe0cb4028831106fa2022188c50109fe0cac2bd805308020dec65f42d5840a2db20d3c3b5004505de93e8cfc82830ee470e40ef987a35ca05fc3bb0045027e0118cbb1ad63884037c37f1879008e03783a300de069c16a809f1a36008c1a9834706aa348c6878d4b1945008e01180ef0652140427e83db1889008e16a809f1a3605dc03781a7074a349c2b18023078e343a011c053013e02fc691856f01de0b5403783cd0046572c2c48141073502fe0d3809f05aa346c077817706a6156a04fc32902ee02fc28083db013e4bdc0bc8afc813f0ca4077809f00de02fc25f817902ee069c05f88d7105221e427e84fb09b6247c6c140ef87c60ca204fc09f01de0e9403740ef85aa05dc05f81a7008213f427d8e2f1c4a38dc36f871f01dd027e16a817700de069c27e84fb074a38bc71286df09b621e44148821068e027a16ac17700de02fc0d3804109fa13ec16a8333062205ec26d887510f2214441484d911ae0c5c1a283a500de37bc0088e16862301bc0d380531a1e0d8caf283a5080a33f46938ca30622101c6914333817e069c037805306a20ccc69183a51a4e235c26e8822866702fc0d380410a0213f427f84fb02f6136c43a887d10f245dc3e6882924321484aee8332880b0df4194851d00de014c1e6806719a2474c243895907e656bc38d869285ab352468f81a70ad6101416a865b1b6110160bb80bf034e01049e442d585aa10fc71542d59a3e203c05f4177834e0b5421b81771c3a109470784051bce10341a88e2a881b069c16a843702ee38742128e0f080a379c0298663017e15bc1bd86ef18261a64206825f085e13c441c87e923a23522278c0530e9a1dbc65e8d691add0b560bb81a700a6347c68d841d1a2e101468783511a460b5443a84dda2ee1d343b78ca31ad233f2202c67f00dd0d460d3855d017e01041a487bf06310b560298d1f02ee346c27e84fb18261cac38984dc82ef0d3c0d3406f834e05dc03782d5069f10c42148d1e85ab02fc0bb82d52b06461441181a727e60d3c67c42d580de119c0bb81a7017e13f427d8dfd1a260d440bd84db10f220a49f98d3e80df05dc05f81a70082014c27e84fb05aa37f46898df902f610dc26d8879105223ec46b83171c0238141a2806e85ab05dc05f81a70082014cac18843230a21e4411840505aa12b418b865d068a13c4037c6ef0c86103403744f1834e02fc425855d1c5625cc69142d5817e05dcac191851046069c02984f11a3e107468b82d51a4615745f195a119460d141a480291a1d0b560bb832905aa014a278c1770652069c0298437084a383c2788e2b05ab0b542448b7289e305dc0d380530aba2f8cafb8cbd068a0d246f38029889e50f41e9802885ab198c28e856f18260dec37794730e360b542818451145110160d380bf1c3a346c21b897287e31094abf41778652138c0bb83290a02)) (q (ReplayFast.packedGroup 6 0x4821a8c4ef04123f1a1a7c4712abd054e09c82cd23ba054c34243338c92174410683332422181c2b9828e866748441068649077617443038573076e36b45158d0485b30194196926924360b646d4828f13ea1e341c342d982a2068c19691ab243615142c98539033a49a41198cdb0d3608bc10e80ad0a72151434d8377117e484416c824113e228fa06ac0d504250cb609b889e848f091ca40432b8082158c3f387e30f7220ac8e3873d119e135c9f242bb85760fba194cbbb16de0adc5af431da976234a18dc49f28fd0b0e3bf82c2862f2e3451943099ca6081472342b380c20f5a0b3c16713b10aae03682c4807300e4a7e40c38186013a151c04311de1f9c32687df10a20a0446095d1099e468213bc3cf01c509ae6b4838102960fb4377856f197e4f4c04383230c2e161c1bb852b0612097414242638dde0acc6c395e11405096e2b38e50847f023414593770a464ef211ac095262908ae654823c838302cc53041bf93de27aa0d3c4551911066e7fb90c1218a3c240ef90b28217199408586910336096c0af88948337058c96c810b0d2214ec0c284cb10222c42085c4f5021606320bbd15d2abd042eae986650d321994141810a82af0f4419d414187761d1c0c6413b9b52197c2b995d30d31047611094ae82174b5490f94c9261248842218c77009219ac03282b081ef4b3c4f3400180021dda077c0010e5902fe00091fa813f00042de407b80024622037c0012699017600092dc80b300043ec40538002066a026c0010f4500ee00087d6805300043af402380022372010c001112d004e0008892802308ac50a400b899a0c1a002c157169d000e151953e800300040df80048003000469d8001000a014c0018de30dde0dec00586611bcd002e0008023000a0ed46dd80470006378c05f8def00a61bbc2b7800b1bbe198c18b95b70d32376c395825f040a4e1a005c00100460ed46dd8c1d104621441f88d0e800b00040118005023a00040028d0f0002001469d8deb002603bc6f3843704f61c92002c0130006008c0028011001638840a08023074e00a2005c011000a0084005803b1c2636cc2378d22807703bc1b18011000a004c011850106ae14b40148dfd02160eec717402986ae00ec27e84ff0052107445a8823105a21443d8898507f500a66fb810b06a1002e0088005002635346a0800b19f100460028013000613fc0088d4500523532008c0050042004c00184ff002236ac6d9802986c6113c1ab8b8080230014009800300a600446278e2106ae09c49d94011800a004c00181150052202c9d987e506ae20647108d97089a00443d98d72805309dc1318d02800b008402984ff000a01340778d9d1b9600a46e1844f189e11342078d5f027636241498b66805300140268dcf1a6e157c0108d9d005200140268d0a805309dc082842126c10086009805300520014379804d1b9e34dc0778dcb1a1600446e184d910ae1fa418d401181de0d8c0298663089e313c008840b0042044c94689f5068101360118053009a0d7c95940298026000c0148e211a8a01640018e0b0016346a02cc0031a36000c011809f000622d4392882304be09ac8b28d910fea1d9c148927d1ad500a6029850109fe03bc0148e2b1a4610dc02c8e13089e313c62f811307a614ca02ccd4d07e221544148c1c8053014c07786f300260d5c01480590016347c20e806e80b3004c1ab832880530d8c28084ff089e310c1ed8498802713f427d8059002600a465380ef197a328c21b88c927e500a607b80030002052c6f1401380b2000c000802300a613f40098dab195a368407783a71b62369468383bb005210dc6da8da70f6e55fa009c0590026329c0778cbd00ba1f9c41593f3086e328a02ec2711015004e00080f71a1e0174000805901ee34ec011807b0fce20ac0bb8437002505de02c88fb00b903de07b802280530df4014405d800600040118e211bd633041b1807e80b3014c002805926ba103202cc0010046014c65981a7195d001600180531b8e15dc002400b884a494c45a4005800600040118de302ee371a001c00b000a0114218800306aa08fa001c0030382329a001c2ab03820164002800b0862014c27f84fb0ad6000c6608235195a193c02e86c10cb621ac2404235846a000e002800b08620d5400142358556070402c805319820d941f541c1846a07046a682ab800a002c218804509fe13ec211423580460e9c0e08023000a002c218804500060d4c70084ad077638da0e0c059004601241b640598002016415582351966008c00583531bd6119c0e0813502a1016615583450002002c1a980591bd50aae002800b0862011411fc4ff09f608fc23f423580020014005843106aa000c69d400b8002008c08e82ab0046002c65780f781ee08d2005c2ab000a008c0298037063a373c2c48d3706561bc46ce82770776374ca7d85b900150cae029864f00b90c761558d37000a0d6418d800b80a60aac00295891b86198c01b831d0a0213f427f84fb0fbe1f9c8c287af10d224a403e847f090a357c005842d0d8257946e58dbf274e0e542e08dd2863b0aac0028367123a32bc69b8407063709eca9e42ab8046069c02940058002008c02980051a16343c0d3c57702ef0d74a3b411d876a36ea077c3b90045004e1dc8de6800b008c07c800507c6001401183d901de) (q (ReplayFast.packedGroup 6 0x1fbc10a81f90b9207840b982d8833719241f690a51b7a3a6c0e281311fee01943278651070e066c024805b1286511c1f283e907ba41745798cc717ae2f6c53f8d5917a9066e0988dbd1d3601941f291bc826336f474d90471fee03ec13190c50aca1af4861820904da066c852813103ba18a432887e30fc2471c3cc87870b4e42cc57983a3079a019c1d390c112b23c241629153065612cca299058833736f474d80fb04c6066a136cdbd1d3603ec13189b8841336f474d80fb04c60dcc4dc820882633fdc6de8e9b01f61af48618263218a411c136834506e60d9c8528131215d09b66de8e9b01f6071435e90c304c601b44ea84450a8245f44a18757083654643c6896c84c736f474d8a351fee07141d283330c920eec1db90b320b208f478487ef03f22894a248262838b071414090c0838b09b410890c51fee1cec0e2804300b507167fb826d0416416410890c5123622ac3f4856503ea096c0e2428185020efc13642819fee07d4140825b19490a066de8e9b04da03d41a28c9304fe2bca136c28104da083478490c31fee43142b2803f03ea17143f387b900b609ec0bc8d21001e303a140cdbd0d7a3a6a136cdbd1d3609b435e90c284ff193c13ed5d30b7509b62cc821303ea36f474d8a3507760edc1d28f092166098e86190a50aba43047fb817f0515096e13d805a84130d14676419b87620e841da819a83bf18dc20a8728811f023c1f741d9808e2bea0eac04500864ff20e1d17f2ae505368a8814c8227044c462400384be000c51541b184f609f403841af8086081413d93b4830f07ec67b41758b8e1d0c1f98548824705c48c8877481f306b42ea40ef891e483a04bc1d927a901b6077806d076a3b6a036c3b1076a025c02d80ef1e163c1c21082a326ea01b204bc05b01de0dcc07d895f0ae228d49b1806d01f2048c3f288ad076a3c2c21c873504da3c04a6e840f28ca025a091c2810086070a07cca35076a3c3a077c37301f6257c2b88a3500ea016c052936300da0ec407c8569074203bc86590b902f61a2414540ef80b60a0401e820711161f9c3dc80ef120a4ddc21c90b481df016c44587e3238e1f7c8c28207050215a401e80a502f605d45078daf209242d42c085c108e606bca0891cf136619548ec862d01de1ef207cc3b106e64d8c03680a500b63fe445d843906e60c7c29e80f9014a03ec56092df126903e69ba80f882131594103828a81f303e41b980fb12be15c403683b10742016c09190bd08720422091c05b007a02940828657084e048c103828123360e4c0bd8a0f0b0206bc85a41239ff23fec7df8ff303620ffa084c0a511e23fd4103827e81f3016c9ba806d146a42fc1d883a1219642e409182811ff901b6515828f0762433402d83b5076606348698751120d016e02d806d07623dca036c05b00da0edc7c0406d80b601b41dc8eca80db01b472c86bd00da39647a182090082016c7bf80f906a63dec1d18f77011a17040ea8391078603ec517862927e103e60c38f4280db3d0c104806d162a3dfa036c05b00da0e8c7bb406d9e86193c104801b0ac602342e0806d01f24abc08482f1061903e602d834506aa098c7bd406d9e8601c45158c7880b703e40ef82ab1eea0c3c02d8e59072a352c1e0405b85563dd418785891efa03e476581df1ee6096c02d8f43058a573c0368cbf1ef50c3e07c8ecb03be3dcc12d8f431efe0c3c58a8e58861f0aac7ba8f7d01f23b2c0ef8f7304b6016c7a18315061e3dec21482c4862b0e5407c81df07810c3e7a182c52bca0c3a155cf4303be3dcc7be80f91d96096c15586290c92193c7c08f7f069238fc41391c709f10aae07c8ecb04b6077c7b983151cb23d0c1ca82ab1f010c567b98f43069653b2155c0f91d963df40c382ab06960d241a38e591efe3dec377932283bf03e47658f431efa0ecc7c081df07423dda12dcf43040e0e647c0405b84b63e0402d83451e8603e4765815506de0ccc7b98f6103f253b212dc05b1cb20d147a180f91d96081c2b2825b030e3dca12dc34506ba0e3202dc34501f23b2c02d8f7d072a0dcc1be837f1ee63dec6198429105a20a43dd887904b60fd47b0425b81f23e047be87b50e76137c24d89f281f33df41da8f7304b60d141dd8f81062a0cf407c8f43008e0dac1bf838f074e3ddc11e890b042a3d840fd81b286d70ed47b9825b068a0eec7c083cf1e850cf61a281f504163d0c7b08047178d0c561f2825b8776096c18a83eb1efe3d0c07c83b51ee63e0419e8e5906ae0daa19ecf7f0092556c61e8f7506920cf21f5c6ef2bbd096e1da8f731e86011c7be8f8100e2096c41687e906490c5618a8f7f1e8603e47bd83b51ee60fac1aa83471cb2324c7ba43eb8c9e16ec7be8f731ef610a47c093f3104645dc1f5856f00e2595caae841287d7193c2dd89130b6e3d642c48f751a4a0f0c49143159efa0ed47b98f7b08523e042b18353062a209c8e383eb074e38b47bb43eb9e8608147c043cf8ac63964461882d0fd208149e043c78e8604821cdc0b3043a32321cac395146a3dca1cac313076e0eec1d28ecb1eee3d0c1ca839983f20ccc7b043959d963dcc2b587b505150e3e1b38f7506e63dcc1a2833d9f023d647bf81311e850c3e64a806707460f341878f7d067a17c420e8f78871b2a047ba43698b120da209dd2d502760ff21afc7410e8a) (ReplayFast.packedGroup 6 0x60c14794c9050a0cf63328c76800b006c05a818f0066051c17f8763045e31fc00282b1051330f495182130a861612002c005016a4844ae986971455001605980b50036063c019846700d6001205ac883016a052c11c943105820b1c63f95d310e61a5c059806b030649ac1528d71074654fc34b8ae502ce450489f8fa9223a2f7c796416796ba059c4ec8477135502d616380c7054a0b049358d71031a02d40a48467047250c463f95d300d602cc11782fd09ea1a5c109953f0ee62b94144833d076234aa09fc54303a60b04254813e8453067c114853706a90b5e0598b0484ef4cbc16b800681e303c413b43cf8c8a1b82118c19f096d043e0878230807b144401e41b3870206ca0abc58d02ad042e0a0810a8073011c01c43cd81f6556a1e3c19f14a102760cf809c877f067c4c042498346092218fc3ed063d0e6e333845a83d3097c0f443998be61b921cac55d28590e4e0fa86b4816307fc0584355979602ba18bc43b16250a26650896c83a30c5c4a8416d829602cc14481d114560a3cae98dcd242252140b68ae5146a0edc1dd8333148e09ac5e2428983a2052c2338a2b05fe1e44a2b8289047216ec0598a35076e08bc1478ae5148e0cf20e8c14b0ae6553c376874303a108de63b828c846311644cc9556832b1e4c0598b73276e102425889690f2a006495584930755022e13d8ee6809b022c0268bb300d62b2cb218b5d173a1a5ca45811900e1022e0268025176501360458bbb009a2b2c08382f31669041e026808b17762b2c08382eb16f1041e1178b4703ea0134285808b11da25ec4bb823714ea0d5411c8bb6811702cc53a808b020e2cd438e8195176e25ec4bb822f168e1aa493b84c329c1073e93d92e6820f01340838aca811701345658b7905c6022a0cac239009a2b2c59a810785da022e6d48b5c809b01345db83931b990136059808b177613d409d87890c52013459a823d114a2ebc0c4816102c6041c0ae8395140d057611081f10e320482083c8a5175e013411e84f502762cd44bc80c50fa600ac112821d039e04842aa85ff072a1d4a045c08b168e08c453a815d030a013459a8163020d05760d6804d166a25e405280c5016e22e45c880e11272041e1748b788117013459a85e305d22de404580b314e9022e30881952c9202942619204809b25ec4bb81f511062eec11c8bb7046e08bc53a8b47035a0bec06886110e622ebc263933d172a21c4988964911021aa401a8559235a21b45bc91df04360574a49808b0162015c02681070f350e562628b9c87270e5411c8233058e0b045ce82dd175e13141c9439584722cd45bc82c705c22d721c9c239166a0e4c5dd82c705de2d721c9c78509ea17ec967823904661f0459a89e90ea50e463c4940725de1d2a1c7c09529850c261848203113900ae1c7878902820ff4015921f29920714116438f8f124b54a7b818d299203dc116438d800e10c402d4387816e24821b5c3bb07721d3a0d2c63d03490d563549276868316ac2d7433d96822a34612912b184d0cae07d8086807b2a8476e803d1e890b6e32282da86471b8c37689b4805f00bc208426f9d7e09ba18fc61b0c323afa18ac6ef2b6d0c3e0098880861b320477981f71db50ace28c80068557272c9e6426b8ed607dc1018efc847f02cc64641d18d5a1a5a0d9c26b0b21023e376874526e100ceae987ef13aa1114164917d006501e603c8c05207101e610289f6806750fc019404b80ce0aca019d5d31b9a05542dd804b03660bfc3b287ef242202cc11e91a9262a0fbc07080330576023c1eb8d4707423c5c52489e3087a2782019c04b0166373411e87ef2ba606cc0aa82ff11ee0fbc07091a9262a1d94908954b26f6106403383cd006609040a888e100f1012e0aa80b305fe23dcae98dcd0b7607d40d987650fde48444ea8445065a05441d580630066012c024807907de57a41d18397158a292203cc0790b7634b41a083c30a7207447d48f2d205a44740bc823e83a323fc50482f10d5a00120d9c15511ee574c6e687ef24220744155943f045e16ec0598077061a44fc1088f2d170a2e1c1878a9d14b22a1426a81ab0c2206ca187d44f225605fc56d430d81660c3454d8c5718b644ac600430d81662e145c38a672256556439b8c02855702cc5ee8ab317b629fc5eb8bd90eae0c1c26a82a3a89e1cdcaac41d1816646a4ae98dcd03a21fbc90881f5262a2754222917d051e07d4a1f8bc911c10746ae9921103a237343f795d3242202cc15580b311ee0a8a155cae7151626fc4e08c1b15ba305c60c82f311be2f04354822f17f90a8e5c5867905e22bd452c8af115522bdc238955883a307445ae428b82aa006c412804912410a061ac86f681131bbc65f83232a3602242dd426d80b2200c10c42638666289211dc73f078d08262a98de883f30f9c06a41e1845e07cc06a41dd8102020c42241c58b9a499404c850d0442277405741b38f024e2c289419b816605b2098c697290601c2003cdbd1d3604c4032860103ba43140cd90a51b7a3a6c0e281311fee011c03280fb047a085410e90590476001c40483a7068a06cc859400783ba001c6de8e9b038a04c407d819b047a087411d9059042a431442c90c3214a3fdc0238f091b1e46043ef85c483bb04c46de8e9b033642940e28ff7008e03ec1d2839b077608f485990591e12))))) (q (q (q (ReplayFast.packedGroup 6 0x16402380450f9a046c07e800d023e10943f487b100ce202c1bc835480cf035c2b7813d1b99018e3e6811f084a10c43f4806310164082031c059008e01143e6811b01fa003c08f87e92a36126c9db843100c6576c257880b2036019c141815480cf39cc3328313177a4fb422c902f0ac655cc8c2882311860d140e881a50ade26dc2db40638626202c4a74059808e01143e6811b01fa0034007811f08620d1c3f487bb062603bca8d805900c6253c6e88067040a07dc89d906b041e0ebc3ac406784063caa031d51b276e1994257806301f6019c47086b1274d03ee6e892c11dc5019e4708a010ae61d1c2fc824480c74edc024806300ca0f346634063a76e018c02495db2a36126c33281bb1016406c7e1902d0b0203ec98680672b1a00c422e893128c903ee22086b108ae4e9c80888fd205e070c198406381ea01242b7836d086635b498682830faa1ae41cd89d5012a079c49f931480b31fa4405804703660c4c0b6900d008a1f3408d80fd01de313c9db8441001a0d1c02c9013206615fc1a4834c80b31f34022811b01fa011c07781b32a3601d408080ff001a206c25880b3045a052c0ca892b00c6032c40483610fba06145298ac7035a0162077c047008a1f3408d80fd001a003c08f842508620d1c3f487bb0f4e1ff407790212046052c0d99025022603ec7e08c9b042a08fa089c66503ea4b04770811304163f42089c04902da409c0f182cf04ba0df41e68519187a4cac14e40fb836e03eca66944d048e4a8cae982a9043a1a5c4e1920681f705b481381ed1fa207fc9608ab303d63b82077c0fb01de05b40d98d7f226503be6e881f50cca0c4c89387f9274e4fb41e78d7f2251011e02287cd023603f4006800f023e10ec1a387e90f760c4c1e483d302da011c0778bed01f708146e840ef88760f240b6804707ae03bc8e8843b02da011c0fd81f529ba19bc02280fb06ea12c40898f37046a262a1bac40f089e05b4023881500921af41c340efa9ba126c207844f0cde10ec0b68047062627144c490192bd6407cab99185104657dc1a4903b01de0dd21ebd4dd079210ec6e892c113123bac258804910290f4e3f487cd023e0f24022842508761ec418989011cf640a4207844f203216743d043c9886210ec4059030870f103c22085631e4a3cec1a4857f088e0cc21b0d3b70882313c1898ffb1fe2254c1b0438181ea08d21bcce7106ae40921aac04500fa39dc738855d276e313c22083551cdd0d862ae83558afe0d361989177104657da1a3c437023d03e6069860f01f10cde1d383d6863f341419b8bf085a3192449d42ad855a18fa06acb9b01aa2b240358bb105a22eb426280b314e606b4ae9804d0fee11dc44288c7063e2ee49088da9056a0b045ad8ccf16d50c7e06a8ac9000a2ccc174862716ed0b4606a8ac902a70594275818881ab03545bb82e305d60d345ad40d5863e574c0268b9b068e2d6c33e8153174a02cc53981a917621bfc26980d5056e2dacb1982d0868f054c5d28b9b1b522ee418f8bb125d62eb414484bc82a70c7c0598a7303522e6c5d884d3068e2ee41aa8b5b02a6139c02686ff0fee19f444288c70f1258cc17f8b6b056a4fea1aac347069b36a45dc4347976202cc53982f102a606a451d888722b62d6c09c82f3166608bc5a280d101da01d4990415397622e6c23a8477170e054c026431f863e590c5ad431f804a0b461788bb880b303b48ad805884df183c3c083c881af15bc06b868d04dd0ab612a831f1ae10a4e06882c284ef24c498a41cd8bae12720c1cb2505c62c82092c78d1e3d011e81e8277039a2be40c18277138a43fc0a5807121a609c432d81250fce44dc41580470d7a45241a4911726fa113c2a2943d07a625a2023d0ff008e271418c41cd8306052c149806520aa019c88b83b503990a4e032905500ce445c0c1814b21a609c415681cda1a609c403889c521fe196c09287df226e45940e68291052606f414787f4855b0e840388f3d055a05ec892808d1b1623d2156c3b1228d060e0c185712292450c156834d06c2445a156c18304ee01c48a183b1228e10b45bf4183a1fe0ab4024818322860d4c1a3914906da445a0c1d03d21fe060c9d942ada1fe40f48a186bd22920d4c6c594ec84ef40f413b837321fd09de13b90d300e2052cafe82ac84ef0ad413b8071068a0e041bc91432c0643fa156c34504f64e4a13bc37d04ee15e4026428b8036165a137c6ef13ea16d2116c48d081d00be137802e82df08b42748ab3166e05bc1788b2082df2acc59b822d058e08fc1758b2502de50d410f917d05130e8cae1422d9142130c59884f7165608b45999277110a231cae9804d08ee36a49088b21056a0b0433e8b230d4e459a116c4f70bf608cc6d486bf2ba61c74a03963325e24b6c58894aa831f03441198b1e830709ec038415d8a5e0fba09fc13f02a2006c1c38ba0827f020c8f8818501061bd40a740d588e24ca491e8bee803f006c00f40c782ba08b2061c06b2a0101ce9a2943e800b001491880731b3d02d67a98f3f1e823d24168879680e74d2c05a814b000a0dbc061836302920b1c918801b055a02bc493815f00e6031c05980d503c2087409f40b5800a48c400d818f06fa0a2a002c0b5000a0a1405980b50036063c00282ff0ec631fc1178289241a060c6c6808724622ab410941839b1a) (ReplayFast.packedGroup 6 0x6490840598eaa1d6c31a40278b02324200cc027004a0062013c12b058e016400c864911e609042ec806b05ae02cc1db83bb07660f6c4cb82c102da122419d8027189a01c403381e90315019eaa48b5301b6022a02cc0190c9223cc5e440279a5212d4155401985ae006432480b307de0e941608068803304ac059864905fa08f400d83b707660e9408183ef0fe6038451286250ba2009c0a480af013207140e6801908aa1ba452582c11911009e0598649076e08f41d9810307de28942e8862501c20e943f982fd058e016400d80a327de05d41ce86fb00320a2c01380990a8a18840878a05287e000caa48d5b1845018e5298a7109aa29da02cc6451ace0ea4059801b00b2018c2d687db0bb206d438e861304560fba031c2d70b7501662ec8c5d0ada541408183bd1b3500662ff817501b20ff44c780c6802f1cac098401587ca005402c80190c52192400b89f11276018c0a78c5107720ed40df8753126616041a984290729018e1668139028a217c1ac8ce4802f192416082c707ca005c00a8063003208e411982cd00e6067409c844b11c20fa4a1f401580b2006400b801507ca08cc11c82c705820b340a581492566019c039d2f10f89019e32482330c52217c4998b0d037e0ddc0e94063816616945888087254901661668017058e08e41f28233058202cc02c85a526d619940998087029e4f7c978871d1319016602c83e5059a577c52240598032005c33883e504660b1c16082cd056a02cc5ae8b4f14c22d2c59c86a701a253645ac8059119a326436d4059816629840358ab7035202ac3e180ea803308e41638b21002e006402c8239002a0f943c782cd0166018c655864107e613cca4784e502724d14678954b08bd018e00b8019058e00949ef405984660b1c16080b30b4a2c441f08ebe8033005c16382cd0d2e0b3416082c704720f9459080170032218402c81a30292355a02cc2cd04720f9400c886105820b1c590801704661e3c02c8b19093232aa00cc0b3059a0b04163823907ca2c8400b813900c6053c00c8467014a013459888a1031e0b0a031c14b010e16941838caa803304e416682c1058e08e41f28017002a08cc0a792b325e21f143208b19249a0ddc9478b210f1e00640908741031a060c559401988aa28645e64017858e08e4119878f05820b3400d83e9002e018c590953f055a006403380890bee1c742f7863b12f9019ea9f82ad24d62acc04282ab127a01c200cc0630472005c163878f05820b34590953f055a49ac55982330032052402c8067011227fa033d53f0c760b2c6c989fe80c700640a4801707d20b1c16082cd056a018c3248d8b01123462031c233047202cc5ae82d10f8a02642e883911079006600b83e9058e08e41f282330f1e0b0416680d700c64a949a280190c760f74001829a80c70b3416082c704720f9400a83e901ae005c119878f016605148d480870756552c1c9819f00ce18ec2a680030f8d006603988e0802f005c1f482c7047200541f2823305820b34059801904ee05c44a39191268a19b4a9f8b210f8e0eec4f840198166006c097814f0756067c0b185270a1254fc59083bb13e24c040b3401787d20b1c11c801504660b0405981490886032400b819f0591005e05984430192006c49c80af127e149c28481652a7e2c841dd930112e21d4a00ac3e504720b1c16082cd002e006403181450092052c047801507d2035e59083070181005600c82c10b4a02cc16682c704720f9400b8233002a018c0a28049011e052c1bb80d722160cfc4968b211956523c2e5830681af0f841838cab1641023e0a582330f1e0e4c047864925e624ea047c64900cf24ec6c58c4903de08a4ab7800316ba1b2c03c4063859a0b04163878f0032018c02780b3056a08e403386410a6e23e4a9f4067809e005c3248b5d04660ec41f48b2112761be43e0883c80c70eec03393450912119c09c82330582005400c83e50f1e0b1c16680b30c8214dc031953f09e60ddc1f983b914364b5438d8411185a1192031c0a500c502263c7953f280e0ab2042c69709ee54fc16e82ac80cf0fa411c80a504660b0400c83e5058e0b340598499287e47c4952854b0cda32ac031cb5d16b229841498b3880b314240d087c4808f18746a340118f1a0212007c56b040e47442ab87e7001e1ee4960400d8f9a047c02293e9008e10c400687e900c5003600687cd023e10ec02293e9008e06f408d80fd084a0d1c3f481b3002201640d9816d276e313c220804510160c4c8068fe91f7a3f7c1a484470f3900460d980fd00ce198c9db951b049211440088fe71afe4252008c4af0962052c4958011055e14e40474067836601668468d7f1fc500363e6811f087601149f48047037a046c07e800d084a10c41a387e90f62016403390891d1651b484686ef06f61982033c7b10fd201143e693e9068e047c21884250236003407e8047087606f402c8663276e018c627845101f6035c18a808904d2006c1a0406390163f9202cd0911d1a422c33193b72a36313c228908106963f9ca9e8929212a410418a856f0dde48e438d85b0808f01143e6811b01fa011c03187e9023e109402c806701de313c00687b101f608b404440ef9016484a033c7b10fd21f3408f8425008a046c00680fd008e016403180ef189e019c07dc313101651ac1aa40ef80c6)) (q (ReplayFast.packedGroup 6 0x264407986bb04f205ec57181b515b22b3c8378ae0829b05b41db83bb0032053212bc9c905b5093e1278bc484070a54101825900ce0a4c3248a4b00220064107833303360dec4a2868f04ad0a4e32485c70ae60044a5484490d2909664e48649052a083a101c2030022147400c82fe84730ccc18642038526004410189c900ce036a101c01108ce19242ed80d50406124c0864203803241da086cb5103822f845ac40118022043400c899e8023043432485bb021a15b4324825900322a94008410d84fa006419983bb1392096400c8579021a41dc4e3806716ba14c451f8c31040608e212cc019006627240338686821b0a6c0868259299a0954324827d1392292c153c3b7131d0436086829d8032054214dc01925f10a5600c87ee85271924107428b8a7e30820b6c16d04fb006401942738b4253aa127cc2905e62b7a11cc96712ca26a20eccd790e4e4514367913881b7192406d4197a296065c98b4185830a2e2a0dec3a500d1007600c85f50c060074127823882eb1894070817480770bec068803a831711dc0de408f811e09ec1398ff8811f3d3c138805a8073076401c808e816709947b340478166011a00dc01b031509de00d8d8482eb02cc0ba40dd8166037206cc0b301b1004600d801080c702cc031415d81660572136c0b304ed00be059802e84d702cc914426981660e3a0f0c0b303c1077600d81dc824702cc091426781660aea115c0b30455098600d89268497006c1cc424980361da2071c0b301c5091e00d838882e302cc0b8423f8166343211ec0b323cd08ee05989928473006c4eb42378166251a11ac0b30bd9007600d801c8467006c2e7422981665512107c0b307dd08360598a88841302cc54941ff81662a2a0fec0b3150d07ee0598a8e8063006c01841f3816629b20f7c0b314bd07b60598a6283d702cc52941e981662a0a0f3c0b314f5078e0598a7c83bf02cc54b41d5816629920e9c0b314d107160598a66838702cc53541bd81662a9a0ddc0b3094d06de0598a70836b02cc52a41b3816629da0d2c0b3156106860598a56833f02cc5574195816629ba0c7ca950ba6279a05dc6490b8e0e9425c40478036045433780bb008d062e2b993130c3a08ea0c2cabd05e62c9a00ac0151b99021e33280b3058253340438d3c83074bc434b921503e505fe15a922082eb19241ed8d46820f02cc0ba86030c0a17d41db822f1392192406a80190bb61fbc0838b3f14ce2e145c586112c92283426884c725be2e5a083c0190fde272432480d50bb6006c0bf8183020e2d0c5da80d10ef24f6c9a795d300661acc45888b3009a04042338b69118e18bc00082970e5e1b52083c1ad020d060e00c87ef0c9203542ed875d0c222d0c5a49457009a040423d8c69060905fe32480d514be18440bf41078c920354a7995d3020d05fe32480d50032176c5388a770f0218cc45b888911be13b45294175803202cc19980190c921fbc0aa8467047a03542ed8a2502ea277c13583f707661d2477a417594ba2ca45f08b3082cf08141018f1c81eb03d4125931482cb0f9461040ff843a0a9c07f4149886e0b120a0c06f110104f669a808c8133258c9db809882630bf416382c10a6d04be12f82aa82570b343f740bf85f609b2011c0d1004602fc403829511a903ce75994c706ae586a06eca91134e2cca046c26100b609ec1338fda804f009c7f480f3011a0dfc734408d804e3fa406e86450ada023430395470c7201d410440f3804e3fa42b680dd0c8a023444740dd804e3fa432289c9004e09f47f4408d804e3fa406b81bd011a1cac0138fe900323f6c1d98fdd076e3f9c21a83bb1db2037441488ad01e61b04367876d1fc903ce00c90770d05023601386451fd1009e1dd8ed90032009c1db8fe70bfe18142f98fdb02fe03cc0a08ab303fa0232079c01b0b3206f414390770f064e7a013c027037a00647ed86cd1e820ecc1db8fdd1fce1ce418b40ef80320cca046c3331f91009e2b9864900323f6c1d983b7074a0eec7ee8fe71fc23b642ae8041004e0d144e4840306324fbc411882d10523f248c287b110ce4de4b2a849b1fc63d040bd8437011a3f7c3808e6906fa3f9436984832bce0c9a046c55d06ce0d8c73488531fc9009e01380b30c920fbc1e183b31fba0eec76c8041074a3f841db8fe70ae619241228fc9272215f4423402787663f741dd8ed9008215741d28fe1076e3f9c2b986491a6200647ed85db0a160f8c1ed8245011a3f24525824101de0c644118829230a21e49c893792caa126c2508fe31e8205ec21b84e101e63f7c1e280271f7a0c0ca208150804f24dc01387790d8e027a079d35501e60552077c59906ae03bc9aa8e68811b07d41d98fdd07763b641d28fe1011a15741db8fe70dfa10dc7a0411f87721d6208dd43f0932001a010c6a7004100268b680088227193ca30410f954611aa081cb310bc62ed2080c5a1009903fe04a820b18b21be417e812081f70a8417e89a281df3fa41a48fde81cb08447828fef041a415c072803f8fce1ee401f40e581ca345485680d7215100fe01f83f5076e429a06dc5c70ae6160a06cc22f0bd9014e02988050435035e18880c90d7a0552064c64f0de224bc16392ec818f193c6f4409983be016a047c1d51e89022e308877d0c6902261888154810b06bc02d4073857a08da038d49d00cf) (ReplayFast.packedGroup 6 0x3b6a042c075007e080402d80a31ffa02940428689008a0d142b180a0840701d4003420180ea0df404441e98efa03e436992ac8287037c1d181430e320e9c1ec94b083b30b7c63b41cb9716178c06a409983b202620dec1bd043506be353947f110a204c0d682b7034e0a7c121859b039500ee3c095ef110e22cc8ad8881235a22340ad84c9035a184401d91df2c9e23449a7945100aa156401a419387b22e3a080c10101a900262e091f3001246c20c3c1f5008105f65b88abd05c62d3a00ac01516f5037600a80dc81ab005406a415d802a0572017c015005d05ee00a8b3282f300541334167802a08aa03bc01500ed055e00a89ba8293005437f411f802a1d5a08dc01515c9042600a892e820f005410740f3802a2b8a077c0151869039ea038789058218fa072c5632396233a071c0e31259026606780ec80e7276c039409784d227c2036cccb28d5019e0b38edc80970e9c08f40079b9a0e9c0368011000e2024107804b0eca0bfa003c3b900da0044033837d000e02261c6803e800f00fc189801d201a001c008827701fa0d1401f805b145a0c9c0be808e800f001c04980912ba645f4056406d802201241e6806707c60e9c1dc83bb1bba00443c5832b007e0c4c02d80992a923fec85b90c9035e433a01fc03f00cf1af40084041802a308201fc041007e42ac7f7806700da3c14042c17900b501b61d383b92142021485340678082019c78283b9007e0e9c85590a71fde02148504067808201b48538041007e42ac39d8fef00ce387c2a787e5103a096c17a406d807e42ac7f783a30212428201fc0671fde42a41dd80ef20ae0394782801d10762acc01f81070a32016c0bd90a6807f3c1401f8e1480cf019c1dd823880cf3fbc10290aa808301b4008401b84be5332008c0111d26006c1d98ea0803739ac02d80111d26006c0088e93035e0e8474b401b87623a72008c0971d420edc0088ea3012e3a8474e84350036097c1dd8e6b04722a7a00dc01b012e03cc750401b812e019c7504011802239ac12f80891d3e025c750801d00363a749d983530565006e020843700b5004602080971d4215cc0088249076e574c74e801b083a198c74c404180823a7404b83b71d410106020809707763a82020c0971d4203bc0448e9f0aba392c90c882d0f7601041fa8e80812f0c4c73582051cd6016c74980e71c96025c1d640e79cd63a4c02d83b902923a7204bce4b1d2601042b1843b084a10dc1c68ea31d323a74044866301ce0c644119177230a046c220844f1d2a1e7473e80971cd5046e20593a509362b5474b40e7868a039c28c844f0236064c0ab8448812f3a4c7258207012e18a40c380d71d46574c1728a3c830f081c749818704b64aba0c3c705068a039caf2905d282e3a5a04bc5db1c9627947498e6b012e3a0402085632b56061c2f485e7105e1cac2948ea301123a7c07385a3255e1b044fc41879d2622a4455882b0fd238fc19288bd01ce0c4475140978082158c04b8d09030e046402d41d980aa015c99841cf858208bc65841bd80ae00d2058c129095500d601a807d01621eb20d3d10d28f21d7456b41a3aba62d720cdc1cf15fd05d6354851482db01aca7a401b8036080a0b5c6cb050103c6153940681130324044409b813603c20a6c83b2601050e41d87c0824b036c3e04027804e3faa090c20b18b1041e12f801081b70a5400e40978402025a05dc1a70241028e1f1801c80a747bc43b402185f20082023c2fb052e0a64029401d8c92028c00e856d06d2028c05d848f017600742b6864900ce028c02389cd0bea091c00c891328ca091406b816b297d011e00e80a300ce095a00ec0a3003a07d403380db003202ec092804702da0064a7a4047803a019c32481f50146011c05d401d8146019c05d8649003a2724023c48b01b6066a00ec3b302da19240ba8211020e083c05d85f50c06091c108816d029a192400c81bd003a050c33a859508ca013c0234175814602ec247883b156605d40d581a903d105d6033883b0da2192459985db02ea2f4c5eb8bdb17ba19dc08741758146019c06d883b0da2119c32485db02ea2f941698bf717f219dc1db914482eb2ccc08094ea814709f40338649139202ec14e81430346006405182450c0e0a2c0aa40a39392028a0b5c0670faa05aa0a6c0bb040603cc3c481d90c0a19240a681751841076619c83d1049505de2ba905282d305dcb2340bb80ce192400c80bb1496272412c40bb80ce098c4e480bb01b6192424b819a8177098c05d80670c92272412095d3121102ee0b482630176102c00c89c900ce02ec1db83b30602076400c813e83b315e456281d9161632141798be682d3019c2b995d30d2502ee00c9211003202ec0b6824f02a902ee13c83b70c920e9405d8a4b01460a1a05dc6491496006416d80bb03362514a3d40bb8c920904525823302d24edc05d4287aa8e51ea13cc9c904c7006412cc033049f574c24c416b80320a1c079c0f3029b0f6410140f3876e574c34b80f3000a192414a85bb003234641ad898715ca4512079c0110c9203cc2b98323135d03ce00c8203185e098c324801901e600444e68203185e05d4092929e81e703cc0a6818481e7080c1ed814d07660edc008801901e628ac127816b093103ce0a6820307b605b41d98649076e0eec00889cd08ce00640ba8d2901ce))) (q (q (ReplayFast.packedGroup 6 0x41cc0fb94388063031405b803081c307d4020802d044a088c039c0f705fa000c039802e811f07d43b883a7074a24ea025c1b117d900b6086810501ee03841f1809300960ee402080ef047a0df4562808f005e191cae989f5255600b40eb8ba705fd041607780f5858e0c7a079cbed040a06c49d9881e81c3010408681130096038407980ef076a054c190809301ea09fc07783b507720f6c0c28ac5063e191c34e8177020a06cc17988a0820b03bc049827f158a305406a8467014a058c4a08b37165e2cc43bc87091a02143c0cb95c7019a0414ae987cf023e40ca0b1c31f0c8e035404980f508ce0bcc67f8b6f2abe221442e82c7244e4a9c8be8ba882a703541e180a515662b340f583b907760e9c1ed8cff158a0842089c0f3064203bc05280d50226054c56681eb157e1de42f18c7082a7054c17981b282a703540d48c6502630bcc5c9411381aa2acc4508b2903523192079c09301ea03bc1da80a50262119c06a80f31566228459b8b271652054c30792b9056a00640898b31129604ac3389347009903ce07981530032044c03641538fde041a079c0f3157904c631280e1066d03ce06a8b7d17162f440e2409381e6058c04989bd23e1048619b810681e703cc4f680f302aa0e044d882de81e704341368171058e0b0401780f32a7e19b4090813081e70b1cae980f28237087c020410d87724c2207bca2b051e00ba079c69701df1c743c4836a81bb042c98c40978d4a11b442d403b856e30e2017cb5300760f8c5a7810d007604ac5ae8479005e1684a418097004a1a5c55b95df09ae03da017c03b00d600ec095802501de520c34b879101e6135c017851f244a00ec0958c1102364512017c03b0a320094077812b29061a5c017803b02560f8ca7195df02363cea017c03b0256009428c80ef29061a5c3c880dd045e0f8c67484e307b600bcaef811b16c504ee352846d293d043601d802516bd03de8a2851911b1025e035803b96a600ec0bf8005156d00ee0d181c116b2035426980f708ee025c01d859f0cf6556207bc59b0c1a4eba04bcb590356035426991db02fe25344a4809705d62d3411786a9167100ee5ac81ab01aa134c8ed803b129a252423b86c1110e22cc8ad888110da212404b80f72ab2046c086813b0bd6228c8bb9185041a06ac1378aff23b24b9c56a936502a61c0a09dc22b01a904365ac80d50f02182c086863281ef134c33986cd289e4ebc30587aa807705fc0e080d516b211dc0d581a70b3e166c07b872b0a0e1b0426991db110e22cc44288c70f02025c4a4894d023600ec33891670eba1a8431987ab021b1704137820c80771e245ac80d5003a21bc5ab803b045e2ce207bcb5f01aa2d640d5810d01ee134c8ed8881235a358434f875d169604dc16082b1038e08bc46a8b38821b2d6406a81ab0a0e03dc10481fd03fe19dc1608201071646740fd40f782fe03545ac81ab09a6476c44288c708ee1a9c44091ad012e07044a4894d02761cac90880f7056a08bc1ec86dd1872043459c859b0b3e19cc48191de827705fc5af822f027505fe04b8b2082a716fc384870d0f5504ee35382910d822d640d580d509a6476c04b8d6105d608fc5a68b391292253435440f796b211dc35386c10356035426991db110a231c07b867702361c5207bcb5901aa1e0407b93b9056a48445af40f78d82046a04bc0d52ba62d745ac81c10276025c233817f063607045ac809708ce086c09d817f02d2033c07b85e1275604ec0e0815302ff02ac55b415396b2070404b84672abe221c8ad80f7043605a497380cd22e601f43d48535230a1f84a0694fb02a63b741d08ede82a70ed41d39002812f04ec0e080f72ba62d7410d85df0bc22d6400e82392abe221c8ad814d063605a49739173019a033c4708097275601f40a993bb0f51025e0fa809682a70e9c86f414d814a238209dc1c102a6574c5ae8b59003a053427a8bf50ce2487c96a813b02fe119c3e3820f00fe118a0bfd5d316ba046caac413b82a613d40c4815f17ea02dc0a6867116b207040d695d316ba35f413b848d02fe0e2c5aa40f782a6574c5ae8b59048203dc0da81ab0466141a07bc21b02a6574c5ae85a103ea00740a684f50276035c0c694f707961e2407b424196b2054cae98b5d08f616840d68233034d054e0a98b5e8437086c11cd5d313a1086e10d822b87b2043210dc21b09862d6400e822b2ba61d443388239023607fc3388b5d16b2556423b89d88473574c5ae85a108f618c445888c70db608ce15a92108457054c5ac82091716574c5ae85a108f630da10dd5d304362d640e0811b289d086e5ac81c12c92183c106c3d916a1058623d827282a7058439581530381058610683d90bc61cac5ac81ad19f60b240ce815f02c6058413b82e9029e1544605420d85e606d4164816305d208320a9c5e319f62d640d6815309860ee408782e92ba649aca418c0c82a733ec0c68153020e0f0c5ac801d014a0ed41d38211098e2d5a108c5e30f0206b4282944f223e4c5c68090f70c160334a868be282a7054c67d420fa68a0cba103c0850021080e10a8040808f1a0402b89748047184406882fb008e008a050c6110615021610180a1068a080404280a306fe3c3c03a803f147220b43f4805b101e433a050c05b010a0d141008075007e28e441687e905a9021603a8085000e) (ReplayFast.packedGroup 6 0xba007c0d5000e03bc01283452bbe0274b21800f019e2e7c68c869708f2301c8a084891751003eb21802f05e203bc0358025068a027455981eb159a590c117802f156a022c33c80d11162301c3ff88c71586071cb078ab90d4e0adc51040078292024c003804d01de00741a295df00b60bf416082c7005e039c07e867101e6003c2338087148903f60178c752946501c31f40f381aa03bc23d85072ab208ec0f540e7943e11ec073405b868a577c02680ef02920354049800700664844233805b0d2e00bc50f90d10a0e19e411d8acc81cf0d1406a80ef013a039c031912b2ab24cec067873524fd039e06a80ef068a02742a3831d02c222143ae8611118e1adc39b80cf966e08bc5a4409382920d1406a82b5000e013407780332422119c02d802f143e0c7c13a9559045e018c049405b81aa03bc1a2809d06b600dc117805b03662d248958bb480b703bc02d8093158e003c066c2eb0c8e2dd2049c0d5063a556430881ee80b7035439b867702c22e6201bc0d511422cc459b8b2b0cee5562008c03701ed003e06a80ef068a02745988b69045e1a9c5a186d5273244d2003c04d01de00741a295df013a00140bd809311422cc423d80072ab20ad433880f6800f00140328345013a05ec0b980ef0a0e06b40f180110656033412f82c7219e016c01f80071ff6003c78640cd82f6141c0d681e3005e06440f382c1027900460bd80bd0022079c1638191005d024e03a8005068a02740bd88a1166206b428382b502d901ce1148124807300140204037902e0312015c0db03ea123401b802d092e00ac49d868905fa010416382c1043e088401785330006073466a402b856a00ac01b848d097a0bfc3b081f5005a036c1be922705be0dbc4f9402b806e0ad490880730a161234015828909ed00de049848d01b600340fa837d068a125c6d4802f019e035c0668041058208549b5841f148a00e41af811d17e606fc42f8037008d00e60498da9005e033c06b81f5019a0b049b58a45092e123420f8041042a1e2406d800d06fa0d143e087170e364b5c01c80e7031e06fc023885e81cf036c4f9893a819f024c0668da9005e036c06140cda422024a061d4a301ce54fa049c0d500e6125c06180cd01260b9c0ef409388ce41bc055816901a6033c04982e717fd033e1738c3a819b00ac56640c38056035417980c305d22ba2061c5e309a2030c0d6810f0cee2baa061c2e9034101ce03984930186035411d8094818701cc24980bb976a02de6d482ed005d02560db80ab1172064a039c493158e00ae04e809500560df416384ec8057025401580db03ea027449d8187043e08842c7806500e502560fa8095005e00b4015877a812b061c018834503ea00b41da817301b6097cab1809501ae031c084828d01ee271454a82bd12662fcc12e936d01fa03cc387409584be0ed40c3803106fa00e41a2821501b600348068095126606fc42f83192766208c8b2868111950256ab1818703ea00b4015821f044202540f893dd00e500ae0fa800d005502760fa8031008100ae02084f50055024e018800d03ea28949018d9480db20347914069828613d41b783c08063024c04786c101b6577c077803100d202740368079076a02da04ec08f012603bc01880690d82577c06d809d134208140e8409d8126023c36095df01de0ed407f4069811e1b04aef80db03ea052c163832b00f20cb4017802d00d100c604786c12bbe1fbc018806d0065024e04981cb1b52024c0e59211005e071404981cb004a2e144ad8107001a289406a808f0d82577c10a80db056a02ec04e814d02d20c6c0cc80cd019e45cc0d782c116c10276012808f0d825402049c093013a07d4527808f0d82030a04ec2c7013903c6163802e8127024c080802f011e03543be81c5020a00945c2955f035a221494488c70eba1b6433880f105c22dc2082c093005e0bbc5c54101811e1b040068ad31969027604e8032812736a45c58093013b023c36095df001a01b45129643020d024e06d81f511c20ba40498b7080db027423380bb056a01b406a808f0d8207d43f7921103962e1403b818529d6130c910406d81760ad404e821f011e07d408083b5005a489c0368a9522fa150c4d2410181de03fe06d807881df1b0408040e181b600341848e45008e34e41a840bb813a087c04786c1001a02ec160960f10224ba48f440bb83ea0274110821f011e1b0406d800d01c214cc17e82c7039a0efc017953f07e6014405d92d7020e28640b3817900ca1f040c240e1843e036c0fa8689005a031419e80f680db036c036409d843e24ac0ce81f502960034062809d09520ac2047d5d3009900c6006803080d309545224065805a49aa018ca25020d0036006803101b624ea028c025092a1a5a018c1f5043a0102006c00d058e07d400680410446038417e822507e6019408b80ff076a035c04780ef0d3a01a41668031047a0ddc0eb4031803202dc42f8933201a01ac08383830a66057c0188051275503be160800c80cb0a0c1ef400d83ea00b425280e103ea0314332806501ae0ed43f7801d201a00b449986eb17e6217c05b88c3105a206c077825f001a05cc0b8825d05220ae2077c02d26d64ea463540c5850a0234017406583ea00b40708065187a574c020921106fa088c0a8832d1a2251041428a26816f217c49983570796)) (q (ReplayFast.packedGroup 6 0x35cae986af001e46e203dc00701f601040fa803f005e0064806809304f646e403cc0291eb6258472d4073a3721aba02fc02f0ece0a84229804b2ba6358a01fc2c7000f001c0148d1d0081001e01481550fde119cae99211000e004c0268b85141a03bc0e2402980be00fc1be8073002608bc014826d1afa13d4279402980be00fc009822f005201cc03c808101061fac35f831f03ba485203cc37d0cca0b34009832d00de4dac43b869680e700a4029c1b1005d00061178000807f00fc02f805300c70b34007405f8052010e017827104b500fe01f8029005e4d8c0d8403f808600fc0fa8029005e017c00794ed00c6021c033406380521abc017405f859a010e014803f03ea00bc1388042807f574c0a581f5005201d400794ed007e018c65a404380ea00fc04482c480530b1c039837300e600a40b2821506fa2754222813f068a097c9d986bd0146403403a820707c645f41b395d305b2013403c81bb11d21b4c01190d91f1a413c02f804312b901e6a6893f51a8500a601480738fde01ccae9809d000e2c9a039c0d51b52574c0038005045e2e2c03b81c5170a2af4050803880db01b49a8406f843e0f1c496406d858e0bfc3b1925b049a1d84a5b813701b602e2033c27b0165018e117803a806b027406a8b85038a2e2c55e895712b6237c175803516e10176117803880b300740b7802d00562382029c09d164d00d611786a9007100a61be832d01fd008e0b981f500a605c401180b7013a00ac00e802d0052574c0638109152a0ee41d38753158a47c49a2920f097500a6029809d0056008c01a815d064200d405b809d015606a406a8029033604c2029c035004602dc04e802b068a02ac00681f5003a06a40208155042a0ad447084ef0612015c029892500f20354014858119360bcc3f89165172620dc44c8c6502d616a41c5879c80a7003400e84ef00ae03f406b89c500ce0d149d54023804600d61ec809c804701d404e83450156003400e81a901aa00d41b38023109a178c45c806d1de1008e01180ba806b03540118075016e02ac0fa81a902e600b402489bd046e024401a8c3f18de0bdc0ac80d300ba049c0574035815603a43e188b7001a07d40d48173109a2c1c01c8609024500a604a8bb4804701d405b80ab035203a48ad88872ba6055c0b9835a804336a401740138082000600281f507c60d1401c80d50042008c3c08029002607ac566891512222ae40d695d3009a000455d835b02e9000635381ad0c2203443c082fb0e1601bc000807b013e1ef4401859f2c9e0434076401387c6008401480230072574c0d580d50f02184400282fb009a00d40d9806303da1a9c0528881235a01bc00981d50e120654a1a81db11ca0f640e94035800a014c06a861103ea0d14068803509aa237c1759649172a234444085dd0152015c03e91ad0f5247fc10c403581aa03440d587810c220d1417d8b6f0d4e07240398881110e46b4009915b1166086402c964f01da4d3c2cf803480e703541ad927680a706ac06a8611068a014c06888d5100220148d6881311121f0c457955f11be593c07688d30da61b144c1897f16de029c054829f013202c2029c0d50f02184417d81b300c607b435380a5110246b40378013042e075438481db286a0652014c0d500461e0401c8611000a0bec16080532ba6191c17f804d0ec60afc0e39429297200a40d580730366018c0ea81f317de1c2c352830e80e7035430888d5100a222446f834f175100a606a86110051014e160803a805307ac56188d525260d3a011c039176a008c160803b000a03345634023976a00145638b6900520b1c17f80231756014c1758b7480a706dc06a81e504a65714a1a825103b609dc8ef919d100a13044278385072e039a011c0d50ef206dc0d480d10c221c240ad802311b602148ce8ba28053001450f4021800a0f8c00e8039242236a415a82c100422b1c0148bab0e3613a43e04029aba601340a48b9902b6126c0db81a901a22da4353896f12d600bc06a8611003a0bec33e952b02320b8c5ba940700a6076c8ef80bf100220144018129025a231c3e880290dae060438687110b3e166c6a94021a4220b0415a83e32ba605240268789007203543088005003a0bec01081eb03da06ac3538073014a221444088c700261c1c3a581c30ce211dc8b340738986132403940a5a3b60352010c0d5035a36a490882c107c6574c0a487890072184400e8021014a044c6159649015a130c09c949d299e0e7c0fc402181aa06b406895d3009a18440758169172a1f0c23b84c316ca049438380208227574c1a280a50226130c09287510e2e1c6c0fc92d713e5044e068861124ee514446888810ab246b4086c1bd23bd04161608101805e54fc3fa804a81ff0bfc5e7803304ee079400840b980824a8c2a1839f042602e413b8c3c8077484405e8ad12546574c51380f6807300e45a183e300722d0c095800f167d00e65a08039156a07bc0d680d50f02134c28a88890076574c6d4804d169211dc1758677021e2cf4aac862b0c8e2cec3998020807707bc06a81ad0f0200e455a84d30a2a2214463802f2ba6013423b867d00762cecb1982f1169103f61b8827e81e708bc59540ef9716035403b82a281cf4a445c74093aba6003a045c09d001e2c9a035c17b166222841378b28801f003c026405bac86) (q (ReplayFast.packedGroup 6 0x36c005800301ae000400a800501b6002c007802b0006035c00080c1001a008c177800701b6002c00783e30002001400580db00060bbc06b95d30046003400a8b1c801b002c16080db0006574c08480d70002189c9c7953e80170014004800d0056000404786c102aa021490892f9004d002600282ef00010016002800900320f8c00740098fde001600e800d2ba6004400180d7000a004c00489cf06ca002a004c01d0012574c008800301ae001400d8013005a11dc017401381820002002c01d000a004600492110069003e13f80028013007400095d3001a0024007800301ae04241608011002e54fa008c01d0dce000a007c00102aa0214196801080130074002800d2ba61cac004400daba60102004c00106fa007c05e803b00220032000c0f10001001e2fe8b1a800b10fc00140018fde000404e802b02aa0dfc04e802b02aa008404280752ba6027400e80d5009a00143698007007e178c1ec81b301f22e4a002c14901aa0274015801d001200fc2f183d903664ab45c940018002006cae9815500ea00f401c8041009a02140f483d90049000601080390036574c233803d035a557c442888110ba231c436803d0f02119c0008041019e0134246800f006e00cc33b84d1012e04ec363810f000a18ac1ec8031008600a41c28012800300041014037800200da021c00100d50106000808a807f0004081403d800205ea01dc001025d002e000800a8023000400840398002228201ac001166d00ce0008b2c805f00045f4402d80022fea014c001164900960008b2880370004598400f80022caa002cb2f0003574c0008005004a00ec195805d0072006c07b4005801e00a401d8001000a00d2014c03b02aa009401680f6804b574c01d80c501ee016c000800f01aa0174019861108ce0bfc3b1803d03b6082c01f935d028e00bc15880250196086440288890052130ca3a8b848053007401483c0807f0004a7a403d85fe1d9400080f7018a199400e8213007a202403f8061024100f617f8761244e4aac05e81d880770064001800104fd006e00d808c8073097c10a803a805f0854036802e805b097c0284029842a026a013c25f0651009610a84a2803f097c2c7401784be34f2009c8e7005d004612f8cb8800f001c81c400d800e3ffa004c007205d000e031800301e20024006809d2ba6001400a811f02162912006c009000603c412f8b8b05de00140328342801303c412f801100060b3400680090025005612f80c28013001c395809d020e0ec41d183c3005200547a98f4500123d22009c00d000603c412f807102f90036008800317160b34078825f0d2e01dc0064011800603c40128c971715000e078800300220bf412f837d028a0b0400f8005010635f4032804104c213d411384f30c7e54fa008c007005a000c1be8011126226f4117804904d603c412f81450582007c13b81cf002613cc58c8cab1482001c3958931137a07d4024826b05fa0d141b383b9074e0f64a7b92d5016a036411880450862009c8c180e4802754fc08883d90469004600180f1068a097c01680170cb20b3400992f10072046c0084039859a4bc4279865904ee0b0417e822f03c2077438e892d01c6060c1ea8115066a3352009c00301e200b4160834504be005ca9f806f0025005e49d821315660b34003803d04be2cac08c8f531e8a3cfc00b94d6805b0dcc0014029800e40e48058009203900460f881dd1259000e001802b01e2097c008802d076a00a437993df004a037c06e899b000a01345978b25165a2cc48cf8b2a805354fc015822d005100b6078825f0006004401682a524d6097ca9f82c11ae100b603493de800703c412f8011005a000c01c899b05820b348f8801f031213cc8fe841f06bd00e61ae852e80070bf41608002805b14c40084027800e3f1c0139017122e409a014c04b01e6004a008c2cd0026004401484f301e2097c012822f009a1afc0b7805905da2b1c23b8ac08053004c078825f045e03d4a0386be8007053c09991f1254a03c412f953f000619b41108012802303c4009825f045e0c7c03886be801b001c81c87372075001e00380c500520ed400382cd058e003c0178067002215aca7693ab001a015c0164029858e00bc01480c9036100a601c82cd058e00a4017800f0082085401f800d008500a601c808b07c600bc0078041042a001c01480fd06de290c655934501c211a2021c007005239145218011008e00b201cc001007100d69088034807300e400380c480730b1c01c802f00c607d401fc00711c500e6166822f005e004407e806301aa0ad40fa8007005200e43088a430abe380c0e2804d0fce02f43d7892903722d8402a86a70b8500c60a08516805b001c13d87fa8023001c014827b04ca395a003c011005a199400395d325ad00b60298011858e001cae98da912aa03da003c02d000e035c0294007800e00a400880310056055417e82c7058234cc311862513590046008803f005a00a416095d3001e010cae9808b05821994588936b121a34f408d92070b1d010e017810100e500b61638011808600fc1478665000e00a49559321017a04cc09a82ff00221d84016804f0c3d00fe1178007800e00fc03d805f01ae041202fc03f005e01040fa807d000e01ec02f8019201a09eca76807880fb018c003407b808207d401f802f00f6) (ReplayFast.packedGroup 1 0xdb0016003c00483e301b6002c00180d70002005400280db0016003c01580032ba6035c00080c1000e06940c5819e800f036c005800f07c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32669 : (runProg 6 (evenMask 217) (s32669,get4 s32669 0) p32669).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H4 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3906 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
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
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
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
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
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
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6181 := (m.poolC false [17, 24] [30] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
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
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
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
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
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
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h30 h74 h76 h82 h84 h88 h94 h96 h102 h104 h106
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u96 (R u79 (R u76 Z790 76) 79) 96)
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s32669 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3539,(R Z7248 u82 82),(R u1 Z3 1)⟩,⟨Z1086,Z4502,Z1086,Z1086⟩,⟨Z2109,Z5471,Z2109,Z2109⟩,⟨Z2797,Z6619,Z2797,Z2797⟩⟩,⟨⟨(R u76 Z176 76),Z3758,Z7601,(R u76 Z176 76)⟩,⟨Z1308,(R Z4792 u106 106),Z1308,Z1308⟩,⟨(R Z2265 u12 12),(R Z5848 u106 106),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z2986,Z6781,Z2986,Z2986⟩⟩,⟨⟨(R u1 Z411 1),Z4004,Z7782,(R u1 Z411 1)⟩,⟨Z1659,Z5167,Z1659,Z1659⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6112 u74 74),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3121,Z6959,Z3121,Z3121⟩⟩,⟨⟨Z693,(R (R Z4250 u20 20) u84 84),Z693,Z693⟩,⟨Z1864,(R (R Z5271 u20 20) u84 84),Z1864,Z1864⟩,⟨(R u49 Z2598 49),Z6319,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3272 63),(R Z7116 u74 74),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3620,(R Z7278 u82 82),(R u65 Z25 65)⟩,⟨(R u88 Z1159 88),Z4640,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2143,(R Z5566 u106 106),Z2143,Z2143⟩,⟨(R u127 Z2849 127),Z6679,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3800,Z7644,(R u65 Z239 65)⟩,⟨Z1369,(R Z4884 u106 106),Z1369,Z1369⟩,⟨Z2303,Z5956,Z2303,Z2303⟩,⟨(R u63 Z3019 63),Z6827,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z483 u12 12),Z4140,Z7814,(R Z483 u12 12)⟩,⟨Z1765,(R (R Z5194 u20 20) u84 84),Z1765,Z1765⟩,⟨(R u49 Z2509 49),(R Z6156 u74 74),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3163 127),Z7006,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4316,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R Z5298 u20 20) u84 84),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2664,Z6459,Z2664,Z2664⟩,⟨Z3324,(R Z7160 u74 74),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3665,Z7328,(R u1 Z42 1)⟩,⟨Z1236,Z4694,Z1236,Z1236⟩,⟨Z2189,(R Z5761 u106 106),Z2189,Z2189⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6711,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u102 Z289 102),Z3849,Z7678,(R u102 Z289 102)⟩,⟨(R u96 (R u76 Z1426 76) 96),(R (R (R Z5066 u20 20) u84 84) u106 106),(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨Z2347,Z6019,Z2347,Z2347⟩,⟨Z3071,Z6878,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4191 u20 20) u84 84),Z7847,(R u79 Z556 79)⟩,⟨Z1815,(R (R (R Z5215 u20 20) u84 84) u106 106),Z1815,Z1815⟩,⟨(R u113 Z2529 113),(R Z6211 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3209,(R (R Z7040 u74 74) u82 82),Z3209,Z3209⟩⟩,⟨⟨(R Z887 u20 20),Z4383,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u102 Z1975 102),Z5330,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u49 Z2706 49),Z6540,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3395,(R Z7182 u82 82),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3724,Z7449,(R u65 Z115 65)⟩,⟨(R u30 Z1289 30),(R (R Z4770 u20 20) u84 84),(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨Z2238,(R Z5818 u106 106),Z2238,Z2238⟩,⟨(R u113 Z2943 113),(R Z6744 u74 74),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3884,Z7744,(R u79 Z346 79)⟩,⟨(R u30 Z1505 30),Z5111,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R Z2374 u38 38),Z6071,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3099,(R Z6911 u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4224 u20 20) u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1848,(R (R Z5237 u20 20) u84 84),Z1848,Z1848⟩,⟨(R u49 Z2546 49),Z6256,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3248 127),(R Z7070 u74 74),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z1046,(R Z4444 u106 106),Z1046,Z1046⟩,⟨(R u104 Z2064 104),(R Z5397 u106 106),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2766,Z6580,Z2766,Z2766⟩,⟨Z3489,(R Z7219 u82 82),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3553,(R Z7253 u82 82),(R u1 Z7 1)⟩,⟨(R u30 Z1096 30),Z4560,(R u30 Z1096 30),(R u30 Z1096 30)⟩,⟨Z2128,Z5522,Z2128,Z2128⟩,⟨Z2806,Z6628,Z2806,Z2806⟩⟩,⟨⟨Z194,Z3762,Z7618,Z194⟩,⟨(R (R Z1337 u74 74) u94 94),Z4814,(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨(R u76 Z2275 76),Z5856,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z2991,Z6791,Z2991,Z2991⟩⟩,⟨⟨(R u1 Z423 1),Z4028,Z7787,(R u1 Z423 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5174 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6124 u74 74),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3127 63),Z6977,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R (R Z720 u74 74) u80 80) u94 94),Z4260,(R (R (R Z720 u74 74) u80 80) u94 94),(R (R (R Z720 u74 74) u80 80) u94 94)⟩,⟨Z1886,(R (R Z5275 u20 20) u84 84),Z1886,Z1886⟩,⟨(R u113 Z2623 113),Z6411,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R Z7132 u74 74),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3637,(R Z7282 u82 82),(R u65 Z29 65)⟩,⟨Z1171,(R Z4654 u106 106),Z1171,Z1171⟩,⟨Z2147,(R Z5571 u106 106),Z2147,Z2147⟩,⟨Z2859,Z6688,Z2859,Z2859⟩⟩,⟨⟨Z258,Z3816,Z7649,Z258⟩,⟨Z1382,Z4892,Z1382,Z1382⟩,⟨Z2318,(R Z5964 u82 82),Z2318,Z2318⟩,⟨(R u63 Z3031 63),Z6844,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4160,Z7834,(R u15 Z524 15)⟩,⟨Z1783,(R (R Z5200 u20 20) u84 84),Z1783,Z1783⟩,⟨(R u49 Z2514 49),(R Z6164 u74 74),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3175,Z7024,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z760 15),Z4340,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1955 102),(R (R Z5302 u20 20) u84 84),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z2671 u20 20),Z6472,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3351,(R Z7164 u74 74),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3680,Z7339,(R u65 Z62 65)⟩,⟨Z1260,Z4712,Z1260,Z1260⟩,⟨Z2210,(R Z5769 u106 106),Z2210,Z2210⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6716,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨Z294,Z3861,Z7682,Z294⟩,⟨(R u96 Z1433 96),(R (R Z5070 u20 20) u84 84),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2352,(R Z6031 u74 74),Z2352,Z2352⟩,⟨Z3082,(R (R Z6884 u74 74) u82 82),Z3082,Z3082⟩⟩,⟨⟨(R u76 Z601 76),(R (R Z4197 u20 20) u84 84),Z7852,(R u76 Z601 76)⟩,⟨Z1821,(R (R Z5221 u20 20) u84 84),Z1821,Z1821⟩,⟨(R u113 Z2533 113),(R Z6219 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3224,(R (R Z7045 u74 74) u82 82),Z3224,Z3224⟩⟩,⟨⟨Z934,Z4400,Z934,Z934⟩,⟨(R Z2001 u40 40),Z5335,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2719 49),Z6552,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3417,(R Z7189 u82 82),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3730,Z7475,(R u65 Z126 65)⟩,⟨(R u30 Z1295 30),(R (R Z4776 u20 20) u84 84),(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨Z2243,Z5824,Z2243,Z2243⟩,⟨(R u113 Z2953 113),(R Z6751 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z3906 u20 20) u84 84),Z7757,(R (R Z376 u24 24) u40 40)⟩,⟨(R u30 Z1509 30),(R Z5131 u106 106),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u102 Z2382 102),Z6084,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3107,(R Z6915 u82 82),Z3107,Z3107⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4236 u20 20) u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1852,(R (R Z5243 u20 20) u84 84),Z1852,Z1852⟩,⟨(R u49 Z2550 49),Z6272,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3253 127),(R Z7098 u74 74),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z1063,Z4468,Z1063,Z1063⟩,⟨(R u104 (R u102 Z2070 102) 104),(R Z5402 u106 106),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R Z2777 u38 38),Z6588,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3496,(R Z7224 u82 82),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3572,(R Z7260 u82 82),(R u1 Z15 1)⟩,⟨(R u88 Z1118 88),Z4576,(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨(R Z2134 u106 106),(R Z5544 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z2815 63),Z6660,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z221 65),Z3769,Z7623,(R u65 Z221 65)⟩,⟨Z1341,Z4823,Z1341,Z1341⟩,⟨Z2285,Z5868,Z2285,Z2285⟩,⟨Z3009,Z6817,Z3009,Z3009⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4121 u20 20) u84 84),Z7793,(R u65 Z449 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5183,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2476 u40 40),(R Z6136 u74 74),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3138 63),Z6981,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4282,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1894 u38 38),(R (R Z5290 u20 20) u84 84),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2634 113),Z6431,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R Z7136 u74 74),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3644,(R Z7286 u82 82),(R u65 Z34 65)⟩,⟨(R u96 (R u88 Z1216 88) 96),(R Z4664 u106 106),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2151,Z5580,Z2151,Z2151⟩,⟨(R (R Z2882 u24 24) u40 40),Z6696,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R Z272 u38 38),Z3828,Z7657,(R Z272 u38 38)⟩,⟨(R Z1392 u95 95),Z4903,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2328,Z5992,Z2328,Z2328⟩,⟨(R u127 Z3050 127),Z6851,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4170,Z7839,(R u15 Z531 15)⟩,⟨Z1789,(R (R Z5204 u20 20) u84 84),Z1789,Z1789⟩,⟨(R u49 Z2520 49),(R Z6181 u82 82),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3185,Z7030,Z3185,Z3185⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4356,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R (R Z5307 u20 20) u84 84),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z2690,Z6479,Z2690,Z2690⟩,⟨Z3359,(R Z7168 u74 74),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z88,Z3697,Z7385,Z88⟩,⟨Z1267,Z4728,Z1267,Z1267⟩,⟨Z2218,Z5774,Z2218,Z2218⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6728,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u15 Z308 15),Z3868,Z7686,(R u15 Z308 15)⟩,⟨(R u30 Z1452 30),Z5076,(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨Z2360,Z6040,Z2360,Z2360⟩,⟨Z3088,(R Z6899 u74 74),Z3088,Z3088⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u80 80),(R (R Z4204 u20 20) u84 84),(R (R u76 (R Z614 u74 74) 76) u80 80),(R (R u76 (R Z614 u74 74) 76) u80 80)⟩,⟨Z1828,(R (R Z5227 u20 20) u84 84),Z1828,Z1828⟩,⟨(R u113 Z2537 113),(R Z6227 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R Z3228 u94 94),(R (R Z7050 u74 74) u82 82),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R Z964 u84 84),Z4410,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z2009 104),Z5353,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2733 113),Z6560,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3456,(R Z7196 u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3739,Z7485,(R u65 Z130 65)⟩,⟨(R u30 Z1299 30),(R (R Z4780 u20 20) u84 84),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2248,(R Z5838 u106 106),Z2248,Z2248⟩,⟨Z2965,(R Z6758 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u104 Z386 104),Z3954,Z7761,(R u104 Z386 104)⟩,⟨(R u30 Z1519 30),Z5151,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u102 Z2389 102),Z6092,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3112,Z6930,Z3112,Z3112⟩⟩,⟨⟨Z669,(R (R Z4240 u20 20) u84 84),Z669,Z669⟩,⟨(R u104 Z1856 104),(R (R Z5248 u20 20) u84 84),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2570 113),Z6280,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3258 127),(R Z7106 u74 74),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z1074,Z4484,Z1074,Z1074⟩,⟨Z2083,Z5408,Z2083,Z2083⟩,⟨(R u102 Z2782 102),Z6596,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3505,(R Z7229 u82 82),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3585,(R Z7264 u82 82),(R u65 Z21 65)⟩,⟨(R Z1153 u24 24),(R Z4624 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2139,Z5548,Z2139,Z2139⟩,⟨(R u127 Z2840 127),Z6671,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3793,Z7630,(R u65 Z232 65)⟩,⟨Z1351,(R Z4861 u106 106),Z1351,Z1351⟩,⟨(R Z2289 u106 106),(R Z5882 u74 74),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3015 u106 106),Z6823,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z478,Z4126,Z7804,Z478⟩,⟨(R Z1735 u38 38),Z5188,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u104 Z2491 104),(R Z6148 u74 74),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R u127 Z3152 127),Z6997,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4296,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1901 102),(R (R (R Z5294 u20 20) u84 84) u106 106),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2647,Z6440,Z2647,Z2647⟩,⟨Z3320,(R Z7147 u74 74),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3651,(R Z7290 u82 82),(R u1 Z38 1)⟩,⟨(R u96 (R u88 Z1223 88) 96),Z4680,(R u96 (R u88 Z1223 88) 96),(R u96 (R u88 Z1223 88) 96)⟩,⟨Z2155,Z5671,Z2155,Z2155⟩,⟨Z2886,Z6704,Z2886,Z2886⟩⟩,⟨⟨(R u102 Z283 102),Z3832,Z7665,(R u102 Z283 102)⟩,⟨(R (R (R Z1415 u12 12) u20 20) u32 32),(R (R Z5060 u20 20) u84 84),(R (R (R Z1415 u12 12) u20 20) u32 32),(R (R (R Z1415 u12 12) u20 20) u32 32)⟩,⟨Z2342,Z6008,Z2342,Z2342⟩,⟨(R u127 Z3061 127),Z6870,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4178,Z7843,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1808,(R (R Z5208 u20 20) u84 84),Z1808,Z1808⟩,⟨(R u113 Z2525 113),(R Z6196 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u30 Z3196 30),Z7034,(R u30 Z3196 30),(R u30 Z3196 30)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4372,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R (R Z5311 u20 20) u84 84),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R Z2697 u84 84),Z6492,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3378,(R Z7172 u74 74),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3710,Z7429,(R u1 Z92 1)⟩,⟨Z1285,Z4758,Z1285,Z1285⟩,⟨Z2230,Z5785,Z2230,Z2230⟩,⟨(R u49 Z2921 49),(R Z6736 u74 74),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3880,Z7738,(R u79 Z340 79)⟩,⟨(R (R Z1494 u94 94) u95 95),Z5088,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R Z2369 u38 38),Z6063,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3094,(R Z6904 u82 82),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4214 u20 20) u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1838,(R (R Z5231 u20 20) u84 84),Z1838,Z1838⟩,⟨(R u49 Z2542 49),Z6236,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3234 63),(R Z7056 u74 74),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z969,Z4422,Z969,Z969⟩,⟨(R u104 (R u102 Z2057 102) 104),Z5379,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u113 Z2745 113),Z6568,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3464,(R Z7200 u82 82),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3746,Z7591,(R Z163 u12 12)⟩,⟨Z1304,Z4785,Z1304,Z1304⟩,⟨Z2256,(R Z5842 u106 106),Z2256,Z2256⟩,⟨Z2978,(R Z6762 u82 82),Z2978,Z2978⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R (R Z3984 u20 20) u84 84),Z7765,(R u104 (R u88 Z395 88) 104)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5155,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2401,(R (R Z6103 u74 74) u82 82),Z2401,Z2401⟩,⟨Z3117,Z6941,Z3117,Z3117⟩⟩,⟨⟨(R u30 Z688 30),(R (R Z4246 u20 20) u84 84),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1860,(R (R Z5256 u20 20) u84 84),Z1860,Z1860⟩,⟨(R Z2593 u82 82),Z6292,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u63 Z3266 63),(R Z7112 u74 74),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z1082,Z4494,Z1082,Z1082⟩,⟨Z2104,Z5414,Z2104,Z2104⟩,⟨(R u102 Z2791 102),Z6611,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3522,(R Z7234 u82 82),Z3522,Z3522⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3540,(R Z7249 u82 82),(R u1 Z4 1)⟩,⟨(R u30 Z1093 30),Z4504,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2121,Z5472,Z2121,Z2121⟩,⟨(R u102 Z2798 102),Z6620,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u76 Z182 76),Z3759,Z7602,(R u76 Z182 76)⟩,⟨Z1318,Z4795,Z1318,Z1318⟩,⟨(R Z2266 u12 12),(R Z5849 u106 106),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z2988,Z6783,Z2988,Z2988⟩⟩,⟨⟨(R u1 Z414 1),Z4012,Z7783,(R u1 Z414 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5168,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6119 u74 74),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3122,Z6970,Z3122,Z3122⟩⟩,⟨⟨Z706,(R (R Z4251 u20 20) u84 84),Z706,Z706⟩,⟨Z1868,(R (R Z5272 u20 20) u84 84),Z1868,Z1868⟩,⟨(R u49 Z2610 49),Z6335,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3291 127),(R Z7117 u74 74),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3632,(R Z7279 u82 82),(R u65 Z26 65)⟩,⟨(R u88 Z1161 88),Z4648,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2144,(R Z5567 u106 106),Z2144,Z2144⟩,⟨(R u127 Z2850 127),Z6680,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z244,Z3810,Z7646,Z244⟩,⟨Z1370,(R Z4885 u106 106),Z1370,Z1370⟩,⟨Z2312,(R Z5959 u74 74),Z2312,Z2312⟩,⟨(R u63 Z3023 63),Z6828,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z484,Z4142,Z7816,Z484⟩,⟨Z1770,(R (R Z5195 u20 20) u84 84),Z1770,Z1770⟩,⟨(R u49 Z2510 49),(R Z6159 u74 74),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3164 127),Z7007,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4320,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R (R Z5299 u20 20) u84 84),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2668,Z6460,Z2668,Z2668⟩,⟨Z3325,(R Z7161 u74 74),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3666,Z7335,(R u1 Z43 1)⟩,⟨Z1238,Z4696,Z1238,Z1238⟩,⟨Z2191,Z5762,Z2191,Z2191⟩,⟨(R u104 Z2897 104),Z6712,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z290,Z3854,Z7679,Z290⟩,⟨(R u96 Z1427 96),(R (R Z5067 u20 20) u84 84),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2348,Z6023,Z2348,Z2348⟩,⟨Z3073,Z6880,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4192 u20 20) u84 84),Z7848,(R u79 Z557 79)⟩,⟨Z1817,(R (R Z5218 u20 20) u84 84),Z1817,Z1817⟩,⟨(R u113 Z2530 113),(R Z6212 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3214,(R (R Z7041 u74 74) u82 82),Z3214,Z3214⟩⟩,⟨⟨(R Z888 u20 20),Z4384,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1977,Z5332,Z1977,Z1977⟩,⟨(R u49 Z2707 49),Z6547,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3397,(R Z7183 u82 82),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3725,Z7450,(R u65 Z116 65)⟩,⟨Z1290,(R (R Z4771 u20 20) u84 84),Z1290,Z1290⟩,⟨Z2240,(R Z5819 u106 106),Z2240,Z2240⟩,⟨(R u113 Z2946 113),(R Z6745 u74 74),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z349,Z3885,Z7754,Z349⟩,⟨(R u30 Z1506 30),Z5112,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u102 Z2376 102),Z6079,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3100,(R Z6912 u82 82),Z3100,Z3100⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4228 u20 20) u84 84) u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u104 Z1849 104),(R (R Z5239 u20 20) u84 84),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u49 Z2547 49),Z6260,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3249 127),(R Z7080 u74 74),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z1048,Z4448,Z1048,Z1048⟩,⟨(R u104 (R u102 Z2067 102) 104),(R Z5398 u106 106),(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨Z2768,Z6583,Z2768,Z2768⟩,⟨Z3491,(R Z7221 u82 82),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3557,(R Z7254 u82 82),(R u1 Z8 1)⟩,⟨(R u88 Z1105 88),(R Z4564 u106 106),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R Z2130 u106 106),Z5524,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z2808 63),Z6655,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z200 1),Z3763,Z7619,(R u1 Z200 1)⟩,⟨(R (R Z1338 u74 74) u82 82),Z4816,(R (R Z1338 u74 74) u82 82),(R (R Z1338 u74 74) u82 82)⟩,⟨Z2276,Z5863,Z2276,Z2276⟩,⟨Z2995,Z6812,Z2995,Z2995⟩⟩,⟨⟨(R u1 Z426 1),Z4032,Z7788,(R u1 Z426 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5176 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2454,(R Z6131 u74 74),Z2454,Z2454⟩,⟨(R u63 Z3128 63),Z6978,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z721 u80 80) u94 94),Z4266,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨Z1887,(R (R Z5276 u20 20) u84 84),Z1887,Z1887⟩,⟨(R u113 Z2624 113),Z6412,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3296 127),(R Z7133 u74 74),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3639,(R Z7283 u82 82),(R u65 Z30 65)⟩,⟨Z1174,(R Z4656 u106 106),Z1174,Z1174⟩,⟨Z2148,Z5573,Z2148,Z2148⟩,⟨Z2860,Z6691,Z2860,Z2860⟩⟩,⟨⟨Z261,Z3817,Z7650,Z261⟩,⟨(R Z1388 u95 95),Z4894,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2319,Z5968,Z2319,Z2319⟩,⟨(R u63 Z3037 63),Z6845,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4162 u106 106),Z7835,(R u15 Z525 15)⟩,⟨Z1786,(R (R (R Z5201 u20 20) u84 84) u106 106),Z1786,Z1786⟩,⟨(R u49 Z2515 49),(R Z6168 u74 74),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3177,Z7027,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z762 15),(R Z4344 u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1956 102),(R (R Z5303 u20 20) u84 84),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2679,Z6475,Z2679,Z2679⟩,⟨Z3352,(R Z7165 u74 74),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3683,Z7357,(R u65 Z65 65)⟩,⟨Z1262,Z4716,Z1262,Z1262⟩,⟨Z2212,(R Z5770 u106 106),Z2212,Z2212⟩,⟨(R u104 Z2902 104),Z6719,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨Z300,Z3862,Z7683,Z300⟩,⟨(R u76 Z1436 76),(R (R Z5071 u20 20) u84 84),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2354,(R Z6032 u74 74),Z2354,Z2354⟩,⟨Z3085,(R Z6889 u74 74),Z3085,Z3085⟩⟩,⟨⟨(R u76 Z611 76),(R (R Z4198 u20 20) u84 84),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1822,(R (R Z5222 u20 20) u84 84),Z1822,Z1822⟩,⟨(R u113 Z2534 113),(R Z6220 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R Z3225 u94 94),(R (R Z7047 u74 74) u82 82),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R Z940 u20 20),Z4404,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2002 u40 40),Z5336,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2727 113),Z6555,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3418,(R Z7190 u82 82),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3732,Z7479,(R u65 Z127 65)⟩,⟨Z1296,(R (R (R Z4777 u20 20) u84 84) u106 106),Z1296,Z1296⟩,⟨Z2244,Z5826,Z2244,Z2244⟩,⟨(R u113 Z2955 113),(R Z6752 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3926,Z7758,(R (R Z377 u24 24) u40 40)⟩,⟨(R u30 Z1510 30),Z5136,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u102 Z2383 102),Z6087,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3108,(R Z6916 u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4237 u20 20) u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1853,(R (R Z5244 u20 20) u84 84),Z1853,Z1853⟩,⟨(R u49 Z2551 49),Z6275,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3254 127),(R Z7101 u74 74),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z1070,Z4474,Z1070,Z1070⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5403,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R Z2778 u38 38),Z6591,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3498,(R Z7225 u82 82),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3575,(R Z7261 u82 82),(R u1 Z18 1)⟩,⟨(R (R Z1127 u82 82) u94 94),Z4580,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2135,Z5545,Z2135,Z2135⟩,⟨(R u63 Z2826 63),Z6663,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z225 65),Z3771,Z7626,(R u65 Z225 65)⟩,⟨Z1343,Z4825,Z1343,Z1343⟩,⟨(R u76 Z2286 76),Z5870,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R Z3012 u106 106),Z6819,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4122 u20 20) u84 84),Z7794,(R u65 Z450 65)⟩,⟨Z1712,Z5185,Z1712,Z1712⟩,⟨Z2477,(R Z6139 u74 74),Z2477,Z2477⟩,⟨(R u63 Z3139 63),Z6992,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4290,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1896 u38 38),(R (R Z5291 u20 20) u84 84),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2635 113),Z6432,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3317,(R Z7141 u74 74),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z35,Z3645,(R Z7287 u82 82),Z35⟩,⟨(R u96 (R u88 Z1217 88) 96),(R Z4668 u106 106),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2152,Z5583,Z2152,Z2152⟩,⟨(R (R Z2883 u24 24) u40 40),Z6699,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z275,Z3829,Z7662,Z275⟩,⟨(R Z1393 u95 95),(R (R Z5057 u20 20) u84 84),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2338,Z5995,Z2338,Z2338⟩,⟨(R u127 Z3051 127),Z6852,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4172,Z7840,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1791,(R (R Z5205 u20 20) u84 84),Z1791,Z1791⟩,⟨(R u49 Z2521 49),(R Z6184 u82 82),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u30 Z3186 30),Z7031,(R u30 Z3186 30),(R u30 Z3186 30)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4360,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R (R Z5308 u20 20) u84 84),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z2694,Z6483,Z2694,Z2694⟩,⟨Z3372,(R Z7169 u74 74),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3701,Z7392,(R u1 Z89 1)⟩,⟨Z1268,(R (R Z4751 u20 20) u84 84),Z1268,Z1268⟩,⟨Z2219,Z5775,Z2219,Z2219⟩,⟨Z2912,Z6729,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z309 15),Z3873,Z7687,(R u15 Z309 15)⟩,⟨Z1490,Z5083,Z1490,Z1490⟩,⟨Z2361,Z6043,Z2361,Z2361⟩,⟨Z3091,(R Z6900 u74 74),Z3091,Z3091⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),(R (R Z4206 u20 20) u84 84),(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨Z1832,(R (R (R Z5228 u20 20) u84 84) u106 106),Z1832,Z1832⟩,⟨(R u113 Z2538 113),(R Z6228 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R Z3229 u94 94),(R (R Z7051 u74 74) u82 82),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R Z965 u84 84),Z4412,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u104 Z2010 104),(R Z5375 u106 106),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2739 113),Z6563,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3460,(R Z7197 u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z139,Z3741,Z7486,Z139⟩,⟨(R u30 Z1300 30),(R (R Z4781 u20 20) u84 84),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2250,(R Z5839 u106 106),Z2250,Z2250⟩,⟨Z2968,(R Z6759 u82 82),Z2968,Z2968⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3958,Z7762,(R u104 (R u88 Z389 88) 104)⟩,⟨(R u30 Z1520 30),Z5152,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2390,Z6095,Z2390,Z2390⟩,⟨Z3113,Z6934,Z3113,Z3113⟩⟩,⟨⟨Z671,(R (R Z4242 u20 20) u84 84),Z671,Z671⟩,⟨(R u104 Z1857 104),(R (R Z5250 u20 20) u84 84),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2572 113),Z6283,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3260 127),(R Z7108 u74 74),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z1075,(R Z4488 u106 106),Z1075,Z1075⟩,⟨Z2084,Z5411,Z2084,Z2084⟩,⟨(R u102 Z2787 102),Z6599,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3506,(R Z7230 u82 82),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3587,(R Z7267 u82 82),(R u65 Z22 65)⟩,⟨(R Z1154 u24 24),Z4628,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2140,Z5550,Z2140,Z2140⟩,⟨(R u127 Z2841 127),Z6672,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3794,Z7631,(R u65 Z233 65)⟩,⟨Z1356,Z4866,Z1356,Z1356⟩,⟨Z2295,Z5890,Z2295,Z2295⟩,⟨(R Z3016 u106 106),Z6824,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R Z480 u12 12),Z4132,Z7807,(R Z480 u12 12)⟩,⟨Z1736,Z5189,Z1736,Z1736⟩,⟨(R u104 Z2494 104),(R Z6151 u74 74),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3153 127),Z6998,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4298,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1905 102),(R (R (R Z5295 u20 20) u84 84) u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2652,Z6448,Z2652,Z2652⟩,⟨Z3321,(R Z7151 u74 74),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3654,(R Z7291 u82 82),(R u1 Z39 1)⟩,⟨(R u96 (R u88 Z1228 88) 96),Z4684,(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2156,Z5686,Z2156,Z2156⟩,⟨(R u88 Z2889 88),Z6705,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z284,Z3843,Z7673,Z284⟩,⟨(R (R Z1418 u12 12) u20 20),(R (R Z5061 u20 20) u84 84),(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨Z2343,Z6011,Z2343,Z2343⟩,⟨(R u127 Z3062 127),Z6871,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4180,Z7844,(R u79 Z550 79)⟩,⟨Z1812,(R (R Z5209 u20 20) u84 84),Z1812,Z1812⟩,⟨(R u113 Z2526 113),(R Z6199 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u30 Z3197 30),Z7035,(R u30 Z3197 30),(R u30 Z3197 30)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4374,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R Z5312 u20 20) u84 84),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R Z2698 u84 84),Z6535,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3380,(R Z7173 u82 82),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3718,Z7432,(R u1 Z101 1)⟩,⟨Z1286,Z4762,Z1286,Z1286⟩,⟨Z2231,Z5786,Z2231,Z2231⟩,⟨(R u49 Z2926 49),(R Z6738 u74 74),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3881,Z7739,(R u79 Z341 79)⟩,⟨(R (R Z1495 u94 94) u95 95),Z5092,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R Z2370 u38 38),Z6064,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3095,(R Z6905 u82 82),Z3095,Z3095⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4215 u20 20) u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1843 u40 40),(R (R Z5232 u20 20) u84 84),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u49 Z2543 49),Z6244,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3238 63),(R Z7058 u74 74),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z1023,Z4424,Z1023,Z1023⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5380,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨Z2753,Z6571,Z2753,Z2753⟩,⟨Z3465,(R Z7215 u82 82),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3747,Z7592,(R Z164 u20 20)⟩,⟨(R u30 Z1305 30),Z4786,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2259,(R Z5843 u106 106),Z2259,Z2259⟩,⟨Z2979,(R Z6763 u82 82),Z2979,Z2979⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3992,Z7766,(R u104 (R u88 Z398 88) 104)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5156,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6104 u74 74) u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3118,Z6942,Z3118,Z3118⟩⟩,⟨⟨Z689,(R (R Z4247 u20 20) u84 84),Z689,Z689⟩,⟨(R u104 Z1861 104),(R (R Z5257 u20 20) u84 84),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2594,Z6311,Z2594,Z2594⟩,⟨(R u63 Z3267 63),(R Z7113 u74 74),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z1083,Z4496,Z1083,Z1083⟩,⟨Z2105,Z5417,Z2105,Z2105⟩,⟨(R u102 Z2793 102),Z6612,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3524,(R Z7235 u82 82),Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3542,(R Z7251 u82 82),(R u1 Z5 1)⟩,⟨(R u30 Z1094 30),Z4510,(R u30 Z1094 30),(R u30 Z1094 30)⟩,⟨Z2122,Z5482,Z2122,Z2122⟩,⟨(R u102 Z2799 102),Z6623,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u76 Z185 76),Z3760,Z7604,(R u76 Z185 76)⟩,⟨(R (R (R Z1335 u74 74) u82 82) u94 94),Z4803,(R (R (R Z1335 u74 74) u82 82) u94 94),(R (R (R Z1335 u74 74) u82 82) u94 94)⟩,⟨(R Z2267 u12 12),(R Z5852 u106 106),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z2989,Z6784,Z2989,Z2989⟩⟩,⟨⟨(R u1 Z415 1),Z4020,Z7784,(R u1 Z415 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5172 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6120 u74 74),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3123,Z6972,Z3123,Z3123⟩⟩,⟨⟨(R (R (R Z718 u74 74) u80 80) u94 94),(R (R Z4252 u20 20) u84 84),(R (R (R Z718 u74 74) u80 80) u94 94),(R (R (R Z718 u74 74) u80 80) u94 94)⟩,⟨Z1871,(R (R Z5273 u20 20) u84 84),Z1871,Z1871⟩,⟨(R u113 Z2621 113),Z6336,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3292 127),(R Z7128 u74 74),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3633,(R Z7280 u82 82),(R u65 Z27 65)⟩,⟨(R u88 Z1162 88),(R Z4651 u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2145,(R Z5568 u106 106),Z2145,Z2145⟩,⟨(R u127 Z2852 127),Z6683,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z247,Z3813,Z7647,Z247⟩,⟨Z1371,(R Z4887 u106 106),Z1371,Z1371⟩,⟨Z2313,(R Z5960 u74 74),Z2313,Z2313⟩,⟨(R u63 Z3024 63),Z6842,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z485 u12 12),Z4144,Z7817,(R Z485 u12 12)⟩,⟨Z1771,(R (R Z5196 u20 20) u84 84),Z1771,Z1771⟩,⟨(R u49 Z2511 49),(R Z6160 u74 74),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3165 127),Z7008,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4324,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R (R Z5300 u20 20) u84 84),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R Z2669 u20 20),Z6463,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3326,(R Z7162 u74 74),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3668,Z7337,(R u1 Z44 1)⟩,⟨Z1239,Z4700,Z1239,Z1239⟩,⟨Z2192,Z5763,Z2192,Z2192⟩,⟨(R u88 Z2898 88),(R Z6713 u74 74),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u102 Z291 102),Z3858,Z7680,(R u102 Z291 102)⟩,⟨(R u76 Z1430 76),(R (R Z5068 u20 20) u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2349,Z6027,Z2349,Z2349⟩,⟨Z3079,Z6881,Z3079,Z3079⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4194 u20 20) u84 84),Z7850,(R u76 Z599 76)⟩,⟨Z1818,(R (R Z5219 u20 20) u84 84),Z1818,Z1818⟩,⟨(R u113 Z2531 113),(R Z6215 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3215,(R (R Z7043 u74 74) u82 82),Z3215,Z3215⟩⟩,⟨⟨Z889,Z4392,Z889,Z889⟩,⟨Z1989,(R Z5333 u106 106),Z1989,Z1989⟩,⟨(R u49 Z2712 49),Z6548,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3399,(R Z7184 u82 82),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3726,Z7451,(R u65 Z117 65)⟩,⟨(R u30 Z1293 30),(R (R Z4772 u20 20) u84 84),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2241,(R Z5821 u106 106),Z2241,Z2241⟩,⟨(R u113 Z2947 113),(R Z6747 u74 74),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z353,Z3886,Z7755,Z353⟩,⟨(R u30 Z1507 30),Z5114,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2377,Z6080,Z2377,Z2377⟩,⟨Z3105,(R Z6913 u82 82),Z3105,Z3105⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4232 u20 20) u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u104 Z1850 104),(R (R (R Z5240 u20 20) u84 84) u106 106),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u49 Z2548 49),Z6263,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3250 127),(R Z7081 u74 74),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z1057,Z4452,Z1057,Z1057⟩,⟨(R u104 (R u102 Z2068 102) 104),(R Z5399 u106 106),(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R Z2774 u38 38),Z6584,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3493,(R Z7222 u82 82),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3559,(R Z7255 u82 82),(R u1 Z9 1)⟩,⟨(R u88 Z1106 88),Z4568,(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R Z2131 u106 106),(R Z5525 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z2811 63),Z6656,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z201 1),Z3764,Z7620,(R u1 Z201 1)⟩,⟨(R (R (R Z1339 u74 74) u82 82) u94 94),(R Z4819 u106 106),(R (R (R Z1339 u74 74) u82 82) u94 94),(R (R (R Z1339 u74 74) u82 82) u94 94)⟩,⟨(R u76 Z2277 76),Z5864,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3004,Z6814,Z3004,Z3004⟩⟩,⟨⟨(R u65 Z446 65),Z4036,Z7790,(R u65 Z446 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5177 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2470,(R Z6132 u74 74),Z2470,Z2470⟩,⟨(R u63 Z3136 63),Z6979,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R (R (R Z723 u74 74) u80 80) u94 94),Z4274,(R (R (R Z723 u74 74) u80 80) u94 94),(R (R (R Z723 u74 74) u80 80) u94 94)⟩,⟨(R Z1892 u38 38),(R (R (R Z5285 u20 20) u84 84) u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2632 113),Z6416,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R Z7134 u74 74),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3641,(R Z7284 u82 82),(R u65 Z31 65)⟩,⟨(R Z1181 u95 95),(R Z4658 u106 106),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2149,Z5574,Z2149,Z2149⟩,⟨Z2870,Z6692,Z2870,Z2870⟩⟩,⟨⟨(R Z269 u38 38),Z3823,Z7651,(R Z269 u38 38)⟩,⟨(R Z1389 u95 95),Z4897,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2326,Z5983,Z2326,Z2326⟩,⟨(R u127 Z3045 127),Z6846,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4164 u106 106),Z7836,(R u15 Z529 15)⟩,⟨Z1787,(R (R Z5202 u20 20) u84 84),Z1787,Z1787⟩,⟨(R u49 Z2518 49),(R Z6172 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3182,Z7028,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z767 15),Z4348,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1957 102),(R (R Z5304 u20 20) u84 84),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2681,Z6476,Z2681,Z2681⟩,⟨Z3353,(R Z7166 u74 74),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3684,Z7358,(R u65 Z68 65)⟩,⟨Z1264,Z4720,Z1264,Z1264⟩,⟨Z2214,(R Z5772 u106 106),Z2214,Z2214⟩,⟨(R u88 Z2903 88),Z6721,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u15 Z302 15),Z3863,Z7684,(R u15 Z302 15)⟩,⟨(R u96 (R u76 Z1439 76) 96),(R (R Z5072 u20 20) u84 84),(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨Z2355,(R Z6035 u82 82),Z2355,Z2355⟩,⟨Z3086,(R Z6891 u74 74),Z3086,Z3086⟩⟩,⟨⟨(R (R u76 (R Z612 u74 74) 76) u80 80),(R (R Z4199 u20 20) u84 84),(R (R u76 (R Z612 u74 74) 76) u80 80),(R (R u76 (R Z612 u74 74) 76) u80 80)⟩,⟨Z1826,(R (R Z5223 u20 20) u84 84),Z1826,Z1826⟩,⟨(R u113 Z2535 113),(R Z6223 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R Z3226 u94 94),(R (R Z7048 u74 74) u82 82),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R Z941 u20 20),Z4406,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 Z2004 104),Z5337,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2731 113),Z6556,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3420,(R Z7192 u82 82),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3733,Z7481,(R u65 Z128 65)⟩,⟨Z1297,(R (R Z4778 u20 20) u84 84),Z1297,Z1297⟩,⟨Z2245,Z5828,Z2245,Z2245⟩,⟨(R u113 Z2956 113),(R Z6754 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z3946 u106 106),Z7759,(R (R Z378 u24 24) u40 40)⟩,⟨(R u30 Z1517 30),Z5149,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2384,Z6088,Z2384,Z2384⟩,⟨Z3109,Z6917,Z3109,Z3109⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4238 u20 20) u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1854,(R (R Z5245 u20 20) u84 84),Z1854,Z1854⟩,⟨(R u113 Z2568 113),Z6276,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3255 127),(R Z7102 u74 74),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z1071,Z4476,Z1071,Z1071⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5404,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R Z2779 u38 38),Z6592,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3500,(R Z7226 u82 82),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3577,(R Z7262 u82 82),(R u65 Z19 65)⟩,⟨Z1129,Z4584,Z1129,Z1129⟩,⟨Z2137,Z5546,Z2137,Z2137⟩,⟨(R u127 Z2834 127),Z6664,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3773,Z7627,(R u65 Z226 65)⟩,⟨Z1349,Z4832,Z1349,Z1349⟩,⟨(R u76 Z2287 76),Z5871,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3013,Z6820,Z3013,Z3013⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4123 u20 20) u84 84),Z7795,(R u65 Z452 65)⟩,⟨(R Z1733 u38 38),Z5186,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R Z2478 u40 40),(R Z6140 u74 74),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3140 63),Z6995,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4292,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1897,(R (R (R Z5292 u20 20) u84 84) u106 106),Z1897,Z1897⟩,⟨(R u113 Z2636 113),Z6436,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3318,(R Z7142 u74 74),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3647,(R Z7288 u82 82),(R u1 Z36 1)⟩,⟨(R u88 Z1218 88),(R Z4672 u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2153,Z5585,Z2153,Z2153⟩,⟨(R (R Z2884 u24 24) u40 40),Z6700,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z281,Z3830,Z7663,Z281⟩,⟨Z1394,(R (R Z5058 u20 20) u84 84),Z1394,Z1394⟩,⟨Z2339,Z5996,Z2339,Z2339⟩,⟨(R u127 Z3056 127),Z6854,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4174,Z7841,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1796,(R (R Z5206 u20 20) u84 84),Z1796,Z1796⟩,⟨(R u49 Z2522 49),(R Z6188 u82 82),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3194,Z7032,Z3194,Z3194⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4364,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R (R Z5309 u20 20) u84 84),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R Z2695 u84 84),Z6487,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3375,(R Z7170 u74 74),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3703,Z7397,(R u1 Z90 1)⟩,⟨Z1282,Z4754,Z1282,Z1282⟩,⟨Z2223,Z5779,Z2223,Z2223⟩,⟨(R u49 Z2914 49),(R (R Z6731 u74 74) u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3874,Z7736,(R u15 Z320 15)⟩,⟨Z1492,Z5084,Z1492,Z1492⟩,⟨Z2364,Z6052,Z2364,Z2364⟩,⟨Z3092,(R Z6901 u82 82),Z3092,Z3092⟩⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u80 80),(R (R Z4208 u20 20) u84 84),(R (R u76 (R Z617 u74 74) 76) u80 80),(R (R u76 (R Z617 u74 74) 76) u80 80)⟩,⟨Z1833,(R (R Z5229 u20 20) u84 84),Z1833,Z1833⟩,⟨(R u113 Z2540 113),(R Z6231 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3232 63),(R (R Z7052 u74 74) u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z966 u84 84),Z4418,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z2013 104),Z5376,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u113 Z2743 113),Z6564,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3462,(R Z7198 u82 82),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z141,Z3742,Z7573,Z141⟩,⟨(R u30 Z1301 30),(R (R Z4782 u20 20) u84 84),(R u30 Z1301 30),(R u30 Z1301 30)⟩,⟨Z2253,(R Z5840 u106 106),Z2253,Z2253⟩,⟨Z2972,(R Z6760 u82 82),Z2972,Z2972⟩⟩,⟨⟨(R u88 Z391 88),Z3980,Z7763,(R u88 Z391 88)⟩,⟨(R (R u30 Z1526 30) u32 32),Z5153,(R (R u30 Z1526 30) u32 32),(R (R u30 Z1526 30) u32 32)⟩,⟨(R u102 Z2394 102),Z6099,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3114,Z6936,Z3114,Z3114⟩⟩,⟨⟨Z682,(R (R Z4244 u20 20) u84 84),Z682,Z682⟩,⟨Z1858,(R (R Z5254 u20 20) u84 84),Z1858,Z1858⟩,⟨(R u113 Z2573 113),Z6287,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7109 u74 74),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨Z1076,Z4490,Z1076,Z1076⟩,⟨Z2086,Z5412,Z2086,Z2086⟩,⟨(R u102 Z2789 102),Z6600,(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3517,(R Z7232 u82 82),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3602,(R Z7269 u82 82),(R u65 Z23 65)⟩,⟨(R u88 Z1156 88),Z4632,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2141,(R Z5559 u106 106),Z2141,Z2141⟩,⟨(R u127 Z2846 127),Z6675,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3795,Z7632,(R u65 Z237 65)⟩,⟨Z1364,Z4867,Z1364,Z1364⟩,⟨Z2300,Z5918,Z2300,Z2300⟩,⟨(R Z3017 u106 106),Z6825,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R Z481 u12 12),Z4134,Z7809,(R Z481 u12 12)⟩,⟨(R Z1737 u38 38),Z5192,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u104 Z2497 104),(R Z6152 u74 74),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u127 Z3154 127),Z6999,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4300,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1906 102),(R (R (R Z5296 u20 20) u84 84) u106 106),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2655,Z6455,Z2655,Z2655⟩,⟨Z3322,(R Z7158 u74 74),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3661,(R Z7292 u82 82),(R u1 Z40 1)⟩,⟨(R u88 (R Z1231 u84 84) 88),Z4688,(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2157,(R Z5691 u106 106),Z2157,Z2157⟩,⟨(R u104 Z2891 104),Z6707,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z287,Z3847,Z7674,Z287⟩,⟨(R u96 Z1421 96),(R (R Z5063 u20 20) u84 84),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2344,Z6015,Z2344,Z2344⟩,⟨(R u127 Z3063 127),Z6873,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4188,Z7845,(R u79 Z551 79)⟩,⟨Z1813,(R (R Z5210 u20 20) u84 84),Z1813,Z1813⟩,⟨(R u113 Z2527 113),(R Z6200 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3198,Z7036,Z3198,Z3198⟩⟩,⟨⟨(R Z885 u20 20),Z4376,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u102 Z1967 102),Z5327,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R Z2699 u84 84),Z6536,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3392,(R Z7175 u82 82),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3719,Z7444,(R u1 Z103 1)⟩,⟨Z1287,(R (R Z4768 u20 20) u84 84),Z1287,Z1287⟩,⟨Z2236,Z5788,Z2236,Z2236⟩,⟨(R u49 Z2932 49),(R Z6739 u74 74),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3882,Z7740,(R u79 Z343 79)⟩,⟨(R (R Z1496 u94 94) u95 95),Z5105,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R Z2372 u38 38),Z6067,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3096,(R Z6907 u82 82),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4216 u20 20) u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u104 Z1845 104),(R (R Z5233 u20 20) u84 84),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u49 Z2544 49),Z6248,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3241 63),(R Z7065 u74 74),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z1025,Z4432,Z1025,Z1025⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5381,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨Z2755,Z6572,Z2755,Z2755⟩,⟨Z3467,(R Z7217 u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3749,Z7594,(R (R Z165 u12 12) u20 20)⟩,⟨(R u30 Z1306 30),Z4787,(R u30 Z1306 30),(R u30 Z1306 30)⟩,⟨Z2263,(R Z5845 u106 106),Z2263,Z2263⟩,⟨Z2981,Z6767,Z2981,Z2981⟩⟩,⟨⟨Z406,Z3996,Z7767,Z406⟩,⟨(R u96 (R u88 Z1650 88) 96),(R Z5165 u106 106),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6107 u74 74),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3119,Z6943,Z3119,Z3119⟩⟩,⟨⟨(R u30 Z690 30),(R (R Z4248 u20 20) u84 84),(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u104 Z1862 104),(R (R Z5269 u20 20) u84 84),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u49 Z2596 49),Z6312,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u63 Z3269 63),(R Z7114 u74 74),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u30 Z1084 30),Z4498,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2107,Z5421,Z2107,Z2107⟩,⟨(R u102 Z2795 102),Z6615,(R u102 Z2795 102),(R u102 Z2795 102)⟩,⟨Z3525,(R Z7236 u82 82),Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3543,(R Z7252 u82 82),(R u1 Z6 1)⟩,⟨Z1095,Z4512,Z1095,Z1095⟩,⟨Z2125,(R Z5514 u106 106),Z2125,Z2125⟩,⟨Z2801,Z6627,Z2801,Z2801⟩⟩,⟨⟨(R Z190 u84 84),Z3761,Z7611,(R Z190 u84 84)⟩,⟨(R (R Z1336 u82 82) u94 94),Z4813,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2274,Z5853,Z2274,Z2274⟩,⟨Z2990,Z6790,Z2990,Z2990⟩⟩,⟨⟨(R u1 Z421 1),(R Z4024 u106 106),Z7786,(R u1 Z421 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5173 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6123 u74 74),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3124,Z6976,Z3124,Z3124⟩⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z4258,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨Z1885,(R (R Z5274 u20 20) u84 84),Z1885,Z1885⟩,⟨(R u113 Z2622 113),Z6344,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3293 127),(R Z7131 u74 74),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3635,(R Z7281 u82 82),(R u65 Z28 65)⟩,⟨(R u88 Z1165 88),(R Z4652 u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2146,(R Z5569 u106 106),Z2146,Z2146⟩,⟨Z2855,Z6687,Z2855,Z2855⟩⟩,⟨⟨Z249,Z3814,Z7648,Z249⟩,⟨Z1376,(R Z4888 u106 106),Z1376,Z1376⟩,⟨Z2317,(R Z5963 u82 82),Z2317,Z2317⟩,⟨(R u63 Z3025 63),Z6843,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z512,Z4152,Z7833,Z512⟩,⟨Z1782,(R (R Z5198 u20 20) u84 84),Z1782,Z1782⟩,⟨(R u49 Z2512 49),(R Z6163 u74 74),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3166 127),Z7023,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),Z4332,(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R Z5301 u20 20) u84 84),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R Z2670 u20 20),Z6471,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3328,(R Z7163 u74 74),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3670,Z7338,(R u1 Z45 1)⟩,⟨Z1259,Z4708,Z1259,Z1259⟩,⟨Z2203,(R Z5768 u106 106),Z2203,Z2203⟩,⟨(R u88 Z2900 88),(R Z6714 u82 82),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u102 Z293 102),Z3860,Z7681,(R u102 Z293 102)⟩,⟨(R u96 (R u76 Z1432 76) 96),(R (R Z5069 u20 20) u84 84),(R u96 (R u76 Z1432 76) 96),(R u96 (R u76 Z1432 76) 96)⟩,⟨Z2351,Z6028,Z2351,Z2351⟩,⟨Z3080,Z6882,Z3080,Z3080⟩⟩,⟨⟨(R u76 Z600 76),(R (R Z4196 u20 20) u84 84),Z7851,(R u76 Z600 76)⟩,⟨Z1820,(R (R Z5220 u20 20) u84 84),Z1820,Z1820⟩,⟨(R u113 Z2532 113),(R Z6216 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3220,(R (R Z7044 u74 74) u82 82),Z3220,Z3220⟩⟩,⟨⟨Z917,(R Z4396 u106 106),Z917,Z917⟩,⟨Z1990,Z5334,Z1990,Z1990⟩,⟨(R u49 Z2717 49),Z6551,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3412,(R Z7186 u82 82),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3729,Z7458,(R u65 Z118 65)⟩,⟨(R u30 Z1294 30),(R (R Z4774 u20 20) u84 84),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2242,(R Z5822 u106 106),Z2242,Z2242⟩,⟨(R u113 Z2952 113),(R Z6749 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z375 u40 40),Z3902,Z7756,(R Z375 u40 40)⟩,⟨(R u30 Z1508 30),Z5128,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2378,Z6083,Z2378,Z2378⟩,⟨Z3106,(R Z6914 u82 82),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4234 u20 20) u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u104 Z1851 104),(R (R Z5241 u20 20) u84 84),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u49 Z2549 49),Z6264,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3251 127),(R Z7097 u74 74),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z1058,Z4456,Z1058,Z1058⟩,⟨(R u104 (R u102 Z2069 102) 104),(R Z5401 u106 106),(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R Z2776 u38 38),Z6587,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3495,(R Z7223 u82 82),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3560,(R Z7256 u82 82),(R u1 Z12 1)⟩,⟨Z1112,Z4572,Z1112,Z1112⟩,⟨(R Z2133 u106 106),Z5527,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z2814 63),Z6659,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3765,Z7622,(R u1 Z213 1)⟩,⟨(R (R (R Z1340 u74 74) u82 82) u94 94),Z4820,(R (R (R Z1340 u74 74) u82 82) u94 94),(R (R (R Z1340 u74 74) u82 82) u94 94)⟩,⟨(R u76 Z2278 76),Z5865,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3006,Z6815,Z3006,Z3006⟩⟩,⟨⟨(R u65 Z447 65),Z4048,Z7791,(R u65 Z447 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5179,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2475 u40 40),(R Z6135 u74 74),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3137 63),Z6980,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4276,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1893 u38 38),(R (R Z5288 u20 20) u84 84),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2633 113),Z6428,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 (R u96 Z3299 96) 127),(R Z7135 u74 74),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3642,(R Z7285 u82 82),(R u65 Z32 65)⟩,⟨(R u96 (R u88 Z1210 88) 96),(R Z4660 u106 106),(R u96 (R u88 Z1210 88) 96),(R u96 (R u88 Z1210 88) 96)⟩,⟨Z2150,Z5577,Z2150,Z2150⟩,⟨(R Z2880 u40 40),Z6695,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R Z270 u38 38),Z3826,Z7655,(R Z270 u38 38)⟩,⟨(R Z1390 u95 95),Z4900,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2327,Z5991,Z2327,Z2327⟩,⟨(R u127 Z3049 127),Z6847,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4168,Z7837,(R u15 Z530 15)⟩,⟨Z1788,(R (R Z5203 u20 20) u84 84),Z1788,Z1788⟩,⟨(R u49 Z2519 49),(R Z6175 u82 82),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u30 Z3184 30),Z7029,(R u30 Z3184 30),(R u30 Z3184 30)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4352,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1960 102),(R (R Z5305 u20 20) u84 84),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2685,Z6477,Z2685,Z2685⟩,⟨Z3357,(R Z7167 u74 74),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3686,Z7359,(R (R Z87 u74 74) u82 82)⟩,⟨Z1265,Z4724,Z1265,Z1265⟩,⟨Z2217,(R Z5773 u106 106),Z2217,Z2217⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6722,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u15 Z305 15),Z3866,Z7685,(R u15 Z305 15)⟩,⟨Z1447,Z5074,Z1447,Z1447⟩,⟨Z2358,(R Z6036 u82 82),Z2358,Z2358⟩,⟨Z3087,(R Z6895 u74 74),Z3087,Z3087⟩⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u80 80),(R (R Z4200 u20 20) u84 84),(R (R u76 (R Z613 u74 74) 76) u80 80),(R (R u76 (R Z613 u74 74) 76) u80 80)⟩,⟨Z1827,(R (R Z5225 u20 20) u84 84),Z1827,Z1827⟩,⟨(R u113 Z2536 113),(R Z6224 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R Z3227 u94 94),(R (R Z7049 u74 74) u82 82),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z962,Z4408,Z962,Z962⟩,⟨(R u104 Z2007 104),Z5339,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2732 113),Z6559,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3452,(R Z7194 u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3735,Z7484,(R u65 Z129 65)⟩,⟨Z1298,(R (R Z4779 u20 20) u84 84),Z1298,Z1298⟩,⟨Z2247,Z5834,Z2247,Z2247⟩,⟨(R u113 Z2958 113),(R Z6755 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3950,Z7760,(R (R Z379 u24 24) u40 40)⟩,⟨(R u30 Z1518 30),(R Z5150 u106 106),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u102 Z2388 102),Z6091,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3111,Z6920,Z3111,Z3111⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4239 u20 20) u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u104 Z1855 104),(R (R Z5246 u20 20) u84 84),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u113 Z2569 113),Z6279,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3257 127),(R Z7104 u74 74),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z1072,Z4482,Z1072,Z1072⟩,⟨(R u104 Z2081 104),Z5406,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z2781,Z6595,Z2781,Z2781⟩,⟨Z3501,(R Z7228 u82 82),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3579,(R Z7263 u82 82),(R u65 Z20 65)⟩,⟨(R Z1151 u24 24),Z4588,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2138,Z5547,Z2138,Z2138⟩,⟨(R u127 Z2837 127),Z6667,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3774,Z7629,(R u65 Z227 65)⟩,⟨Z1350,Z4848,Z1350,Z1350⟩,⟨(R u76 Z2288 76),Z5872,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R Z3014 u106 106),Z6821,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R Z455 u74 74),(R (R Z4124 u20 20) u84 84),Z7796,(R Z455 u74 74)⟩,⟨(R Z1734 u38 38),Z5187,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2479 u40 40),(R Z6147 u74 74),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3151 127),Z6996,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4294,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 Z1899 102),(R (R (R Z5293 u20 20) u84 84) u106 106),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2645,Z6439,Z2645,Z2645⟩,⟨Z3319,(R Z7144 u74 74),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3649,(R Z7289 u82 82),(R u1 Z37 1)⟩,⟨(R u96 (R u88 Z1222 88) 96),Z4676,(R u96 (R u88 Z1222 88) 96),(R u96 (R u88 Z1222 88) 96)⟩,⟨Z2154,Z5668,Z2154,Z2154⟩,⟨(R (R Z2885 u24 24) u40 40),Z6703,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u102 Z282 102),Z3831,Z7664,(R u102 Z282 102)⟩,⟨Z1398,(R (R Z5059 u20 20) u84 84),Z1398,Z1398⟩,⟨Z2340,Z5999,Z2340,Z2340⟩,⟨(R u127 Z3057 127),Z6855,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4176,Z7842,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1799,(R (R Z5207 u20 20) u84 84),Z1799,Z1799⟩,⟨(R u49 Z2524 49),(R Z6195 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u30 Z3195 30),Z7033,(R u30 Z3195 30),(R u30 Z3195 30)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4368,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R (R Z5310 u20 20) u84 84),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R Z2696 u84 84),Z6491,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3376,(R Z7171 u74 74),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3706,Z7424,(R u1 Z91 1)⟩,⟨Z1283,Z4756,Z1283,Z1283⟩,⟨Z2229,Z5784,Z2229,Z2229⟩,⟨(R u49 Z2920 49),(R Z6735 u74 74),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3875,Z7737,(R u79 Z331 79)⟩,⟨Z1493,Z5087,Z1493,Z1493⟩,⟨Z2367,Z6055,Z2367,Z2367⟩,⟨Z3093,(R Z6902 u82 82),Z3093,Z3093⟩⟩,⟨⟨Z618,(R (R Z4213 u20 20) u84 84),Z618,Z618⟩,⟨Z1834,(R (R Z5230 u20 20) u84 84),Z1834,Z1834⟩,⟨Z2541,(R Z6232 u82 82),Z2541,Z2541⟩,⟨(R u63 Z3233 63),(R Z7055 u74 74),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z967 u84 84),Z4420,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2029,Z5378,Z2029,Z2029⟩,⟨(R u113 Z2744 113),Z6567,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3463,(R Z7199 u82 82),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3745,Z7577,(R (R Z162 u12 12) u20 20)⟩,⟨Z1302,(R (R Z4783 u20 20) u84 84),Z1302,Z1302⟩,⟨Z2254,(R Z5841 u106 106),Z2254,Z2254⟩,⟨Z2977,(R Z6761 u82 82),Z2977,Z2977⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z3982 u20 20) u84 84),Z7764,(R u104 Z392 104)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5154,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2397 u106 106),Z6100,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3115,Z6937,Z3115,Z3115⟩⟩,⟨⟨Z686,(R (R Z4245 u20 20) u84 84),Z686,Z686⟩,⟨Z1859,(R (R Z5255 u20 20) u84 84),Z1859,Z1859⟩,⟨(R u113 Z2575 113),Z6291,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3265 63),(R Z7110 u74 74),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u30 Z1081 30),Z4492,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2089,Z5413,Z2089,Z2089⟩,⟨Z2790,Z6607,Z2790,Z2790⟩,⟨Z3521,(R Z7233 u82 82),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3613,(R Z7271 u82 82),(R u65 Z24 65)⟩,⟨(R u88 Z1158 88),Z4636,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2142,Z5560,Z2142,Z2142⟩,⟨(R u127 Z2847 127),Z6676,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3799,Z7643,(R u65 Z238 65)⟩,⟨Z1366,(R Z4883 u106 106),Z1366,Z1366⟩,⟨Z2302,Z5955,Z2302,Z2302⟩,⟨Z3018,Z6826,Z3018,Z3018⟩⟩,⟨⟨(R Z482 u12 12),Z4136,Z7813,(R Z482 u12 12)⟩,⟨(R Z1762 u106 106),(R (R Z5193 u20 20) u84 84),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2503 u80 80),(R Z6155 u74 74),(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨(R u127 Z3162 127),Z7004,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4310,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1923,(R (R (R Z5297 u20 20) u84 84) u106 106),Z1923,Z1923⟩,⟨Z2658,Z6456,Z2658,Z2658⟩,⟨Z3323,(R Z7159 u74 74),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3663,Z7305,(R u1 Z41 1)⟩,⟨Z1235,Z4692,Z1235,Z1235⟩,⟨Z2159,Z5704,Z2159,Z2159⟩,⟨(R u88 Z2892 88),Z6708,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u102 Z288 102),Z3848,Z7676,(R u102 Z288 102)⟩,⟨(R u76 Z1423 76),(R (R Z5065 u20 20) u84 84),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2345,Z6016,Z2345,Z2345⟩,⟨Z3068,Z6875,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4190 u20 20) u84 84),Z7846,(R u79 Z555 79)⟩,⟨Z1814,(R (R Z5212 u20 20) u84 84),Z1814,Z1814⟩,⟨(R u113 Z2528 113),(R Z6203 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3208,(R (R Z7038 u74 74) u82 82),Z3208,Z3208⟩⟩,⟨⟨(R Z886 u20 20),Z4381,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u102 Z1968 102),Z5328,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u49 Z2705 49),Z6539,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3394,(R Z7176 u82 82),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3722,Z7448,(R u1 Z104 1)⟩,⟨Z1288,(R (R Z4769 u20 20) u84 84),Z1288,Z1288⟩,⟨Z2237,(R Z5817 u106 106),Z2237,Z2237⟩,⟨(R u113 Z2940 113),(R Z6742 u74 74),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3883,Z7743,(R u79 Z344 79)⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z5108 u106 106),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R Z2373 u38 38),Z6068,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3097,(R Z6909 u82 82),Z3097,Z3097⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4222 u20 20) u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1846,(R (R Z5234 u20 20) u84 84),Z1846,Z1846⟩,⟨(R u49 Z2545 49),Z6255,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3247 63),(R Z7067 u74 74),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z1044,Z4440,Z1044,Z1044⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z5390 u106 106),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨Z2757,Z6579,Z2757,Z2757⟩,⟨Z3488,(R Z7218 u82 82),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z3756,Z7596,(R (R Z167 u12 12) u20 20)⟩,⟨(R u30 Z1307 30),Z4789,(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨(R Z2264 u12 12),(R Z5846 u106 106),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z2984,Z6775,Z2984,Z2984⟩⟩,⟨⟨(R u1 Z408 1),Z4000,Z7768,(R u1 Z408 1)⟩,⟨(R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96),Z5166,(R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96),(R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6108 u74 74),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3120,Z6944,Z3120,Z3120⟩⟩,⟨⟨(R u30 Z691 30),(R (R Z4249 u20 20) u84 84),(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u104 Z1863 104),(R (R (R Z5270 u20 20) u84 84) u106 106),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u49 Z2597 49),Z6316,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3270 63),(R Z7115 u74 74),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u30 Z1085 30),Z4500,(R u30 Z1085 30),(R u30 Z1085 30)⟩,⟨Z2108,Z5453,Z2108,Z2108⟩,⟨(R u102 Z2796 102),Z6616,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3536,(R Z7237 u82 82),Z3536,Z3536⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32669 ok32669)
