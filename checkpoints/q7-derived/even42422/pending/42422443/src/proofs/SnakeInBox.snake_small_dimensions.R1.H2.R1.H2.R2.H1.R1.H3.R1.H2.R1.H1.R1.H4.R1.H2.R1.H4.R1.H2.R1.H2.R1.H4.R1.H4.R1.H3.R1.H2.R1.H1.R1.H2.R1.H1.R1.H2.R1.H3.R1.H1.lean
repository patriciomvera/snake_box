import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s37205 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13724936103172250566740) (lf 8560226073697495678984) (lf 57349)) (node (lf 3959644179) (lf 3244369) (lf 13557596234) (lf 3959644179)) (node (lf 12416524441) (lf 9150593946049359642640) (lf 12416524441) (lf 12416524441)) (node (lf 1108007568553951430) (lf 981897974504865868) (lf 1108007568553951430) (lf 1108007568553951430))) (node (node (lf 22541666230281) (lf 8255135803) (lf 6789140490831622602772) (lf 22541666230281)) (node (lf 6509830173) (lf 3449251) (lf 6509830173) (lf 6509830173)) (node (lf 1630279) (lf 123155772080156) (lf 1630279) (lf 1630279)) (node (lf 794719) (lf 666609717040283660) (lf 794719) (lf 794719))) (node (node (lf 79174300680324) (lf 8658034801) (lf 8707664933691781955620) (lf 79174300680324)) (node (lf 3825541129) (lf 981891932425502760) (lf 3825541129) (lf 3825541129)) (node (lf 129207314768011) (lf 954855485617045544) (lf 129207314768011) (lf 129207314768011)) (node (lf 7047274567) (lf 14966816828) (lf 7047274567) (lf 7047274567))) (node (node (lf 15944596496389) (lf 3260709) (lf 8560226092389193351210) (lf 15944596496389)) (node (lf 12416606357) (lf 113262784806990) (lf 12416606357) (lf 12416606357)) (node (lf 114912858284177) (lf 117661569302606) (lf 114912858284177) (lf 114912858284177)) (node (lf 68727060930637) (lf 882782501905465352) (lf 68727060930637) (lf 68727060930637)))) (node (node (node (lf 1335431) (lf 2023543) (lf 7305577262904345001996) (lf 1335431)) (node (lf 51129505521677) (lf 3359067) (lf 1062977068562481256) (lf 51129505521677)) (node (lf 138001260109995) (lf 9150341748868272947224) (lf 138001260109995) (lf 138001260109995)) (node (lf 138003542139083) (lf 1117012562409111628) (lf 138003542139083) (lf 138003542139083))) (node (node (lf 92918464454789) (lf 68727329366077) (lf 7453286327881157722132) (lf 92918464454789)) (node (lf 417827) (lf 3506559) (lf 417827) (lf 417827)) (node (lf 127007486189767) (lf 954848888547278876) (lf 127007486189767) (lf 127007486189767)) (node (lf 1153045214564941984) (lf 107762072412180) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 11745222795) (lf 3293443) (lf 108862657576996) (lf 11745222795)) (node (lf 1044928033423917192) (lf 12483584058) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12249124504285802504266) (lf 1116985074618597416) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 62129454243913) (lf 129755526299743) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 14295474325) (lf 3244337) (lf 8117504239017405317170) (lf 14295474325)) (node (lf 16443220117) (lf 136352529055856) (lf 16443220117) (lf 16443220117)) (node (lf 63228026216531) (lf 138553095848026) (lf 63228026216531) (lf 63228026216531)) (node (lf 7449927727) (lf 81372987424776) (lf 7449927727) (lf 7449927727)))) (node (node (node (lf 10000343173) (lf 16577781943) (lf 8117315066942334484492) (lf 10000343173)) (node (lf 121506572181645) (lf 3539297) (lf 127556905664586) (lf 121506572181645)) (node (lf 1548445) (lf 981868287690899480) (lf 1548445) (lf 1548445)) (node (lf 51133398294557) (lf 9298276019115222040654) (lf 51133398294557) (lf 51133398294557))) (node (node (lf 1006739467) (lf 139104127525053) (lf 7748524305053594992660) (lf 1006739467)) (node (lf 56628003266567) (lf 878294296514854936) (lf 56628003266567) (lf 56628003266567)) (node (lf 114912455614661) (lf 9150593952646429409308) (lf 114912455614661) (lf 114912455614661)) (node (lf 1876163) (lf 1004413778584485924) (lf 1876163) (lf 1876163))) (node (node (lf 114908697059469) (lf 3244301) (lf 9003074047650059616292) (lf 114908697059469)) (node (lf 3154468879) (lf 1335408) (lf 3154468879) (lf 3154468879)) (node (lf 8781650092566125297862) (lf 116560447045686) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 128108474212521) (lf 1062960569982378058) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 12282159239) (lf 3391803) (lf 8707800052675719594040) (lf 12282159239)) (node (lf 93696104730989123407757334) (lf 102264245534736) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8043744303020015894674) (lf 1008906378532192310) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7584194641) (lf 8560036922513145774088) (lf 7584194641) (lf 7584194641)))) (node (node (node (lf 79187223900077411688054791) (lf 136905775554793) (lf 1062957273595084812) (lf 79187223900077411688054791)) (node (lf 778263) (lf 3309933) (lf 127557442535506) (lf 778263)) (node (lf 581699) (lf 92369446043676) (lf 581699) (lf 581699)) (node (lf 123709890978005) (lf 1135030259722092640) (lf 123709890978005) (lf 123709890978005))) (node (node (lf 7453250302387237781643) (lf 115457138689183988937637950) (lf 9003056024455457079316) (lf 7453250302387237781643)) (node (lf 2751782949) (lf 878301993364799516) (lf 2751782949) (lf 2751782949)) (node (lf 1663051) (lf 138549740404776) (lf 1663051) (lf 1663051)) (node (lf 7852630117) (lf 1044926379995160614) (lf 7852630117) (lf 7852630117))) (node (node (lf 5570207763) (lf 3424537) (lf 8560199068592405823526) (lf 5570207763)) (node (lf 1369155862459121680) (lf 107214598438966) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 53331750395977) (lf 113263120072776) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040960235) (lf 14764728412) (lf 16040960235) (lf 16040960235))) (node (node (lf 101715094462601) (lf 3162443) (lf 7674737350748855124028) (lf 101715094462601)) (node (lf 1405189058262908968) (lf 900799097828081680) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 117112149942421) (lf 927851479636213832) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443662515) (lf 103363220307976) (lf 16443662515) (lf 16443662515))))) (node (node (node (node (lf 548869) (lf 16980549875) (lf 120955406614536) (lf 548869)) (node (lf 12550643867) (lf 3162451) (lf 990906280384888912) (lf 12550643867)) (node (lf 33539064487979) (lf 6862891440528599253016) (lf 33539064487979) (lf 33539064487979)) (node (lf 9076798001593970114710) (lf 1135020364117164108) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 79790579942186610048679940) (lf 16980598971) (lf 882796796362145812) (lf 79790579942186610048679940)) (node (lf 10805813393) (lf 3375485) (lf 10805813393) (lf 10805813393)) (node (lf 56630687899719) (lf 8264925057125391384604) (lf 56630687899719) (lf 56630687899719)) (node (lf 1843423) (lf 107761535541260) (lf 1843423) (lf 1843423))) (node (node (lf 1171471) (lf 17249050849) (lf 101166076067876) (lf 1171471)) (node (lf 101716168335525) (lf 107213658914856) (lf 101716168335525) (lf 101716168335525)) (node (lf 1053962173196812426) (lf 92366493548584) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040927463) (lf 111063828521034) (lf 16040927463) (lf 16040927463))) (node (node (lf 10182981046450943836164) (lf 3211559) (lf 101167015591986) (lf 10182981046450943836164)) (node (lf 16443220147) (lf 1008922877850550356) (lf 16443220147) (lf 16443220147)) (node (lf 1008921229322158224) (lf 138552290541646) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 13429788191944845590604) (lf 76974940848136) (lf 13429788191944845590604) (lf 13429788191944845590604)))) (node (node (node (lf 1597579) (lf 8121147447) (lf 8559955859918876213260) (lf 1597579)) (node (lf 51131384569869) (lf 3178845) (lf 114362497499206) (lf 51131384569869)) (node (lf 1126003273486385306) (lf 109961363914776) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 9224371956933029675210) (lf 1135030259721961548) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 110512261111941) (lf 114852675792889672658288700) (lf 101165002326036) (lf 110512261111941)) (node (lf 1466531) (lf 9664225296) (lf 1466531) (lf 1466531)) (node (lf 8486466157489772093634) (lf 85769423781916) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 942181) (lf 1004417076045676564) (lf 942181) (lf 942181))) (node (node (lf 13892968591) (lf 3416479) (lf 8117504231320823922724) (lf 13892968591)) (node (lf 10994736874783047434250) (lf 13423370312) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1695823) (lf 109962840309806) (lf 1695823) (lf 1695823)) (node (lf 66528037642341) (lf 945864779774967878) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1677910035) (lf 3227955) (lf 127555295051826) (lf 1677910035)) (node (lf 1098981675520901268) (lf 8043465042451602014224) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 102157552558725185994768402) (lf 16643981424) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16040911055) (lf 6125057697579801018376) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 11074117765) (lf 66528440393833) (lf 882806691430072332) (lf 11074117765)) (node (lf 8117288054694580748428) (lf 3260771) (lf 8707854105766852788298) (lf 8117288054694580748428)) (node (lf 516155) (lf 1134990677303197720) (lf 516155) (lf 516155)) (node (lf 53332555767885) (lf 1008922872280514644) (lf 53332555767885) (lf 53332555767885))) (node (node (lf 5033287691) (lf 9445872513899808129212) (lf 111060607123476) (lf 5033287691)) (node (lf 100617059377319) (lf 954870333587488792) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912455614601) (lf 95668786282536) (lf 114912455614601) (lf 114912455614601)) (node (lf 1892547) (lf 11006631972) (lf 1892547) (lf 1892547))) (node (node (lf 114909770817677) (lf 3375377) (lf 8560118003799113007142) (lf 114909770817677)) (node (lf 131403384971431) (lf 16644333688) (lf 131403384971431) (lf 131403384971431)) (node (lf 8781650092016033906830) (lf 12214730806) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1049465172316979368) (lf 1004423677142073424) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1253401) (lf 3277117) (lf 129754720993336) (lf 1253401)) (node (lf 100617327796375) (lf 116557896908816) (lf 100617327796375) (lf 100617327796375)) (node (lf 1744981) (lf 9298167919530025418806) (lf 1744981) (lf 1744981)) (node (lf 111225898279995991999184976) (lf 8117333079141820743688) (lf 111225898279995991999184976) (lf 111225898279995991999184976)))) (node (node (node (lf 13355786375) (lf 141303956185273) (lf 111060070252556) (lf 13355786375)) (node (lf 1319055) (lf 3457393) (lf 129757942218856) (lf 1319055)) (node (lf 1630403) (lf 8264898035527627112476) (lf 1630403) (lf 1630403)) (node (lf 121510733455517) (lf 630578720997998600) (lf 121510733455517) (lf 121510733455517))) (node (node (lf 42333143932939) (lf 2105567) (lf 7674593222366639472676) (lf 42333143932939)) (node (lf 3825541159) (lf 11274616867) (lf 3825541159) (lf 3825541159)) (node (lf 58829979623499) (lf 7600878305864728363048) (lf 58829979623499) (lf 58829979623499)) (node (lf 16443580645) (lf 990885382885965866) (lf 16443580645) (lf 16443580645))) (node (node (lf 10403094675) (lf 3391773) (lf 134151559610406) (lf 10403094675)) (node (lf 11289920815357227327522) (lf 117658683621452) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 53331750395921) (lf 123158724870216) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040943819) (lf 15571083368) (lf 16040943819) (lf 16040943819))) (node (node (lf 101715631349897) (lf 3293515) (lf 8560226102284798001212) (lf 101715631349897)) (node (lf 12416639129) (lf 1008885487811264528) (lf 12416639129) (lf 12416639129)) (node (lf 134705007206549) (lf 1008916274136842312) (lf 134705007206549) (lf 134705007206549)) (node (lf 16846315699) (lf 936856483760046088) (lf 16846315699) (lf 16846315699))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16980582645) (lf 8707854069482969071624) (lf 77978150488493595035746308)) (node (lf 12550627467) (lf 3293523) (lf 990907379896516690) (lf 12550627467)) (node (lf 67623924949019) (lf 9297861658262689251352) (lf 67623924949019) (lf 67623924949019)) (node (lf 67626072694859) (lf 1117009263874179148) (lf 67626072694859) (lf 67626072694859))) (node (node (lf 79791760605869320014209028) (lf 16846250171) (lf 7305676346494193844244) (lf 79791760605869320014209028)) (node (lf 1319065) (lf 3473789) (lf 1319065) (lf 1319065)) (node (lf 47834057990151) (lf 819740901605031964) (lf 47834057990151) (lf 47834057990151)) (node (lf 1843297) (lf 9395757068) (lf 1843297) (lf 1843297))) (node (node (lf 3154239499) (lf 2105569) (lf 103365099356196) (lf 3154239499)) (node (lf 128105521160359) (lf 11677319203) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535388921869) (lf 927833889731887144) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911047) (lf 115461875032146) (lf 16040911047) (lf 16040911047))) (node (node (lf 117108257235091) (lf 3162411) (lf 108863597101106) (lf 117108257235091)) (node (lf 12685090981) (lf 117660831318102) (lf 12685090981) (lf 12685090981)) (node (lf 123159329702032) (lf 138552693194836) (lf 123159329702032) (lf 123159329702032)) (node (lf 15906717924) (lf 6051198663690790535176) (lf 15906717924) (lf 15906717924)))) (node (node (node (lf 1089541) (lf 7986667575) (lf 882795696313630732) (lf 1089541)) (node (lf 85837127663781805736230924) (lf 3342685) (lf 120959567364166) (lf 85837127663781805736230924)) (node (lf 173726931304476) (lf 117657945423896) (lf 173726931304476) (lf 173726931304476)) (node (lf 9224371956382669815962) (lf 954876378217087054) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 110512261243017) (lf 139105067180253) (lf 909834886801080340) (lf 110512261243017)) (node (lf 10773348921001831055364) (lf 927848735286345744) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8486466157489704943750) (lf 8265096193911231774748) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 843811) (lf 990873288258060308) (lf 843811) (lf 843811))) (node (node (lf 5435957263) (lf 3424519) (lf 9002956954059747770404) (lf 5435957263)) (node (lf 129204361715851) (lf 14227767331) (lf 129204361715851) (lf 129204361715851)) (node (lf 114912858300615) (lf 123156980039726) (lf 114912858300615) (lf 114912858300615)) (node (lf 66527500509225) (lf 1044943972181205062) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 5838659591) (lf 3359031) (lf 936856486981271608) (lf 5838659591)) (node (lf 1499191) (lf 92368640737296) (lf 1499191) (lf 1499191)) (node (lf 120410953392339) (lf 1008901980485681198) (lf 120410953392339) (lf 120410953392339)) (node (lf 62129856946281) (lf 7305649318299359805448) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 13221798021) (lf 66528306077753) (lf 7674692288364302270476) (lf 13221798021)) (node (lf 8117414157133615890572) (lf 3211625) (lf 127557308317776) (lf 8117414157133615890572)) (node (lf 17248526521) (lf 8265105198911463276568) (lf 17248526521) (lf 17248526521)) (node (lf 53332555702301) (lf 1008923971792142422) (lf 53332555702301) (lf 53332555702301))) (node (node (lf 10403029131) (lf 1056879) (lf 8117504222524730900500) (lf 10403029131)) (node (lf 100617059360903) (lf 89620399128600) (lf 100617059360903) (lf 100617059360903)) (node (lf 128106595131529) (lf 11274911784) (lf 128106595131529) (lf 128106595131529)) (node (lf 1990851) (lf 1062939679261188132) (lf 1990851) (lf 1990851))) (node (node (lf 936828446616682632) (lf 3178773) (lf 909834888009039910) (lf 936828446616682632)) (node (lf 130853629116558) (lf 16912449603) (lf 130853629116558) (lf 130853629116558)) (node (lf 62127843434573) (lf 12482871354) (lf 62127843434573) (lf 62127843434573)) (node (lf 1925227) (lf 1062972121565462608) (lf 1925227) (lf 1925227))) (node (node (lf 31337759285257) (lf 3211591) (lf 8707908139066776682552) (lf 31337759285257)) (node (lf 1107986675685179542) (lf 9664593936) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 64327672045589) (lf 9298122885732774887482) (lf 64327672045589) (lf 64327672045589)) (node (lf 7852679219) (lf 7748434226463977652232) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 13355901063) (lf 1121531563521933496) (lf 8707800028486463782924) (lf 13355901063)) (node (lf 1826971) (lf 3195253) (lf 1826971) (lf 1826971)) (node (lf 117111478853765) (lf 95667980976156) (lf 117111478853765) (lf 117111478853765)) (node (lf 139103322218653) (lf 107761267105800) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 9887797105876965343236) (lf 2023663) (lf 9002758795676143108132) (lf 9887797105876965343236)) (node (lf 57728185999399) (lf 783718705078321192) (lf 57728185999399) (lf 57728185999399)) (node (lf 99740291233317385855918146) (lf 9297978760649094119464) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 15906676933) (lf 107764488331320) (lf 15906676933) (lf 15906676933))) (node (node (lf 14161207443) (lf 3359007) (lf 7674674290458467172394) (lf 14161207443)) (node (lf 12282388627) (lf 10939662412) (lf 12282388627) (lf 12282388627)) (node (lf 62127843385361) (lf 13825065036) (lf 62127843385361) (lf 62127843385361)) (node (lf 15772246187) (lf 16375513183) (lf 15772246187) (lf 15772246187))) (node (node (lf 828746454143238280) (lf 3457357) (lf 127555966140476) (lf 828746454143238280)) (node (lf 16711622839) (lf 927820695592353808) (lf 16711622839) (lf 16711622839)) (node (lf 1098999269653364884) (lf 8043744296414825070664) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 68727597867123) (lf 1062957273326649352) (lf 68727597867123) (lf 68727597867123))))) (node (node (node (node (lf 1335429) (lf 139104664461525) (lf 6272559594774731063308) (lf 1335429)) (node (lf 1286173) (lf 3359063) (lf 15839297644) (lf 1286173)) (node (lf 94905178124558541550600218) (lf 756688305382555672) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104576584825608357357895706) (lf 117655261069388) (lf 104576584825608357357895706) (lf 104576584825608357357895706))) (node (node (lf 92919001325703) (lf 68727732084845) (lf 8117333085738890510356) (lf 92919001325703)) (node (lf 1843361) (lf 3383707) (lf 1843361) (lf 1843361)) (node (lf 98531217785703672605851654) (lf 7896107269240841109532) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 106390194929471084095471648) (lf 747678908379611156) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 9731956875) (lf 3219847) (lf 13154680868) (lf 9731956875)) (node (lf 128104447385737) (lf 12214255651) (lf 128104447385737) (lf 128104447385737)) (node (lf 59929625501773) (lf 8265123222106065813544) (lf 59929625501773) (lf 59929625501773)) (node (lf 15503777959) (lf 1827012) (lf 15503777959) (lf 15503777959))) (node (node (lf 117108525703317) (lf 3309867) (lf 8117477217419641045042) (lf 117108525703317)) (node (lf 16443187365) (lf 123156241973344) (lf 16443187365) (lf 16443187365)) (node (lf 47834460741651) (lf 136353804124246) (lf 47834460741651) (lf 47834460741651)) (node (lf 1957999) (lf 6936642379230459625480) (lf 1957999) (lf 1957999)))) (node (node (node (lf 1409392645) (lf 16712130743) (lf 8707601870102859120652) (lf 1409392645)) (node (lf 88521223348365) (lf 3440993) (lf 8707908146763358076998) (lf 88521223348365)) (node (lf 12685107357) (lf 136349643374616) (lf 12685107357) (lf 12685107357)) (node (lf 68725987057755) (lf 1008919573745631310) (lf 68725987057755) (lf 68725987057755))) (node (node (lf 7379454317793297612932) (lf 141304224653533) (lf 990899680093896724) (lf 7379454317793297612932)) (node (lf 15369281669) (lf 107212048302096) (lf 15369281669) (lf 15369281669)) (node (lf 57729259986953) (lf 963856089681149980) (lf 57729259986953) (lf 57729259986953)) (node (lf 106994141370981130044981282) (lf 846766896274964516) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 5435957257) (lf 3260681) (lf 134151425392676) (lf 5435957257)) (node (lf 1053944578863022218) (lf 14631329882) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 131405532717255) (lf 102266795671606) (lf 131405532717255) (lf 131405532717255)) (node (lf 136904835915945) (lf 13556768842) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 12282175639) (lf 3522871) (lf 108863999754296) (lf 12282175639)) (node (lf 65424767508503) (lf 756683909751963664) (lf 65424767508503) (lf 65424767508503)) (node (lf 120410819158163) (lf 837769591349788726) (lf 120410819158163) (lf 120410819158163)) (node (lf 62129722695761) (lf 8560027915313891016712) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 4764803079) (lf 13872528070710259515448) (lf 936856484028481548) (lf 4764803079)) (node (lf 778273) (lf 3342697) (lf 9003002014245277368400) (lf 778273)) (node (lf 140750106329248) (lf 1008889886931681304) (lf 140750106329248) (lf 140750106329248)) (node (lf 68725718556701) (lf 1008926170815397978) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 13624270987) (lf 1007711) (lf 120956211920916) (lf 13624270987)) (node (lf 8486285992611741450374) (lf 10469269532) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8560226109437932765320) (lf 119858042454056) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1876069) (lf 107763280371750) (lf 1876069) (lf 1876069))) (node (node (lf 1204243) (lf 3293461) (lf 1062957275339915302) (lf 1204243)) (node (lf 7583686673) (lf 95668451278894) (lf 7583686673) (lf 7583686673)) (node (lf 44535523123217) (lf 12483166266) (lf 44535523123217) (lf 44535523123217)) (node (lf 7315742763) (lf 1004423677276291154) (lf 7315742763) (lf 7315742763))) (node (node (lf 10330428900450345598984) (lf 3342663) (lf 13154877500) (lf 10330428900450345598984)) (node (lf 66524279136297) (lf 7600878292670588829712) (lf 66524279136297) (lf 66524279136297)) (node (lf 121510330785989) (lf 9298167921729048674362) (lf 121510330785989) (lf 121510330785989)) (node (lf 7718199347) (lf 8560117987306438590472) (lf 7718199347) (lf 7718199347)))) (node (node (node (lf 40133315338247) (lf 8389615731) (lf 129751768203276) (lf 40133315338247)) (node (lf 999887088542466190) (lf 3342709) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 954873085387358340) (lf 10469605404) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1135030266232520860) (lf 9127583752) (lf 1135030266232520860) (lf 1135030266232520860))) (node (node (lf 86321394720907) (lf 2105473) (lf 7305712384087305895972) (lf 86321394720907)) (node (lf 7046766629) (lf 107213658619944) (lf 7046766629) (lf 7046766629)) (node (lf 99740291233317385788735498) (lf 9297996775047603634216) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15369543845) (lf 909830485197799484) (lf 15369543845) (lf 15369543845))) (node (node (lf 7748434236364146507923) (lf 3522847) (lf 13154730026) (lf 7748434236364146507923)) (node (lf 133603213631667) (lf 954876383787122766) (lf 133603213631667) (lf 133603213631667)) (node (lf 101553901283135817486237712) (lf 15033172044) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129722712141) (lf 5460866824533992112136) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1946378259) (lf 3490127) (lf 936857587298205766) (lf 1946378259)) (node (lf 2039993) (lf 9298122862643030704144) (lf 2039993) (lf 2039993)) (node (lf 12618104422856248672278) (lf 9298140907827865796680) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13724936103172250681444) (lf 111059801817096) (lf 13724936103172250681444) (lf 13724936103172250681444)))))) (node (node (node (node (node (lf 90117) (lf 136905641320661) (lf 8707800026287440527368) (lf 90117)) (node (lf 6107389979) (lf 3260753) (lf 1044946177378549834) (lf 6107389979)) (node (lf 16711622825) (lf 1116971880479064080) (lf 16711622825) (lf 16711622825)) (node (lf 999917328870719638) (lf 1008919572671742028) (lf 999917328870719638) (lf 999917328870719638))) (node (node (lf 40133852274697) (lf 16980599027) (lf 90169885884436) (lf 40133852274697)) (node (lf 2214797329) (lf 3506553) (lf 2214797329) (lf 2214797329)) (node (lf 47834058006599) (lf 10469900316) (lf 47834058006599) (lf 47834058006599)) (node (lf 778331) (lf 738667311078342668) (lf 778331) (lf 778331))) (node (node (lf 85771571798154) (lf 8658034785) (lf 882806693040685092) (lf 85771571798154)) (node (lf 7046897705) (lf 1008898686447255592) (lf 7046897705) (lf 7046897705)) (node (lf 1053962173398212802) (lf 963862685006004264) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7047274535) (lf 990895278490615868) (lf 7047274535) (lf 7047274535))) (node (node (lf 46731190542357) (lf 3309861) (lf 8707800044979138199594) (lf 46731190542357)) (node (lf 16443187379) (lf 963886881576763476) (lf 16443187379) (lf 16443187379)) (node (lf 123709085573265) (lf 123159127523406) (lf 123709085573265) (lf 123709085573265)) (node (lf 13429788193594314408036) (lf 7305541231908302716936) (lf 13429788193594314408036) (lf 13429788193594314408036)))) (node (node (node (lf 1597575) (lf 8121147507) (lf 7453151215494289850380) (lf 1597575)) (node (lf 33537050976269) (lf 3391835) (lf 1099005865581510760) (lf 33537050976269)) (node (lf 846779546229620890) (lf 95667712540696) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 121510733373595) (lf 1135026961187029068) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 110510650499205) (lf 68727329235005) (lf 7674647256766074994708) (lf 110510650499205)) (node (lf 1351843) (lf 3539327) (lf 1351843) (lf 1351843)) (node (lf 113812943986823) (lf 963856087936237596) (lf 113812943986823) (lf 113812943986823)) (node (lf 9445746397716005126304) (lf 891794096455729172) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 13892706443) (lf 3318163) (lf 111061680865316) (lf 13892706443)) (node (lf 1044936279962468488) (lf 13087752250) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12249052440094493458444) (lf 1134999473396514856) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 62129454243881) (lf 129757338959980) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 14295408773) (lf 3309873) (lf 115460666966066) (lf 14295408773)) (node (lf 16443023509) (lf 138549404860528) (lf 16443023509) (lf 16443023509)) (node (lf 50033618214931) (lf 15033303136) (lf 50033618214931) (lf 50033618214931)) (node (lf 7449731119) (lf 8117233999950018412552) (lf 7449731119) (lf 7449731119)))) (node (node (node (lf 11074084997) (lf 16577650871) (lf 8560036924712169029644) (lf 11074084997)) (node (lf 121508719730837) (lf 3162467) (lf 129755928952906) (lf 121508719730837)) (node (lf 2072765) (lf 1008889885857775640) (lf 2072765) (lf 2072765)) (node (lf 68725718605901) (lf 8265105231896812109908) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 1812045835) (lf 9445872513900345131228) (lf 108861583835156) (lf 1812045835)) (node (lf 88859811120685952419553314) (lf 10939990040) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 128106595147973) (lf 1116978477548830748) (lf 128106595147973) (lf 128106595147973)) (node (lf 1876131) (lf 945846088077295652) (lf 1876131) (lf 1876131))) (node (node (lf 114908697059465) (lf 3260685) (lf 97867675353126) (lf 114908697059465)) (node (lf 3154436111) (lf 917571) (lf 3154436111) (lf 3154436111)) (node (lf 8191291231262545068174) (lf 117659958689846) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 136904835670185) (lf 1062972121162809418) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 14429642887) (lf 3506491) (lf 115461069619256) (lf 14429642887)) (node (lf 101717107957927) (lf 109960827043856) (lf 101717107957927) (lf 101717107957927)) (node (lf 8929188018558074372242) (lf 1135007169977614390) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8657969257) (lf 882798994580127752) (lf 8657969257) (lf 8657969257)))) (node (node (node (lf 9597689991) (lf 136905775456441) (lf 7674737324360576057356) (lf 9597689991)) (node (lf 86441664369572614215221262) (lf 3342701) (lf 129756465823826) (lf 86441664369572614215221262)) (node (lf 614467) (lf 6715371533333206204444) (lf 614467) (lf 614467)) (node (lf 139103322218715) (lf 9298276029010826690656) (lf 139103322218715) (lf 139103322218715))) (node (node (lf 1155085) (lf 2105595) (lf 9003074038853966594068) (lf 1155085)) (node (lf 31338833174565) (lf 954870333855924252) (lf 31338833174565) (lf 31338833174565)) (node (lf 50033081294923) (lf 783718701655769128) (lf 50033081294923) (lf 50033081294923)) (node (lf 7315693605) (lf 1004418177033715754) (lf 7315693605) (lf 7315693605))) (node (node (lf 5570256915) (lf 3490073) (lf 114360350015526) (lf 5570256915)) (node (lf 167133283942416) (lf 109962102145096) (lf 167133283942416) (lf 167133283942416)) (node (lf 62127843418185) (lf 116561655005256) (lf 62127843418185) (lf 62127843418185)) (node (lf 16846266603) (lf 14967079004) (lf 16846266603) (lf 16846266603))) (node (node (lf 88520954912905) (lf 3195211) (lf 108864268189756) (lf 88520954912905)) (node (lf 11511308765289750265880) (lf 927820693310636048) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 134704470319253) (lf 954873077803089992) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577880275) (lf 8117414143935113560072) (lf 16577880275) (lf 16577880275))))) (node (node (node (node (lf 90119) (lf 16443662549) (lf 127552476479496) (lf 90119)) (node (lf 14698127515) (lf 3195219) (lf 1044949475913433168) (lf 14698127515)) (node (lf 67624059232307) (lf 702645109854011416) (lf 67624059232307) (lf 67624059232307)) (node (lf 1794139) (lf 963886874261880908) (lf 1794139) (lf 1794139))) (node (node (lf 79791760605864921497911300) (lf 16846315739) (lf 8117315071340380995604) (lf 79791760605864921497911300)) (node (lf 1319069) (lf 3391869) (lf 1319069) (lf 1319069)) (node (lf 47833655336967) (lf 6863008536317934354460) (lf 47833655336967) (lf 47833655336967)) (node (lf 1827035) (lf 909804096918732812) (lf 1827035) (lf 1827035))) (node (node (lf 1140973575) (lf 2105597) (lf 8560118002699601379364) (lf 1140973575)) (node (lf 92919941079177) (lf 1116985077504344104) (lf 92919941079177) (lf 92919941079177)) (node (lf 8634058124478159274122) (lf 1116985074618302504) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577798375) (lf 122609104093258) (lf 16577798375) (lf 16577798375))) (node (node (lf 10182981046451145187332) (lf 3227943) (lf 882808893003497522) (lf 10182981046451145187332)) (node (lf 12013838485) (lf 1135023667417153620) (lf 12013838485) (lf 12013838485)) (node (lf 114912791167120) (lf 123159530176596) (lf 114912791167120) (lf 114912791167120)) (node (lf 13429788193594314358860) (lf 8117197971152999383048) (lf 13429788193594314358860) (lf 13429788193594314358860)))) (node (node (node (lf 1335443) (lf 7986896951) (lf 8707529812508821061644) (lf 1335443)) (node (lf 85837127663781805736280084) (lf 3195229) (lf 8560226107782356140102) (lf 85837127663781805736280084)) (node (lf 1126002723126591642) (lf 10201169944) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8191345281055680184474) (lf 136347495825484) (lf 8191345281055680184474) (lf 8191345281055680184474))) (node (node (lf 92919001391241) (lf 114852675792889672121417788) (lf 7674692292762348781588) (lf 92919001391241)) (node (lf 1351717) (lf 13087408144) (lf 1351717) (lf 1351717)) (node (lf 7896134315035445444742) (lf 1116978477548535836) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 876647) (lf 945837291984273428) (lf 876647) (lf 876647))) (node (node (lf 1187857) (lf 3449251) (lf 8560226089090658467876) (lf 1187857)) (node (lf 10994736881380117200906) (lf 1597516) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 44535523139655) (lf 11677564974) (lf 44535523139655) (lf 44535523139655)) (node (lf 66528037642313) (lf 13288333382) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1677910023) (lf 3277107) (lf 129754318340146) (lf 1677910023)) (node (lf 1098979476094877844) (lf 8264825971336519286800) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 102158438002440724053245970) (lf 16912449648) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16040911023) (lf 6272631650169745866760) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 13221601413) (lf 66528440393785) (lf 7674674273965792755724) (lf 13221601413)) (node (lf 8117414157133615939732) (lf 3309923) (lf 8707908148962381332554) (lf 8117414157133615939732)) (node (lf 516151) (lf 8043708241229526974488) (lf 516151) (lf 516151)) (node (lf 68725987057749) (lf 1135023662652325972) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 5033385995) (lf 9335178535360133824700) (lf 8707773011286746021908) (lf 5033385995)) (node (lf 96218610196615) (lf 981891931351760920) (lf 96218610196615) (lf 96218610196615)) (node (lf 128106595147913) (lf 100066832859176) (lf 128106595147913) (lf 128106595147913)) (node (lf 1892515) (lf 14966620196) (lf 1892515) (lf 1892515))) (node (node (lf 114909770817673) (lf 3408145) (lf 882808892198191142) (lf 114909770817673)) (node (lf 96218677297294) (lf 16643981379) (lf 96218677297294) (lf 96218677297294)) (node (lf 1712209) (lf 136351656640566) (lf 1712209) (lf 1712209)) (node (lf 9150634525732254580904) (lf 1044949469739221055) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 13745439023113) (lf 3350935) (lf 134152767569976) (lf 13745439023113)) (node (lf 828762948696850582) (lf 117657408552976) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 64327672045651) (lf 1135007169977909302) (lf 64327672045651) (lf 64327672045651)) (node (lf 1990771) (lf 8560054936911655288840) (lf 1990771) (lf 1990771)))) (node (node (node (lf 11208351879) (lf 1153058410315284712) (lf 114358605185036) (lf 11208351879)) (node (lf 1826977) (lf 3482023) (lf 134155988795496) (lf 1826977)) (node (lf 1663171) (lf 756690506821730332) (lf 1663171) (lf 1663171)) (node (lf 139103053766813) (lf 666607515869544456) (lf 139103053766813) (lf 139103053766813))) (node (node (lf 15944059559941) (lf 2056439) (lf 91270471270436) (lf 15944059559941)) (node (lf 2751782921) (lf 11275624488) (lf 2751782921) (lf 2751782921)) (node (lf 50032947060747) (lf 8043600163634562908200) (lf 50032947060747) (lf 50032947060747)) (node (lf 15638241477) (lf 1044928579018416170) (lf 15638241477) (lf 15638241477))) (node (node (lf 12013707411) (lf 3473693) (lf 8707854085975643488294) (lf 12013707411)) (node (lf 11289920813158002606098) (lf 117660831105100) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 62127843418129) (lf 13422690376) (lf 62127843418129) (lf 62127843418129)) (node (lf 16040943787) (lf 15838576735) (lf 16040943787) (lf 16040943787))) (node (node (lf 6789122479188201341064) (lf 3342667) (lf 8707800054874742849596) (lf 6789122479188201341064)) (node (lf 16711622839) (lf 79172354015248) (lf 16711622839) (lf 16711622839)) (node (lf 134704470204565) (lf 109958679593032) (lf 134704470204565) (lf 134704470204565)) (node (lf 16309182643) (lf 13154451464) (lf 16309182643) (lf 16309182643))))) (node (node (node (node (lf 1106053) (lf 136905641205973) (lf 8707908112678497615880) (lf 1106053)) (node (lf 14698111115) (lf 3342675) (lf 1098993770953605202) (lf 14698111115)) (node (lf 94902964506261946789871642) (lf 92369177608216) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 50033349713947) (lf 1135023662652096588) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 84122371432583) (lf 16846119099) (lf 7674611227969055965204) (lf 84122371432583)) (node (lf 15100813465) (lf 3506557) (lf 15100813465) (lf 15100813465)) (node (lf 56630687883271) (lf 9297978754052024352796) (lf 56630687883271) (lf 56630687883271)) (node (lf 12987084341976450695248) (lf 9396019212) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 3154239495) (lf 3162371) (lf 8707709969688055742500) (lf 3154239495)) (node (lf 128104447402121) (lf 11678277678) (lf 128104447402121) (lf 128104447402121)) (node (lf 59929625469003) (lf 9150512894450206359592) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040911015) (lf 122609640964178) (lf 16040911015) (lf 16040911015))) (node (node (lf 14295408787) (lf 3195179) (lf 8117459203021131530290) (lf 14295408787)) (node (lf 12685090965) (lf 1008926174237950042) (lf 12685090965) (lf 12685090965)) (node (lf 1728595) (lf 119861129461846) (lf 1728595) (lf 1728595)) (node (lf 16913375466) (lf 6272559592575707807752) (lf 16913375466) (lf 16913375466)))) (node (node (node (lf 872488965) (lf 16712130803) (lf 7674584201973245181964) (lf 872488965)) (node (lf 86322065875085) (lf 3318163) (lf 127556637229126) (lf 86322065875085)) (node (lf 1423205656064114716) (lf 119856968712216) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1810525) (lf 8043744299713359953998) (lf 1810525) (lf 1810525))) (node (node (lf 6198790635083801870468) (lf 139105067049149) (lf 936856484565352468) (lf 6198790635083801870468)) (node (lf 10773348921001831055364) (lf 963877532305375248) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1646665) (lf 9298113862040845713436) (lf 1646665) (lf 1646665)) (node (lf 942187) (lf 1044916484390510612) (lf 942187) (lf 942187))) (node (node (lf 1140957193) (lf 3457287) (lf 120957285662756) (lf 1140957193)) (node (lf 837765199679471754) (lf 14227767363) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 131405666967755) (lf 11677859886) (lf 131405666967755) (lf 131405666967755)) (node (lf 108807456308923179341512744) (lf 1062972120894373958) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5838921751) (lf 3408183) (lf 13154844728) (lf 5838921751)) (node (lf 31339772796967) (lf 756683907336044560) (lf 31339772796967) (lf 31339772796967)) (node (lf 133605092925651) (lf 95665028431918) (lf 133605092925651) (lf 133605092925651)) (node (lf 7584211053) (lf 7453223270889304653832) (lf 7584211053) (lf 7584211053)))) (node (node (node (lf 1105927) (lf 70926621024313) (lf 103363488743436) (lf 1105927)) (node (lf 270363) (lf 3228009) (lf 129756331606096) (lf 270363)) (node (lf 17248526497) (lf 8265123213309972791320) (lf 17248526497) (lf 17248526497)) (node (lf 68725987057693) (lf 9150593984532266614870) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 11476770955) (lf 1056863) (lf 8707800032884510294036) (lf 11476770955)) (node (lf 127005338427527) (lf 107212585173016) (lf 127005338427527) (lf 127005338427527)) (node (lf 128107132035209) (lf 113260972589096) (lf 128107132035209) (lf 128107132035209)) (node (lf 1990819) (lf 1062939679261450276) (lf 1990819) (lf 1990819))) (node (node (lf 936836693155233932) (lf 3195157) (lf 936856485773312038) (lf 936836693155233932)) (node (lf 1071952929991475342) (lf 16913031292) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 44535523155985) (lf 113262180548666) (lf 44535523155985) (lf 44535523155985)) (node (lf 7449976939) (lf 14093639762) (lf 7449976939) (lf 7449976939))) (node (node (lf 84626873552489231146975240) (lf 3227975) (lf 891820490975920188) (lf 84626873552489231146975240)) (node (lf 1107986125593821334) (lf 136349106503696) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1531287651155091538) (lf 981886980865081402) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 7986896979) (lf 97865662087176) (lf 7986896979) (lf 7986896979)))) (node (node (node (lf 13356032135) (lf 1153058410315186360) (lf 9002947933666353479692) (lf 13356032135)) (node (lf 1237135) (lf 3228021) (lf 1237135) (lf 1237135)) (node (lf 125907571875973) (lf 100066027552796) (lf 125907571875973) (lf 125907571875973)) (node (lf 1135030266232520916) (lf 891787499385962504) (lf 1135030266232520916) (lf 1135030266232520916))) (node (node (lf 9887797112474236461066) (lf 2023647) (lf 882798996459175972) (lf 9887797112474236461066)) (node (lf 57727112241161) (lf 819747502097350696) (lf 57727112241161) (lf 57727112241161)) (node (lf 99739700883462732043010058) (lf 837761894768394280) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906676901) (lf 12348547128) (lf 15906676901) (lf 15906676901))) (node (node (lf 12013756563) (lf 3408159) (lf 101166478721066) (lf 12013756563)) (node (lf 16308953267) (lf 7516815427) (lf 16308953267) (lf 16308953267)) (node (lf 62128917192721) (lf 14227767372) (lf 62128917192721) (lf 62128917192721)) (node (lf 9224444023324234301610) (lf 16376389748) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 828750302635278472) (lf 3359055) (lf 134153036005436) (lf 828750302635278472)) (node (lf 136901614297257) (lf 9150512881256066826256) (lf 136901614297257) (lf 136901614297257)) (node (lf 1098995421161226388) (lf 8265105225299742343240) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 68727597867109) (lf 7453376393276635529224) (lf 68727597867109) (lf 68727597867109))))) (node (node (node (node (lf 1597573) (lf 16980549861) (lf 6567707499954620760076) (lf 1597573)) (node (lf 15944730714125) (lf 3424599) (lf 16376168564) (lf 15944730714125)) (node (lf 103916399648939) (lf 7600815246673852039192) (lf 103916399648939) (lf 103916399648939)) (node (lf 121510733439179) (lf 1135024762163740748) (lf 121510733439179) (lf 121510733439179))) (node (node (lf 110511187370119) (lf 68727732084829) (lf 8560054943508725055508) (lf 110511187370119)) (node (lf 303139) (lf 3408255) (lf 303139) (lf 303139)) (node (lf 98531217821732469624815622) (lf 8043681221830785957916) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 12987084341976450596896) (lf 1004393986301149204) (lf 12987084341976450596896) (lf 12987084341976450596896))) (node (node (lf 9731956871) (lf 3252619) (lf 1044942876696182820) (lf 9731956871)) (node (lf 128105521160329) (lf 12215148598) (lf 128105521160329) (lf 128105521160329)) (node (lf 51132727140365) (lf 1008898683024703528) (lf 51132727140365) (lf 51132727140365)) (node (lf 9076870068535266164902) (lf 120959433171036) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10268876933) (lf 3326251) (lf 9002920932959310135346) (lf 10268876933)) (node (lf 16443187349) (lf 123158389456992) (lf 16443187349) (lf 16443187349)) (node (lf 63228026200147) (lf 123159932829786) (lf 63228026200147) (lf 63228026200147)) (node (lf 7584211047) (lf 882786899952041992) (lf 7584211047) (lf 7584211047)))) (node (node (node (lf 2483134469) (lf 16577880279) (lf 9002749775282748817420) (lf 2483134469)) (node (lf 103914654638221) (lf 3473761) (lf 114362765934666) (lf 103914654638221)) (node (lf 16980091067) (lf 138548666662936) (lf 16980091067) (lf 16980091067)) (node (lf 53332555816989) (lf 9150593980134220103758) (lf 53332555816989) (lf 53332555816989))) (node (node (lf 7379454317793767399558) (lf 139104664527069) (lf 1044942875622440980) (lf 7379454317793767399558)) (node (lf 1026913085091496068) (lf 1116999919636250640) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 57729796874249) (lf 9298122869240100470812) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892581) (lf 107763146154020) (lf 1892581) (lf 1892581))) (node (node (lf 5436088337) (lf 3293449) (lf 8707854084876131860516) (lf 5436088337)) (node (lf 8633913991695749628042) (lf 15033720928) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 113813078204559) (lf 109963377180726) (lf 113813078204559) (lf 113813078204559)) (node (lf 128108608430249) (lf 14966931530) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 14429659287) (lf 3277113) (lf 111063023042616) (lf 14429659287)) (node (lf 93694038668630720082395158) (lf 9150341744470226436112) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 133605361377491) (lf 837769593765707830) (lf 133605361377491) (lf 133605361377491)) (node (lf 7584194665) (lf 8707601867903835865096) (lf 7584194665) (lf 7584194665)))) (node (node (node (lf 4764852231) (lf 13872496543863466164280) (lf 13154484236) (lf 4764852231)) (node (lf 221207) (lf 3178861) (lf 8707908152260916215888) (lf 221207)) (node (lf 17181409440) (lf 9298167903037351002136) (lf 17181409440) (lf 17181409440)) (node (lf 68725718491165) (lf 9150593986731289870426) (lf 68725718491165) (lf 68725718491165))) (node (node (lf 11476885643) (lf 974959) (lf 127553281785876) (lf 11476885643)) (node (lf 8486322021408760414342) (lf 10940022812) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1044945627757707400) (lf 123156577386536) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7315726437) (lf 122608701194278) (lf 7315726437) (lf 7315726437))) (node (node (lf 1543675923) (lf 3326229) (lf 1098986072358944806) (lf 1543675923)) (node (lf 7583637521) (lf 954870335600754742) (lf 7583637521) (lf 7583637521)) (node (lf 62128917192783) (lf 136351925076026) (lf 62128917192783) (lf 62128917192783)) (node (lf 8255266891) (lf 1044950569250971730) (lf 8255266891) (lf 8255266891))) (node (node (lf 10330428900450345582600) (lf 3375433) (lf 1044942878306795580) (lf 10330428900450345582600)) (node (lf 66524279136281) (lf 900799095412162576) (lf 66524279136281) (lf 66524279136281)) (node (lf 134705007206611) (lf 1116994970223247418) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577896691) (lf 882808890184925192) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 40133852209159) (lf 8389615723) (lf 134149814779916) (lf 40133852209159)) (node (lf 1318945) (lf 3252619) (lf 1318945) (lf 1318945)) (node (lf 1026930679425286276) (lf 113260167282716) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1135028616763703452) (lf 14966390792) (lf 1135028616763703452) (lf 1135028616763703452))) (node (node (lf 86321394720901) (lf 8658067577) (lf 7453286336677250744356) (lf 86321394720901)) (node (lf 31338833158153) (lf 927848736896958504) (lf 31338833158153) (lf 31338833158153)) (node (lf 129207314800843) (lf 900812289551695912) (lf 129207314800843) (lf 129207314800843)) (node (lf 9003074085041038983332) (lf 1004413780195098684) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1220629) (lf 3178789) (lf 1044942877098836010) (lf 1220629)) (node (lf 8929061901273685835922) (lf 963883583041880142) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 101553901350691461298487312) (lf 917580) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 68726792478797) (lf 6272523563778688778248) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1946378251) (lf 3539279) (lf 13289160774) (lf 1946378251)) (node (lf 12416524441) (lf 8265123208911926280208) (lf 12416524441) (lf 12416524441)) (node (lf 12618104422856248573974) (lf 1008916275210747976) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13724936103172250681428) (lf 8560199052099731406856) (lf 13724936103172250681428) (lf 13724936103172250681428)))))) (node (node (node (node (node (lf 155653) (lf 16712114419) (lf 9002947931467330224136) (lf 155653)) (node (lf 10537361555) (lf 3293521) (lf 1062960575888064586) (lf 10537361555)) (node (lf 16711622809) (lf 6198808653873847435288) (lf 16711622809) (lf 16711622809)) (node (lf 1108007568553951382) (lf 113257214492748) (lf 1108007568553951382) (lf 1108007568553951382))) (node (node (lf 40134926016521) (lf 16980599019) (lf 8707601874500905631764) (lf 40134926016521)) (node (lf 6509830169) (lf 3187075) (lf 6509830169) (lf 6509830169)) (node (lf 56630151028807) (lf 136349911810076) (lf 56630151028807) (lf 56630151028807)) (node (lf 778327) (lf 765688908842614796) (lf 778327) (lf 778327))) (node (node (lf 85771370446980) (lf 8657969249) (lf 7305739405685070168100) (lf 85771370446980)) (node (lf 7046766601) (lf 1008913530189774888) (lf 7046766601) (lf 7046766601)) (node (lf 981897982089117834) (lf 981877083783921704) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7449927719) (lf 108864805265478) (lf 7449927719) (lf 7449927719))) (node (node (lf 10182981046451145187346) (lf 3326245) (lf 127554758180906) (lf 10182981046451145187346)) (node (lf 12685041829) (lf 981901280086278228) (lf 12685041829) (lf 12685041829)) (node (lf 123709085524113) (lf 13825343566) (lf 123709085524113) (lf 123709085524113)) (node (lf 13429734148749317144652) (lf 7453115184498247565320) (lf 13429734148749317144652) (lf 13429734148749317144652)))) (node (node (node (lf 1204363) (lf 8121147495) (lf 7674512144379207122956) (lf 1204363)) (node (lf 51129237020685) (lf 3490139) (lf 1099008064604766316) (lf 51129237020685)) (node (lf 1126003273486450858) (lf 100065759117336) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 138003407855819) (lf 123152819290188) (lf 138003407855819) (lf 138003407855819))) (node (node (lf 92919001325701) (lf 68726792364093) (lf 97866467393556) (lf 92919001325701)) (node (lf 1368227) (lf 9663963152) (lf 1368227) (lf 1368227)) (node (lf 127008023060679) (lf 981870486714155036) (lf 127008023060679) (lf 127008023060679)) (node (lf 1153045214564843680) (lf 1004411578487455764) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 11745222791) (lf 3326211) (lf 8707773020082839044132) (lf 11745222791)) (node (lf 1044936279962452104) (lf 13423108168) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 100344827939109294114947084) (lf 100067235512366) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66527500755017) (lf 134155385471092) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7822122132367603810436) (lf 3326257) (lf 8560235103986494619698) (lf 7822122132367603810436)) (node (lf 846777896962130068) (lf 5756068777307456864272) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 63228026183699) (lf 136354475212896) (lf 63228026183699) (lf 63228026183699)) (node (lf 16040943823) (lf 8707529810309797806088) (lf 16040943823) (lf 16040943823)))) (node (node (node (lf 13221568645) (lf 9150697582724241866934) (lf 8117333081340843999244) (lf 13221568645)) (node (lf 121508719730829) (lf 3195235) (lf 134153975529546) (lf 121508719730829)) (node (lf 16980091037) (lf 83570400526360) (lf 16980091037) (lf 16980091037)) (node (lf 51133398229021) (lf 963886876006727764) (lf 51133398229021) (lf 51133398229021))) (node (node (lf 2885787659) (lf 9445872513900345131196) (lf 8707754996888236507156) (lf 2885787659)) (node (lf 88859811084653856798556166) (lf 13087473688) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 110514274869385) (lf 1134992876326748188) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925351) (lf 1004418176631062564) (lf 1925351) (lf 1925351))) (node (node (lf 88520417976457) (lf 3293453) (lf 882806693174902822) (lf 88520417976457)) (node (lf 25841409253391) (lf 1597552) (lf 25841409253391) (lf 25841409253391)) (node (lf 8781650092566125297806) (lf 119858981978166) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1117020816129425608) (lf 13959422032) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 14429905047) (lf 3522875) (lf 120958627840056) (lf 14429905047)) (node (lf 101717107859607) (lf 9664299024) (lf 101717107859607) (lf 101717107859607)) (node (lf 8929206032956583854226) (lf 8265069186607118663734) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7584161873) (lf 7453250292487068925960) (lf 7584161873) (lf 7584161873)))) (node (node (node (lf 10134560903) (lf 141303956283625) (lf 108861046964236) (lf 10134560903)) (node (lf 1319067) (lf 3285391) (lf 127558113624156) (lf 1319067)) (node (lf 680003) (lf 756690504405811228) (lf 680003) (lf 680003)) (node (lf 123709890977949) (lf 1135043453861691504) (lf 123709890977949) (lf 123709890977949))) (node (node (lf 15944059559947) (lf 2105591) (lf 6789149506826970382372) (lf 15944059559947)) (node (lf 22542605918217) (lf 1008913529384468508) (lf 22542605918217) (lf 22542605918217)) (node (lf 58829174317131) (lf 6863008542915004121128) (lf 58829174317131) (lf 58829174317131)) (node (lf 7852564517) (lf 11409285162) (lf 7852564517) (lf 7852564517))) (node (node (lf 5570453523) (lf 3522841) (lf 8560226090190170095654) (lf 5570453523)) (node (lf 1466419) (lf 109964249628744) (lf 1466419) (lf 1466419)) (node (lf 44535388905489) (lf 117661166649416) (lf 44535388905489) (lf 44535388905489)) (node (lf 15906726091) (lf 15570108479) (lf 15906726091) (lf 15906726091))) (node (node (lf 101715631349909) (lf 3244363) (lf 114361826410556) (lf 101715631349909)) (node (lf 1515703) (lf 963849490866470928) (lf 1515703) (lf 1515703)) (node (lf 134705007206597) (lf 963880277192048712) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880243) (lf 891820487486259208) (lf 16577880243) (lf 16577880243))))) (node (node (node (node (lf 155655) (lf 139104933028069) (lf 129751499767816) (lf 155655)) (node (lf 12550627475) (lf 3227987) (lf 1062963874422947920) (lf 12550627475)) (node (lf 33539064422427) (lf 8043483061248158040088) (lf 33539064422427) (lf 33539064422427)) (node (lf 51133398278219) (lf 981901273039798348) (lf 51133398278219) (lf 51133398278219))) (node (node (lf 79791760605869319544422404) (lf 16846315707) (lf 6567806583544469602324) (lf 79791760605869319544422404)) (node (lf 15100813469) (lf 3416479) (lf 15100813469) (lf 15100813469)) (node (lf 56629748359175) (lf 819740899189112860) (lf 56629748359175) (lf 56629748359175)) (node (lf 1827031) (lf 1004417075508805644) (lf 1827031) (lf 1827031))) (node (node (lf 3154255887) (lf 17249018081) (lf 8707691955289546227748) (lf 3154255887)) (node (lf 128104447402149) (lf 1116999921246863400) (lf 128104447402149) (lf 128104447402149)) (node (lf 51132727140427) (lf 1134999473396219944) (lf 51132727140427) (lf 51132727140427)) (node (lf 15638257863) (lf 114362363404368) (lf 15638257863) (lf 15638257863))) (node (node (lf 86321931657363) (lf 3260711) (lf 103366038880306) (lf 86321931657363)) (node (lf 16443138213) (lf 1008923975214694486) (lf 16443138213) (lf 16443138213)) (node (lf 123159329751184) (lf 14227996756) (lf 123159329751184) (lf 123159329751184)) (node (lf 138554371817700) (lf 8559919828922833928200) (lf 138554371817700) (lf 138554371817700)))) (node (node (node (lf 1597587) (lf 7986798679) (lf 9002677717688710758412) (lf 1597587)) (node (lf 85837127663781805736280076) (lf 3244381) (lf 8707800060372300988486) (lf 85837127663781805736280076)) (node (lf 1548349) (lf 113259898847256) (lf 1548349) (lf 1548349)) (node (lf 9224371956933029675162) (lf 1135043453861691468) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 110511187435657) (lf 114852675792886373586534460) (lf 103364025614356) (lf 110511187435657)) (node (lf 1315073083908046852) (lf 878297594512916496) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 8486430125394151096454) (lf 1134992876326453276) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 942183) (lf 9932890132) (lf 942183) (lf 942183))) (node (node (lf 1140973581) (lf 3383707) (lf 8707800041680603316260) (lf 1140973581)) (node (lf 102816082649227) (lf 13825761358) (lf 102816082649227) (lf 102816082649227)) (node (lf 100949364644900102929465358) (lf 116559910174766) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 66528037642281) (lf 14966898758) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 3691192343) (lf 3309875) (lf 134152364916786) (lf 3691192343)) (node (lf 1098981675118133396) (lf 85771570872336) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 102158438020455122562727954) (lf 138555109113976) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16040714415) (lf 6789140484234552836104) (lf 16040714415) (lf 16040714415)))) (node (node (node (lf 11074183301) (lf 66528440295481) (lf 101164465455116) (lf 11074183301)) (node (lf 8117414157133615939724) (lf 3342691) (lf 115462680232016) (lf 8117414157133615939724)) (node (lf 516143) (lf 8265069170114444247064) (lf 516143) (lf 516143)) (node (lf 53332555767837) (lf 9298276022413756923988) (lf 53332555767837) (lf 53332555767837))) (node (node (lf 5033517067) (lf 9445872510601273245884) (lf 9002920916466635718676) (lf 5033517067)) (node (lf 127005338443943) (lf 1008895936929988632) (lf 127005338443943) (lf 127005338443943)) (node (lf 128107132035269) (lf 102265856147496) (lf 128107132035269) (lf 128107132035269)) (node (lf 1990891) (lf 990882084351082532) (lf 1990891) (lf 1990891))) (node (node (lf 720655664502898824) (lf 3457297) (lf 8117414160427787976742) (lf 720655664502898824)) (node (lf 130853629149350) (lf 16644595832) (lf 130853629149350) (lf 130853629149350)) (node (lf 44535523156041) (lf 138550679928886) (lf 44535523156041) (lf 44535523156041)) (node (lf 1117020816129196200) (lf 1062963868517138495) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 31337759301653) (lf 3547567) (lf 8560280143281303289912) (lf 31337759301653)) (node (lf 1107986675685277862) (lf 119856431841296) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 51132995624981) (lf 900822185156345914) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986913395) (lf 8707628889501600137224) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 13355835527) (lf 9445854497302812360888) (lf 8117504218126684389388) (lf 13355835527)) (node (lf 1269911) (lf 3506545) (lf 134156257230956) (lf 1269911)) (node (lf 1728707) (lf 9150341751067296202780) (lf 1728707) (lf 1728707)) (node (lf 139103322218709) (lf 666607518017028104) (lf 139103322218709) (lf 139103322218709))) (node (node (lf 42333143965709) (lf 2056431) (lf 8560036937906308562980) (lf 42333143965709)) (node (lf 7046766631) (lf 11274838056) (lf 7046766631) (lf 7046766631)) (node (lf 58829040082955) (lf 8264961092519480180776) (lf 58829040082955) (lf 58829040082955)) (node (lf 15638241445) (lf 11946156082) (lf 15638241445) (lf 15638241445))) (node (node (lf 14161191059) (lf 3490077) (lf 8707908129171172032550) (lf 14161191059)) (node (lf 11289920815357025861650) (lf 119857706909772) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 62128917192777) (lf 136352864600136) (lf 62128917192777) (lf 62128917192777)) (node (lf 16846250187) (lf 15839518828) (lf 16846250187) (lf 16846250187))) (node (node (lf 720660063086346376) (lf 3375437) (lf 9002947960054632546364) (lf 720660063086346376)) (node (lf 12416639145) (lf 7896134284241535614992) (lf 12416639145) (lf 12416639145)) (node (lf 1098999269653364932) (lf 8265069196502723313736) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9224480056519836713138) (lf 990899679288590344) (lf 9224480056519836713138) (lf 9224480056519836713138))))) (node (node (node (node (lf 1138821) (lf 16712114405) (lf 9003056017858387312648) (lf 1138821)) (node (lf 14698373275) (lf 3375445) (lf 14765555804) (lf 14698373275)) (node (lf 94905178124558541550665770) (lf 6715371531134182948888) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 67626072629275) (lf 981902372551442508) (lf 67626072629275) (lf 67626072629275))) (node (node (lf 92918464454791) (lf 9298289549712696230074) (lf 7748398204264028389396) (lf 92918464454791)) (node (lf 1319057) (lf 3539325) (lf 1319057) (lf 1319057)) (node (lf 98531217821735768226848834) (lf 9297996768450533867548) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 12986944728738600452128) (lf 14966423564) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 5301723143) (lf 3187075) (lf 909834887874822180) (lf 5301723143)) (node (lf 101716168319113) (lf 11677491246) (lf 101716168319113) (lf 101716168319113)) (node (lf 51132458688525) (lf 8265105207707556298792) (lf 51132458688525) (lf 51132458688525)) (node (lf 16577781959) (lf 1605695) (lf 16577781959) (lf 16577781959))) (node (node (lf 86321931657349) (lf 3244331) (lf 9002902918560800620594) (lf 86321931657349)) (node (lf 16443220153) (lf 1008926176385433690) (lf 16443220153) (lf 16443220153)) (node (lf 50033618231379) (lf 123159664394326) (lf 50033618231379) (lf 50033618231379)) (node (lf 138554371817700) (lf 6567707497755597504520) (lf 138554371817700) (lf 138554371817700)))) (node (node (node (lf 1409359877) (lf 16712130791) (lf 90169349013516) (lf 1409359877)) (node (lf 103914386186381) (lf 3375457) (lf 129755660517446) (lf 103914386186381)) (node (lf 173731159187484) (lf 123155503644696) (lf 173731159187484) (lf 173731159187484)) (node (lf 53332555817045) (lf 8265105228598277226574) (lf 53332555817045) (lf 53332555817045))) (node (node (lf 7379382255801213173892) (lf 141304224719085) (lf 945863683820109844) (lf 7379382255801213173892)) (node (lf 1315106069256880132) (lf 1008895936393117712) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 57729796874311) (lf 8043744272225569259548) (lf 57729796874311) (lf 57729796874311)) (node (lf 942147) (lf 1062972117538930708) (lf 942147) (lf 942147))) (node (node (lf 44531361882121) (lf 3178761) (lf 127554355527716) (lf 44531361882121)) (node (lf 1053944579064422562) (lf 14362632278) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 114912858300559) (lf 136351119769646) (lf 114912858300559) (lf 114912858300559)) (node (lf 108807751456828358694338600) (lf 1004417079669555274) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10268893331) (lf 3424567) (lf 1044942878038360120) (lf 10268893331)) (node (lf 31339772796951) (lf 7600815242275805528080) (lf 31339772796951) (lf 31339772796951)) (node (lf 118211795902611) (lf 8265069182209072152622) (lf 118211795902611) (lf 118211795902611)) (node (lf 7584211049) (lf 7674584199774221926408) (lf 7584211049) (lf 7584211049)))) (node (node (node (lf 1006706695) (lf 13872528070710259515496) (lf 8707709956493916209164) (lf 1006706695)) (node (lf 270359) (lf 3260777) (lf 134154378182736) (lf 270359)) (node (lf 12617973920) (lf 981868289167409176) (lf 12617973920) (lf 12617973920)) (node (lf 68725718556749) (lf 9298167937122211463254) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 13624254603) (lf 1007735) (lf 9002947938064399990804) (lf 13624254603)) (node (lf 6715398561535624495238) (lf 1135014318682636312) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1044949476249747652) (lf 116559507521576) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1597603) (lf 1062972118612672548) (lf 1597603) (lf 1597603))) (node (node (lf 936836693155233928) (lf 3227925) (lf 13154697254) (lf 936836693155233928)) (node (lf 3154452497) (lf 1008901984982138926) (lf 3154452497) (lf 3154452497)) (node (lf 53331750412361) (lf 116560715481146) (lf 53331750412361) (lf 53331750412361)) (node (lf 8255283307) (lf 14966997074) (lf 8255283307) (lf 8255283307))) (node (node (lf 10330320810210796666888) (lf 3260743) (lf 909834889485434940) (lf 10330320810210796666888)) (node (lf 1515577) (lf 138548129792016) (lf 1515577) (lf 1515577)) (node (lf 1531287650685304852) (lf 9150566947541339553850) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 8255332435) (lf 7674674271766769500168) (lf 8255332435) (lf 8255332435)))) (node (node (node (lf 1122313) (lf 1153058410180968632) (lf 120955675049996) (lf 1122313)) (node (lf 1826967) (lf 3277173) (lf 1826967) (lf 1826967)) (node (lf 125908377182341) (lf 102265050841116) (lf 125908377182341) (lf 125908377182341)) (node (lf 1008927827197329564) (lf 909801897895477256) (lf 1008927827197329564) (lf 1008927827197329564))) (node (node (lf 9887797112474035109892) (lf 1958111) (lf 93469494558756) (lf 9887797112474035109892)) (node (lf 3825541157) (lf 878301994170105896) (lf 3825541157) (lf 3825541157)) (node (lf 99740291179273090748661770) (lf 8264979106917989695528) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16443547845) (lf 12348809272) (lf 16443547845) (lf 16443547845))) (node (node (lf 14161240211) (lf 3440927) (lf 882808892466626602) (lf 14161240211)) (node (lf 12550824083) (lf 13087146060) (lf 12550824083) (lf 12550824083)) (node (lf 101553901350691461298487368) (lf 14362001484) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 1941613) (lf 1062970465587028060) (lf 1941613) (lf 1941613))) (node (node (lf 828750302635262088) (lf 3440975) (lf 8560280145480326545468) (lf 828750302635262088)) (node (lf 1515689) (lf 8265105194513416765456) (lf 1515689) (lf 1515689)) (node (lf 1098999269653250196) (lf 8265123239698251857992) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 68727597867093) (lf 108860778528776) (lf 68727597867093) (lf 68727597867093))))) (node (node (node (node (lf 1138823) (lf 16980549845) (lf 6936642381429482881036) (lf 1138823)) (node (lf 18143888187405) (lf 3473751) (lf 1062970471492714588) (lf 18143888187405)) (node (lf 103916399583387) (lf 8264898033328603856920) (lf 103916399583387) (lf 103916399583387)) (node (lf 138003542139091) (lf 1008926169741606988) (lf 138003542139091) (lf 138003542139091))) (node (node (lf 110512261111943) (lf 68727732084797) (lf 882803393432010772) (lf 110512261111943)) (node (lf 319523) (lf 3441023) (lf 319523) (lf 319523)) (node (lf 98531217821735768159698950) (lf 8265042150715703230492) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1153045214564942032) (lf 1004396185324437524) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 11745239183) (lf 3260675) (lf 1062957275205697572) (lf 11745239183)) (node (lf 828755251310133384) (lf 12214362166) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 59928820162573) (lf 9150593959243499175976) (lf 59928820162573) (lf 59928820162573)) (node (lf 1908841) (lf 122610312052828) (lf 1908841) (lf 1908841))) (node (node (lf 117108257235077) (lf 3178801) (lf 7748569357542543196210) (lf 117108257235077)) (node (lf 12684927125) (lf 1117015865977405536) (lf 12684927125) (lf 12684927125)) (node (lf 50033483997203) (lf 14630649946) (lf 50033483997203) (lf 50033483997203)) (node (lf 7584211023) (lf 7305577260705321746440) (lf 7584211023) (lf 7584211023)))) (node (node (node (lf 2483200005) (lf 16577880247) (lf 882796795825274892) (lf 2483200005)) (node (lf 121506840682637) (lf 3490145) (lf 8560226109981379395658) (lf 121506840682637)) (node (lf 12685107357) (lf 8264961083723387158552) (lf 12685107357) (lf 12685107357)) (node (lf 51133398294605) (lf 9298167932724164952142) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 7379454317793767399556) (lf 139104664527037) (lf 1062957274131955732) (lf 7379454317793767399556)) (node (lf 1368103) (lf 1134996725959720976) (lf 1368103) (lf 1368103)) (node (lf 12101532530700077023240) (lf 8265123215508996046876) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1925349) (lf 122608701177892) (lf 1925349) (lf 1925349))) (node (node (lf 82209907356971112272592904) (lf 3326217) (lf 8707908128071660404772) (lf 82209907356971112272592904)) (node (lf 1433647) (lf 15033983072) (lf 1433647) (lf 1433647)) (node (lf 131405532717199) (lf 12214435894) (lf 131405532717199) (lf 131405532717199)) (node (lf 136904835899593) (lf 990902975072010314) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 12282159251) (lf 3326265) (lf 114361557975096) (lf 12282159251)) (node (lf 93696104730989123407855654) (lf 95667175669776) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 120410953375891) (lf 9297996782744185028662) (lf 120410953375891) (lf 120410953375891)) (node (lf 70926084186193) (lf 9002749773083725561864) (lf 70926084186193) (lf 70926084186193)))) (node (node (node (lf 4764917767) (lf 13872528070710259417144) (lf 990899679557025804) (lf 4764917767)) (node (lf 221199) (lf 3244397) (lf 9003056057440805912656) (lf 221199)) (node (lf 17181376672) (lf 1134990677303492632) (lf 17181376672) (lf 17181376672)) (node (lf 105181121531399715726983244) (lf 1135026961187209306) (lf 105181121531399715726983244) (lf 105181121531399715726983244))) (node (node (lf 13624369291) (lf 974943) (lf 129752305074196) (lf 13624369291)) (node (lf 8486322024707295297670) (lf 10469531676) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1044949476249747592) (lf 11275206696) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7852597349) (lf 11140849702) (lf 7852597349) (lf 7852597349))) (node (node (lf 1812111379) (lf 3375385) (lf 7674737338654227218470) (lf 1812111379)) (node (lf 167128854757392) (lf 963877534855512118) (lf 167128854757392) (lf 167128854757392)) (node (lf 53331750412305) (lf 138550948364346) (lf 53331750412305) (lf 53331750412305)) (node (lf 8255266859) (lf 1062964968028889170) (lf 8255266859) (lf 8255266859))) (node (node (lf 84122774184073) (lf 3424585) (lf 1062957276816310332) (lf 84122774184073)) (node (lf 66524279021593) (lf 8043681215233716191248) (lf 66524279021593) (lf 66524279021593)) (node (lf 121510330785941) (lf 1135009369001164858) (lf 121510330785941) (lf 121510330785941)) (node (lf 16846332147) (lf 7453331357280361742344) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 13745036271621) (lf 8389615707) (lf 8707854071681992327180) (lf 13745036271621)) (node (lf 2214830105) (lf 3375481) (lf 2214830105) (lf 2214830105)) (node (lf 8412670170696942895236) (lf 116558702215196) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1135030266232471708) (lf 990866691188293640) (lf 1135030266232471708) (lf 1135030266232471708))) (node (node (lf 702640716170477700) (lf 8658067569) (lf 7674647265562168016932) (lf 702640716170477700)) (node (lf 57728185999397) (lf 954870334661230632) (lf 57728185999397) (lf 57728185999397)) (node (lf 120410416439435) (lf 8265042157312772997160) (lf 120410416439435) (lf 120410416439435)) (node (lf 1892455) (lf 1004418178241675324) (lf 1892455) (lf 1892455))) (node (node (lf 15944596496403) (lf 3195173) (lf 8560199070791429079082) (lf 15944596496403)) (node (lf 12685090995) (lf 1008919577168183374) (lf 12685090995) (lf 12685090995)) (node (lf 101553901350691461298454544) (lf 16643981388) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 68727060930661) (lf 6789032397843495747592) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 3959660571) (lf 3178833) (lf 1044943978355294278) (lf 3959660571)) (node (lf 16711622825) (lf 981863891120898064) (lf 16711622825) (lf 16711622825)) (node (lf 135804116164807) (lf 954876376337989708) (lf 135804116164807) (lf 135804116164807)) (node (lf 13724918087124272316500) (lf 8707773004689676255240) (lf 13724918087124272316500) (lf 13724918087124272316500)))))) (node (node (node (node (node (lf 286725) (lf 139104664576213) (lf 115457848393736) (lf 286725)) (node (lf 10537361547) (lf 3342673) (lf 13960249424) (lf 10537361547)) (node (lf 1531963) (lf 85772107743256) (lf 1531963) (lf 1531963)) (node (lf 1108007568553853078) (lf 1117005965339246668) (lf 1108007568553853078) (lf 1108007568553853078))) (node (node (lf 40134926082057) (lf 16980599003) (lf 9002749779680795328532) (lf 40134926082057)) (node (lf 6509830161) (lf 3219847) (lf 6509830161) (lf 6509830161)) (node (lf 43435608825863) (lf 138548935098396) (lf 43435608825863) (lf 43435608825863)) (node (lf 778319) (lf 1004400582834143244) (lf 778319) (lf 778319))) (node (node (lf 85771571798148) (lf 17249050873) (lf 7674674287159932289060) (lf 85771571798148)) (node (lf 57728185999369) (lf 92369916395560) (lf 57728185999369) (lf 57728185999369)) (node (lf 1053955576127045770) (lf 1008898681950797864) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 6912794663) (lf 122608835657798) (lf 6912794663) (lf 6912794663))) (node (node (lf 10182981044251920580612) (lf 3162407) (lf 8707908131370195288106) (lf 10182981044251920580612)) (node (lf 12685041813) (lf 1008922875703066708) (lf 12685041813) (lf 12685041813)) (node (lf 123159329751240) (lf 136353267253326) (lf 123159329751240) (lf 123159329751240)) (node (lf 13429788193594314408012) (lf 7674476113383164837896) (lf 13429788193594314408012) (lf 13429788193594314408012)))) (node (node (node (lf 1335435) (lf 8121147479) (lf 81373255860236) (lf 1335435)) (node (lf 51131384569877) (lf 3539291) (lf 111063962566726) (lf 51131384569877)) (node (lf 1126003273486450842) (lf 102264782405656) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 120410684874907) (lf 1117015860944044108) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 110511187370117) (lf 114852675792889672658419804) (lf 8560090972305744085012) (lf 110511187370117)) (node (lf 1400995) (lf 10939924496) (lf 1400995) (lf 1400995)) (node (lf 127008023109831) (lf 1008892084881031196) (lf 127008023109831) (lf 127008023109831)) (node (lf 876645) (lf 909808494965243924) (lf 876645) (lf 876645))) (node (node (lf 13892706439) (lf 3350935) (lf 114360215797796) (lf 13892706439)) (node (lf 1400875) (lf 13422362691) (lf 1400875) (lf 1400875)) (node (lf 12249124504285802504204) (lf 102266258800686) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 66527500754985) (lf 909835982755938374) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1237015) (lf 3162419) (lf 120958225186866) (lf 1237015)) (node (lf 1098981675520901284) (lf 83572547584016) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 102158438020456222141603906) (lf 138553498501216) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16040943791) (lf 9002677715489687502856) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 10000375941) (lf 2039929) (lf 97865930522636) (lf 10000375941)) (node (lf 6936696433977169445004) (lf 3228003) (lf 8560280153176907939914) (lf 6936696433977169445004)) (node (lf 16980091037) (lf 1116976278525280280) (lf 16980091037) (lf 16980091037)) (node (lf 68725718605853) (lf 8265123246295321624660) (lf 68725718605853) (lf 68725718605853))) (node (node (lf 5033271307) (lf 9445872513900345000124) (lf 9002902902068126203924) (lf 5033271307)) (node (lf 88859811120682653817520134) (lf 878301993096364056) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128107132035271) (lf 9298275991627431346204) (lf 128107132035271) (lf 128107132035271)) (node (lf 1990887) (lf 11006369828) (lf 1990887) (lf 1990887))) (node (node (lf 114908697043081) (lf 3326221) (lf 101166210285606) (lf 114908697043081)) (node (lf 96218744414351) (lf 16643981347) (lf 96218744414351) (lf 96218744414351)) (node (lf 8781650092566125265038) (lf 123157516910646) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1117020816129425576) (lf 14966980688) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 7896026202252887867526) (lf 3178813) (lf 127555697705016) (lf 7896026202252887867526)) (node (lf 135802102669479) (lf 113259361976336) (lf 135802102669479) (lf 135802102669479)) (node (lf 8929206034056095482002) (lf 8265123229802647207990) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8657969233) (lf 93467615510536) (lf 8657969233) (lf 8657969233)))) (node (node (node (lf 11208302727) (lf 136905641238713) (lf 8560181039900245147660) (lf 11208302727)) (node (lf 1319063) (lf 3441009) (lf 129757136912476) (lf 1319063)) (node (lf 1614019) (lf 7822176177757792567324) (lf 1614019) (lf 1614019)) (node (lf 139103053766869) (lf 1826879) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 42332338626571) (lf 2105583) (lf 882796797435887652) (lf 42332338626571)) (node (lf 57727112241189) (lf 107212853608476) (lf 57727112241189) (lf 57727112241189)) (node (lf 43435877294091) (lf 819747496258879528) (lf 43435877294091) (lf 43435877294091)) (node (lf 15906709733) (lf 14966669354) (lf 15906709733) (lf 15906709733))) (node (node (lf 10134659219) (lf 3375389) (lf 127554489745446) (lf 10134659219)) (node (lf 63225878470707) (lf 1008916278633300040) (lf 63225878470707) (lf 63225878470707)) (node (lf 62128917192781) (lf 119860189937736) (lf 62128917192781) (lf 62128917192781)) (node (lf 15906726059) (lf 15570108511) (lf 15906726059) (lf 15906726059))) (node (node (lf 101715094446217) (lf 3260747) (lf 8117504244514963456060) (lf 101715094446217)) (node (lf 12416639145) (lf 981863889644388368) (lf 12416639145) (lf 12416639145)) (node (lf 121510330671253) (lf 981894675969966152) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846315731) (lf 909834885995773960) (lf 16846315731) (lf 16846315731))))) (node (node (node (node (lf 155659) (lf 139104933028053) (lf 134149546344456) (lf 155659)) (node (lf 14698111123) (lf 3277139) (lf 14094467154) (lf 14698111123)) (node (lf 67624059232299) (lf 8264843990133075312664) (lf 67624059232299) (lf 67624059232299)) (node (lf 67626206978075) (lf 1008922871206674508) (lf 67626206978075) (lf 67626206978075))) (node (node (lf 79791760605869320014209030) (lf 16846250203) (lf 882798995385434132) (lf 79791760605869320014209030)) (node (lf 10805780625) (lf 3441021) (lf 10805780625) (lf 10805780625)) (node (lf 56630687948871) (lf 8264961085922410414108) (lf 56630687948871) (lf 56630687948871)) (node (lf 1827023) (lf 1004418175020449804) (lf 1827023) (lf 1827023))) (node (node (lf 5301739535) (lf 2105593) (lf 7305757420083579682852) (lf 5301739535)) (node (lf 101716168335497) (lf 1135014319756378152) (lf 101716168335497) (lf 101716168335497)) (node (lf 59928820162635) (lf 8265069178910537269288) (lf 59928820162635) (lf 59928820162635)) (node (lf 15638257831) (lf 122609506746448) (lf 15638257831) (lf 15638257831))) (node (node (lf 10268876947) (lf 3309863) (lf 13154795570) (lf 10268876947)) (node (lf 16443138197) (lf 1008923977362178134) (lf 16443138197) (lf 16443138197)) (node (lf 1008921229322158224) (lf 136353669906516) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 138554371817700) (lf 8707493781512778776584) (lf 138554371817700) (lf 138554371817700)))) (node (node (node (lf 7158066364012550996100) (lf 7986798647) (lf 6789140486433576091660) (lf 7158066364012550996100)) (node (lf 85837127663780156267462668) (lf 3277149) (lf 9002947965552190685254) (lf 85837127663780156267462668)) (node (lf 68723570860061) (lf 116558433779736) (lf 68723570860061) (lf 68723570860061)) (node (lf 9224371956933029609626) (lf 8265096221399022469198) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 110512261177481) (lf 139105067245805) (lf 891820488291565588) (lf 110512261177481)) (node (lf 1315106069458231330) (lf 89619861962768) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 8486466154191170060422) (lf 8265069172313467502620) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 843843) (lf 14966489108) (lf 843843) (lf 843843))) (node (node (lf 1140973577) (lf 3408135) (lf 9002947946860493013028) (lf 1140973577)) (node (lf 129205167055019) (lf 13826023502) (lf 129205167055019) (lf 129205167055019)) (node (lf 100949364644900102929432590) (lf 117659421818926) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129453998121) (lf 1004423676470984774) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 5838675991) (lf 3326259) (lf 103366441533496) (lf 5838675991)) (node (lf 1098981675520786580) (lf 8264843985735028801552) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 102158438020456222074355730) (lf 6863008546213539004462) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1076488969238724782) (lf 882795696045195272) (lf 1076488969238724782) (lf 1076488969238724782)))) (node (node (node (lf 13221666949) (lf 70926621122665) (lf 882808890453360652) (lf 13221666949)) (node (lf 8117414155484147122316) (lf 3178857) (lf 120960238452816) (lf 8117414155484147122316)) (node (lf 12685090977) (lf 8043735262827291246616) (lf 12685090977) (lf 12685090977)) (node (lf 68725987057741) (lf 8265123247394833252438) (lf 68725987057741) (lf 68725987057741))) (node (node (lf 9597722763) (lf 1056887) (lf 114359142055956) (lf 9597722763)) (node (lf 100616656707719) (lf 1008913529116033048) (lf 100616656707719) (lf 100616656707719)) (node (lf 114912455598217) (lf 109962437656616) (lf 114912455598217) (lf 114912455598217)) (node (lf 1925315) (lf 1044925280483532836) (lf 1925315) (lf 1925315))) (node (node (lf 7674566190327676371080) (lf 3522833) (lf 891820489499525158) (lf 7674566190327676371080)) (node (lf 130853629149326) (lf 16912769148) (lf 130853629149326) (lf 130853629149326)) (node (lf 53331750412365) (lf 109963645616186) (lf 53331750412365) (lf 53331750412365)) (node (lf 1117020815994978472) (lf 1062963868517261392) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 18143619751945) (lf 3162439) (lf 8707854095871248138296) (lf 18143619751945)) (node (lf 1107986675685277846) (lf 123154966773776) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 64327135158293) (lf 1135009369000869946) (lf 64327135158293) (lf 64327135158293)) (node (lf 7852679251) (lf 7453286321284087955464) (lf 7852679251) (lf 7852679251)))) (node (node (node (lf 11208417415) (lf 1153058410315284664) (lf 8560226075896518934540) (lf 11208417415)) (node (lf 1269903) (lf 3178869) (lf 8707908158857985982556) (lf 1269903)) (node (lf 125908377215173) (lf 9297915703657241051164) (lf 125908377215173) (lf 125908377215173)) (node (lf 123709890928797) (lf 738665112055087112) (lf 123709890928797) (lf 123709890928797))) (node (node (lf 9887580933094851559428) (lf 2056415) (lf 8707610890496253411364) (lf 9887580933094851559428)) (node (lf 31338833174537) (lf 13087604776) (lf 31338833174537) (lf 31338833174537)) (node (lf 58829979607051) (lf 819747498674798632) (lf 58829979607051) (lf 58829979607051)) (node (lf 16443613413) (lf 14966734898) (lf 16443613413) (lf 16443613413))) (node (node (lf 12013723795) (lf 3522845) (lf 97867943788586) (lf 12013723795)) (node (lf 12550856883) (lf 123156241842252) (lf 12550856883) (lf 12550856883)) (node (lf 53331750363153) (lf 138551887888456) (lf 53331750363153) (lf 53331750363153)) (node (lf 16846250155) (lf 16375513151) (lf 16846250155) (lf 16846250155))) (node (node (lf 828750302635278484) (lf 3391821) (lf 120958896275516) (lf 828750302635278484)) (node (lf 12416639129) (lf 8265069165716397735952) (lf 12416639129) (lf 12416639129)) (node (lf 990909030104334484) (lf 927851481917931592) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2007157) (lf 1044942874817134600) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 1204357) (lf 16712114389) (lf 6051198665889813790732) (lf 1204357)) (node (lf 8043618171440365453450) (lf 3391829) (lf 15570862184) (lf 8043618171440365453450)) (node (lf 94905178124558541550665754) (lf 6862945483724127797272) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584825608357357961242) (lf 1008923970718318668) (lf 104576584825608357357961242) (lf 104576584825608357357961242))) (node (node (lf 110510650499207) (lf 2072701) (lf 93468420816916) (lf 110510650499207)) (node (lf 15100813457) (lf 3359103) (lf 15100813457) (lf 15100813457)) (node (lf 98530627489893313900199942) (lf 7600959364060951412764) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 12987084341976450695200) (lf 738671709124853780) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 5301985295) (lf 3195139) (lf 936856485639094308) (lf 5301985295)) (node (lf 128105521160357) (lf 13087653934) (lf 128105521160357) (lf 128105521160357)) (node (lf 59928551710733) (lf 963862686750916648) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577781927) (lf 1605727) (lf 16577781927) (lf 16577781927))) (node (node (lf 10537345173) (lf 3260715) (lf 111062620389426) (lf 10537345173)) (node (lf 12416491669) (lf 1135026965952036954) (lf 12416491669) (lf 12416491669)) (node (lf 63227757764691) (lf 14362214486) (lf 63227757764691) (lf 63227757764691)) (node (lf 16913375460) (lf 6789068426640514777096) (lf 16913375460) (lf 16913375460)))) (node (node (node (lf 2483101701) (lf 16712130775) (lf 8560027917512914272268) (lf 2483101701)) (node (lf 121506572230797) (lf 3408225) (lf 134153707094086) (lf 121506572230797)) (node (lf 1548475) (lf 10201464856) (lf 1548475) (lf 1548475)) (node (lf 53332555817037) (lf 8265123242996786741326) (lf 53332555817037) (lf 53332555817037))) (node (node (lf 7379454313395251101828) (lf 141304224719069) (lf 13154549780) (lf 7379454313395251101828)) (node (lf 15369314469) (lf 89619862257680) (lf 15369314469) (lf 15369314469)) (node (lf 44535120453641) (lf 8265105201110486532124) (lf 44535120453641) (lf 44535120453641)) (node (lf 942115) (lf 765702102982148132) (lf 942115) (lf 942115))) (node (node (lf 5435957261) (lf 3211529) (lf 129753378816036) (lf 5435957261)) (node (lf 1053937981793255562) (lf 14362894422) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 131405666967751) (lf 138550143057966) (lf 131405666967751) (lf 131405666967751)) (node (lf 136904835915977) (lf 945866978798223434) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10268893319) (lf 3506487) (lf 1062957276547874872) (lf 10268893319)) (node (lf 65424767508531) (lf 8264898028930557345808) (lf 65424767508531) (lf 65424767508531)) (node (lf 133605361361107) (lf 8265123225404600696878) (lf 133605361361107) (lf 133605361361107)) (node (lf 70926084186217) (lf 90169080578056) (lf 70926084186217) (lf 70926084186217)))) (node (node (node (lf 2617319431) (lf 113643749955258445950943288) (lf 909834886264209420) (lf 2617319431)) (node (lf 270351) (lf 3309929) (lf 8707854109065387671632) (lf 270351)) (node (lf 17181409464) (lf 9298140881439586730008) (lf 17181409464) (lf 17181409464)) (node (lf 51132995575837) (lf 1135024762163953750) (lf 51132995575837) (lf 51132995575837))) (node (node (lf 11476787339) (lf 1007727) (lf 8560235087493820203028) (lf 11476787339)) (node (lf 8486322024707362447522) (lf 878294296783290396) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 936859236700815496) (lf 117659019165736) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 8929278100447367282850) (lf 828753597277077542) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 936836693155217544) (lf 3277077) (lf 1044942876830400550) (lf 936836693155217544)) (node (lf 7583686697) (lf 1008913530592428078) (lf 7583686697) (lf 7583686697)) (node (lf 62127843434569) (lf 123157785346106) (lf 62127843434569) (lf 62127843434569)) (node (lf 7315742795) (lf 990907373118521426) (lf 7315742795) (lf 7315742795))) (node (node (lf 10330428900450345598996) (lf 3293511) (lf 936856487249707068) (lf 10330428900450345598996)) (node (lf 31339772715033) (lf 8264925050528321617936) (lf 31339772715033) (lf 31339772715033)) (node (lf 1531287651155091476) (lf 9298140900131284402234) (lf 1531287651155091476) (lf 1531287651155091476)) (node (lf 8255332403) (lf 101164197019656) (lf 8255332403) (lf 8255332403)))) (node (node (node (lf 13745036271623) (lf 2056315) (lf 127552744914956) (lf 13745036271623)) (node (lf 1826959) (lf 3309941) (lf 1826959) (lf 1826959)) (node (lf 1026937276696404162) (lf 109961632350236) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 9298167940976811344028) (lf 945830694914506760) (lf 9298167940976811344028) (lf 9298167940976811344028))) (node (node (lf 9887797112474236461060) (lf 1153058960071049438) (lf 8707628904894762926116) (lf 9887797112474236461060)) (node (lf 2751766537) (lf 900812295390167080) (lf 2751766537) (lf 2751766537)) (node (lf 99740291233316286277107722) (lf 837761897184313384) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16443547813) (lf 14966784056) (lf 16443547813) (lf 16443547813))) (node (node (lf 14161436819) (lf 3490079) (lf 909834888277475370) (lf 14161436819)) (node (lf 16308986035) (lf 138551552344140) (lf 16308986035) (lf 16308986035)) (node (lf 101553310987325458780586000) (lf 14630469708) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 68727060930667) (lf 1099008066416705644) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1269787) (lf 3457359) (lf 8707854098070271393852) (lf 1269787)) (node (lf 1515673) (lf 963849492611383312) (lf 1515673) (lf 1515673)) (node (lf 1761367) (lf 981894677446475848) (lf 1761367) (lf 1761367)) (node (lf 112434676557187077582389332) (lf 8707754990291166740488) (lf 112434676557187077582389332) (lf 112434676557187077582389332))))) (node (node (node (node (lf 1204359) (lf 9298276040563618513108) (lf 882786900220477452) (lf 1204359)) (node (lf 33537319477261) (lf 3539287) (lf 1098999268511744092) (lf 33537319477261)) (node (lf 138001394393259) (lf 756688307798474776) (lf 138001394393259) (lf 138001394393259)) (node (lf 121510733439131) (lf 119854284357708) (lf 121510733439131) (lf 121510733439131))) (node (node (lf 84122371432581) (lf 68727329366109) (lf 7305712375291212873748) (lf 84122371432581)) (node (lf 352291) (lf 3473791) (lf 352291) (lf 352291)) (node (lf 118211393167559) (lf 927827290380402716) (lf 118211393167559) (lf 118211393167559)) (node (lf 1013431976714698912) (lf 828743701672427540) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 13892722831) (lf 3285391) (lf 1098986072224727076) (lf 13892722831)) (node (lf 1044936279962468516) (lf 13087719478) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 59929625468941) (lf 9298167911833444024360) (lf 59929625468941) (lf 59929625468941)) (node (lf 66528037642343) (lf 127556503011423) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14295441557) (lf 3211569) (lf 114361155321906) (lf 14295441557)) (node (lf 16443220133) (lf 136350381572208) (lf 16443220133) (lf 16443220133)) (node (lf 63227623530515) (lf 136354072559706) (lf 63227623530515) (lf 63227623530515)) (node (lf 7584210991) (lf 7453151213295266594824) (lf 7584210991) (lf 7584210991)))) (node (node (node (lf 9463472261) (lf 16577781975) (lf 7674593209172499939340) (lf 9463472261)) (node (lf 103914386137229) (lf 3514795) (lf 120959835799626) (lf 103914386137229)) (node (lf 16980091067) (lf 8264979098121896673304) (lf 16980091067) (lf 16980091067)) (node (lf 68725718605909) (lf 1117005965339525198) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 1138699) (lf 139104664395965) (lf 1098986071150985236) (lf 1138699)) (node (lf 30239724216359) (lf 878287699444989976) (lf 30239724216359) (lf 30239724216359)) (node (lf 1477237857751474184) (lf 9298140883638609985564) (lf 1477237857751474184) (lf 1477237857751474184)) (node (lf 1990885) (lf 909817291058266148) (lf 1990885) (lf 1990885))) (node (node (lf 79724190736521) (lf 3178765) (lf 9003056033251550101540) (lf 79724190736521)) (node (lf 3154468903) (lf 917539) (lf 3154468903) (lf 3154468903)) (node (lf 131405532684431) (lf 113261912113206) (lf 131405532684431) (lf 131405532684431)) (node (lf 136904835899561) (lf 1044946171204460618) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14429642899) (lf 3359035) (lf 8560226100085774745656) (lf 14429642899)) (node (lf 93696104730989123407855638) (lf 100065222246416) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8929206034056162730178) (lf 963870381587398710) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8657969261) (lf 91268592222216) (lf 8657969261) (lf 8657969261)))) (node (node (node (lf 4765048839) (lf 13872528070710125199416) (lf 1044942875085570060) (lf 4765048839)) (node (lf 188431) (lf 3260781) (lf 9003074071839315427408) (lf 188431)) (node (lf 1597507) (lf 9298275989428408090648) (lf 1597507) (lf 1597507)) (node (lf 105180088500219139439820828) (lf 1117015860944175200) (lf 105180088500219139439820828) (lf 105180088500219139439820828))) (node (node (lf 13624500363) (lf 974911) (lf 134150351650836) (lf 13624500363)) (node (lf 1384489) (lf 13087506460) (lf 1384489) (lf 1384489)) (node (lf 1044949476249731208) (lf 136350717116456) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7047258149) (lf 14966636582) (lf 7047258149) (lf 7047258149))) (node (node (lf 3422724115) (lf 3408153) (lf 108862791794726) (lf 3422724115)) (node (lf 167133283991592) (lf 1008906383028650038) (lf 167133283991592) (lf 167133283991592)) (node (lf 62127843434513) (lf 13422395464) (lf 62127843434513) (lf 62127843434513)) (node (lf 7181262891) (lf 1062972121699680338) (lf 7181262891) (lf 7181262891))) (node (node (lf 101715094462613) (lf 3457353) (lf 1098986073835339836) (lf 101715094462613)) (node (lf 1405154423445192728) (lf 8265042144118633463824) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 134704470319301) (lf 9298276008120105762874) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443662547) (lf 7674692286165279014920) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 40133852209157) (lf 8389615675) (lf 8707908114877520871436) (lf 40133852209157)) (node (lf 2214830097) (lf 3424633) (lf 2214830097) (lf 2214830097)) (node (lf 1026937276495052932) (lf 117658213859356) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1826911) (lf 1044909887320743944) (lf 1826911) (lf 1826911))) (node (node (lf 702640716170477700) (lf 8658067553) (lf 97867541135396) (lf 702640716170477700)) (node (lf 57727112224777) (lf 963877533915988008) (lf 57727112224777) (lf 57727112224777)) (node (lf 129206509461643) (lf 900812291967615016) (lf 129206509461643) (lf 129206509461643)) (node (lf 7449944167) (lf 12617244732) (lf 7449944167) (lf 7449944167))) (node (node (lf 46730922074131) (lf 3227941) (lf 114360618450986) (lf 46730922074131)) (node (lf 12416606373) (lf 1008919579315667022) (lf 12416606373) (lf 12416606373)) (node (lf 123709085573321) (lf 16912449612) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129722662989) (lf 6936606350433440595976) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 6107144219) (lf 3211601) (lf 936859786321461322) (lf 6107144219)) (node (lf 16711622809) (lf 1008885488885170192) (lf 16711622809) (lf 16711622809)) (node (lf 135804116066455) (lf 963883575726948428) (lf 135804116066455) (lf 135804116066455)) (node (lf 13724936101522781798484) (lf 114358336749576) (lf 13724936101522781798484) (lf 13724936101522781798484)))))))
set_option maxRecDepth 524288 in
private def p37205 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xacc4bd8915134e1b0c3608045005e056436186bd0672101c1b68375231108e64c986c30d824bec8e5930b221246cc022802f02b21bc48e4829b0db21af477b816b23121f4498882af12f625f448a8919134e267c1b68407262a45cc19d8987228e0d1c98b92bf209a051411c80fe930f1af497d91cb13264c2c88486c30d8246cc022802f02d646240ac829b0fa21b6437891c926220abc4bd8915134e0db4203931522e60cec19e816d23864c244c385c90e060b1402f9312a62f0cf40228ef7068e4afc3dd81e306c204ac09b80b5099e46f298ad30b22120a6c97d91cb13261b0c36091b3008a00bc0b591890fa2056436c86f123924c44157897b122a05b48e193091486172423287590d721c04989d1b9098a11e2157c29b055d4c46985930f85f244224f0c29b13c14c26232897b1302245448f8a0914ea16b43ff92fd0c16225c44f91af238a179c121867aa6031d643c250378f7635ea4c9d30b26024bfc8e49037235e1b0c35e8ef7221200ec826899322e64c2419c4993a6024424033914705ce4bfc8e4829d00d246e43808053067e264c95552ff8de246ca81bc05300ce451c03491b90e02007c98092ff22e640dc986d30b221140de3ac8003053a4bec8e586d90d861afc17382af12f624544c38991134e0b1c19590370762101c1bd9188a5ff019c8a3829d0db24c2c88482e725fe0aba985c6f923654c06033914726024c0c8d9530980ca018c009823b083a09e2983c14702014c1653d8a5c847708ec0a280fca6070a7436c86f922120b9c1595301a3664c0437c9108a603014c03491b912f624544c38067228e0a7438082e7058a4bfc19f9172a5ff1af4361806923721c04033914712f624544c38053053a0b9c162833d066d4bf645087fea5f71bd48d952f985f24a0a97bc5290a6246e4380805909314b8697085d10b9e471430d91c2a5c3283c53a92e10ffe227c8e252f5923e29d43ff52f3908607141e752f1826603c215ac29b05694bb630d85c4a5bf14c425652d78df244244f0c03b05690ac637891c90dd6471c36c86bb017e118c02a91bd0f720ac43c292a309e90ac6014801d0a5214ac25691b880ab1bc48e486f9221202fc014801500aa42a4158904d0a2e11e437891c90eae118c37a91cb0db2179c2f091c52386227c30692c3254613da158c6f92212015485486f123921d5c231829b0dd6471c36c80bf0052005477b80d125da3f5c23c803705fe179c2f082b1238a470c4bd85130c1a24544f084f680ab1bc48e4875708c61bd48e586eb238e1b6405f80150536119c7798ef5007a4b5c82680d322e611e42e492e712f625fc4c089151236247c489899114ba255c53a832b25e2144c8e285d925be470c0fe87cf02c21ffc4508054a5e31d5c977c7bb0f094b5e37891c90eae02fc00a846725ae11e2976c01d002a033c0a380b525d7078c0ee827892531b4435f847e80ab06240c3801104fa06ac116896712d224b4494897112be098c02a81d8a5d3173c0b08188a5cf1b9415a52e59086071430252e38502098c34b8971153228d2970c60b0c36470c23287cf02c216b296fc29b0b9217648e18161056a4b760c492db93024b665328956944700ec14d85c91de63bd4112821d043647142f285d92396470c23287cf02c20ad44bd8981122a247c48989911412255c53a8011065216b40c387ff0356044c43e861904c6288c5468972a5af1b8c01d829b08c6145c96b91cb056a25ec4bf891512362784521894114ba13d427b80f501e21e243c285290c8e04ac2af91c5237a17642c584cd0982470c8e391b90f9e1c0435c52d788c6177c2f291c3238a1834112851509ee03d44f08a85127d4b56430886511ed4b4e025847aa5a306bc41392cf83b24b3642e92cb92c628fc54152c984d2099c1a888f107a14b1e22581ad10520f0442e92c593622a6453e40bd910e18b205dc0bd002602ea960c6890d491e2e23592c08f0f1e2c3538786a5871d5c2898788a5831dc406f8506a57f05a40b38278a5634ac44c352bd8f5a151295dcc2d1846233634787ad0a91232e46588e311994ae6038802e83d706e41f481eaa56f1a3c2a249d79466275a95aca8513c14ace48a89cea06f001c0029036a5632a1452749f194d627c24f4c46713d14abe5428990a55b27444f152ab800e000c3ac8328a55306ec13c49bd924e26f28bbc7590eae45da953c91f141d4a963808498a53f246452852978dd64a7a81bc4090fa20db24d5c91f1355274648c89d0a06700dc0198031252e40c4819929f206d4a8e4f08a8514b5264e4c982c493132a1c4c452a18dda1be43799220a53f119c266847aa23f1ba4375911e93d31bd42f5847e9247248c4f4499393122a1c4c9529d9202216294bd29720621bac81b529b950a261a94cc9a9132b29ec4ca52978dda1be482f529594762536535894c8f2f06fc0e1802e8f271e5c35e8792a52707040de802e836f06dc0da802ea523221c105862ca51f01cc16d528d8516116a945c9bf15322a22944c095014200ba943c7c50f824742942c2a500461b2416e528385360ac2940c8e30412109a93dd27b24ee49f493fcde90ae62f6a93ec56d0aae380a93dd27b1c4a2fac2b78deaa4f749e45f0cdfb0ad22f8293cc5610aca15345f752778ac6159c2a88deca4eb23a4939c06b00de09e2938c04b08fd) (ReplayFast.packedGroup 6 0x4eb60dc83caa7571a04481869710aa4ea651c8a7f950229fa9d3c6810502193434b4fe39fc64e9c11382291ef14e9e7d182231f154e9638787469fc73e647bf82251fc54e8e0339357808202ca8a6c6f926ad170e3f585c2894b1a3441f84a50c0d170e0bb85c2a11711ac3b886d6a083422c820822322994e86364802305b54e7e021806701654e763ac80c50d720ca4526899b9396266a9cdc05108fd4e660b685c4a72f4e349c85395803e02ca9c9c37b005e0cb41088428a723019c16d538f8d161a342df538d8e2e1c4c47b436b85420daa9c5c46d02da170a9c4c889084d4e1e3ac829f05614e164858458a70711b42e153818de6041a9bfc70100b21cd4046937d94ae24ee519893aa6f70a9438782d6a6f30a442218458a6ef082412653758ee2037c19c53738ce216429b8c28b08a94dbe1a6936d8f561e9c36b536b853e03141955369a42e12e48fd5367922211729b2d05d20c2144c82b4f7d826e04e47be536391d6238c439536191fa22a29afc1bb0c094d7628a921ca6b70a7c066832aa6b3099413681f2941f058401e85cf25ce4b6c0c3495994662562159c6e50536283c5048a65150a260453782b307ba1ff24adc9cb12b54d5e0288106912b1b143638894a51f1c649475355a4ce145c90a927120e94d4e488829908b14d46488829908b54d3e08e8152a69b11149a5c90b08b54d2634089050ae61a629a3c29508b54d1637080370569264e3708992a6871b8c3ac829f018a27841949341a55e25ea99fc885120e23da434c4690d1e1a3425846a592221a92431c86310d223da4d3c0cd065124b654289a682af35e43c08da682a3055c13481508d4b1a2414c86a49257047c0a741f58d02286450d892d125628d44fa869904ae14ba0f8c1f104ce07d299ec1770b8d0efe22583bea6771bb4083533988d201b409484b0a66f1bb499ac049020d4cce06a8504a663082c1038504a65f1a343cb802f040a09e2996c5730ab62f8a995ca3726532a344b45327837607ca442c88511061b5a992cc79264718ec6bb5321852a04740aa42bb8ed21eba083c2a30575040e0818015020d4c7e15282d8a63b0354283528f854a4a3a98dc90f07e2117298ad20d262a47fa98cc6e910ce1d1a98bc1ff0c314c5628b9058a57b1a3c09492bca6270354284454588d20d442a2807309614c4644585b70c594c36906851f20b14c2e37393098eca1e4251eca3f14794c0e02392bf005d4bfe0dc829107de07ca97dc8810406105a976c6890cde1a8296fc68b112623da96bc04f08f5094608e82950299093e127826504a10ac635c82b10f112dce36f82b294bb1c1c02f849a94a30a3c0f949cf841a00ba49bd283124f022c48fc97d12372a1c49b405580aa471c37591b292331eec3c14915843219ea392c29712221614960405580aa3f5c985910905fe247c36c91b30de24724941897f123629744bd8915148624648dd875705361c7497d887123960c943dd8cdf0f061fd43f88cd5261211bc3928cce90eb086430588970cf521c643a88e510e1247e01b930c9233247c36086bd1232118423291b32372470c37891c90a12141c30d8531238a46f428c87b916e5246648f80551fae1b6436086bd23661be4378910923920bfc28392df209a012c941897b130a24544938a13139e246496b91bc92331ee402a8fd709761b0435e891f0a0e14a4284860b25f6472c36c86c312fa24644ff8a510e661ab438087032372451c039802f02b24bb428c91c50c36470c2d685cf21524bde1208104a5db15e4970c12b02014b7e29482ff250625ec4be89151232273c4ff92d7237a255e25d851d12ad4b5e97b8531097246e2951d30512fd462650c8a9912b9255e09a87b90af1247e8d980551fae0354826803301be45cc14f80bf004a007497d91cb0db21b0435d86f90de244248e482ff0eb24a0c4bd897f122a246c521894114ba08e48de86b5238a247c8e184650f9e1ae438091b909824b7a48fc6c10d7e176497646b5913e147c3c442398066147409a80f080ab46cc37c86f12212472448f823923661bc48e492fb2396255c3e791c30d6a1acc05f80250db21b0435f805508de133c2e291bd0c16143c3dc84f725461e124abc95725fe4722511c8c10f25255e4ab930c932722843c449878d821aec26484ac92af1dd411c92fb0e3a1b6414d82ab0df6247c231875700aa133c26291bd2372143c3dc87010f0a1ae4158ca5b150a290a02ac7570562015428791bc923f08e48dd80d5209a00ec06f91730eb21c743ba92fb05561bec14d80bf002a1b6436092d712fe260448d891f14ba255c3dd87850a3a147c8de91c5099e11e42e485d90bce470c85481611446062211cd2fb23961b6436186c10d7a264c9859109053646cc3788045239200bc11c90a9007a46244c391470e064c0c4bd8981122a247c52192e12613118c3ab86b8930f4bec8e589930d861b04985910923660114017918905f2261a970d2e1237546263e787d1238605dc8c44991913e17443ff4987a616442411c90a9007a4bec8e5899305361b64159897b122a290c4c88981123e1b0c36091b3008a00bc37891c90d763bdc4c391730eb24c248dd8463019a1ae41948701067a46e416e84c5095e11e42da92e4a6131b6436086bd25c34b84284498793264c2c88491b3047242a401e829b0db2)) (q (ReplayFast.packedGroup 6 0x11daa1bc28d258150d62a586a4a867082c31754318f3a14b2a17c719095d50b64e58a92a8430a04a10542b830608aaa14c8f10c0d509e20c8327069d50961408698a84704741a746718ce2502aa10d349283f4cac116541d837207baa0dc10f0a59506601f941781aa0412a0ac22d26561a62a09c79d090614baa08c2970d41503e2c2940d852e4b02a05c28d0d41289e24184bc929f253c51354098f5a0d3aa03c70f272150163758476a807286c2fc540194ea29329ffc27303e54ff645593fb94ea28da4cdc99b12ed4fe60c881eea7ef06bc0eb53f5925e28d29f2c28b08b94f8e031806504f14f1e4908974a7771b9c3a3539d852211729cbc26314954e4e00e80b2a6ff127c303535d91fe4c5e32993f0a61b106497cc9c514814b9e0718150a5c722a437088aa92d30a044b452c785524e4a952c29f27392dce34092e295470a949f24aa1854a4f8a16cc2a505b12a7e25c937e953b0a949cb4a9ba78a486a34bc9030d2d2646370899095331b9497e46b58dc21ad2546c3db258d2a2e9869208950f1a249e34a858d164eea540c51726b911fe235847e941f0a6c50749a78ebe269a53dc683262d29ae23092a4947f00f49734a338dca0ad2512c29b16e508ee01f823a939b1b7c97c42ad85360ab2195c29f06550ca614f832889f3118c27c46998d021a6224ac4610929126e230849a8783112c1e042c7853a0b1a161c29d05850b1614e82c489eb118c27a43bd88960ef21ddc44b07751056224841486db0a841b6436985420da22d5c4650b55125e23084968933118424c449d88c212722d3c4650b4d16be23285ae8b5311942d446198d061862296c6870a5925c64e68970938b27344e249b9939a26e24b2c9cd12c9253e4e6894e84c728fc131496d947e25b24fcca3f13f1272e51f8a2492c728fc4b14011939600424d2c9cb134926164e58984928f272c4a3493d939624f24d7c9cb135d24865198920940b28cc502494594662512508ca3314212496535892494d329ac53449f794d627da4efca6b13bd24c6540893094372a0450d49dd9502277253aca8d1515285e5468a1693df2a344f749c1951a2702523ca99148d24be54c892e94432a645104a19953228624f9ca9913e526fe54c89be93632a644d84a6594ca29d2517ca65145d272653289c8937729944dd4a2d94f628b2500ca7b1401279653d89e4934329ec4d0494194f625024ffca8713fd267e543899e92f32a144bc4913950a244a504ca851411238654f88e0952f2a8c4704a4d95362382525caa111c1292654e88e0948f2a5c47046b994921ae2522ca470d71290e52286b892f3290c35c4977949a1ae24baca4b0d71098e4bb826292e325e4131493392ea098a497c97104c501864978060926324c4030492592660182008c925002124864908010923b24740084917922e0042489c91300214fce02785e727d9104e2248412882f112420b44198892106230bc6830c2d17e634285f88bf71a142fd452f8d0e14ba93ec56324f913ce23184f289ef118c27b44f188c613c22d6c4650b594fc634086968d271a0434946958d021a529ebc46727ad02f634580bca7830c2c9e053bf861a4efa9d8c46727614e7e185939ea6cf0a649b35391854a4e42938c46724e14e6e233939aa6bf1a349af508b854e422a9ccc46d27314de61fb9378a6930a1c9a4535b8ebe4d6a9a7c295269d4cc62359330a66711ac999533d8fd64cf2989c46b2625278637189e0a5db0a34976498780d2261a97dc44925f54c76235931c94bb118452e4929809624a296bc46725ad4b4e23392d2a6231a2c98852918cd64a4288fc6ed223d1526347854886670a9c1994337854e0cda19ac2a706694fbe235927088fb119c23e447b88ce11ea314c68b0c5111e62338478a7db119c23f447788ce11da285c46b0a15141623585048a0711ac28145438d1e150a2a0c68f0a81151e34785468b7f11b42df42db854a0b6a16bc2a505ad0b7615282dc86730a9c19c45c788da171a2e0c46d0b810b5615282d4895f11a425746098d1a1822303c68d0c0d1816346860486f70aa41bd433b854e0cea258c469096112b623484ac895311a425444ab88d212aa283c46b0a0d142623585088b8b11b42e246018d1a1802301c68d0c051a8634486a08c631a2c318462d8d1618b2315c68b0c5518be345862e8d3f1a2434f469d8d121a72351c6890d454f4e23493d2a7431bcc99a538f88da4e3a9bac2a726e91b5636a93a0a69b0a2c9a652e58d1a4b929f5c04b252d27a602789e892d31a0434b8a37151a25a422481fd25c608b408480e302994fa60eb93e7947225865408960a7cb0b5416d8713069d4f8e94782db0e1e136a9f0c34b024a0474059497392e6098a16cc6bb0dda4f5416c53df82da4afc9af9338936b2a044da53dd851e05529edc29108b54f664ac8a76a7af1bc423f40bd842602f29eac06700e6136a9e9c0730e3212c29e8c125024200ba9e7c01b0d82041a9e6c6c900464c7a9e5c839279306e41e753c78cda1a82996c56726594f1690785cf216d170e23685c2a78706ec25253c18546010c9c886bb020d4efe151870f2676004c16d53bd83fa08aa908c5cf24214eee109811904f14ee6481864d274e4ede14093b5948208ac4b7c9cd12dd4ece44484248d371a0434d53b1808a11f29d7c70f0e95) (q (ReplayFast.packedGroup 6 0x389c08e88e706a2244447488f9052a547c03a854b03b611049b883d507ee0f949c886c5049a18cc339820b048e09e40bd81a703a630e43c98c2b1876304c61b872d0f0249a20e9c2850d324f9c0e9424d849a4ddc622c2070671076e9a782511b7e1daca8d890f1c4e244447488f9052a0474a8f80750a9619f462f93750ee2037c21b850908aa08541ea83f704f2069c6228d0d1c22311c0ed8caa988b37546228d0d98ba485262fd34f04a236fc3b58911121e546c62f8d0c9b7f133ca514c5faa361dac488867d0f264d3c128890f1c4e0474473835100ce23a447180750a960a5462f83d508a20fdc1f28dbf27821b549c8928f22761aec3638549034e207c2c38279075a028c0b992c698bf546c3b589110cfa4d3c128890f1c4e0474473835111d2239447c82952a3e0c9c2a58455085a10dc62f80ad0b0e15249478e2ba79206e41c381ee98bf36fc62f4e2789a61d326dfd2bf00820692686c67d19e71e4c659d16b1af9317e3c98c5f188a0a1434d8a35137e31b41ee90a9209a47141128c7898db3434679947318c9317e9b28a81247e317632786510c9232ca3b5c295023a0944a8f8075269e152ca8d845b08ba10b4220843707aa0e541c9839107ee0f941fc93750ed60d4436a806727224a3c35d86c50e1e1c5c19c801501721614267878f1c4e19f462f8e2b2276069c542860718ba31b46df864f1c9936fe62281ad035e36fa715d16b1c5638446238cab120a076a8b5cda9190a19447268daca277375462293651502304c61b872d248e30bc3268c06988b45ac6224e278bea17cc33c861d0d164e3262fc67d26aa44ec713476ba6ea0a9c03a854b023a23c447a87ad06921dac3d59463002a0074012802901b602e413c8585099e132426981a7038e1e4c37d86010dae16cc2dd867d18be492489d93559902369c32d8e4d1b4544ee712913b1a0d49263c98c5d18da375460386531c9a45ae60c913b8e5a485a726d3650f02392e54092489bab240c662c28528cd31b664389031b22076c3268c4926aa48fa62ec90318da317466281db1c9531b66608c6d1905330643f887d1ba531b61409479146e29d4329890311521fd46c64c5f8f2633046d4867d120a31b46638c5f03b63932636d4f11baa397ca1e916b24de44ec14082e718d9397e3c08d7c998338ec72f8e631cb63304a168e26aa3f0d3c1a588e70f561174a8ec3f507ca4e42a8dc443269554661f28aa32a2f004c00e8104aa2b082421e8246aa270a34337869eaa23082413c548d841210a2601c08329192fce5f98e5f1806157471f4bf397e615cc2af8e3a97e730042ad8bf2aa1f1eb40948546aa1b54346d453f983664fe2a84c0d32a1154366d2857317a5542e0578154aa131d9c19b54c383fa220431d84190e9f530c116474d8e9a1aec3a75507895e1522168c12505a20d420cec191033a00baa82c03f01f9540e2d88604a7eb1a040d793f50d35534e3d694d2aa03244435054ff8ede0ce2a7ec2810ace51e2a7dc87d115553e60ec94f792c626daa7ad4c3045553ce3c09446a9e353bc660865b1c4d53be329864f195553b602080b4a9d74f8c05a54e98a5a539e4fb8a3aa9cb192c14294dea9c7071430354e186b6337aa6fd3f127f622a2a6ec9b9152d50f647f943ca9b74f441a854d988da11ac31554d78f32509aa6ac5b1038d534e0948350a7f320c41df40a5a57a4dd4a044099813207cc0f8819d036d026604c80a5036e4fe4017546ba8d627d2a68c97113f5533e0d98831272d53361078278a997238c47394c98c5e531e13792b69bab21fc43e8dd4a98b0fb422e88e511ce52e254aca950459530e4b689c2a88f07f443f94470459530604081daa97f06ec9bf54bd889226fc4978417034e0d941e754bb84de18baa5cc2c906a252de13983d0a96b16c4972540982525022a59c921133152c603a82bd295f1c7419154ad80964f5aa55c04127c600baa54d3e30165529e9fd93f0a94b09bc0aa54a3808a11e20edc2810306076c9d354a1a65208b2a4fc16f005d527614b89092581526e50d8a38a93309a422d549794324cbe51a869a8ce3242433841ab81f64cba0d4c1ab03520dac4d5891ca92b0c9ca47c1fd291d524e1028207005d52460dd8606a91f10bca38548d835a07629a5c2952695522e34d81dba7ce076aa44c94714c5521e41d88f68fcb1f9447b5485a53e25f2a41c8e706a15206489947f92f60ad2a3ec9dd097951ee2179450a8f3194c47f8698a8ef242c9ed547591da10a2a39c1fd28e321fc20c546f8ece0cd2954c68d255106564ef8a3a831b06540c6802ea8db27e4525546b943617eaa34c91128b1509e084825d284d519e34d93e703b14ff648293fd269151960258478a8c70d2c1a887a70671518644084e30c31517e94983d0a8bb045c297545b912618c2a2cc29108021172a2bc6310c5e16c433e5455890620c4a29c1b30bf5514643f81fd0892194c47f82810d0228d451b89bf265229d420c8417045608b445588a925c603143ac87d102be03b43c28a5b255e24b44bc832906d620bc3d08a46a89f02aca26c28f0299506e3ce941aa8970cbc1a65449808e03faa16c78111fa196c0ff887d09c622aca168618a88f22ac54ac96f1529511608f8154a887220420c544189421b5aa1fc067263d50f69fe8698a8771c3c98f54398de2) (ReplayFast.packedGroup 6 0x5282621c0d3054e4c0a61fc2850a96034c19c86cd085a30f400b804906f60c941d5871d0fde30fca778699146e29d4454887f1ab530fe1428a8d0d3628e451b8a7f14ea215446a88a90ca6193c6464c3d81a604124b6c09903ea4c840e9829507ea115421b8441085a546c2a580d3064e041402381f1181102660e980d307ea0a5422e890f08aa110408e88e706a20b3421b83390d7a07d49908dd30ece1b3c36682cb057a4dd421688e911c6239447c9367298a0a9c071951b1b4a359c6ea8017008e0124025837b0b0e0c941d5871d098e1fbc40f809902ae310c31886290c0207dc319896d18b6316461f8c3d18a23134456844910fe20a4342879d280125b66e088ad151e2a4c53f896d1b92323c13e822c9b9320a41ed88569887176c90e8c4318b637065468dc89887310c5468c8f0cb63702621cc0f0cb6310a0abc1571b45375619c86cf054e00bc0ba8dd49acf0a541fa845d08aa4d9c2208437085a23e4193951b1acd374e2c081050e8a01241924d679aae369c6d18c811b362204a398647137e2a240ab88aa83eb074c069829507ea115421b83390d9e047422e88e706a20b2c15e8441085a243c47488e311f24d9ca628327054e038ca8d8075007e02ac057928902ea375472681f51ace31dc6038c73190615b43b54d679ace4734604876b1a8907d66ad8c8503ea367a6b3c281239a37e432993f1146a26fca398d670ada374a6fccdf90ada39728e6c28103fe18ec8b5d41f27e107d614094c283a7546c08e8295269e0944a8f81d307ea531422e936708aa23e447288e711d2243c2168441086e07d23b5c3db049907d608e944f064e152c0fa8da5187236b46ad8c85050a51e443f81fd261907d608e8351057a4dd4057944f064e01d42a581f50672036c13c81a71c9a1dac604cc27180e30ec0fe828128f221fc986476b850a331434d83db146a34e46398d4d137e51ca0fac11d06a20c4c16682bd015e0284a278095054e01d42a5833d0d9e0cc4944817503ea152425787970c0907d625686011c9a1dac95d8c291862301c6128c3718761e7424194550ca607d23b5c2850d3628e44da876b18121cac6a4913b87b606b441483c0981330241ed8d3a8ed72a349198d3b1a7e120c6a141d3852a0474128951f269e546c3b588e511ce23a4487891106a2074c89d8455086e36949ba8e2700ce0a9c8e783390d8a1b3c16d91cd04da0f3c1b8802f013e45aa8e6c279239a0714a838586a39f019c00a80db04f2473405c858703724a3c2a451cd9b4a389c056916b8f2630d46d18cdb07ba055c39691d0a277074c9a782510ed60474473835100ce2444a8d83f707ca317c9c886bb0d8a1e346d18157243140de153832d293e109a540d3651502480272bc731151939366d28d69186a368c6a3872b1519392e3fa93aa9c23089c11490269bab4dd4153863101b6083c19c86cf005d359e6b38c771a9e21f40ff84189b43112443f879d148d33de0e28608982318e46084cf1850a076265fc82710b131262419232988b06b40d78d42981335b46148d3b049b06b46ea41db8d8a0ce20bac17502e209e20e9c251023a1dac47383511222243c47488e311ca23e414a951f269e546c0e981db088210dc2289375049a02b40cf85870a925074947424da6ea10b4713811d06a2019c193854b049a317c6228c490c6630244e18a3d0d2530262a58cbf185633c41298281181251c46084cf1987630dc3c0943d10fe309a65fc54b1c4e317c6228075050a1a6451c8961296a0a1465f8c6b19e2399472b83dd19e706bc6ea4cf19ab221fc20c825b03fa07641ee8cc298d733dc691947318d532fe3c98cbf18da48643c08ce0997f1e4c65f872d1afa330418191c899831e046d64cbf8f26471c83b924124d20f7428b8d7c98930a9c314862f08da16e413680db005e0f3c02083890be9311633c8c4519e63124655d3250c9e194431b8cbe98930a143c98699146a26fc6248c6d07ba473c81b91cc98933124725936498bf133c02280b8989331246d08d5d190e07fca214c498f0233046ac8c8303fa1062622c793189230ac6228c4798761e0461b4c45a4de473c1818c12849b4dd43c9806700ea152c9c8928f0d8a152419c8cab0b0e036c33c84cf04f2069c679824d1892311a126cdd507ba0f6c6778cf119ce33ac31c8e4c83b7074c128811d0ed6239c1a880671222243c47488e311ca0a54a8f934f2a3611541fb83e527224a3c362824d1a1a317c0ed8e111889317e33c8c5e9a1b32ac10a8279084e05bc0e38cb38b621802655d3750672009406d8a8529aa18c262fc11d06a24e4436386c5251e1b541ea879300ce01d42a58cab26ea0ce42a480db0b0e09e426781a71baa32ca126c11d06a24e443628c5f0c660934624cc490c9e194c6054c49989219446084cab854e0474196913b04f2109c0b7838107064b1c02285f498bf04741a893910d8e1b1494786d500ce0a9c62f832d1c2244ec13c842702de0e0c96380451a1a32ac0bd85f4a277083410a802f0a12028c2a485869c2308240ed4d0d8cf2085413c842702de0e041c192c7038e01142d885f2995732ac05c8041008a42e2655c4cf014642e40c9802e98bf4dd419c8549004a036c2c38279099e071c30085b103b619e4623c793185630ec7268c3683b7068412341d38ed6546c9a78251121e)))) (q (q (ReplayFast.packedGroup 6 0x74c0698c590132546c0ed8c5b12db4d449b38441086e0f9461f41db83ea076c1f293671869076e5288295077604740e980d318b202644b681db06721d9c60441db83ea0a5408e81d301a6316404c843726a2116c60780fb0412076a4b6c1f5052a04740e980d318b2026410c896d067210dc9a88c3492db034c4b64a5191fa07d414a811d03a6034c62c834901320c9c1dd8c21183a4d449b3842d088210dc1f28c0526ea305c9478c150a92112443f94731052306c15cc9c10d0e318a0fac295077602640fa8a5107ee0ae46094413930a25da15cc29514a20fdc1dd81f52a360ae42098c8b187525ae1b287ef0759104e52883f7052a0eec0fa8c36857329441fb8295077607d461b841304320a5408e81d301a6316404c8a5107ca4a3c1fb83bb03ea546c4b5879305721cb461c496b8e1e25aa15cc21901a631bc0a38c6d020a0ae499a4c6fa4b6543c2ad8c2c9813034c19c8c390d8a1af43969391266a4e94636441394a20f941fb8295077607d408e81d301a6316404c951b1812104c22d8441180d104e2288c3b052a301c47488e301a6047407d879303b6104c104833918721af499a93a518de30dc645c781185531be636872d186d31b680982f72279302652883f7052a0eec0fa8099182529460e982a701a6026414a811d18b211744728455086e0ce436286cf0e9e4c842a583bb088210b447481f5064e546c60481eb00de2942635c8db0791310e329820483d7310c0f582da915b4fec4564c638f3a29323a7c03f00ce323c9c84525886e4dd42208295023a074c0698c59069202642a48105251e011c0f543bb87f20dd6487845c840b10bca2341f598da31ac3a7820503ea23fc1428295023a074c0698c5906920af404c80e31b5232143298375086e116c22a88e307ca4a3c6a581ad1afa194ca7e8567147228dc4da89ef0a4a13842a483bb1b0e0d942718427042a367a1bacc6306e931b6635820503ea0a5408e81d301a6316404c951b01f611049b8879308b60f9447188e903b6104c104823706721af49d28d7d0c9e49bc808830519bd31ae10281f51cbe36a2631cd5b085e32123a7c20503ea0a1414a811d03a6034c62c8099064e038c1ea845d08aa243c2168441086e0ce435e8767266a4e9466f88db1cbe330c6ed865328e607f43a748db86060bd489e43759ab6511c642420583ea23fc1428295023a074c0698c590692026419382a72a36211c102837508ba1154472842d086e0ce436286bd0d9e1d9c99a93a512d60b44647803f00964c842a5869b146a28dc51d89bf14ea29a446d83dd18da31ac3278781287a22b446b88510f91236e47f869b146a26fc1e48c6d18d61e048db43c987920c1417b910a87933f6417c8fac86eb08140fa88ff050a0a5408e81d301a6316415e8099064e038c1ea83e511b60f2421b837491b70a140d6913b136e28f44b1869b03b2152c03a9320879323fc1e48ce519ce318c677864f085e53ca1e4c8db18de0f24648842f1b750f2639683c898df36e42178c8c879323fc32785670f024fc451c8a3b14fe29a41e4885c91b7236c3968c6f191a322c32785670f0221fca1e4c6f91fe194c9f88a39146a28dc53f89bf14ea2174a3988d51b721e0445548db91fe32446dd865328e61b5697c93f086eb0a5422d88e911c6239408e81d301a6316404c83e5251e0f5410281f511fe0a1415e951b0daa004c01f82db26421b14387854b0d3628e44da913b1a920a1447f869b147629a451c8a7f0d22332c0e4872d06ea19f468686788dab074c069820502090dd642f885d06ea0f2646d87c886eb228444f91f4840b07d447f8285052a04740e980d318b20d2415e809901f611049b8845b07aa0f9447188e9251e104c990854b0d3628e451a89b514fe288489d8d4903b607dc102820b041208cc9ba83390a921af4366933506f60eb43f7885f0e5a33ac6728ce719d218e4a3041db8daa23a4471927504f20b6c81b81da83eb0a5408e81d301a6316415e80992a360f241ba80fb08824dc422d83e507f2238c474841303e926e634d913b12d326e452044138daa0a9c0339391005e1b141028339206e09e20fac1f526410f26a8d829511f22414481845d07f239921bac285052a04740e980d318b20d2415e8099064e0a9c071951b06ea4c6c1f282d108ba115447288e311d210b421b937506721af436793351886323c01f93210a960f241e792f30756069c13687ef0d3628e453f8413198e31bc4b486330c5e32aa637cc6f192632ea663ccf91ba2324e1ee8cbe8827331c7168ddf0ca225a21e4c42d050a0d941e4827903ee1a6c51a8a37137e4ca42098dcf192a19441164c8fa52600bc1b883ce98b30d44473845b18a310dca3143758132074c06982a7023a0a54628845b11c6239c1a886d518b24c8401f8067272200bc3628339041a0dd42134c59852a314422d890f2a3607d62a581f498a302640e980d3023a10dca318c3f867225b6362896b85b6004c08241f59b5a0a1434d8a39136a44ec6a6409983a6034c071951b023a0a541fa94c508ba115447c88e711d2243c2168441086e0d4419c82bd059a0b2c35e86cf03ea4c842a58dd3013225b41428c43187e30f402483250e3a31446638e651bbe39047168cc103fa1e74328822d0f9229a44b54c51850a2a3434d8dbd1926370c51b81fd0ca2) (ReplayFast.packedGroup 6 0x61c10d81cb22464a9c87f89ad05420dac1b6833b0e4e1cc435c877b1bc50cee203898f08321c0c02b82c50d720cf43ac833b21e910664d183c11366270420c8759018a1ae448e871f00ee0d8a887d2fd044629dc4ac92e8a20b16ac2fb84af224101ee35d86d900f61f3c0b0957914de29dc50489590b564ba40c385f70446358c0e884af097244141be910eaaf31aec36c807b0f9e1af43fe88512aee284c4ad92e9044644441be8054aaef1f3c0b091238b5616b42fb860b095e142489b9123224255d628b84b91bc501ee0b0846505360bfc03d9282aadf1f3c0b0903505fe4a0c4bd8983130228244ac8a650b5a4ba43ff860b0432225c323956eaae70f0c16d557191122312ab7c67b20e955b683d956d24d9245e4c48916aadb403c0b086d900621194ab4913905360bfc941897b1306251403c956d24a901e60638517122603c403c8de2aadb358c25c92452ad7557491b55698a3a12ec6f155678a2e13d2992c4b914d501ee4c18959030e4c9403d8d62a64b4c946b95565a1b649ac0b086d900621f3c93491350536558c51f85ad13062604305895914ca4ba43ff89910432225c33d9264aac70a6c5099561930a28faaafc81b118933de4218cf6aabb1af435d8531095a0074283555b807600dc7c055598d520ad2aabc2c506c2262e4d0898aaaab26244be53998c364e62aa9c6e50fa24a0c1b5892d12f555460b287d90b590f8e1d983e2aa9f003c1b6554d94ca297aaa5c36d135e25daaa4c92d138d551e35e86cd103d551630685acaa87244c4a85541912e1e4aa9fc025002e0402a9ec01d02014aee01f92baaa77005c01280feaa73009408255378dce1d1297ec5cf0f9e4bf2a9ac8510ff91ad63ac86b4aa672614157553181164df4399552f8f8a1ccaa96c7010e654ab695684f4aa57229495155298dce1e42a93c9d712e94bd697a89d493371d7c4cd935a881f03a4489440d881e10349cb55258d8a1e32a91c81d0f255486377881f0d9a1e32a8fc6bb2a331b143c8550782d60deaa79d2cb03ad53c63b2931ca9df1bbc45d881ea9d301640464c3f807a074417d8c3ea9bf1f7c0b685e3270553563bd8978a98701640e8808ca96b1b1437e931d0a521262a4fc0c501e15106a2082b4a8e314a453554678ee2037c19d54618f761ccaa27d30d0b55511e2878784a88725ec1575441a90a1ccaa0fc75912f1500600993eca7f7005c9f653c98d8a141a9e0c2ff14494eae95389d4a6ef00dc5125365882e4d6a9aac5290256162a992c97b1306244c4ac80e903114c365088982a60724844c152db8e3201cc16e52c78eca4c4a961c4c527614a8e37182b525464b0a95dc0b5003a03fa95cc97b130625fc95a8945260a13d4078855f0f0949d637593f2892b1c0424a526f8c364c4a924c069095d491e0638238a3a31bd48e851f58fbe207a6e0c4d11b8147462f29270a39f05dc3f5837aa39b1d943c65037808a11ea808c6eb24e13f6698287829cc7225c3c64e5f8db64bba72ec4091c9b1d649b54e41928225fa6e4c6f11b9138b606983329bf312e438080590935377e01e818725b64a0a6edc70d095d375615a87fd1ba729944c04dd1808a134423d4dc9808a4fb26e1c7d10ff9370637593b09b7b1f7c9cc4db9833e07ba6b3c06705a9347e224887f148d1fa615382a506991f963f487e49a1b21fc4554cf9807a0ab267ac0ed04fe08b2676c6f525a533ae403881926d933a614981bb0d42339e472860699cb4b0413492b6998f1d9c3c64cc384da18c2649d2b70a8e13eca204c8d837607b2645c90310b131be41381af0bf531b6021802e98d30a1c08794e90d3523460878a1d143227dc51a852f11a21492631c29108a9316601b82fb0dca30fe046891f2505308613c81752571136641381af12060a140eb895d12c2258c50c8a39150617ec34d885d0902152c38e84d8901f241c407886e983b23fca6f4c1b921a21ba60bc119023600ba60ac66f121a502a604c09f012600ba602c1fd14a321fc20b496d8b164b023a7c27f146a28ec497894d043604f2292c2870ade1a6a168c83103660f0215cc295040b100c1ba41d3885e356204cc295023a074c04c834f0696239c22d845d08820fd4a8c41f58ca608b20edc1af104e17e204cc1db03ea546c04c815683b7076c04cc295023a074c0698c59013225b20edc1f503b6368a0f5c65b0409076e0fa8295077604740e980d318b20d2404c8327054e546c0ed83f708ba4d9c22a88e511d210b422084371b4a0ce436286bd0d9e1d9c3a79335274a14940f582d118d633d415c8d1e83b70a5408e81d301a6316404c81db14a223f460283e5182a30249a84c1583ea0a541dd8da5013207d466d81d3052a034c08e8c5903b6294447e8c0507ca07d415e872d151a351a604c441086e30fa15cc87f089223f46348ced1a1e51cc41482b8980b07d414a83bb023a074c0698c5901320a9c071845d26ce11544728441086e369419c86c50d7a1b3c3a79335274a30146348cf504fa081432d8d06980b0f741e44a5183ea546c52893671b4d29460ed81f5052a0eec08e81d301a6316415e80992a360f945288339086e4d4422d8e631a3e23e43968dc094a307d414a83bb023a074c0698c590132546c36286bd0ece0b6c9c89335274a004c082844126a2398c68f872d18d9076e0fa8295023a)) (q (ReplayFast.packedGroup 6 0x4c0308f911f3e0a6c37280c728fe1b143a88465141225e448985ab0bee124c7ce40619bc61c84372887500c20a843a887cf0b9200c42328a3f141e25ec4c18981125a28244bc895914ca0dac2d592e90ffe1ff41ed8163043a23ec38092d080c304546f186e500a2011403080e902261d443e784710b9200c42328a1314f225dc2d587fd108e058c3808493147e1b144bd8913018e3ff4a9b8ffa82c711c400986c50bee12bc0228ff4822b378c028804500c25584074c29b053e3eec3b38faa80c30114028806105363eda030c6e10ea21f3c232816312f2018401886e1221e044c36287cf08e2172402280510026119495a8a090b5a16ac2fb84af022a03a448984931f623fcc0d8c5170dc228fc4c190c7128a16947ff40e9818e3ecc7e78fdd1f8a3fcc861841b091203a46e641158d064ad422492fb1102080c4e189cb022a244c0638fb30c32089486141158362124c7d88ff32186106410e811504c5018601886e1221e1d443e785c908ca0a7c160806112f10b0614f816392f628fc6f14061818a0a7c957936b00c20ca2089c1631bc501862328a09122616b42d581b102260b0424992fb138201820b1cf9506ca00c402780450b921dc43b287510f9e119414d86e5124a0ad40b0816312f626047368e6b1f4a3e4c957897914ca2a649a1936b0ffe1ff43d0887f11f6209452689c1082d3e56022804f1bc624940b281611f2924962e486e5002600c402284710f9e1d943b882b5130229943fe87ff11f60a6c3a8846512f625e450486c50b5a16ac34185f710fa12bc7e68fc7105a0a6c0629343122611343d081b102260b04249892511c13f367e68ff7018a124c48950c7818e1d5c95c50c58e1a12b2816d02d0311430e96e89e0a05b16b450489509f3b12bc7ce487590ea408a815d3ab0b4d26b62c986331359408e022804f1f4140764608cc690eb21d4390501784464ba243ac8751bc53e9e4438628935b18a430685151c1921d6018829b135a21d4022822520113e8e21f833890eb0a6c0188875147d3e663b3879090eb1b942e787cf02c221d27cbc22325ba0ad27c7c7650a0d378e02280511f6d21d64bd8983130228244ac8a650b5a4ba443a87fe93670a6c51f49ada5d24b644c08a3e93471dc42844991a90a4a0a390c045201d11ce4c289e08677012c0228051009e00c400a80130dea1bc423984750dd601e419d85cf0e42403a4abc51d0f721e12390c013002a00c419d85cf20f6004c00a80310676173c89c8013002a00c419d87210b9e49b2390c013002a00c419d85cf24d60bfc36c928312f6260c95989450e41247628e813501ed169620c93550b491c862e786bd0e42141c2948727026655ac0a887bb17a11c8692281330b4b031c28b80f08677436c7d086bd0db21aec813833b0b4a1c8484390cd05fe141c941852912f6260c9598a050e4e431c298895721a91c8635e86d90d76420c39090c8922b19cc105867c909319cc33e877b841618c2390c5090a0e0bfc941897b256614a4393860b14121f3c39085af0bee12bc861472185fe4a0c4bd92b30a521c9c00790c305fe4a0c4c18945047214c486745a5a1c6421486587cf05fe13d4284850712f6260c30585292566282449d8727218a12bc29885f721a616bc25d8135001a022a19dc33b21b913d617f93768677420c28b8757018e0bfc941897b130625fc95a8945260a106427b823901e203d43c485290c1618fc0958219112e162c33d90d080f71d5c3dc944680f31afc35e86d90d7600c400b8015002611942c9956500f60cec03c902b202e40b414d87cf278225ec4c092af256628245328a99203a1694811875712f21c0481084af0bee13d480d872120324d6c972840706f51c8635f801708364b941bd45a58a12141c30585290b4e1c9c2fb84af204101e603c90dc89eb0bfc3e78165289e4dda03cc6bd0db21aec841956905fe4a0c4bd92b309ea435403c90cd0a0e14c42948727218d01e617f928312fe4c144c1894512f64ad414d8465018e1d5c28b80790e42169427b44f585fe4a0c4bf930512f60a6c23287cf09ea4324390c7570a2e25e43c287211bc513d63e782ff250625ec50492b30a12141c30585290b5a169c00685f7095e4c948614419818e1d5cab3433b8d7a1b647d28f911f4e3de43e789e112f6260c4c08a09128a29943ff87fd1532225c44f88511f323e8c7cb837d1f2a554430585090cf63e7c10c80c70a2e03d203dc6bd0db21aec0188015002655b403d8fb70f9e0584232829b06763e3cab185ab0b5a17dc30584af0a123e0c7c287010eae183435c8f8b14ca4b643ff92e9112e245219dd00d0f9e05844f0897b13062604504895914ca16b497487ff1322182c10c88970cf6402203dc7cf02c21af436c84652ade01ec19d829b05fe4a0c4bd8983130228244ac894514ca16b497487ff0c16086411288970a1219ec9338079247d0cee3e781610d7a1b6435d8465226e1064150833b12b228449749105097201646f180e912411066ab486bd0d7643f420c8a0b141a27444f284f50a2e43ec28385310a5243e4393c7010972016424c44f5aad243f435d8de3097243e4256955d0a5243ec063875709e910662d585ad0bee182c257850921f255d487d433b867625445049576867729dc3e787fd1092214489b87ff1132443c0b0846525d2) (q (ReplayFast.packedGroup 6 0x16924e6ceaf13d23c624b7c6f125a5251e36f82f92a5d21d643a8eae92330a7c36d941e90eb0e5c110c26b11d21172004c1a10205001e00387211d5e00247658f6d0442001a3fbc96f152d19de38187011dbd177644f87f684433c641108f730442303c0718f690bba23cc11088e910d623bc2f388c30df23da413b868904d61a3c33b8dcd1f6519de13b868904d61a3c0a98bf31e92227c3dd8e648bbb0e5c7ee42218bd6303a0ccc33f2aad002600387211ed213dc4be929f12fe4c1417c86df000e142c344868f0012088474e8eb50eb21eec4ab87331d5212cc2c340099ed200240cc84f712fe4c1436f868b0d1e303c28187511e464bbc28f8f1c833313dc4bf930512f600ec36f829b0d1a1a2c3478c570a0a140c05f801d0ea21b1443481990f764bbc6cb8d9d1b0a2d0c28f8f590b463cba0ccc9850dbe0a6c7af8f3308ca1c0479189770bd61f3c7bb400991d23da447980090bce17a4435850b01c623d47b484f71306251413b834f05f200ec344868d04d61a2c34785050a0602fc00e86c510d206642a5858d0b0e04ac0a680af015a03bc66f8cdb19ae33646698cc91826240c14081ff089a045c9fa419981c609dc344826b0d1e054c26a927b1e1d002627b897f260a260c4a2803b0dbe1a24345868f0a0a19d43398503017e086444b875101de04ac09b858d12323d42003c1991d5e001c0048d050bba19dc47788e91822231443a8f228cef1a243458e9a8bbb3da414d86df007613dc79d85170eae031c2ee86770bce17a462d45a1930a13de01d89cc800f06647578947000e00266f18f18800f3da401885dd1c42001c7628ebd1e25001e01880070bce3a9476540078db6002400180070d1a3c2c76d87570a2e1eec9778a5b256a25e427b87cf0b42166c79285e91c893b5637c939a9c433fcc76a4947928e38847b64ff39e463af62f38ea49c4306647578de311d209ac7108ebc9f3f05941b64f018a563e72760c42f06d938861ce845a928f06647578e21128e3b040268f0b1d4b1be49f649479ed21b6c3ab85171d4a251c53192ee9d4b145c06386890d1603d410c86749d37090c33a4e2183323abc682c5e71e31316e231897b1e263c9476d87cf12f126b695a84188cef1a24345898312fe251498280f50f12086444b86768e471c8c4bc48818e06015c17982c48faf1d9c19c45dd8bba1f5a427c6890d1617947cf88748333066475742218d1a1a3c38187011d364f4c752419991023d8c78c8f3b0332316c47488f310d614543458f550c1a38820cccf6311023c6479d851518b63da4346868b1fba26b47b9884f1eaa18347f982211a0a38540cc869a9a0b1a2c3478e010a5615547968ff51bcd0666345822107aa28e44b0819927ee31020ccc68b0332079c6528e7b04523c04200839d1a0a0bfc765422184420a14652819918813fd6071827704d61a2c73584c11cf63d1c0a7813517cd3fce344868b1c3926b67b988ef1eaa172c4d64fdd9ee6214477b4f07a9a214b22d1c5a30922244a76dc68d0d1e1c0c3808edb27a63c1a76fc68d0d1e3b7c9e98f2c9f9f01040f3830f1f9b019c05c4fb1809e4f5a440cfb11d5e27a44408f629f6705342c6488191023c2a320c6890d1619047d948818a2a22043458f131f8b18346bb4fb38c9a38727d8ceaf0bd63c627d5c6ef117a331a7d2c68b0d1e4cca7d1ca7f149121d68e8868904d609c434589e910e93e7e45f86729f3b017c38384988b1305342c44f95a75221727c9c3dd25a13e4647788e90d121a2c3398675048a23122e0c5c1271e1afc9fd4e8f8bbe2202735c68d0d1e39aa743c6bb2a4939ae03484c50955378e37893f29b9b133c81b4c5b8bc21f5a62bc68d0d161a3c2828503004a1b342e34c118d121a2c339450b8d161a3c06f87710a15303e345868f0a0a140c00a86bd27d92fb653f885c8f431a3434587a095274f643ff4115822a2a4c629865318ad2a4e31d864718b52956344868d0d1e29545fa8be50a9e2fb252ac68d0d1e29542ae85691bfd2956344868d0d1e38d42a98e16947f1d9c7d18792941f12e478c8f2d095612a400986bb08f5270619f82c4924b299452a48ab8d1a1a2c0ac816102be3a3c74387eb0b8d1f5e346868b0fad22063ef938e90eb091c33a47d782da17023d0c46d26791c86345868f0e0b1d9428145a580d212aa1a2c893042a10a2173c7d710fe0db2160c291080a117210ec073285d080e340864b0fea1a5c9d48858836310fc9c44115981a304460740e9860a5182030cde300c21c843e788750b9200c414d86e501d2408c7cb811506ca06c41018a3f12f6260c4c092af1412256453285ad25d21ffc3fe821b044a23ec43e88ab15262a244e589bf26ca18620d8c7cf08e217240228031002a27844bd8a090b5a182c28489e112f64ad414d81b11ff1080e08a803101d21c8437288750b92408c7cb8061008a00547e3833908363f8208ac0e90e4221d408a902282c7101c19c411580621b942e48f9705361f3c0228a3f141e25ec4c18981253624b4504895914ca16b42d592e90ffe1ff434181af043a086c43e88fb104e3f4c1b6836b08920f6c96881d912ba26c44df8a19125e291c16894730bf60d1438282e70227017c16240e9809e01140744061808a013c03080e982c23e82030c8750e42044c3e784710b920114028804f0062) (ReplayFast.packedGroup 6 0x43dc3e1912d0e3a1bec8a083810a4e3eeca3080452315149e670911311462274473941f11da525c66684290a4e40e44c481331761262681c9113210a088c63087cd8512091a293d3f721de1c0c5768ae919a23b4c76886bd0db21e6407180d30a4e0cdc4f6833d0f5a291c4408cd30f161f344c4912509ca290a7edc8ed11ce1be437b88c522ea1f148ee8cdd05da0c146bd8fdb1b56074c450947922b53f6e35e86bb0a3a143c7ed914b209e530c8ea517591da239c37b88c523ba1eeca23917523b9462e0699306a2eb1eec37c8cdd05da0c148a58b4327ee51e49bb86f70df21b6435d91d723be45d48c58fdb0fa2261ca1f941323a60cf482787012549504e47688f511ce504aa61d43f0f5a4c72a23d44703a5477647688e70dee23148ee942f05da1be48ac88ed11ce1bdc462942f28f24e6aa17c8ed11ce3384a4b942f1999525e217928d18c1477637c91dca9171aac72f544f80d212b287bd11311da239c66e880d85da0c14877944f21ee2034462547f8fa2057c1b654798d7a0dfc9fa547391ce074c1c193f4930f14dc4c353f78d7a1aec9fb5461a0724214946822318c144061bf8426a1ef1af435d8fbb00ce50fcab9834927ea440487b84091ab21cb46ad544f8d7a1aec4738fbb00ce55cc9fa939aa88f23b4473942f86fe109ca0fc26508b5504e54e814707d24e7a9fdca7d10b1074e94681d2a7ef0d2498f801d066d4fd64768425084e0d249ecc0db066d4f5e1e18a9ca7830d2419a539b88b64a340e9835b052a4e3e5d68bc1085e2f529bcc3571ad5074e64181d31b554dde35f86bb078655cc00f837a8a8b4ce42a250c38076430a4cdc46313354dae142948aa6cb0a149fa53558dba54d22eec6e10bb93e5e01d8f96840723ec101510f8dc2443a48ec0331239255e36d895681d31b6c07448d18ab22342634c55d18d107d614081f4a67b23fca724e2b87d238aa601c28318050b6637c82d8a247448c5534fb38e123eca993c03b2505405e01c901680f71b6c03d53258aae504a34bc6810d2d4bee4818a8c9e9307047a446418cae1902602c42f18094bbe1409478a5c30a4c99352dd92122a1a4d3c29f134d3bde0218ef69b7b178c6de52b992164de2948c68b252149e615282a7248b460419f9164a47f1c04381915ca3f312cc39987010e0645742629152a2470d5457551218096505a1e4c3c905ea0c0c7dc5105818a1d6419450fd8c36142287ac84329c5438e384870b11ed0f8e17183e29ba31bac6e850d58dd64b4a869c65327f90efe41483bea19b034c067834ea1971a64a73852e915b24143c088ad29f9431e0128017029208f407f5023a4d254b491a4ffd841618b27fbc28d0d3d3fd604383d719e13fce36486c10e893fa67f584b723f53f96136826704913ece3b086e70dad3e8e38884ac9f2323c434681c30c0e3dde03682789ebf49e47af8be90ab2380a7afc56f0aaa2f8a7accf590ade15b42b08bea9eb33d645ff856317d13d662b885651c493d2616783d09e670c041e44f259e4a3cbe09c81371f113c967ff813320d53c76144811b04f13c2e78e8f2509723c2a792cf1d1fd212d47f74f1d9e3a3f92791c31501753c7678584bb23f13c2e785920a9e271c0c1624f0b897612dc8fe4ef786324cea76dc68f023e09e274eca2d1419394e34086851ca5300614182851801399e3d286d699db23b495b4cb5821e157c3ce852e99470a64a80491f81ba188c284408980760bdc0999283123e0222604c0d306712a1647388ed118527461478a8518121a2ca6642c1921e0b0249ec28b08b11f5640b88708fa7362c3fa8da48eb70a0411546b7850208b22e0c903197d168e287852b1c0909d6346868b1ec617642e041db8fa20daa08ac903050a525c0ed40079dbe118413582710d161a3c38e8f191d1e045474a8f55000e00e40bd884f04923d8c11281ed04ea3cec28585050e423b9c05f8f6d053e147c07a8ca5193e168c49f42758c1a145465241ed8d121a343458ca3196a18dc65b41159e32012c37a93ed1e3247447b18fa51e763a3c7aa860d0dea3b7c2e485eb1d5e05846768e9d09663d1c6e68e7b006a045435486db0dbe16b47b68ecb14264e841cc893d05be530c77b41159e323b7c7d28f3b1d1e3d5435b84610cee04543ea875b12ea0a6c1508ecb071a3bba08acf190bd63abc37a8edf23a23d8c7d28f3b1d1e3d543068e9d1e8e373473d803500b233b425986b714ae260c0b085c91cce1fbc33b867f022a16b45098a0b060a24f44e887350e66530c24d8827120221643da8fa2822b3a3c7aa87d50fa61aa42f58eaf23a23d8c7d28f3b0c1a399c37a87ef0cee09d4135867f19da12cc74e8f471b9a07b473d8035060a1cd439989010f6a292453f88592506074408a8eca9d3b1a2c3478e9c8d6f3c647478f550bd63abc0b085c923a23d8c7d28f3b0c1a1bd476f868b0d1e284476d86b719da12cc7858f471d3b14ac74e4f0b9276012c2308dcd1cf6016401a83051242022c05f92e09db70584aa24ec5a6663cea75ec7df0b8d3ad6344868f0b193aa620d83ce9d4b0c2c05b4e9d8a1a380274dd4ad1f21391639389d713050456344826b04e21a2c1cf881d04960452710c7310ff9264636f82f91322251a6e9cdd32505341601e818698b70c3c9c84c578d9a1afc3ca4c1181a60cda607c68d0d1e))))) (q (q (q (ReplayFast.packedGroup 6 0xfd4237807511b603dc1fc95770e3a389c3a684cb0d4a368c1fb8da912061a041ea879911e230dc14292d11b2e43d43038d49034e10dc221882919e235646d58d1f12b955de07b8c4311b611bcabb844f0d7a1aecabd957d0f5e047c2c08153072a110437d9121098a150aabec0f711b60264abb557b87f236a466e8d6b0e6244d2abcc015003a02e2abbc3f717a233741aa8d330f5a3614087868707f236a43cc8c37050655d621b844308820f946ac8dab1906352422481fd10fe23ecab7c829035a4e5a9fbd13505da43aa237c8db188603dc1fa846f19ba113c35e86bb086e110c22083f907ca0fdc6ac8dab190636a43a68d49186e112447d887f04fa07f441481ad2ade2f449fb9573813216043d7556f8f3202041aa8e6f1a662a5c3d68971021e3612237c3f508dd55b6481956b850a1a6a237ccdd07f211bc6d455698b020552237c3950726110c22083f70df636ac6418c372ad235ac2378d8d03061fd48435569810e1cc47dc5567979e0d6c66d556599aa55861ad8bc881fb08d407e555f8d7a1aec3d7858128fb51f41ab835b177955162c186a4aa87308c1ab8c12aa6b54bc1ab8d252a4a34c2a97cccb19b654960d68cc4a7ef1af435d93f694bb0d640418c2293af263c4eb8a5caa030b144c5c98b06b953967d787ad0b15107647a90ef29ca02e40f0827901b61072a72c8f5003a10749f154e391da23d44738a9d00ce0fbc05c441d883a43baa70c3c505b5525e6b787811abd51f65d883591991443604180871761441e06882350209107620e94629f770a4c96048db988603dc21688e7292e10dc221844126ce11749a3827b0522236c8da86eb0e823eea869cba706b2308a817cd2506b22efa4f6c01513d93eee88e87c10b22449a7d7cbc306b234a2635cba7184e30ec6038a271869236e4789125291a31ac05d88db22ea1cf495091370f8251f488348db91ce23c4a7088db0f8251f443992a091b7236c8694c6ba91a31ac7dd8781205e1f0437588f128fa4a8439e910d1f5e0c040418bb0a8fb51e41ee8ccd18c2336c5d8887f03fa1a049778653284228d409694bca21b333c1ad8bc2a05f3eb4081902f02662f127ddd10d1f760c048694c6ba9c231ac3dd8fb9060233346308cdb176207f43298133284131ae63590d3999a318466d8bb1144f21fc8694a19a8fa27d24edc483144e17ec50c89daa9c344343dd910aa9a3239c47888150e7e21b2a66c8e711e220544374195832a1a6aa4bcc4301ee0fd422183f907ca0fdca4b8c1306ae0d6c6118099174d525e8da94971c4e44dc3e09126a98702645e754978e3a44dc8ad835706b6525c7db835706b6530c3df82eb1519530e6928099177d525e69a809917a546d689a87bb226d310e07b86f70dda310c59f8b43085a239c4788391086e110c220886d26ce11749a38d591b56320c6d48da304f62f4447d914ba8a24c5a621cc4301ee452c473845d0522099c9a386ed0dee23c443686f9056e0e1495083cf236a51e4a46cba706b6304aa3cc3db07ba332aa39c0d3069551869f4869aa54353845e94c4398861eec8a582b72541511e2b48d7aa543337418180549887310c950542f87ba4e7461b539b9996337c1ed8c129887310c8a586f70dda23c4473886d273636a2878d0f1282709cc0a653f7a64205549fac11f0f5d4df69be808aa7af19b44614c4381ee239c8a58c43268f0a5422e4c438dda1bdc62182b7268d4e6e02a937790a249b29a3c8f111ce21b488987c519be2ec49b3845d06b2336c13382911992304c3d6934700ea4e7c3b583d119954d1e9b38bb10b1a475a983c42d086e110c6668d0d19c1310e37686f711e2239c43691130f860adc62151dfa382214492f4c4381c610dc221844126ce11746668ce118c2336c13d8c42a3bb2f4c8edc3591a69475e83881332005474e69b835917a9452e1c880f6a25f0914081511386b61cb45e941d391ce23c443540f791ce074c88980f708ad3e567ca869aa077071416483d081ef40ec07b511f86b62eb2878c6bd0d7626240a68edb023a1eba81dc6f70dd244d207bc8ed11ce23148a591d721e223b447388c52296475c81d83d50f821efc201935108b60fb413d911f1b5a369c6a680f70d35447e450911f227d2fb6414885c81ef28e44148bec81e703dc00180f2a07740ec878cdab114244e281dc8ed11ce1f048e988a1227e44bc22d928d0522099414a810322ea40ec7de813317624e3c175842927ee43c28ebd14b2221475626580692189474e9a39124a31715746c2517589a602ea8a5c8ed11ce231415b914aa2b733843c08cd0a29723b4473845b04ca452ca1791012735452e37686f923b54496670835b17a9444e0e991370dda49a287bc9011052299e3e4885d14fe299a877c11d069542162718cd8a09f28ec53487c883a7239c22b83f503a540e608e828902a93f6e28e90309da7034c0804ed1aa8606224f6c01d01692626132826f029920369a8858c8a4f10a4a4682110209074e7ed85270f76337417683050d7a44440e986f50d7a206ca3990e683a723b447a88e7118a36ac0e988a121e23ef49eb93f48a4f3f6c40685270f8a43da406d11311da239c406452791da239caaf8526913b051c01f81008a4f3f6c88988ed11ce3384a0f9497199a109c1c188e71fb6444ca0f88ed19c2525c6668429084e) (ReplayFast.packedGroup 6 0x7ee0fd935094bb1f1492947c7808a02d403383f5063d0226473945905be0aac35e86d90d760c9419083ed08060af43e387c10f7e1eecab9897b12fe4abc95a89a114ba3f2c3d782dd205e47742948053083202248008fae81131eec3df86d90a662a340448ffa9f970cf41a4835d220a04cc7e54a5d857a3e3483794e52b221eb452e47c785560c8415e832508060fb4473945923ae1f143e3841d202641fc3d681332555475e1558321057a0c9420183ed11ce51648eb901320fe04cc5d38bbf17a654d64808a8ca3af0aac192840323ae5394a9a872b23b9475e8eb925b17861cac5e955918b1641baac7d32720bd510e94d9442aae74a0c99380371f19557e3fa885ea6834c9c9a09104aa6b1eb4155832105963e8c2c5900324b612e4916552f8e82541615583f5064903f647380fd13da4a34a8254fd98461dac69854e19a7e350c2418cb4a0030c94190900107da100c15e8a5d94ba4aae81791dd151a2e9a20ec41d1ac2157c5e14a638eb21e1452d8a63255e26149559282a7eb154c6bd5295a52a04f2089c707022543c639592508fef1eb46c287f707f630da3fbc55901063ffa20ec5710aae2f1a0fcc0f703f21fdc20e499f91ce0fe49a3441d852a4fd435e86bb2ae6107417082f9052a43c403a93f50a96239c9a386bd0d76267c6b580990f5e50fc2c185331af6368ca708ff587aa0fc42028d49186e06b47fa8cc512ba233c9b5c9b10781267e20e82e105f20a54878807527ea152c47393470d760d5c4cf87ad0b0614cc6988d2b287e24149b594e18e9a45b4821851722c14dae1ea83f1080a54d4aa1499f8d7a1aeca70441d852a4fd487880750a96239c9a383d502561b6466e841d2abe1614056833d19b6304c1ae8905133e25f4941803d26d5107666e80750a96239c9a386bd0db21aec20e87af0b06336c48294fd07ee304aa7ec3d507ca54ba20ec8e7052a116c9a3812b067a10741ae8031133e25f494154fb8ab6336a9a1c03b01e639049414a9583fe2a54a7d47f783f21af435d87f72a8a53823fbc8e703f24d1c07b87f705c20be49a18da307ee0fe41f28c371b524bec6a4534383f2546c3fb835701ee0be40fc8799268602646388d371a6234ac47e878129fa159c82747f783f2239c3fb9346845f08bc12982308fef07e49a187f6a8a3159c66847f781c61fdc6305421807a4a0a3fbc8e7052a116c2168cdd0d7a1aec3cc951b07f20f9404c843719c2337c66587af199a23f4414844b03fa21fc3fb954519b51fde34087f703e94d0e47382950882116a490c54b258107e607b892128fa1eb414d88e717a236140fc845726ce11746d1828b0aba320c2168bd1168610dc2218d591b56514497741f992422f44a3e87ad1b0a043c34381f905c20be43cc9421190609fc1fb83f907ca30dc6d48d492aea4bec9a88da2924307e4a3e87ad067a239c1ad8bc72842447c490845726ce11745e7827b0ab610b421b8443178244940fe887f0ca64bbca1e8a35146e26fc994948f268607d2490c35b178e1a1c17082f90f322482ac5c633194524861fb83f907ca52349508bbf1202112c41492fb22762f3c4da9351149210dc2218bc110fe44920fcc1f919b907ee1ca936683f35084a3e87ad11ce07e422b9367124107e60fd881b2842447ca3e87ad0db2562c1fb935103f1508647393fd88824a320fdd47d0f5a239c0fd845726ce11741458921885a51f419e84370886337488f8bb12b0a336c66691250ca64bbc0fe887f146a50849fe89bf2686523a0fdc6d903f62484ac5558da85a3362ac5c3f707f20f9421b844319ba51f43d68799223e2ec46699125199a304c66f8ccb04fe1a1c08788fd089207f443f956e92431b6422081fba8fa1eb447688e726a2116c94688c50522337463081f987f20f9414d8bb119a62bb4ac28cdb182644941578cdf1996043c48286531306112c0d6876b16e601f403b81f903f62482ac4c9b5077d561e32992ef265608c2ac2cbb10abe334aac1cfb511ce4a34081511fa23e3182a3ed47d19ba2f441aa8d32a78312b4092834a9d531af435d88f100ce0d249e08ea905b9560618182e921d94a1e5dc8bb52383156c5db51bfa50e47043dd91bea8e73444a398d1aaaff10dc19c53f58d7a1aec9a793f502a555f602f8f12aaf7198465154eb81aa040211dc045016903f64f6803f01fa27b447a803f047653aaa71c03f220d107608e844f29c61072abbcfdb2239538604c87aea8e7153c6844fb980e64c7a7d4cfa905da3ee29ebc06f29c14ee67db82eb21d54b3641492cd18054ac609094729f6b11040814c43a5621cca5ffcbf117fe153c5f548db91da239c9eb452583fe4ee2237d2510f76494a07bc0f7085a239c62188db16862cfc23785251f6a55dc05780b117a230dc141936708ba368c1458c832af636a4481914b886e110c6ac914b1b5555ee3a08facaaef3ed4292807511ce23c46b5936708ba4d1ca2c8da304ce2f4461b856f29a236a43b58d491e920f441e780b506265336022942f87121bea7daccdd11ce53346d4942f00a93eb647388f110e5149659f8b43085a239c7d683250e7e1d046d48d6b26ce4d1c21b84430882368c5e88d591b56320c48194510a493eb64738cdd26ce11749a38da305222f4461b808106aa3eb41e48d33285e1eb46d48d850e7a15742c78fb488df)) (q (ReplayFast.packedGroup 6 0xf9491f536980ea0c929a0d3b70d314c968c58bd0943f0d6c50f8bcf2557156c5e34a1f86b61cb450f8bcea4970a141418bb6a48b4cac9f846b7a6561ada91fc457247b110c3c95239886e3562915c58702a543de39590f6a3fb539c65a51f98112477ea8d8792a3af333c1ab8d28980330045e98da51a96361c6428681120a1a6c22581ad021e28e43a7896103a921b647388f1080621b28dfcbcf06b234c28c4c793230f230465149d793ae044a8c1c1ad12021dac67887c512c62a0c5f65181a69a1e4a8bec56d143d45c647f864b27e145b6132862ca2c351ac297515da31207627fdc3e7075d299e2ad8a1f850a3fea50ec90114cd25960df85c484af06b424188310bf6287450f89f712ca4c9412b81d8a29f120487a507f84da0f4a839c1ad077d41c6481906f850a26e2833c9050d35418e4828692a0b34da47f541f98e5654d2044c8e703f20224821c3f5268d40fe02c937d2a59408e95f81c6a02720a41ed885c9ff72414827869a9ae736443278d729f97402c3dd900c82e74a4c1e7817304f13d3641481ad259d3d2e92287c122da0cfc8c34ea98ab61daa4d3c899148d261e8098ffb0a2e3e3237dc70709390d7610a820d0b890b0e01b84f50972016449340f784ce1172044c1f9058603dcac1808917a21bec1ae83f526ce511c6d1494992061f1e0ec92cb10b11d769fa8d8486bb02c461b807511ce0d743d68d33021a0fd49b3845708ba368c1458c830eba03b46bd475d850604f44a68a3b25de110c6d5435d816230dc14180750e820aac35e86bb11ce23c43d78d85067a1f1c4d38987099e1d7418f8873059236a46a4876b06ba368a3aec10f00ea1d0425982df0db21e64187875d129204f4993897d253e54b43998703229d25264a489f30a5e54b4726d53314b1269e35e86bb0f5e0cf46c280b1186e0a0c3a082df0db2269c187834905923524726904b268245c2726c3db29a236a24d3c07509661b643cc875d134e4c9c4be929f23f1269e087813d207e252438189f30e6614bc527929b02251f1e19e874109660b7c36c87c7130e133c4d3928312fa4a7c81149a7807641823e3c2df20e2496c3fb84f68df703dc0fc952f058703dc0fc95830586022447388f117a235aca2c8c3701061bec1fa936708ba368c133856f0f8e1cfc1898da907a21dac6a447c78df61eb4473945905561aec47883f5063e115c22e806704ce0b7405a94cd079d1bee0448bd10df63c92161c58b05851f0e0e283d0858703dc0fc958301120b0c3758bd11ad636142ac86bd0d761ebc19e82df0db21f0c189944f134e0b7c831903f2886044a3e1c0f703f2560c044833d05be1b64aad87bf8fee4a0a161c58b05850d761879366858703dc0fc958306ba02245e88d6b1b0a156435e86bb0f5e0cf416f82ab0db223c43df944f0f860c7c1ea906b264e25ec957929b0f8e0b0c0f086071b2e120c91442c397a235ac2ac923f0f3230dc161957d22c50b0e2ac810f22ba0b0c29747c38d761af43d7833d05be1b6418787c3134f4c9c3fbc97f13420d7a3e1c8e711e241bc82590590dea21b483988511b511efe0fc80f705561fdc192435d81122f446b58d850ab2162c92942c3858627d44b08c028113239ca2c82df05561aec47880890e820d743d6952f013a1f0c18f845726ce117416e826705160f3c75489a71e9a1eec3df87c10a521b6483791811e964c9c4bd92af256a3934882841906b20d0491e8ba7179e2eb429c81fd26ca3d3e87a8bca934f1eb41559079134e3d36267942e934f269c09b8bc50ace2f3a4d3c8e711e2496c4d3887323b9269e1c491de8f87239ca2c87ad2a5e01d4294874109660b7c36c830f07da100c81791dd134e1f0c3e087bb22ca41bc993897b25664ad47ce8419245614e491e49a78a9615fca7e8359174e1dac5e747c38a5212cc36c87c300764a0c4bd92b324a61f148b68f9d2472131491047c3a0fe1f14838441d930a4a0a1aec0890e820b7c35e86d90d761ebc19e841d06ba1f043dd875d061e0d249b387c3264e25ec95791050b1a46023e1c58d20dd1d7636c875d264e25ec94d87c3130e133c8ab811323f91f0e8b2811324561314905475d8db241bc8218987099e419cac7955502250d7635e86bb0f5e0cf404487410966239c16f82ab0db21e641fa831f26ce11741a4827b20f200ec941897b12fe25f495789a1253e0d7409b812d0b1a496c8df8f4f1e9a460c3e180c5134e0ca4355875d0e6a21345258a3d13f21a6c2968d82883b54bc044c6fb01121bac20e87c1240d107620e86fb87ea400220ec0890dd6418490681371786158c5e2408991ce516416f86bd0db202244f6841d0f761bec993897b255e4a6c95a8fcb0b1614a43d6853308320cdc8be9105067e45841879001a6ce16427e5c7bb0f8227b435e87c70f5a0cdc8c09105067e4594033823b24151f1e35e86bb0f5e513c19e922b220a46041a4811322c91bee3dd88e728b20aac3e3905e883b239ca2c808913da0b7c35e86d90df641fc01d928312f6260c957929b128a3f2c20e925b20021eb42998337249648848c38045134e02d419f806722d940064c3923905be1af435d87af0b1e0cf49b3830f022645b220ec41d026e158c3d6949f066e461a7e5cbc31f5e04dc3d6925b0b1e29761fa93668df70224473945905561f1c37d8a5d0b22) (q (ReplayFast.packedGroup 6 0x185e1fa844308ad14962fb833d02260b7c4eb848101122cb447888df0902240447881132076239ca2c83f508ae1174216827b04ce0a2c34d8609146a164c2dd8a210a4a30bc6038c330c9a07fc30b887d088630ea292d06f1a8231cc6a281830a492cb6478903b0bee239ca2c82df0f4e1eac3d6833d167a2cb448293e927ee156c987828513ae48fc51a89f3196a410c54253f795862b1436b53e996922d3436b4b2d965a2cbc36b4b3d96762cf436b530fa61e4db458d906f15854c3e562906f163d40ee1f6903aa60f08dc08252ab86e60f3a950c03f0171253e41881b311da23c450d89b5129d4496142923f26d228e2889c28503064fa49d3510d8c9235ea7afd30f238d289e0d78115197e173ca30411391ce289c04c811292db15346bd411382261eb44738f5f053212cc4b64f5f8226523488684b301761eb47af858f1ffd4216395873119b9044e04c811298d7200c4354a7b854e0a9487748c5a7ee0be4462494f8bf24fe42c983650fd92316170916690bf419c83193a7050a192c603934d1875044ea7e87ad11ce5234089829926a210b442f92dd25da328c35286330cc2152c4628c6b17a236146bd8dab190636741418081021e21f407684e314f6253c09e4c6b86b6449488f8bc7178a50b45e648c599ba334c6688ce12b1a318242fc11326ce0fe4089935126ce52343d687991e66556c4628bd11b0a0a0c343810f2ae9216e42f88cf10b5231646287ab01121d1c9a8835b222649a45e2878118d52316799936726a233441ca8cdd2a662314635c443224923163fa878124d9170621b8ccc8227170447388f1118a044c40183f910dd044e46292a12ab6044a462c5c10f560224462874711ce23c41fc880510dd17063d387ab01121704542835b16822d149b64a8595562a9c36b45c195d62bbc9b64113a91a1e9c3d587ad01121e6479989030b822bac6698bb115de044c6348ceb150a199c8428cd08b830a149558f33247e28e453f890307ba1704aaa835b22262f2c5ecc82710b917067998285255648fc51c890307ba4da42e0835b17b117065558aa72a6a2efa089d48d050a1eb49558f33247e28d44f989030d021e9c3d5833d0112239c3cc88f115d633746698bb115de338465a86d70902237c66b88271a3e333408983d506f310dc22b4113822a164c142923f147229fc476879911e2170408987ef06f21fb246fc5b30c012316950955b291a239c4789533260e2314408886a918b1e9c3d5808911da239c46f8aeb15de1b5c40484431189237e7998903269a1eb495583dd11be2f44a608c8291bf0f74142923f147229fc4b08903269a23b4473879906b6444c88f8bc710be21740c1864d0fde237c0eb88c504be31aa983d2a12a66239c478930707f221ca983d48d050a1eb495588e71e66240c91f8a39146e29fc53a9565260e0f74aaf8d971b561fd465f53079e66240ca46828519ba335c67088270c961fd442a82030f760f549838456aacb0a143d692ab1e6648fc51c8a7f12061e9c3d5833d01121e64ab283dd26d2557c6a48bd11b0a36ac87a810f0c961204865555fa24a444caaf5565850a4aac91f8a3513e6240c2fb8aeb19ba334c5d88aef196a1b5c24089d71372332c67b87eb285e4bcaaadc7a701121e42aaacbd11b2e02046794bd996822d145ec95358dae16cc97252aba64a56141ad92aaa91b523461b52a1aace368a799d2a11b510f2679983c8aa6755946c6552f80260b72a73c8ff29cd53f64738a26a9cf193c34954e58c92192c6bf46b78d6e1a52a68c51f20b5259630389650c01533606b8336a94f18c41368608a93f0a140d690e0a8d74ca43ad516183664582a23d4a71a194586241883122c150ce0d694329f830be41708fc0a86723fc662512b90a24942874d0e9225550be1f28ccaa2cb0bdc89a512ba2560b848b250e985f20bb487450ed860a0bac17b90ec845f060c11753f58cd650ca9dad4f310b14df620d8334a47f240c34d51f99b1e356c32681fd276a1a528c3d32b0d2943869f48694a10f0dbc9794f4f838a0f4a635c2850d0210b421d8bc103fa1d6c4b389f3125e14bc0d681af09023d3c5df4a1fa1c20be4843408991ce289c0448a1f186d02264738089144f0fdc9ce4089943e02243ba88e7144e4d1c04c83f52a85289ea4683f508ae4d9c2168437088611046354a1f81121e4c50f9351230e022250fd1f90112239c5138a1f1b4602249be83f511ce48fa9dbcd49264a1dac6d4537d8f5a287c04486ef0dce074c8fc937d17b14da60d6896114fe07641828bec97b32f446a493251b5233745dac0810ed5287e04491f911ce287c513d3f528f9287e04486ef0dce074c8fc877511ce1e643d68a2727ea287a574cda507b6351a50fd2a1143e336a513d3b70f5a47e404486f30dce1dd44738ae907aa115c2168437088611045da8325063e01d415e8a270ae61f145f9855b25f62f62513d3690ed62f4c6ad8dad144e32129b4cbbf1a9a34e45138c72976b51e49504ae9a76e1eb48fc80890de61b9c3ba879915d215cc5f9855b143e2ed45ec83f526d2460a574d3b70f5a0cf48fc80890eea239c3cc8ae927eb0fd491f4ae9a542287c6698113850a241434d8a3513e61a045d88ae915da332c634810f196a112c0d68ea920de24bc089805f28c201f40ae80cb122d4ede044937d91ce) (ReplayFast.packedGroup 6 0x10b448287d30c9a060c9d38a39146e2584994875b046207f412d81d5086e233e0998bc08fa731c41ac8bac8f571ea43d28a848bf3044ca3e8a5d0bf118561f6845d04ce4aaa2fcc11311ce51f4a2c90d3237e0a1416891dd0bf2044c16888e728fa516486991dd11e20fb422e845704ce0a2c21683cf088610dc1c4838723a61fd499e90df10fe060c63a45f9a05e0f6c41482030c2e474a2d9cd270a5f0d645e042d19a5a0d645e4411381320b44044811311ce275c6288bd116822d149b687ad1b0a1eac47388f10fa6368c2978da9100617e460d886b1b2e0fcc38e8743035e35246b588310ab2020c4ed452f8fa6368c5e882830f5a3614087868716822d149b687a711ce1e64675852f1b2e06bc41392ed19061e446bd810311b6154c0768e911b5623ec624865b1a9241d44a7866113ea24cc5248d9d0c2a14b2297c7ad1b0a1a1c473879911e230042d986051a921804133844b1052120435092c125ba19842a58dab1b3a14bc47d887d28d91f4e5e8828316822d149b687ad1b0a1eac473879911e24c943e988030bf2365c0d788cf144235aa467c10f0906234429785fb13e6233c99745f99006239c47885f914431d0c43547d38f5a4c945e8828316822d149b688f11b52240c91f8a391442365c3e98d4907b6253a510c7ad1b0a4c945e8810f0f320a0c6d4923f146a27cc297848116822d149b688f111bd275e51089d69a7f0ddc2134ceb87aa4d9a624c8f10fa5275e1688da30112044c4eb87ad264a12442c78c4898d319340c1869527ce07524ebcda31b1a2d045a2936d11ce275c628d459186d275e3d68d85264a2f4408787991b520a1c481869b146a27cc2978a3914fe23c44eb8d97144e0f6c3e98d4893af36a4481932517a20b7c19e85f7180235249db906f0106275a624c477240d311614c820498671eec90c4c31a0be4c7490148db99d6236a617c20903611f4e1f387d2929f29fc4a787ef197d300616481c525ca1fac1e942d185a2288652e81128fa70b243e949fb900621ba4fbc3912201258e02381a490db067c0f847d386e60f322fcc5b30c0a18040e184ac8a4b11b42348600891f07141e992e5077f0aa423687eb0dad0b4608987ab0f5a239c3cc88f128b22cb416884b3077e360c6a38557091e0ae41028403179e099c1348457021e27dc30391611b29123e61a8d471b4a2ba4395890117da2a0c4b18c0329850efe16884b302262cb447394590f561eb43cc856d077e0ae4102840304ce09a422b89f7091e30b46128ba7021e50a48b08c30891f239c2018457040a0a2c13d82b9120a15b434087990d3628e451a8961143627cc2478c450a4a020ca7081d5088610dc3e98d811b1217e46a947d3889628e450d868128aa043c3a78c7e8a4b2f1c5df94551795123e102826728510efe16884b311ce044ca2c87ab0f5a02243a283bf0952123c6168c3918621cac624448f896615b459683f5268e11742c7828b24a248a439584b918010efe3d582d10966044c47387ad11e20fd422b845d04ce09a44fd42d191ce044c3d688f10a4a0efc1688403091e1f4c6b4448f920a044c5968681040a09ec3d387ab01121a6c51a848f11ce100c22b8799088610dc2488d651ade353c2fcc8311a3d124620188e0891f34ec58d8b1f0e861b5c402886c85a30efc3d68113165a239ca2c82d1186a360c6a38da5188a530c480882908961a1c4739459186a1e64087828307ea115c2208443086e32046d38d5710fe07f49cb42d1877e1eb40898525165a239ca2c82df067a1e6434089051442366461c8d871a9606bc142844b10621a6c51c8a35143626d452385f90bf6164c248848f185e2f4ca80934707aa0b42617c68111da1e640878c69125e138430a81f70c62367a510c099120a0efc3d681130a4a2cb4473945914421a044768799185a30945d38c31089606cc4148287021e1a6c6348a39146a138450d8a47125e17e430a81f70b2618c46194a21920a0efc3d681130a4a2cb447382850d3628e453f8c2f08ae11741328a21050a1a6c51e868111da1e6469f8d43177e04544138c690b2613843188d450c22292c22484371a7130be1fa8112965b0fb4a6282c925910efe3d6811311ce1eac47883bf040a100c133826908ae23844fdc60713ef12b400e82cb18a1238647388f10fa71d0c43943bf877e23c4089903b0f5a1494473945901122cb461c8da51a9624143e985b30c0a099c42fc3f508b91f4e0d682851b1e1f4c1ea845708ba10b41458437190a060c8fc47d39b1e444c9fe8c84877f1eb40898525108e0efa292c54b0fa635a46c1855f0a4a2f3a3e9c54b0ab615cc6b08bc70a4b02bc99043bf822623c481d88e728b21eb429287d3186a360c6a38ae9298620a40d6844b0d0e24044768799021e0a0c65a89f513f627dc4da897111c20efc0fb841106ca355c21b84268fa714940448113165a23c481d87ad01321a0448088e728b21e64478885f0b6618140d3826d0fa630b46128ba7089620a4143810f196a432c4fd89f70c6625c447093110c1e30ca42fc9010fa630b46178ba723fa217a3e9c901050a1a6c51c8a3514fe27cc3e983f514430f6c4d8d06f0ed652c45f647d3977e32d469f4525920202240898b2d11e240ec2fb88e728b20b7c19e848113ae149461a8d4715d2237c414913b136229f442c87d31b4e)))) (q (q (ReplayFast.packedGroup 6 0x192c86553b584da09cc07081b6a0970a1c82546d58ca623fc36a53a98fea192c60e504b81da1944a0a4fd5a09604cc7ea53a780be0b1a99ec65928554c5e47d9316a65f1e0468649fb93f6523a992c66d118d154e2a98e38a64346f4895d12b24a94a5694a8698a62306dc0f9530f82ee1712983c66311854b26523889910a931ae1b78c6b084d1bee02f86faa58b00fc05a50cb91fe432a4dcc8f113722342013c019004e03fa955c759278d43de7ff90f723794a2e3e292fa9f3f1f447cf524591da23c4a5346b783fa1ada205c40b148d48fe3299446a3fb22eca9051f98dde1e328eec297023e160c0a943d1862a0c2c1e84195832a12f24a4c2851291475e01e90b68b7f207440485bea3a71c44258515fa2be18c28c1c7812879458608f8542a2bf18bc2dc867ca2971c040744937806e24da493c037124e0ab288fc06f11e911be23787c50f8249a2880cedb0b0d3fa67f49206a1ef0744867506f8e2212a281dc26728252f2e1338bcaa05f1c0c8af4d9d8502561a30ac6e70c2923d647688f511ce36727fac7690a0d3ebe06880cf04f13d2602785e127d901b603684ac9e0f03449834d018ca23402748c0db04f136769c682dc9b1308cc0824d6584ca5292635c26d079d312601281a489230f6c2484c4591f6193c9f84c1584ce31224fdd28b1a1926c608f80af2ad1267e1fa845692db347c51a48e18ca649140fa47af87ea26c2384d4f310b915be2219350892323ec13e81830fea35921a1c66d19450aee1ed89b083ef447c641411387f24d9a07ec34305820d0c07e82b901fa07dc2488d6b11c230dc5a28b41022634cc1a1808911ce23c466e9347057636143d487a50e9231ac36b42bb87e2352415f81ad010e0a5422688e70f321a1c08b82bb1b463054350896d1af6320c330827d1d22367215dc5551fe903f60fb849111c22d145a081130686022447388f128fa100c07e87a90f4a27ec36b40fd9ad62f446228da30ade30dc10282670806020c69988e70f3223c46c2858f01fa35246c48d9710e63ffc3038709289d03f6622858f1ad62f446d1856f186e08141338403010623b447a88e711e23d241e8938d0f5e0aec3b08fff01fa02d402293151af512464cf84909d23138c0ff8f0689230d0c089849128f92386470899f933e0d0a470c1f71b1a30dc1a1811311ce51f45e88205188a100c1458da308ae320c2168e6711c235aa733c64d03060a0c041856f0d2a31a451b825b28d5367e01084ac9b3302c44364d89822e15548b04d87a58a2fb2543c3f726cd2a1615282a306390d0ea7e8342943f0bdc7df4343950a07dc6d48343143e11049a84a1f8686239c14c8a1f150e0d0c9b381f70226239c1fa83e51a6636aca3e8cdd1a9223eca0782bf1ad642145464d65835a354e41493b4943f0d0c9b3811307ea51f4a8d81f706864d9c9a88d8d07ea337404487d31906060c6d587f5072a0e4c1c88a1e9a8b55242194d43a66a041c021815083830f3c1e681c1263d34be9ec842699d7084419b4343950a0d0c0fb8da8868707dc1a18da298a356244994bcb84e605521a1c8e717960a5422d934703ee0d0c481828507aa3524a8d83f5088236ac66e8c830ca64da451c93f08687239c1a18bca989309cc0a94c018ca235ea4d8c285247e4ea44d84bcb83ee2f2c6d449c39386105a5e5c1f71b4607dc5e88bcb11ce115c22e828b04f6240c0fb8c009363240c4d84c01885a2cfc5a1914b19052f2e1fa811328f92a160fb8c3690db0fec4364231904e347a0fbc11303ee08c4473934707ea0fdcaa149d7902e306a46dc81110dd183e0c190b6846308c44cf81f68bf30a14101423183ee044c4739347046207dca8d860f11ce07dc9a383d50bf2044c3cc83f511b62a14a0789d723ae1e042b190f68c1f239c0fb829508b6110447381f7268e044c307823187ea08c2307c8e703ee0a5422d934707aa17e408987991202546c1fa84370c1e253c46d8681050a194c9f88a39146a2a149b488291a3e3332542cd2506ae332a510c7610f1d0826104843d06de109a4fac2a505520f324edd3a910b5275e66883571a55253e630835718e1236e67083571a6d1f4e38487468f57301421781fd29e9185638487448c1f336c1ab8d308bf307dc47383428b671d843c8434387ca4d1a118cd3506ae337a0fbc11311ce51f40fb8231080623c440b886e83ef08c408988e728fa5164869879923ba24043d591bf0b661a0414285f90fa6209c0d78615205e112c1ed88db129e29243e2857314722a345f68bbd27e22a0c1a1863304c607dc30793111799185608988e728fa1eac2d988f10c2917e608991dd0f5616cc36386cd0f5e46fc11888e728fa516486988f10bf240bc46d856d1f5e26e624f88de8bf317e43d5c1130f551f4e697835917951eae52e947c8b67044c8ee890111ce51f4a2c90d3011223c48df82850f561a6c51a89bf11b640bc1f6845d08ae099c14583cf0fa60d94221843723a630142d948db850a240434d8a3914fe51f41ed8829230601d44dc82bd07ea52bc42e47ab8ab615cc3d58bc691a31ea473345f98226239ca3e9459237e0fb422e845705161f4ca3e83ed25e60d9486991dd050a240422191d30ca64fc451a89bf180a10dc2d942d186b2349a118c11311ce51f4a2c90d305a217e41028403188a09ec1458457237e) (q (ReplayFast.packedGroup 6 0x11dc96b80150b9256a46f286330a3657342f855a980c23a745098c511d91379607186830d0a1a04ad48de51bd2379c2d886611ead56a6ad48e831d863b3428895bb1d7d4c369868e9cabb312549d58e9cabaf04d42bb55d38f221d9479c55cf8d0e1a043e281370af9572e3438683019a1d7c27c55b58d0e1a0c34286811c9e127c71b55b3867a4b6aad3c669096612ec78b8e21a06e39e2334cf711e2e1bc43348f6b0dd63d9c25986f90db212ecad38e212b9e3d4c2e485d91e723d842878a29ab6a28a4ade55a78f7212ec25a84b30df21b64ad395cb1d92573c23a8e791e563d4c03485c90bb23d8474985192b7a00ec51795b2ab9f528c73c55cb8df21b64710c33b0f9e12cc23c85c91c423b22ad3c4bb096a12cc37c86d928ca172476495cb0f9e388674e95a7142628242f3898514de388475655cb8d761af498994651ea616c473c92491e55569ead38f609c4300f471055a78a321972503c7b90d0e1a042ba8c51140d278e34386810a1e56d42ba89ff13c519a678b8f710cd2572aabec90d2af919a636c86bd0df2573c33495d29c93125479546698f72012c76482f92b4e1a1c34085750afa1464287812b1ec23ce406a931324de03fc3348f530cca090472485cf1d59575603484c50171574e3788f6aaba3007c0d255cfab9e1be476455cfab523a4aae6cde50b62379aae5cf170dd63d9aad4c6870d021f1427b81372b51569ead382aeab93282474e44f38d0e1a0c27955c784825122ae2c06909a956f634186812b793a7634186850f9e169a710ce211449197634186850f9e172c32e8e9d0b4d19763418681113e172c32e55c381aa00baae0c0d11f5e4bac0a292c4ab7f034c01755bd913e1972addc76521f93fde34386850d02152c2be812b01fe3fdc72855b9a75616a2adbc6f908f5023e180808eab6b1a1c341875709e112563438685092913ce06384f2ab671a1c340898114064a0c2bd82df025602daad8c2250cbd16a6341868502c216a2ad7c4f314534ad451455ad8d0e1a0c34286811c3a380470a92d70d3e127c1338602ab57016424b4e638d061a045068a2d1cc61972ad4c57d2b4f28044bf55a58fb20daaad1c90b08ad5686019808aab3f14c42609592ab3b25ec27a549b93b231464c284f48bf7419ca4d85fa82bb2284370878282b705740ad815f18a13a9602180671d4926c614a89b0ab3720e447b55998ae62ed27c9c28301023e4a4d1c0df1345564e0399592ab2f09a42a35273a4e60b72acac6cf0d821e52ac9c719095953fe41f8606883f107ca7f4dd58dca3752968c28301024b42ac7c78b2b1e141a3f1c7e70fc623daac8c6f108f5563e090834eab1b1764a1c47f789ee0be43fb55898fba1f6c47b4835906a20cc36b5587921e0fe49f255858b220292ac1c3ff07f61d32336c66d0d3955f641b886aaaeb127c9bf82730a8d55ce24f84dcaad3243c9a35565920a5592ab3c4fd0a91559614385730d35024641b8606811f0244000808eaabf1c5447b4d9f9b3e1d32aadc6f908f941be10e83510f5a41ba981c7e9005e4f440338350a2930b8417a91489d7b17d475e85ee9b3f0c74594c70f0e892c96395885c94db1b2c6cf49f9964a2ca4017406d8d8e01b24e5c04f08f124f622083f71279001e0038f6883170a4c48692c0830b062c002818490fb1b9c362876310c61d1a172c29b05ca015c98182ac8c870bdcaa5461980b21eec36d83050e0212e4a98452d89c61e7447e87810c8621f43e48a6d139627e430c825d0a591f3648a87cd0cf95556378878ca0af11a482b52fd8dc24bf2887c039221d515648494548c2f242c30b507387b641ca46fc83b11bd51763d1945caa971b8c9934e9ba3a23a6aaa4c90d281d4fd644393f48f87210c3e14fb98e323ee2610c46918414c56150954a835306b40d451b7982a36e28d8d15505c6446282bc7110dad33fe98a8cff0a3a143c82b5049a36e46c428e9048aa730a5c351553585d20c0c8b3527d802e007c05c520580864e026b8cd711af2156c6bd4cffa0c214449024cfd99b6334c6658cdf18263aa466e4cfb99fe33f42b38cfa8aab54d493e8e390aaa3812010c019004202e20fcc2bf03f154d693e8e251c7349f42b0854d1c7154ce3789036aa0323b4478860904da18b2a60c6450ca2391aa39d4c128e524ae14b8583125553f608e814ca9f7471c1769146a9eb1c4c16b54f3a38e0c147eb54e18bb23b52880c151131240ec880504f920a413c34c54c58dda1f4aa61cccb19b6304c3b58cdea98353ec66950698a3a143c83450e1850a43829d9d3b31bd502f605e8f8ea1db0a5422193849f831bc42d94fa9a1da3f047d4492785ee249a1e1c3af07860eb2a58c6df0dc64882a23c2e5288d52be00b9538a94f1f3c3ff542985ca50a2a52cfd722120b948a35277a4ee37a2a46d48d0ac215b45b8548d96de158c5cc546d8f4a4c4c8b0546ba28e471c1798fd69bdf153c6f754558cda1a8aa27cb030ada2c1aa23c057126d50a602b9428a8571b8c36d913491b7239c47888daa8531b8c49b5415a16e07448d9530f8fd64c3a951c03d2545504e47885250c0216ec9b646b785021ada9fcc63b1c1949de93b8dfaa767156c6f043bd90520ef203fc07f03b133ae9d98ceb27114fde1338273029d4fa6234846709ad4f6697792f9291d457e107915ea76f) (ReplayFast.packedGroup 6 0x2dfc5be86070122129447288eb0aea38ec3fa8e3d1c064b3430d866b1c0e02c43a352cd8d0e1a045fe8f710cd2188c9618e3b0fea38f470186851c6a16f446388c3088e1d949dd80b11c0d4b0e343868116fe2df43428e35098a011446f93ec99db1fd471d48df8b62237c659860311d620fc13687970dae140431846238cd21a1c34086231bda33b478b90371e5612dc73c4ced99da11fc9614ced8c4619a467684ac9bf72f7c6fd856b1bd14b1e46885410a8e13ec13994ff0dad188e501862317fa16c4334911e8c47188c50152c38e1a3d9a676c0130cb9330e136827319da18c2311cbfd0a9637dc31188f111da14e466186048c47152c6fb84a708d22ff433486231bca006432ec47b1e2d188e23f8f670a9637dc31185ff0cfe23dc253865c9077243c3a2465d921e19a43a246238a9637dc253846917fa19a4340860511d620ec71b92b709f61b5c5b38be70a9637dc25386690c0a2ff427e84fb11d638dc41b84691ee21a043a5857500322dbc23d8565156a4b0c10586231aca17b40558b870cba398a961c67f248b0a5413c4e3784de14ec3184df78c06180413988f10a8d1c261ed87089bcf0f6c966466d921219b25fec54b0d4a38da5f3c47f1ecd2f7671b854b0d0650345f38df717ba379a5f3d24517fa158c5f352458aca15c470f4bdd8ad62f7288fc4771e2d38de340868313fe1a0434186871c6e152cada950f1b6e1a1472790f51b8e387472c856b17f6047c2a388f128da181c9fb911f015e346415f8edc9fef110c22d4f49a56e3c9e08f8bfb1e23159470e4e639cc63c4277fc5410a8623c477ac2730c113b062b58e169d13221c3184e638b9e3a82710c5410a8623b4a5d4e158c5218ac47694c69c130854a2d4e078d021a1c65785c9189a060c7848ea10a2206940238e889bff2d9c55a856516dd37f692285409bcb222c44786d69893174478d470991ba096413088d30e1124ae043892a9457047c2a34a0b809e11f2495c3dd1255281e02c8e9d2756125a501c6850d02385c6f985631ca1280633f955e93ff37d44fece1d0ac639624f1c9852a95037606e85089257237412c826111a64b3a3f6c8f10a72182232ec57d0aea1e5c0d2860902d61c343f686d68afb006401581a48af700546244577a91a2d9a2bac70b10761b5a23fc5770f721c7433486870d02152c2bd89ff13c615f432e8f6108fe12544e98a010aea14744958f1688ff3c1479385d908fe11dc02284dc8cbb27fc3dc86870d0214642ba89fd25663794795457d8af627fc7b885771e2e19742be8f6093ff12d4795457b9ee215dc2bd8f1713fe3d8432ec5190cba3d4a4ffc57b0cd215f425984bb1c4115f62bb87b90cd23dc4343868113c63d4c79c93f31d5a173c74e8a0b141227fc53785750afa4bf428e812b1dfe3a4c122804b01aa03fa2bdc5770cd23c5c2bd85190a3a3d84495ca031d2515ee6fe8f170cd215ec749892b1ec2280e2ec927092573dc42bb8f1700961ee433486870d0237fc51589ff0aea12cc23d457b9bfa3dc42bb8f170f7219a43438681125639e496185c90bb23d84ade8a2b13fe04dc2bd492b9ee215dc78b87b90cd212ec503892b13c63b245018f3900a228bc6ff8f610bb211fa6ffd5a92b7937f678b86691e91379625a849496db1254739492b8d0e1a044954b6989e608944f38a2f0cbd24ae25d95d68aef569c78b8f6b0aee24aca568e9292573dc4334892b27e617642e48b6d0dba3a4c7568f5325a61f3c74e8161098a284c5048e7912b626bc4c28a6f006a13d49aa8ec91dea0e441bf8eff1dda4ba476094a69257172423386691ee2152c4958045206e13147b08e931e5612544ea89d3254e28044f28e9d1ea62da4a8795091dca572c79c92c701aa16c43e28ff696d3152c5b4850d29e23ce25b4c6870d062da470049b9824e00ba495c4670e3a19a47b886850d02152c7b08e931cf2012c96984dd12561784a65850d1e724b1c06a8f8f0b7216c4251802f171a544c34f829701fd24ae2e485f11ea61f3c74e8a1314122614537892b09ea3b22495c39726aa3bd22bbd5a71e2e3dac38e86691ee21a1c340854b137224ac0288ed508f6172426e8de51ec239e428d9573026a17842bb8f532b9227f26f2ced50b923dc42ec8f531d3a282c4ff95ce9373119c3348f71008a40dc9f684c50b9237944dc8f610bb22db679595d91ea526e633486870d061a14340854b0c66146c2f88b6916da380470a8e1d1372565c34f4b698d0e1a1434085b70b622da470b8dff0d3e2344acb4de58cd201149f685c91ee2152c9f98de492573c5c7b586691ee2152c49593f31f6217246f2c5e11ec2146cad68de51cc63a747a94de58ec61d94314492bab4e3c5c7b58de50e3a3dc4ab9892b0b9239e47b08ec90bb213d49868f5292571c74ad38f171ed63794ab9866927da50e44958511002a152c6fe8f8f1e7137f63428681093e1a946ca492b81c63dc434386850d0237f470b8dff125604dc5f24dfd8d0e1a0c340849f1c0637f47008f610cc638243fa957d1c0d55ce23386691ee21a1c342854b0c66146ca6594392b52382cab98dfcab53174475654cb8d0e1a0c34286810be256a4add8b691c2e37fc70a869d094216dca6595cd8eca1b5aaddc6870d06127c2d88e00ab531a0c34295cc9bcb1c743348f710d061a142a584dd08f6))) (q (ReplayFast.packedGroup 6 0x38542ef84f0894350d401386810d0a390c42b88dd1ca2385c2508897171a2e3c3418e4f037e19fc27d853923f226e437a95890dad237634086851ca2385c2b58bf5023e1e0444b86831c9e06fc2a591610a8e13ec47691f913723dd42ef865b1ffa32da250c6810d0a152c3d48e170ac615ac6f98bf5094228aa453cde50dae13ec3174857a86a1a1434080271c861a0c7278e170cce39540df85e50c662e345c787ef11b2234c72887810ac615ac4538df317ea2a3c08f8a7f09e213ec4d88d1510ae394c4018813106a23448e6862090af2374469872d10ae0f549a3492b8e6224aa490c7dd0fbe3ff2449c7811ed516f610a8893084d1016202829108b1009e01394350d0a1a046ca453f8e1a4922013c54b004e09a4139811f0a7e16f496086830d022fec72d89211e2237d2490c83726fd16f62a586810d0606fc013853f0b7a24846fa849f025236dc08f8bfb04d209bc33f8acd278637dc87a92731b8e36f476e8c8d057e02c468c4acd8b9206fc3f788dd0d06096413088d30d02314c5668dc707b604e43e34acd8fde33dc98792f307aa0f9c3e380811a31248629f80270b7a1a0c3408f268b7b009c13489208a7f009c134854b2582009c33f81bf0a7e562408f86810a96189455a854108d616f46ff85bb258d16f6013853f0c4a2b342a58ab50a82186c27d883f037e1a045af85bd0dea1ba426a4b5f8b922c0a5aac46b037e152c55792c6960706fc7b0851b1e2e3a4c37a93ee959b14fc2a580270c4a37dc55ac8eb0bfa38da312c11f04e619fc2a588f70c4a11a4253853b093e1a046ff8de50a023d646f446258c1218942a0453f804e09cc478853f0c0d2abe24786f513711b4e36186d3103d26e64dc8f1a940f2edc2b58d1a8c4319fc4dc88f70c423c6a278c54b256e13c42808a211e4126e628c8f2092cb1bd423e80190dad1f2e374881e8cd31ea425385468cc73c7c25a8f04804f06fc34186850d02152c013866311e21e943d686690f961f843ef8df70c0a127c29c8267258237d472c85631e723d4c77681650b5e28344f295cb09e63b946088e928cd323c43d285c9037e259424f8f170dea11f400c90568cc7009c2a58547093e2f72311c6f508ed123e23586ef2b99009e013854b0b76123a2dec46b0fbe186c36b869d16dd123e2a3849f0b92447a013c5bb037e152c24787df11e214943d287a9004e1b5a2ddc1bf0aeb1bd478b4501837e1bbc37a84f11e41123e4788df70c0a14e466140278f4a1ea447885c90a960064152848f0a024fb42ba869d281a50dc9608663004e099c51086070a7233fa2bac2a50f5a1ea447881bf0d02152c5cc8b5516be15dc2b5849f297e135455a84d7159a02bc98c8b0307ae0afc76b45018d02152c280826725822dba280c8f10d024dfc2a58b6f16e22d8ca068571155d13c62878f08894b239c472957488ff1b1c36584a7258d06fea1a8f17037e188c5fe86690d0a1a042a58467094a11fc278849f09462e3472185b90b6e11c401788d109fa048c95b44f188ce1a1434084f1171a390c2dc85b708e217644688e210a8e13f44dc44f18b7616c45c392c688ff129431184b308fe3dc4343868509e23d9c2618e791ea6281c79544f189a23d9a252c4a51ee219a45fe81bf09e2119c311847f0a963d9c261854122c2150c478850104e64dfc34286811d823942280c6850d022ad45fa849f0b764b1a252cf710cd22ff40df84f10a9612949f98e1489e317249f6804f2b523d8430d84a59d5a173c7a941bf8c462ff423f86690d0e1a14340854b1c6a2df45bf81bf1e2e16f45f384f124e21292278cf170c462f9c26186870d0219a423f8bfd0d0a38d45be8b7f037e140425986831bca15d42dd86d70ea23cac73c8f3900b2125c4e989e509e2572c2878ee50ece3daa384c04f27d915d6318826d0aea180a280cf170d0e1a045bf8b7d0d0a38d43118bfd08fe19a42808e2f0b7b11c446f857589863d9a107c20f005d140623f8f670cd23c5c2e493ef037e1a1c3408b7f16fa1a1471a862317fa3dc42a58575094a500428044a58d0a1a043438e35094a4f0c39d93f7189a343c5f780811cf115d633486231e2e130c2e493ef037e1a1c34086851c6a152c30193f717de39e409a8e928a0316f42dd861b0dae1404017804f038756a47b041bf8d0e1a045bf8b7d0d0a38d43118bfd08fe19a496181bf0b6217cc02088df09963c7a0dfcf710cd211fc5fe862325861a1c3408b7f16fa1a1471a867f1c5e3d9c8ea8caf0386180c3008e6304da099c0df85750c621404a5541c38d0a1a043438e3517fa16f47178f710cd2188c9618b7d0cfe152c87a84d51b8a32bc0e180a7015201046268d0f280e56a48aa83d71ec20afc30d8db51c0e504c71e87f51c76218c77841c39ee219a45fe86230d0e1a04717847f2586152c26a8caf0d0a38d487a8dc50b762dfc5be92cd04da06ec3cb8c4d0386312431785010dae1cdc3848e3a995f1a1c3408b7f16fa221c6f28e3d0e6e33b20e1c6850d021a1c71a8b7f16fa38bc96687970376070c139826d1ee219a45fe86232586152c26a85bb0b7a186c7038e3d0fea38ec39b87430dae02cc65780f91c0633fc3b380e0995f1a1c3408c4d1c5e32bc0d281831d41381e5fe86870d0219ac7038e02a59b3dc43348bfd0c464b0c2a584d50d0a1a043438e350b7a) (q (ReplayFast.packedGroup 6 0x464268ad0fb0e6243e2660c0591a2a46b223ac6f5235a01e428f847523461b0e2ec91a688eb119c03c84750d86330401780530df2172468ad0ff081f05842328039053626cc861840f12f5330603c86f50df2172428b851f1982465c0ac85090c1643fc8d689b312f6282431091a2998317642dc8509233101e603c801727da1bac35e8479004a330476a851701ce33b667691a881cf14748cf40798a3a467c0738d1500f2330476a84cd098246a401c90ff234634fc8c84079998201d476a817b0eea038ca0284770c4611e403c91a29a2b345428b851f1a3136de28f91a69b6b1334a0240e79a2a145c28f8d1919823b5401c851d21fe467c8d1829b08ca05842e791ad0c46330c26084f501ce464269fc29b09ea11940b080e780b20b0c4bd80e7122534668cb8cb7234d34566608ed50d9a1afc9f68477002a147428b8cc3233e33b6260919121fe465c283949b0a521c9a661d19f099a46a2660cfd30a3a36fc8cf4cb78c361712657c2c906a12c964138b24992710046314c8d83fa10bc1164a958c8e2a52202c90f08090b0e17f82c294c71b8c170833f0f82298a3c6c6e70f19267e3469486905f10dc4cf482b8fca0dea0fac9bf0ca621fc0fe948f085e347c68692e303ea20ac41792a4989b1bcc1924c498bca1bd49f645ff8bfe12c260ec1611f2e1aa48164bfd8eae143c3c44bfb889606b44b845d7a7e2175c50b8a3697eb0bbc179885c97cf223469f4bdd8ad2412a5dbc29507752e5647e932e97270f9422a4b8d8876116a5c3c43716ff0fd422a4b7d8666035c7484b7187f22dbe408887096c70fc441c887296bf23ec15f8e5696ab146c28c906096070594ad24acda44214749054ab58e721cfc36b4aafa04609e2547c6cb0d861d1253ec6d3074d05b6292860504f205b460b4a038dce26e43c64a01a40e147482d49ff93fe41a491d851720d527fe92990790a22490a4feccc11b5126e636286bd0e8d26c636486c10e8d259636586c30e8d245e36286bd0e892376972928e916f43d47dc87c291270dc41e54857816207c240cc9170589204e01c822301e9202e38187328e6314c4283425592061cc41ec82bf17da3e5453e825526d5201e3ac87888fdb328470986531c1d1a7e026933a8cff0144adb466982661862331c5671b0519763728dd3294d18960b085cf0c431f3c2d645fd8db60be43dd87be8b77194c1408c1c8aef082c1468665049515d641b86008a7b204c40186d68a770a54a854501850245aa278c3f526a512a61c492f2894b1c3425440278a961a943438681004e360a107c213041d11fe01f95c2837f0e3421340278b76009c472853b0a4a152c252850109e206fc473868108fe15dc36b84fb256e047c7ac8dfa8a7716ec34285010d022e345c784f1037e009c473854b1c2e39442b5856317ea37cc08f8c928a730a5422a44f1804e1a0c34286810a9650d472784f1094a37d2278d4350d061a044fe44a1852e1a7a0dfc02712221a0427886830a96009c47288e7037e1f7c3428e4f0942127c6fa86cd1c3a15945fd811f256e4c4c472854b182a1812278c1bf0fbe009c47388e30a9614ec2788539160614f401388e3037e1f7c278862d04da239434286810c0a385a29ec0270a96238c0df87df09e218b4132869e8a73202c0df44f1837e202c01381bf116e13c428085388a77150471b92b68a731a143408e511caa1afc3668e170f1a224a280c911004d13c601381bf0fbe239c472854b0942127c0df86231e2d128677a8546804f06fc2a58027286a1284278853b0fbe1f6c29c85011986181229cc1bf0a761f7c250867f0a96562429c8df68a7716ec2a584a10a7615d4a1a80270cfe1a0429e8b870b6237dc24f85768aeb11b423584691bf914f6468847f258e379436b84fb256e2ad447b453b89e250d40138501837e1a0c3408e470bca3c5a278c4a1286a1a0c34084f10a02127c4ff4501894206fc2a585010fbe37da280c54b0d0650d434084f1172a2e4c25080271c8e14ec468854704e614040df8df729fe177c24789b91c3914ee0df86830d02152c37a86e90cc613546fa4501a86a1a0434184f117262e5425081bf0a96140429d8eff0a821f7c468453ba86a13c434180270d02391c0df880b286a13c428086810d062e4c5ca88d10a75140634186810a02387229dc68109e250d434184a1093e37d42a58f4889e31284a1a81bf0a9613c470a8e2108da1f7c2d885fd093e129c29d8625256d14ee0df87a512ca3c5a278c4a1286a009c0df867f0d0213c4137853d0a76562431288eb107e18b42d88b8716aa383a278c4fb094250d40df86810a9619a427888eb11da1f744438547093e15d400c86c316de11ec3ca86208aeb11ac2ba81be89e3152c250866908d650d401381bf0cfe1a04278865d093e151ca8085b10c4e2e1c7078aaf114d197633f81bf094213c42a5866909f611ac32e85758aea1b5a32ec0190d861972278c7df0c5a09b43f69588894350d401381bf0d061a14340854b1c9e2e3c5c68e4310ae128472a8807110e206446894c909f61b5c2788a010a8d13c63408685286a2e3c5c680271c8606fc2508e551032201c3418e4f0a96215c44388d1299213ec36b867f04de14ec31690e31406177c26a44a1a86a1a143408e51112e215c0138e430d06393c0df854b1c2e15ac5fa811f0942) (ReplayFast.packedGroup 6 0xca4262917886530cfc3ac8f1300160ca22bcc4c50992445c259806908d211fc7ed9031260204dc87985790a521e2a512c4c522a9285e06c87bb0db6202c26284b3055e25f494f87330e064552195c51d2079036640584c9098a132c06c832b2416488482f81370f82552c4bf89a106c50cae26284cb01b213240348469007e0cac01782a7142e0d341a58a7b11ce09a4960920b22ae48848bd87c114c62adc2b48b98942f0a9c9059157244245ec3e0833f16b10cae06980d52416455c910917b0fb6298a06cc4c9098a132c51280d9142e0cac237920b01aa034c8b39269230a0cfc3ed8db2942f01a42348a17054631b2195c46f109a24c41958bea81b3285c51284c90996131403484690546010c01780d7019e036467f8d7b1e9634aa512c469142a285c151804327a1285e2659134942b03f41a84931852a054a429c4cb099211ba195c32b24a12136566905e901713142659217098a0bb48aa47db8a1e480a3dfc61b0be51bfe8af867881130d440448a20839b1d9c0e646f78dee439c176911a8def0be417091568d5f09a41a845ff88824dc22f1c11f0232141a2eac0cf256d174e3e8836c886b10c487282ed221510c617c9148881b4334082440b8fbe123a1efd2511016458a1b5c6a51a350da694f930529161cca1afc35f06d2437c1ce91f286d30e8c1cf90ac86bf44e488883a121050cae09b9076815313142659217098a02a48d942e78812553c19541cd8fae0cd406b8350815337ec26484c500d2214490d80a922320a8c021838d073e1bdc8c791d9026245541d981cd2b46115c22a937111c6099464884271b7610bc6e541cd88d20f2c1e68273252623c438a87db0bfe1b5c27f92b68263010c185810681531314428921b1e2e3c54264920710a621341818dfb096601a423486df05ce0da48c782a907120e3c8ec91d7216e28944c887bf12f626044bf87030dfe0cf495789bb134245547dc92db06c60d7c0548371027604dc09883df005e416c0e6847f01a648048bc840d26b50da636f88512436481c1818365055e38544bd897f12fa483c49689a1253e251c356870322aa0d7c1b5815f216e178ca6f92f31a810b9e2628851243613249038853109a12cc1738431231e1b7c428921b1e2e3c54429884d06060abc70a897b12fe25f449689a1253e251c35687030dfe45541af836906d6057c85b85d50742285420591d886bf0ec496d833d06bd10c636f829b098a3c5c78a84c9240e0c0c2598069090211a403a82a907120e3c8ec91d7216e28944c887bf0b9a089c4bd898112fe1abc38186ff067a483c4dd89c9134245547dc92db02ee10c421a836301520ec4017887f02620f7c05f8a49039a05fc498891285cf172436f84c510a2486c264920710a6213418184b300d211a490a8e2124320abc4bf897d260a4a7c03d894724021aac38186ff12ae1e0c8aa905b054a11fc0ac82e7231e0e3c1b891d725b60cf43df42e7855e25ec4968f171e2a385417385d3142e2932710c84723f938560b282af12f625fc49689a12b4a0ec41d9835f2b664552703cfb9251e502497993d29bf7132c26284c91bf537fe30b87929bfb22ec8fc4dfba40e1f1490b4df786060bd489a47f7a09a471c3fb91089ba70f941488e2b18c537160d7915d18dd36f641b88729b6f04741a8433b88f20cec23b452d8aa214b269fc7671811021669f80851762021c5d34085810a020c6094d3f999e2f0c0408c289a33210c7a748dd91ba4f4a68ad02b1bf133b637b81068cd300cc3344cc3934650242824cc181b214d428246c38d8e1afc3a2462185b64dec035834e81cf01040338fcf0626501c05c93cb0e9501e68c7851f00f2039c85289cb0bce469a073c51d233e145c8cb8079214a147c8d389e9099a4fcc2f386bd0d7e1be49cc91a9099e133407384610a2e1c048d191ad21fe3f4c67687cf01be567448c916e81cf01e428e85170a3e039c31086c3081e468423a90a28d87427c23a91928c43466485084758bce272a207d55d0a6211ec0098015279212b203cc079081e039e66080e6881f145c28e8475002a01e423d9197232255748cf407988ea01e401c851d0a2e36dc2ec8621081e43fc33f8cc30d86467426786691fa11b0e38086e108c202fc0b087cf233e465c26780df1fa645bc02c829f2555103e31080791b6e17642308475002a172428e829b136625ec4c08a0914ca345468c81610f9e103c36184930b5534668ce929723493456230870123461b0e37087cf29aa529a310c0791b6e17948d6447580f2147c36180e72346188423a875100f200e428e85170a3e11940b08d1500b2346433f8cc3234e465c36d87010bca1dc48d6916f0f9e0a7c06293c69a3301e42e4851f234e43fc2f2840f235934568c884750a3e145c03c8d3f0c42346468a4d3f8d7a1b1469f84c108f6004c2568531232d34fe8c985e52329345635e86c5098219fc23d90fb00261cc629884ac8c4314748cf84750d7a1cc223ac47500f236dc2ec91a288eb147c8d384750a3a18848cf87319b9a3f4a310c51d233e1cc425980790bca05842e4851d0a2e345402c91ad232e330c28485070e02182c29484992756188268ac731198313048c847318a3a467c03c85c90bca19fc23a847b00c2330428b8d151a32466c39891949a3301e42e48517081e015c8a191972b3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5b43528cfb051e047c0dd81531f5e1a9404f944f0bf905b60dd828f0112047c0a9809f0b6a2edc0158c0f00d211a47d7935f02ea00bc5838af716162bc43959278811300ac2d28069095a1c540448a6d04de303c0dd809f051e05b41fb81ee811301a401584ad0e2a16947d18a6d181e11a4044809f051e06ec9af8175005e3ebc9154089851e24449a886a1011222cc47b475d8aae2864a2e40898376027c14788f72552274444a8089139d1abe2f18cfe8bfb00bc0ba935e8b6b2edc015874c886b34ac66883571af510c63298281287905ce2189581086902a67dc88c481134aa447b8211112900ae015817309962dc2015c173015200ac265890f0b6a17f4a3e8e8701124ce441b886b0a3647e22fec17304d60eea2dacbb702e5146e3b0876311ed0dce903851b20b506760d683db19e105ce054880b19ba05cc8ef802a82e751f4054802b02e6242c07e8351069a09a45c681cc82e702a44058ce10152534c26486a5101612040b98bbb17e6344c68e879d021e0a1c865864f1a1505ce0548069033a0f940b9419d86e602a4a6984c90d4a202c01584c500d201d4240846901fa02241a687e9021204843b3878f0dde17f405394db033a2ec466d8cd319aa0a1c2b9879d276d06760ce85b48bfb304c66d8cd31d52332a1efc6af08b50f0e13382732906116a1b9c0a929a600ac0348e87096105cea6987c323a612c41a88715296d02a62fe875d07be4a3c7dc81730e3200ac2658469273e4e8c1f280a906e61f5c703838910e23cca1b9c3e5054a0f0c22a83a50dde09a41b983608ebb4a3c1f28173251e0dbc2fe93a3273e10dc1d245fd86d24a3a1efc069251e05cc00a80b306d30fa46e9829111ca11721b0d36d0dae1d9c1a7417388d201a426482a50e3221a405180af251e3ee408e820d02e60a549a3934f11ce505ca1192bd14c62372106d493051209e40a980f9252505de41c880e82e700ac0578fb9023a01a438c886927ae05cc01280fd28461f5c106924482e702bc7dc80a300d20a942648469005e03f4866934e80f723fc32989fa806347c417c9110805705dc04c84c9099611bc018802b00f6079c0bb8069008202cc18794d30eba2f4209dcbd12316368a03dc03100560f54264848100ea01ec405871918b605cc09d86a507de0fc45f58da32a1a30dc2ae8dc51b0a127c6cb413b82762faa0b9c03109922f4435285691b4501ee015807b061e337203dc03102ee132c2628a4d02e612cc03d8a0529a60cf42fe83692176488401e928312fe268498283610f0a04dc3a8875718610da61ef83692506000401e90890e06310c789436992fe0da44be45fd804a0dac2fe83df0a1e454485887030f4700f44c843dfa2b20f7c85e45fd8fb648821b5d4d31fea214a018c02b0996132401882df061e11bc1b543df8e0600f4a20436b82ee0cf426584c5149a05cc26484b306d62934502436b87be293c52c929b130a4a0c00091531e26482a018c4c9099600c423785fc806300ac0348031002e02cc38c836a8bfb202c66e403180d21e8c059803102ee0cf452684c90996494c89385fd24a1114620f845111ed1e8e03d871900560dae1f78c5a86630cc43d3942283b334442ae8d1a82ef132c264846f00562d6403d801700d205dc05880ad14a505de0158b5910161324636836b099200ac5ac880b18da307c5b1817719de0f54240807503b22e6468b41d980562d6440584c918da05dc034807b19c6127c68887a3183e2d8c00b80b300ea07641fc8d2083b31a0460f8cef035a112c1ea8903105207643e3951b12ba25846918a471472226c34b4c6d87ea00aa5ccc831035e4574a29417780560fb40158b5900f605dc40583d50992120403a8c1f1a2e2d8c1f58dc51a4105de68c817725c92d8e142836a96b30c3c7dc4a7b84d2239c1a748538f160d322eac06908d200bc23f85d48a8b1f7c2e24173a962447436d911a8057293426484cb00d200ac18f871910d205cc4388205121e09a45b1887325b623c441b88330a8a0d3c40a908a82e7132c26480a914f503669bb926880570364034846902e601ec00b8025005602cc14881b7031e07ba3fbc90f16c505ce7dc833d01b22934265806902e6239422e82910fee02ca0b9c069251e03640b980151ba602ca0b9cfb9067a036452684cb02e61fde01f88530fee15e66fb8cdc82e701a438c8869251e3ee41528469016600bc949829127be07ba06cc4c908d2028c0578295268e239447388e9121e15e41528fb9251e04749a79423219a05cc06c45798146132426584c508d2202c03d80250056517c23780af0af2348467783db236518164728604959b09a40f74a4d949a02a426484cb159a115c4878a7a959b0e7c4388a7b88de36a2526c04300d20c545298315149a0f949474a6382ea03640a94a4d949a295e08e8a148b6b16d42f94a5387ee02ca526c3151f72202c26484cb144b11bc66e4a17921655c2502c4c5223115e605780ad183d0ca64a3948509ed01ee03d84c524310366153806908d200fcadf407b942e03643dd86db0992202c26284b3144a1c0c3998a5714a628149828329054e293488b857900f64452526c329054e036440587bb0db612cc51287030e66294c98284c9098a01a42348043005e481c06f807b24010ca640580d90f76289436d84b30e061ccc52792af2536) (ReplayFast.packedGroup 6 0x481c2a0852b165d069e0d383550d821b243a284670efe11a41aa82ea834f1dfc233835508d2069c175d05916c9069e42382eb08ce0f0c88c83fd2366069c18e43e1887e331a0d3c4671fd600dc17582df055a26044dd81a707c20ec494243c385d6119c18b867523b2119c8d98feb08da0e741cf90b703e22a6c2f983c285d7119c7f583550d821b2442a82f7060a0c041759119242e46cc8aa852507d61d2a42acaf90eff0d5423484670efe41647f986c10d921d24235920100521b3c00d87912432145c82d82b902011dfe1aa802d004600a400d89f88ebb23fc4704675885a18de48784568a4b008c364830d05b50f0e0e88ac886ab0d541e182df08d2119c26d89b1034e2edc2924611a7720b8450f452595720d5c556435587860d544c843c3968a069c1e18359162d0f0e9f4846908ce136c5778b4507861d0c38e854b0a4a18442bf858526ce2aec4b48ab107aa1e7450e46118da21b0436786c9167914960d384b308d2119c26d8aef168a0f0c59580290d9e1dfc8fd8feb00b224dc88c830d062e0cdc8aa936722f20cfc5ab43c3965611a423384db15de1d0c5a68b4515de4fa42a5846b07862a0c51e94e720ce418cab682810c6618dc2929459157e2b549fa8aca8a4b11ac23688e3121618a45cb43c3878620844138525166d0f0e5a2890508d2119c26d871d27d2152c236885d10aa0f543f783c329ce419c831827b0c66192422e85ed12162e2a1e1c46908ce136c38e8b45120a215442e869108da28d430885c90c921f8c9e28a05078619d49a68672878717241ea846908ce136c01686cf003611b450a92190f1a0f0c94893590349184651d8a69146a2d144828a050c2228545a2846908ce136c38e93e90a961f243ae959524311d761e188b30cce09bc3ae4a15968a241434084670052006c235846d0a2e1ecc78a905b148e21dc3bd81048c23119c5a28905140a28ec5348a350d0211b450a8f15241e1ecc523861116712856234846709b61c745a2890527d2152c3e4879f13212816233846b2401273e1ac8991834e2c5a4b4c821104e149455948dd91d6238c43748958e0e4e9a349c46708da2a6a1e1c46b08da3a220d3c099112a069c1e189ce887310e434943c3940a2b7c55586330882561c0d682830392112c1d8880b00461b24234846b08da4d449b8928d13220f541fa88e511c6239c16d877b07860d44304810912d21a0446e8699146a27cc4978a1516122ed45d04a1586b62bec57f8b01161a50c43098114940b2aac56f844113f62b4c9b883f506b62b024e7c1a71556273c405846908da281467b8b2d07ca28545738b091722561c22093e5010206bc5d0935311f20f745cd88dd198928561ad85ff15ad2816570844126e20fd457a835b16c1273e0d389cf15c22b1c4fdc44107ee4dc24e7cb2d034e2aac4e78ad706b62b9a0ffc3c705b506ce1458204834f2814555827f10161b4436086cf0d9211a42368b2f16a61a1c08789fb165a2c7c2258a5d167a15749778a35148207fc5fd892f158a069c0d99459166e239430441ff88d611b40ff81fd1672382459149fb93f62aaa502c9a10c2e242c01186c908860f9422d82db04d228524fdcb4506b62bba4e8c26508b1273e14584411725225644a8aaa9343110cad1489b88ce485a44ac895113526464c88b9d120a2e824c8c90112062e6a4b4cb05173a2e6c5678b8f0e5a4b424aec28b06e911161458445270922569a686c100521b3c233801b08d6040444a489b8052006c07f889a91bb15742b98b808f5f0f6c3d7407b885e01ea466c9010e5a3e4a44dc89b0d821b3c3c848b388d611b47d3489b88ce11ac540889b16ea0d6c57c489b91361b043678791116522e6485843b283e4e22459c46708d62a0430b8b7691371b04367846708d6225c44ac78f15022caa434c8690cb2194c5c4486995c6192c5724853864e4f62407c42f1a19202e3d6846908d604a42a447e388ce48523edc8370a491f1e234846d0f3306ec3014785841653623aec46908d61e643ce854916f11b2e09488cc8d274a0494645fd87e2115a2eac3f110720f3c133931a8b6b0a2c220824a87df0a1498b896920e502263e093d8805700ac04483ef095b026405d43ef805611a46078089095a534c094821d0f5a4a3ca0483ef07d2421c9b39584895b00ac0448069095a564c7d186c50b6a0d3409083f72afe318a1f7c1c507de4b922dad4d31f460d422d2c8b9116223da1f7c28f013e09e40ba80db2605065640a887081130224a3e40a98fc61712044c02b01120fbc5db80a900ea12046678cdd19be304c2b6828503290fbe0158069011202e402185b51f722314015806901124a841f791dd19b50fbe0158bb700ea12046678cdd19be3324669872b0eb902a60158069011202e402185b5015102267dc8089013e0a3c2da802b118a041c35d83f7249214e40dd839d03dd09561f793ac82db20a412a4089976e337c0158ccf011205b42c18cdb011205b40a3854b023e027c1478cdd120600ac607806900ea1204234872b0b4a12f44ef8a3b0d2618cc63085d515d6524a2ead2eb049116961408195920a1cac0ca416d8112047c04f828f005601a4234815302da12bc36286cb0e22175495b81b513a24c4a0b6c28f0112047c0a9816d11ca23c495b92a927b608d4a0c416d811200ac607806908d2)) (q (ReplayFast.packedGroup 6 0x1b9490c921724360e3ca77839b231e039c3ed8861236645541e683b316b9004601d829b0efe0ad42468412801b0bf401482ac80070bf415684672232008c2e4829b08da483c235920108d247ec17581a7005a117c00692190dc61d5c1aa8011000600ec82d824112c6077430182c7070225d450889230b5e120c27c43818f9e1f641c0401188ce0bac88c800d24321b8c17e82ad0046117c23491fb08d64804236920f06aa1d5c2e481a7005a004415a800b018e25ec82d824112c6077430182c70bda1d2c3e78381a31e0e3c90d43558eae1b8c00780050b3e0ad42f6897b090a4ad427c400d85fa0ab4233911900461724236920f08d6480423491fb005a006c1aa83810052416c01d83e30d4e1aac35982b512f6260c9598a09128a16bc006849d09ca03d410c8b6b0f8e06921f1c46722320ab401182fd0052416c01d8355053611b4907846b240211a48fd82eb08be00440b2859f231e0e3c90d86e5056a25ec95a8979090a13e2014c02900364bda1c0c2ad05fa0d5423391190046172414d846d241e11ac900846923f60bac25981a70da200b4360845f0d921224241848b0b32165c1c084f9002227ac491803b137a25d482d86df0dca090490b921b12c60e3c1cd80e729de07248c791b322aa211c1f1435588ce11ac90080290036031c1aa438188ce11ac900802908be006c353877f06ab4bdc82d42fd855a119c011869305fa486445d959480230a6c1aa8487090600444898a1312f60e021aac29b09f20d544f589e7091626149538381aab216ba1aac01113d613e217ec0230d26119c88c91d7055a1724235920105d612cc0d386d10d8200a400d87750dc61d5c15a897f260a0bf440f88970f122ff42929207028e4dcc07f42fd85d6119c235920108da483c88c802323ae1a4c22f87db058e17b43ec918f07060e2433a91d8858f119c23491fb034e121424487070e022dec8aa921710160d52011c4670f0a486c1c0836522320ab417584b3034e1b4436086c9058e1b8c36f9219242e008c2f480e729de45541cd886123660f341d98b5a804711b4233920f02ca0a6c25981a70046006c8eb90b705fa25444bd818719f2072416f80b885fb11b4233920f02ca1f64235920108d247ec01486cf08be24b4504836d0b56101c2458913019a0ce48bc42c788da119c907838102ca1f6488c829b08d6480423491fb05d6117c16391d7056a25ec50495510b56122424584ef12f10b1e2338785243611b4907838102ca1f641b29119053611ac900846923f60ab417584b3034e1b44360845f0d9217a43f191b30742476416380e7242e1c0417e82af12f625e433a875729de4862163d11922aa46c4a2182c68f0b11b4233920f070205941b2911908d6480423491fb05d612cc0d386c108be1b243728785216e1f8c8d98855055e0bf48d880e7242d21562368467241e1f641b281a70d821b244bd8981125a299458193550766485c07391548fc7119c235920108d247ec25981a70046117c00d81e71f9e02d405c91550636017c90b877f096a416c0a392068eff0a6c3f1438188ce117c175846923f611ac900846d241e44648c7877f24361e1485b84b307011f8e01d80c729010e062368467241e1f3c372838123661f8c3fe8a79130a0bd415747e388ce211c4288ff3242d1e163e786e5053600f44d9816112f6261450485ab0b5a1224245897709df13bc489477f88ce446417584b3071e475c85b8383071247643c286750efd1e16233846d241e05840d3802300360ad44c18959030e072429c80b48eff119c36486e30dbe4864a9b92168bdb0a6c371875708260ad2156c2eb0966069c0118467003611ac23687e30bda02dc16f9201241e446430682ad08da119c907846923f6006c2598023034e02dc16f80b50b96173490d90b703ce46cc1c7918f0efe1b7c90b831322aa0b1c1d9898d13562c0a3bfc46d08ce483c25980230036069c05a80b70b96486c2e690b7071e463c0b281e723660b7c2368467241e11ac900860d08d247ec01186c90fb20abc4bd929b125a28241638b030b5e45541d8848305ba202c597474b925a0a6c2368467241e11ac900845f0fb205944bc836d12261d5c3af8407018e2152163c05f0e0e0b1c1d9838f231d17b623391190fc60bac25981a70046119c00d846b08da1d2c05c82df2402483c306877f055b1e142f685ef071e0e848c791d92aa21f640b28a13135e26141b682ad055e101c204803b0dc621568bc905b1a7e48623c2c46b08da2e1445994d90f0a18a45c5826511c61a84434477f88da119c90785cb0b9a486c85b839b074214e23a5c7e305d612cc0d386c10d9202ac3a58749034e02ac3bf812b08ce11ac236885511c2226c25a86df05fa481c900920f028e18341e1905b16024d0c4598659161d23860d380ab0efe119c236921705fa2bf40cf85ee90ab119c23491fa8e971f8c175846708d21d2c8fd846908da069c0f0860308ce079c2f78855241e173485b485581562bf45c1848316f2202c9e688c48e97069c05584b30d821b241ff874a8eff119c8d94733a40e4804288905a8a4b4864900851720b50f0e90a92010a2a416a1aac31327990bae0d3802d004600a4233801b08d247ec88c89f901fa0bac269921705f21c0436f8aef055e02bc4be8aab253e273c39942eb88ce11ac900846923f6) (q (ReplayFast.packedGroup 6 0x3abc045860d000e13b431d8c788c1b001c3458d768a1b001c344868b0d1e3804701863b193d13b600386890d163874653860d044e3bf2045cefb044e31e2003c0070d663cea003c6b30d121a3c2868515000e161c3d28f0f12de3a32003cf19000e13343d440079e321acc79d850d000e3d1c344868f0b0e130479640078d663cec344868f000e1ea42c384cf1cf5001e2408aab0d663cec28a850d1ed201d42768007139a3a3c0458e8d09ba25ba045c03505e60a7425c805908c61a24347858d0256022c49a92b325361c9c78984e7067a244c45581612a120cfc77144ed80ea120455586f11ed213b4757887525ae137434786890b1a04ac1618eca89db3da425c805915561acc79d85150a1a18cc01a817b08c619dc344868f1e8e3a547b9858d295a1b7409585f10f420c14777808b05421f440af89351236290c276891295571acc79d85131ed91ace39086b2954f1bc43c84a8180ae016476f4a7d9e5a130478c47a98a1a3d1a3d2c7a50a32144c79a47a59e8614347a846b38d161a3c9998f6d0a3e3a52320c6890d1619046588ca70c7a32f2320c6890d1619043598e0e89cb23c447387a90f4a201443744a9872a12a222cc3e509ca31ac1e788e308b129b601f94a8902b1d0c3ea41bf873e06fa402c815100a1b5a535c7d10dc222843ac87ff14de4abc49682e694cf0c5c8a64a6386f60df41a24a538b362a9c1ac8b40949b20dc4374a27921a339250fc5b10c0501c60388f7691c32414a12459d9216207422188c6866f037c3b88336841308241b788e10b39049e093802e87d30fa4a0e4a1d850e4ea250cd517029928562af91c094231bc49844a05aa4e12622d6c1610b5927e602380d11b11279e33086a104ce540a3efc7df0bbe4e0a4e8c70f054a1ba443292d52b121c463b786d686c31c44aaf400380060d82106c0030419273e0018ab48a7b000c29e447f800611fa453c003114d26f60018de491bf000c46f420f8006083a4ddc003260506ae00181aa906b000c41a49b18006517a4d7c0032621266e00193b491a3000c468499180063eca4bfc003182d25d60018c8e831b000c0c6496b80064db24b4c0032955259e001936e9247000c99f488580062212470c003252506de00181b68f2f000c3cb48b380064a22017c003005d1b5e00186d6915b0a8c15288c49137057c3e89314912702b481b478585021e123aec2810eb91d2e481874a90ef240459245fd921e17f20dec1bd112521a6069841e881f1304207485980a2556a42ac0271e19202e0138f448fd3000c19e859b27a11f8e225956e8fb70a1451347d987ae4da23e3c28126811e1647f923e8eff09f4634474b87b644920d4c2a103511b562aa92768da709f499e46d18f3a299a367c64f11591b2614f899a8d67195ca6046a784fa4c5a351c3db1805167647583d2891b047c95b4405aada0f6c2468a38879b0a4c351405d80ba166c9a5861722450b9601b82e4874b144c7f6405d85520a9c1d28b41079a2d3c47e8405084a21dc02e440596822d3c47e83cd074a2c8443f805d8b362bac15f879f089a0a94202805d12ca2d24561872d105244ec77094dc879b166c5a083a50b3a0f341ab8af28b3b2c6c2cd8b410f3e0e9422682a9054a346412a8aeb169e2b0c5908b3511fa21fc342859d1692209c5248a7f0e5a0f745ec459d85520a9435343cd85520a941538425084623ac83f43a5874a0a545bf43a5874a1acc1e68b1a874b1b2415482a30d9e101402e83a5074e05ec3f7859d156e2b445cf8283035a0f6c47d8d528b3b1b3c15182a9074e0e9420286d3034205ec02e93530d922d2456d8ac31676167432981ad07b64382367c3f50d651b2655e86c917450f3615482a507da0f2e1e683cb11ca116613384588d930d642cd46c1880618da359d1230b351a9e1f8801a84ab0aa415282548d2723fc34d467585224e12337c2ef21d51016ac3840480bb0aa415183f72572017453e440585520a8c1fc8405074a0e9c40b857c8bf3239ca4c45af8696239c2cfc26908b9167655385731675166e589859981fa1fa207bc3cd0796239407b4597833e0eaa2cac28d0cde0922277c281262d13a613e86d51809139647588e5086e2744213449d92062fb2246c829035a25844da8a7f03ae41cc42c817b12d5122e3878313272112262138423090f1dbc608448587ea17fa241c24108db0354a24446b8ae6159c5e24469a0a2479c11290aa88cf0a04328856901da4a5222fc2231839104e4878457070a17521c0c82907010f8e9b8853901fd0e061ed85f886ab242c7fb42fd92021cac6f342eb87aa1172174c28528c10b1e9f38696855b1b7497a8a6a84570a1462241a7823a32ba07ac42f2779039e13681ee80bb067c1fb83a480b740ec0f9402d907221ba014c2f505d243aa00dc8390799003694d88948007069c233800300360c6418a92172366003490d887110a22d32006c003073e000c0d3801b062a14e4006402388120db494c935a80374f3c00140118dc24862006caab139e2d12001c2ad0c660bac259802d08be119c00d846908d611b478b8f1523f6480490791190046172417e817b0006184c2ca859b0b3a003482d803b018e00a43f1877f056a004402e805b130613a44a280f501e2086413f81a5125e259c115842d18c500a60d386d10d82119c36486e30dbe) (ReplayFast.packedGroup 6 0x745594451889e114237fc6ff005d2b4e09c819c8fb300ac26a42db8c8e0b6a277c4ef0fb228e2559c0131565267e4cf883f0dad119e12e846695a301247694acf82ea4e0a420c6f31f3120f6420883d0dad2b2e366837a958f4cb45634ac98eda1112563c56917fd2b1635e8c08839b07341a64ac3804a071a135c70104d52b069459070957f1af499a4a93a75e0fac9df4883952606223cac79511061b5a55ccab9201910a622a845704d2520a15bc42911220ada55ec78b19fd2aee828813702663f7a38bc6f3198d07fe38b81fe953b2a743c74ab983a2437255bd1af1fc207448564ab5865e0ada320c04918790ade02e82b70c812ace00f89ba85a70b4c0174ab1847a08dc13c4aaf806a18620c2c93925b20612556c4b9207d2aae0e38278953b20d42854a81916a1ea253ec5490b1907a6025810083c307a40f0827894db46040814a55a6961e4a02bc0570e0654c241dc83b08ad290ea8c87449467191c16e416b82d600ba507d5690e9918a64de862882df05bc0e349e1914a228c92f453d8a7a09d24e8d10905c2451a4e6c2c10e9925f60cf83a892d326f4317418d808e07740f187e5031a03fc119867692af177c3114935837209e20c7c18f03361fa222ccef710e10dbe1b7843708b10846196821128ea0d3a001c6f10005249617b82f92029063652987e5008e063407f406f80de01ac13c4923808633b2331c5510cc5246685c90b50b9642fa47bc90320264b2c0ce4451878e0f1422880db81b609e2479c87f085e16ea477c3fd10e123a614595149193525c6b547118a0e14143b6862c8d1f17543d0868f0e21230e2f28db480e31b8c1574007800e01c2455c00714d921f600389d086c3001c1b0451b800e146a054c0070151169600385a488a3001c228420d800e083243ac007155d218e0038b7c9057001c415484f800e57023f2c0071f5d1ea600395888f4b001c93947a3800e21f23d0c0072b351d1e00392ea8e43001c78e46b3800e438a347c0070fc91a360038c208d17001ca884175800e05d2344c00712d119de00393e28c8f001c9c645a3800e2a722c4c00710c5142e00389228a07001c96a44a5800e4afa222c00711ed09e6003827884ef10042224275906a21ba002c00f000a03c2135c6dd0ffa249439a4221828e45d20a7c067062650ea003cf190c8e3d1c474822111e63c640a782751ba221ac7b4868f0d161c147358f2d1e7614ac13580071d964e8418a87c51fba38fa003c0071ec63c640a7804504ea37447b486770de211ec2598de30f463aba135cf19029e09d47358f2d0d1e1a2c3828f3b0a563a542c48f190d121a3c701864704ee09ac0a9932d1c0909d678c814f1ba23da433b86471cd60884003868b0d1e09d47b98f2d1eaa3db47a384610f9e1ee42d18f3b0a163e942818ee71d2a1d442524647829e1a2434784cf0b0d18362b98d0e894b246452d895685cb1c1c4bc42218c1a3c620a7c27704d6053c0aa814f1e323d1c2528e7b04423b2c01b868b0d1e191c1728e95026a1a3479d87210a0a3db405f80f11c822782346c1350c8e001c7b1868f109e2f8c7b9852b0dca511c76f42e5829e3c647a38e7b04423b2c0038f6300963e9474d91d114aa09d479d85e71ee63d5475787cf02c21b94231803705360b92323c0370536001c7b18a55109e09d47b98f550dca11943e785891d2a012c7d28e9b1e76179c757816105cb3b4c773875f019a28cc4bd82e512f2244c2498ede8b131a2c347851d0a223db43828f3a829f053c75a44b792fa4a7ca96414f829e39ec1108ecb02563c6453e84cd05863da2175c05905fd053e2528e7b04423b2c1758f69029e162478c42ff85ee24da0a7c6890d1e3d1c93d82211d9639ec25282eb1ed209dc135814f21aa3c62175c6890d1e2a0417f86df126e04ac17544a59cf61a3434784b3094a283c7b444a589663c642528589096e3cb231fc6bf0e8d162613b868904d61a3c9f58588844318fc110464197ce1b5a31fc39104d623a422d4635804a0ce2306c007109e3d8a2e3c70d09610036006897a896f39ec25b8f468b7f1c3c3a4455b8d8a50fa252c68d0d1e1292286c03b1ba913b618d81e701750bae93d858f1e8d07b60d085b4811700fca9e80b6800f001c10c85bf0b8e13b2003c08b03da14340d080070d121a2c1758e1d1c5218fc707450d83da022c31988ef11d2111c0d088c91f623c62175c2eb0c9618d471142eb9c2618e47064271835e0ba20f6c08b02f6001c344868b0a1a13b46538ca90ab607b40cf8c0a83db001c3448ca7120a07b40d782eb05d1022e003863304d609c404582490c1a31e2175c8e904d60baa306c08b1d5e089474a45bf800e1a2434585bf1c5238743238ca68b7f190465686391949022e045868b000e18cc34482710c1a16fc3598e291c3a191c2da8ca68d6718cc045860d0b7e1a2c00386410c6609c435986390b6a3292359c2710b6a32b2320c63b0ca6388a2dfc8ef11d21a3434585bf11851836306868b0d1e3b12306cf55000e1a2c7e245c791de18cc2ce408b8c6623bc47487930116231c223824b011618cc346868b295e171c2f884ec8ab7156c654863b1c3d13b6003868b0c8213b432693f889db329431a8ca084971b3435f879081171e4c345868f2666001c319868d04d609c437788bd0f22092c36694af0b8e)))) (q (q (ReplayFast.packedGroup 6 0x1352194c5bd13450386107862f01c21bfa0fcd075044643620ecc9b101ee23941c28456838350249ba86ca827704ec0fc8b0d1ba207040ca8871102e4ec426784b3147e11bc0ec914d0af107668a68328838304ec0228dd103f201d40ec854b18be133c03380bb26ce4d1c47281c083b304ec02281d90176008493e887483b304ec0228dd103f228fc2378b99268e14e404c8295182a24c404b88e5086e218c08c8975229a33745518028838307648a68b38827707e409d873d03823eb448783bb2ad21fdc9b185a304d20d44a3e41c183f204ec39e93670a9601d43a4804317364d1c29c809911ca0e1408386bb00aa50fc0e0953529852e6e0218b9996c22dac5c9c0fd137651f23a4c1f902761cf401593671342152c51f8075236637dc66f8c1319ba336ca618ce112061a04ab6836f21ea28d46668cd7089221fc4138a470f661ed4934473d9c4e55a48ba43d38d8a1af43a441d9aaf23f344d8413b81fa07e45cc8b9303f22e6409d93470146025cab48099052a23940a783d3267646cc0148cdf28f21e9a09dca5303f22e64015936728fa543c3478f332366481c09d81d907ba2e9a347c7370e7a243c1dd826906a20d3c347848a973300ac26a84b501762e5e04c8b809727283c05d4b91aa1e1e2a5c7d5c5016507e61fc81f8971b2fa4701855f1c492e2e2e48ed4970b35ec2358d7896cb268c2de9466944b03f493e9579017601741ea807512fe26ec49883e52696152c22741f983f201d41f2935116ca35f46158d7911ee34f243ac97f1261113e5c08875298507e62278b8517020f9469e8d7d185634ac6bd81f919a1113e5c28391147e113c2678dd107ca359c295c8c51449113e5c2839100ea51f41f28437089e359c295854b1c4e161459c452b9ace00ac60a893110c612cc26a89b90bc614aa5c4d3b31bd12e1604c8b83978a33441ad8d7a8d8f0d6c3968ba7179e23dc5df463f8d8e18fa590cdc301e225045394b1f8dce1d243629528947f28fc1fc8a1490eb2c8443a8b1f06ae35225c0cd2926f2333a306c60d18c128fe8ef8a3e96f354d4a7d4b719bee3d7a51fcb71142b26843c9460d99b633843c28ccc83b34a1c0ec9287142a1832444cb61147e242c44483de827704ec1ad8b7896ff2f545d38bbf07de2f3a5bec8d10a8d2dee4b5835096f315cc66d4b77a1d2530a444c90b16c222225bacd09176615cc6834b7187ca1e4c2219351178a34f46bc8cd11af635f4acc8c2a8653471c8dc870106512a8e0338d67023a2a8a3b0c7612a512dae00b939496cb35ec668872d1af92ce646294c295ef231466f8c1319b633cc66b47db84ce091a2ccc14f15ed000e2cc8002819f033c3ed496789962ce2446c59912cd0dde446837695e32404578421185024d72090c12104212d8e2af941a8a7f132c29f49f5899e54ca427c61b0bb21af428480250d7e171240cc685299d0a7614e88188fb70074427415b8896056a3d1c9030fb5117e01e845e8ec31d843d1497593ea25d2288d1bd209a14448dd4b61802a4e4a5afc03f2a7a02ca500ca01243100468bc921b22aa47ec90c905b231e004419f84610e0e1f449524b5da42a486c2e890b68a5745e4900915523f614ac9034acda432481c28c9214831f063c5664b5ba2320b848aa4b59a2ca402a5abd54d0f052d4e2e69212865346f48e3904d065244224d8c9f513612d3e86a867f06492d3602a8dcc86ef0ddc212437386e64852459d265226648c416190088c130284459879702ea18225a4d21f242224623f6c69118ba1fb22f7c5ef02ea3af25a2c17501511fb63f6864b0c9a32b259ec54f240d2cee6098cdf19b641c46654b39829e1f0c29f4b37857634ea59ac14b028609e24cfc99f08891e162178784965f083456d4b2b875610fc1bd4b25a2060b848a243d3982a054c1e9811905520dc40174b239142401207dc0f901f600ba4e8cb131b150be618282f91f6d00a601489d09643369461a8d471b4e35a45af8d30963f05b461c94331b5921d669b88ff10e922262d188890fad0bde7eb82f7221121d66988d25184634a4043952482df09b40b7887507592c6e00984b085c70bec1718fbe962f433c8939253249e4a8c91d45ed88c617b2589d4e51ae5037610780dc955719dc5554b0f961e31943248c66961f193468044d99832342c68384d91a0512d690391fb096a485a586c0452ba921ae43583951f59174e25281750be50bce4d585d280af0bcc02b4b0b9a5e2c1a3afc6bb0d8e207a295c75f019a14ac9568f00961306dc01784a503dd2c1e19a83330d7a00540834b05a01a49a489b82c324692c0e0cf89ca96030e141c883ce95ff1be49694afdab263fa257dc283175d2b361398acc95cf0e445734413921e0e4499d845d086e104c00a8269277e518a57cc3870ba92b9e77b8ae695ef0a4497f93590f492bd63d2831c95e7538c6b24af1920623ec7304aef852a2f2c56d47a58e1e1e92573c39d03e1290e3738a4295cb23c4473886e9123223444889ce8327064c017442b911a10aa3b9c8eb0ee52b8e0a283ba95c3146c3c741ab81f206aa3b9c77310792b7e9a3890b0f252b6e3f28104958700745614ad7a7aa0b7256ad2f30439201600384ae8d1b1a3426d47a7aa86307a037c06f05a91c4e0a4814104f1074e19e859b077609a41a5834f0e261e9c40281d29567) (ReplayFast.packedGroup 6 0x33746098cdf09660ad437584c30fa617cc7ff912724a648a48b1800d28510ad666e8c1319ae06bc66d8285104e135c24094510bf500360d591bd1ffe449c929916307b601f4371800d05690f5e26b849f28e6481a171cf7d1fa90a9e1eb8c3907b23092051c6a915ca1b9c15380a283570b8ca5240a381461d9c0d543078dd64e92177d46b05de0c1c7df46c783a23faa25dc8dd0f410bc69038feb0976485a177c2f105de402a183c30705de459a310c70f0c411ade222836110891aa6374886110ca204457040a38e9a0f4c051435384de0d4a345c4a512c519de40086a90ff519be2728a2a8327068c0c945f399b6152ca39857314562ec2258c0990b0222dc258443da24e0bec7ff42e385c610f22e9c581091915f637a85538bca11da295c2f51f6d10f63378fb6878b0474a66423f91a21502106c20d151508862b58552841b2d5490e851d20b9082664081fd1aad06ae3738737153905beabb911681a309b43ed4011805202ec0088147028a4a8433b80d1121e2bcc22d40d181a24534014801112de02ec3a68147007e3f3429540d1805202ec3a68011254201a40a3803f24fa55e407e89bb096a2e02059c20f0c61025e02e823f0af900a60088097077600440148097828a2d7a014c011078a00a431f8b5f012e1ba4a8d881e812f00445af8097078a08844dc952901a200a44b2933709a200fc05984350d4a546c566867d1e0e06ac106844102de09e2068c26f027e22aa059c0b3078a00444b289b9266e00fc9f092b11da60ce40828097027e0824345843d035605ba014c0110d8e04fc05983c50442259431f93370996134401486e916f62df4352843516b6334c59e8cda80530044363813f078a132c1108965012e13442e9847f0a8602cc01f802f256203ec99b807500521a9437b80d10a720e1c07b8cfd07ae2c92068c3c500220884059803f12ca1b1c04b84d1027e174c01792b109964cdc4dc952908fe150c07d80290d4a10d4a8d80d107260f9422d8aab11ca32cc33c8acc8053038c2fa85f30c661a94a8d86790b621b3c1f2836f0a7210b40148c6128e6336c35b8ccc81670f14008803f00ce053c04c80b2878b00441e28ae30d8d1b3e0828ac315b50f1636784cf0d8e0f14876914d0e910f161e286cf099e0044363813f161a01d41f286a5229a03f42a388c519f90f1636784cf0d8e45341e290ed0e931e4c2378748878b0044363813f028a025c36784cf007e0f1404c8d66878b0a941e2474996e233721e2c3c5165d1cf647887728d9f004436781470fb10f5ea3c83d71a951bdeaa18c368a9f153c6c246cf8d9e00445b0889c8d9f004401f8b8e8d8f2d7c00846c5969224642e88b528d5f333c6b6872d1ad5183e80f90bd0a2e42c228dc6ef0a3622bc3c74579a1fa1b3465b455d954643ba2adc6791d7912b63b4876d0b1226e2227c7bf0be90de63b48ac886d72e349968beb0aba381219bca070ad2159c5dc42178aaa2e220e9c7a105b504ee529947d01fa0734a258a9c804326e4a944011804200440228b0d1ba201d409d81d30a96133c62f814b1b9a36fcabc867f1f9a019435e86f50a12141c50f91dd07762bdc59a8b3907aa189c48f80f70a720e1c2f841d38022453409d802103a600440228b0d1ba211bc5a08217004a21d210bc0fd066e33745159423118a156c283413b80420044586813b099e317c0a18dbf2af249f4032836b0b0e328c9a88911086e4ff459a8661042d0dae07e8548866f2e4419b42d991e2239c435413b83a627fc09d41d987ca07620e9d1df004300440228b988023004405d81d32ad200443a682d900863f340e9927d2af2008405d807526ce21d40ec854b0d5d0b660e98011017655a400880bb03a614e421b93670bfe26843a6837883a70fe400881d300860e449a88a2483a70fe400880bb2a3600443a681d307aa00acabc80bb027601d416c83e51ace2e5c1b5935123ba0e4c22085250a0a55ec37b87a718c2183c66a436b81fa113c2a58a2b1c710b6600884ac83a700448ef80ba814715e43c6401180ea00444d093670bfe074c2a5873d06d655a40518539013210dc1bc8107070a0b6407b86af96f2530a1bcd1b3242e2dc466f8cdb199a3184670885111e50dae39e854b00564d9c2c6947d06d60704487837886d700ac3578b6b16c24d9c5c9947d00860dac0e082bd06de2dc459d46af8d9651f2347c2690a91074e015874900224d9c09d807501fa074cab480a3012e4d1c04c89310d5e28ac47281190d8a1af44dc8975263e350c0b9947316ed074e01580fd0bfe2684529947d0d9e1b1c34781d28d9f33fc824936728fa03f40fb8f332a1e1b1cac7834f137209a44268455060621442168cdb19ba1b3c67047498022285237fd1e720da088c86846c7aa1e2af22bcc8110917241c13a401187ca122c1c8839906fe15e45cd8099052a116c47180431ace00ac08386bd16160042357c6af1261168e1b58b6489170f941fc813b00ea15e424580991ace28042a58e270b0a1bdca61448b8af203f401583e507f201d45b08b6b1e6651f45c98ab30082168c661836b03fe122c9c884d50d8a152c28381c10afe10dc2de88e925be530c1b281f712161b1c5bf8c371b462ed46a445a38a4a04ea2bcd1df07ca2d842bc8f8f01fa51f43c98889281115e6015947d0f261d843658443101a)) (q (ReplayFast.packedGroup 6 0xf9435b40038f1e00840018f990de2108400884de8843000c7cc86f1075a1e3c010878d04961e4c2c6890b07ca00a426d86b70a6e1082001c78f0042547c12587930f46242c014845b09be09a4001947c8f471e3c2c6940928f91e3e1fa878c88d711ac5c2478d875e37fc39bd205001919d6200867486ef1bc49f983768d6f137c26d858d0a6e127c35b45ad850a16b2235c73708d615a45e84737979e15ac6d144d589aa137c03493568da3131c2a446a98afe289a2a0c541044110ae215859082f300940bc85b90a11037613780dd0a85159694786cb0e6d01ae2a0854300d623d2234cf590da106160c284688aa3294c26085510b1910ae2608a7c869722341a5826f085515362b1854d0aca2fc220ec03b0839151e1fe86a88957049c2a3447f824e11fc2a140af815e02b4008406da5b650240364125a0de049409484aa80db01b4ac986bb278117e61a585f9069906161138229204902360c2808c8ee70a0434d476f857a2b02368c6d117c215ac2b38bde8dab3f24099904486d750244d186ca842f1b5410b85671bdd01b6a049593111a01b41a5422186d62b1c110476984de09a41234761924a3ef4182913e8e931fa41a747379f720b54a7a806b0a9115460938548844308845f7855117fd1cbe3cf8a4a8e172bc447f89051cc9049e09181268e0b01ac2a346d19eb249fc6f540bd817a1c1229ac91f0a69109638585a486ef2214463435d91ca1b421a2c345261e109421187e706b90d4e02e8377084625ac1a946f780265742368c8eb11e2267a367c8e30d411aa61ff80108c6b1db498e44218ede108431a882a8d3f26f431844fb89f620f2337cabb026e04e47bf40db81ae036a153c2a7273514d629a82788c7f16f4339462198ee10bc6a746139fd604cc82d4405850a10122d1c0df0b4517ce18e800c8baf2e9c5e98bcf05762efa2e0c27f175516b614382811749154e59583ae81ff1f9407f452b8272249a292c3a72a0e0eba258c67f236510f645d879288271bc496b43d7809a4e021e4c72f1b510cde8ad8cdc801b4d9c0064307902e11da17bc6f50aa6328a177c437160d0ad6a0780a392121e4a006c00d03e2065c00681f1056a10b40e980a302f60a4422e890b05de51349ee80e30a96336c6308d9d19c10bbe0bd8cdb19ba31845d89565146e4ca417792b919c10bbe140865301ea170215acc63001909c619b8b748463131c53e41d384d24ffa051c00d03e2028c1e48115873a318a051c00d03e21a7c17b400d801a028c08a8cdb182633744828871102e3354142881119c2192c3f7958718c2060c2eb4115814600340ca93631f5a0f2417781070026243c0e940a3801a028c66d8c1319ba337c3408905022a333c21e872b2ad6471c8058a3528f202141b790ed013233346708cc9116e1e7c1188cd6822b336c609828519ba2414340800d022a51e41b78ccd089209c4876809919c2332445b887f0f3e335c4138a491a3e286c51a8c6f0d3612042a584dc84e333746098cdb001a2ec4ab28a39146a286c4f9827109b64534609811528f233745d88cdb2aca28e450d8a3513e609c487a8cd7104e28dc99489bf06de333414289050d022bb400685ff134231843068ce10ca650ac64688f3291e347c3f8879b0f3e4a9208ac4b319ba00347eb91c70e5204540958099056a44248a691b2856b511c16191471f7246e208accdd1826336c0068bb12aca28e451a8a1b13e604548a684db04e312046378cb519ae127c669411599b633745d89565146a27cc51c8a7f0ae646f46098fd700ee00348e387290e3e3bcc2598285120a1a0488482af12f64acc50482b5098246e424d8727035e32fc08a87a304e2043c5b1892f0f9e184c2d642b599b633745d895651472286c2b991bd1826003426d848118de163424f8cd6814700341e482ef229a0c1c8d982b507ae402c042809901450f5e39786ae860f00341e4914d05de4f5426f84db15421c6425894f3056a0d6c5d383dd17a50ad661b83dd1b5106ae181900a827751ec10840a39f72416461483dd1ad900360d5800d0d522b9446e80a30dce55a44d0890f1d0e1e84310813a83570084006c00d141e00343a6947d07ae17fc4d082f718c2338466d82b525f20842006c3072ad20034183858103564cec00a86ed266e13344dc94c5274a141c6db852508690c1e0d5933b002a1bb418383d7a8fa104c31b4307937218fc9d2947d111a55fc21441ab801a131c2a5871d05ee336c6098cdd035616046688cd30da21e044d08ce083570bdc66d8c13050a33748338a35137e28e453f89050d022ec41ac8cc90356337c15ac0fd0bfe268431b83bb18c2338421b8269199a52541a741ab937e404c66590f50bfe26841b78cd718c2338466681af104e07f4217887f0892347ca6b892e801b12cc006914d09860bdc5758cdb182606ac09582b50cde51cc7ff91272452016449342b599ba1bac8a687d3060e17cc15a41ab99ba2ec41ac85731e4a332487b80fd219a17fca24400d801a4cdc0a886ce801b0034ab482f717623c942ff8102801b0bdc8d983d70356003217bc2f70a560c0417b46cf94023c945e2443d999e336c2b68cdc856b3ffc89392532852458a0d5c4d709023ee404c81ab19be336c6098cd71762492c66e81af104e15cc2fd41ab887a54341ee8c35186e15cc5d3400d8356) (q (ReplayFast.packedGroup 6 0x182402d81c702b2455482d9179223247ec383803b01590cb602d8011063614e4057831329a6245c16f812b01ee259c9be915522f247ec02fc70700be0cb2351c05b00220c6c9b346218c424852331d20d23fe144c904464d8e3e1fe231fc295015e5112310d4d1243117be05d800c8bc7004400645638022134c02d80b68abf1c342638730861f0c3c3df45518cc216c44f386a111d645b20f7c7f513b645c20b8d383271605c40f74537a5b61c1416e43c79bd62f6c2af8de086ab0d542f184cd00410d561fb835513ea00841fa80ba87371a8c1b5d4f720e5033e067902f24650d561aa953f0ac6178c0108fc11422012c2a843558ac60d541cc8383072a0e6c1f385e300420c8426086ef0b1a1e4ca8f836b103a1d7a1cdc56306aa1bbc1cd839907060e543c9881d117622d4457824f0bc600847e093ed088a004c0ff83c71f5214dc66d8c61176233245879041067e1b522f1c5910ac70d541ca93508ac300d404645378ece14dcaaa455d980e32046399071190910ae6038c8118e63214041876a878f23ac0ff8351039a09bc21343558aba00847e08aa70f261d941e3842b04d20d521e3c55d07f2462400142d7878e0b5a2aec5910ade1e4a27dc2fd1a9910166658cdf1826101466d440d823628621f4c7db24d10cc6481833086d3013c1474255852e51520dcc1b904aa357a0fcc3691c2207e21b4d0ad20a608948f74331920a36a2196c9c1067e262a14ec297023e160c0aa428f8dd611ea12acd6b0ace35a20dcc1b90ac2158c6d141b99af215b46bd41918bb24fb20b9c8ed10d2508a0b6c0592465045632885bc815b031405640cf8e021c1c8b340ad88c20cfc02f829c81570de42f1409f89f61cf202dc3f70bfe016a049cc2f0c7d016e04f809302da016a04fc09302e6016a049c28f022a016c0498191023a027c1fb833d0b362c2405680ab03ba033c0a940ab83220a3c08a805b0126047404f83f7067a166c58480ab07d204742ae815306620cb4604419180b602b40c894a300b602ac08a825500b602ac0568b8082e702b4ac1411587ee016c05580ad141e04520b6c0ab015a283a08ac05b015600ac1fb8115292223949a3411580b602b404f819108f20da414783bb03220fdc02d80ab015a050c08a936721da02646b38173079217bc66a4115815a02ac04f8191051e248c08386bf159e04541f488711536064404c936702d9016e02d83f7001a07c414781f3008e06e49ac864d0c4203f4206464d87ee003432681f08cb307c432ac3250c9b0e74649436186c212ba325c6e30fc918c6395885a8bdf17bc66f8c6119b6332c67082811052392a0b6c16d1ac6362c2b68d8c8c432bd4192416d9ac633540b68d8a8bdf17bc326864b190d01ce1528073005d17be6d386591901176e37a8a0a8b2f27443f686551af105b66968d4102da363a0c8c9fb0321156e2ad92230dc248822adc6db0dba4892178cc33242d0bbe1788ddb1fd106460cf83f703220bbc05680ab141e051c3ec8255172d0bbe1fb81f084ab00ac25a419187ee064463141b78c4235ba0c8c3f726ce016c04f866307ee06dc14781b904aa24d40c881ee836f0fdc14791b70132198c02d8b35013e02ac05683f7141e0a3c0a192a90fd206dc9a388e3036a1d1c87687d90ab61fec31885ef1336176c17787f70b2d1abe3578cd0832306444bf466384da0fdc1478db887930f2433146af8c1a33843c08cdc87931abc84283c88ff7161c27e855a8bdf18bc2f7451b91d6238c28d47d98ff602b433f83f70fb2067c1d783ab206e1afc14783e903de06d421b837a8ff7016c02587fb0df2041c6cc92d28ff70fdc006805b051e0fdc0f98bcb27d60c9202dc28f07ee016a3fbc41b15964df23f4c8ad15d51f9e372893685f30be45ac47e58fca44f4370913e8fcb1b7c36e86db228116f66cd85bd1af101be4c4825100dd1f6e8c2926b14d646a2331ccdf210a333a2a7cd710cc6153c6d147d98dea17ac1fb889303e110ee21d94768f631ec44d345c184fa17021d2cff1074a3f9a3e9cff11fce145c7c0424d9b4636a461b824d1a911e8e45d87a28e232f4c8ed8da880430fd40104655962619546d3462b8e2218aa010c3f900411efe0f380108f4f34dc6388d270f0a34c2248cbc9175a2efc5ea8bd309222e9a3d1c8c100051086ab08d8c804348f49a880210f26092c00188af121651dc00884208947004c00f84a28ebf1d7c56b478f8d021a143438e3488cf119c5ee475faa5e4fb20f2c31f09a60c720cbc75f23ea1a7a07fc1e5008e077c0cb80fe8b8f27c454844d78b8e135a39ac6df1c9a1cd22aac74310e109ae3e7826a842f155410b406b8d9601aa3c6c90926491c2e348870a8dff10ec50b416b855205aa0fac8ff03e91ade47d92c88c8b118450242b7956a0ada298c44b1031136639d86d68947128c25544d588ae29ec22a449f8b5a1a5a1ebcda50f0a356a1bbcd3717aa0d646d5418598e20d646414029830a1bfa001c7932572547c3c98a53000600a46ff802109aa242c1bb4029a6a246040818a530f26547c001890b06ee05ec6ff83d7005200842c687931216092c00684db07aa0f94298849f251e1adc4588fa9078613622dec645190114de3b38ceb28dd0dae1b585bd0381000e9a8878f00421e34a8f824b0f26294c00186f3229a4814442890b0843) (ReplayFast.packedGroup 6 0x108e2f585da85af1b7c7268946838b0a5c0e29410859f012ca75421580b6294c34489ae8427085410982ce83ff07fc16b951704a10fc6057800c85af23ac472864705ad00b648783f100591056a87853686bb0d7430043df8ec61e521ebc6f9206d07e615c853926ce43b42ff843703f10c4618685be84df0c4413743cd8966188a17dc6e5006e0bec941435380d2131405a40b98dbe12dca1040b7816e016c05c434b831e0d4219ac4cd0cfd0cb630d89a2865721fc217843085fb39742048997139210ca176c6d1256d0b3e01782cf06f50b1e6958d7b06b22f12137c6eb0b7d095e85e90b90a2642c20b3c1670e2508068ef835526ce08048ef85908153181c30188e511d618bc05441f983f201c2100c7930dce1bbc8ef88710886000a0fcc3d71b5907de32d86511b4d06de192800c820f093c0fc807080531cdc0e681f70de60e5c1bf8355061221049028107229a5024009802103fe564c0148a21069e09bc3b4842304023c2c0db8309229a564c785866f178508061848a928053502490281f704020d3c2d2876900e23f8c014808524f624241e642018de616ca0e6c6f3040216cc0e642018de608041c2843f0e2e0d2a100c4290de60dfc420835283ef01243c981f701a6546c08041f780921bcca8d953f0b661d220ebc9230019071e120868a838b18745a24071838e07140389469180d071664081c51905071e0388c0700b607da0e2c071180e4ae40388c0700b60804643407181fa07140eb8c8500e20fcc41c94b9058d01c663981ad00e231dc0e281d7190a1d0c12b8c811906071c5d6857305fa321c47f82850d02243c2018dbd18fe20c483385fb146a1204163882f0a6a31d46d08c7a858f071c19a41d784ae320464181c7175a15cc0e283f503ae0aec63941d7838a071c5d68b2d0309071e0e282571902075c0e38c84838b320c12b8c8105fa321c0e28201858e31e20e2c1c5190a075e17e8c8704ae32040eb8c78838b0cb46418c610e5a095c64080fd038a31ccacc92fb175a0af46db41c58392004403fc3e5001901c664182ed06560bb412b8c8105fa321c47f8c830ada55ac51d8a69146e29d451a82850d022b7456c82df00fe0f5415c9043013214e464288e518e210b421b872b05761e7c63a87c918e6347c43f87770efa209c412882310964ea463f89770d724d8463e81c5095226149538cab0c722c0403885a70b6244c20f7c839297101fe16f82ed04ae320417e8c8711fe320c2b6956b147629a451a89bf147229fc4b0828515ba2b6415c83f520860264642853911ca31c439582bb10ee18c421684370f3e07bc42e87c918e631fc3f887f318ea23544128777038a4bcc4bb8b0106ca0e1c4ad8985082e01c412d8201210201fc0c442ed83ee095c6408bad190615b417e8c8711fe55ac0418185146a26fc51c89dd0d0203f41ef8b2d05da243c1028c73085a09a42259525069e0c9c21b8c7510fe10541db8a470f3a1ed463d84bd090214d641781c088571f440af8882838f071c63c42fd85fa185c63043df84ae07242158359165a31c217ed51b05fa2eb2196cc7107be318212bc257066a320c14b825718e20d5c488832c89af15542f143df86ae320a17ec35b1905095e12b80991759095e6418257190a0bf463f891105322334196c85f18c1095e14c820504ae31ecaa281f684af0a641028c6119060bf463f835b175a5524ab48c7707aa0fc4043825718e50bf617e8c85065a31dcaa48299040a07da19ac18517590cb664182fd190a20dc48681c901fa0cb45d682b9088a253c15c82972ad204749a883f106a20044037c17300dd0cb60e482fd190a04ac2598299040a0fe42f742fd85fa31dc14c891108ba503c1fa81f685fb320c14c891108ba0bf4821832b98c20d5c04c8c7085fb320c5d681f705fa0fb463942798aaa00320e3cc830c2e321c32781c72ada28dc53a83f512060b1c3c08539085a343413c42c78c9e23fc0e38bad050e1a6451b8a75058e2eb40e3835918e20bb634880fd03ee2cb46498c73180e0bb448787af19090bb66498b2d08ae0f7c20182bd0ab90b1e2168b9504f310dc63a41d791fe193c48781c700b60a5415c8c83180e31843c082850d3228e44da95692636116c1ea8c73085a06b4a1e88d511ae0f04176904e838f159c641414b802205420a2c05b002205520a1c285058e075a09fc4d709bd038626390c4815b016c00840a1a2a60cac8ac4095815e085a012c05b00220ae4012405f95d230d2012c05b00220c4c52b80af122e01d438e805b00220c6c05083130d462a3c6e89529012a009460881b9015a35f46158d7911ee017c69e40ad815e245c03a871d00b6004418d80a106261a8c5478dd12a5202540128c11028a04fc0dc853921da117488388e304f2017c220810501aa2b0ca2b86790cc5017e02d801106260c6c16f812b12ce48a48b1805f22fd0096500805b1afa30ac6bc8875052a117447b802511ca26c469e409580b6004418986a3015e161ca69854b06361c7403a80951afa357c6158d7b1a5635e487688f72ada11343cf86811afe34f451c8a3522fa1f0c53f8d75104e1ada04ac0af028e245ca948dd10c42374405789170d46161c0a5805b00220c6c22e88e5065a238c87685390626534c0a18147151e025418c80a105be10dc22083350cf2038427e855f0a6a))))) (q (q (q (ReplayFast.packedGroup 6 0x33684987b92135030e3c187870eb214748494005872e00147d040c180e600aa002c397019a42dc0158399072e437c06580cf000a103c33f84cd212e0e641cb90df0dc202dc06588a11daa17243ff8a6f14121be4028802b07220dfc15180df13462d942d1860b2aa203042db85b905a6422a060d0c10cd2435a002c399072e437c06580cf0056001428e909300e71dc4039400587320e5c86f80cb019e1be402880b70056228437082a30cfe3b542e487ff14de29dc539892d128a4c143c487870ea21d4c3aa8073212604d411c891d0f721ef400280bf0182030c10f82292136076c2849099098614c446f86671c3501ce76a867f00a20e441bf83970546037c3c589a316ca168c29a87ad0946543c107830900e64f5c0bc40cd816e00ac0178399072e437c065837f00f2427406690a3026a05445e240cd91421b84207867f1daa427c25984cd0b92118402c90a7055a1c0429493870f16423205bc399072e437c1bf80b680570e641cb90df06fe00ac05bc7d1214900ae1cb90c9072e1dd401780b70c1e0e6486f80cb11421b841bf84630eae1e2452d8a61128a407c84e80c7054205a41588f9b0dfa0c54015951d215e033484440b7805e0e641cb90df019622840bf87d1016e06c43ab90df0dc2073c76a85c90ffe059c53993050f12145c81287bb066a41da0e7c6e1204e2ff45308945248e3e820d8c3972191033e5c58a6a816f0c546e88051016e0e641cb90df02fe00bc06588a12192033c28b850f09524092067c75708c61f4415086e105621bf4a8e80ce82d300cc978402f834a0904017804907320e5c86f80cb11421b841bf8169001e427415087d10362034c0ba810507ea1af410c8c09080e30bc2198ce116a236ac4e387790e4506c63e888a10dc242c484791770812073c3648a5b14de19340ae416982d20e641cb90df019622841bf81b1211e095c84e41b180920dfc0ba8f071afe1af40d88c0884af22843708759100e296c0e7d2af125a073a120c317266d073e3e882e682d30e441cc802f072e032c0b481a58df205d61fa933482d31dd446590df1142095c6bf402f87320e5c86f80cb11421dd41c8837f005e3b5407f817f02ea069446581690d8a0d1485987c11bba102484741a5834a0fd455f926e83970124a0b41a586fe0e4407f817502fe00bc76a8399072e437c06588a1034a1d6420490b521be1b848598f9f0f823f644d441a59daa423a0bac399072e437c0bf837f072203fc0178ed5019605a41cb83990722032c017837f01fe05fc0ba8ed5097905d676a90df11421dd446581690d8a0d1485c908f0812373c32486570c7a376464a85771bad05a6535908e805f17240658399072e437c1c8837f01fe05a40bf8a6b005e426c3e08317095a05d4849417f872e0dfc8524175a6264fac227416986fe0e4407f8399072e437c06587bb214a00be2e480d50092228437082a30fa229ac3ff816714de29cc3a892b314124c14989931d0f0e182caa890950c36189c2db85b9213200bc28c8053211e424c37c92d30982229c25994b52121059e3708b570ffd05661fa914c81ff1dc41948c08816f01a426280b6819b118417240cb872e0e4485640c9806a2ab201ec84f0bb24fb400a80170af1003e920851720ee485c920850f001e494200fc16712c5003e271804b23a205a4935800f21b6179c23a8241031a12cc2608167201648cc0d280590392016c62c80ff238d003e0b484e323a249ac02582ab05364904231803d136625ec4c189812566256449d8a65092649842ec819128ca36fc49486bb09661304805923300b2003c0648913019a139c8c28f9d092e459c2fb93830b860be400f90c702ea46a4aa9834707620b72064d00b246600f4155817f05f253a2007c1690dc648cc02c8c3f238e4984959803d1eca3d9c14d924108c6003c489815902be4e0c2e291a90bee43d41bd849b14c6106c3568a9923e1003e02c800f0192139c0658d05092e12640e781cb105a500c499449382d249042d285cf09d61f3c0b0803d0536118c4d985ed12f61bf450489130b56014c2fb84932466130425744e3a482144c932418d9b7e051c0c685a68117377c16f808a82d34904289926502d2485a011c15f0fa2008a0b4d2410a1e49440b491350952402a0b4c1690bce3b5489a4169a482436c0b486f9226905a628b9077226a4b4c260923323a2012c0c892d309664fb42e4926100b200d4231816124d605a49598a090c4a13ac27189130d6212620b4c161006a2544537818725fa07448f88391238d023e0e8808e82cf05a40b3953a8b4f133c0d092ba8b4b558c312459f80b6311a26cc90909b1075e1cc81d686a701141a9456d8246559a2afc2810b8113b601284ec83eb1a040fa447f807e11fa1f9c3f302ed15760fe88fd089a1e145b987c106824f6226cc887260d11f63a084d884ab092c3c994ad08fa09542a7455584023e62246c6e70b663e648768bc51af60d64695834f1216167a23ec6f1142223442464195832a1f5423e414b80b6052a29bc3f5064514d6a6987192a1d12f62e48a9b24de186c3668cc10b8a431c0ba43118dda0c4225bc589001912a637c8dcc887f00fca7544258dce18543a284251d0d018e96292bb00c60194558411580e216f408a93228153040c1ce843e800f00bc00387971f2202a221fc39726e1) (ReplayFast.packedGroup 6 0x3b3ca948793122e092c3b1858902ee154a120c9b3130229944bd92b5287217243788aa70f263e6444b8677108e245c79f95cb1dd508f611e84131d0108f637886870d0619fc96b8eb31d4e3a5ca948b1f018e1b943a882df09f210744f5406188263ab40498201101650e42e4867f0de23734341868100c208f412b82411d7e091c76642578d061a0473a8e7d048f14545b4424189ea3ce44bd92b509e614547b0423d9d163a0c73484f512f64ad4ae58f991d0901860498201101619fcac886f11b9a563474986f11ee21a0c0308f530c4a08f45098c511d7d08f63418625142628344ad898513ca405c27a95cb1d72407475b420190161d94100879080c3018473b423985ea4c9a11bc9851461024e8c0809284533a9418580ac84474a9c2d4420f819a3bdc10791b0843f134c2c8420f9ba203320f5c4cd2365073e01294fd0f49072e1de88fb1b0d0716488893c83630fe44d041a7939e4d8a0d2c8fd03d505fe1fa874c82f30264696417585be1d340664169956602d20b3c36b19e1058e1cf863682bb0d2443e415986ca1fbc0bd80788287194c14092ef26563232093cd2917860d646b540ef92d6508a069c14301a603bc15c812682870fd407741199012206c36b40d3a6ce049c08c80ef01a603f40d380d301fa35ec6158d3d1af235f43b78db6824f4d9c07780d3165a046430b848501fa30ac2358d3d1af235fc03882bb1afa08144878269105e0d3c4298d5081b7036c584411d8ae2155c5f1411980b603bc0698b2d28b20b04a348c9311f2242c24284371afa35ec2358d791a7a35fc6a8807110521a0419592ef0f6625b207fc825254903be5c1809901a70b1c0698071090a10d2069c0d3086900be1088a3914fe1e7c51e8a350ca61a0448083db07de20a40d68ac12026347c94e802f02861c0c394887b1135034e14a805b1a5630ac6bd827d2a3635fc82183f511ca244422a8d79085a10dc34086530422354451a887f03fa157412f81ad297a34f2067d14f28b903365bc80011189024e8ef810280f30eb400083a880af26b44bd4049861a4e9201cc02502a100be226872e80570e4402481190bfe0412014c8291915008e0938542800b11940b08ed080030004533802902b20012005c9a506c5001600280790056008c0008399072e090437080388003015c0028001005601e401180cd114200d4067800b07220dfc1cc8397242a034c2e48a9b005e086411b80ef15a205e40499281091227dc08e88ed038903be07f9178805f19040e5802e81a722843708a6b085645e410c8640819f228437085d1044e10aa066c02900af0694005402980524862005c02900ae002c90c405780520e64005855b00f200ac0118005072e00e682d88a1044600e417e805716ba2a6c900832d22f1015e28b81668017001403c802b00161b8476a85c90002008c45087d10ffe29cc9828a71253e00e437c805108f612cc83b87bb01d21aac0ae400b8df2014423d84b30056008c0028001006a00a402b94e1019a41e49318223202e25544a98941123604cc18280ef00165682066c02924d1015e76a85c90056008c0028001006a01e40148391019e499c451842b0dba49a2015c005000200d41cc802b2436014437c847b0966034c184831722d249ac06686db0f7641ec099805681a70e648a6921a819b0e640d2921a805700a41cc926c80470e440ac91d88003000433f802b1fd50006014802b201a00ac1c88fe100f200ac014800507220e641cb816302fe1b84450802300023e04111803905fa17447e18fed065a1f4c0b38fe68003228437087d109663b54a7085c911963f8c1278a6b0ffe00e42158cad14de3dec7c580010a32144c9598f871f0a1334260878b1f1a51c47c14023800a05fc03c81630056033410c82270c82008c76a94e10b9229ac7e440238c823f0c01181cb1fcd03360bf88a102c601e4015800502b203340698fc301ff10240b440d3809200ac151824102ea034c56886410d7a3c1c11e83c50d19033645086e100f200ac014800507220dfc7f685d114d63f0c12080ff074a03320bfc02b0732403a0b1c079005600141cc900f200e173c88792fd14d63e245378fc7125a05d4069947f0d7a058a01cc039044610aa0bccac502e901e61bf8029235606c437c805100f206441bf817923461be41bf8399235a05fc00241b186fe463a03cc37f072201e48c6417986fe0e448c6407986fe06c48c786f906fe00a48d5807902f106c61bf91a706fe0e648d683910052232c00283970ba2228c1138e13195a093c0d285f482ff443c0bcc175208d05a66a2947e82cf1d5c06389932912204a09ac13917a1033e0678227044641f2067d055044a47da066c42b0fa200d43ff8ff11fce3fbc5398757260a397a065c3e923e102de05b905281873f8480788a1201903061458246816f41ec450907880e71c2c34c402fa31e486c900802322f100ae18a83f7002100161cb800521ba00a61fa839114aa0e44014947c800b02dc015802f07320e5c86f80cb11420dfc002901f2036033c80c8073081e12a43c5867f1daa40847bc8529096613342e48059055a40a2039c005072e00bc80f839921be032c1bf901b019e030480c4005872e001485b8dd1095202dc0158399072e437c06588a10dc20dfc76a85c90ffe29cc9828073018603345358079100d)) (q (ReplayFast.packedGroup 6 0x234c342868100ae395421688a90b8e009a030c35d0aea551a013c0270d0a1a0470b82c70a41015e48a80c080a7225c3388176807b001c34186850d0200f445f93f50ce203443018e4e807b001c34386830d0a00f440f95470fba0d74424877b00ad00f634386830d0a15d401e80570ce500f62ba866504161dec34f878f11d623b49b1871b0d960ff41f582d4802f001c6248019002e15f426085e50dea230c34386810a8a1f7c01e861f0cca19ac0cb809104e6034416c85491b05007e00386f51d26373402984c1099a01842e485df011639b47398e772b72007a045cead1e56018e12089d504463d4a030ce9300a63a4c0308ed51d92130403189d904823caa031c4cd18a23d9a030ced5099a130400386f51b9a39fc7378e73092a16844ec40578afe38ca029c0070dea15f423b847b12ae00640298ead044a3d82029c0070afa1bd434386830d0a1a0464b8c9d1932326c15984a7081e18a201dc00700a6001c749803b1e2e1304211403b800e00ec4f48f048077001c01d805393d2215201dc00700760184374805313b2261402b8f2100c63c243b291cd1bfa22bc45e88b500ba1acc205848f017a14cc54040538d0e1a141508241092e3b647388053062601042b14057800e00ec02b8e7109a613b477883a31d761b8c11c40578076001c321805680c300ec78f849513b226140304063800e274c4f286870d06031c27984f90a2a1d446fe8f1a80c3001c78f84f700af0e8c75d403b93d2001a00fc495048239fa003c03b1d263c5c405804b27d6001c2e4801e800f202c78b93eb0096001c00fcdbf08f23b5426086871ece39e476480571e55001e4058f1700c23dc400385d904ae3dac7b081c31e72007c73c8147087d007e4058f17081e3cac38080611ed61a1c39384b92566293c07440079e2e202c9f580071ece3c5c4058f710d061a147a987cf1d3a34545098f2b130a130427a8aff1d91001e00385f11ea6001c4058f171cf2133c25481471b9a018c36c81c91d5a3b240b0808a800f202c78b818d000e17241008e78800f202c11b81490282129402d8f17009611e404b93ed003e071c2c085850d7a03e4119878f0a0e001a100c257101608dc78b80611ee21a1c34186851ed61eec1008f530f9e08f468a8f2a8403178410085811c61095e4058f1727d63d9a11bc80b1e2e4fac7b38f171016063411b8e791ee21f3c05480610d0e1a0c34286dd047a3dac7648f2b0536016438084b91a2a19142e587571ec2120c79c423d9e2e202c0308f710982103c23a89cb0b923ce47b081c31ed508de4058f17031a4fac11b92b3047a080425984c104ae2db473f42579e2e202c11b92b3047a080426084b327d609047248f3084831a1c34295aa847b202c78b818d27d601847b886851cee3d747ad8df91e521304207847513963cdc7ab85c9038508de4058f1712f602a40c680611ee239e47b593451d91070e2898a2882ef1a0c3408d9b0cd6369a02bce4509e900ee405803b1e2e070c12081771ee219fc02b8201046e3a5c758823d08e628c211bcf710482070c1568f1702ee19fc01d8057040208dc7b081c3048201847b886850d02227c28f823d146228bc4c28a5f13661ad475b89a30562136412b42379d7e3cf4753823d046e26ca100c5e11395015e2ec805680773c5c15681c3048205dc7b8803b1e6e3a745098a0d130a28b411e8f3d08ea19fc75389b31d7d00ee78b82ad038609040bb8f710d0a1a0420782010076097c12c82611c2e147c7b086850d02199c16942618cfe3d4c301860104c209b4475862d08ea3ab212cc40f0566096212fc685280a528c19d8f5b04be39da159ccb311ca154212cc06109b205dc0e182411ee21a1c3428d810cfe1a142c1825905662f945fc878117ed0ace34282b31c36382c70c889f0cc20d6c7ab8ecd261a552a159c0ed19761e0465c42598cca0a343678ffc80771a0c3428d93081e1a1c341825900760acc3cc8c4a85671a0c2078259056619fc071858305ca11d4301879904da313c6208ba90b2a03b460642e58d063d5c6748ecd1d3a31545d48a1306b6278a159c6330a3e33a4620403b9ea619fc3e78e9d14262614301860104ce239441f86a108ea098474b8ea300760accaa582a11d3e0b7c9eb8e9884c33a74509898513663b22100c67f13b227544c292a7145e3a7411e82011eae26cc23a8eaa84b333dc33f86830d0237d46e385751cb61e64629892b1e5609644ec89d5130a4a9caa58e9d1d8509661ed825904c2234c34282a1151a44ec6fc94f885a73954163c7811ca10ac670985b11c35095e12b8e0e855b090428b80d284af1a0c34286811c2e16c470e41c382ee3dc42e48257055a070c4e58f1a855b172412081771ee20ab402bc6871e2e216423a803d1d923ab479c805713650ab678b85c906763d4a150c6870d0a1bea12fcdf91e51095e7b881770b9256a44e58f168127031c34386830a2a56bc04942478bc2282a0bbc06102ee3daa120c0611ed505de78b84c1099a133c0bb423d8a3e56f20bbcf2b02ee3d9a100cebf1d9a00f476141778cd239e2030cf1710161bc403095d3099a13042598f2b0de23734343868502ee125424b80591cfd05de37889d313ca572c7cc8ee480c3018478b40938d061a0428a95b080c33dc40498061040208f40bd8fc12b2219fca1c80170482) (q (ReplayFast.packedGroup 6 0x5e404380cf0e4a0f249a893670726436a067c911281e1d32055c07f01020d5c05580cf02f21082067c1fb00fe02041ad9351085a244414c80cf0e9a503c65192dd25da19840698bd50d4a01c4084cbcd0afe50b45e340cf839200449b380010ec102ae9a89367010e0e5405590de810f244404340aba6a20e4c9b34081a6ce4d444888cdf0ade33845438c13010233543fa8395010e0e4c86f408783064ff40384081950e00442b78ce100fe021c14e872519a60f24069852d0101021e5438c130ade338403f8cdf12024d44216891117620a0c976807119461984069833700c62a5466c4081aaf6336203fccdd007b01fc21b82491b524d440408d49007a318cad193711b5602ac038403d849201fc6d480811a924d440438dab007a10e403883f70157368c140890309de30da01ec0871b5609246d480811a920f641b2803d0e9a0f2406682bd039500f61fb824901024d446d18c37049e152c01e408780fe02046a493511b4609246d488b908764d2c1b28c3700c20e6c1c18d6b00061bfa040c36f00ff01fc038808701562f4406783d5049236a41fb83e527fa30dc6a48911010220a40d689491b45033e1ea934d1b5609246d487ef0fea36340d083f707ca4ff42208c371a92244403c8081035a368c1b2816681574d346d582491b52016c61b80d301320f949fe8d331a92244415f913b1b4626dc51e822a810f01fc2ff807080ff021c10c810300fd02961f28d2480ff021c6ac807f186e2a1c1488bd116862cfc6d183f708ba242c09d8daa80ff021c5e882491e6651f40e483dd0102004403f80a505c61a946d1822107ca093a03fcbd11ab251f407e854b00fe0d3c1a8832726ea033c9b3935108a215946c2810f0155033e0e48da3049a4f646d580c787ca268203fc54b0392004408480ab00fe0932055cd5903fa4d44216854b17a209fc06980ed027a252c994958b19e9021e10c824900b60a540088c37019e368c4889367018e05341288151023616143a683c91ad605d406981ff010e4c7c055951f130d031e0678da326a24d9c48882190492038c063858502ea545c1f28172818f4d4421693671222016c61b827d1ab207f42248295028a54e40848633018e06b41f28d48819f356414a8691019e038c12c854b028a047c2a742598286546c6d540cf813234cc02d8c37049236a4481827d1ab207f42248011052a05340a88109023e152c9b28d850d36093c6cb8a3513e6033a12bc56701a5093e66e8d490e9636a200fc86106f2007a124c2df04830b0411ec01107f200320b9c2db02e60b5211cd34726ce163a11bc6dd153d08ce92b88a124b1031ea5080c6844b22449b140e784ca039a111c3f50639078e475883706c1036e0f180da84172f4c5df8061179d080e89b851f206908066148d6d1a7641c46b441df852624d20e3d1191fd6486430991fb0dc60baa0e1c33d0b3625aa0cbc1df03ba0032003c0070f610636003939682ef001c35b415b800e2fea0a9c00702b5051e00387e281e7001c3a740e9800e347a068c0072979031e00389728183001c13140bd800e24ba04bc00712e102560038a968127001c523406580ca53b2048ccff01a5022e0a88153023e0252031c0ed00e101864818ba7050a06b41ed806114721a5c319806317aa4d3403891130c762f245e688870b39018e34b86331052080c1088639179201c45e6820b03d9018641483db035a240c4b089b514fe33c41e0901317ea01d415e871d0a6e2ec202bc8470d22175c348846a80a70fdc5d3403d8a9e18fc235401f8dd21ea436b40179ade2f540418c3a800f001c78b86f5003e005c795880b1e2e00ee26092d2804f1ba42d9951f0a36140ca9b401f9e2e001c37a801f002e49c42ef8f52803f005c00385931e2e474437a880b1ec227a49698ead1b9a12cc2e680631cf1005e00f8f17002e3a4c40580070dea12cc23b85e50b9240dc2118ead1cf23d847b3809309723ce42078f2a803f001c00b84b31e2e007c37a8477051e40dc00c802710ce2194430880306f2273c0064027802e12cc78b828f0032001c37a89570d0a1a043a289170e1a0d7417b8d94803f001c78b86f5002e12cc7498027003e00ec7a088bd2aaa28843b18503122d00ee00384231d4e15f479e82250d061a0428f8dd11cea04cc0798943128a28bc4c1865f0c86172442c8ebe803f001c2598423007615f400f8eb0807712cc00386870afa00ec2e485df01263d5c2d48a0d13ca1064ae58f751f563ba201dc3cd000d009e0038f170dea005c25984231d2615f433f847712ae1724013801f0d063a9c77c8ebf08be3cda013c6831d9a3ac4781845f1ead007e28a80d2802f3c5c405803b000e1a1c34186850d021bd400f80170c6600f402980271bea37b46f98b671242082c45388d10492129c34740278c663f9412780070982009a029c01f1fca1a1c3418685051a09241058053098215fca058ce71c65014e00386f50d061a146f8847712ae1814976403d803e18cc7f280070d061a14207803d051a0924998820b0afe37c44ab8602807b007c20786331fca093c00380278dea009c30180910bbe111c8fa40278c661a0c34286811c9e082c1458248802f00ec405801f000e1bd47b085e50afa230c62484c10026005400c8017007a13840298061004e15fc3328504804f00ec00387ef11b2) (ReplayFast.packedGroup 6 0x245c26384b3038d012e02583e10fad03ee5ea8c3b1ade36ac27d8dac81df00944e680ba80cb077403240e9841a034a05fc3c7023a38142ac8bea8153024c51a4033806625e2052c2b91b5102162cf80d28103021c9b34055810e14e2022c6f5001500c6a5184c5099e12cc6e0804523e2478c38091e527da1be488891f100620b5a01dc6e90e89002e0579036800b001401d91b2800b46cc02a80051fae40dc005808108d646f2005c00b238e46f404291c9014a1ee46bd40a5a39202048de80051fae143c052843f237502060028fd7015e015404040a5a39241340028fd700aa14748d98dcd2379020681b91b2807700145a68fd6801700147eb8025237a4d9c2354005a366002c00291c700ea4fac01d84b3098603a400291c70076130c00593eb237a01d40068a8500aa02948e493090102095407e8540814b00148e3803b098646e403a800d061a451c383805900164fac8de813905be1f040cc955722e60cf42438e2d00de00246b281be8077002c03a8b4f0019002e00291c70076472400580a3236500ee00291c701a64c2c3c98511014a46ca005c005238e46f401c806e800b001438e8075096206da002c71d00ea002c0db8005098246ca002ca1523921c7403a91b909b619a4002904c80171c7400591bd142a01bc8e44033904621e43f888fb01264fea002c05525a600ec938800b237217240548ad100b242a48b98035053e07a408180bf040e086400291c30bb207b2005c0af1fae12cc09591c707e20b7c0778adf006647248d987bb00aa00ec8dc914b00162962077c3f1015e0c9407791df239103be8de80af01de413426f80fd01f64d34a4e91210ba6153a07dc0ef209a471c8de87c5015e137c6d580fb23960e7c8e891af114a471207dd1c7237a1f146d580ef209a0fc445091af01f300ac29d40ef815e4b9a019d04d2366471c0578fd7006604ac56f84c1239218648dc40e99fae44248dc91bd00b214aa067c58d027d031e129825b04ba020c09e821b03a902ae8698c36814703a405580cf121a133437580c7206e4fac07e80ef01460a5ca088989039e15f425d40a3899a1bac23d8019018e02ac067890d08ee1ce429e86cd01fa03bc009858b01f2237443780a30f42078c84586cb05b903e626686eb060e02aa077c0c7099a19fc3759037063903a606384cd0dd611dc05580cf08f600641e9883513ad033e02980ab099a0ae42c840ab818e133405540c7899a05fc1fe8052815719fc37590371b3d029626686eb08f600641258991002611dc33f903700a628445538a430aaa547c3b183f3120e142c2c481e3063a28cc07786cb0b15028e2c8858b18362434a048839146501b696d815d00d902361e1848c810f0fd40294085856a4d9c1aa808501461a72042c2b526ce008450886f114a602040428a2309ba1e4c21e805d2a3e3f041ef878d2afa1aa458d93ec810b372433687928103328c051940f00ba1d0c02940799bfe014a02ec7a30f25012e3738c4c80131bac93880090096017486a93eb09a22bba02ed3eb21aa13440048bcb1aca0a240d090390e42055402e802b00460a943d2943b01f60f9c1b883aa80bb00249f590d509a20a245e58d650e4240e40d080f90096017403c80fb06e21e94011800107c5008e11180528013014c808800921aa40440118fb50e86000c7da93eb24aa01e486a85c90e760b7c26884c30966012c37591e52452494c7ff90cf00b2228401a80811ff6449c32e924d03220efc3f591cf162e1db4845852681033ffc867803505be000487b810304320232011c6eb24e2008c9f582212a26040a011c08114a64fac86a84c300960b3ca9f802281034fac86a84c301fa28aa03fc89f23cd01de10e831c80df1f0409a40618f76003a029c24100de01845d8805319b60a1c03f8f33120251f407e9565146a26fc03b83e5018e0dbc2ff8ce1199a1834038844910fe10bca1387b303fa0344410809280ef01fc03780611762014c66d9565147229fc4da8a41146a15cc1438f33120251f419e8ccb089620a404082a71826127494e876b227641cc0d687b50e3e01dc09782c505d2024c0a98097131a1044179408180fe01bc0308bb100a6336cab28a351e6624041fb92b918c617fc6708437199a18343d980e880c301fc037947d067a3ccc029835b179e1cb41ad8081177e0f64030849d07ee4ae454185ff17aa28f4108807081032aa448083e5018e0dbc2ff8bd517824e3c03881fd042223cc3c2875d146a1fc43f987b30f820204074406f80b60044037800c810303fc9ec406f81320a54040845b11f2016c029807f010a01bc66d83e50002095c202408580b601fcaa18053057a021415e805b00fe550c02980a48103016c029807f0132550c04082bd010e02961ab8d311a6a2b0405240878132020415e805b00fe550c029808599be336c560942e8103014c037951b088210dc357406f80b60044000861080a701bc042807f01020d6c9b3809900a5021603f947d00b6550a037c911010e4bb4042872501024d9c0e4801102ea244414c80fd081a07fc22283e526a20a6403782d4810b021c03f808106b64d44216936707aa3ccc480872d06862f5422083e500e22efc13e80851946198406981090d4902160e480851e99021e055807f01020d6c9a880871e6610843fa844317a9021e03f808106ae)))) (q (q (ReplayFast.packedGroup 6 0x16bc1a6402389a6021c01181f1001a0e84649402389a6021c002800d0e86008c02489a109a613347f580ab007a134c26684c70966071c01e80dd006e48648fd86e300b2029c49383a10256476406b846d242a54ac90040dd810e17fa055c4cd223100f60108a028047134c043803d010e134c011839f071a0f2a01ec03d073e0c742f1403d934217fc9b3854b08ae115429c842911c6099400681e50bae0e8c0df80ab007a0ddc0c2871106b22adc1ed842f1b5d035e2f4857b2b8d029e61f90b6814304a4176409f813e044c6c5409f80a62f2405285732b0e01c41ac8d2d0d822cb42168443086e35546c8887f03fa4bbc218814327b228d451b8b31166635043bb877d220a26fc9948a7503ea2654528879b06ce291204ec3ff10222dbc46d88dd002212da04dc82907b6322a046c55f0b5a2bea03bc0d701be152202ed24926b2201201fcd9f0649009e11093210e2100868ef8a6d004e0fd439d843d00421d0ca9191df14a6548408c87650119008621e86e90f2622f440e92710e12041a00dc53f00ed0046008801b09a61a9200dc01b063603ba00dd3670023009400d81032302006c008809f00a600fc6e880250636040406a811b004209149b84021804a040a00dc0d3013e00840128a5300a60c6c00d87430e7e009c02e809f01a63744399405d8eca122c8e6401b813e034c6e8802500360dcc02e842480373744069809f14010046012809f044211a4265801b0022034c010cdd11401006e529812d2a510046010809f004a088423484cb14a6004404e801a8043027c012822108d2132ca87814f01a637440588271026a0084000809b01420b840b7409b804a294c1108469014e04d404d84cb013e02c41ea812f137203740f08123026504d60128469016209c404f82210996543c0a7820f000904ce0538100825f151c002412d8d7a1b343b2823e823b02944d085ff086e4d9c1bb80710f4e46fc195852e8237198c0694021a3be0082084c88b111e069a07fc1fd10fe0632067c8e5019d03ce3dd80a4818f36dc0b440a5810e00f601e93671b4500f6029803d01071214038403d80a60fd40418bd1013234cc02d8c37050200f402980a50a7243b41b18dab133a0844329892d147228d451b89b5137e4ca421b8d59291e03d44798c05067e05f489d81da8107020c61b80ff00a60b042008c63066210b4436807508ce35ea041cc0100a6020c21686c10106014c6d483f5085a2d0c59f845508ae568c13288e511c636ac09d8d5918d6109c6a4836507dd020e04181ad1a92014c5a18b3f07ea26841b78dab02763562041c1c9025608640298b43167e020c6d4849f147225841fa89a11b5604ec6ac836f0211020e09582810d22014c07e8403023635ac23480830d2a28e451b8a3b14822584994894d018e0754116812d01e6056c2268d4903de34ca08dc0ff102a014a07fc0531b1a443407f88470806243c31b80a5040a0b040d9842d17a209ec61b80711cce35ac3a18dbd1b2e06bc08d81330272461c117411b83061dfc0ea813712be4ca411740ff80a60fd46c68da900a603fc6d48d8d186e0a1408d8bd10a7243b42168dab07024ea46a4887f06de356208dcd8d1b52443461b82850d2e28e44b08053023604260848d48823736346d4910d186e0a1434b805316862cfc242836f134201c46ac947b1b5503fe02d8c6328b22f44216890b050e36ac07f93a882132b4c15d40ff90fe48e207dc9fd1af903a613f80ed003103669ac81d303bd033e1e8801081870b7c02940b781b2001204fc025043d022e2a5808a80931bb4024403d85be00f2048c2a90425001e3db800680e712cc177404d8c9e460a025c911008f021c9a3401baa7e11fa00cc7810349005656a801a8007066c0438041009a014c192804b00e6005418e870f2a6e48f429c95a30006315c0d187ca802b068c043801508ae2394025845504ce0f3c1b2827b2b46014c020804d063a0b2429c837726e201c49b3804702f6165c1c7836f0f56030c46780b6802b014c020804d010e0c949b3804f008e005448580190966027c263809101d1027e0268041009e011c0e340918486068c33e40198082021c9b3801508a6011c880808726ce012c020804d00a60c74164804f0026049c1c392f30b220bba00ac0fd0096014c020804d010e0c74164832526ce013c0238019002a004c22e934727ca099c0488445108610dc0c984430666027c09383610b223fa204fc8430e82033c04f867b0c42034a048c8eb070e0f3a039caf90bf9012e020804d00a6021c192831d0e1e03f402780470032005400982dd00e61cfc4878637040a1d0c134834f083e21f4025844504ea078c3b8854904720242039c10912161e4c084890b11c6004c020804d00a6021c18e83250e1e0b74039937108aa1354132801300820134029831d064a1c3c16e8099008e006400a8193092203fc213832f17ce0e3c23e80fb018604cc05b40ff86721b34aa3852480e7042448588f9002601040268053010e0c74192870f05ba026415e9367008e006400a817b085a10dc2ff819300e203fc24885970abe5024110811b00be01cc3e38a3903fa26d46138d392276356a08dc2e303d6163a084c013008201340298087063a0c9438782dd01fa005422e845704d20d3c025882f01ff00540268041009e011c9ba83390122) (q (ReplayFast.packedGroup 6 0x11c052800f004200d400c802a804f00940068045008e1bac007804b004244b40a88d65004e2a1402891d10e1e448489484a112d20452025c04700130094007800902a101160228025001e43da023c047009501469a68084809700940db4047804a003c8a68151005603e429c4045801e035c29c40338eee00ca020ca5300ca010406d403989b600ba015c00f0056054403a814b007200bc0528087052a55a4023936711f2022c87880aa805700ac012c08721da0094052800f0f2611ba015c053010e0a5402a800f005e2f2c6b281551db62d3c0158afd008900be061804b00aa333c041804b00b630a404393671ad20a1404c8d292ad235b48768d6f014a2c9c02388e5085a08440178a351a7610dc6a7887f00a207f41a080d08097012c0294051811201ea025c04b14ba35a2025c04b00ae1a4493d8051024e30a46b68087165a2cda025c0570d2249ec10281b3121e09a407e812700e20d3c30b882f064e012a02bc3f526ce185c2428051024e11a46b48d6f00e2534ca048057064e18dc9ec84371a9d01466499459080251a448580510bfe10dc038812708d235a46b78d4f10a65022028d459121623e4a348c93058210dc09380a51ac235a45e18d6f1ada353c596879d2aca112443f80a91a75012e6b793d91a9d01160138320806b003c7ff4019a4a6003c06184b302561b8c3dd893700b249442619228801f546c02983f50a7210b49a388e511f20a545c3809907760374025805b014a01c400782091aae34c461a8da71b4a21fc3cf827d0032360c08b81471a8e03445448da702ae034c0fb8d0c80330a54022811f029a034c0718018801f152c1fa934711f20374038828101a619443c980a50a7210b414a8b87001e0bc438e80350f02013446b904e806b1944140854b0d3228dc994800f008a016c6ae8c3b03fa1d6c3638004801f003c06384c123be028c022812b160a031c06f80a323be13040078035000a0fd425980450256192c17c8cdd1f9646d43dd816d05fd00d602283d5036d003e06380df0002001476a84c10b02477c25980a3008a04ac0698051016e00d42f385e100fe003c932851f20ee4ccc06a89f90c5501fe8ef80f3016d00d606580350f761b6c428900f21be032491b403581963b542e4900b21b648cc01a808f03a2016449c856125b2061c0af816123524984a7080ef070a089c8f84051808a028c06380df000200148ef84c100a2024403f40cb860206aa048c00510e2016c079900b21b6074461c407fa1ba49a4806926d246a2ae401a8303046d014606380df1daa172426091df0966028c2f0807f05be0144934926d24c609ac91a407f800201fa028ced50bc2179c02280a3018e477c06f800101a617240288581064603cc932800f0a3e1e2c83b814102924ccc06a931d094a18ac3668091073a032a06fc11313d21bd406384c123be028c0258045025604149388ed501a6037c1ca934b0f99041609580450146031c8ef84c10226046c23885e50bbe046409580450146031c8ef84c113d203bc089811b0b02034c28f812320ee4ccc06a86351ffa0412091c0450256028c06391df0982044c079811b80022c1208cc12b008a028c06391df098227a42f280ef01a6003c28990c91ff22abc9134113814601140db80fb873e14e2077d00921b249949338aaf2461037e4598b050a3e080c83b8f8905864192063c0870cfe028c02281b680ff0114006406781ae021cad140318062481c06b9541018e27a4033807f23d9031e8f589e900cd00c690380311bc6494a018d20701ae013c0798de30062031c4f480df09864784450922e81bf03bc8f440c7a4b6130c91640319bc600c493a925a8063179c6f180df13d2031c0188dd101df228492e40df890201d493a84dc809f035c9038087009e0da406f805300160c8a033c9e10465013e043804f08f2108c02780ef0cfe014c07b8325033e019c29c823a81af481c06180d70202108c1c99255139617242f385e1249e49343e780fb022625bc92985dd14f226141ce925524a61b8415791268227495492687cf20d60e74286912681f7211c07d41018726481c06180d70226046400584c5074249449148701224e12cc08087348233481c0618113073a06da089c39d224e0e842688fff098648a402c84b324aa1f9c083c0091e49040626e830f264103ee99080f78dd62ca2077c28f10e1035e0619207073a035c1c980df863e014a06bc71d0dd60e741c983a1070e00246e89163000a3ffc92a919f224e0bec81983b312f6554c94d8165112a493491484c3048d031e8018b231fbd02b606294b32209015e15e8053024e0b241004027804a088a005c6f90016015c37c8131229a00046e8805106a6009c05640af88de0292013c0a5015e009c0e6846e815f058c26b402781fa4d9c151803d01ee06f41c684ab004d02b602b80fd0df204c48a680011ba201444f680c7032a4d9c0ec803c80af453405883d6808b0114012805711de02b2054c829015102ae02d8c391b4a55ac51c81f913ba03cc25f40a7800a485c428921a80af477c02b8087008a02b401280b703f1015ea8d854b015e01d446480fb010a029402b84bf13be28ecab6804b02ad015e464872b01f5011602287930c2e02b2022c025008a0bc405240498462164201ec0a5237e1c4402b857306b2308c15d8d24806f) (ReplayFast.packedGroup 6 0x308c01a803d1a62029469b8043038a01c40748d2a806b308c2b780c3199209dc33a8071085a34c4052804303fa24145ee8d2a803f007c69b80350ade34c201ac037003e06c469b401f80d600d4698828b01863324102801e806b349c03580a510fe030c6648049006a322400f86c1085a010406940359a4e01ac052806d006a03a46d8406d885e2c54588801d008501ae0618a5d199100de01b803d803e34da01bc0c30c2e332200fc043003e030c2428cc8803f007c0c2402d885e007200fc01f01a5009e3d987bb02ed007e2b480ed0286029434880c31992007c0e483f501c60dbc01e401f807200da00ac287050a0142007c08700720054048800f1ba2133400f90f700b9007e00784cd1ba200c406b80632b463c9402b4015801e1334352400f810e19fc0078dd10be5003e013801f043a564c37585bf01ee09bc036801525ca1f842ef807f261e003c281402781ee007c10e826f121e293200fc0a3005a007c37580f704de1c3c41d83890ba9007e07e86eb0b7e00b407b826f0e1e140c00f8005015601ac07b881106d209bc6e881f10dd61c3c05280a921ee01446128c2d1876309c1ba895d10761e7408788fd04f601c42168026805b03dc016826f01ee2b943878075082a02a203acdd106d209bc0f890f7020e0142039cd4d1876369c0148dac80c3018402b401d83fa23f42b986530039019695b854f240d018e06e8068807f1afc01f4061814a0d6c670405d81a6029402e80811869017606e803780a215ac031805d00e20d6432888e1184628dc4f7803680bb0144034806300f241e201bc03709c2148a01bc69100a215ac034806320d60064012804d00c1007600e817d0f8d00be9a48a3714ea4ca451a89bf050e241443f8c8d101e03d49ec8c05085e4b8c9b080eb02be44141b38999132e256453281870ffa001e0039070803b4d2451b9329050e00740c080f4800f20a42259349146e29d451c8a7f136a258451a890507b641cc0ce949f0136404c3e8815f00fa1ca4440898f131a256453289ab03121ffc1b68007101d009e43f81fd0892009c1dc83b70182270a013c87f0892025401389c5076a3012013c27f01fd002e00580270732075c1cf80b10c6e00ba013c03700023bdc01380a6806f014c0008ef710e20c2c052804b26ce01d46d286171b5a121403892ef06b228d469a89bf006e10a41938437291e356a017d36706161154214845704ce033c01e402ba6ce00f2010c5f906121352009c087194601940cf81c500262c0c970802100e600ba010d2b900560084032819f0526066c04181c500262c0c970867b00ba0874063805280bb036482c856d0196031c0668cce804301940cf82930336020c010805d038a004c97086c31bb605c495c867b0ada13f4476808e80bb074c9708293038a24340c5805d10e22b9460d8833005615b42a4867b09fe021404e4021852601940cd8083038a067c9708021121a062c02e88110cf600ac044856c80430e8c0328021052607cc192819680cb079c48880b51f75017602e870d0e2a21ca00ec653269228dc53a9329146a26fc520857311fe11244078c0503fa323443f93d901ca22a43e881a9012e019405e40138026007437b82930105019608580ac809b1eb4050404983920232020c5670099007e432801e8073014c1fd80fd00a6012401c818f06960d3c16682cb016602ec02080db01ce4d9c1488b8700ca4aa402e81c08177014c02486588167014c02480b10caa215a03bc07900ee029201cc2910092014c05981d326b207c41928323126a0e8c1c592db00720e744be8ed48167014c0588049014a4d9c03c8077803211ba024c053014a4d9c631829128b2035416088f915ce01242cc80b3016e022c18e80b1037200142428b87017601c407187b30ee6112443f88f3146a212c0494049852203f4029804903e60c4c1a5404981de014c9b3829101fa09b413981b503760d3c1a89375062607c4001821500ee028402480de80ef049403b80c881df0a445c3805281c70b4402340df80a6215c3528c630a9e040206dc0a500f211ba05fc28104fe0152054c0a9017e00ba06ac90b2739032e3d688f48193085c032804e818f0c7c0058322805355b451c8a7f136a240c1ed81ad20e600a40ac82e88073416401c4097889a043404b40098012082a020c009008100f6004803c80930024024409f8012027a046c009011902fe004854c801f003c08440bb8012047205bc009237d02d600490008167002438840ab801e0892037c00900dd007e007801e802f002400b40a9801202fa04cc009271d0246004846a811f003c059408b80120dda044c00f09c9021600789ce8107003c4d7407f801e234203dc009225d01d6004950c80d3002408140658012163a02dc009155101660048aa480af00245ea405580122f3a028c009174d012e0048bd2808f00245e04045801e1b5a021c009177900d60048bd6805700242c5402580121632007ca530013021c9b38009004a003c14a8bcb1aca3b6c2a7400b8086009401580b500d202ec18c802f006a002c25a4035805600947919000805700ac0008c62805700ac2a3839f08b100ae00080271dee00bc114802501fa02941a587110e56485a013c4a9001500863748d9e8033003c2c84009810e003c9038047003203ec0044019808e00240138025001a))) (q (ReplayFast.packedGroup 5 0x17c2b992ef000e28e451a87f5143a29fc7b7926d11aa009a009c01d085e356a003c0a50ca6001c612802f184d001e0528653000e34e458e8b190059004600183bb04d2000431b839f001609e44388ae5062200c4007c3590149000e04380a50006268431b85e3001e00446d3857300e60d6401b400f8006178c31b8079001d004600180790021000e221801300060fd40304003814a110c0098da70ae630ec0018dad00c2005e15d8359006e3532001c443002630ec2208071086e10b400d87ef102e000c04f4013810e006403c85e3002e003e01280a5001e00d43e080230025009605280790372004c2c38359006a00f4015803a802f10b421b844100e2006400e80bf014a178c47e8079000a003c012801706b2212c3d987c1113200dc049805f146a1a4a00cc3f9088201c421b801b0fde205c1d0809f0032060c61a88f3184d006e05285e3121e135c4388a4d0372006c009823906b2011200ec0a5168e2d2c6ad8da5003a30e2010cd57184e00a469c4011801e004445080168007060c001401f8042007a022c1c1003d010e214801e807f0adc00f400380060d7a01ed4d3003d00de596801e806b000c8da403186a2007a015c2cd003d00960018ec68033000c8414017800644e2009c003224d00460019110801f44dc001c053000600ac00780111fd5000e03c83f505560044192800f2432034c052878107ea0aac008832500620064009800300de008c903400387ea0aac008832500060e9c0379207098e4d9c30b8437004a070404540138026005a00cc3f5002207c400c805d03a2001200cc031216d005e00c856f002d000e02980030063003c015400d821a0444078400380a60fd401a800d00620044155831d059a000c3f086e9038601149b3845509aa20ec134877100460192001c07900620aac1d7800d00220c7416580370242000c0b54037801a0aac008831d059200c4292803505964d9c26a863700c600fc9ba80910966013490380e1038d00d6029802b80225412006c05307ea00340189370801b00ac008800c805700c463180310c6e00ac01895a326ce0d941b780a500e200d405b808b09d2038a018c387006201ec03482350b6900c61be801103e23faca0a861300a1004e0098018802300dc0298011007a27a452e83f50122006400284cf006100f600880a500f20bc2018c8710062019c8958dac803300640dc804e806f021c01b803d099e01e400880ae807b00dc25980c3002201e405784c9242e42dc8fd82f1017100de9b3801100ed00d601c805c803f030c6648035003e10dc2784035803e10dc0618cc90d8200dc698401f803e308c1608d27003e) (q (ReplayFast.packedGroup 3 0x1c402b804701321a9c329887f03fa1e144798a35146e010404985010efa4ca44108825109603d40688033030224fc0064003847a100c31b842d036601c44878847000201544178617008e015c43f85bb0f0a1b84052800100aa005443f80410ca607f40288905042214042dd8a35146e26fc9948417291e03d436980c503022c82000c039000600042f180a50022000c00089a1000a369c61d8dad0ae6005a002c003000217fc003845504ca003c01b801f00860c9c320802b007e000c00085ff00e20044009800b000a3cbc02f93d90041001e001842d086e0e7c0078037014a000c00085ff00e200440098079000a) (ReplayFast.packedGroup 1 0x8726ce00e402980a50002000c00480370f3e11341f6805100aa012c00a890500b2016c242861706de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37205 : (runProg 6 (evenMask 217) (s37205,get4 s37205 0) p37205).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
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
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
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
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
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
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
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
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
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
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 43] [30] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6213 := (m.poolC false [17, 43] [30] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6247 := (m.poolC false [18, 27] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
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
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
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
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h22 h24 h34 h44 h86 h88 h90 h96 h102 h108 h120
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s37205 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z2991 u26 26),Z6866,(R u1 Z3 1)⟩,⟨(R u15 Z630 15),Z3691,(R (R (R Z7743 u34 34) u44 44) u108 108),(R u15 Z630 15)⟩,⟨(R u96 Z1437 96),Z4899,(R u96 Z1437 96),(R u96 Z1437 96)⟩,⟨(R Z2236 u108 108),(R Z5791 u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩⟩,⟨⟨Z158,(R u63 Z3140 63),Z7041,Z158⟩,⟨(R u15 Z762 15),Z3861,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1765,(R (R Z5084 u22 22) u86 86),Z1765,Z1765⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6031,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R u63 Z3269 63),Z7225,(R (R Z296 u86 86) u102 102)⟩,⟨(R u24 Z987 24),Z4236,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z1917,(R Z5278 u102 102),Z1917,Z1917⟩,⟨(R u49 Z2597 49),(R (R Z6516 u44 44) u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z470,Z3493,Z7471,Z470⟩,⟨(R u90 Z1317 90),(R Z4640 u120 120),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2063,(R (R Z5391 u22 22) u86 86),Z2063,Z2063⟩,⟨Z2767,(R Z6721 u34 34),Z2767,Z2767⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3018,Z6892,(R u65 Z26 65)⟩,⟨Z686,Z3733,(R Z7766 u34 34),Z686⟩,⟨Z1491,Z4935,Z1491,Z1491⟩,⟨Z2329,(R Z5809 u102 102),Z2329,Z2329⟩⟩,⟨⟨Z179,Z3195,Z7099,Z179⟩,⟨(R u49 (R u1 Z831 1) 49),Z3885,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1797,(R Z5158 u102 102),Z1797,Z1797⟩,⟨(R Z2503 u108 108),(R Z6131 u34 34),(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R u79 Z340 79),Z3325,(R (R Z7260 u44 44) u108 108),(R u79 Z340 79)⟩,⟨(R Z1019 u88 88),(R (R Z4266 u22 22) u86 86),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R Z1945 u34 34),(R Z5310 u120 120),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2653,(R Z6563 u34 34),Z2653,Z2653⟩⟩,⟨⟨(R u90 Z504 90),Z3547,Z7614,(R u90 Z504 90)⟩,⟨(R u90 Z1333 90),(R Z4724 u120 120),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2095,(R (R Z5411 u22 22) u86 86),Z2095,Z2095⟩,⟨(R u63 Z2824 63),(R (R Z6743 u44 44) u108 108),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u127 Z3062 127),Z6928,(R u65 Z63 65)⟩,⟨Z715,Z3764,(R (R Z7809 u44 44) u108 108),Z715⟩,⟨(R u96 (R u90 Z1538 90) 96),(R Z5024 u102 102),(R u96 (R u90 Z1538 90) 96),(R u96 (R u90 Z1538 90) 96)⟩,⟨Z2355,Z5837,Z2355,Z2355⟩⟩,⟨⟨(R u1 Z195 1),Z3223,Z7139,(R u1 Z195 1)⟩,⟨Z936,Z4056,Z936,Z936⟩,⟨Z1845,Z5188,Z1845,Z1845⟩,⟨(R u113 Z2528 113),Z6204,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨Z383,Z3375,Z7292,Z383⟩,⟨(R u24 Z1132 24),(R (R (R Z4302 u22 22) u86 86) u120 120),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨Z2024,(R (R Z5345 u22 22) u86 86),Z2024,Z2024⟩,⟨Z2689,Z6623,Z2689,Z2689⟩⟩,⟨⟨(R u79 Z555 79),Z3591,Z7671,(R u79 Z555 79)⟩,⟨Z1366,(R (R Z4787 u22 22) u86 86),Z1366,Z1366⟩,⟨Z2131,(R Z5621 u102 102),Z2131,Z2131⟩,⟨(R u24 Z2875 24),Z6776,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩⟩,⟨⟨⟨Z113,Z3099,(R Z6999 u34 34),Z113⟩,⟨(R u15 Z737 15),Z3816,(R (R Z7834 u44 44) u108 108),(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5057 u22 22) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2375,(R Z5870 u120 120),Z2375,Z2375⟩⟩,⟨⟨Z244,(R u63 Z3247 63),Z7171,Z244⟩,⟨(R u24 Z971 24),Z4140,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1871,(R (R Z5207 u22 22) u86 86),Z1871,Z1871⟩,⟨(R u49 Z2546 49),Z6283,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3434,Z7374,(R u1 Z415 1)⟩,⟨(R u24 (R Z1205 u22 22) 24),(R Z4460 u120 120),(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨Z2041,(R (R Z5374 u22 22) u86 86),Z2041,Z2041⟩,⟨(R u113 Z2727 113),(R (R Z6675 u44 44) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z599,Z3661,Z7698,Z599⟩,⟨(R (R Z1416 u26 26) u32 32),(R Z4865 u120 120),(R (R Z1416 u26 26) u32 32),(R (R Z1416 u26 26) u32 32)⟩,⟨Z2171,(R Z5753 u102 102),Z2171,Z2171⟩,⟨(R u113 Z2947 113),(R (R Z6834 u44 44) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u90 Z2998 90),(R (R Z6874 u44 44) u108 108),(R u1 Z7 1)⟩,⟨(R u79 Z647 79),Z3697,(R Z7750 u34 34),(R u79 Z647 79)⟩,⟨Z1452,Z4909,Z1452,Z1452⟩,⟨Z2241,(R Z5795 u102 102),Z2241,Z2241⟩⟩,⟨⟨Z162,(R u127 Z3154 127),(R Z7058 u34 34),Z162⟩,⟨(R u79 Z786 79),Z3873,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1773,Z5098,Z1773,Z1773⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6063 u34 34),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩⟩,⟨⟨Z300,(R u127 Z3293 127),(R (R Z7233 u44 44) u108 108),Z300⟩,⟨Z998,(R Z4244 u120 120),Z998,Z998⟩,⟨(R Z1922 u102 102),(R (R Z5282 u102 102) u120 120),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2621 113),(R Z6539 u34 34),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R Z484 u26 26),Z3500,(R (R Z7573 u44 44) u108 108),(R Z484 u26 26)⟩,⟨(R u90 Z1321 90),Z4660,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R Z2078 u102 102),(R (R Z5396 u22 22) u86 86),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R Z2778 u22 22),(R (R Z6726 u44 44) u108 108),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u63 Z3025 63),Z6898,(R u65 Z30 65)⟩,⟨Z691,Z3742,(R (R Z7777 u44 44) u108 108),Z691⟩,⟨(R Z1497 u95 95),(R (R Z4942 u22 22) u86 86),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2342,(R Z5813 u102 102),Z2342,Z2342⟩⟩,⟨⟨Z183,Z3200,(R (R Z7113 u44 44) u108 108),Z183⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z3987 u22 22) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1812,(R (R Z5162 u102 102) u120 120),Z1812,Z1812⟩,⟨(R u49 Z2511 49),Z6144,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3331,Z7274,(R u79 Z346 79)⟩,⟨(R Z1046 u22 22),(R (R Z4276 u22 22) u86 86),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1977,(R (R Z5317 u22 22) u86 86),Z1977,Z1977⟩,⟨Z2658,Z6579,Z2658,Z2658⟩⟩,⟨⟨(R u15 Z513 15),Z3557,(R (R Z7624 u44 44) u108 108),(R u15 Z513 15)⟩,⟨(R u90 Z1337 90),Z4746,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2105,(R (R (R Z5415 u22 22) u86 86) u120 120),Z2105,Z2105⟩,⟨(R u127 Z2849 127),Z6748,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3073,(R Z6972 u34 34),(R u65 Z67 65)⟩,⟨Z719,Z3771,Z7813,Z719⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5028 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2359,(R Z5847 u120 120),Z2359,Z2359⟩⟩,⟨⟨(R u1 Z207 1),Z3227,(R (R Z7147 u44 44) u108 108),(R u1 Z207 1)⟩,⟨Z948,Z4096,Z948,Z948⟩,⟨Z1851,(R (R Z5193 u22 22) u86 86),Z1851,Z1851⟩,⟨(R u113 Z2532 113),(R (R Z6215 u44 44) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨Z394,Z3392,Z7340,Z394⟩,⟨Z1168,(R (R Z4306 u22 22) u86 86),Z1168,Z1168⟩,⟨Z2029,(R (R (R Z5349 u22 22) u86 86) u120 120),Z2029,Z2029⟩,⟨(R Z2696 u120 120),Z6640,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z565,Z3602,(R (R Z7680 u44 44) u108 108),Z565⟩,⟨Z1381,(R (R Z4792 u22 22) u86 86),Z1381,Z1381⟩,⟨Z2136,Z5649,Z2136,Z2136⟩,⟨Z2880,Z6789,Z2880,Z2880⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3115,(R (R Z7011 u44 44) u108 108),(R u65 Z118 65)⟩,⟨(R u79 Z744 79),Z3829,(R (R Z7846 u44 44) u108 108),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5069,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2381,Z5955,Z2381,Z2381⟩⟩,⟨⟨Z256,(R u127 Z3251 127),Z7181,Z256⟩,⟨(R u24 Z975 24),(R (R Z4189 u22 22) u86 86),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z1879,Z5239,Z1879,Z1879⟩,⟨(R u113 Z2569 113),Z6335,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3452,(R (R Z7391 u44 44) u108 108),(R u65 Z437 65)⟩,⟨(R Z1257 u26 26),(R Z4598 u102 102),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2045,(R (R Z5378 u22 22) u86 86),Z2045,Z2045⟩,⟨(R u113 Z2738 113),(R (R Z6680 u44 44) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z608,Z3668,Z7715,Z608⟩,⟨(R u90 Z1423 90),(R Z4872 u102 102),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2181,(R Z5757 u102 102),Z2181,Z2181⟩,⟨(R u113 Z2956 113),(R Z6841 u34 34),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u90 Z3004 90),Z6879,(R u1 Z18 1)⟩,⟨(R u79 Z658 79),Z3704,(R Z7755 u34 34),(R u79 Z658 79)⟩,⟨Z1466,Z4920,Z1466,Z1466⟩,⟨Z2312,(R Z5800 u102 102),Z2312,Z2312⟩⟩,⟨⟨Z167,(R u127 Z3165 127),Z7073,Z167⟩,⟨(R u96 (R u79 Z790 79) 96),Z3877,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1783,(R Z5124 u120 120),Z1783,Z1783⟩,⟨Z2454,(R (R Z6081 u44 44) u108 108),Z2454,Z2454⟩⟩,⟨⟨(R u15 Z314 15),(R u127 (R u96 Z3300 96) 127),(R (R Z7243 u44 44) u108 108),(R u15 Z314 15)⟩,⟨Z1005,(R (R Z4253 u22 22) u86 86),Z1005,Z1005⟩,⟨Z1928,(R Z5289 u120 120),Z1928,Z1928⟩,⟨(R u113 Z2632 113),(R Z6547 u34 34),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z489,Z3517,(R (R Z7600 u44 44) u108 108),Z489⟩,⟨(R u90 Z1325 90),(R Z4684 u120 120),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R (R Z2082 u102 102) u120 120),(R (R Z5402 u22 22) u86 86),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),Z6731,(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩⟩⟩,⟨⟨⟨Z35,(R u63 Z3037 63),(R Z6907 u34 34),Z35⟩,⟨Z697,Z3749,(R (R Z7787 u44 44) u108 108),Z697⟩,⟨(R (R (R Z1521 u22 22) u26 26) u32 32),(R (R Z4946 u22 22) u86 86),(R (R (R Z1521 u22 22) u26 26) u32 32),(R (R (R Z1521 u22 22) u26 26) u32 32)⟩,⟨Z2347,(R Z5820 u120 120),Z2347,Z2347⟩⟩,⟨⟨Z187,Z3211,(R Z7129 u34 34),Z187⟩,⟨(R Z887 u22 22),Z4020,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1817,Z5174,Z1817,Z1817⟩,⟨(R u49 Z2517 49),Z6155,(R u49 Z2517 49),(R u49 Z2517 49)⟩⟩,⟨⟨(R u24 Z363 24),Z3343,Z7282,(R u24 Z363 24)⟩,⟨Z1065,(R (R Z4285 u22 22) u86 86),Z1065,Z1065⟩,⟨Z2004,(R (R Z5323 u22 22) u86 86),Z2004,Z2004⟩,⟨Z2667,Z6591,Z2667,Z2667⟩⟩,⟨⟨(R u15 Z530 15),Z3572,(R Z7645 u34 34),(R u15 Z530 15)⟩,⟨Z1341,(R (R Z4768 u22 22) u86 86),Z1341,Z1341⟩,⟨Z2110,(R Z5477 u102 102),Z2110,Z2110⟩,⟨Z2860,Z6755,Z2860,Z2860⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3086,Z6985,(R u65 Z71 65)⟩,⟨Z723,Z3794,(R (R Z7824 u44 44) u108 108),Z723⟩,⟨(R u96 Z1645 96),Z5043,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2363,(R Z5857 u120 120),Z2363,Z2363⟩⟩,⟨⟨(R u65 Z225 65),(R u63 Z3234 63),Z7154,(R u65 Z225 65)⟩,⟨Z960,(R Z4110 u120 120),Z960,Z960⟩,⟨Z1860,(R (R (R Z5199 u22 22) u86 86) u102 102),Z1860,Z1860⟩,⟨(R u113 Z2537 113),Z6225,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R Z402 u88 88),Z3412,(R Z7354 u34 34),(R Z402 u88 88)⟩,⟨(R (R Z1180 u88 88) u95 95),(R (R Z4311 u22 22) u86 86),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2033,(R (R (R Z5354 u22 22) u86 86) u102 102),Z2033,Z2033⟩,⟨Z2700,Z6648,Z2700,Z2700⟩⟩,⟨⟨Z579,Z3644,Z7685,Z579⟩,⟨(R Z1392 u95 95),(R (R (R Z4796 u22 22) u86 86) u120 120),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2155,Z5697,Z2155,Z2155⟩,⟨(R u49 Z2921 49),Z6812,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3121 u108 108),Z7020,(R u65 Z129 65)⟩,⟨(R u79 Z750 79),Z3843,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1753,(R (R Z5073 u22 22) u86 86),Z1753,Z1753⟩,⟨Z2390,(R Z5991 u34 34),Z2390,Z2390⟩⟩,⟨⟨(R Z270 u22 22),(R u127 Z3257 127),Z7187,(R Z270 u22 22)⟩,⟨Z979,Z4194,Z979,Z979⟩,⟨Z1892,Z5246,Z1892,Z1892⟩,⟨(R u113 Z2573 113),(R Z6455 u34 34),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3460,Z7427,(R u65 Z447 65)⟩,⟨(R u90 Z1264 90),(R (R Z4610 u102 102) u120 120),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2049,(R (R (R Z5382 u22 22) u86 86) u102 102),Z2049,Z2049⟩,⟨(R u113 Z2745 113),(R (R Z6687 u44 44) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z615 u108 108),Z3675,(R (R Z7724 u44 44) u108 108),(R Z615 u108 108)⟩,⟨(R u96 Z1427 96),(R Z4880 u120 120),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2185 u108 108),Z5774,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2966,(R Z6846 u34 34),Z2966,Z2966⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3008,Z6886,(R u65 Z22 65)⟩,⟨Z671,Z3716,(R (R (R Z7761 u34 34) u44 44) u108 108),Z671⟩,⟨Z1471,(R Z4928 u102 102),Z1471,Z1471⟩,⟨Z2319,(R (R Z5804 u102 102) u120 120),Z2319,Z2319⟩⟩,⟨⟨Z175,Z3182,Z7078,Z175⟩,⟨(R u96 (R u79 Z794 79) 96),Z3881,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1788,Z5151,Z1788,Z1788⟩,⟨Z2478,Z6107,Z2478,Z2478⟩⟩,⟨⟨(R u79 Z328 79),Z3320,(R (R (R Z7252 u34 34) u44 44) u108 108),(R u79 Z328 79)⟩,⟨Z1012,(R (R Z4261 u22 22) u86 86),Z1012,Z1012⟩,⟨Z1938,Z5303,Z1938,Z1938⟩,⟨(R u113 Z2636 113),(R (R (R Z6552 u34 34) u44 44) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z498,Z3524,Z7608,Z498⟩,⟨(R u90 Z1329 90),(R Z4710 u120 120),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2087,(R (R Z5406 u22 22) u86 86),Z2087,Z2087⟩,⟨Z2806,Z6737,Z2806,Z2806⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 Z3051 127),Z6915,(R u1 Z40 1)⟩,⟨Z708,Z3760,Z7794,Z708⟩,⟨(R u96 Z1529 96),(R (R Z4950 u22 22) u86 86),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨Z2351,(R Z5832 u120 120),Z2351,Z2351⟩⟩,⟨⟨Z191,Z3217,(R Z7133 u34 34),Z191⟩,⟨(R u90 Z910 90),(R Z4040 u120 120),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1828,(R Z5180 u120 120),Z1828,Z1828⟩,⟨(R u49 Z2524 49),Z6191,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u24 Z372 24),Z3355,(R (R Z7286 u44 44) u108 108),(R u24 Z372 24)⟩,⟨(R Z1074 u86 86),(R (R Z4296 u22 22) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2015,(R (R Z5340 u22 22) u86 86),Z2015,Z2015⟩,⟨Z2682,(R (R Z6611 u44 44) u108 108),Z2682,Z2682⟩⟩,⟨⟨(R u79 Z544 79),Z3579,(R (R Z7655 u44 44) u108 108),(R u79 Z544 79)⟩,⟨Z1351,(R Z4781 u120 120),Z1351,Z1351⟩,⟨Z2116,(R Z5589 u102 102),Z2116,Z2116⟩,⟨Z2871,Z6761,Z2871,Z2871⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3094 u44 44),(R Z6994 u34 34),(R u1 Z92 1)⟩,⟨(R u15 Z730 15),Z3800,Z7829,(R u15 Z730 15)⟩,⟨(R u96 (R Z1655 u95 95) 96),(R Z5051 u120 120),(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨Z2367,(R Z5863 u120 120),Z2367,Z2367⟩⟩,⟨⟨(R u65 Z233 65),(R u63 Z3239 63),(R (R Z7163 u44 44) u108 108),(R u65 Z233 65)⟩,⟨Z966,(R (R Z4125 u22 22) u86 86),Z966,Z966⟩,⟨Z1867,(R (R Z5203 u22 22) u86 86),Z1867,Z1867⟩,⟨Z2541,(R Z6255 u34 34),Z2541,Z2541⟩⟩,⟨⟨Z406,Z3418,(R Z7360 u34 34),Z406⟩,⟨(R u24 Z1192 24),(R Z4358 u120 120),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2037,(R (R (R Z5360 u22 22) u86 86) u120 120),Z2037,Z2037⟩,⟨(R u49 Z2707 49),Z6660,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z590 u44 44),Z3651,(R (R (R Z7692 u34 34) u44 44) u108 108),(R Z590 u44 44)⟩,⟨Z1403,Z4830,Z1403,Z1403⟩,⟨Z2167,Z5704,Z2167,Z2167⟩,⟨(R u49 Z2932 49),Z6826,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩⟩,⟨⟨⟨Z148,(R u63 Z3125 63),(R (R Z7029 u44 44) u108 108),Z148⟩,⟨(R (R u79 Z757 79) u95 95),Z3849,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R Z1760 u102 102),(R (R (R Z5079 u22 22) u86 86) u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2398 u102 102),(R (R Z6011 u44 44) u108 108),(R Z2398 u102 102),(R Z2398 u102 102)⟩⟩,⟨⟨Z275,Z3264,Z7218,Z275⟩,⟨(R u24 Z983 24),(R Z4220 u102 102),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z1897,Z5257,Z1897,Z1897⟩,⟨(R u113 Z2577 113),Z6503,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z455,Z3467,(R (R (R Z7448 u34 34) u44 44) u108 108),Z455⟩,⟨Z1274,Z4624,Z1274,Z1274⟩,⟨Z2053,(R (R (R Z5386 u22 22) u86 86) u102 102),Z2053,Z2053⟩,⟨Z2756,Z6713,Z2756,Z2756⟩⟩,⟨⟨(R u15 Z619 15),Z3686,(R Z7734 u34 34),(R u15 Z619 15)⟩,⟨(R u96 (R u90 Z1433 90) 96),Z4893,(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨(R Z2212 u44 44),Z5782,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z2987 u26 26),(R (R Z6858 u44 44) u108 108),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2994,Z6867,(R u1 Z4 1)⟩,⟨(R u15 Z634 15),Z3692,(R Z7745 u34 34),(R u15 Z634 15)⟩,⟨(R u96 Z1438 96),(R Z4901 u120 120),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2237 u108 108),(R Z5792 u102 102),(R Z2237 u108 108),(R Z2237 u108 108)⟩⟩,⟨⟨Z159,(R u127 Z3151 127),(R (R Z7048 u44 44) u108 108),Z159⟩,⟨(R u15 Z763 15),Z3863,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1770,(R (R (R Z5085 u22 22) u86 86) u120 120),Z1770,Z1770⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6035,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R u63 Z3270 63),(R Z7228 u34 34),(R (R Z297 u86 86) u102 102)⟩,⟨(R u24 Z988 24),Z4238,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R Z1918 u102 102),(R Z5279 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2598 49),Z6519,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z472,Z3495,Z7472,Z472⟩,⟨(R u90 Z1318 90),Z4652,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2065,(R (R Z5393 u22 22) u86 86),Z2065,Z2065⟩,⟨(R Z2775 u22 22),Z6722,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u63 Z3019 63),Z6893,(R u65 Z27 65)⟩,⟨Z688,Z3735,(R Z7767 u34 34),Z688⟩,⟨(R Z1494 u95 95),(R (R Z4937 u22 22) u86 86),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2330,(R Z5810 u102 102),Z2330,Z2330⟩⟩,⟨⟨Z180,Z3196,Z7100,Z180⟩,⟨(R u113 (R u65 Z847 65) 113),Z3886,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1798,(R Z5159 u102 102),Z1798,Z1798⟩,⟨Z2504,Z6135,Z2504,Z2504⟩⟩,⟨⟨(R u79 Z341 79),Z3326,(R (R Z7267 u44 44) u108 108),(R u79 Z341 79)⟩,⟨(R Z1021 u88 88),(R (R Z4268 u22 22) u86 86),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R Z1946 u34 34),(R Z5311 u120 120),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2654,(R Z6564 u34 34),Z2654,Z2654⟩⟩,⟨⟨(R u90 Z505 90),Z3550,(R (R Z7618 u44 44) u108 108),(R u90 Z505 90)⟩,⟨(R u90 Z1334 90),(R Z4726 u120 120),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2096,(R (R (R Z5412 u22 22) u86 86) u120 120),Z2096,Z2096⟩,⟨(R u63 Z2826 63),Z6744,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u127 Z3063 127),Z6929,(R u65 Z64 65)⟩,⟨Z716,Z3765,(R (R Z7810 u44 44) u108 108),Z716⟩,⟨(R u96 (R u90 Z1539 90) 96),(R Z5025 u102 102),(R u96 (R u90 Z1539 90) 96),(R u96 (R u90 Z1539 90) 96)⟩,⟨Z2356,Z5839,Z2356,Z2356⟩⟩,⟨⟨(R u1 Z199 1),Z3224,(R (R Z7140 u44 44) u108 108),(R u1 Z199 1)⟩,⟨Z939,(R (R Z4058 u22 22) u86 86),Z939,Z939⟩,⟨Z1847,(R Z5190 u120 120),Z1847,Z1847⟩,⟨(R u113 Z2529 113),Z6211,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨Z386,Z3376,(R (R Z7327 u44 44) u108 108),Z386⟩,⟨(R u24 Z1135 24),(R (R (R Z4303 u22 22) u86 86) u120 120),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2025,(R (R Z5346 u22 22) u86 86),Z2025,Z2025⟩,⟨Z2693,Z6624,Z2693,Z2693⟩⟩,⟨⟨(R u79 Z556 79),Z3595,(R (R Z7673 u44 44) u108 108),(R u79 Z556 79)⟩,⟨Z1369,(R (R Z4789 u22 22) u86 86),Z1369,Z1369⟩,⟨Z2133,(R Z5624 u102 102),Z2133,Z2133⟩,⟨(R u24 Z2877 24),(R Z6783 u34 34),(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3106,Z7002,(R u65 Z115 65)⟩,⟨(R u15 Z741 15),Z3817,(R (R Z7835 u44 44) u108 108),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5060,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2377,Z5871,Z2377,Z2377⟩⟩,⟨⟨Z247,(R u127 Z3248 127),Z7172,Z247⟩,⟨Z972,Z4164,Z972,Z972⟩,⟨Z1873,(R Z5219 u120 120),Z1873,Z1873⟩,⟨(R u49 Z2548 49),Z6328,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u1 Z424 1),Z3437,(R (R Z7378 u44 44) u108 108),(R u1 Z424 1)⟩,⟨(R (R u24 (R Z1208 u22 22) 24) u32 32),(R Z4554 u102 102),(R (R u24 (R Z1208 u22 22) 24) u32 32),(R (R u24 (R Z1208 u22 22) 24) u32 32)⟩,⟨Z2042,(R (R Z5375 u22 22) u86 86),Z2042,Z2042⟩,⟨(R u113 Z2731 113),(R (R Z6676 u44 44) u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z602,Z3663,(R (R Z7700 u44 44) u108 108),Z602⟩,⟨(R Z1418 u26 26),(R Z4868 u102 102),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2172,(R Z5754 u102 102),Z2172,Z2172⟩,⟨(R u113 Z2952 113),Z6835,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u90 Z3001 90),(R (R Z6875 u44 44) u108 108),(R u1 Z8 1)⟩,⟨(R u79 Z648 79),Z3699,(R Z7751 u34 34),(R u79 Z648 79)⟩,⟨Z1454,(R Z4912 u102 102),Z1454,Z1454⟩,⟨Z2295,(R Z5796 u102 102),Z2295,Z2295⟩⟩,⟨⟨Z164,(R u127 Z3162 127),Z7064,Z164⟩,⟨(R u96 (R u79 Z787 79) 96),Z3874,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1774,Z5115,Z1774,Z1774⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6071,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨(R u15 Z305 15),(R u127 (R u96 Z3294 96) 127),Z7235,(R u15 Z305 15)⟩,⟨Z999,Z4246,Z999,Z999⟩,⟨Z1923,(R Z5283 u102 102),Z1923,Z1923⟩,⟨(R u113 Z2622 113),(R Z6540 u34 34),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R Z485 u26 26),Z3501,(R Z7578 u34 34),(R Z485 u26 26)⟩,⟨(R u90 Z1322 90),Z4672,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R (R Z2079 u102 102) u120 120),(R (R Z5399 u22 22) u86 86),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨(R Z2779 u22 22),Z6727,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u63 Z3031 63),Z6899,(R u65 Z31 65)⟩,⟨Z694,Z3743,Z7779,Z694⟩,⟨(R Z1499 u95 95),(R (R (R Z4943 u22 22) u86 86) u102 102),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2343,(R (R Z5814 u102 102) u120 120),Z2343,Z2343⟩⟩,⟨⟨Z184,Z3201,Z7121,Z184⟩,⟨Z864,(R (R Z3988 u22 22) u86 86),Z864,Z864⟩,⟨Z1813,(R Z5163 u102 102),Z1813,Z1813⟩,⟨(R u49 Z2514 49),Z6147,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨Z353,Z3333,Z7275,Z353⟩,⟨(R Z1048 u22 22),(R (R (R Z4280 u22 22) u86 86) u102 102),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z1978,(R (R (R Z5318 u22 22) u86 86) u102 102),Z1978,Z1978⟩,⟨Z2664,(R (R Z6583 u44 44) u108 108),Z2664,Z2664⟩⟩,⟨⟨(R u15 Z517 15),Z3559,(R (R Z7625 u44 44) u108 108),(R u15 Z517 15)⟩,⟨(R u90 Z1338 90),Z4747,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2107,(R (R (R Z5416 u22 22) u86 86) u120 120),Z2107,Z2107⟩,⟨(R u127 Z2850 127),Z6749,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3075,Z6975,(R u65 Z68 65)⟩,⟨Z720,Z3773,Z7815,Z720⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5031,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2360,(R Z5851 u120 120),Z2360,Z2360⟩⟩,⟨⟨(R u1 Z212 1),Z3228,Z7150,(R u1 Z212 1)⟩,⟨Z949,Z4104,Z949,Z949⟩,⟨Z1854,(R (R Z5195 u22 22) u86 86),Z1854,Z1854⟩,⟨(R u113 Z2533 113),(R (R Z6216 u44 44) u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨Z397,Z3393,(R Z7343 u34 34),Z397⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R Z4307 u22 22) u86 86),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2030,(R (R Z5350 u22 22) u86 86),Z2030,Z2030⟩,⟨Z2697,Z6641,Z2697,Z2697⟩⟩,⟨⟨Z567,Z3613,(R (R Z7681 u44 44) u108 108),Z567⟩,⟨(R Z1388 u95 95),(R (R Z4793 u22 22) u86 86),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2142,(R Z5651 u120 120),Z2142,Z2142⟩,⟨Z2912,Z6790,Z2912,Z2912⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3118 u108 108),(R (R Z7017 u44 44) u108 108),(R u65 Z126 65)⟩,⟨(R u79 Z746 79),Z3830,(R (R Z7847 u44 44) u108 108),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5070 u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2384,Z5957,Z2384,Z2384⟩⟩,⟨⟨Z258,(R u127 Z3253 127),(R (R Z7183 u44 44) u108 108),Z258⟩,⟨(R u24 Z976 24),(R (R Z4190 u22 22) u86 86),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1880,Z5242,Z1880,Z1880⟩,⟨(R u113 Z2570 113),Z6339,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3455,Z7393,(R u65 Z440 65)⟩,⟨(R Z1259 u26 26),(R Z4600 u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2046,(R (R (R Z5379 u22 22) u86 86) u120 120),Z2046,Z2046⟩,⟨(R u113 Z2739 113),(R (R Z6683 u44 44) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z612,Z3670,Z7716,Z612⟩,⟨(R u90 Z1424 90),(R (R Z4873 u102 102) u120 120),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2182,(R (R Z5758 u102 102) u120 120),Z2182,Z2182⟩,⟨(R u113 Z2958 113),(R (R (R Z6843 u34 34) u44 44) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3005,Z6881,(R u65 Z19 65)⟩,⟨(R u79 Z659 79),Z3706,(R Z7758 u34 34),(R u79 Z659 79)⟩,⟨Z1468,(R (R Z4921 u22 22) u86 86),Z1468,Z1468⟩,⟨Z2313,(R Z5801 u102 102),Z2313,Z2313⟩⟩,⟨⟨Z172,(R u127 Z3166 127),Z7075,Z172⟩,⟨(R u79 Z791 79),Z3878,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1785,Z5126,Z1785,Z1785⟩,⟨(R Z2475 u44 44),(R (R Z6083 u44 44) u108 108),(R Z2475 u44 44),(R Z2475 u44 44)⟩⟩,⟨⟨(R u15 Z317 15),Z3317,Z7246,(R u15 Z317 15)⟩,⟨Z1006,(R (R Z4254 u22 22) u86 86),Z1006,Z1006⟩,⟨Z1932,Z5290,Z1932,Z1932⟩,⟨(R u113 Z2633 113),(R Z6548 u34 34),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u90 Z495 90),Z3519,Z7601,(R u90 Z495 90)⟩,⟨(R u90 Z1326 90),Z4694,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2083,(R (R Z5403 u22 22) u86 86),Z2083,Z2083⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),Z6733,(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 Z3045 127),Z6910,(R u1 Z36 1)⟩,⟨Z702,Z3756,(R (R Z7788 u44 44) u108 108),Z702⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z4947 u22 22) u86 86),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2348,Z5823,Z2348,Z2348⟩⟩,⟨⟨Z188,Z3213,(R Z7130 u34 34),Z188⟩,⟨(R Z888 u26 26),Z4028,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1818,Z5177,Z1818,Z1818⟩,⟨(R u49 Z2518 49),Z6159,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u24 Z365 24),Z3345,(R (R Z7283 u44 44) u108 108),(R u24 Z365 24)⟩,⟨(R Z1070 u86 86),(R (R Z4287 u22 22) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2006,(R (R (R Z5324 u22 22) u86 86) u120 120),Z2006,Z2006⟩,⟨Z2670,Z6596,Z2670,Z2670⟩⟩,⟨⟨(R u15 Z531 15),Z3574,(R (R (R Z7647 u34 34) u44 44) u108 108),(R u15 Z531 15)⟩,⟨Z1343,(R Z4775 u102 102),Z1343,Z1343⟩,⟨Z2112,(R (R Z5478 u102 102) u120 120),Z2112,Z2112⟩,⟨(R u24 Z2863 24),Z6756,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩⟩,⟨⟨⟨Z88,Z3089,(R (R Z6987 u44 44) u108 108),Z88⟩,⟨(R u15 Z726 15),Z3795,(R (R Z7825 u44 44) u108 108),(R u15 Z726 15)⟩,⟨(R u96 Z1648 96),Z5047,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2364,Z5858,Z2364,Z2364⟩⟩,⟨⟨(R u65 Z226 65),(R u63 Z3235 63),Z7156,(R u65 Z226 65)⟩,⟨Z962,(R Z4112 u120 120),Z962,Z962⟩,⟨Z1863,(R (R Z5200 u22 22) u86 86),Z1863,Z1863⟩,⟨(R u113 Z2538 113),Z6227,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R Z403 u88 88),Z3413,(R Z7355 u34 34),(R Z403 u88 88)⟩,⟨(R Z1181 u95 95),(R (R Z4312 u22 22) u86 86),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2034,(R (R Z5355 u22 22) u86 86),Z2034,Z2034⟩,⟨(R u49 Z2701 49),(R (R Z6655 u44 44) u108 108),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z586,Z3645,(R Z7688 u34 34),Z586⟩,⟨(R Z1393 u95 95),(R (R Z4797 u22 22) u86 86),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R (R Z2157 u34 34) u44 44),(R Z5699 u120 120),(R (R Z2157 u34 34) u44 44),(R (R Z2157 u34 34) u44 44)⟩,⟨(R u49 Z2926 49),(R (R Z6813 u44 44) u108 108),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3122 u108 108),Z7021,(R u65 Z130 65)⟩,⟨(R u79 Z751 79),Z3845,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1754,(R (R Z5075 u22 22) u86 86),Z1754,Z1754⟩,⟨(R Z2395 u102 102),Z5995,(R Z2395 u102 102),(R Z2395 u102 102)⟩⟩,⟨⟨(R Z271 u22 22),(R u127 Z3258 127),(R Z7192 u34 34),(R Z271 u22 22)⟩,⟨Z980,Z4202,Z980,Z980⟩,⟨Z1893,(R Z5249 u102 102),Z1893,Z1893⟩,⟨(R u113 Z2574 113),(R (R Z6473 u44 44) u108 108),(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3462,(R (R Z7429 u44 44) u108 108),(R u65 Z449 65)⟩,⟨(R u90 Z1265 90),(R (R Z4611 u102 102) u120 120),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2050,(R (R (R Z5383 u22 22) u86 86) u102 102),Z2050,Z2050⟩,⟨Z2750,(R (R Z6688 u44 44) u108 108),Z2750,Z2750⟩⟩,⟨⟨(R Z616 u108 108),Z3680,(R (R Z7726 u44 44) u108 108),(R Z616 u108 108)⟩,⟨Z1429,Z4881,Z1429,Z1429⟩,⟨(R Z2186 u108 108),Z5775,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2976,Z6848,Z2976,Z2976⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u90 Z3009 90),Z6888,(R u65 Z23 65)⟩,⟨Z676,Z3719,(R (R (R Z7762 u34 34) u44 44) u108 108),Z676⟩,⟨Z1478,Z4929,Z1478,Z1478⟩,⟨Z2326,(R Z5806 u102 102),Z2326,Z2326⟩⟩,⟨⟨Z176,Z3183,Z7079,Z176⟩,⟨(R u49 (R u1 Z821 1) 49),Z3882,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1789,Z5152,Z1789,Z1789⟩,⟨(R Z2479 u44 44),Z6108,(R Z2479 u44 44),(R Z2479 u44 44)⟩⟩,⟨⟨(R u79 Z331 79),Z3322,(R Z7254 u34 34),(R u79 Z331 79)⟩,⟨Z1016,(R (R Z4262 u22 22) u86 86),Z1016,Z1016⟩,⟨Z1939,(R Z5307 u120 120),Z1939,Z1939⟩,⟨Z2645,(R Z6555 u34 34),Z2645,Z2645⟩⟩,⟨⟨(R u90 Z499 90),Z3525,Z7611,(R u90 Z499 90)⟩,⟨(R u90 Z1330 90),(R Z4712 u120 120),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2089,(R (R Z5408 u22 22) u86 86),Z2089,Z2089⟩,⟨(R u63 Z2811 63),(R Z6738 u34 34),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 Z3056 127),Z6916,(R u1 Z41 1)⟩,⟨Z711,Z3761,(R (R Z7798 u44 44) u108 108),Z711⟩,⟨(R u96 Z1530 96),(R (R Z4951 u22 22) u86 86),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2352,Z5833,Z2352,Z2352⟩⟩,⟨⟨Z192,Z3220,(R Z7134 u34 34),Z192⟩,⟨(R Z913 u86 86),Z4044,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1837,Z5182,Z1837,Z1837⟩,⟨(R u113 Z2525 113),(R Z6195 u34 34),(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u24 Z373 24),Z3357,Z7288,(R u24 Z373 24)⟩,⟨Z1075,(R (R Z4298 u22 22) u86 86),Z1075,Z1075⟩,⟨Z2016,(R (R Z5342 u22 22) u86 86),Z2016,Z2016⟩,⟨Z2683,(R (R Z6612 u44 44) u108 108),Z2683,Z2683⟩⟩,⟨⟨(R u79 Z545 79),Z3585,(R (R Z7662 u44 44) u108 108),(R u79 Z545 79)⟩,⟨Z1362,Z4782,Z1362,Z1362⟩,⟨Z2121,(R Z5595 u120 120),Z2121,Z2121⟩,⟨(R u24 Z2872 24),Z6762,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3095 u44 44),(R (R (R Z6996 u34 34) u44 44) u108 108),(R u1 Z101 1)⟩,⟨(R u15 Z731 15),Z3810,Z7830,(R u15 Z731 15)⟩,⟨(R u96 (R (R Z1656 u88 88) u95 95) 96),Z5053,(R u96 (R (R Z1656 u88 88) u95 95) 96),(R u96 (R (R Z1656 u88 88) u95 95) 96)⟩,⟨Z2368,Z5864,Z2368,Z2368⟩⟩,⟨⟨(R u65 Z237 65),(R u63 Z3241 63),(R (R Z7164 u44 44) u108 108),(R u65 Z237 65)⟩,⟨Z967,(R (R Z4126 u22 22) u86 86),Z967,Z967⟩,⟨(R Z1868 u108 108),(R (R Z5204 u22 22) u86 86),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2542 49),(R Z6256 u34 34),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3420,(R Z7361 u34 34),(R u1 Z408 1)⟩,⟨(R u24 Z1201 24),Z4444,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2038,(R (R Z5361 u22 22) u86 86),Z2038,Z2038⟩,⟨(R u49 Z2717 49),Z6663,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R Z591 u44 44),Z3652,(R Z7694 u34 34),(R Z591 u44 44)⟩,⟨Z1404,(R Z4859 u102 102),Z1404,Z1404⟩,⟨Z2168,(R Z5705 u120 120),Z2168,Z2168⟩,⟨(R u113 Z2940 113),(R Z6829 u34 34),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩⟩,⟨⟨⟨Z150,(R u63 Z3126 63),(R (R Z7030 u44 44) u108 108),Z150⟩,⟨Z758,Z3854,Z758,Z758⟩,⟨(R Z1761 u102 102),(R (R Z5080 u22 22) u86 86),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2399 u102 102),(R (R Z6012 u44 44) u108 108),(R Z2399 u102 102),(R Z2399 u102 102)⟩⟩,⟨⟨Z284,(R u63 Z3265 63),Z7219,Z284⟩,⟨Z984,Z4224,Z984,Z984⟩,⟨Z1911,(R Z5268 u102 102),Z1911,Z1911⟩,⟨Z2593,Z6504,Z2593,Z2593⟩⟩,⟨⟨Z459,Z3488,(R Z7450 u34 34),Z459⟩,⟨Z1287,Z4628,Z1287,Z1287⟩,⟨Z2054,(R (R (R (R Z5387 u22 22) u86 86) u102 102) u120 120),Z2054,Z2054⟩,⟨Z2761,Z6716,Z2761,Z2761⟩⟩,⟨⟨(R u15 Z620 15),Z3688,(R (R (R Z7736 u34 34) u44 44) u108 108),(R u15 Z620 15)⟩,⟨(R u90 Z1434 90),Z4894,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R Z2214 u44 44),(R Z5783 u120 120),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z2988 u26 26),Z6860,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u90 Z2995 90),Z6868,(R u1 Z5 1)⟩,⟨(R u79 Z645 79),Z3694,(R Z7746 u34 34),(R u79 Z645 79)⟩,⟨(R u96 Z1439 96),Z4904,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2238 u108 108),(R (R Z5793 u102 102) u120 120),(R Z2238 u108 108),(R Z2238 u108 108)⟩⟩,⟨⟨Z160,(R u127 Z3152 127),Z7051,Z160⟩,⟨(R u15 Z765 15),Z3866,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1771,(R (R Z5086 u22 22) u86 86),Z1771,Z1771⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6043,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R u63 Z3272 63),Z7229,(R (R Z298 u86 86) u102 102)⟩,⟨(R u24 Z989 24),Z4240,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R Z1919 u102 102),(R Z5280 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2607 49),(R Z6535 u34 34),(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R Z482 u26 26),Z3496,(R (R Z7480 u44 44) u108 108),(R Z482 u26 26)⟩,⟨(R u90 Z1319 90),Z4656,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2074,(R (R (R Z5394 u22 22) u86 86) u120 120),Z2074,Z2074⟩,⟨(R Z2776 u22 22),Z6723,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u63 Z3023 63),Z6894,(R u65 Z28 65)⟩,⟨Z689,Z3739,(R Z7768 u34 34),Z689⟩,⟨(R Z1495 u95 95),(R (R Z4939 u22 22) u86 86),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2338,(R (R Z5811 u102 102) u120 120),Z2338,Z2338⟩⟩,⟨⟨Z181,Z3197,(R (R Z7102 u44 44) u108 108),Z181⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z3985 u22 22) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1799,(R Z5160 u102 102),Z1799,Z1799⟩,⟨(R Z2505 u108 108),Z6136,(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨(R u79 Z343 79),Z3327,Z7270,(R u79 Z343 79)⟩,⟨(R Z1022 u88 88),(R (R Z4274 u22 22) u86 86),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨Z1948,(R (R Z5314 u22 22) u86 86),Z1948,Z1948⟩,⟨Z2655,(R Z6568 u34 34),Z2655,Z2655⟩⟩,⟨⟨Z507,Z3551,Z7620,Z507⟩,⟨(R u90 Z1335 90),Z4733,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2102,(R (R Z5413 u22 22) u86 86),Z2102,Z2102⟩,⟨(R u127 Z2846 127),Z6746,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3068,Z6942,(R u65 Z65 65)⟩,⟨Z717,Z3767,(R (R Z7811 u44 44) u108 108),Z717⟩,⟨(R u96 Z1542 96),(R (R Z5026 u102 102) u120 120),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨Z2357,(R Z5840 u120 120),Z2357,Z2357⟩⟩,⟨⟨(R u1 Z200 1),Z3225,Z7143,(R u1 Z200 1)⟩,⟨Z940,(R (R Z4060 u22 22) u86 86),Z940,Z940⟩,⟨Z1848,(R Z5191 u120 120),Z1848,Z1848⟩,⟨(R u113 Z2530 113),Z6212,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z390,Z3378,(R Z7333 u34 34),Z390⟩,⟨Z1141,(R (R (R Z4304 u22 22) u86 86) u120 120),Z1141,Z1141⟩,⟨Z2027,(R (R Z5347 u22 22) u86 86),Z2027,Z2027⟩,⟨(R Z2694 u120 120),(R (R Z6635 u44 44) u108 108),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R u79 Z557 79),Z3596,(R (R Z7678 u44 44) u108 108),(R u79 Z557 79)⟩,⟨Z1375,(R (R (R Z4790 u22 22) u86 86) u102 102),Z1375,Z1375⟩,⟨Z2134,Z5628,Z2134,Z2134⟩,⟨(R u24 Z2878 24),Z6785,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3108,(R (R Z7004 u44 44) u108 108),(R u65 Z116 65)⟩,⟨(R u79 Z742 79),Z3823,(R (R Z7843 u44 44) u108 108),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5064 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2378,(R Z5872 u120 120),Z2378,Z2378⟩⟩,⟨⟨Z249,(R u127 Z3249 127),Z7176,Z249⟩,⟨Z973,Z4176,Z973,Z973⟩,⟨Z1874,Z5235,Z1874,Z1874⟩,⟨(R u49 Z2550 49),(R (R Z6331 u44 44) u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3439,Z7380,(R u1 Z426 1)⟩,⟨Z1235,(R Z4556 u102 102),Z1235,Z1235⟩,⟨Z2043,(R (R Z5376 u22 22) u86 86),Z2043,Z2043⟩,⟨(R u113 Z2732 113),(R (R Z6677 u44 44) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z603,Z3665,(R (R Z7713 u44 44) u108 108),Z603⟩,⟨(R u96 (R u90 Z1421 90) 96),(R Z4870 u102 102),(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨Z2179,(R Z5755 u102 102),Z2179,Z2179⟩,⟨(R u113 Z2953 113),(R Z6839 u34 34),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3002,(R (R Z6876 u44 44) u108 108),(R u1 Z9 1)⟩,⟨(R u79 Z656 79),Z3701,(R Z7752 u34 34),(R u79 Z656 79)⟩,⟨Z1455,Z4916,Z1455,Z1455⟩,⟨Z2300,(R Z5797 u102 102),Z2300,Z2300⟩⟩,⟨⟨Z165,(R u127 Z3163 127),Z7069,Z165⟩,⟨(R u79 Z788 79),Z3875,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1775,(R Z5118 u102 102),Z1775,Z1775⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6076,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨(R u15 Z308 15),(R u127 Z3296 127),Z7236,(R u15 Z308 15)⟩,⟨Z1000,Z4248,Z1000,Z1000⟩,⟨Z1926,(R Z5284 u102 102),Z1926,Z1926⟩,⟨(R u113 Z2623 113),(R Z6543 u34 34),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z486,Z3503,(R (R Z7583 u44 44) u108 108),Z486⟩,⟨(R u90 Z1323 90),Z4678,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R (R Z2080 u102 102) u120 120),(R (R (R Z5400 u22 22) u86 86) u120 120),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R (R Z2800 u102 102) u120 120),Z6728,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u63 Z3035 63),Z6900,(R u65 Z32 65)⟩,⟨Z695,Z3745,Z7780,Z695⟩,⟨Z1500,(R (R Z4944 u22 22) u86 86),Z1500,Z1500⟩,⟨Z2344,(R Z5816 u102 102),Z2344,Z2344⟩⟩,⟨⟨Z185,Z3203,(R (R Z7123 u44 44) u108 108),Z185⟩,⟨(R (R Z885 u22 22) u26 26),Z3992,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1814,(R Z5164 u102 102),Z1814,Z1814⟩,⟨(R u49 Z2515 49),(R (R Z6151 u44 44) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u24 Z356 24),Z3341,Z7276,(R u24 Z356 24)⟩,⟨Z1063,(R (R Z4282 u22 22) u86 86),Z1063,Z1063⟩,⟨Z2001,(R (R Z5320 u22 22) u86 86),Z2001,Z2001⟩,⟨Z2665,(R (R Z6584 u44 44) u108 108),Z2665,Z2665⟩⟩,⟨⟨(R u15 Z518 15),Z3560,(R (R Z7626 u44 44) u108 108),(R u15 Z518 15)⟩,⟨(R u90 Z1339 90),(R (R Z4752 u22 22) u86 86),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2108,(R (R Z5417 u22 22) u86 86),Z2108,Z2108⟩,⟨(R u127 Z2852 127),Z6752,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3080,(R (R Z6977 u44 44) u108 108),(R u65 Z69 65)⟩,⟨Z721,Z3774,(R (R Z7818 u44 44) u108 108),Z721⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5032,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2361,Z5852,Z2361,Z2361⟩⟩,⟨⟨(R u1 Z213 1),Z3229,Z7151,(R u1 Z213 1)⟩,⟨Z950,Z4106,Z950,Z950⟩,⟨Z1856,(R (R Z5196 u22 22) u86 86),Z1856,Z1856⟩,⟨(R u113 Z2534 113),Z6219,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R Z400 u88 88),Z3395,Z7349,(R Z400 u88 88)⟩,⟨(R (R Z1177 u88 88) u95 95),(R (R Z4308 u22 22) u86 86),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2031,(R (R Z5351 u22 22) u86 86),Z2031,Z2031⟩,⟨(R Z2698 u120 120),Z6645,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z568,Z3620,Z7682,Z568⟩,⟨(R Z1389 u95 95),(R (R Z4794 u22 22) u86 86),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2143,(R Z5663 u102 102),Z2143,Z2143⟩,⟨(R u49 Z2914 49),Z6791,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3119,Z7018,(R u65 Z127 65)⟩,⟨(R u79 Z747 79),Z3831,(R (R Z7848 u44 44) u108 108),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5071,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2386,Z5959,Z2386,Z2386⟩⟩,⟨⟨Z262,(R u127 Z3254 127),Z7185,Z262⟩,⟨(R u24 Z977 24),(R (R Z4191 u22 22) u86 86),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z1881,Z5243,Z1881,Z1881⟩,⟨(R u113 Z2571 113),(R (R Z6431 u44 44) u108 108),(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3456,Z7395,(R u65 Z441 65)⟩,⟨(R Z1260 u26 26),(R Z4602 u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2047,(R (R Z5380 u22 22) u86 86),Z2047,Z2047⟩,⟨(R u113 Z2743 113),(R (R Z6684 u44 44) u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z613 u108 108),Z3671,Z7717,(R Z613 u108 108)⟩,⟨(R u96 Z1425 96),Z4877,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R Z2183 u108 108),Z5764,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2961,(R Z6844 u34 34),Z2961,Z2961⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u90 Z3006 90),Z6882,(R u65 Z20 65)⟩,⟨(R u79 Z660 79),Z3707,(R (R (R Z7759 u34 34) u44 44) u108 108),(R u79 Z660 79)⟩,⟨Z1469,Z4924,Z1469,Z1469⟩,⟨Z2315,(R Z5802 u102 102),Z2315,Z2315⟩⟩,⟨⟨Z173,Z3175,Z7076,Z173⟩,⟨(R u96 (R u79 Z792 79) 96),Z3879,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1786,Z5137,Z1786,Z1786⟩,⟨(R Z2476 u44 44),(R (R Z6084 u44 44) u108 108),(R Z2476 u44 44),(R Z2476 u44 44)⟩⟩,⟨⟨(R u15 Z318 15),Z3318,(R Z7249 u34 34),(R u15 Z318 15)⟩,⟨Z1010,(R (R Z4255 u22 22) u86 86),Z1010,Z1010⟩,⟨Z1933,Z5299,Z1933,Z1933⟩,⟨(R u113 Z2634 113),(R (R (R Z6549 u34 34) u44 44) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z496,Z3521,Z7604,Z496⟩,⟨(R u90 Z1327 90),Z4696,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2084,(R (R Z5404 u22 22) u86 86),Z2084,Z2084⟩,⟨(R (R Z2804 u86 86) u102 102),Z6735,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3049 127),(R (R Z6912 u44 44) u108 108),(R u1 Z37 1)⟩,⟨Z705,Z3758,(R (R Z7789 u44 44) u108 108),Z705⟩,⟨(R (R (R Z1526 u22 22) u26 26) u32 32),(R (R Z4948 u22 22) u86 86),(R (R (R Z1526 u22 22) u26 26) u32 32),(R (R (R Z1526 u22 22) u26 26) u32 32)⟩,⟨Z2349,Z5824,Z2349,Z2349⟩⟩,⟨⟨Z189,Z3214,(R Z7131 u34 34),Z189⟩,⟨(R (R Z889 u22 22) u26 26),Z4034,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1824,Z5178,Z1824,Z1824⟩,⟨(R u49 Z2521 49),Z6164,(R u49 Z2521 49),(R u49 Z2521 49)⟩⟩,⟨⟨Z366,Z3351,(R (R Z7284 u44 44) u108 108),Z366⟩,⟨(R Z1071 u86 86),(R (R Z4290 u22 22) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2007,(R (R Z5325 u22 22) u86 86),Z2007,Z2007⟩,⟨Z2671,Z6604,Z2671,Z2671⟩⟩,⟨⟨(R u79 Z539 79),Z3575,(R Z7649 u34 34),(R u79 Z539 79)⟩,⟨Z1344,Z4776,Z1344,Z1344⟩,⟨Z2113,Z5484,Z2113,Z2113⟩,⟨(R u24 Z2866 24),Z6757,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3092 u44 44),Z6990,(R u1 Z89 1)⟩,⟨(R u15 Z727 15),Z3797,(R (R Z7826 u44 44) u108 108),(R u15 Z727 15)⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),(R Z5048 u120 120),(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,⟨Z2365,Z5859,Z2365,Z2365⟩⟩,⟨⟨(R u65 Z227 65),(R u63 Z3237 63),Z7157,(R u65 Z227 65)⟩,⟨Z964,Z4120,Z964,Z964⟩,⟨(R Z1865 u108 108),(R (R Z5201 u22 22) u86 86),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2539 113),Z6228,(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R Z404 u88 88),Z3415,(R (R (R Z7357 u34 34) u44 44) u108 108),(R Z404 u88 88)⟩,⟨(R u24 Z1188 24),Z4354,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2035,(R (R Z5356 u22 22) u86 86),Z2035,Z2035⟩,⟨(R u49 Z2705 49),(R (R Z6656 u44 44) u108 108),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R Z587 u44 44),Z3647,(R Z7689 u34 34),(R Z587 u44 44)⟩,⟨Z1394,(R (R Z4798 u22 22) u86 86),Z1394,Z1394⟩,⟨(R (R Z2160 u34 34) u44 44),Z5700,(R (R Z2160 u34 34) u44 44),(R (R Z2160 u34 34) u44 44)⟩,⟨(R u49 Z2929 49),Z6822,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩⟩,⟨⟨⟨Z141,(R Z3123 u108 108),(R (R Z7027 u44 44) u108 108),Z141⟩,⟨(R u79 Z753 79),Z3847,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1758,(R (R Z5076 u22 22) u86 86),Z1758,Z1758⟩,⟨(R Z2396 u102 102),Z5999,(R Z2396 u102 102),(R Z2396 u102 102)⟩⟩,⟨⟨(R Z272 u22 22),(R u127 Z3260 127),(R (R Z7197 u44 44) u108 108),(R Z272 u22 22)⟩,⟨(R u24 Z981 24),Z4204,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z1894,Z5254,Z1894,Z1894⟩,⟨(R u113 Z2575 113),(R (R Z6475 u44 44) u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3463,(R Z7434 u34 34),(R u65 Z450 65)⟩,⟨(R u90 Z1267 90),(R (R Z4612 u102 102) u120 120),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2051,(R (R (R Z5384 u22 22) u86 86) u102 102),Z2051,Z2051⟩,⟨Z2753,Z6695,Z2753,Z2753⟩⟩,⟨⟨(R Z617 u108 108),Z3683,Z7727,(R Z617 u108 108)⟩,⟨(R u96 (R u90 Z1431 90) 96),Z4890,(R u96 (R u90 Z1431 90) 96),(R u96 (R u90 Z1431 90) 96)⟩,⟨(R Z2188 u108 108),Z5779,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2977,(R (R Z6851 u44 44) u108 108),Z2977,Z2977⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u90 Z3010 90),Z6890,(R u65 Z24 65)⟩,⟨Z682,Z3721,(R Z7764 u34 34),Z682⟩,⟨Z1481,Z4933,Z1481,Z1481⟩,⟨Z2327,(R Z5807 u102 102),Z2327,Z2327⟩⟩,⟨⟨Z177,Z3184,(R Z7097 u34 34),Z177⟩,⟨(R u49 (R u1 Z827 1) 49),Z3883,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1791,Z5153,Z1791,Z1791⟩,⟨(R Z2501 u108 108),Z6112,(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R u79 Z334 79),Z3323,(R Z7255 u34 34),(R u79 Z334 79)⟩,⟨(R Z1017 u88 88),(R (R Z4263 u22 22) u86 86),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z1940,Z5308,Z1940,Z1940⟩,⟨Z2647,(R Z6556 u34 34),Z2647,Z2647⟩⟩,⟨⟨Z500,Z3545,Z7612,Z500⟩,⟨(R u90 Z1331 90),Z4716,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2090,(R (R (R Z5409 u22 22) u86 86) u120 120),Z2090,Z2090⟩,⟨(R u63 Z2814 63),Z6739,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u127 Z3057 127),(R Z6922 u34 34),(R u1 Z43 1)⟩,⟨Z712,Z3762,Z7800,Z712⟩,⟨(R u90 Z1532 90),Z4987,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2353,Z5834,Z2353,Z2353⟩⟩,⟨⟨Z193,Z3221,(R Z7135 u34 34),Z193⟩,⟨Z917,Z4046,Z917,Z917⟩,⟨(R Z1843 u44 44),Z5183,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2526 113),(R Z6196 u34 34),(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨Z375,Z3359,Z7290,Z375⟩,⟨Z1129,(R (R Z4300 u22 22) u86 86),Z1129,Z1129⟩,⟨Z2019,(R (R (R Z5343 u22 22) u86 86) u102 102),Z2019,Z2019⟩,⟨Z2687,Z6615,Z2687,Z2687⟩⟩,⟨⟨(R u79 Z550 79),Z3587,(R (R Z7668 u44 44) u108 108),(R u79 Z550 79)⟩,⟨Z1363,(R (R Z4784 u22 22) u86 86),Z1363,Z1363⟩,⟨Z2122,Z5597,Z2122,Z2122⟩,⟨Z2873,Z6763,Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3096 u44 44),(R Z6997 u34 34),(R u1 Z103 1)⟩,⟨(R u15 Z732 15),Z3813,Z7831,(R u15 Z732 15)⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),(R Z5055 u120 120),(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨Z2369,(R Z5867 u120 120),Z2369,Z2369⟩⟩,⟨⟨(R u65 Z238 65),(R u63 Z3242 63),(R (R Z7165 u44 44) u108 108),(R u65 Z238 65)⟩,⟨Z969,(R (R Z4127 u22 22) u86 86),Z969,Z969⟩,⟨(R Z1869 u108 108),(R (R (R Z5205 u22 22) u86 86) u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u49 Z2543 49),(R (R Z6275 u44 44) u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u1 Z411 1),Z3432,Z7363,(R u1 Z411 1)⟩,⟨(R (R u24 (R Z1203 u22 22) 24) u32 32),Z4448,(R (R u24 (R Z1203 u22 22) 24) u32 32),(R (R u24 (R Z1203 u22 22) 24) u32 32)⟩,⟨Z2039,(R (R Z5362 u22 22) u86 86),Z2039,Z2039⟩,⟨(R u49 Z2718 49),Z6667,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨Z593,Z3654,(R Z7695 u34 34),Z593⟩,⟨Z1414,Z4863,Z1414,Z1414⟩,⟨Z2169,(R Z5706 u120 120),Z2169,Z2169⟩,⟨(R u113 Z2943 113),Z6831,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩⟩,⟨⟨⟨Z152,(R u63 Z3127 63),Z7032,Z152⟩,⟨(R u15 Z759 15),Z3858,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1762,(R (R Z5081 u22 22) u86 86),Z1762,Z1762⟩,⟨(R Z2400 u102 102),Z6015,(R Z2400 u102 102),(R Z2400 u102 102)⟩⟩,⟨⟨(R Z294 u86 86),(R u63 Z3266 63),Z7220,(R Z294 u86 86)⟩,⟨Z985,Z4228,Z985,Z985⟩,⟨Z1912,Z5273,Z1912,Z1912⟩,⟨Z2594,Z6512,Z2594,Z2594⟩⟩,⟨⟨Z460,Z3489,Z7465,Z460⟩,⟨(R u90 Z1315 90),Z4634,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2055,(R (R (R Z5388 u22 22) u86 86) u102 102),Z2055,Z2055⟩,⟨Z2764,Z6719,Z2764,Z2764⟩⟩,⟨⟨(R u15 Z621 15),Z3689,(R Z7738 u34 34),(R u15 Z621 15)⟩,⟨(R u90 Z1435 90),(R Z4895 u120 120),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2229,(R Z5789 u102 102),Z2229,Z2229⟩,⟨(R Z2989 u26 26),Z6861,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2997,(R (R Z6869 u44 44) u108 108),(R u1 Z6 1)⟩,⟨(R u79 Z646 79),Z3696,(R (R (R Z7749 u34 34) u44 44) u108 108),(R u79 Z646 79)⟩,⟨Z1447,(R (R Z4905 u22 22) u86 86),Z1447,Z1447⟩,⟨(R Z2240 u108 108),(R Z5794 u102 102),(R Z2240 u108 108),(R Z2240 u108 108)⟩⟩,⟨⟨Z161,(R u127 Z3153 127),Z7052,Z161⟩,⟨(R u15 Z767 15),Z3868,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1772,(R (R Z5087 u22 22) u86 86),Z1772,Z1772⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6052,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R u127 Z3291 127),Z7231,(R (R Z299 u86 86) u102 102)⟩,⟨Z990,(R Z4242 u120 120),Z990,Z990⟩,⟨(R Z1920 u102 102),(R Z5281 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2610 49),(R Z6536 u34 34),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R Z483 u26 26),Z3498,Z7486,(R Z483 u26 26)⟩,⟨(R u90 Z1320 90),Z4658,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R (R Z2077 u102 102) u120 120),(R (R Z5395 u22 22) u86 86),(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨(R Z2777 u22 22),Z6724,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u63 Z3024 63),(R (R Z6896 u44 44) u108 108),(R u65 Z29 65)⟩,⟨Z690,Z3741,(R (R Z7771 u44 44) u108 108),Z690⟩,⟨(R Z1496 u95 95),(R (R Z4940 u22 22) u86 86),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2339,(R Z5812 u102 102),Z2339,Z2339⟩⟩,⟨⟨Z182,Z3198,Z7104,Z182⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z3986 u22 22) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1808,(R Z5161 u102 102),Z1808,Z1808⟩,⟨(R u49 Z2510 49),Z6139,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3328,(R (R Z7273 u44 44) u108 108),(R u79 Z344 79)⟩,⟨Z1023,(R (R Z4275 u22 22) u86 86),Z1023,Z1023⟩,⟨(R Z1950 u34 34),(R (R Z5315 u22 22) u86 86),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2656,Z6571,Z2656,Z2656⟩⟩,⟨⟨Z512,Z3553,(R (R Z7623 u44 44) u108 108),Z512⟩,⟨(R u90 Z1336 90),(R (R Z4735 u22 22) u86 86),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2104,(R (R Z5414 u22 22) u86 86),Z2104,Z2104⟩,⟨(R u127 Z2847 127),Z6747,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3071,(R (R Z6966 u44 44) u108 108),(R u65 Z66 65)⟩,⟨Z718,Z3769,Z7812,Z718⟩,⟨(R u90 Z1545 90),(R Z5027 u102 102),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2358,Z5843,Z2358,Z2358⟩⟩,⟨⟨(R u1 Z201 1),Z3226,Z7144,(R u1 Z201 1)⟩,⟨Z941,Z4072,Z941,Z941⟩,⟨Z1850,Z5192,Z1850,Z1850⟩,⟨(R u113 Z2531 113),(R (R Z6213 u44 44) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨Z392,Z3380,(R (R Z7338 u44 44) u108 108),Z392⟩,⟨Z1167,(R (R Z4305 u22 22) u86 86),Z1167,Z1167⟩,⟨Z2028,(R (R Z5348 u22 22) u86 86),Z2028,Z2028⟩,⟨(R Z2695 u120 120),(R (R Z6636 u44 44) u108 108),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z562,Z3598,(R (R Z7679 u44 44) u108 108),Z562⟩,⟨Z1376,(R (R Z4791 u22 22) u86 86),Z1376,Z1376⟩,⟨Z2135,Z5643,Z2135,Z2135⟩,⟨(R u24 Z2879 24),(R (R Z6788 u44 44) u108 108),(R u24 Z2879 24),(R u24 Z2879 24)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3112,Z7006,(R u65 Z117 65)⟩,⟨(R u79 Z743 79),Z3828,(R (R Z7844 u44 44) u108 108),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5066,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2380,(R (R Z5934 u44 44) u108 108),Z2380,Z2380⟩⟩,⟨⟨Z251,(R u127 Z3250 127),(R Z7178 u34 34),Z251⟩,⟨Z974,(R Z4180 u120 120),Z974,Z974⟩,⟨Z1875,(R Z5238 u102 102),Z1875,Z1875⟩,⟨(R u113 Z2568 113),(R (R Z6332 u44 44) u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3451,(R (R Z7389 u44 44) u108 108),(R u65 Z434 65)⟩,⟨Z1248,Z4574,Z1248,Z1248⟩,⟨Z2044,(R (R Z5377 u22 22) u86 86),Z2044,Z2044⟩,⟨(R u113 Z2733 113),(R (R Z6679 u44 44) u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z605,Z3666,Z7714,Z605⟩,⟨(R u90 Z1422 90),(R Z4871 u102 102),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2180,(R Z5756 u102 102),Z2180,Z2180⟩,⟨(R u113 Z2955 113),(R Z6840 u34 34),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3003,(R (R Z6877 u44 44) u108 108),(R u1 Z12 1)⟩,⟨(R u79 Z657 79),Z3703,(R (R (R Z7754 u34 34) u44 44) u108 108),(R u79 Z657 79)⟩,⟨Z1456,Z4917,Z1456,Z1456⟩,⟨Z2305,(R Z5798 u102 102),Z2305,Z2305⟩⟩,⟨⟨Z166,(R u127 Z3164 127),(R Z7072 u34 34),Z166⟩,⟨(R u79 Z789 79),Z3876,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1782,Z5123,Z1782,Z1782⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6080,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨(R u15 Z309 15),(R u127 (R u96 Z3297 96) 127),Z7239,(R u15 Z309 15)⟩,⟨Z1004,Z4252,Z1004,Z1004⟩,⟨Z1927,Z5288,Z1927,Z1927⟩,⟨(R u113 Z2624 113),(R Z6544 u34 34),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u90 Z488 90),Z3505,(R (R (R Z7592 u34 34) u44 44) u108 108),(R u90 Z488 90)⟩,⟨(R u90 Z1324 90),Z4680,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R Z2081 u120 120),(R (R Z5401 u22 22) u86 86),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R Z2801 u86 86) u120 120),Z6729,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u63 Z3036 63),Z6905,(R u65 Z34 65)⟩,⟨Z696,Z3746,Z7781,Z696⟩,⟨Z1510,(R (R Z4945 u22 22) u86 86),Z1510,Z1510⟩,⟨Z2345,Z5819,Z2345,Z2345⟩⟩,⟨⟨Z186,Z3208,(R Z7128 u34 34),Z186⟩,⟨(R (R Z886 u22 22) u26 26),(R Z4014 u102 102),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z1815,Z5168,Z1815,Z1815⟩,⟨(R u49 Z2516 49),(R (R Z6152 u44 44) u108 108),(R u49 Z2516 49),(R u49 Z2516 49)⟩⟩,⟨⟨(R u24 Z359 24),Z3342,Z7277,(R u24 Z359 24)⟩,⟨Z1064,(R (R Z4284 u22 22) u86 86),Z1064,Z1064⟩,⟨Z2002,(R (R Z5321 u22 22) u86 86),Z2002,Z2002⟩,⟨Z2666,Z6588,Z2666,Z2666⟩⟩,⟨⟨(R u15 Z519 15),Z3561,(R (R Z7638 u44 44) u108 108),(R u15 Z519 15)⟩,⟨(R u90 Z1340 90),Z4764,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2109,Z5431,Z2109,Z2109⟩,⟨(R Z2855 u120 120),(R Z6754 u34 34),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3082,(R Z6982 u34 34),(R u65 Z70 65)⟩,⟨Z722,Z3793,(R (R Z7823 u44 44) u108 108),Z722⟩,⟨(R u96 Z1644 96),Z5037,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2362,Z5853,Z2362,Z2362⟩⟩,⟨⟨(R u65 Z221 65),(R u63 Z3233 63),(R (R Z7153 u44 44) u108 108),(R u65 Z221 65)⟩,⟨Z951,Z4108,Z951,Z951⟩,⟨Z1857,(R (R Z5198 u22 22) u86 86),Z1857,Z1857⟩,⟨(R u113 Z2535 113),Z6223,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨Z401,Z3399,(R Z7353 u34 34),Z401⟩,⟨(R (R Z1179 u88 88) u95 95),(R (R Z4310 u22 22) u86 86),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2032,(R (R Z5353 u22 22) u86 86),Z2032,Z2032⟩,⟨(R Z2699 u120 120),Z6647,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z576,Z3642,Z7683,Z576⟩,⟨(R Z1390 u95 95),(R (R Z4795 u22 22) u86 86),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2146,(R Z5679 u102 102),Z2146,Z2146⟩,⟨(R u49 Z2920 49),Z6810,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3120 u108 108),Z7019,(R u65 Z128 65)⟩,⟨(R u79 Z748 79),Z3842,Z7849,(R u79 Z748 79)⟩,⟨Z1752,Z5072,Z1752,Z1752⟩,⟨Z2387,Z5963,Z2387,Z2387⟩⟩,⟨⟨(R Z268 u22 22),(R u127 Z3255 127),Z7186,(R Z268 u22 22)⟩,⟨Z978,(R (R Z4192 u22 22) u86 86),Z978,Z978⟩,⟨Z1891,(R Z5244 u120 120),Z1891,Z1891⟩,⟨(R u113 Z2572 113),(R (R Z6432 u44 44) u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3458,(R (R Z7418 u44 44) u108 108),(R u65 Z446 65)⟩,⟨(R u90 Z1262 90),(R Z4606 u102 102),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2048,(R (R Z5381 u22 22) u86 86),Z2048,Z2048⟩,⟨(R u113 Z2744 113),(R (R Z6685 u44 44) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z614 u108 108),Z3672,(R (R Z7723 u44 44) u108 108),(R Z614 u108 108)⟩,⟨(R u96 Z1426 96),Z4879,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R Z2184 u108 108),(R Z5765 u120 120),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2965,(R Z6845 u34 34),Z2965,Z2965⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u90 Z3007 90),Z6884,(R u65 Z21 65)⟩,⟨Z669,Z3708,(R (R (R Z7760 u34 34) u44 44) u108 108),Z669⟩,⟨Z1470,Z4925,Z1470,Z1470⟩,⟨Z2318,(R Z5803 u102 102),Z2318,Z2318⟩⟩,⟨⟨Z174,Z3177,(R (R Z7077 u44 44) u108 108),Z174⟩,⟨(R u79 Z793 79),Z3880,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1787,Z5149,Z1787,Z1787⟩,⟨(R Z2477 u44 44),Z6103,(R Z2477 u44 44),(R Z2477 u44 44)⟩⟩,⟨⟨(R u15 Z320 15),Z3319,(R Z7250 u34 34),(R u15 Z320 15)⟩,⟨Z1011,(R (R Z4256 u22 22) u86 86),Z1011,Z1011⟩,⟨Z1934,(R Z5300 u120 120),Z1934,Z1934⟩,⟨(R u113 Z2635 113),(R (R (R Z6551 u34 34) u44 44) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u90 Z497 90),Z3522,(R (R Z7607 u44 44) u108 108),(R u90 Z497 90)⟩,⟨(R u90 Z1328 90),Z4708,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2086,(R (R (R Z5405 u22 22) u86 86) u120 120),Z2086,Z2086⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),Z6736,(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 Z3050 127),Z6914,(R u1 Z38 1)⟩,⟨Z706,Z3759,(R (R Z7790 u44 44) u108 108),Z706⟩,⟨(R u96 (R u90 Z1527 90) 96),(R (R (R Z4949 u22 22) u86 86) u120 120),(R u96 (R u90 Z1527 90) 96),(R u96 (R u90 Z1527 90) 96)⟩,⟨Z2350,Z5828,Z2350,Z2350⟩⟩,⟨⟨Z190,Z3215,(R (R (R Z7132 u34 34) u44 44) u108 108),Z190⟩,⟨(R u90 Z905 90),(R Z4038 u120 120),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1825,Z5179,Z1825,Z1825⟩,⟨(R u49 Z2522 49),Z6175,(R u49 Z2522 49),(R u49 Z2522 49)⟩⟩,⟨⟨(R u24 Z369 24),Z3352,(R (R Z7285 u44 44) u108 108),(R u24 Z369 24)⟩,⟨(R Z1072 u86 86),(R (R Z4292 u22 22) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2009,(R (R Z5326 u22 22) u86 86),Z2009,Z2009⟩,⟨Z2681,Z6607,Z2681,Z2681⟩⟩,⟨⟨(R u79 Z543 79),Z3578,(R Z7650 u34 34),(R u79 Z543 79)⟩,⟨Z1345,Z4780,Z1345,Z1345⟩,⟨Z2115,Z5499,Z2115,Z2115⟩,⟨Z2870,(R (R Z6759 u44 44) u108 108),Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3093,(R Z6993 u34 34),(R u1 Z91 1)⟩,⟨(R u15 Z728 15),Z3799,Z7828,(R u15 Z728 15)⟩,⟨(R u96 (R (R Z1654 u88 88) u95 95) 96),Z5050,(R u96 (R (R Z1654 u88 88) u95 95) 96),(R u96 (R (R Z1654 u88 88) u95 95) 96)⟩,⟨Z2366,(R Z5861 u120 120),Z2366,Z2366⟩⟩,⟨⟨(R u65 Z232 65),(R u63 Z3238 63),Z7160,(R u65 Z232 65)⟩,⟨Z965,Z4124,Z965,Z965⟩,⟨(R Z1866 u108 108),(R (R Z5202 u22 22) u86 86),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2540 113),Z6247,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R Z405 u88 88),Z3417,(R Z7359 u34 34),(R Z405 u88 88)⟩,⟨(R u24 Z1189 24),Z4356,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2036,(R (R Z5359 u22 22) u86 86),Z2036,Z2036⟩,⟨(R u49 Z2706 49),Z6659,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z588 u44 44),Z3649,(R Z7690 u34 34),(R Z588 u44 44)⟩,⟨Z1402,Z4809,Z1402,Z1402⟩,⟨(R (R Z2162 u34 34) u44 44),Z5701,(R (R Z2162 u34 34) u44 44),(R (R Z2162 u34 34) u44 44)⟩,⟨(R u49 Z2930 49),(R (R Z6824 u44 44) u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩⟩,⟨⟨⟨Z146,Z3124,(R (R Z7028 u44 44) u108 108),Z146⟩,⟨(R u79 Z755 79),Z3848,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1759 u102 102),(R (R Z5078 u22 22) u86 86),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2397,Z6007,Z2397,Z2397⟩⟩,⟨⟨(R Z273 u22 22),(R u127 (R Z3263 u95 95) 127),Z7200,(R Z273 u22 22)⟩,⟨(R u24 Z982 24),Z4214,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1896,(R Z5255 u120 120),Z1896,Z1896⟩,⟨(R u113 Z2576 113),(R (R Z6476 u44 44) u108 108),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3465,(R Z7445 u34 34),(R u65 Z452 65)⟩,⟨(R u90 Z1268 90),(R Z4620 u102 102),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2052,(R (R (R Z5385 u22 22) u86 86) u102 102),Z2052,Z2052⟩,⟨Z2755,Z6712,Z2755,Z2755⟩⟩,⟨⟨Z618,Z3684,Z7728,Z618⟩,⟨(R u96 (R u90 Z1432 90) 96),(R Z4891 u120 120),(R u96 (R u90 Z1432 90) 96),(R u96 (R u90 Z1432 90) 96)⟩,⟨Z2189,(R Z5780 u120 120),Z2189,Z2189⟩,⟨Z2986,Z6854,Z2986,Z2986⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3012,(R Z6891 u34 34),(R u65 Z25 65)⟩,⟨Z685,Z3724,(R Z7765 u34 34),Z685⟩,⟨Z1482,(R Z4934 u120 120),Z1482,Z1482⟩,⟨Z2328,(R (R Z5808 u102 102) u120 120),Z2328,Z2328⟩⟩,⟨⟨Z178,Z3194,Z7098,Z178⟩,⟨(R u49 (R u1 Z830 1) 49),Z3884,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1796,(R Z5157 u102 102),Z1796,Z1796⟩,⟨(R Z2502 u108 108),Z6123,(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨(R u79 Z335 79),Z3324,(R Z7256 u34 34),(R u79 Z335 79)⟩,⟨(R Z1018 u88 88),(R (R Z4264 u22 22) u86 86),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z1944,Z5309,Z1944,Z1944⟩,⟨Z2652,(R Z6559 u34 34),Z2652,Z2652⟩⟩,⟨⟨(R u90 Z501 90),Z3546,(R (R Z7613 u44 44) u108 108),(R u90 Z501 90)⟩,⟨(R u90 Z1332 90),(R Z4722 u120 120),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2093,(R (R Z5410 u22 22) u86 86),Z2093,Z2093⟩,⟨(R u63 Z2815 63),Z6740,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u127 Z3061 127),Z6925,(R u65 Z62 65)⟩,⟨Z714,Z3763,(R (R Z7808 u44 44) u108 108),Z714⟩,⟨(R u90 Z1533 90),Z4998,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2354,(R Z5835 u120 120),Z2354,Z2354⟩⟩,⟨⟨Z194,Z3222,(R Z7136 u34 34),Z194⟩,⟨Z922,Z4052,Z922,Z922⟩,⟨(R (R Z1844 u34 34) u44 44),Z5186,(R (R Z1844 u34 34) u44 44),(R (R Z1844 u34 34) u44 44)⟩,⟨(R u113 Z2527 113),Z6203,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨Z380,Z3372,Z7291,Z380⟩,⟨(R u24 Z1130 24),(R (R (R Z4301 u22 22) u86 86) u120 120),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2022,(R (R Z5344 u22 22) u86 86),Z2022,Z2022⟩,⟨Z2688,Z6619,Z2688,Z2688⟩⟩,⟨⟨(R u79 Z551 79),Z3589,Z7670,(R u79 Z551 79)⟩,⟨Z1364,(R (R Z4786 u22 22) u86 86),Z1364,Z1364⟩,⟨Z2130,(R Z5619 u102 102),Z2130,Z2130⟩,⟨(R u24 Z2874 24),(R (R Z6774 u44 44) u108 108),(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3097 u44 44),(R Z6998 u34 34),(R u1 Z104 1)⟩,⟨(R u15 Z735 15),Z3814,Z7832,(R u15 Z735 15)⟩,⟨Z1659,Z5056,Z1659,Z1659⟩,⟨Z2370,(R Z5869 u120 120),Z2370,Z2370⟩⟩,⟨⟨(R u65 Z239 65),(R u63 Z3243 63),(R (R Z7166 u44 44) u108 108),(R u65 Z239 65)⟩,⟨Z970,(R (R Z4128 u22 22) u86 86),Z970,Z970⟩,⟨(R Z1870 u108 108),(R (R Z5206 u22 22) u86 86),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u49 Z2545 49),(R (R Z6276 u44 44) u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3433,(R (R Z7365 u44 44) u108 108),(R u1 Z414 1)⟩,⟨(R (R u24 (R Z1204 u22 22) 24) u32 32),Z4454,(R (R u24 (R Z1204 u22 22) 24) u32 32),(R (R u24 (R Z1204 u22 22) 24) u32 32)⟩,⟨Z2040,(R (R (R Z5373 u22 22) u86 86) u102 102),Z2040,Z2040⟩,⟨(R u49 Z2719 49),Z6668,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z594,Z3656,(R Z7696 u34 34),Z594⟩,⟨(R (R Z1415 u26 26) u32 32),Z4864,(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨Z2170,Z5707,Z2170,Z2170⟩,⟨(R u113 Z2946 113),Z6832,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩⟩,⟨⟨⟨Z156,(R u63 Z3128 63),Z7034,Z156⟩,⟨(R u15 Z760 15),Z3860,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1763 u102 102),(R (R Z5082 u22 22) u86 86),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2401,Z6019,Z2401,Z2401⟩⟩,⟨⟨(R Z295 u102 102),(R u63 Z3267 63),(R (R Z7222 u44 44) u108 108),(R Z295 u102 102)⟩,⟨Z986,Z4232,Z986,Z986⟩,⟨Z1913,(R Z5274 u120 120),Z1913,Z1913⟩,⟨(R u49 Z2595 49),(R (R Z6515 u44 44) u108 108),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z463,Z3491,(R (R Z7469 u44 44) u108 108),Z463⟩,⟨(R u90 Z1316 90),Z4636,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2061,(R (R (R Z5389 u22 22) u86 86) u102 102),Z2061,Z2061⟩,⟨Z2765,Z6720,Z2765,Z2765⟩⟩,⟨⟨(R u15 Z622 15),Z3690,(R Z7741 u34 34),(R u15 Z622 15)⟩,⟨(R u90 Z1436 90),(R Z4898 u120 120),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2235,(R Z5790 u102 102),Z2235,Z2235⟩,⟨(R Z2990 u26 26),(R (R Z6864 u44 44) u108 108),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37205 ok37205)
