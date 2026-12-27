import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s33243 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2056415) (lf 972885283060777002) (lf 57349)) (node (lf 1319063) (lf 79170474704912) (lf 1319063) (lf 1319063)) (node (lf 1581121) (lf 1080987067951743028) (lf 1581121) (lf 1581121)) (node (lf 942187) (lf 891816086688284732) (lf 942187) (lf 942187))) (node (node (lf 5033385995) (lf 3440925) (lf 8560280145480326545468) (lf 5033385995)) (node (lf 129204361715851) (lf 7527082315773431414812) (lf 129204361715851) (lf 129204361715851)) (node (lf 113813212455051) (lf 9298140903429819285568) (lf 113813212455051) (lf 113813212455051)) (node (lf 1126030764498567338) (lf 972892974609006674) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 9731956877) (lf 3260743) (lf 9731956877) (lf 9731956877)) (node (lf 103916265447603) (lf 123156979630120) (lf 103916265447603) (lf 103916265447603)) (node (lf 133605361377491) (lf 1135043453861691476) (lf 133605361377491) (lf 133605361377491)) (node (lf 112434676557187077582389300) (lf 9003056017858387312648) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14564139169) (lf 3457393) (lf 14564139169) (lf 14564139169)) (node (lf 67624059232307) (lf 1135009369000722476) (lf 67624059232307) (lf 67624059232307)) (node (lf 121510733439131) (lf 1004400583371014164) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445854497302812360888) (lf 801722104780570644) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 873778601320824964) (lf 17249050865) (lf 909834888814346290) (lf 873778601320824964)) (node (lf 4362346525) (lf 9150404794865009737744) (lf 4362346525) (lf 4362346525)) (node (lf 1614019) (lf 1116992771199762486) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 13154115664) (lf 16443580645) (lf 16443580645))) (node (node (lf 42333143965709) (lf 3522857) (lf 1098989372907094090) (lf 42333143965709)) (node (lf 11745452199) (lf 864776895999770652) (lf 11745452199) (lf 11745452199)) (node (lf 51132458688525) (lf 1135019264605585484) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584211051) (lf 120953527591004) (lf 7584211051) (lf 7584211051))) (node (node (lf 12013723795) (lf 3293521) (lf 12013723795) (lf 12013723795)) (node (lf 12685058197) (lf 918839882200645672) (lf 12685058197) (lf 12685058197)) (node (lf 51133264076821) (lf 1117024664016584816) (lf 51133264076821) (lf 51133264076821)) (node (lf 1135041812513980596) (lf 801717706734059532) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12550643867) (lf 3506553) (lf 12550643867) (lf 12550643867)) (node (lf 9224227823600260169882) (lf 123159932780588) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 51133398229021) (lf 1044916484390510612) (lf 51133398229021) (lf 51133398229021)) (node (lf 16846315707) (lf 1098986071150985236) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 2617319431) (lf 3285391) (lf 909834889216999480) (lf 2617319431)) (node (lf 1474692) (lf 1080943082922999824) (lf 1474692) (lf 1474692)) (node (lf 14430101703) (lf 123157785247802) (lf 14430101703) (lf 14430101703)) (node (lf 16040911015) (lf 108858027147334) (lf 16040911015) (lf 16040911015))) (node (node (lf 702640716170477700) (lf 3195187) (lf 1044956072983199836) (lf 702640716170477700)) (node (lf 16107552912) (lf 8855364982673246896156) (lf 16107552912) (lf 16107552912)) (node (lf 1695823) (lf 1080977167783460942) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 666607517010395144) (lf 1974385) (lf 1974385))) (node (node (lf 99516339626131) (lf 3359067) (lf 99516339626131) (lf 99516339626131)) (node (lf 7010591510958326464662) (lf 136347495596072) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415303) (lf 107761267105800) (lf 135804250415303) (lf 135804250415303)) (node (lf 9150697582724241866934) (lf 909834886264209420) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 85837127663780156267462668) (lf 3506559) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723839311917) (lf 1135002771931168814) (lf 68723839311917) (lf 68723839311917)) (node (lf 139103322218701) (lf 93464864358442) (lf 139103322218701) (lf 139103322218701)) (node (lf 114852675792886373586534460) (lf 846767994779959334) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 22541129293829) (lf 3326221) (lf 1098979471933669432) (lf 22541129293829)) (node (lf 1035927981531652230) (lf 864776894657396764) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15638143113) (lf 927847081992372288) (lf 15638143113) (lf 15638143113)) (node (lf 136905372803301) (lf 990902975072010314) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13892706443) (lf 3391803) (lf 13892706443) (lf 13892706443)) (node (lf 1089973376620331187) (lf 9298239962830412316700) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 62127843434513) (lf 9298239990318203011150) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577896691) (lf 846751502105542664) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282159239) (lf 3342691) (lf 12282159239) (lf 12282159239)) (node (lf 11511056563710617616424) (lf 963869282075574316) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 15101272279) (lf 122608700981260) (lf 15101272279) (lf 15101272279)) (node (lf 136905775554777) (lf 6567788569145960087572) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 6936696433977169445004) (lf 136347495596067) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 139101174472861) (lf 918833285667848244) (lf 139101174472861) (lf 139101174472861)) (node (lf 1827031) (lf 97863783407666) (lf 1827031) (lf 1827031)) (node (lf 1056879) (lf 8560280133385698639910) (lf 1056879) (lf 1056879))))) (node (node (node (node (lf 90119) (lf 2023615) (lf 1098986072627380266) (lf 90119)) (node (lf 1269911) (lf 7084360451406527102992) (lf 1269911) (lf 1269911)) (node (lf 11806492703664705601568) (lf 9298276004821570879540) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1925349) (lf 1004418178241675324) (lf 1925349) (lf 1925349))) (node (node (lf 10403029131) (lf 3359007) (lf 9003056046445689634876) (lf 10403029131)) (node (lf 128655344099466) (lf 9297969746852769595420) (lf 128655344099466) (lf 128655344099466)) (node (lf 120410416439435) (lf 9298239982621621616704) (lf 120410416439435) (lf 120410416439435)) (node (lf 62129722662957) (lf 1044950569250971730) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 10805715081) (lf 3195211) (lf 10805715081) (lf 10805715081)) (node (lf 12685058227) (lf 123157382332456) (lf 12685058227) (lf 12685058227)) (node (lf 1089990970954113218) (lf 9298140915524447191126) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 112434676557187076642734132) (lf 6789149493632830849036) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 972878685320429716) (lf 3178869) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 103916399648939) (lf 1116998268757737516) (lf 103916399648939) (lf 103916399648939)) (node (lf 120410684874907) (lf 891794096455729172) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445854496202495295672) (lf 9002839851673342902292) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 1409392645) (lf 17249018081) (lf 990899682107162674) (lf 1409392645)) (node (lf 12953329821) (lf 9298023783451228373008) (lf 12953329821) (lf 12953329821)) (node (lf 15369609413) (lf 1008926175512969270) (lf 15369609413) (lf 15369609413)) (node (lf 1876165) (lf 118760409915480) (lf 1876165) (lf 1876165))) (node (node (lf 81000833945388945089052676) (lf 3260715) (lf 127556503011408) (lf 81000833945388945089052676)) (node (lf 16040452263) (lf 9298023790048298139676) (lf 16040452263) (lf 16040452263)) (node (lf 59928820162573) (lf 9150548943038434689100) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449927759) (lf 127550597431391) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161436819) (lf 3227987) (lf 14161436819) (lf 14161436819)) (node (lf 9002857885867424759956) (lf 1135012667535654952) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1761367) (lf 105013293342740) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 7969822179145682452492) (lf 8121147479) (lf 8121147479))) (node (node (lf 12550627467) (lf 3375485) (lf 12550627467) (lf 12550627467)) (node (lf 35738222026781) (lf 138553498501164) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725718556701) (lf 1099000914557960212) (lf 68725718556701) (lf 68725718556701)) (node (lf 9298289549712696230074) (lf 81371108868116) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 9597689991) (lf 3350935) (lf 990899682509815864) (lf 9597689991)) (node (lf 15302295684) (lf 8855401004873196158992) (lf 15302295684) (lf 15302295684)) (node (lf 14430036103) (lf 1008926175781404730) (lf 14430036103) (lf 14430036103)) (node (lf 1908841) (lf 990900776048754758) (lf 1908841) (lf 1908841))) (node (node (lf 918820095354028164) (lf 3326259) (lf 1099005865581510760) (lf 918820095354028164)) (node (lf 1466419) (lf 981870486714220572) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929432590) (lf 1008923978100293710) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13577380161132323242088) (lf 8117315064743311228936) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 99516339626117) (lf 3490139) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653868811560468630) (lf 123159932780584) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571270) (lf 1004418174752014344) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 70926621122665) (lf 990899679557025804) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 121506572230805) (lf 98960543219752) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723570810909) (lf 1008906384169156660) (lf 68723570810909) (lf 68723570810909)) (node (lf 1135030266232520908) (lf 1044957720505810986) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 141304224719069) (lf 909834888009039910) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1188972292932182022) (lf 3457297) (lf 945863686504464444) (lf 1188972292932182022)) (node (lf 57728185999369) (lf 1116978477548240924) (lf 57728185999369) (lf 57728185999369)) (node (lf 1044953874094915720) (lf 9150512907644345892928) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1117024664621465828) (lf 111057922941002) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 7600842263877932630150) (lf 3277117) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1482805) (lf 100059182366760) (lf 1482805) (lf 1482805)) (node (lf 12396716465226540220432) (lf 1080981565829988436) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16577880275) (lf 107761266982920) (lf 16577880275) (lf 16577880275))) (node (node (lf 12416376981) (lf 3228009) (lf 12416376981) (lf 12416376981)) (node (lf 136901614297269) (lf 864791188308672556) (lf 136901614297269) (lf 136901614297269)) (node (lf 16711950553) (lf 945832893937762316) (lf 16711950553) (lf 16711950553)) (node (lf 136905775325369) (lf 6567806583544469602324) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 8117414155484147122316) (lf 6641530507245635469328) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9298023808194401697948) (lf 8043708256622689763380) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 141302345474209) (lf 107764488331320) (lf 141302345474209) (lf 141302345474209)) (node (lf 1007711) (lf 801734199408476202) (lf 1007711) (lf 1007711))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2105473) (lf 6936804531906789441586) (lf 77978150488493595035746308)) (node (lf 1237135) (lf 7896017190651223769104) (lf 1237135) (lf 1237135)) (node (lf 17248559293) (lf 9150449851752004452406) (lf 17248559293) (lf 17248559293)) (node (lf 1990887) (lf 1004423675799896124) (lf 1990887) (lf 1990887))) (node (node (lf 13624270987) (lf 3162407) (lf 945864786552963142) (lf 13624270987)) (node (lf 59926403964941) (lf 7084387479601361141788) (lf 59926403964941) (lf 59926403964941)) (node (lf 8634004080183119200394) (lf 1008919579919499340) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68726792233005) (lf 1099000918718709842) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 3422724115) (lf 3342667) (lf 3422724115) (lf 3422724115)) (node (lf 16443154611) (lf 100061195714600) (lf 16443154611) (lf 16443154611)) (node (lf 8929206034056095482002) (lf 9150666042126304673878) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028069) (lf 8560036924712169029644) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1269787) (lf 3309941) (lf 1269787) (lf 1269787)) (node (lf 138001394393259) (lf 1117004865827602476) (lf 138001394393259) (lf 138001394393259)) (node (lf 9224371956933029675162) (lf 81370236452884) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615707) (lf 891820488291565588) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 13221568645) (lf 17248821441) (lf 1098976173398556722) (lf 13221568645)) (node (lf 1843361) (lf 9298077826646756917264) (lf 1843361) (lf 1843361)) (node (lf 56630687948871) (lf 864793388674187322) (lf 56630687948871) (lf 56630687948871)) (node (lf 7047274535) (lf 127556503011391) (lf 7047274535) (lf 7047274535))) (node (node (lf 81000834017453136398098436) (lf 3457325) (lf 990907379896516690) (lf 81000834017453136398098436)) (node (lf 131403384971407) (lf 1008918477186629660) (lf 131403384971407) (lf 131403384971407)) (node (lf 112713566560397) (lf 1080987069562355788) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194319) (lf 6124949611188743929864) (lf 16175194319) (lf 16175194319))) (node (node (lf 46732801187861) (lf 3424597) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407757334) (lf 123158993141800) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 47834326425623) (lf 105015977697340) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130791) (lf 882808890453360652) (lf 16712130791) (lf 16712130791))) (node (node (lf 1286173) (lf 3473789) (lf 1286173) (lf 1286173)) (node (lf 68723570860085) (lf 1008905284254859310) (lf 68723570860085) (lf 68723570860085)) (node (lf 12839492372788972978204) (lf 122608701194278) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 68727329366109) (lf 882798996593393702) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 11208351879) (lf 3260681) (lf 891813888537444408) (lf 11208351879)) (node (lf 88859811084653856798556166) (lf 8855419019271705673744) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15637995717) (lf 9298239979323086733370) (lf 15637995717) (lf 15637995717)) (node (lf 62129454227497) (lf 108858899685446) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 3154255887) (lf 3359031) (lf 1044950569519480914) (lf 3154255887)) (node (lf 102816619602099) (lf 1134992876326518812) (lf 102816619602099) (lf 102816619602099)) (node (lf 131405532684431) (lf 1008926177123582030) (lf 131405532684431) (lf 131405532684431)) (node (lf 13577380161132188991568) (lf 882798994580127752) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 5838921751) (lf 3277149) (lf 5838921751) (lf 5838921751)) (node (lf 66524279136309) (lf 138553498501160) (lf 66524279136309) (lf 66524279136309)) (node (lf 9076798001593970114710) (lf 1044957718224109576) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66527500640313) (lf 990868890010124300) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 121506840682645) (lf 1116991671687995444) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115557187765) (lf 1008908583192444980) (lf 106115557187765) (lf 106115557187765)) (node (lf 1135028616763637916) (lf 846774592856358962) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 1153060609606975708) (lf 990899681301856294) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1122439) (lf 3195157) (lf 107764756873276) (lf 1122439)) (node (lf 1400875) (lf 918820090991181852) (lf 1400875) (lf 1400875)) (node (lf 50033081294923) (lf 123158187900992) (lf 50033081294923) (lf 50033081294923)) (node (lf 7315742795) (lf 122609640030288) (lf 7315742795) (lf 7315742795))) (node (node (lf 18143082815497) (lf 3440961) (lf 18143082815497) (lf 18143082815497)) (node (lf 64325524299827) (lf 113254932512808) (lf 64325524299827) (lf 64325524299827)) (node (lf 50033618231379) (lf 1080983764853276756) (lf 50033618231379) (lf 50033618231379)) (node (lf 16309182643) (lf 107761267212296) (lf 16309182643) (lf 16309182643))) (node (node (lf 14564139159) (lf 3244397) (lf 14564139159) (lf 14564139159)) (node (lf 12953526453) (lf 123157516566572) (lf 12953526453) (lf 12953526453)) (node (lf 1794139) (lf 1004423672578670604) (lf 1794139) (lf 1794139)) (node (lf 136905641238745) (lf 6789203541226405904404) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 270351) (lf 8043483056850111528976) (lf 270351) (lf 270351)) (node (lf 532543) (lf 981883680853753908) (lf 532543) (lf 532543)) (node (lf 1153045214564941984) (lf 101161445752888) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 115457138689183988937637950) (lf 828755797172748330) (lf 115457138689183988937637950) (lf 115457138689183988937637950))))) (node (node (node (node (lf 1597573) (lf 8658034801) (lf 882808893003497522) (lf 1597573)) (node (lf 1826959) (lf 9150395787665754980368) (lf 1826959) (lf 1826959)) (node (lf 9445602264933595545760) (lf 7896134305132256542774) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1876069) (lf 122608835657798) (lf 1876069) (lf 1876069))) (node (node (lf 7453250302387237781643) (lf 3309863) (lf 111063828398154) (lf 7453250302387237781643)) (node (lf 1351139265865949196) (lf 8855274910680699322396) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 51132727140427) (lf 981896874993287244) (lf 51132727140427) (lf 51132727140427)) (node (lf 110016824881924623630434348) (lf 118754504335448) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 10134659219) (lf 3178833) (lf 10134659219) (lf 10134659219)) (node (lf 134702859493557) (lf 102260219002920) (lf 134702859493557) (lf 134702859493557)) (node (lf 64327672045651) (lf 1117015867520909402) (lf 64327672045651) (lf 64327672045651)) (node (lf 1135043461982863588) (lf 8560054939110678544396) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 6107144219) (lf 3408249) (lf 6107144219) (lf 6107144219)) (node (lf 7010609527555859234970) (lf 15033073708) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 51133398294605) (lf 972858889748545556) (lf 51133398294605) (lf 51133398294605)) (node (lf 16980599019) (lf 972885281584381972) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1220741) (lf 3195139) (lf 8560136028093227171896) (lf 1220741)) (node (lf 319523) (lf 1008919575892967440) (lf 319523) (lf 319523)) (node (lf 12027664488512300269574) (lf 9298023806540972556346) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577798375) (lf 14966882412) (lf 16577798375) (lf 16577798375))) (node (node (lf 86321394720901) (lf 3440943) (lf 990910678431400024) (lf 86321394720901)) (node (lf 16174669969) (lf 927827290783072284) (lf 16174669969) (lf 16174669969)) (node (lf 990904631520952460) (lf 9298276018015710412876) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040911055) (lf 630578719991365640) (lf 16040911055) (lf 16040911055))) (node (node (lf 83418980840616371454885892) (lf 3178841) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 135802102669479) (lf 123159127375912) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038389123694614) (lf 127558314950719) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577880247) (lf 8560136003903971360780) (lf 16577880247) (lf 16577880247))) (node (node (lf 51131384569869) (lf 3383707) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738221977645) (lf 963865983540953134) (lf 35738221977645) (lf 35738221977645)) (node (lf 123709890977949) (lf 91266713640998) (lf 123709890977949) (lf 123709890977949)) (node (lf 114852675792889672658419804) (lf 882806693174902822) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 13356032135) (lf 3178765) (lf 1098979471933440056) (lf 13356032135)) (node (lf 100067236438150) (lf 85764860084252) (lf 100067236438150) (lf 100067236438150)) (node (lf 15637995657) (lf 7896125303430559924288) (lf 15637995657) (lf 15637995657)) (node (lf 13282196222757368004648) (lf 945866978798223434) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 9731956871) (lf 3522871) (lf 1099005860212736104) (lf 9731956871)) (node (lf 133603213615283) (lf 1008926173768138780) (lf 133603213615283) (lf 133603213615283)) (node (lf 1071978770998018190) (lf 1080987069696573518) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1990771) (lf 9002812823478508863496) (lf 1990771) (lf 1990771))) (node (node (lf 1499287) (lf 3162467) (lf 1499287) (lf 1499287)) (node (lf 35737953542185) (lf 819754091852234796) (lf 35737953542185) (lf 35737953542185)) (node (lf 189121973370964) (lf 1004384090159480844) (lf 189121973370964) (lf 189121973370964)) (node (lf 113643491687329514818043960) (lf 9002983962463372509196) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 103914386137229) (lf 123159128334414) (lf 103914386137229) (lf 103914386137229)) (node (lf 139100906021045) (lf 864790090139303988) (lf 139100906021045) (lf 139100906021045)) (node (lf 778327) (lf 1004418177570586674) (lf 778327) (lf 778327)) (node (lf 1139548161054572732) (lf 891803991053746214) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1187977) (lf 3326229) (lf 8117513251714218213436) (lf 1187977)) (node (lf 90068884532266470469812234) (lf 1116978477548273692) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 99740291179273090748661770) (lf 8043744292016778559552) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943787) (lf 127558314950736) (lf 16040943787) (lf 16040943787))) (node (node (lf 10035389073414974177288) (lf 3547567) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 64325255864341) (lf 15032746024) (lf 64325255864341) (lf 64325255864341)) (node (lf 102157552558725185994768402) (lf 136354475212884) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 68727597867093) (lf 1098953083654373384) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14563844233) (lf 3285391) (lf 14563844233) (lf 14563844233)) (node (lf 1116998273120780468) (lf 918836583665713196) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 104576584825608357357961242) (lf 122604942622732) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956185273) (lf 801722102901522452) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 778267) (lf 864770297587630096) (lf 778267) (lf 778267)) (node (lf 1581247) (lf 1008923976355463220) (lf 1581247) (lf 1581247)) (node (lf 827459) (lf 122607895412792) (lf 827459) (lf 827459)) (node (lf 2105567) (lf 891820489767960618) (lf 2105567) (lf 2105567)))))) (node (node (node (node (node (lf 90117) (lf 2056383) (lf 990899681570291754) (lf 90117)) (node (lf 1319055) (lf 123154966347792) (lf 1319055) (lf 1319055)) (node (lf 11806208975238779568160) (lf 1117015864970772532) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 876611) (lf 1004413780195098684) (lf 876611) (lf 876611))) (node (node (lf 5033517067) (lf 3473693) (lf 990895279363031100) (lf 5033517067)) (node (lf 102266259726474) (lf 810733700471226396) (lf 102266259726474) (lf 102266259726474)) (node (lf 129207314784459) (lf 1080987068757049408) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129722712141) (lf 1004421478253002834) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 9731956873) (lf 3293511) (lf 9731956873) (lf 9731956873)) (node (lf 12416622771) (lf 819754091852234792) (lf 12416622771) (lf 12416622771)) (node (lf 120410953375891) (lf 1008926177660452950) (lf 120410953375891) (lf 120410953375891)) (node (lf 112434676557187077582258228) (lf 6567707499954620760076) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 14564139145) (lf 3482023) (lf 14564139145) (lf 14564139145)) (node (lf 33539064422427) (lf 918839882200645676) (lf 33539064422427) (lf 33539064422427)) (node (lf 138003542139083) (lf 846758100181942292) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445854497302812229816) (lf 6936804515414115024916) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 1089541) (lf 17249050849) (lf 107764085555250) (lf 1089541)) (node (lf 4362346513) (lf 864770298930003984) (lf 4362346513) (lf 4362346513)) (node (lf 1630403) (lf 1135007169977679926) (lf 1630403) (lf 1630403)) (node (lf 1908965) (lf 14966882384) (lf 1908965) (lf 1908965))) (node (node (lf 42334217707533) (lf 3162411) (lf 115461874925648) (lf 42334217707533)) (node (lf 11745452175) (lf 1008911880116764700) (lf 11745452175) (lf 11745452175)) (node (lf 59928551710733) (lf 8043744298613848326220) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584211047) (lf 122610311331932) (lf 7584211047) (lf 7584211047))) (node (node (lf 14161207443) (lf 3342673) (lf 14161207443) (lf 14161207443)) (node (lf 16443220149) (lf 105558753935400) (lf 16443220149) (lf 16443220149)) (node (lf 64327403610133) (lf 1135039062526099568) (lf 64327403610133) (lf 64327403610133)) (node (lf 1135043461982748852) (lf 6936804511016068513804) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 14698127515) (lf 3539321) (lf 14698127515) (lf 14698127515)) (node (lf 1548349) (lf 1117012562409111596) (lf 1548349) (lf 1548349)) (node (lf 68725718605853) (lf 1044957719029415956) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846250203) (lf 909808493958610964) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 4764803079) (lf 3293443) (lf 107764488208440) (lf 4764803079)) (node (lf 1867956) (lf 1116971880478834704) (lf 1867956) (lf 1867956)) (node (lf 15503843527) (lf 1135009369000935482) (lf 15503843527) (lf 15503843527)) (node (lf 16577781959) (lf 1004418178912763974) (lf 16577781959) (lf 16577781959))) (node (node (lf 7526974222789667537028) (lf 3227955) (lf 120959433277532) (lf 7526974222789667537028)) (node (lf 131954281660560) (lf 9150512887853136592924) (lf 131954281660560) (lf 131954281660560)) (node (lf 44535523139655) (lf 1117005965339295822) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129856946257) (lf 6272640657369000624136) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10537312389) (lf 3391835) (lf 10537312389) (lf 10537312389)) (node (lf 9076653869361651925158) (lf 138546787287080) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441649815) (lf 122608700948488) (lf 119311441649815) (lf 119311441649815)) (node (lf 2039929) (lf 107761535418380) (lf 2039929) (lf 2039929))) (node (node (lf 85837127663781805736230924) (lf 3539327) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723839311901) (lf 1008923975952810030) (lf 68723839311901) (lf 68723839311901)) (node (lf 123709890863261) (lf 122606955659306) (lf 123709890863261) (lf 123709890863261)) (node (lf 139105067245789) (lf 8560136018197622521894) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 1188959098322862084) (lf 3375377) (lf 891820490975920188) (lf 1188959098322862084)) (node (lf 31338833174537) (lf 918820090991149084) (lf 31338833174537) (lf 31338833174537)) (node (lf 127557845958852) (lf 7896134310629814681664) (lf 127557845958852) (lf 127557845958852)) (node (lf 16175145189) (lf 1004423676739420234) (lf 16175145189) (lf 16175145189))) (node (node (lf 11745222791) (lf 3506491) (lf 11745222791) (lf 11745222791)) (node (lf 1089971177462849682) (lf 9298275991627431346204) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 62127843418129) (lf 9298276019115222040654) (lf 62127843418129) (lf 62127843418129)) (node (lf 16846332147) (lf 8560136001704948105224) (lf 16846332147) (lf 16846332147))) (node (node (lf 14429642887) (lf 3457383) (lf 14429642887) (lf 14429642887)) (node (lf 11511308769138242388008) (lf 123157382332460) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 16711885015) (lf 891789698409218060) (lf 16711885015) (lf 16711885015)) (node (lf 136905775554745) (lf 6936723450620822208532) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 8117288054694580748428) (lf 123159665205334) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 139100905971869) (lf 1008918478797242420) (lf 139100905971869) (lf 139100905971869)) (node (lf 1827023) (lf 122607492759602) (lf 1827023) (lf 1827023)) (node (lf 1056863) (lf 1044926380263669798) (lf 1056863) (lf 1056863))))) (node (node (node (node (lf 155655) (lf 1958111) (lf 1044928579018293290) (lf 155655)) (node (lf 1269903) (lf 7527082309176361648144) (lf 1269903) (lf 1269903)) (node (lf 11806492703664705568800) (lf 7527136373262611120182) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990885) (lf 972880879981101116) (lf 1990885) (lf 1990885))) (node (node (lf 11476770955) (lf 3440927) (lf 1098981670956924988) (lf 11476770955)) (node (lf 1053944579064422538) (lf 7084369465202851627036) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 129207314768011) (lf 9298276011418640646208) (lf 129207314768011) (lf 129207314768011)) (node (lf 68727060930637) (lf 1044957723190165586) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 720655664502898824) (lf 3244363) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 103915996995733) (lf 1116991671687872552) (lf 103915996995733) (lf 103915996995733)) (node (lf 981902380672499858) (lf 1080987070233444438) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 139104933028083) (lf 6936723446222775697420) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 972878684649324680) (lf 3195253) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 103916399648923) (lf 1135012667535654956) (lf 103916399648923) (lf 103916399648923)) (node (lf 138003407790235) (lf 1004411578487455764) (lf 138003407790235) (lf 138003407790235)) (node (lf 2056315) (lf 882808890990231572) (lf 2056315) (lf 2056315)))) (node (node (node (lf 9463472261) (lf 17249018049) (lf 1044942877635706930) (lf 9463472261)) (node (lf 15100813469) (lf 918813494458548240) (lf 15100813469) (lf 15100813469)) (node (lf 13758931077) (lf 1117015865104990262) (lf 13758931077) (lf 13758931077)) (node (lf 1892455) (lf 122610043617368) (lf 1892455) (lf 1892455))) (node (node (lf 81000834017446539126980612) (lf 3309867) (lf 13154222160) (lf 81000834017446539126980612)) (node (lf 16040452239) (lf 7600977378459460927516) (lf 16040452239) (lf 16040452239)) (node (lf 59929625468941) (lf 9298122895628379537484) (lf 59929625468941) (lf 59929625468941)) (node (lf 7449731119) (lf 127558314983528) (lf 7449731119) (lf 7449731119))) (node (node (lf 7748434236364146507923) (lf 3277139) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 927853678659469352) (lf 1499191) (lf 1499191)) (node (lf 48934106587207) (lf 105014769737770) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147447) (lf 8560117989505461846028) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698111115) (lf 3391869) (lf 14698111115) (lf 14698111115)) (node (lf 68723839311931) (lf 1117024657037197356) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725718491165) (lf 846767995786592294) (lf 68725718491165) (lf 68725718491165)) (node (lf 2072701) (lf 1098959680724140052) (lf 2072701) (lf 2072701)))) (node (node (node (lf 10134560903) (lf 3178761) (lf 1044942878038360120) (lf 10134560903)) (node (lf 1368103) (lf 9150548910053085855760) (lf 1368103) (lf 1368103)) (node (lf 127008023109831) (lf 1080987068354396218) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642343) (lf 1004423676470984774) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 918820095555379332) (lf 3391797) (lf 134153572876396) (lf 918820095555379332)) (node (lf 32439284441139) (lf 123155771981852) (lf 32439284441139) (lf 32439284441139)) (node (lf 131405532717255) (lf 8855401038958056620110) (lf 131405532717255) (lf 131405532717255)) (node (lf 13577312605488510992464) (lf 747672312182259720) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 810733704834072708) (lf 3539291) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1515577) (lf 1135026961187029032) (lf 1515577) (lf 1515577)) (node (lf 8191327264458147414166) (lf 972852292678778888) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528306077785) (lf 1044942875085570060) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 103914386186381) (lf 138546786959395) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570745373) (lf 9150404814656219037748) (lf 68723570745373) (lf 68723570745373)) (node (lf 1008927827197264028) (lf 93465736896554) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 141304224719037) (lf 107763280248870) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1188972292932182020) (lf 3490065) (lf 972885284268736572) (lf 1188972292932182020)) (node (lf 1333096278779019272) (lf 1134992876326158364) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 127557845958792) (lf 9298086860234290741312) (lf 127557845958792) (lf 127557845958792)) (node (lf 1925227) (lf 122609103372362) (lf 1925227) (lf 1925227))) (node (node (lf 1187857) (lf 3350935) (lf 1187857) (lf 1187857)) (node (lf 31339638579221) (lf 102258474057768) (lf 31339638579221) (lf 31339638579221)) (node (lf 1513271052884099088) (lf 1117010363385823316) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16577880243) (lf 945863683014803464) (lf 16577880243) (lf 16577880243))) (node (node (lf 14563860629) (lf 3260777) (lf 14563860629) (lf 14563860629)) (node (lf 12953526455) (lf 918834384642424876) (lf 12953526455) (lf 12953526455)) (node (lf 1843417) (lf 1004418175020449804) (lf 1843417) (lf 1843417)) (node (lf 141303956283625) (lf 882798995385434132) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 8117414157133615890572) (lf 7084252365015470014480) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1135012671898730652) (lf 1008919578308886580) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1153045214564942040) (lf 122608701341752) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 974959) (lf 6936804527508742930474) (lf 974959) (lf 974959))))) (node (node (node (node (lf 1106053) (lf 8658067577) (lf 882806693980209202) (lf 1106053)) (node (lf 1564823) (lf 8043591143241168617488) (lf 1564823) (lf 1564823)) (node (lf 12953526433) (lf 7896125297933001785398) (lf 12953526433) (lf 12953526433)) (node (lf 1990891) (lf 122608163848252) (lf 1990891) (lf 1990891))) (node (node (lf 11476885643) (lf 3211559) (lf 990900782826750022) (lf 11476885643)) (node (lf 59927477723149) (lf 7527109337371195686940) (lf 59927477723149) (lf 59927477723149)) (node (lf 8634058123378647646346) (lf 9150512914241415659596) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 110016824881924623630630988) (lf 990910671653404760) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 5570207763) (lf 3490125) (lf 5570207763) (lf 5570207763)) (node (lf 134702322573461) (lf 123157516566568) (lf 134702322573461) (lf 134702322573461)) (node (lf 51133264076883) (lf 9298239994716249522262) (lf 51133264076883) (lf 51133264076883)) (node (lf 139104933028021) (lf 6789167508031340363788) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1946378259) (lf 3342709) (lf 1946378259) (lf 1946378259)) (node (lf 102816351084699) (lf 1135019264605519916) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956933029609626) (lf 122605479264276) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615675) (lf 909834886801080340) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 10000375941) (lf 9482761497348356702400) (lf 882808893406150712) (lf 10000375941)) (node (lf 12953329809) (lf 927820693713305616) (lf 12953329809) (lf 12953329809)) (node (lf 47834057990151) (lf 1008911882130030650) (lf 47834057990151) (lf 47834057990151)) (node (lf 6912794663) (lf 127556503011423) (lf 6912794663) (lf 6912794663))) (node (node (lf 86321394720907) (lf 3506477) (lf 1044950575425060946) (lf 86321394720907)) (node (lf 8781505959233624260750) (lf 8855355975473992138780) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121509793849485) (lf 1117015866581385292) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175194287) (lf 6789032397843495747592) (lf 16175194287) (lf 16175194287))) (node (node (lf 10182836931262867980292) (lf 3424599) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 101717107957927) (lf 1080976068271767592) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215151174) (lf 13154902111) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130775) (lf 846753701128798220) (lf 16712130775) (lf 16712130775))) (node (node (lf 33537050976269) (lf 3506557) (lf 33537050976269) (lf 33537050976269)) (node (lf 33539064438813) (lf 9150395804158429397038) (lf 33539064438813) (lf 33539064438813)) (node (lf 12839492372788570325020) (lf 972868785353195558) (lf 12839492372788570325020) (lf 12839492372788570325020)) (node (lf 68727329366077) (lf 8560054953404329705510) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 13355835527) (lf 3293449) (lf 909828287046959160) (lf 13355835527)) (node (lf 88859811120682653817520134) (lf 1080987065535823888) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13356277897) (lf 9298276008120105762874) (lf 13356277897) (lf 13356277897)) (node (lf 66528037642281) (lf 1099000917913403462) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5301739535) (lf 3424567) (lf 1044953868054364248) (lf 5301739535)) (node (lf 100617462112403) (lf 8043744272225569259548) (lf 100617462112403) (lf 100617462112403)) (node (lf 1071978770998051014) (lf 8855419053356566134862) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194345) (lf 8560054936911655288840) (lf 16175194345) (lf 16175194345))) (node (node (lf 10256777044238822162438) (lf 3293533) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 35737953558569) (lf 1135039055815114792) (lf 35737953558569) (lf 35737953558569)) (node (lf 1777753) (lf 74774039224328) (lf 1777753) (lf 1777753)) (node (lf 113643749955258445950943320) (lf 76973062357004) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 103914654638221) (lf 1116999922052169780) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115557187741) (lf 9150422829054728552500) (lf 106115557187741) (lf 106115557187741)) (node (lf 1135030266232406172) (lf 107764085678130) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 1153060609606975676) (lf 1044942876830400550) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 9731907717) (lf 3227925) (lf 1098986073835339836) (lf 9731907717)) (node (lf 32438747504683) (lf 85767544471580) (lf 32438747504683) (lf 32438747504683)) (node (lf 58829174300683) (lf 1080969471202066496) (lf 58829174300683) (lf 58829174300683)) (node (lf 7315742763) (lf 120952655151184) (lf 7315742763) (lf 7315742763))) (node (node (lf 44531361882121) (lf 3473729) (lf 44531361882121) (lf 44531361882121)) (node (lf 64324987412501) (lf 5637505064) (lf 64324987412501) (lf 64324987412501)) (node (lf 63228026216531) (lf 1117012562409111636) (lf 63228026216531) (lf 63228026216531)) (node (lf 9224480056519836713138) (lf 1098986070345678856) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10805747849) (lf 3260781) (lf 10805747849) (lf 10805747849)) (node (lf 136902151184565) (lf 1116992771199516716) (lf 136902151184565) (lf 136902151184565)) (node (lf 51133398278219) (lf 1044912086343999500) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905641238713) (lf 6936777493816350752788) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 778273) (lf 1008892088101863440) (lf 778273) (lf 778273)) (node (lf 516155) (lf 123157382594612) (lf 516155) (lf 516155)) (node (lf 1153045214564909216) (lf 122607895183416) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 2105595) (lf 882808892466626602) (lf 2105595) (lf 2105595))))) (node (node (node (node (lf 1138823) (lf 8658034753) (lf 8560136024794692288562) (lf 1138823)) (node (lf 8191210140627507527822) (lf 9297969740255699828752) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 581699) (lf 1008919578443104310) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 111063828348991) (lf 7315726437) (lf 7315726437))) (node (node (lf 1155085) (lf 3326247) (lf 972888583340490826) (lf 1155085)) (node (lf 1433647) (lf 9150422815860589019164) (lf 1433647) (lf 1433647)) (node (lf 59928820162635) (lf 123158993207372) (lf 59928820162635) (lf 59928820162635)) (node (lf 110016824868412175078228012) (lf 1099000919121363032) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10403094675) (lf 3211601) (lf 10403094675) (lf 10403094675)) (node (lf 12416622741) (lf 981886979388424232) (lf 12416622741) (lf 12416622741)) (node (lf 51132995624981) (lf 1135030266030424154) (lf 51132995624981) (lf 51132995624981)) (node (lf 9298276040563618513076) (lf 9002776796880513089548) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 6107389979) (lf 3424633) (lf 6107389979) (lf 6107389979)) (node (lf 9224227824150620029098) (lf 136347495596076) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725718605909) (lf 1004421474092253204) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980599003) (lf 990899680093896724) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 13221666949) (lf 3219847) (lf 846777892263657528) (lf 13221666949)) (node (lf 352291) (lf 963849490866536464) (lf 352291) (lf 352291)) (node (lf 12027736546106338197510) (lf 9298077849736501100602) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15638257863) (lf 134153572876383) (lf 15638257863) (lf 15638257863))) (node (node (lf 112709673787525) (lf 3457327) (lf 1044953873959944280) (lf 112709673787525)) (node (lf 16174817425) (lf 7896134290838605381660) (lf 16174817425) (lf 16174817425)) (node (lf 112713499443340) (lf 963883575726997582) (lf 112713499443340) (lf 112713499443340)) (node (lf 16040911023) (lf 8559919828922833928200) (lf 16040911023) (lf 16040911023))) (node (node (lf 10182981059645553156100) (lf 3211609) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 100617327796375) (lf 1135020364117164072) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441748167) (lf 666607518017028104) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577781975) (lf 846753703007846412) (lf 16577781975) (lf 16577781975))) (node (node (lf 85835946946058649289785356) (lf 3408255) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 35738221977629) (lf 981880382318870574) (lf 35738221977629) (lf 35738221977629)) (node (lf 139103053766861) (lf 1004403883382341674) (lf 139103053766861) (lf 139103053766861)) (node (lf 114852675792889672658419772) (lf 828753598149492774) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 7305658333200028598407) (lf 3244301) (lf 8560280143281303289912) (lf 7305658333200028598407)) (node (lf 126456052433063) (lf 810733698323644444) (lf 126456052433063) (lf 126456052433063)) (node (lf 15638143173) (lf 1008918479602548800) (lf 15638143173) (lf 15638143173)) (node (lf 136905372803303) (lf 1004418179181199434) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11745239183) (lf 3178809) (lf 11745239183) (lf 11745239183)) (node (lf 102816619585683) (lf 1080987066341130268) (lf 102816619585683) (lf 102816619585683)) (node (lf 8781650092016033906830) (lf 1117015866715603022) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679251) (lf 882806691161636872) (lf 7852679251) (lf 7852679251))) (node (node (lf 1761431) (lf 3195235) (lf 1761431) (lf 1761431)) (node (lf 66524816023605) (lf 837768490630152236) (lf 66524816023605) (lf 66524816023605)) (node (lf 1549304248486510676) (lf 1004403881369075724) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 113643749955258445145505848) (lf 990868891083964428) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 121506572181645) (lf 1080977167783411747) (lf 121506572181645) (lf 121506572181645)) (node (lf 139100906021021) (lf 1008911881727377460) (lf 139100906021021) (lf 139100906021021)) (node (lf 778319) (lf 1004423675128807474) (lf 778319) (lf 778319)) (node (lf 1153060609204125884) (lf 945847186716491814) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 1138699) (lf 3227927) (lf 8560262131081817030716) (lf 1138699)) (node (lf 90068884532267569981440010) (lf 1134992876326191132) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99740291233317385788735498) (lf 1008923977160769600) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846250187) (lf 7248535632) (lf 16846250187) (lf 16846250187))) (node (node (lf 10035389081661512728588) (lf 3162439) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 64325524299797) (lf 131948911886376) (lf 64325524299797) (lf 64325524299797)) (node (lf 102158438002440724053245970) (lf 138553498501204) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727597867061) (lf 9002956938666584981512) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14564139157) (lf 3375473) (lf 14564139157) (lf 14564139157)) (node (lf 1531963) (lf 102260219002924) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357895706) (lf 1099000914021089292) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141303956054201) (lf 7969795161945964691476) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 188431) (lf 918813493921382416) (lf 188431) (lf 188431)) (node (lf 1564859) (lf 9150548929844295155764) (lf 1564859) (lf 1564859)) (node (lf 876647) (lf 1099000916973879352) (lf 876647) (lf 876647)) (node (lf 2105535) (lf 909834888277475370) (lf 2105535) (lf 2105535)))))) (node (node (node (node (node (lf 155653) (lf 2023663) (lf 1044942877098836010) (lf 155653)) (node (lf 1564833) (lf 1134986279256424464) (lf 1564833) (lf 1564833)) (node (lf 11806492703664705601592) (lf 1135030263480287284) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 106994141370981130044981282) (lf 103360469008444) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 80396297311661228071944203) (lf 3490077) (lf 9003002003250161090620) (lf 80396297311661228071944203)) (node (lf 128655344124075) (lf 1008905283046899740) (lf 128655344124075) (lf 128655344124075)) (node (lf 120410282221707) (lf 1117015865776078912) (lf 120410282221707) (lf 120410282221707)) (node (lf 62129722712109) (lf 990907373118521426) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 9731940489) (lf 3342663) (lf 9731940489) (lf 9731940489)) (node (lf 101716973740181) (lf 864790088797028392) (lf 101716973740181) (lf 101716973740181)) (node (lf 133605092909203) (lf 8855419057754612645974) (lf 133605092909203) (lf 133605092909203)) (node (lf 112434528969722038816768052) (lf 882786900220477452) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 828750302433935496) (lf 3506545) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 94905178124558541550665754) (lf 105558753935404) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 121510733373595) (lf 107762072412180) (lf 121510733373595) (lf 121510733373595)) (node (lf 9187586568371679461560) (lf 882806691966943252) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 872488965) (lf 17249050817) (lf 945863685833375794) (lf 872488965)) (node (lf 1319069) (lf 1008911879311458320) (lf 1319069) (lf 1319069)) (node (lf 1663171) (lf 8043744286519220420662) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 115461875032146) (lf 16443547845) (lf 16443547845))) (node (node (lf 42334217805837) (lf 3195179) (lf 118760409858128) (lf 42334217805837)) (node (lf 16040452267) (lf 8855301932278463594524) (lf 16040452267) (lf 16040452267)) (node (lf 59929625501773) (lf 1008923977966075980) (lf 59929625501773) (lf 59929625501773)) (node (lf 7584211023) (lf 1098999263142838335) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013756563) (lf 3162451) (lf 12013756563) (lf 12013756563)) (node (lf 134702859460757) (lf 123158187737128) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327672045589) (lf 1135043460572610680) (lf 64327672045589) (lf 64327672045589)) (node (lf 2023543) (lf 882806691430072332) (lf 2023543) (lf 2023543))) (node (node (lf 12550627475) (lf 3187075) (lf 12550627475) (lf 12550627475)) (node (lf 35738222026805) (lf 131956428636204) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725718556749) (lf 81371108990996) (lf 68725718556749) (lf 68725718556749)) (node (lf 16846250171) (lf 8560199058696801173524) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 2617434119) (lf 3318163) (lf 945863686236028984) (lf 2617434119)) (node (lf 1867908) (lf 1134986279256752144) (lf 1867908) (lf 1867908)) (node (lf 13893165191) (lf 8043744288718243676218) (lf 13893165191) (lf 13893165191)) (node (lf 16577781927) (lf 972886377539240006) (lf 16577781927) (lf 16577781927))) (node (node (lf 918813498284261508) (lf 3277107) (lf 1098999268511744092) (lf 918813498284261508)) (node (lf 131954281660560) (lf 9298086840443081441308) (lf 131954281660560) (lf 131954281660560)) (node (lf 61028331806795) (lf 1135020364117213262) (lf 61028331806795) (lf 61028331806795)) (node (lf 62129856913489) (lf 6936723444023752441864) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12147990677) (lf 3440987) (lf 12147990677) (lf 12147990677)) (node (lf 9076653869361651925142) (lf 981902372551442472) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116164807) (lf 74773166686216) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528440393833) (lf 945863683283238924) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 86322065875085) (lf 79170474893328) (lf 86322065875085) (lf 86322065875085)) (node (lf 33538661785629) (lf 1008926174976098350) (lf 33538661785629) (lf 33538661785629)) (node (lf 139103322218653) (lf 1004418177033715754) (lf 139103322218653) (lf 139103322218653)) (node (lf 139105067245757) (lf 846767996659007526) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 9740061023700435124228) (lf 3408145) (lf 909834889485434940) (lf 9740061023700435124228)) (node (lf 57728185999399) (lf 85767544438812) (lf 57728185999399) (lf 57728185999399)) (node (lf 118760544960648) (lf 8043708263219759530048) (lf 118760544960648) (lf 118760544960648)) (node (lf 16712016101) (lf 1044946171204460618) (lf 16712016101) (lf 16712016101))) (node (node (lf 13892706439) (lf 3178813) (lf 13892706439) (lf 13892706439)) (node (lf 1089973376486105234) (lf 95660598984744) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 1513271052884099148) (lf 981902372551442516) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 16443662547) (lf 846751503984590856) (lf 16443662547) (lf 16443662547))) (node (node (lf 14429905047) (lf 3178857) (lf 14429905047) (lf 14429905047)) (node (lf 106115288719541) (lf 1116991671687872556) (lf 106115288719541) (lf 106115288719541)) (node (lf 1777879) (lf 76972189941772) (lf 1777879) (lf 1777879)) (node (lf 136905775456473) (lf 882796796362145812) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 8117414157133615939732) (lf 123159933640794) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 864795044787683484) (lf 9150503893848021368884) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 141302345474265) (lf 1099000916571226162) (lf 141302345474265) (lf 141302345474265)) (node (lf 1007735) (lf 6936777505910978658346) (lf 1007735) (lf 1007735))))) (node (node (node (node (lf 155659) (lf 1958079) (lf 93465736773674) (lf 155659)) (node (lf 1564827) (lf 7600869285471334072336) (lf 1564827) (lf 1564827)) (node (lf 12953559225) (lf 864791189650931766) (lf 12953559225) (lf 12953559225)) (node (lf 1876163) (lf 990896933999181884) (lf 1876163) (lf 1876163))) (node (node (lf 13624254603) (lf 3490079) (lf 909835989533933638) (lf 13624254603)) (node (lf 33538124898317) (lf 1008906382558543900) (lf 33538124898317) (lf 33538124898317)) (node (lf 8634058124478226456770) (lf 927853679062138956) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 68727060930605) (lf 115455969452114) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1204243) (lf 3260747) (lf 1204243) (lf 1204243)) (node (lf 134702859460787) (lf 864791188308672552) (lf 134702859460787) (lf 134702859460787)) (node (lf 1089988771729391762) (lf 1117015867252473942) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 136905641320629) (lf 882796795825274892) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 972878685320429704) (lf 3228021) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 138001394393267) (lf 112155823800364) (lf 138001394393267) (lf 138001394393267)) (node (lf 9224371956933029675210) (lf 909808494965243924) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615731) (lf 846758099175309332) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 10000343173) (lf 17248952545) (lf 107764085784626) (lf 10000343173)) (node (lf 1319057) (lf 1008918476381323280) (lf 1319057) (lf 1319057)) (node (lf 1026932878448541828) (lf 9298276005921082507318) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449944167) (lf 120959433171036) (lf 7449944167) (lf 7449944167))) (node (node (lf 81000834017453136398098442) (lf 3326251) (lf 134153572876368) (lf 81000834017453136398098442)) (node (lf 96218744414351) (lf 918820091528314908) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939109294114947084) (lf 1008926176989364300) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175194347) (lf 1099005867393450088) (lf 16175194347) (lf 16175194347))) (node (node (lf 1220629) (lf 3293523) (lf 1220629) (lf 1220629)) (node (lf 31339772796967) (lf 112155823800360) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106587159) (lf 105015306608690) (lf 48934106587159) (lf 48934106587159)) (node (lf 7986667575) (lf 828739304498331660) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698373275) (lf 3416479) (lf 14698373275) (lf 14698373275)) (node (lf 33539064504365) (lf 1135039055815114796) (lf 33539064504365) (lf 33539064504365)) (node (lf 12839492372788973043788) (lf 107764958674982) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 68727732084845) (lf 9002956945263654748180) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 11208302727) (lf 3211529) (lf 107764488437816) (lf 11208302727)) (node (lf 30239724216359) (lf 9298122862643030704144) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486466157489704943750) (lf 1117015865373425722) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129454243881) (lf 1044943972181205062) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1171471) (lf 3473717) (lf 1044946171204337738) (lf 1171471)) (node (lf 92487031301390908245950482) (lf 1080949679992766492) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 113813078204559) (lf 9150548944137946316878) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577380161132323242064) (lf 9002758780282980319240) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1237015) (lf 3178845) (lf 1237015) (lf 1237015)) (node (lf 35737953558581) (lf 131956428636200) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798002144061571222) (lf 990866691188293640) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528306077753) (lf 107761535647756) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 121506572230797) (lf 138546787147820) (lf 121506572230797) (lf 121506572230797)) (node (lf 95509714816837451367415836) (lf 7084387492795500675124) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1135030266232520860) (lf 122606955888682) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 141304224522429) (lf 945863685028069414) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 9731907719) (lf 3522833) (lf 990899682778251324) (lf 9731907719)) (node (lf 1333122668064743462) (lf 810733698323677212) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 127557845942408) (lf 963875879145603136) (lf 127557845942408) (lf 127557845942408)) (node (lf 7449976939) (lf 1099000918181838922) (lf 7449976939) (lf 7449976939))) (node (node (lf 44531361898509) (lf 3375425) (lf 44531361898509) (lf 44531361898509)) (node (lf 64325255864371) (lf 105557411594280) (lf 64325255864371) (lf 64325255864371)) (node (lf 1513271052884082704) (lf 1135024762163740756) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 16846315731) (lf 990899679288590344) (lf 16846315731) (lf 16846315731))) (node (node (lf 12416376969) (lf 3309929) (lf 12416376969) (lf 12416376969)) (node (lf 136902151184567) (lf 100061195714604) (lf 136902151184567) (lf 136902151184567)) (node (lf 16711950553) (lf 972854491702034444) (lf 16711950553) (lf 16711950553)) (node (lf 141303956283609) (lf 7453250299084138692628) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 270363) (lf 7526974222785304559632) (lf 270363) (lf 270363)) (node (lf 1135011022429913244) (lf 8855364995867386429492) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1013431976714764448) (lf 1004411580903374904) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 974943) (lf 882806693443338282) (lf 974943) (lf 974943))))) (node (node (node (node (lf 1138821) (lf 8658067569) (lf 828760193340211250) (lf 1138821)) (node (lf 1826967) (lf 1008905282241593360) (lf 1826967) (lf 1826967)) (node (lf 17248559289) (lf 1008918478931460150) (lf 17248559289) (lf 17248559289)) (node (lf 1990851) (lf 1099000917242314812) (lf 1990851) (lf 1990851))) (node (node (lf 13624369291) (lf 3227943) (lf 1044943978355294278) (lf 13624369291)) (node (lf 1351112876580225036) (lf 837755298235498524) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 8634058124478159274122) (lf 9298086866831360507980) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 110016824881924623630630956) (lf 1044953867785855064) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5570224147) (lf 3359055) (lf 5570224147) (lf 5570224147)) (node (lf 12685090997) (lf 1116992771199516712) (lf 12685090997) (lf 12685090997)) (node (lf 64327403610195) (lf 9298276023513268551766) (lf 64327403610195) (lf 64327403610195)) (node (lf 136905641205941) (lf 882798994848563212) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1946378251) (lf 3252619) (lf 1946378251) (lf 1946378251)) (node (lf 138001260109995) (lf 123159127375916) (lf 138001260109995) (lf 138001260109995)) (node (lf 9224371956382669815962) (lf 945837291984273428) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255135803) (lf 107762072289300) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 1155205) (lf 3162371) (lf 846777890384609336) (lf 1155205)) (node (lf 15100813457) (lf 7896134284241535614992) (lf 15100813457) (lf 15100813457)) (node (lf 56630687883271) (lf 8855301948771138011194) (lf 56630687883271) (lf 56630687883271)) (node (lf 108203214782563847118569510) (lf 127558315704424) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 112709673787531) (lf 3359023) (lf 115461875138642) (lf 112709673787531)) (node (lf 12953444497) (lf 9150503880653881835548) (lf 12953444497) (lf 12953444497)) (node (lf 121509793800333) (lf 1135030265090900044) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943823) (lf 6936606350433440595976) (lf 16040943823) (lf 16040943823))) (node (node (lf 10182981059645553156114) (lf 3490135) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 135802102669491) (lf 1117004865827602472) (lf 135802102669491) (lf 135802102669491)) (node (lf 103367511432038939215151126) (lf 111063492976714) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130743) (lf 7969840193544191967244) (lf 16712130743) (lf 16712130743))) (node (node (lf 51129237020685) (lf 3539325) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570860077) (lf 864786791604420654) (lf 68723570860077) (lf 68723570860077)) (node (lf 123709890977997) (lf 1004423674323501094) (lf 123709890977997) (lf 123709890977997)) (node (lf 68727329235005) (lf 6936777503711955402790) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 11208417415) (lf 3326217) (lf 945857082321141816) (lf 11208417415)) (node (lf 100617059360903) (lf 1117015862554853392) (lf 100617059360903) (lf 100617059360903)) (node (lf 15638143175) (lf 7600977398250670227520) (lf 15638143175) (lf 15638143175)) (node (lf 13282196226605860044900) (lf 111057050402890) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 5301985295) (lf 3473719) (lf 1098997064119713880) (lf 5301985295)) (node (lf 133602945179827) (lf 1008923974744850460) (lf 133602945179827) (lf 133602945179827)) (node (lf 999912930287337614) (lf 9150566958536455831630) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 17248952553) (lf 882803392626704392) (lf 17248952553) (lf 17248952553))) (node (node (lf 1237139) (lf 3318163) (lf 1237139) (lf 1237139)) (node (lf 66524816023607) (lf 95663149137964) (lf 66524816023607) (lf 66524816023607)) (node (lf 66526426882133) (lf 1099000913752653832) (lf 66526426882133) (lf 66526426882133)) (node (lf 113643749955258445950943288) (lf 8560262104693537964044) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 121506840682637) (lf 1117004865827602499) (lf 121506840682637) (lf 121506840682637)) (node (lf 139101174472891) (lf 9297996781644673400884) (lf 139101174472891) (lf 139101174472891)) (node (lf 1826911) (lf 122608701292594) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345000124) (lf 107763280478246) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 9731907717) (lf 3277077) (lf 990895278289190972) (lf 9731907717)) (node (lf 32438613270539) (lf 123155771654172) (lf 32438613270539) (lf 32438613270539)) (node (lf 99740291233317385855918146) (lf 1116998268757901376) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7181262891) (lf 122610311200848) (lf 7181262891) (lf 7181262891))) (node (node (lf 44532435656713) (lf 3506497) (lf 44532435656713) (lf 44532435656713)) (node (lf 33538930286613) (lf 117653515894824) (lf 33538930286613) (lf 33538930286613)) (node (lf 63228026183699) (lf 1135026961187029076) (lf 63228026183699) (lf 63228026183699)) (node (lf 2007157) (lf 945830694042075144) (lf 2007157) (lf 2007157))) (node (node (lf 14563942549) (lf 3309933) (lf 14563942549) (lf 14563942549)) (node (lf 16711622837) (lf 1135007169977434156) (lf 16711622837) (lf 16711622837)) (node (lf 104576584825608357357961290) (lf 1044957718492545036) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 136905641107641) (lf 882803393432010772) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 221207) (lf 9297861653864642740240) (lf 221207) (lf 221207)) (node (lf 516151) (lf 1116991671688134708) (lf 516151) (lf 516151)) (node (lf 876645) (lf 1004418177973239864) (lf 876645) (lf 876645)) (node (lf 2105591) (lf 846770193803214890) (lf 2105591) (lf 2105591))))) (node (node (node (node (lf 1204359) (lf 8657969217) (lf 846774593728774194) (lf 1204359)) (node (lf 1318945) (lf 7084369458605781860368) (lf 1318945) (lf 1318945)) (node (lf 614467) (lf 981884780365381686) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 111063828521034) (lf 7852597349) (lf 7852597349))) (node (node (lf 15944059559941) (lf 3424553) (lf 1044946177378549834) (lf 15944059559941)) (node (lf 11142328850567594852366) (lf 9297996768450533867548) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 44535388921869) (lf 1080976068271833164) (lf 44535388921869) (lf 44535388921869)) (node (lf 110016824881924623227781164) (lf 1044956066809110620) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 12013707411) (lf 3244369) (lf 12013707411) (lf 12013707411)) (node (lf 16443187381) (lf 123157785034792) (lf 16443187381) (lf 16443187381)) (node (lf 64327135158293) (lf 9150666044325327929434) (lf 64327135158293) (lf 64327135158293)) (node (lf 1135043461982863540) (lf 6936777489418304241676) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 10537361555) (lf 3449251) (lf 10537361555) (lf 10537361555)) (node (lf 9224227824150620029082) (lf 138546787287084) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 51133398294557) (lf 990873288258060308) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980598971) (lf 1044942875622440980) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1613957) (lf 3227907) (lf 9002857885863061717048) (lf 1613957)) (node (lf 417827) (lf 981863889644453904) (lf 417827) (lf 417827)) (node (lf 12027736550504384708614) (lf 1008919578711539770) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257831) (lf 134155385471092) (lf 15638257831) (lf 15638257831))) (node (node (lf 112710479126669) (lf 3522863) (lf 118760410021976) (lf 112710479126669)) (node (lf 12886327440) (lf 8043708243428550230044) (lf 12886327440) (lf 12886327440)) (node (lf 120960038027404) (lf 981897974504915022) (lf 120960038027404) (lf 120960038027404)) (node (lf 16040714415) (lf 6567707497755597504520) (lf 16040714415) (lf 16040714415))) (node (node (lf 10537312403) (lf 3227993) (lf 10537312403) (lf 10537312403)) (node (lf 135801968418983) (lf 15033073704) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804250415315) (lf 1004384089891045384) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577781943) (lf 9002857861673805905932) (lf 16577781943) (lf 16577781943))) (node (node (lf 85837127663781805736280084) (lf 3441023) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723839311925) (lf 1080959575597416494) (lf 68723839311925) (lf 68723839311925)) (node (lf 121510733389981) (lf 107763548807210) (lf 121510733389981) (lf 121510733389981)) (node (lf 114852675792889672658288700) (lf 882808892198191142) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1122313) (lf 3260685) (lf 1044936275868319800) (lf 1122313)) (node (lf 126455515504774) (lf 819740897712603164) (lf 126455515504774) (lf 126455515504774)) (node (lf 14564237449) (lf 9150503900445091135552) (lf 14564237449) (lf 14564237449)) (node (lf 16175145191) (lf 972888576562495562) (lf 16175145191) (lf 16175145191))) (node (node (lf 13892722831) (lf 3277113) (lf 13892722831) (lf 13892722831)) (node (lf 133603213631667) (lf 1117015863360159772) (lf 133603213631667) (lf 133603213631667)) (node (lf 62127843434573) (lf 1135030265225117774) (lf 62127843434573) (lf 62127843434573)) (node (lf 7852679219) (lf 828737105475076104) (lf 7852679219) (lf 7852679219))) (node (node (lf 12282159251) (lf 3260771) (lf 12282159251) (lf 12282159251)) (node (lf 66524279119913) (lf 864790088797028396) (lf 66524279119913) (lf 66524279119913)) (node (lf 189124053770326) (lf 846753702135431180) (lf 189124053770326) (lf 189124053770326)) (node (lf 113643749955257345633878072) (lf 9003056020057410568204) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 121508719730837) (lf 15033983060) (lf 121508719730837) (lf 121508719730837)) (node (lf 106115557138589) (lf 9150449850652492824628) (lf 106115557138589) (lf 106115557138589)) (node (lf 1843423) (lf 1044932977064927282) (lf 1843423) (lf 1843423)) (node (lf 1056891) (lf 91266713518118) (lf 1056891) (lf 1056891)))) (node (node (node (lf 2885787659) (lf 3375389) (lf 972880880853516348) (lf 2885787659)) (node (lf 102816082649227) (lf 783712102706954268) (lf 102816082649227) (lf 102816082649227)) (node (lf 120410416455883) (lf 8855401031261475225664) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846250155) (lf 14966161488) (lf 16846250155) (lf 16846250155))) (node (node (lf 10035389081661512728584) (lf 3211591) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 11363464596172608782356) (lf 136347495268392) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 102158438020455122562727954) (lf 1117024657037197396) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 66528305913909) (lf 8560280116893024223240) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12416458889) (lf 3408241) (lf 12416458889) (lf 12416458889)) (node (lf 33539064487979) (lf 123157785034796) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510733439179) (lf 1004393986301149204) (lf 121510733439179) (lf 121510733439179)) (node (lf 136904835801273) (lf 8117369114535909539860) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 86441664369572614215221262) (lf 123154966315024) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1564855) (lf 1008926175378751540) (lf 1564855) (lf 1564855)) (node (lf 942183) (lf 107764756766780) (lf 942183) (lf 942183)) (node (lf 2056439) (lf 107763548684330) (lf 2056439) (lf 2056439)))))) (node (node (node (node (node (lf 548869) (lf 2023647) (lf 107763548913706) (lf 548869)) (node (lf 1826977) (lf 783705505637187600) (lf 1826977) (lf 1826977)) (node (lf 96718788228421268288241696) (lf 9150666023434607001652) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892581) (lf 122608163618876) (lf 1892581) (lf 1892581))) (node (node (lf 9597722763) (lf 3522845) (lf 1044938474891575356) (lf 9597722763)) (node (lf 128654538793098) (lf 9150395794262824747036) (lf 128654538793098) (lf 128654538793098)) (node (lf 129207314800843) (lf 1135030264285593664) (lf 129207314800843) (lf 129207314800843)) (node (lf 68726792478765) (lf 1004423677276291154) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10805715085) (lf 3162443) (lf 10805715085) (lf 10805715085)) (node (lf 134702591025331) (lf 918833285130780712) (lf 134702591025331) (lf 134702591025331)) (node (lf 133605361344659) (lf 9150566962934502342742) (lf 133605361344659) (lf 133605361344659)) (node (lf 112434676543674628493180980) (lf 666609716033650700) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 972865490509791368) (lf 3539313) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 94905178124558541550600218) (lf 123158187737132) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138003407855819) (lf 122608701046804) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445854497302006923448) (lf 828743700665794580) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 1409359877) (lf 17249018097) (lf 972885283597647922) (lf 1409359877)) (node (lf 10805813393) (lf 9150449830861283524624) (lf 10805813393) (lf 10805813393)) (node (lf 1728707) (lf 1008923976489680950) (lf 1728707) (lf 1728707)) (node (lf 2007269) (lf 122609640964178) (lf 2007269) (lf 2007269))) (node (node (lf 80999653353768227677749252) (lf 3244331) (lf 120959433146448) (lf 80999653353768227677749252)) (node (lf 11745419407) (lf 9150449837458353291292) (lf 11745419407) (lf 11745419407)) (node (lf 51132727140365) (lf 8855401037858544992332) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584210991) (lf 1099000919389798492) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161240211) (lf 3195219) (lf 14161240211) (lf 14161240211)) (node (lf 16443154581) (lf 1116998268757737512) (lf 16443154581) (lf 16443154581)) (node (lf 102762974726248130400632852) (lf 9298276037806919712880) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121147495) (lf 828739302619283468) (lf 8121147495) (lf 8121147495))) (node (node (lf 14698111123) (lf 3219847) (lf 14698111123) (lf 14698111123)) (node (lf 35738222026797) (lf 136354475212844) (lf 35738222026797) (lf 35738222026797)) (node (lf 51132995575837) (lf 122605479493652) (lf 51132995575837) (lf 51132995575837)) (node (lf 16846119099) (lf 990873288056635412) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 4765048839) (lf 3326211) (lf 972885284000301112) (lf 4765048839)) (node (lf 15302295684) (lf 1008923973939544080) (lf 15302295684) (lf 15302295684)) (node (lf 15503909063) (lf 1008923976758116410) (lf 15503909063) (lf 15503909063)) (node (lf 15503777959) (lf 1004421477447696454) (lf 15503777959) (lf 15503777959))) (node (node (lf 918820095555379338) (lf 3309875) (lf 127556503044200) (lf 918820095555379338)) (node (lf 16107700368) (lf 963856087936303132) (lf 16107700368) (lf 16107700368)) (node (lf 100949364644900102929465358) (lf 8043744299713359953998) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722695761) (lf 882796795556839432) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12147925125) (lf 3473755) (lf 12147925125) (lf 12147925125)) (node (lf 9076653869361651826838) (lf 123159664312360) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 118211661586583) (lf 945830694914506760) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528440393817) (lf 972885281047511052) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 103914386186389) (lf 4496654376) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723570810925) (lf 7084369478396991160372) (lf 68723570810925) (lf 68723570810925)) (node (lf 139103053652125) (lf 1004423674591936554) (lf 139103053652125) (lf 139103053652125)) (node (lf 139105067049149) (lf 9002857875967457067046) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1188972292462395396) (lf 3440913) (lf 107764756643900) (lf 1188972292462395396)) (node (lf 57727112241161) (lf 123155771621404) (lf 57727112241161) (lf 57727112241161)) (node (lf 127556637982856) (lf 1008919579114192960) (lf 127556637982856) (lf 127556637982856)) (node (lf 16712081641) (lf 1044957722653294666) (lf 16712081641) (lf 16712081641))) (node (node (lf 13892968591) (lf 3244349) (lf 13892968591) (lf 13892968591)) (node (lf 1089973376620322962) (lf 98959536521256) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1513254010252525584) (lf 123159664312404) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 16443662515) (lf 909834885995773960) (lf 16443662515) (lf 16443662515))) (node (node (lf 10134659209) (lf 3211625) (lf 10134659209) (lf 10134659209)) (node (lf 12416639157) (lf 1135006070465789996) (lf 12416639157) (lf 12416639157)) (node (lf 16711885015) (lf 122604942393356) (lf 16711885015) (lf 16711885015)) (node (lf 136905775456441) (lf 747678907372978196) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 8117414157133615939724) (lf 702640709391581200) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1135012671898730676) (lf 9298077846437966217268) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 123709890961569) (lf 1004406083345154104) (lf 123709890961569) (lf 123709890961569)) (node (lf 1007727) (lf 882803394908405802) (lf 1007727) (lf 1007727))))) (node (node (node (node (lf 548875) (lf 9445859000902036996286) (lf 1098971775352274986) (lf 548875)) (node (lf 1826971) (lf 810727103401459728) (lf 1826971) (lf 1826971)) (node (lf 12953559201) (lf 1008911881861595190) (lf 12953559201) (lf 12953559201)) (node (lf 1925351) (lf 990895278490615868) (lf 1925351) (lf 1925351))) (node (node (lf 11476787339) (lf 3522847) (lf 108864805142598) (lf 11476787339)) (node (lf 59927477723179) (lf 9150404801462079504412) (lf 59927477723179) (lf 59927477723179)) (node (lf 8043708269824413548682) (lf 8043708269816829296716) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129722466349) (lf 122609640243282) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1543675923) (lf 3293515) (lf 1543675923) (lf 1543675923)) (node (lf 12148170901) (lf 918834384642424872) (lf 12148170901) (lf 12148170901)) (node (lf 1089990970752647314) (lf 1135030265761988694) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 139104664576181) (lf 747674509326467084) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 972878685320413320) (lf 3277173) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 103916399583387) (lf 123158993141804) (lf 103916399583387) (lf 103916399583387)) (node (lf 8191345281055680184474) (lf 1004413777510744084) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615723) (lf 9002857866071852417044) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 1122437) (lf 17248952513) (lf 1098986073164251186) (lf 1122437)) (node (lf 1581217) (lf 8855355968876922372112) (lf 1581217) (lf 1581217)) (node (lf 1630279) (lf 7527136375461634375738) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 122610312052828) (lf 7047274567) (lf 7047274567))) (node (node (lf 81000834017453136196747268) (lf 3391789) (lf 972892981387001938) (lf 81000834017453136196747268)) (node (lf 131403384971431) (lf 7896125283639350624284) (lf 131403384971431) (lf 131403384971431)) (node (lf 121509793849541) (lf 8855419052257054507084) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175194343) (lf 134155384815724) (lf 16175194343) (lf 16175194343))) (node (node (lf 29139004465171) (lf 3342675) (lf 29139004465171) (lf 29139004465171)) (node (lf 93696104730989123407855638) (lf 963882476215304232) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426781003847) (lf 105015709261880) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130803) (lf 9002839847275296391180) (lf 16712130803) (lf 16712130803))) (node (node (lf 8043618171440365453450) (lf 3441021) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 33539064504349) (lf 1135043453861691436) (lf 33539064504349) (lf 33539064504349)) (node (lf 12839352759550854397980) (lf 107763280371750) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 70926889558125) (lf 990873289130475540) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 13355786375) (lf 3227913) (lf 1098986073566904376) (lf 13355786375)) (node (lf 30239321546759) (lf 1008926172962832400) (lf 30239321546759) (lf 30239321546759)) (node (lf 14564253893) (lf 1135030263882940474) (lf 14564253893) (lf 14564253893)) (node (lf 66527500754985) (lf 1044957722384859206) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1140973575) (lf 3506485) (lf 972892975481421906) (lf 1140973575)) (node (lf 92487031319405306755432466) (lf 1116978477548601372) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 131405532717199) (lf 9298122896727891165262) (lf 131405532717199) (lf 131405532717199)) (node (lf 13577380161132323209296) (lf 6936741458422261956616) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 5838659591) (lf 3244381) (lf 5838659591) (lf 5838659591)) (node (lf 31339772813353) (lf 136354475212840) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076798002144061472918) (lf 1044909887320743944) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528305946681) (lf 1098986070614114316) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 121508719730843) (lf 1116991671687872547) (lf 121508719730843) (lf 121508719730843)) (node (lf 95509714830349899516968988) (lf 837768492375031860) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 9298167940976811278492) (lf 1099000916034355242) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 139104664395965) (lf 972885282792341542) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 9731907719) (lf 3178773) (lf 1044942878306795580) (lf 9731907719)) (node (lf 1333122668064743432) (lf 864776894657429532) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 1663051) (lf 981890277923520576) (lf 1663051) (lf 1663051)) (node (lf 8255283307) (lf 115455096930384) (lf 8255283307) (lf 8255283307))) (node (node (lf 44531361898505) (lf 3408193) (lf 44531361898505) (lf 44531361898505)) (node (lf 33538661834773) (lf 112155286667304) (lf 33538661834773) (lf 33538661834773)) (node (lf 1728595) (lf 123159932780628) (lf 1728595) (lf 1728595)) (node (lf 16846315699) (lf 1044942874817134600) (lf 16846315699) (lf 16846315699))) (node (node (lf 14563860617) (lf 3178861) (lf 14563860617) (lf 14563860617)) (node (lf 16711622839) (lf 963870381587218476) (lf 16711622839) (lf 16711622839)) (node (lf 2040025) (lf 990868890211549196) (lf 2040025) (lf 2040025)) (node (lf 141303956283577) (lf 8560054943508725055508) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 270359) (lf 702640712344371216) (lf 270359) (lf 270359)) (node (lf 1135012671898681500) (lf 9150512901047276126260) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 9445746397716005191840) (lf 1004413779926663224) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 909407) (lf 828755795293700138) (lf 909407) (lf 909407))))) (node (node (node (node (lf 1204357) (lf 8658067521) (lf 9002839868166017318962) (lf 1204357)) (node (lf 1564815) (lf 8855247882485865283600) (lf 1564815) (lf 1564815)) (node (lf 17248559265) (lf 9150503894947532996662) (lf 17248559265) (lf 17248559265)) (node (lf 1089999768121016514) (lf 108864805265478) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 13624500363) (lf 3260711) (lf 108864805371974) (lf 13624500363)) (node (lf 11068532865973856059404) (lf 1008908581581832220) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1679437) (lf 963882476215369804) (lf 1679437) (lf 1679437)) (node (lf 110016382146554406048989228) (lf 1044957723592818776) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5570453523) (lf 3539279) (lf 5570453523) (lf 5570453523)) (node (lf 103916265447573) (lf 864793387331960872) (lf 103916265447573) (lf 103916265447573)) (node (lf 48933972369429) (lf 1080987070501879898) (lf 48933972369429) (lf 48933972369429)) (node (lf 139104664461493) (lf 765688907835981836) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3959660571) (lf 3375481) (lf 3959660571) (lf 3959660571)) (node (lf 138001260044443) (lf 1135020364117164076) (lf 138001260044443) (lf 138001260044443)) (node (lf 1810525) (lf 1004418175557320724) (lf 1810525) (lf 1810525)) (node (lf 16980599027) (lf 945863683820109844) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 13221601413) (lf 3187075) (lf 7969840217733447778360) (lf 13221601413)) (node (lf 15101075617) (lf 8043708236831480463376) (lf 15101075617) (lf 15101075617)) (node (lf 12027736550504854511682) (lf 9150449853951027707962) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040927463) (lf 13154222175) (lf 16040927463) (lf 16040927463))) (node (node (lf 112710479093899) (lf 3408175) (lf 1098993770953605202) (lf 112710479093899)) (node (lf 16174817455) (lf 9298077833243826683932) (lf 16174817455) (lf 16174817455)) (node (lf 120960038027460) (lf 9150666036628746534988) (lf 120960038027460) (lf 120960038027460)) (node (lf 16040943791) (lf 882782501905465352) (lf 16040943791) (lf 16040943791))) (node (node (lf 10182981059645083369476) (lf 3539287) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 101717107859607) (lf 1135019264605519912) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215052822) (lf 120959097626716) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577880279) (lf 8117414146134136815628) (lf 16577880279) (lf 16577880279))) (node (node (lf 51131384569877) (lf 3359103) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570860061) (lf 927837186387722286) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103322218715) (lf 1044926379995160614) (lf 139103322218715) (lf 139103322218715)) (node (lf 68726792364093) (lf 882803394639970342) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 13355901063) (lf 3391755) (lf 101162318168120) (lf 13355901063)) (node (lf 127005875364007) (lf 1135030261064368144) (lf 127005875364007) (lf 127005875364007)) (node (lf 14564253833) (lf 918839882737614912) (lf 14564253833) (lf 14564253833)) (node (lf 13282160193960349040680) (lf 122609103142986) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 9731956875) (lf 3506487) (lf 1098999263142969436) (lf 9731956875)) (node (lf 102816485367955) (lf 8855401011470265925660) (lf 102816485367955) (lf 102816485367955)) (node (lf 1071978770998050958) (lf 9298140911126400680014) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 140753663541480) (lf 7748434226463977652232) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1237127) (lf 3514795) (lf 1237127) (lf 1237127)) (node (lf 66524279136297) (lf 123156979630124) (lf 66524279136297) (lf 66524279136297)) (node (lf 1549304248486510676) (lf 666609717040283660) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 113643749955258445950812216) (lf 972854492574449676) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 121508719763613) (lf 113255335444515) (lf 121508719763613) (lf 121508719763613)) (node (lf 103916399665309) (lf 7527136372163099492404) (lf 103916399665309) (lf 103916399665309)) (node (lf 778331) (lf 97862910869554) (lf 778331) (lf 778331)) (node (lf 1153060609606779068) (lf 1098986072358944806) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 1122437) (lf 3293461) (lf 103361341423676) (lf 1122437)) (node (lf 90068884478223274941366282) (lf 1080949679992438812) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99739700883462732043010058) (lf 1135012667535818816) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943819) (lf 127550328922192) (lf 16040943819) (lf 16040943819))) (node (node (lf 10035172900632860393480) (lf 3522881) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 64325524332597) (lf 119852807585832) (lf 64325524332597) (lf 64325524332597)) (node (lf 102158438020456222141603906) (lf 131956428636244) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 66528306159701) (lf 74774039101448) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12416360585) (lf 3342701) (lf 12416360585) (lf 12416360585)) (node (lf 16711688377) (lf 864793387331960876) (lf 16711688377) (lf 16711688377)) (node (lf 104575551798932480008470554) (lf 76973062479884) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 141303956185305) (lf 7305712375291212873748) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 221199) (lf 819734300642836496) (lf 221199) (lf 221199)) (node (lf 516143) (lf 1135006070466052148) (lf 516143) (lf 516143)) (node (lf 942181) (lf 1004423675531460664) (lf 942181) (lf 942181)) (node (lf 2105583) (lf 9002857878166480322602) (lf 2105583) (lf 2105583))))) (node (node (node (node (lf 1204363) (lf 17249050873) (lf 9002857882564526833714) (lf 1204363)) (node (lf 2214830097) (lf 819734302656217104) (lf 2214830097) (lf 2214830097)) (node (lf 680003) (lf 123157516812342) (lf 680003) (lf 680003)) (node (lf 7852630117) (lf 122609104093258) (lf 7852630117) (lf 7852630117))) (node (node (lf 24740957921293) (lf 3457321) (lf 111063828627530) (lf 24740957921293)) (node (lf 11142328850567594819598) (lf 7527136358968959959068) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 59929625469003) (lf 1117004865827668044) (lf 59929625469003) (lf 59929625469003)) (node (lf 1957999) (lf 1044957723861254236) (lf 1957999) (lf 1957999))) (node (node (lf 14161191059) (lf 3260753) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025301) (lf 1135009369000722472) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327672078421) (lf 9298276025712291807322) (lf 64327672078421) (lf 64327672078421)) (node (lf 1117027414004498612) (lf 882803392895139852) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 10537361547) (lf 3473785) (lf 10537361547) (lf 10537361547)) (node (lf 9224227824150619963546) (lf 123159664312364) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725718605901) (lf 1004423673115541524) (lf 68725718605901) (lf 68725718605901)) (node (lf 16846315739) (lf 107762072518676) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 1105927) (lf 3260675) (lf 891820490707484728) (lf 1105927)) (node (lf 15369412741) (lf 123154966675472) (lf 15369412741) (lf 15369412741)) (node (lf 98531217821735768159698950) (lf 981886979388637242) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911047) (lf 909835982755938374) (lf 16040911047) (lf 16040911047))) (node (node (lf 112710479093893) (lf 3162419) (lf 1098997069488488536) (lf 112710479093893)) (node (lf 16107700398) (lf 1008919576698273820) (lf 16107700398) (lf 16107700398)) (node (lf 120960037978252) (lf 123159127425102) (lf 120960037978252) (lf 120960037978252)) (node (lf 8855513644349823500462) (lf 882786899952041992) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12147925139) (lf 3277145) (lf 12147925139) (lf 12147925139)) (node (lf 135801968320663) (lf 131948912214056) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441748119) (lf 846751503112175624) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577650871) (lf 891820487754694668) (lf 16577650871) (lf 16577650871))) (node (node (lf 85837127663781805736280076) (lf 3473791) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 35738221912093) (lf 1116988373153251374) (lf 35738221912093) (lf 35738221912093)) (node (lf 139103053766813) (lf 122608701227050) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852675792889672121417788) (lf 7305757421183091310630) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 22541129293831) (lf 3293453) (lf 9003056044246666379320) (lf 22541129293831)) (node (lf 126456052375686) (lf 837755296490520604) (lf 126456052375686) (lf 126456052375686)) (node (lf 15637979273) (lf 9298077853035035983936) (lf 15637979273) (lf 15637979273)) (node (lf 16712016103) (lf 1004421477716131914) (lf 16712016103) (lf 16712016103))) (node (node (lf 11745222795) (lf 3359035) (lf 11745222795) (lf 11745222795)) (node (lf 837769598330101906) (lf 1135030261869674524) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 44535523155985) (lf 9150666037728258162766) (lf 44535523155985) (lf 44535523155985)) (node (lf 7718199347) (lf 882808890184925192) (lf 7718199347) (lf 7718199347))) (node (node (lf 14429642899) (lf 3309923) (lf 14429642899) (lf 14429642899)) (node (lf 66524816023593) (lf 98961684070444) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101272279) (lf 107761535541260) (lf 15101272279) (lf 15101272279)) (node (lf 136905775554793) (lf 1098955282677858316) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 121508719730829) (lf 131948912214051) (lf 121508719730829) (lf 121508719730829)) (node (lf 139101174472885) (lf 9298023803242437673012) (lf 139101174472885) (lf 139101174472885)) (node (lf 1827035) (lf 1044957721042681906) (lf 1827035) (lf 1827035)) (node (lf 1056887) (lf 1098969576328790054) (lf 1056887) (lf 1056887)))) (node (node (node (lf 5033271307) (lf 3391773) (lf 9002983988851651575868) (lf 5033271307)) (node (lf 129205167055019) (lf 7084360458003596869660) (lf 129205167055019) (lf 129205167055019)) (node (lf 129206509478091) (lf 1008926176184057920) (lf 129206509478091) (lf 129206509478091)) (node (lf 15772246187) (lf 134155384815696) (lf 15772246187) (lf 15772246187))) (node (node (lf 10035389081661512712200) (lf 3227975) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 11363716799950966136852) (lf 138546786959400) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 102158438020456222074355730) (lf 1135039055815114836) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727329169461) (lf 1044909887589253128) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14563942537) (lf 3441009) (lf 14563942537) (lf 14563942537)) (node (lf 33539064487963) (lf 1116994970222805036) (lf 33539064487963) (lf 33539064487963)) (node (lf 138003542139091) (lf 1004396185324437524) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445854497302812360920) (lf 8560090972305744085012) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1319067) (lf 1116971880478474256) (lf 1319067) (lf 1319067)) (node (lf 1564847) (lf 9150566944242804670516) (lf 1564847) (lf 1564847)) (node (lf 843811) (lf 122608701374524) (lf 843811) (lf 843811)) (node (lf 2056431) (lf 945863685296504874) (lf 2056431) (lf 2056431)))))))
set_option maxRecDepth 524288 in
private def p33243 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x37c010401980321834122524d87fa1cd40ac8344a497492c28a85231f2d492e857851d1f311436213850c9f9f3f3c2918f64a4933f3428e8f64a48f056c9125245805e48343038244a48718f4884801304bd490628e90b0a47f1474859523d8356035c10d488791f2221a91dc19b0f2a13c42bc5239845a061291bc79d073548d62aa8b46a4671abc3568616a4630ff40ac8340933726744cd522f8c7a19a2916c6170cd2032c8b1522b85521b4c15f51c38c52470a914cfa1217e145c85b52278fea1ff43e8450d8de214325bfcb7f154e2a6c1d38a78a44b178439d84470a9d488e118856b03111436094850ca44306642788576a40b109433f861696ff48145c483a916fd487e019912c8bdf17742b58231104617ba89cc03722710e761fd839ca43b07fc1048184a43719cc03e860504ee2584456c8eb115910b6257842ca433081c10a8184a42f00f42165215a40e089410481e4a427047c2875211a4124832907c7f70fad4836026825ea417177c2f08508a4131914320880e859b08f41665207844a0612902c3b3077e30da901c427023e1432900c79d0739458e4109162a3ff209420c51fd884e14328fdc62f0086196403391f992da214e4aa885283a3202440381d0a3ef08b40c651f582b20d1a8f9c63d04b5447e1fc822f07be106245ad11f116947c6068829e873f0fec1cf51ef87f61e741cf51ed8342079a8f5c67f012e0a228f4c8130df61ef28f3c627062209228f2c6730cea427a35dc6bb0d6e185a8f1c23b00fa09e22f9c82d0be547865d391df94aa027c56e459f980e2ffc2cf8c08a3bb444442c51db8ffa1fcc3c351d9902a1ef28ebc15b0a9947561fd86e30dce0e82883c41d0cea441c8e851d383fe08240c351d18476020c13c42478c5200f412351cf92aa21da8e6c6d50da6203a8e5c0350481472601a8248a38f1f3c38e487991d621e28e2c7ff0fe6188c36b51c3807a09128e0c22b10021fcc2e185f08f53182430587a8a1df191c87751bf826206f226bc5dd01ba135a8dec3f9106208dc20c51bb906217c28dcc8250fad46de35383f701a20a722cfc8150f221a2c2cf87bf0d9a25f64d589ad12f946d6353868d0d9946ce40b8406a3630c9c8cc51af80fa455a8d6c61f0f661a6a8d5c6dd0a46044409b82cd235322fc43751a78196207c40751a58846178c2f0844ca32f20c48cb51a38ece1de440751a18a4604da8cfc2b30122039c248519d8dba148c088870722260b3a45fc9a5117d466e18d91998072091a8cbc5dd046e17ca8cac22d23270374085418fa156187c856418b831608040c7519182521442197c3f5065d463e211805301ce11328c6c33321dd462e046848ea31326e445a5187840a085c085487f935a21fa8c2c22f2307056c0c651698e5645a2065c7990f2e185a063c0c7002a032a8c0c08d092145fe8559177213145f60fb80faa2f71e6c2df87d6a2f306642bd517789463d0a8bac6a70d9d45ce353824d053d1f6e2f180e70fb545c60468492a2df42ac2558f42a2db188c8b5c035048945a61fa824d0d4e0a7c0fd8330a2cf00cc08c8020a2cb0fec3d291638d5a203a8b0c5df07f61e9c407515f8de204a417141eb8dc2185c398871e83d307a40ff81eaa2a718148a9869aa2bb18cc023843c909b269c4264789806607640a547858f121fd43c2515b8f361f428acc7b109561a6a8abc025095203cc05551558c0a454e4b789a512b145463d885250e0d453e3388696a29b00ac08280c4a29719cc1488696a29308940c45145805e45128a3c38f043525c64ca8970a28b041406051438c52411a8a0c609050d44fe3d98706a27b1cfc0b28344a27705cc0b3821aa27312d421651378a3a044c09c51358e7e05942a65133883e1b6c08984fc90eb25e443a4907920e269442c475f8ebe1dac40751318f361642897c623048544b604580c0a25717742f951298eca1ddc407469d884a44a219bc3370d33015412f45f58d3a17d434c51298cfe025c24851278f4a0e6a892c08b02370a8414341198236046410d5113917e26944c44891a22622423edc6bd09ad1f663ec87f30fb543ae18990eaa24705641b38184a243178c26b489b8c46189c86448499092226a881c8991207255448148a3a206228a88fc9b912f544764d28906a23710842165119864e23ee3138246906f20dc47d5117884218a4216511591f6444e4d28964a1ff108487f5111934a228a887c8fd121144360ad821a92cf19cc3388ffa92570c841204841908224aa41dc83b12cd231642088c491fb20ec47e510b86360902884c6230489441e23c88451155441634d8907220726944b74893934e224a880c6230c52431a87fc6250859243e08e814a908b211448748a59126269c45250fd90321d5a87dc9a5112143e646188a7932a229a434c98310d143de0af8163004143d60b0815d004143ce0ab8155004143c63cd81a30b2112b634880a3095943be02c825ea1db177c23e84d688130fc42044c11811e0a8c1454b27860a2c5608e82e28e47027c07b471d8e46182c38e4b0d961a0d6c1a6835916292c365868c11069e2c9a586c35106ba2c32875c11d21d31b9c17150e7844a05640c650e5833e068c24941d18392074410d50e38406082c0f350e18ff61fcc0d0839ca1bf014402a821aa1b700dc86d50dd8066052a86dc4b10859) (ReplayFast.packedGroup 6 0x20443fb87f90ff62f94411883107d20e8c3c7822b0f1a301c604868b0b72167c3528bef01ba448426c846f0882273e3288bfa8f1f2c2c603928510221fdc3fc87fb17ca208c41883e90456302434583a309ba2fbc06e912109b211bc2208bfb0ca21e362b585ec8ca3165c2dc8bff17ea1e4427887bf0aea23ac4d943e997ba302434583a313a2273c54383e90b564a3c47888ef11e624cc4bc89810f821efc3f287e70f1e1e443c686cd0d922ffc27184dd0c9a19440d68a1917de223411a80dd09b2262410d842f08821c140a68bfb0a6e145429c529d80f2042a94dc47d0b254a6603c9194a52f08c42f8529588fa1f6a939c79313721a9c139897b2312237c939829ca52711f40d687a70b254a4622084d48da3110426c88050a9d1b2e36887e10d954a3e110928d903a1022945c7bf0fce1b32944c0cd01b62ecc353827305394a1e43588f4a4f3171493c5285a442300a941c02f04914a068d88186a4ff065c0df527d811a03224c3c8f7130d49ee11a85f0a4f308ac2f852778b4a2fd293ac16b043549ce0fb8386a4e306643c884f10af149be35286cea4db10341f7526b8b522fd2934c6ab053d220e31e920c90d306fc07f8869110548f63c88578a47725f43df5229926614d2910c56b243708c489551f1a2ee47c28fac22b225522b6456888aa3e3091c0c5846d0072188c12451bb897e12ec23e85cc80970124025821aa36b210c444495d83fa25728d9c0fb0d9a21b64368986a35f22bc14c51ab8d6213628d0c1f7037d467e35886d6a33b11042a749498f2225228bcc0d301f945de0178240a2df04a437882e4a2d3004c00e814aa2c708ec90d515987fa47d28a8c23d2339441e11e91aa938710948cf49c186ae45a24dfd24b245126f62eb92209377009c8d049b9902a46d24dbc61f22a126b630f9158935745bc8534723843e1c8a4d3c5df247926962eb923a933b1e648b149958106441a216c4250859263e1fb91f0930717748dd495787e246ca4aac291235d25262eb917891f3126c8bb440b87e2102a14ec3f7053909e611d827884f708ec13d4277847609da23dc41d08f510de20d8436887b106c21e433187ea0cc2129c23904a5094611c8250853f0fdc14f4479883a11e2167c23d059d101e1f88406880b0fc4202440387e2100a27dc41f09f510e620d84388877106c21d443f883610fa27bc41f09ed13fe20f84fe89f3107c27c45778bae15da2bdc5d70af5131e2ed84c68aeb175c2ba487b91f221ea47bc8f911ed236647c88d8917b23e445e48a191f22282436c8f910d907f64ab81fc910b255c442491392ae244a475c957129121ae4ab886a802323ac008486191d6218242ac8eb10a9232647588c890872554421495392aa254a490c9551241217e4aa885e925b25544964635930618d24c0c983130122ee4c188ba9163260c458489f9306227a498c99d126124ce4ce8932810b26b40424979935a26aa4a1c9ad128523864d688e0919726b446548af935a22ba4acc9b912b1211e4dc8846928326e44a049159372245246fc9b911bd23464dc88d092c725e44c7495192f2254249fc979127d23a64bc88e891bb25e446e494f932a253a48ec9951239242e4ca890a91cf2654473485b932a216a49dc9a71275246e4d3891a911b26944464835934a20d2492c9a512491fc64df87f092c3270c3f8495f93761fc24aec9c10fe1256e4de87f092b326dc3f8463592c618d2302c95d0c09223e4ad8604911b2564302488b92c21812444c95f0c0907f644681fc90f7223c0fe4857911607f2423c88903f9054e43d8152810b215c0424011908e0042421c843002120fe41f8010907b20f400848399072004241ac8350021499e01d911a870b0fcc1c2438787e60e1a2bcc5d70af114ce2ec85328a6b176429a45398bb214e229bc5d90a6d13262ed84c888ef107423b4475883a11d227ec41f09f948de1fd9236a263177c89845f38bba17ca8ffc3f923fd483e3ff920ea273108489c52178842485a8ebc5e123ad48061fd9200a427109c909511f86e2447a8c6c6472319474633a91d0a31710948c551918de246428b8c42522e146062129180a2bb106c8ae512787f6449a878c5bf21e1226e314889aa21700e488542b387fe0aca26dc5e309b5436e21290da8b1b177c2c64495884a1252247c425091d1236212848c89ab178c26a44d38bc6134a26cc5e309b10d0e1fe8342868f0ff41a3434987fa0d22284c4270a110e861fd83a087370fec1cd439987f60e62288c4270a21142e213850a8aa317842a8454f8bc2153a2a6c5e10a990d061fe8340868b0ff41a2444d88461132248c4250921124e21284928a1f109c28745498bc215222a5c5e10a9510661fc8418a1db1ac487645958bbe16522c8c5df0b21163e2ef858e8b27177c2c950e5884a43922f6c5dd0bd917ae2ee85ea8be317742f8524f8846493a926c36f2499491e2b29246a417109c90551b18c4e46c289ac5e1226944f61fe913ca1ff00ec87f526582220b348d48138a4c73f3c7eb487792aa21dc09b471b8c4219a4308871a913b267444e52618b362fd249ac9571269234e4ce88d2a4bf1e9c5ff525d8ad6300a92dc1a103c149660bb817b08d9495e1e08b64a49349247eb52558546494e0478286a4a3473c4c84469809a0164234524f80b2191c22640e381c6)) (q (ReplayFast.packedGroup 6 0x12b41f489d309c613845f28c0317de08ac8b991c10be217b460488111062157c5ee8bfb17ea088c20488f511d64a6c5ff879109e2166c83c8579134a46440c8839d17a511c614b894914322a1c23888b50ca111c614b84710ca347b460444719806252450c8297117a2f941138a8705762f7440b8b650d2211c45f780dd0d624484237882d0ca244ac2b08bfa88e3300c2dc85f317fe157c23889ce950f0a5c601917318122a1c5b283c125e22f72543c297117a2f946038c0322e630242dc8bff0f221a2c40a871d17ea165c1f487bf136626d447588f7211615ac8cb907d17ba145420481ed0af1252645e8be5052e12b42718c07180608ac2b585f2917b0a5c2e18c02916b0aec3c7d25717b91e2e016804b004117be22c8186852f17bc14b878f18050a5e45e8297180e4aa46014297916a2f9454392f317ba088460492a311de22bc40b83c30b2e17bc25683e909ba1a2c6018bef259a08d43c587930f222f4c5ff81ad073e09c403c919301360a5c5b248b5950e4bcc5ee822118120f0c97f8c028bdf252445a85ef180522d64a484ad14322ecc5f288b518052ece2e08c02929328649798bdd150e0fa460483c3176625245f280a10b56031c79b494994322ecc6018949180e20b494b494997662a1c9798bdd04424a8c47a888511d612b42708bef1796026c93583c3044225240df92d903324b2492f8bd297972a1c93584ad09c22fbc5d98a8725e62f7411092a311ea23ac4a484bc9767300c54392f317ba088495188ef12f223d444288eb102e0f0c25692a117ca22d627192a9180d131e22284d4895b472c26391ed116a2f745b284ad098e089c1f48c09102e0f047998c0324522ffc3c88bb3180e0ae441692fd0be244ac2cb92cd0f7e2fd40f689b311d615842bc84f117f52ece60488b517ba2d941e083e925dd22d68e584c723da12b42638227181222d48bb810a961705640c448b5895a0aec60382b517662d944dc897b23121a3440a83f71616131c11383e913a6033410580d701b24a2495888b503c22f4c1388bcb07320b6c01c8020a453068c2dc81e6922f06b41ce48bda60a300a263cc032452208c25684c7020e15ac89544c796ca4b145f28a87014a48a425683e91e660efc1d98bdd17a608cc41291ff056a1e745d98c03232e17c42db8bff030612b41f4810b232603341058bef073e131c1388917117a4ac2982c82324414c0e30486130e3d4c063138242a58b12b491492c518054bf61488ff524f309041218015228148a65438c0924522f9460483e916ca0f2c3489076a45348a454383e916ca0f2c93c5229950e4bf42cb83e90442300c5ee85b5237a465c5ff922917e94bf62cb8a87095a300c2da8bff0f222d941e592ff17ba0ad415d8bb325fa301a97fd2a3102e23d447788eb110a25e495052fd8d1a205491d89b8a5f3111426c52d78f320a2295cc8210fad4ade2208462895b4b5c25691eda2e6300a489c271073d12b696b8b6507d2302497c8bdd0782300c11584ad0be220b49778c06895b302497c8bdd1432088c5b283c1102e47b404d92b701a62fbc95c8bb30fb6300c237840911ea244c96b85970b8612b45f251ed96ca302497c8bdd0782286496b83e91e66300c05191ed17c94be68e592d7045230245b28a1907d2300c8de8831232e17c42e18be501463ccc1da8bd3034205ec0f052d796ca28641f48a87013e4b5c60492f9180e20849798bdd077e3ccc0638c030b821f5c3ec87ff0f2e1b5c97dc6210e3d4be696b8c0916ca2864543809f043e4bcc5ee83bf103a4adc0fb92ed18064bde2cb85eea5eb17042f852d796ca2864543809f25ae2f74979cc0325e315ac8cb52ef8d1a41da930c22b0b864b428f6c22b07d2170c0f391ed03462f4c5ff83ab24c241d2976c409037e4bae44288f4a5af286410f92a311ea221443583c325ae03ec8be8bb301a616ac2d18bef17ca4a545ff5279a4d641d28b9c82324f122d63539173116a1b32974c19d033e0082964c19103324b22973c6e524054b9610d833b056547be0d091eea5c7189438f44c9885e1322970c7f50ffa1f5a355c86112ed131e23886ab098d4b7e375880ea5bb08a48f652db81a21a9c8d952d9832e0ea40df52a387864a8a96bc0d101f54b5601c8184a5a7065c3c98386a5a320b42f8510d8bc24432967c817259b10243df92cb92f223ba95ac14325694b262c98bfea58f15848c1529b83464a6a962c8230b8249ea961c21103094b0687a834690db21b407d52bf8f4e165295ec15906894aee30582e2a573034495bc409250e03ea2bdc88713690fa61f48c028337066c2bd52b5827a00824a4c46f08fa25245ff52b3840608440c352b1819a037414e86ab17dd4abe31e92aaa55b110c30b52ab809a0972942c211031145f68be81be87d30fa44169284a55320b491052a78d661b5a952c63d04b94a8e40b8408a34321ac44291a0a543165c2da8bff17ea06643c88579037a14743de52298aa607bc2b0836b17f62f2c27892710e5a48a44a251a1a34203da1f4c3e9180527460d1859287d30fa44e8929f8b8608ac3c6527783c64976105810a93a34a14418882307dd1e3e11a925d0bd9167e3c8857a87d3300c5f292851022301c1d18823106230245ee868b07d2286411184e3081223bc479897913021b343f392770f7d0fa65858c07250a) (ReplayFast.packedGroup 6 0x2e72a0dd40f1b46503440087f927fd5036a078da30bba177ca0d81dd281a172aa0dd41b0bba177ca0685c8a83720043fc91b10fa550662ef85e3282b025c33f8494a8231b9c172540fa81e5044a0a8e34a82f12bca025415825a026c10c8207041e1174a028d51095e3a7c0f18e790216146c07989eea82304b494e8215040e5042a09c7cf0b99504674b81870a56393c2298e34a81f06d474f81b10bba177c2e581b51d3e50362578e34a817006c0605409898639e2a03c5dd0bbe1722a02c5df0bc6123c24680150c12446aa01c62723914fce2f085df27e54ffe8d887d0a4a34944383529da53a202c3fc86d6a53b4a749ff85dd0bc2178c6648ca509ba39e2a00d3f71d154ffe2ee85e11a154ff642d883ca53b39e49fe82190bba178410385e31992342c270929d148d4ff673c93fd0bba17842f18cc91a16138452380bd19ce2b542ce8e9f096a38d29fec5dd0bc2177c68153fba5961ef29fcc5e10bbe4fd29fbc6e524154fd608f850aa7e7109c8c853f1862a090a9f7c079058d4fb63d381ad073d4b3640b879125994fae1ec9200a7d3209c3c353e782221b741798137235346a4167525d83fe49729a0c61d26814f961bd8288a7c7011c12851e3859e43e48f153e182724f7e43a885ca7bb184c144492d925a231a9edc8270efe4f6640286d6a7af45549e54c9989de165c64c53d587120a229e9c74b0aad4f4617d81b3226d4f3e3cd858c993316342b984a119314f3633f8492a79712a43638696a7930a8412e53c7895203cc05853c580fe128c05553c3802a0a1a9e0c18102e2086a9dfc5c90346174a9dec1a30b294d7e33886c726bd4e0e03f867127054eee317804308754ee617d9377036626448e79136a3c719cc14891e2a76f0ccc12f53b58f3a1f4a5f2c63117c94ece3178658a7631b1c32b53af912620e29c1c4a308f124be9c1892ea75b056c2a553ab8e2e1f4a9d4c095012e0e7a027c44d009e11b2882c07f0ce2128c882847898070c4c60153a78afa484a9d2c81b2747101c9c98756a7430c6438e539fa546211c476539d86321dd48e352ed84424bb2440c99b11014e6e08b86df09f94e6600682cea72f0eac5ae53958eea1c729c9c8f713454e464b18972a68f12cc9a348c9859e2324445538f917e23929c6c81b0eae268c9c5c8f708154e2640d840aa70f0f0c5c048778e0e21dc4c853858c12184c38c4c31876e30c29c1c879026d4e0641a886ea6ff005c00f80c4a6fb19cc34b537b803603129bcc017003e030a9bbc51d0db644fa9bac74d0e094c661ff83f9058926b633989ac9b5b20343fd8dad26314dce03291f9a3f2195a9b8c62922d54dbe887847891574c9c455885f26514db63728616a6d703ac061536992062222456c675115a47429b3c013048930861a98c20a6cb15f4284536380fa02aa9b0c3fb07fe0a2e33f809705154d7e24d8696a6bb19cc4464dada69e36b29adc67508f14d66009911aa6af4d4492889baa6a318741799350a6ab2104480535391fa20e29a8c6dd26814d3e1fe83ff23e54d3600d80c2a6974bac0de53498c5e10da9a3c57d22e14d1603f9156a68701fc0574c4387520f0c62153418e96148c382533f8c4a44e299ec3b716ed4c661ff83f926314cee109820503094ce63728718a66f00dc88d53358c4e0912999c7b3175d4c8e1fd83ff26454cc61428283265f182400a824496ff05145bf4dada38636b2996c37d17014c7636e8111263a0d5c995c13724a21c12994c07d015d4c9e1be867323c54c960ed90dca647022c14153218c5e10f6021843ca63f14ec901531d859a21dc463531b8dba1c1298cc6d7057d4c5e3729212a62b1e040bd877e91f700bc47d531387fa0ffc988c04d04b14c3e1f9879312b14c362828550a5bf1bbc96f530b905a49ea984c2350be54c1e1048594a55b448426c848725594bfe0ad8186a5fb024404384baa5f302f411381e6a5eb06b43d38590a5e7035c06c8020a5df067c0ce807300da008296cc23110464bd2391c723250f4a1c20552d3832e4b463c98384930708dc4c152c9846a44aa962c72d02a20cc2139c3cb04e64b4a958d0f500420b4c1a251678116459a950c5a30b3a33ea86cd2a120ba1d3c86c52a18e961d44830526f8ca649ba94bc7290ead4a260ce81e0a4d7049c091821aa4bf1a3c3458baea4af0dc40c2522983420f5c0f051ef94aa137c66d51ed87f6068410d51c181ca1ac497c51bf83420e7a8bec1a30906164a83ecd2114aa138466d50798d7a039c26c4bb382a22eca79bc30f233130261ed91ee83371e540cd4c0783424802601c6e70e3d2ffe0cc859d237d2fee1059255073d2fd610f886b110a45f246bc1510e5a07f446b832e97df00ac0604be58082094a5eec67d05112f4e3c887be91c323840de496182ca153a46cc15b0a9d22de46c8960870f09cc8db88b7070d2f2e0d081e497671cb41974b65890a06ac2c94a8788fa273a50cc815043e1a3404f91b292bb0544396895c93a7069c10d49cf8fe61fdc2c9894984164482471c57b037d238644288e2916f238445b48bd808218c48da48b5806603023c7c15b23391946105859288e320ec44743e9908622aa14bc29708e20fa460184ad84564b421f4c3e908e20a5c601822b22e617c460488310f1d0fa660383e914320a5c11384710f1a300a1f4c471052e))) (q (q (ReplayFast.packedGroup 6 0x313a6bac61b083e1b6c6f191ad0f6625cc8a989631aea14643834de39c0e378c7084dc99b9e3a4470a8de50dbe045c6e44dc39b8a371c6e18de38f6214643638cfe9b9b10d46e694051c71373621a8da7283238e42578ea31b9a20043fc85dd041e46c41238eaf0fa20c84187839f1c26378c1be87b5189d37b646582fe9bbf00e41204d8b89e232fa528c5e10bbe29425bfc117059d1936261883c89e719344464435886a13cc5bf8d8b238600e404088010ff2201c8d88e3d221609046f5878106421d343e993331bfd37261be91e29b4718c4020826704a129465208a5109e229226c7c32706421f4a6c5cd8b048e38e26c5c32710021fe42ee85df06421f4c669c1450b992dfe279808110021fe4103820f100e334c6a48e13007244648858eaf1bf21e0420c82f70e9a0a5c187839d16fd35f60ee85dd0bbe504a669c4f30526334c6a48e0299a70a4c2798cd31afa381c6c0c3210c5246626bec2931bfe13cc6a4c0391255334e251809b0102202c3fc85dd0d8e1b5c8e184bb1961332e8e184ba995f103418b83ee89eb3a443a68df489e7363c27a84f31b0d27c620682c68a5f00bc16383dd048113ce20e8081195e202c3fc85e10bbe178c6c9849d098614bc6d386d70c3619c4363938313b6334c6658909223a2114214883b12de222466086550d261b6427986f70e861eac90587191f5914be2ee85e3192113d66c780811b1614bc6c38da70bc617849278d7d08a634f40208267004a17fc6cb823900fe1074657861b0ce213d44b293b11b2513d641a84f5111914be6c58d8708a634f404d8081101608643fc82070bbe364c0858da70dae03cc3638a50886b27c421a8d9f1b1e14bc6c34caf8bc2178c318862f1afa493c6c548398efe1d2c67c452f9b5202043fc85dd100e14bc6cd877f0e96377a297c52f1b2e15cc6c9809b0432081c2ef85e3089e11746c58d3d0216503a297c42100fe10742f085df23223604905850b047a1844086801d08ba469469e8d8b1b2600942618043107223f49dd443593e2026c10c85dd040e178c6578e3527f2397c2978dc9089e117408584351ce2390c6a484c301e628e221ac9f1195e38d472f852f1b92368c28c8e7f01360864103844f08ba394c0858d55098603cc21a4da393e232bc72f85730a5e368c6e4d3f90ff2201c2ef877f1b9237b42b9851319e537b62ee8e911bbf147c67c4dc98bbe3a6c74185191b9114be65789f11c6a397c9fc8ded0bba177c2978e9b1d22144c6ef452f81021d2c74185190a5d37b69fc809b0102086410385df0bc605ec0bc844f021637b47488d551cfe394c2b9940e9bdb177c2f1874d1bea37cc6f685190ae6130c65e4e5f810239b473c8e750e9a1d2c6f7817b1cbd39e63fc8807262939d673693f91cb61464727c5dd19f138d665789f11c9e020470f8e3d1c6a1d340bd8dea9ccf17842f186310c5e398e6d8924f1c3138d671e93f91c4e14642b98da38ff2201c6d18e349c9f32bc4f880810ff2201c3bf8e1f1c7a38ac3a5851f1c6a15cc725d3f91c4d38d62ef8cf29bbf15cc6774dc98ae633ca69cc11d05c932be7318d3927f23a1c040880b0ff217842ef8ea3094639d436b86c7195e329c2788c9c9b4705ec3c04d758bc2178c318862f1b6a493c72549f1a36227c26a8c5dd0bbe167465644b9813612e269cc09b097914be2b9852e993315bc38e49f1a7ee026c10c8207041e177c6cf8d8f03c6365c2b98d3919322b242898d871b36117469e8d93021603cc4f84c999b1e367c9fb8d970ae6026c400809f1aa212f464c4d51a7ee365c10c85dd040e177c2898d871b36293c22e810a9a7315cc2ee85df174128de373811d06260b924adc99b12b528d618e824290af12cc8c5483d808e18cc21d47758db6494489b45ff8bc2177c285920b003a18448d245c9907a242c9c144358bc2177c2f18a3509e228da07ac6090511020671a8081086a03d4298c8010ff217742ef84b50b92172c0ef87d281eb202c3fc86d71cf203d4745929d0a6213c46e48e670432177410385e3197e33dc26184e11c9e28fc229810a8a6303d474580811d5a372473385dd0bbe178c29785151d2e113c7278e7909863342297c5df0bba33ba21ac0f51d1602047568eab1b92399c40087f90bbe3a7c3e885190ae61ec467a40f5a7f2368c6e48e670bc2177c285920b003a184430591a51c9e03d4a0480811d5a3aac6e48e6710021fe42f193831aea44e474f87d10a4a1ec466240f58bbe1784285801d241618448d28e4f0c16005c88d80811d5a4fe46d184212322377c17981110dba08f4755861f1b92399c338841d253a2434422890b12c622244db84351d3e12d46ba807f005220f2040d4010dea3724733841d253a34e440587f90bba17542f192811d2e11746a891b11b464864089802706961dd42278e790dae393c298852f0986010ca0d89111212215447e8063087603ac07a80ef0bfe41f400887590102266c42b541ba5023a5c73c8dc91cce113c72784c31d56126c3388475270615cc6ba933f1d3d4a0694e8215040e154c2958e4f08a64a02a07c0f3098628da4d6c291135937262f085df1b923a2c2f1940f092a007c285540f9b923a2c309920a9b93177c2f18dc91aea462c2588e34a81b177467d4dc9a8323724a078da31d560a44a068e9f283646c475687b10a32) (ReplayFast.packedGroup 6 0x6b40d2850ea89705941a353e393361d4a6acc63327c507b66ac8da2838706644718bd2838307040f681c2a7571ffc3fb93aaa893165c25f5447811250b2a22d16f0691510e18a9176a88332743468ca0a87f16ec3e8543d822246d2a1dc1ad074150e602c825ca86f1a343478b36912318c46d188910cad50d62039433a7261d6a238c63108e150c60d681a307d90e2e1c582e4a85f212c032540b8026502aa16c1cb018150ae44c890322b950a604481cb019107be4cb89a311a223dc19881ef080d509e1c78288a84b077c06354238e9a4352a10cb5f173a1bec5cd40b1803e0302056c72b0eb5000e05880030159507e0d0839ca83b12cc8c0541b92b61d6a157c2af0d7d2dde5bb83bd074a2e025bbcb7707622e2aa0bc08b01894e069c08138a8271bfc37e8baea81f04841715409873e46fc0d480c8a80300ac06253ff844e0782599cafb16661a445a953e58536368a9ebc6dd02220b3a9e8cb29079629829e5c1111bdd4f2657f8a5907862bb29e3c01b050d1dd628e87748e47088c39148ad883a22b2455c29311554c7617c931c91af176446b51638522458a8c8c73723214dd630e9374a763186c9d8537785f64dda9dcc61f27714d7e01293c6a627186c9e55273876a49ca908d313242145461799150a20f0bcc88349c387fe270a9aec02927a14cce30d935ea64f0a3c9935257845e495a938c59d24e126f62ce89bc84ef0a4413b4d518b4e35425f2c26717c94c3639b930ca5a70edc969517d8b7a45f2951c22125454b1e11892c6a53716f494d5315805e442295dc0dd2355447e412911ea1e3177c878529d87ce4a061f781a1074109de03e867304ed482e2be8492a34b00e40ee83210295464630a90f7004211242a751198232052a7d6c48101c213524b0c73f12c13cde31b8639101d3ab631e93c89d5716e42564ea783461642115c22b0bd93a8e104820103c53a7e33b84949d3716f42874e9780a6086a745c22701b2086a743c63104a13a0e96f82e49cf3178c06e821a9253253c4944e75a0da127c8324e678bb23432731c6b50c2d17c62da847d150e17c40ff82030b26397e3ff91208d9b1a3440a86cc9c6b1b9c38c4e15812a16142494e1181160a226fdc7f70ffe1f426fcc81f0efd274e2ef89d29bef08a420c4df5a1e606126edc5170a46376c71e4df38c52485a6f7c6dd0599379e18382e29bc70dac0c44ddba7ee389a6ecc56f0e3d373e6b384f49b9b0ba41214dc98c4e0c8c1214dbb8c4e36ea298d33f0a6128d63138a349acf189c6e38a351acd371e3138d9e9b871f4c2e64dbb863a09226dac5e10bc6398a6d4c32311f5369e8e781329b3f00bc1224d9b8a3a1c126cbc8bf047a2234167866b27c935fe18e88fa9af70ccc171801d276d35e617493009ae30ba41234d6b803a097a6b3c12d2431356e8e18e669a3f04b468f4d59a1f6212a69ec08b050d30b62ef85e3011a125227acc2d14a213d2238c4710cad13d668f8d87185a14c427a4d1f89ea30b40ed85dd0bbe172c61684f52216202c3fc86d7096a02042ee88071c7237ac71186c723621e0471e874d1a4130b621a8d59221630b268ec51519d530b66ad8d7901021fe440391b10f0230b43638d66985b46c46bd80810e9a202c3fc86d727f235ac2f085df1a3a34442788cfc925708ec30d935c89eb20043fc8d3d27fe34f421a84f5221624ac6b88d790f6246c46bd492b80721fe41039119125610646168c819d5e3a9c3db8e14985b32043d887b51af230b47094c819ae23a8c3d98e11185b0c840ec83ee92570c848e544f59a7a00e421a80810ff2201c88c910b0f0213d46b88ea31d4e37dc3a68baf125645ac30491cb224a0c846e3828f1c2124ae6fb8215100e0d1c6da8c2d065a376c08e830f25763cda27ac039125613d25a5c2e3074113d63fc8807007244648858781010217745a593f91a3e320427a8d24990302042ee8573190235fc70a4c818102202c3fc8d971d5e39b4a0c8dcf0dae320473f4d978e9a14646804d1f9bce37d468f85731bdd347e6fc808110161fe4a0c8dbb0dae37cc640c28f0d8e2eb25a5c20722161fe420c80392232177c68f8c8127f213d45a58dfb0a3233d25a5c5df06be2d2a6bec11d061e0b9430582489a7b367c6d38d3d1b521ec440087f90fa235f26c9c315048135fe3a68d249afb369c040880b0ff2177436b8d930d8e348a69ec4351ab2294601a9334946f00e41224435886a28dc6e18a371afa366c21a94191afe37346cf8a511b5226b46c3897508ba217c6c989551a7929460408dcd146e35f46cd809b101608643fc820727ee365c6c3845d0dae364c69e810b0d8e03cc5284d7d946e373421a808110021fe440385531afa36a43bf874b1b86367c3e887b10a3e34026bec435146e35f46e1d4171b0d35f651b8d7d27ee365a6beca371b3e144c6e68a370102202c3fc85dd0dae364c3638cf69aeb168c6774a378102373421a8d751b8650646e493f91002083c71386db0dbe38f46ea8d7d073e28da6e4d3f90c3650646df8e671c4e08ec1488673083e4f5c7114dc39aea020430d941927f246c46df8e271cce38bc71e823b052219cc20f84ab0f621b6c8a94d75a3624fe4a0c8081101620043fc85dd041e505ca0287d1092e1b5c12382e906420c3c1cf8dc91b8608ec14886731aea38246ec87b306fa)) (q (ReplayFast.packedGroup 6 0x54a60a1813d07fe038c10d819f2569549e8f582b2aa4b170c115552384461022a90c159030928a61118a28aa3f1b94284539796b64e5c5b35433a866102a0e1c21f0796027c0e1551d87ba0dc46fb551b8ffe1fcc36b54458cba198c065416582ca258489a930d28895466330865b0195545e118856d027720a489541358276001409a4c8786ee0dc438f4a5f8756297a58bca6116520edc58b4ae187562b82627cc4f190d53de116814525de07829bbc61f26ed4ee601493b8855f19e415754c18f3a53daa3bc8192981245e3d38916a8971ce4a3b541f8f42507a4e8c79b13a150e639f944aa61b191ca1c52e582be4c328bec7a322f9301e1ed8c06919308f44644c2b87fe4b9260bcb3d185631c2605c6bd0d620afa587cb0f182e302c62e4c1786a60d7c60b4c0b86ae302aa88c66b051145fe8bf88f991f25442a8ad04d208612a4792551385223fbaa7ac49b20812d565b6824d16a92e0e259927c94e32e0ca7a8a70aa233d3424e909ea8f751ec89a550f82da086a6c7c0791b1d53be2208960a7570134a2e45a18b4233ba91bc0950b1206ba7f1c51d1e89363e9d594ef29ba363c91c4ed390c225dc2fa4b1186aa2c4258dc199032e2c6a607cc0f18570d4c1af8c2a930f261ca764ec3868e0b9a320c2d1246d0abe32082ae9d773b4c1328ec29d633aec1328eb09dff2bb457e835515d12c3e59a8b2106aa2c3a765cfe31dfe09947654fe384d2098c7f154e98c4618da47cc8f909523d028eec95523ba09da619d4e918655436183831f23a64faa4c3c98729cd53fe5928a67077e2be2607cc8506ae303aa55cb2516260d545a7535ba9c22afa8dac08326b52dee5c28a7307522dea023c047236952268799238a7574eac080810723861ffc402880d10164734233842329fe1ffc402880d1016473423386af0d621fdca4487d30fa20f64a55550b86be0d5c5b453aba75645aaa2ec64104b94eae9d584291be54eae3fb87ff0e2e1f44a2e82bf0d7a181c083810127560f64a44916d08ce52aea5594b6aa13413c28e9044a9572034405801b003a015ca55821b0b7606ba76bc6db0dba3b5aa83cebf1de61474775550586be50d2a81c31f030d53fe38b94feaa031ffc3fb87d3275653fe3879232a9fb0d7c51454fb86ea1e0aa65d0f303191bc637894ca9b1f1ffc3fb8d8e986730cc5514fd9808601047ec52eb8ffe1fdc3e993ab0e1e398a619cc3307662e1a946c1bd25d64a32a7cc565230553de1ec839ea01b3d4c83b828d201953d61d483bf16f128a640d8a29081553ce1d98c2ea9e349ac28554ef862a0c74a5054ed903a102aa75c9810d9153a6a708a97074e29d2a73c81d0d9153963898780a9c720743648987251953861df83a916f9537e4b18850a92348dca489200a9bb0804108810a8a671ca429954dba0da12648324c4f989e0eac1e18a96989f313c1d48adea9b31e440cc85a30af1535ea6b83ab07862a6aa6bcae30752314aa6ac561225528a69c98758941328a41e48a08a9a7011c1295225a44a185aa68c2cb188d533e45d88d4a99b137c66c5297a7264a5a3c7c5650f1d532e094850ea99316dc3e854c7828a481aa56c2d1295a0e724fac9f5077a0f0c4f449f593ea0eec50d405b888a016a9a6c01326992dfe36e8b7ea8d71ffc402946aa89f0884a1a438b901a202c402834904360e2c406880b0242513a203c81b080d321e5518c33076e321aa62c63f0899530e06e84d4a983206c6415435903650d280bc0d900b5404602a94b29913007c1724c3585de405a552cc89154a0edc61a4f83a07a3e0c1799010a97f320c63384dd18b5526611083bb29324bac0dd54b3901a1ffc40587f7296552f633b8490a94f0224043821aa28f203440594a724a6451aa5dc679050d52e61658bb2a96f119c2368565089952d6049821a91b3159446c54b3a4120982a4bd0f3292e0082a58c309074152be0e280c8a95b08241a254ab8026006c064547b82ca51ec1a454a98b8a4c2aa53c6790509529649a88f4a1ab1c7486a54a3806a44b2a50c7ff0fee1f4aa0fc3d705b2507aa4fc3bb17fd013e0278462a93b15b4984549b874a2baaa4cc2210776101aa4bc13f030951de1b3947692af08841e1895727265202a4ac19107411afe30886130d7d524e100854ca71f4e3c1e6491785b2245a0b0c3450686058412e549183520a1aa46c7ff100a0b74a4683488af716a42bd548f9d3e12eaa46c2090741522e0d083d705a20e72a44c7ff0fee0f8c3e95487a61e1e4c1db948593521ef2969c5d924e21e444a1c94312bd18de31b866891c34b4c1db819711c1398e35c8e62a9070b641ce548190261be43ab4a6f879229baa3fc1ad07d551f621384230a9151ee21386f10c2d51e60e680c8815b0d54056547785aa4af23efc7f7100a1c341b487828ebb0b2437947598eba1f7c3ac54758346078aa39c6f90f7951c6074821aa8df47f42ca546d99721bf45f3546b8b2a08242a8457b8f7a15ec0de54698dfe0a5aa33c3c314e9519631486272195518e2e387d693a316fc4e854618abe17caa2fc2d1227951761ef93aaa8b7054429a545986da1e02a15c3d507be0b926acd42b1ab122de1fa872d116e4b12a2bc2d127d549fe1d9927ea8ab164c2c681a723f9514e90991d6a8a3493c2334b6f8e562dbaa27c125043537d63068df4a89b) (q (ReplayFast.packedGroup 6 0x38022fec497094a12a488d80371add157623d86c72b56157470b95831c7d157623d86c72b562cbc30e85db083618bc9a4890111fe20dc47e8963108224744b284e509d6195424b84a901d615746f98e251c3a357c04695ac8abb18743248df31c3a357c2be93470de2564c3358dd30dee08f44474249965e11ec36385db0bb2092438285fd0aba12942d68e810e96147c27295c50aad1c162ec8e291c4a1d2c28a958d0aad17f6124847b0d8e183459785db2b5617f47408e5d095e499c6cc851d09ee249c492891b131213942759377095203ac7058d6d03be00dc04680c28bfb11ec36395ab0c1a2cbc2fe85230a2a365472c84af24cd17f6597874b08f61b1c30e93d3127e24ec4b5898b0caa17f46b887048abb3a4c74285152b850926597847b0d8e328c2ed824909ca247c49f855c849311ec3638ca32b562cbc3a5861d0c1a1294254958f1c3a38b46af857d268e184c9d39213127e24ec6c2896b1316148c32a93510bfa374c01a937504920c0c6f44ca3a38638a24a7c5d70bb212cc2be8ca288f711ec71b493d806a030223dc93d1d3256d424b85db0bae176422e8d53129e35dc2588e69089e39449a488ff121611d423d866b1b9644946dc8d3d04ce0a6c6ac494f927a3a6422e8d532b6a125c2ed80f309ce246441b9349089e394249ed5b5092e2cbc2ed893d0a3e3a8425a84af1aee39a423b890911fa246c9a484e72b9a394249ed5b5092e2cbc2ed85d727a624e449e8837223a24744a7934909ce394407595cd1aee00dc25884b51cd23a8423d85af1b9606c489655cd81e6114c6a955cb8bfa4d02ae4ce6309a6136404680e50041571e018911aab8b247449e55c39d263a149e9958dab1a13daae0d299148d56fe6a585231a7556f66ce85231d2556ee28f85251b3156e648e88feab6f129c6bb55b59be638daad9c8fd269111ee2ed85d7010619d423d55b18bb6175c2ec8d03088233429bac2f926e95616ac595852b2156be25285ac8c1b18a430655ab8bb6126cac584e512362422ad2c5db0bb2332473386b12b47209c36b455d8e9617642ae53d38bb24f4aacbc6c1058d183630695a2a6d736140198b828c1b2cbcacb95a51c6e12a46af8609093638749a38e25092e0234a0e91710b0a183449289891252249c48d85db0d8e13ac01a936aab4b565c59785db1c6e5694ad5891909ca1b1cad155ad925213dc061851d2b3d56ae304911d124a562c70e808d268e507425984931c4a161430655a59c6e565c597860b0bb6357cad284bb0c4638cc36384e5123e24fc9d38e291c66176c71b86c709ca246441b93491c2e248c43090fb0c12115c6a089551b7a025c143829b0542368c6d755a981e6115c6a055a58c4638dc59785db2b4a139c48c911d2b16387448f893f1246218449288372b2e182c30485d70bb238cc9a48e17274e38a422b8d4112aa00946de80972416389436d84f709fe1474006810d1b0a02ac8d282931bf9569e2f286d6a74f17643a585570a4614546c293a71c49569671b8b2f0bb617640798d410c4638cc36384e51232247c41b893f2692385c22b8e290e961572acbd5972b47188c71955a1894a176c2ec80f31a82118422c8e291c2e147c21b9591129e23faacfc0331b09565e7168b2f2b2e56762528e36ab2f38b430595971c6d566e04680330189566604680c4ab2f176c36385ad09ca389448c891f106e25449a495911c2e149428f8d85263e38a293ac92509ed34d601985d50186023404380891a6a49d2acac55f232d11de2ed85d708ed564e2ed85d70bb232f46728cef0882157c23155918bae564227bc5d70bb21b6c27b492983b6077c6c293771bf9183636d8d330c1a175c2ec84ff09ee043408985151b0a38a401981db0042030c0ab81751cf116b62eb85d90db614642d6892909ed16b62eb87b10a3216b2ac8c7b10b59563e24b8df289f3176428b855909f2563649289389c77021c0469120965f470c71d4b2b8bb617645958441165d562e2ed85d70ce211d29a4c5db0bb24d2223bc07f08ed56260da85ae89f3175c2ec811309f1561e23b9585a23a2532ac1c4af1be548962108429244956060218438aaff1b7c166557d80da47daabdc451095e530aabcc56700d555de3d9861f0d2955d62708beaaae71c2c3888e62aae30ff439a880ea79b025c9e6556f846217b2ab6c3e30fb155ae330865b0c2d437e86f8260aad31cec2a74bdd87222f72ab3d2df05c151a637c9468aacb1bb4374880e97c332845f086fb193d558e18a912eaac318f412f555f8dc61b8440752978446206c94b840aaabb087c1e5809f037d556e3138720aab31b7408b8def125a13eaaabc7910b361ee2aaac22307821022aa9c6670dad05260a0814901c5554668783ab188d49a606a9268aa9f09344c7440390fe23bc201554d8e621cbc30b554b90560dcca9f40fd844603f2aa4c36f22b1551e399954588824674aa1c21109b14fa633393e8920f4f144839382aa831dcc3bc87d281fb4a1c07e552781ce1af4a9387daaa7f0f746fb40cb8cbe1994065553d903e1f42a9dc44120f154e63f586ceaa6f4c5408555358d62208436b931501ba1ac44108227021602e488486d69bf31c2c6fc406b8e66153a034c3c325d90006035800100d154ce1919402aa630f5c8df552f905215a42f5552d8c86203aa95d1d303c5) (ReplayFast.packedGroup 6 0x134c26c8487042255a430b4e598412084472f85949c2f4c1c2a64daf841613342ca424988f6176c2eb85d91b5e09246818cd12b62253e2a585490422201426c4929844e464a124c5d70bb2092449485d90bae40441248d09224a2cba124d0111b5e11ec597894f1cb2385c2208248a2b708c42f94e1782761ccca49494fa02211ec6d78b2f129e15342a482010276110470b494f88f6176c2eb87f5100a44ac101894f224232f24a7c47b1b5e1fd489582010a96108c2f591f50e761ccc39b90110c1a2cbc70b894f0ba1404623d8e689b5f175c2ec8daf2022456c9828d08a2b736bc2ec85d720222cbc91088291a0e449637c8ce4a02311ec6d78b2f1cb2110480895171c2d404623d8daf1cd3208c90d4e59846204ec89587f50fee208c2a795431c2d394622186b909b138fe1e180a125d9385e2ed85d7049232f26d7c5d719de175c2ed8cd12b6241e45e2847b0bb2340c4b08c290c1a2cbc70b8cad1c7e345c2718a4f2986037426c88050cee153c2499011002a446c5a4824d1b5d38fead885db0bae33442ec8d030d6246ac2699547042202442498d19233a19ec37c86fd0fea346c5fe92270fa60f8c2e54e178bae176c66895b120f22f142ec8d0312c230a42138fad1c02084487b816309b210aca598465005a2d24705c24d1f9d3806ab4919d100a1cdc269894f88fe185a23dc5db0bae176423d856b129e340c66887db1c0214ec26994c30d620b02700c47b0ad6176c2eb894f19a2176468195b11b73134c26a880513bb08442a8494f88f6046c6dc89dd129e37ee26984d50ffe35be105859493bb36e423d8dfb09a611ec6dc8dfb084e15ac30686b113ba35bc6f4c5d91bd2342a6fdc11b129d37a62ec94c30ca2374e52385bb09c632924eecdb913ba15ac3068b2f0bb2374c68786f90ade399a6e9c4271add372e2dd84b69293389428e8d848ca3134c26a87ff0ca116362c6858f0ffe25226dec1ad257d36e62ed856b0bb235de2b28cc89ac7175c67749dd8c1a11ec2b58d630bb6175c65f8cef13ba11044b6946b1adf14047314d638ad635662ec8ce68def176c2ec86f69aa728ec2718ce89a6b32a465586f9192d09262ed85d7049125b626991210a76112c105879f0b292406a3584d28f3f1e7c3d186168ad31ac4890447b9a6a158423d44ff8d163a8223dc11b08f638cc23d811b0c1a240427f811b08f63a742b4860d165e129c64d911b0a4a00ec6d0447b88b611ec69a856909fe10943068b2f1c5a354c6af896d1c4a56bc71b496d8bb632442eb8cad0a76140c2808c9b2b9225b4acf4d53965e183421284ff0ad234d423d85db1922175c65684871c5a38dc3d885ad196a38946fd853b0a02136430b80dd0c565684516447b9aa6129423d4d5388b613fc7164d358ad213fc2ec856b194a34d422d8d41ab3a38b269ac11b0c1a3a742538e331203436c6b945698bb617642b2856908fa13fc69a8ccd19922cbc4808ccf0df232ea69ac5d90bb6545c664496d8a4a38b2480c82322b515a62b485610bae33bc2eb8b2f1202346437e8bfd0df2346c27f85530236447c63f85d70fda07cc3ec83a32a0a2d22480c5670ad317642eb8b2f0ad2341c67285d70bb2340c37c92d91a1115a62eb85d90ad2340a27fcb2f0bae17642b284ff1202340c2e08ce51a121be4494d5171a0d24062ed85d90b6a11f466446f79976333437c8cce89ff2cbc306811b125215f437b845b1c4a2cbc08d89290afa253c30686f708c2116c2eb85d90db6385c4b689051202215442084f709fe1474002800b1a82361403180eb01e6566c6af496d8bb6176421c80431a811bde37b845d1c651bde744894f1c9a176c2ec84671a9e1bdc02184f726aa10e24a7c44f08aa38ca494c5650bae17642b58d029243293437c8a4a9237201426585508e0b150c266821a8def499c22d8e890a3a36822aecd5f095238da275c6390e6e185a272cc950df2324a23dc45b1c6d092666a86f919ad046e59785d50c9211ec36382490aba1bdc3828d330236125c24d84a91c3a357c04684e91c4a13942758541123619ec33b880f0bca11042ed85d519b2158c4ce8cbf23de1be466e491b8a86023469985d5283a45c426685850436075401a80c289d7387404684e91c4a13aca0e91710996176448d8ce71a16569436b86f91042343a48dc5d90bce17942dc8d350dae361428e8ce889d7176c2ec860f0cee13ac243844d199216e49a644eb8bae176468195a71a0913a629d857d2416184c28444e58d8e13940ed89291b0a262428e927489cb03ac2ed84e5124e246c27544e589ee14749b5411b8e0a1bdc2ae8249165e11ec2eb85d90236357c2748e1d09ca246449289211c4a1b6c27b84ff0a3a043408b8d85264a0c3c6e949218a76253a272c6c70bb61392274c6c72b55046e382855d049211ec36385db02363874ac58909123656a4274411b8e0a1574124847b0d8e176c2728923124221844b684571a8225546de867f012e354c318811b1b5d354e9d882671b5e247e150930c8def1bdc382c55d089e092237bce2d165e11ec25286c70c1a176c272891f12a256442928a371b09157623d86c70bb6157437b8e2d1c2e12949a495b909c91bde23d86c72b561574597860d0bb6175c2fe84e51232247c41b89512692392471f87b12b22149486d85b11b12358c0dc82470642))))) (q (q (q (ReplayFast.packedGroup 6 0x138c3458a3b01ba136475484511c6d10863a1836d049211ec59785d90fee17ac96485b50b6e34d437b86b11aa60e1e3a186f91242138c689436d849211ec08d860d165e1fa40fc85d90872108421b8e330a921f6c23a842708ee11042218bc30f3e127489087f70d62398c685850706da343437c86fd1a1e2fe46c7850109c632942dd92930faa311c1d18387173d0db622085d90fee20142a487db17861e0c5a3930d0bde3f3c1268c2706da302a2f7c5d90d622f0c5a385ef17f21f7c1b98317184e31ec48b824d2a8255446d545ef8bb20ba437f8d0f13a2437494c8377058912762ec843908ee11042218475084e10dc3068b2f0baa085c268849d24061ba42f78bf90dfa1bfc73391a71a1d17be24e843901c211dc23a8427088a047c0a38020893b11ec108820308ee046c21085ef1c6511de23a842708722cbc23d8249084210dc2a487db023638cc30685d50bb2119432884d309aa1604402880d0d62080c10880e1233a37a45e18d0f1cc61be437f85071cce2fe43c587df168e220c7058c2688eb2cbc23d8249084210dc2a484391bf62cbc23d8249084210dc2a484390b1a165c4a4812d023638cc30685d908461104222844308b21e7c6d78595277a44840d581a715aa1ac401084751a1600cc687925d1ba510de21c85d908ee10da23ac5d903e636f48908c47100a398c3ae88e0886f10dc21c847b0bb2241a21bc439049211ec30685d9084e127421c85d908ed108621c824908f618342ec8475086e11dc21085d9093b127467344378bb211ec21c811b08ea2cbc21b88ff08a2241e4a78ce691ff176423584778882339a21bc5db0bb2114c22f90791c9a3a2427b892711fa10dc8ae862b255636da23ac47b02362cbc23a847708be4c1a23acb2f0c1a11ec124843909d611d4210811b11fe241c22884d329861354402850104220384072919d08721ac421082490c1a17647318d0b0a0e0084271842b1949241e74a85231b4123fe27584210076047c88d88ff0ca21114010879f16c923fe08f803b0bb216ec2de814b0a8e47f468786e90df2399c1ba87850f0611443fb84d28a8f11043c7880509a514062ec8a47088212762808e5e88ef2cbc306847b049210e4275811b0bb212742c6913924ce11dc47f85151d12151c6a348ff887211ec08d85d91d2a352c2a3c4512af603cc4a78a4689d711f488d803b2b7656f42be849d893a148c28e8e80893b366428a8d9488ef35a428a8d6c88eb108421c824908f618342ec861108861ae472f84d309b211f406e8ca52236291c01884e308d619746854439a57e151c48384510bb6183408d847b0492176466489d909d647d465f8b2f0bae1e7c9a685010c2e19ac23b8e451a963974021843911fe242c23a849b1d3111de2ed860d04922cbc23d854709d632fc483851f08ee56fc6a78d4c88ef176c306811b08f609242ec8cc913b2151c8fa8cbf165e148c28f879f269a140430b866b120e11442eb84771cc23924ade8043087200ec47f911b1216125c23a44778bb618342ec8249165e11ec2a391f509d6241c22891391a9e355c6c48d8d093a11dc021910f0871353e2ed92670b76449466e49078bb6183408d847b049213ac2a391f5197e2cbc74a8d4f1cca147c2918e9d1b4244e49338d730b763aa4079802519ba56ac3468906a69b1654104854b08a24c1e74a85151d1147d62ed91f5197d49d60d38020a3eb151c27585db13b21764664824908f6046c3068b2f24ea3a5423585150892111c8fa8e88a4eb18342a385db13b21764664824908f62cbc93a8501257e185c8fa848326b14afe2ec85db248e332293ac54708a2176c2ec8cc908f64eb28fac5030a0215f430b848b004200ecadd95bc8a8f176c124847b165e32fc2a385499c52147c28a8e2d0afa38922a3c5db165e11ec2758cbf0a92151c66e86f90dfe336c5f5901186ea062a2a3c47b0a92176c306824909d611b4232863b0bb233244ec90110a02185c2a285470baa372c6488187040a08b493a45498bb6276423d84eb08ca11b431d860d0bb2332412490110a02185c2a285470a062cbc3cf85d50a9200540d58593224a33744e88dcb157e052c648911f18ce47d49468367164e0c5c91693eb29c234c2946c5db0baa06348fb820524eb28e44ce84e319b147d640f94faa24b165c09685db197e176466481f903e61be437f8cdb17d6199c66c814506ea2afc8c28c6707864a322a4c5db13b211ec27584650bb2332412490110a062cbc2248cbf0042449466e86ff0a9144962ec85db19920924808850313b211ec275846508920084019846d0c76183428086171b9645fc64850118bb62cbc306847b049213ac23684650c7617646648449197e27643cf89490b2a08240d581a70a9a00843998cdb0dfa15260a38bea89d72cbc306811b08f6092489285db13b2176466485d5197e38cc22c901123ea152c2a4894904120804109815f09d61654245878aa3eb01dc2ed8cbf0bb233240ad91f4a023176c4ec879b0f3e337432f9010a3eb2cbc306811b08f6092489284630bb2176c66489d90a9e01ac3fa87fd100a13ac66d86f919ba372c64891f50afa16fc03c88f9225a1a028fac5db165e336c37c87d119b9372e2418dcaa24b176c2ec8cc908a6117c0188e95197e446c28f8e9d0b7633740ad957920231be466d4e5f9cc6) (ReplayFast.packedGroup 6 0x311c87683b71a1647644d789a92896234c8c48c2713822d1a275c11b04e607ac3a187190dca1b8c2eb85d908ea340c2ea84970ba64ef427590db223600c44948a4709c6342c35886d72abe114410b84d889d7176423a82731a1e07ac3a18d3309d61ac468583af8d1638da139c5d70bb211d4681811b0baa1e6c13989210b7e16ec65283af06da238489084d3042e03746d7955f23fa005c9bc911b22fd23862ec85d71a0616ec652836d0b7e2b5408d82730f36278c73192eb0dca2fe42ca8131034e249c99290ff22fd0ebe08d86270bae176423a8d03023607ac3a18273124216142dd8ca50b7e2b543cd88e1124e43fc601839d188e25245fc83af1bf925262eb85d91a06121c3cd89e302361c3c97589490c2d23862eb85d908ea340c243811b04e624842dd8ca50b7e2b543cd89e302622fe438792eb0c2e252486d88e11a16197436b49498bae176468185d51a66140479b86430dae136468580dd09c6291a493c11b1b4a12a46ab933f1b0924862eb85d91a061e6c3eb42738bae1764681879b02361f3c139847d194a350423dc62521b60ec62fe95b71d4109cea2a86e50b1907ae23a811b0dea1fa42eb85d503f207cc3f185d92442340c4f18e6707622b541398bf9026211ec1d1857b1a1e1e6cab9870b0e221f3c490945525ce121c69481ea92431e6cab9870b0e221f3c8989455041a121c0f5c1eb101d23fe0fc87e3069605f4a4c80f31a7511ee91085d908ea0ec456a827317f204c473385d71a06046c2ea847b1a62360c9738921249a23fc08e822d02e643745238d3f01e63572490c5d70bb2340c61390eb1ba20b2c6238917835a241e3d3839c91ff1cd492681590dce34e40d68dbd22c2133c10d47df86ee1f5223dc3c90776343c63d870b0e22321c3ea4273a442176423a83b115aa399c08d871306ea343c2d4827308f60f0c63d87d5845e106223dc4752442399c2ec83b115aa046c3898d0f0b5209cc4f1870d0e2a398c1ba85d71a061bd43f487e30f7a383c4da85d311ee11f4890820301ba1064523952318f509ce2ec811b0e26343c37a87e903f21f8c1d187bd136626a44da888511be23dc9518c7b07a22e7c623955d04e6291c15a8bc28763488423a85d91cce278c2eb8d0302361bd43f481f30fc608943ef8d0f07621c54386954b1cc631ec23d84d189a21d764da88f708110ec691084750bb2046c2eb8d031cce08943ef8d0f03462fe43ae83b10faa1c821d8c5d90dce1b8c926839d184e311c1d882cb1ba11d7623a92210bb2046c2eb8d031cce08943ef8d0f0faa1c8437185d9244211d4733811b0baa175c68189e3044a1f7c687875d0faa1c84373924d184e2fe494d93bd1d4e329424381df03d6238468586b12abe4584a688d2c91c3176427195c08ebb08942eb85d91a06068c733811b0baa1b9428691fd0e42493409186090c425694685875d0f4e0e848f680e724a51f7e0d187110e2643c42df92e72392078a3eac11b0bb2189431095a51a1638dc2ec868d173d1d762ec8c4717f2309c17082cb1bba1b1c6f044d193c61ef42d28ca508fa4a6c26984430f3d11ee2ec8d0f07822e7a23ac47b0406084423a84d129aa1d72306c6b12abe183438c475d8bae346439985632339134623a847b0422080c08d86f50fda175c0f987e30e8613444f284410dfe1f542a9919d1c02253c370875d262e1c6438f86490312447c1a586f718fd1f562eb847b08ea134422080e7178a085c101820b0baa1594923896121be30a46d9824d16911d7623195c708d51bfe31286210aca118a306c6210dad134623d820329a911d623d84d10a9e183429e85ef09a6121c39d811b08ea189431084628def102c9c987548a93109408d85491cbd1ba608d8e93094e38a46b6862521b51836268847b0a9e17bc2b2894e8bdf1ff42a28dae8a9f085c10885d5101e11042a8858709a51346402847b042213442b2854e88f7159423d45498c4a3502283c489084a43dc0108503123514062ea959d1a66203c2c18e2c89d7046c2ea955f0c4e1c6224ec6210e31112e35c844b09b111ee08d847b100a1274272c6e523ad1276402947d0236189c7314477aabe1b9423b447b8882136223bc6e10426153223ac42526d910e671b86c71c650e1e313811a86db046c312824988ee38da08dc36d08f6486c1b6847b2ade11ec124836d070e208c416919702361fbc2ed81f30b6a16e423a8c61198a330455c8c8d0d1610e223ac24906da16d41c38823105a20a459785db09ca127423a868b0d1e2e5a23ac5db165e0db44148823070e20b424e847b232e046c23a8c6b19c62cec3f781f306be261a23ac5db165e0db44148823070e09242da84e5105a12742dc847b232e046c23a449d99c21be466f44778936387223ac7ef0bb607cc37c868b18d22b0c21cc3c329c50e1e1c3847b086f1fdc3fa9544884318442258e5e870f0db4124847b165e176c2ec838708421fdc414882d1046333468a8d110be232a4271868b149608d426b85ed0afa3a3468e8e98884311ec90d836c870f0db4124847b0c1a2cbc2ed85d9084210dc37c83870bd644ac2db8203199e10e48904387965e10dc37c842106da092423d860d0bb617644168823199e17c4655838709ae10e62758548886f176c2ec8cbb04920db42f8842108f6046c2ec8c97243620b44118ce919da)) (q (ReplayFast.packedGroup 6 0x12ec56a8d0f0136241c685882f00d231ea03ac421081209cc03787f70fe6046c3f685d90aa61db403a8a8708fa4a6c3e4871d09a64484225871904060844070853b263e339c56a8d0d1a1e47f422b80171bea495c1a5895718f501d6210807500de1fd42ec878f194901d608d806f0eda108420482730baa17640f588210e3218941b68d410afa161403a84279a1e38dc3488b9e83d7046c037876d0842102413985d50bb2109c3e493bf0e3218941b6857d00ea342c1d78d0e80eb1fdc3fa807503d5109e6a0806f0812273c23d811a884315ac20485f100de20c4411882904e6046c37a87e903e61f8c2ec84eb0842109c62c8cab2ade165c2dc8719155e189431084758786101c231835f1655109e27584090be201bc4188823105a20a4139811b0bb21c64312862106da35042dc84270872344a213c11b1a8215f437a87e903f207cc3f185d9084e38dc3458ad718fa389471483c30a2e15ea213cd410afa1764674846d00f211da210c4eb081217c40378823105a20a43fb811b0bb2344468a8ca909c61a2c525823509ae17b42be842519d5102603784211062133c20482730bae176423a834b084d108603785d70bb2108468144cf88121d0c139806f02361bd43f685d703e61f8c2ec84cf1a06110421b85530eae1bfc4d1871911ee102c4128c7e899f10242ec806f105a175c2808d05106231e4268811b099e18847548653168914062b084eb886e01ba268c11b0dea1fb40f987e30d8e1bda267c06f104610243a182730e32046a213c7f50ac2056c118945303111026037840908431fd43c744098bae176468188291a0d09ce037811b0dea1b9c13984091052208c41884210aa615843fa87ed0bae07cc3f185d91a1231e46838427274617642eb84cf18f1108603784091062208c414827302361b9c3fa86f50fd2175c0f987e30bb210846848c791a0e55bc2cb8427080e133e1a58355257a3092213c5d70bb20e8c1e183ab15a6438462244078f7a4b2c203442180de046c37287f523ad102613985d700de1fd43fb811b0dca1764681844103d509ce08d86e500de1fdc3f987f50bb2112c23e84090b223a9c10482730842109c2a686e919ce2b542d38e850a2e367487f8e2c884f108403787f30fee046c37284090b22082c26c844f1a811086139806f0fe61fdc08d86e5089611f42048591041613642ec8441194909ce03787f30fee046c372844b08fa1024753859103fe082c26c8829104620c42f6871d0aa6113c6a085610fda176464b8cab19522abc62c82732896304a204c06f02361f243f987f70dca112c23e84890c2a1fa40f987e30bb210842048ca50ba6134426c84cf1a16109c271876d0e3a291c4198227253201e422283710172525a267cd0f19ce182c3fb86f5099d102603785e50811134606e842100de046c3e487f30fee1b94225847d0c161bd43f481f30fc617646738d0f194a174c52384e31a16133e413882f0e3a31eca0f955109a1112e2698daf2241109e2ec8d0b1a1e339c3728ca50d161092204c42100de046c3e485970dca1fdc0fc87e30bb220b441885f10b72109c26c80dd0896102463e8ca715ae38fc524440982361bd43f481f30fc6176423b8aaf18b20f0c20492cb23b111de08d85d909c61a2c2128a3a8897293468984e31955109e037811b0f9220a438e85e90dca18543fd87f70fe617546d791210b0a122410d90f3028e01dc18e818a884b38dc74c8e8d21fe145c6d2442180de046c37287f70fe61fd42ea81eb1b5e44842c2847d23ae01d63e487fb0bca01d42e941eb93ba136203ac2250e0901be08d84eb00de1b9403a84411b7101d691081eb0bae33bc08d806f0dca133c275922103d601d40ad891a80eb1b8437385d52abe11dc8b083fd1b5a4d846958d2d1882307c1be832d1a624e74697406f89d61404212842100de398c4b684870c2e1cec2a7844a80df48840f5811b099e140427586250c42467c67b842708fa326c2718a3f01ba110423384d900de01d42834427823618942cb86f50fd207e40f9836d193616f42dd84bb159633ec04d88e107962e62210c4eb023610843128621256d10862758501084a17542104425884e109421189008843398c2108e5f0f3e185c2439121042e17bc4074501a44207ac6b144cfa44207ac2eb8cef09d6133c2208650899f13ac91081eb0236175423e85010416085c26784cd2abe153c3fe85910a7a152464d450188fa121c275922103d6046c225858d0ffa1ffc37184250236185c3128501193516362ea811b09d61634225847d090e109491081eb0c2e18946a08c9a8b1b1b942c88209041a246caaf44eba44207ac6ac44b98882253a23acc7906be2d12139c35512ad07ae91081eb0e8611d408d85d70bb2340c13984eb09722b5427f87190c4a3504652847d096d13fe37186e51d4d12e62ec8d0f0baa16a469b860d0bb2343c2eb8d030fd207e40f98d0b097213fc65244b99a1e1bd423e92930b1a311c37283b70e32238431284b889d711d42ec82731a1e175c681811b0dea1fa40fc81f309d61894310919f1a16241c1d78ca4920f165c23e85bd09762b5404d88e107460edc62381ad1b7a143448348e191c64762275c59703d61d0c08d82730e3a11d42ec8d0f0bae340c37a87e90e321b8c37284eb194a11f494a85bd0b2a36f45e18ad50416) (q (ReplayFast.packedGroup 6 0x1a21c3c069089609cc8cb806f02361fa42ed81f30fc617641c3842518c6109c55d444b8b7208aa213cccf19761bd42d483c32a2e1c74666944b080e0d5460c442582361b84272438780d2046c189c231018509ce41185b70bd507ae2c887f30bd5030e89585ed02761f2438c406980de046c2ed85d70bb2334466489d9084a1124061845908aa056c034854d0dc21ccc97d81eb0356051c8e941eb8bb601bc08d838703d617646648425088e030c22a8451157e056c034854d0dc21ccc38c92fb223e319c4ec85d719a21e7c2ca8591240a53043e78c3d075237f2034c5d90bb601bc664811b070e109422380c308aa114422c815b13b2175c66885d50dca151430b806925f61c646e58c91251a0c7c0c38205245901a62ec85db00de332408d838703d6109422380c308aa114455f845902b6175c66889d90f3e17540fc87e30cce1dcc66c91f7230a53e451c8c67040a138c3af8c910cee372c25b84bb19ba165c04d8068818717642ed806f1992030c2b18733023613942ed806f197e176466480c30ac61ccc1c385d719a2276421284470f3e11240f58abf02361bd43f481f903e61f8c8eb8503084e04b4225846d007606ac0a5871306ea0c4c1928cdd230a09ca225c12d197e2afc4ec86f5005a05dc0d5814b0f0e1c4c1898325105609cc66e44278bb2176c0378cc90bae334406185630e66475c2818425088e0e1c4ec8617197e1e7c22481eb157e046c37a87e90fc6109c225845300ee008424585930b2e11dc389837519ba1e1c4158c6725460f0c9fd44778bb601bc2ec8cc9084a111c1c389d90c2e32fc0f58abf0bae334408d8beb0e4204c46e589271921112e2ec85db00de33240ad856303d62afc808818703162fac117822d0262319c47f8a38884f06ac03b91d2818710942ec85db00de3324224838713b2175c668811b018607fc10481ab0896109c38f8077028e4bfa225c6e50dc215942a640c38bb601bc1c385d719a227642ec8cc9084a111c3cf811b08ee164406185bb0e321b8421cc56523ad030e1c3806f0bb6175c66889d90bb2332421284470f3e11dc2ca8591018600540f5811b0ba612443e486130872109c225871e88ef030c2ed806f197e0e1c2eb8cd113b217646648425088e1e7c0f58abf02361b9430b84770b26120c64885a71a8217f4750447782360e1c372871f0e3210942ec85db00de332429d81eb0bae33442be85bb1922112c236802b11f1030e2ed806f070e175c66889d90bb2332421284470f3e112408d847708f614ec061846c88f7046c03785db0bae33442ec8cc913b20e1c2128449088e1e7c23b81eb157e1fa40fc81f30fc616442ca847b1922174c3e48439011a157221cc5db00de52f436b843919b111ee2ca8591197e276437a85bb090a337438e8e3521ee0084095812d064a15ec1ce83b7187911de88d84770b2210b42ca44778dca140c38c80210b762d92061c38700de176c2eb8cd113b217646648425088e1e7c224811b0baa114c03c8a3901861b9428185450e321c7c30b80211b96122c648859309c61f243e78cd91a66540440740c380f2109422985d90bb601bc6648565070e175c66889d9088e1e7c0f5811b0b2216548eb86e10e32185c2dd848b1c6e32440618476835706ac93a442580de176c2ec8cc90236109437088d8884b01bc2ed81eb070e27642ec8cc90bae334408d8425084e056c46c854b00d61fd438c871f0896491c3fe85032236185c2dd848316ca164c25e87d700420c64abe942c889717642ed8cc902b62afc215803b006200dc6488187031608bc1168c671472543418c80a126b63572213c5d90bb635da212c06f0bb61764664856500de176c1c385d91992046c37a87ed03e61f8c23189610c92306c0ad806b1672336c38c871f06ae1d5488f89a32716319a0f5c5d90bb601bc66481eb0c22111c26841eb884e11ec22585db00de175c66881eb0b7a324465f838713b2046c3cf86170dca4ef48c084770849109e03785db089611ec2eb8cd103d616f464885bf19ba165c1c3811b0dea1fbc3f487e30c261c64390954b18ce109c23686490cce336434587b912fa539a268c5db00de046c2eb8cd103d616fc1c387190bb23324267c73311b1109e2ed806f0236175c66881eb0b7e0e1c30987190bb2332439987a3089616f464885d51a6601e451c84e319b21ab4213880e88f7112c2ed806f0bae33440f585bd192216fc1c385d91992046c23d86130ace1c6223dc06f0aba507412444778952357a225c06f0bb6175c66881eb0b7a16fc1c385d91992046c88d80150896158c38c86130dc61b9424893bc88970e1c03785db0bae33440f585bd223600c408d90ff0bb23324204c15b076308940c341eb823601bc2ed85d719a21764664838703d613fc4ec917d248e185a0f5c1eb070e4cdc0f585db00de32441c383b083d701bc2ed81eb081212fa210c311073910261c3916a83d73504648407591c61ef2037c07500de10dc0f542738af60e7462741eb80ea1024139806f0fee1fcc08d81eb08422a1c23e87c92242112c38c820304224b9c3b78188884307ac2ec842113c61024139806f0fee046c65284271a16138c52380dd2559109e41388210e3107ae21085d900de046c31287e303e607e43f4840903d632946a087c9084d07ae3f986f5150e11f494d85970f92) (ReplayFast.packedGroup 6 0x35a60188e7a9ac700c472a4d5d806239ba6acc0311c81038e00c80e29aaf19e48a348b78bb222da456c23b1159235e1fa88d68b43169c2d0405b81ca016a6a9c221293d02b640d80ac9a9f12fc2de84949a9b199c97d4d4b8fd23c7a6a3c0311b8135060188dd69a7f00c4702434982b20d2269dc72912b134de10084189a6b08bc8ff4d338ca61b3a595c3e3165534c640b95549a5f208436b4d2d904e554a07ec0d301f934ae11194ec9a53465c1634d278b6a125268ec45b0975346610882b29a2b168c3de4d13903603f2688c019045a050c95a92f30166042a686c3652a7d2d163fe87f507a22d141ce42db85b60e82684c01924ba02e49744d0780320414a7b4d0587c246e2674c39d0732338e33e8d3c99bf0a8415f476d8ec21db44074cd9a46a2cf255bc3bd156d335e133924899ab00643d087a52ad5333e76b8ed90dbe3bea023c633008d333628a90b09957147c28990b6995316742d48d1a994f3ccc83a81b51f19325e110821f144932561118aa29927039c06e82bc8b1f16542c7879b0ba52fde21b919e95072a0c1de83bb15a12a0e5fb83c31505323e92e81e0991b0ddc1634c658e5a3192643c81f29c931f641588270585149e278852698f70fc40cc939e98f30f4c6fb4c6b845e0dac41283d5083131a6278853503ea48f23abc72b06aa1d5a633d0cb2142128c7a749438e52250c4d242cda1f20b32632c4f128b5318e88a93b298b320bca9f4bcb87ae2f2a62ac399073607fc628c7f30831311ea1591fe988b145c8584c3d8a263e5a2f5c3c30bd530a611281e1184b08240c44c1b91da53b260cd34b2a45304e110819903791ef63c888170f792f8604f92ec97ab083c4074bc786fa0b3c87c91d0978b06841cc4bc3a17a426c2518f469757465c2e64b978ffa1fcc3c14b798c66534a5b2c7fd0fa52d160ff8418967708a41f091fe8a97056c2b2854a965708940a281e495c31e4493888130df22504a424141833a05040f24ad784520f740f24ad386de2c2a562c22523d92b0e1129474958316a45584587901e161c3e04aa58e2a1e1254cd13b03c508d604a8494827708d409d4a87a94e51c2526c73f28f5292e37287209493207c3c349f98afa17324fbcaa513ee2a641e18c5093ef0ea4570422b83b608aa4f2c6e50a1d278e40287f70f0d277638587110c2d2766a1190d2939f0894a948188938341ac7c5852320e526d61ff80df012a086a4c3c825276925f68228515209d25b67d0851f1f35255e14382830cfa0e724a7c57127352526226860f092924b624d909c8e671ccc2a649299f3a148c8644927925a0b3a490c4df18cd141626f8b388847108c223815f0a09246e36e82ce8a0b15342828616920f27e41aa89f692030df49cc827891ff1ac4a6248e381ba15a2470c15b0e66159c2a648d58c7a1a6244fc5c7097d21d61ab8bc68d33056434c436d8dba0bb41b648298afa1bc23f7c22f2a4111de23b924e8fdb188c8cd47e98952563c81147e38cf6160c24947df812e19fc14347c1aaca143a3dcc57d0a1d1cee39a95488e0b15543ad46ff87921bec3e046f7851e1a6c45191d08dd320ac3ef46e3904a0f84a3146e183ca4cfc0f046c997aa2f7c1d38b668cb321d409946578c26143a30ad2df05cd1836098886510fe06ea2fec6db02264caa2f7c2a704b907c611381e481ff19c424d869a81f303e40f880fe8bdb206447888f313362604a9c875a8bd7205c0cc85a325d917a68e184668bab1e84a4145b98b2e260a2c6c79d237115ee30386110e41158e12d82590c1e4f1a2aed08b05223fda2a7c283011e52d22a4c89f11a915162bf85088a0f54247c2450197c251a4a3644ffa9b639d483b44fd894e12947a644eb822e55fa272c80527560d1a26bc4d717260eac5bc44d787820e9c61d44d18d1e1a4467f448ba4be2eac3488d2688f7183c304866888ef44d4877447592c24c34a1c444b85a60d02213d2e903c110969d78250840b203410b87fb040a0ffc1fc82bf0dae45b4a9b82bc880f45b4a9b40af805206cc05743af8c62195a0e4c02d2232072489d43878ce61a6a1b6c631065a099432c896521f622fc129800b05990c4e8e18e2e84e700e48844249847601f441a41f9a7be04da023c239008d07ce2708b9483d7044c28e81a78db613f208dc1a7025501be3dd87e70d9101a61928319031100c6018856b00d100c6034811b03f200c406185b500dd030e13986250bda17ac0ff8829267207aa037c0690062112c139811b03f218948cb806f0fd2176c0f987e30bb2030c6318abb084e0c4a061c11b03f2189403480312236005403784252256030c3fa87f30c261b942488e16806301a473481f9023618941c385d70bb601bc03485d9198e092488d803121fe10242e842498b8208c4895813b0fea139438c41f980d2465c037811b0dea1fa42ed85d703f207cc3f185d906da331c63283870b2e0ebc66b82310276335465e82490b862af41e1857b080e04b41a5815b2445092603785db0bae09221d7c06900de176c2eb85c10493323c124918b0ab90e1eab7806886db01a411883af02360e1c310806904e6465c03786f50fd2176c0f987e30bda04ec2cb85b506da315464a847519250db6304806f06da50742ae43af80d2112c139806f0bb6176455d8ac5084a17b4a3085b515820ebc55544258462)))) (q (q (ReplayFast.packedGroup 6 0x1b6c4954d0f84ce130c6da4c81862a472a63fc319280e0c4a624d16d225e0c5418e84bd041f081c10781e106320c4c40087f90bba177c6e147ed8c221c7a36cc41b1c3108663f686d90432558c04042198c921b643f682e9101608643fc82070dae27c48e5944302151b6662482e926021b62624cc2109ea0bec17482471bfd1fb63f68d711bd530b600f82888db30ba436c47ed8fda3086174912e949f004c12e47ed85d213d417c8dcf0db3091c71e45ff9b0e009c6a1451387c20b1a25ec7ed1a3d126630792aa86330c64624432586be308218cc4990db217fc2cb88010ff21f5c18c84bd064a486225ec8010bfe1fe42cb87d70632126425e8215040e30b40c643198db218843b98a4f06321c7a24cc597093212f428984bf096e02348a24a4f897a12642cb8a4e897b08541038c7f097a32040c34d0d88be373a640c6d91afe320238ac715197d320625e8c7f042a081c0c444bd98fe1b6431285ff0a2612642cb88010ff2201c2ef85e30076320422f81770f0e1f5c192814b0e3e007c3098495228a12f2640cc7f042a081c0c687ed189131fe22d8c499b9e1b62616c6d90932165c31087710e3e293e30984bf185a12da36cc5ff0b2e20043fc87d08bff144c36c85ff28191b662ee85df19521b642cd8ade8db3177c2ee8ca915b117fe28985dd159617742ef8d748a27144c737457381a61a9434691b28a27165c10782070ae6078c2899533149e15cc28985ff08ba0c5490c45ff8db2293c2ff851307c6177467d87b11c711b665278e3d0bfe12642cb820f040e15cc0f185dd0bc612c42278e6d1cfe394c2618cbe8bff165c10782070ae6078c24c85e10bbe3124292851b1d2238f49f985090bfe12c422e8de50db2394c22d8e6d1cfe3abc6aa823d0836010c04086710986186c6ad8e0e989313d422d8d86949f293c18a8512949f081c2b98215031115ce28983211ce9144e2898c81149e15cc7034a4f8bba17842ef8b9f174213c45cc45739aa232046878597040e083c0f288010bba0f1c1e083b5189215cc2cd8a4f17e63104a0c9530989320043fc85dd041e177c5fe8c7f18923434a9f941f164e0e72640c5130b2e081c10781e527f239c2289cd510b2e081c10781e527f2126497c87f90bba144c7048d1b19022e6467d83c707821ed45f98d8b18e1346e3fc85dd0bbe2e8468d83c707821ed45fe8c7f1b173a4418f953e990317742f1859b19ba2ea452b84e11a46320472d84c31c8612642cb880b0ff21b5c22884b6990350646e2828f1d1d144e2ee85e10bbe178c2898cd11b163322289cd51041e165c24c92f91a1e081c0f380b70bba177c2898cef147e15cc38a8a4f19021ec43da8e12949f17741078597040e2e640f287f91c061ed41da83c7078239b46208bf318e20c7c63c45139a1e17742ef859b0a26146452784e11a2e320473484c30932165c40587f90dae12dc228845b1c8d32062cb880b0bbe178c24a8d2d270a3202734ce030f6e39aa687c5dd0bc2177c6878d1b09e233ea6a8c59710021fe43eb44998bba12647398be30b2e083c7348b2b1aa139ce2cb82e91cee39cc6a84e778b2e20043fc87d11cd139d68cc86231a3d39ce103820f2362500c0f14e6f8b2e081c107912f2396347c0f14e69893217742ef8cad196a166c64d4e678a22389a732c01326f5398e36d86dd1caf389c9f98dd48933398c24c84a5093e395a24cce6b093239f2731c5df0bc6462ca028e39095635826a8c5dd0bbe35445658ab10b322b626a8c5dd0bbe35442d08c9a9cc30dbc39a873b0f0e18f4955825d0316439c8b44d378b6e49ea634c9b311d626bc4998c688e5b1cb4a2d4b4586ca2d14a5683450fe634da72fc09302fa543a38ac4e119ed108619184208e1b1c543868616949b0fe4417956492c3293498689609cbb1b7430f87b30ce61c1c4c49111117e2402631d32104d2318a72ac2f90bf939363cd943e9c9336640c347218c421c82722c0571d2d3906332865f0c2d070e2d181c297eb02845fa4e3f835a1e9c97a850d073938de2b793e89c6b38140f14e2f8fe61ffc66a86d69c5b124c33d87d69c53089490e81e09c4b03940104b0b86ce2c2a05cc0b927fd3886112820903c202ce05980b91b3138763e786e5289a480270bc4e113f9383e9b4843a83df1e6c3e940ad903602b41aa872b03dd382e04494ae9b7b4bd4a0e8dbc9a2320143fb8780939f04f4688463f8c7e54b200cc019139d277600c89dc8f3f00643cf41ab803206aa213c019084d381600c92e8819700640654e01803254626fdc0192a99052600c81489bf30064a944df580324b026f8c019288937a600c956a9bc30064a654ddd803252226ebc0192a01374e00c94969ba300647314dc180324bba6dbc01925e536ce00c92b09b5f006495a4dab8032459a35dc0190d751e2e00c878a9b4b00649194da18032469a6cec01921e9366600c90f29b2b006487b40218032008230bc0190c2d1e36118878c886f10dc9104d918f6217d26c6c4a31f9136263588d2c8bdb194c2f64d4f82221b744644d159b1e34ba666cd4f09752f561068bd48fdf0f0c68a46ed8a3e333216dc1a505b51516376854488970dac3f7415d82ba112a320c72f1bf10f661ec86409b0b00c46c84d83806238826a2c0311a8935de0188e769ae700c47394d6d806237c26b2c0311ac9) (ReplayFast.packedGroup 6 0xc041d0510f8e9a40121c8c67d072143fe3408e8ea1f304846e250f78f4e50ea87ac4bb097e120c2e650f3a0fe201a878c8450191437e615844c87230e4414250d7907247f2869c48122413d567aa874d1eb131fe4158c7e99b333645a747cd844e078a3e3c7c70f9942c61018d612245422e747821aa0ff1ff41c68344a0f70fac6c783e488131594204503d87be0f5481cc2410486005407a50379cda0862731c2410486004c7314ff786ce4af27c6c47904bd3cde10f89fc9e533a1486b4efb8f42185a76cc035282d318e3a68c629daf08bc3fc4eaf85123a2e3078e8a93b343644ec4ea98afa5052753c5df23f91f363e6821a9d433ca43a58f2a9d3b41e4a0a4e99871e072c1f54e978ba627e425d4e959f0a3a4e8248525209d3a46291852121893a3e39e87390c2d0ffe1ff827d071e366410c45938f3e06ac2c94e8d8cf6086a745c6130e813a263048e109d0b14948614a99844a2a62601cc0302553a0e1c783e49d030e3c10c4e7f8ed21dec10d4e7d9a7a18248b54e7b840608446b081849cef023c0744e6f9cde39dc844874f20f539de3a6875120fd39d611281e09ce7494409c4e7182d605d410c4e6fa07a40e43a5903686db1d3430e836c9cdb119c2a1846c9cd71a748bf4c879cbe1ff46434e6981120302733c8211be21f4a731c60704bd398604494789cbf1c4c72dc81f0fa5395e12f8e051b3a0862729c20b04060792727c1d5039a0862725c56f0e81391e72383c1077e2b42723cc7707962a82722c4c10d3936f6045867f23d636f424a4e43a7a20efc1e08a6a9c7b203c30b4e3982fa05b44224e2b82fa389e0b682189c47010431893729c3f05bc0bf82189c3321140624e139c0a0862704c11d0041381e08381010431292e3128a4a9c070fec16b8845004137fe6cc91489bf3025410c4511803a14426f5c8030b25379640487fb0f05376e04a80910f153756335888e9b9f4d8c1248858800700a49f080029b8b178c1714dc38cf6125237bc6730ded36fe19691069b6b1e7c2c94db18ce2107430f86db22aa453a6d5c3fb19aa086a0fcc02903f24f126d0c37710561e0a6c5c2191b0f06a40d280209aff1e0c39782e2845701e4113856b2ade35bc1158143027a35d66db810a9adf089c0c38e2103be53726b3c203258527761fe815904311ade940839a88630dbc39a856f103e29243c1865f0cca277421886b71cc1358609f814701c5136e24387a31ade136a6adc367298d2d1616883d11689355690284ba831b540c0c642158b5208526a9c0e30565354615087de80ab015402882189a8713745ca4d1f85e64f2a687c7f9038a0862686cf9b1f2e14647d04ce181ce46aa669c093043131fe39a9458989308a40d083d303c12c165ed83d517a129365868b03052e0d54582408181022932615c0811c8918fe040863e984f020472f476d81021db2601c0812acd26d604089b4950f02045434a9981022a622c3c0810b0d1f0604087c0958b02045624019810200625a9c0812251276e04093c08a9f02042a74615810218520e4c0810391267604094f0925702047414857810237e2422c081294d20e60409564901f0204aaf480b8102437a403c0812ae11fe604091188f17020489d475f81023a2a36cc0811e6d17fe04091cc8bc7020496f45e1810236aa2efc08124d51776040878a8a570204615404b8102012a25ec081133911e60409208886b020490844338102468a218c0811b41100e040875e862702048b241198102046210dc081101d0866040821a842b204ca394075832e1e4c03a40ab84420eec2018d52801b08947518188800b003400280aa840f47bc6594081a386081c10c8e2b08ae386471183131c3e1b6410a8e3d1cc638e430f849b0ce2130c103880b0ff2178c23080810dae356c36389db1112383c422800908f10c4e7118207043238ac22b86d9042a38f473194190bfe36fc71c8d61052219cc23080811ab624ac4b793128433085425e85531c7a1fe42ee8807043220e404042199c46081c22c821906250c66319888c8627085425e85531c7a1fe44038deb0f061d3c7274219842a38f470c84bd0432130c70f8e390c3e17fc6b094191b7e01f4339823b040e17742f081771b0e00a46738e190db2085471e8e630a5610c4219943d1cad08662ee85e3197d085610385dd0bc2178c9fb88571c4e08546b085ff1c3e373c22c8e19043214ac71184c3199108666e7885716a638aa10ad3f710ae389c10382150bba17844038c491c56359c6c3843508b2188470c852b0432300c0bb83451baa37ac4418db1065a309a10cc8571c564fdc713820708b2386429582190bba17845fc8319062617742ef871319a531266e78b5388c2081a42bcd0d040d17fe18c83130bbe178c42b45318aaa2fe227ac60b0cd112f671e8ddb0a2a392c6c3420f861244ba103c20f042a081c0c282731a3d083e25e853116a6083c18a82470bfe13d471c4b539892373a27acc490102186c2988d5b09ea12f42f085df0bc6083c18a82471ac238f49f88d930c0e18243058013002a005c24a8e1f00fe19c473385e30bc2113470c841f02261b6c0238db104ba0a6c15091631b7d200618a926c8a63312404083190626202c40087f90bc600d42988c811b7638e46ff8d430fa638f43d98c7f09661b5c7118e1f0d8e2d4c6878ce09a37)) (q (ReplayFast.packedGroup 6 0xde41fd879d066a0e2c2ff86490e4a1cfc53c92270e72353253cc5bb161a2d8c53c8b87289e29d2586cb0d01572e1c53a8ba101562e6253ccb8914f22e6c0558ba2961b2d8414b855516bd0e2e0ac82bb07ca1e74116882105721b5c8cf8d5705b60e2c0c38b0d21ba042c82984be961b16ec86e814b002a00eca474335857632bc0e581d9062a0de41f2879d07f63a8c2ff833507f617fc39f8159045a01e43318187161a0e8473c8e07234e499c2324ea3857632bc0e581d9062a0de40ac83e5045a208415c86d71aae0e2c88581868717040c9d5838a9c4f08142ef41d990420dd41f287670c821b5c9ed87111b49072e65782bb07c63a8c1bc83fd02b2389c0ec817b039652a4a9a8227017249dc08585c70b7e035c5c7848f238645fa751c56f03b307641028e2683b335bc0ec81c7139e05a48c3875e8397072c7034d6f845a061c6b780b31d45389e11681031b82389a3b3c8270da61d9c6d54cafa38632ba235c46b00ae061a86fc59b174132be15d831507de0f9c11383fb034244041bc807902b2381c3af8caf0aca437cab18466a1bf437c8ecc607048544063339100a3a318747115141a2823b7a6f5cfb904ce3b6a2c9cd871c3d112622384490b252a4e1068dea9513273c9ff4099841202646ce4a7fa2ca29fc1e08a88874f0e9c1df8a92a39b0b441cc51c99c7611328cad4dd030d46463d3946e83a301b40398dc1084e079c0bb817902ce07443c347cda4ba1f32657c22d23ee061c4e78caea20301e42b7846ca1bf49748c3919321bd41fe1f783eb20630b447fb500b995a326c2ce8ab09f63119c31f94b6965309740098b2900a93c8e1f783eb20fe4642705c80f0e3137ee2d58a66965350a492e4b0d9c16497243acdfb1b55135e1fd8218860b2c3443a40b98172041415c8f23261a470c8b5830516523bc426b8fd496530c1405c8105057245ac791861923864c3436080eb1de23f54818910089af099c880430581720c1408291cb057239f48b591c51e46041c30388e3239200d499a91670c12470c406930d05761b045949195051e2a4405e81451c42135c70390e51da23ec4133892d2015472601a839b28120c0c187912aa32b470c8bed08720de45061338fbca10f470c76f4b29a2d618648e591c301d6421c72180bd2a62135c3488b29074e2c7a843cedf20de40c47de48e3806a320419081851bba015c04688e2a077186c8be50318c6240c2534c0330ff129765348a5d06aa2982406c7fb101a1b5a02bc05702b6113205cd0871e460c1415d822d2282470c03c94dd230e49748ca810b1856035c617910b030e1594a5b88ff0dae181c4108243048a4fc418180b9073240ea843c07924ba461ca6e91c322820c1479182bb232a08b40858c2b01ae30bc88591c9089a531484351c9845a01e4a6e8f2324ba461c615810b01ae30bc8858565030d421e30386d71042090c92e831506064ffc1cc8a91210d30be91c8c2f1bbd46ce3fa93d8a28301e48e1830505721f7c47191b3296e004c00d9141048946ce303860f278609128d3d25d230e042c61592550c1e11328d1c3eb07de464616883a0a2fb18c41339030a10f3fcc1488f309e47470c7914e2384ce388a829c03b1b6d41460368dc11b0e0faa81dca9120e13c8e182807908cd293e12182410c0e293a789cf13051e3c8a7f7c6070c221c62799c4950b0a12fa767c0950356125272ac0271ca92aa67dd905120a62a7633a808309864dbc3264305a2da0c148e19109002a004c0118039225e0ae454e465b9b32008408c8188860b0c1436a86d3057244bc98a9109230e00e480886610cb61d945a98efb0cfa0a12182c2b9060a470c8979109002600540118039153b4a947674a91a2fa2a7454883b515513c5e78b8f329d9f4c54a6e80eb045a30bc0c3956308aa3b3c7f790071feb0a347a64fef85263efe1478f149e2f0a4c1478f169d9f41c47998ecf1f7e018c427885b1e6225547f94fbf808601047df4ecf9d9e0a4475a4f339e660a447fa4961a09a3c941488fec86273fbc793829120ad059639f896106260592756c3fd0c2e3a3c2f18160860b0ae4897931522124cc4a6e925d0026005475682870cfa0c14168945729160d04400839c808f106c02343178cfa086a182d25d230e198c32e86d50da60aec15c822d2322042c77d92550ffa184c6e9856529f24bfc1bc8317060a0e7278cc293051e3c627e2c60726cd3b967e28ee504ce421a7f5cfeb05260a347f84feba0760a447f5519d8b9607bc2e9519984860904304801509212936246932f091d21d6526829706be21d28c8c2850c1e19f410d82850a9e184c0ad8740a3170c2418a8344871752341c5518580264a926e9c6390e8130be1168dd324712a761d383c11539135e26b8c2f076a317a8bec3bf07960ecc61c516790421f4a8b2c3b9078a0f1c5545031a3f200027d5cfab05da0be47bc4fab9f560bac81851639d1e0d128b0ce8f2579457610882031ace11840c4514987d652c41f751478126509a89dc6810c2d0c061f7830107d5390604982888847464421192e48f4b1e943d08e40a27320643ad51319026348a895c0bb016a37726e9c1471ba5382e0198e0aa25320143fb87829df70fec10d83131df544963d083a0a227444c4db51199c76032287fc7fd21fd3a06740854ea22b410c3a690ac8603) (q (ReplayFast.packedGroup 6 0x4f3448b828a95e72bcc3298b9a9a0f3a5c25f4af589763aa425f4a9595ea12fa27ac61109e90eae54a8ad107562a82657cb4d1c2e2ce264fcdd109b13276864852521813226559865315692cb664f8b2d0ca6327263dc20103c131a64138daa88630ff42184c5d8a3a3952613c2f11cb930662cd8c68969708845a54857844a215a0b2d16502c9084e10990f88eaf206c3ab47a1807235f216cc7a105b11ad640c913089b71ad426d4be18dce379a5c4c1591ab510de2af843696fb15f425786090926007c305850e96bf0c241c4860b0c123224144438b84960e2a4aec5d912b92d5e10f8c18884b08e42124b4b8bae31ea2fec51d0bf92d0640c926e966b0efc5f04ae18b3a2b8237fc8130dfd2ca6112952a9123099c4484b23a8fe468a590c7db26192c7e2d28ade962f17145654b119c0a2fba583d2fd01d12bde24b8e6a92db2bdc748896c95ef42e485f85251f31296652c904895eb349c25d4325864a30341ab8c749517023c6134a8986ce456253dcf33097529be8bf8b0e868b36741a24a6d94da29bc1ad8d09166929be590835d18b929b65838d0917ad29869c8869494bf146c85b4a59a086129482649cf8c1e006c12e447788ae11da498cc7707922a82253d049094e3c9245ccb4116222c8a3ebc12504310b6616c839a8353007c0d48b4a8ebf209c3c04705954e0d5c54545df827e06221d4c5df162e0f0c1d48b1e8bbf29ac52f8a608b8b169c2d58cfa8b270b5c1cc452799f631041d58c7083df1f640f785ca880f184c33e8dd304350ef66d2913a874b1ca438242bba18a490468642b98bbe1f020eccb6714da2d720e8cb77272d05962038a6f1715040e01981450191037601c830f048102e612d8fc504b102b61ae8d09171102ae02a825c80e7198c30b406d81720ae415d806d074601cc57681d1045a02b457f882101ba29641d483bb15d62b9c3ce82d128ae05941b39231035a183c055945f0b264aac57b91670fae2bd445c91230dea165c498812d0a4e2bca06ec3fd074603740818ae70342526a0e8c0b9057601cc576806d15d202b457f882115f24c2c984949d1a6e17142a9856115fa2bcc57b8a5915ea206c1aa822118ca529420540ad845a0e8c1de83c307562b9c52c8aeb028a0fec0d08e2103b101ce03980b9057602b45c34103845a05644ee875f1c0e040c54440dd82b2341c6ad40ad80da02e415c81d116521b4c36a80dd195e02b43ce8b63074a2df2056c3a322ce2d5c056818d901e4bea0b2c2d1292103760b28b290c92074403683a3017232bc6f891670dea037453a8ba7044253f20b2cb2903a206342a986d5045a02e415d82b900f2198c32e816529f22d7a0b2c16506f106362a98b2903a208b403683a3017201e44e78df122ce06340ad8b5e939f02e403683a30aa6273c53d4b2980da02e468a8b291a2a32bc03682b901722d8c1d28b7d24f2302268acd15195f01b405c8a7b00da02e46578d4c9a130d641af8296995f08b403683a301720ae40a28e2116ae2ea405683ab16fa06840ecce072451037605c82bb03a201b41d18d07045a051489181091c42273c15c856503b22d5c06e91c1015a342410c4b9f87524e1a4e7c22d1a0e0514710818683a301b41d181d10da632bc03680b914f601b41d180b91a9a341c6ab41d1817201b40e883a31ade2ca41ba8c8683a335bc2b7806d0746209c0e88d57139e2e7a6b7c82700da02e46b78a7a94db0f0c5364d6f874607446a68d5786ea051471094c683a308b4082810303a135365b183bd175134460a29010939f01e41168d6f02d2273c0a180d9101a343c0854caf9c02459c5d1c20508052e863cd821a973f209c8d987810e161c446d286d696532d8c1dd8a7483b32d5c5cf8b71172a09340ec92c494f7519c5d44407877a0eec53d40ad87fa36b41268b7080db01b405c807315f101b6056807900da08b48979109080e051c6b34ae595ca3b8c1318fc295cb09a41328ec4815b2ca4036864900f22b9405c82bb0572470c89784650aa64aa41b380ac96c314748344b2980da01e422a916d225e461c594416582ca2d7e5cc8ba70aaa2e7a594c22d29ba497408581871856035c586c147027e0082036c0790bd20ae4036807914f24c34227917c95e312a47984ae58ade0dd4572822d2396442c8ca4ae586ea45da53cd1c308d902ae05c85530155269e41389e30dad164e05c82b90b262b92055d30915f101b603680ab134e08b48e5824129ba4b524d3c06d22ed238ea2e86d68e7f209c6e48d110dad1c3618595208b27092c986926925762bc2084d50b17120d4c5b9406d80da02ac084931500d90426116810906420612084c22d0422101a039c56b261101b68e1806d0156119c1168321247253748b5860711c501b6386880d02de01cc036810302120aec10c859320a2370483d8d2e8e1b470c03c846c866b08145a942db830a02cca6e41d9a99e49a20e5c8270dae1ab4357870d1a2102ae0ec85652ac64aa40ec8caf01720cd415d831506f2072c1f28171030608b4410834b05721b5c8cf86ad0d5e355c16d847901562d8a23cd2f50a1a43da16dc3e50f3a355c16d87cf16c611e472680aa88f3355c1fd85cb165206b44d3948d09224642056cb8716ae2be45b88ba7049a02b21c5cdad08f10cd62b781d9a612072c657834b01720aec0ec831507ca) (ReplayFast.packedGroup 6 0x3bec392870d10a352ac87483248e1b141c67c943518e10206040912e86c33ac4142cb73052e0d5c5ac425b817e02dc6cc40819e2208bc040870d2461020636a86d307f2447c24e951d045e53e412d806d0102174c06384fd16d609cc2e984fd030a055486b8a1f1661020611782b70daa1b4c78883d107f253e41428ea1223e1274a8e82e904b6100472a80810bc645b468e84bf0b9a1214139806d030a3664011836115f243a45cc4361943e2cf4a8392490082019c42888dd06c20cb47f3902d05223c7a50fd0e9143e3eec1318f511f953eee75b809f15953d4613180f31e19287e5218357143d3ab60b58e0b908a22d212dc22f04b61e26139952084b71e2489783f90daa198c3698e0b04b608bca7c8f11056e01b4a8e83d1018e174c1429515146e3a544b08b8c9d470474495425b84b61e2688f912e84b7198c32e822f056e3c4436a86d304b648c48ac95211d5a1bac08e830b0f1234e463c90f484b7096c8974e558cc6197436a8ea31a3a3eec25b425b87f21b5433186d31c1608bca7c865d056e3c44a8e83d1050a395430b808104b62d568b684be84b71b54a8e8663045e0adc1fc86491ea217fc392916d146e0614283814d12c22be45b68b5504b5395636a861321ea3a8c72a4c5d8e9a187462e505d806a417229ec53d0b0d228e451914aa1d3141c86ed50704c64922780cecb0ac60a4475d4ecd904e27ee03683c88edb1f143b647618ec23a824f3c9e714c6027c4fd4a099e02099476649f58a1a037415d49eb93ea28244f54317a6460c5c708508b851e3fb283dc091092541d66f59074a0a701b4821905313f541d60368fb3a086414c4fe40998422026275dcebb04d2098c7d9505d818a006c8e450539e4a03cc76d4dfb8bc6203c19446918d2237ec7ad4e6d87be174a6a6c497236613f48bf919f0f7235342c28e6ca0a33cc47f9829120e140de7989071095641b2736cfc5012240da583c6d70d5a12ec583809514f52c1e233880d00da3f146158e6d160e08627b8c2f105f63dc2823c035288e528c8a44fc39f864132808cc2b00413fae76c80351aa53f1636b8467185623fa629c3b318a52a6e1e583b5153514162828b309f7701b4a1284b303be395603683bd0f3e395276ecedd1f76099c82e4fc3a092127c820497d92fa411a6e9cdd30bfd3e9e41c8508893b203c24e4a47947e291c2aa8a549243248462d458f8b96435c2c74f518cba198c6f8879f0b9914c614b853117e5141628289fc9dff4134a7a90428213042477f4aef95f62bfc3458aee96d72e44577835716d528ae51580a5014627ba515caad013e28aa799d33107a249e26f3c2b71bce49e2055c38b01553cbe1638f2d857a3cae41692a686a32c4c5a7835116112fb65f68e169e2720bc8cf4f11845e20bc20c4f098d6201b471d88b49dc705146ef4ec58f9e174a759c25505793ac657e8ae906a22b9a754c4110722086a751c6171ba61cca483c90713fd02b668480ad16b90a0614082b296e70d741a78b729d4329e4748c27303150a1620382849d1b136407292a49cf31b6430b49e7814a028c4f34e6b8fee354a4e7c6bd139d379e15b83d12661273e07382b28ac7379c758826904c63c42141c2a10ac60af45a28285139e0a0a72ec2b30579370e0468dc29cab173425b80c69bd737ac82545638542158a726c21b0c7e1d02723ce8f068538862e984fc9c2f0af416380db0565379e7958eb304ce3c226e0cfeb1e263cb2384c12105cd1c0e04580c88bef1c242fb870296432c8492741c38d1a20540e14dab9d423cba13fc27f05791526318888c88eb0a94a5d433180aa4a9212dc26d0a920cc20b1c47504b24c3412d81632ad136768e18eda9a1b20ac6864d9581b6494a686c827058d322e4178df6988b04841724b33a86e2cca61bc23310561062253c4a720852a9e2718a1493ef374426949ab9a5a0b1a498c3a913ee26ac3298930950753b420594771a4124c65538c37076e322a15fca8312622f6215ec2bf057930f66228521187931166228f9a988747ac3ed4c31897e12ec2c18dc28757310c1d58c3118ed32766668d0693570ea44fb865329ad13f627e89aa98bf138ca664c4398860eaa490c921144913f627e90c309523d225f3c4dd09c628ca5ebcd2314ae138466e4ab799f233dc3298b3c8b4316845654a8191fe1b5a1e4c2bd254e0b1a1ddc3bb17ae2a041e18be6857f01b415f43bb8776317c1e48a9e87770eec55b4a739c8e2e745c283c314e52a9ea6b8aa698f706e40d98f9a98174f343ed4bed981653122bbc1990aed297e1048c7a83af075c0e782188faf06ac2ca4551900a43fa2a6cd950a9a115c2a8412182421f5a11ac4b709b208d2404c8090ff61e1a15dc2bb1a1a149452f481f9e0a3e7c2518f928f731ccc24644d7a416184c3dc42e1a1d21b9c092812109ae0b8233dc733092519de33b867b086611ea3c0c81f0f012e8664e8f9c942f20945d046bf8d7e203a399c6771d19140e28187328a1715f42854a0d942e138c26e8a0c942f285c26f8bec9b1b3004aba8a149afb1f143bf4bdf87960efc5ef4d6f9b1a3c321fec3fd2115356e83a8f5103663e9a57bd07915ed355e48b93cc9a9b52f43f1821a9a6f16042874d2786120c8408d4d158c1e18243098d548e7b1cf495547fd945a32442708cb08eff1ff43f9877e8517)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbcc7da4e8f85e20bec7b04e7b813e3922738c373058d39561b882c69c933ad41338f0a9c5b06740f24cd7aa0e335c1424445802600742224e258a364112707cbd70df21c526fdc5a9290d33262ec85db1991379e955873f262135860388e4884c30e2c13040f784464a1c07b4d5b947e137c65f4d55855a39da28cc519218133f610182111ac20622613c091193d2dde233930d0101285e6618a4309c233f22cdcbf3180a166c5fe48759c0a04aa330c66110e915ce40a8572898f0a3c61343ad875a2dda072c0e5098d261e1e992dc8cf30fe450b428181be0a02281c3d5130d057e0af8502856319e415844238c16108a6a7c41b1c1d21d641388749a1f00cc687457389c215ca6a6c08d1c5934661798d4e92bb0fd44ae4c39981e52aa583c3f91dad27661a589d88d472c1c56546998d320612350c6a10d46223238ac715147d2c9e2228b3685ab0b5474783470d763462222c44516f12c56283828504ca49220f9cba503e6280a538c09f15090ee623a821a875b0ee41d683c718711bbe5938d5a85bf047458a86ef05bd0e9e1d38a70940302845004395872a086a605cc0b139d347607382c285630ac492941618c221ce40b04cab80ee329e0388020992b44548544a1f943e3e0a50ec35f06ae28723fcc0390ff1317e09082de985b463c92782b28d73110c35c84d2982f155465247fd8fb64c343fe4b27964e329a5f1d3ed09252de658c84d896d70fec16f41cf8356073a59bc0211632434a0e4c1c903c11e963d2839c964f06dc0dc8f068293052451c4b178e961c022d0cb170b411ff626a84d301ca517226ec4dd0ff928e6105820303c111a612c91f308d1137662f8a3909ba294a265c4cb08cd2c660708e2486930d241bc4a6b944629141e189ee8ddf1bbc8df48b9917216a42d38b36917329ac2d28a628ddb22e43764519a166146486448b9995622e465590be8b43168480548e191c244d41bc46eda1721bb486246cb8ca61b2a58bd00b0b32169c56c4b0795be166c56c4aa7962e326a0c3cb2705c605540c34a87824e48da537c0f320cd29765a183b7163127d68818b7891ff2b6c4f984e1157d237683c90ef139d22e628c90ae901b2f8c5538c00815b02b44fa478983aa0734543473f8c0e183c3088d3922c1071e0e3921c850b432491f8f9c81031e24142873f01011e2604086e9050a3b3230acacb013e28fa1cac67d072a30b430a459584ca09a476440f5802e007c07a8244850b199c04041cf8f3e1652040c081050a073c59d8c9483c7038c15e41cf91ba078c0e78081050a089409e81430f1201b4406846d02d6386445c880d044a53e4788882f038e3f1246ec28503c605140a1813d039e0894040806d0f12297425395991f851e264068467097e071405b901083c7073c46e8285044a487499d8d67221a54840f18285044a02047e28789105e0af20f1c285242a0f7411292a900da481c90e81e304b6055c99d8d67221a5484040846711fe0c8c82e86111d4e0aec60b48dda5520a149038225039e48740f1825b242a296446e4a5d8e3a140482748ddaa663a5464d48519e0a1c167f18f4e839f073c382885111730a14112808100da46cc1e482bd22b21fdc46e8305028a101c91491ea90a3214438280811bd62daa428c70501020a1493090748e0b073c382828503b6481c0aa808100da0f2415e87f71fd51c1614288512395073e1fc8285044a3c440ee8d67039e3552348c70514b90c9619288b8874f0e9ca798a9e850b02043488c95010229bc3488d1d1e220a14583822f07f220849548d4d16610a1688f903d1a923c042258284960f1a4411782b7104229bc0408b0696d754548294a8f85362242382c70506be0d4c5474691a5521a424f3ca2d013e2ac23a8c74f0ea23d72348c6911bf6347453780810ba646cc27e9159161d1a467888dfb1a3a29bc04085d30d22279c57c85631d9612ac86082651fa1279e5b5923101ba112a348c06d1bce279c598869116a1379e6f38f009bf729bc25f92a9010229bc72a8dfb23664564a558d1c9cab4aa404091b322b229bc25d951b1a3a3b2c2b18dfb02120c14780829323d62b941928e97071e10846a490dc9bf708bc41782b7160f467c5834ac1958232d268ecdfb057a3474537808100da3cac7d94dfb9e22352411783f91ace48746aad10d105e02047e24d1d810237aa669c2051ce1325641089fa94df01b40638a6f096e2dce046893c94df29bc040880d006601b473488b51d42021c7384afdaa3601b41e48821208d29be040933b1ace48740c5806d0162031ca0584b32a3615a495485651f6252dc410861128de173250fca1f05f20bb47b94a1f9f1e0bac80f49f595da2bf41ad8ae691bb12ec537485184b6531a040d2a901011e2615b83048e1b3664903458f811e334a203ce7b056502c600b80b08103101c3c4912f1d22115420382030cc6456474786d301020af40ae82b30cfe08940ff8739246208142b2865d0daa45b457b8d550b1e0c444fa8c9a880f09cc89782050da61b54331865d00da3a442b28081057a359c15984070c2e203c8b688dd030a055486b85530c9237ec1d19109002a0a249148efb0e4a21442838a3f0e1a325c64a48dda25e1b4c36a82050cc61974748856501020af410182b3080e185c41c880f02ea08742a986491bf60e8c88480150512) (ReplayFast.packedGroup 6 0x19ec00f87c0956f3dc461a8f8895272c649484a7989a64484229844f256529de3fa8b6494eb1f243e187130db219a2534c0cb1cbd29763e487c3101e39e23f6c7ed0c4e38f224fcf9f1f36127c7c94a599aa60b02504cfa7180528065ee82b1043507de99486ab070d03b60fb80ed037d24c66f4877e925f28045c64857805a0622419c16710ad200e30586071af51bfe20f8d1a86b71bec37f835b0d8e1d523fdcdc71d4115fe2bf82b88f7f29d43df92a914ed1efe3df86c10fcb016c16347bfa5e229d23cecddf08951dee36e81111ce50ee65ee83b884f319cc13c4769902e1efa3a0d0ab2132127c853473d8c3e230c46288bf12e218144c486930e43192c380471ba3fa480c09181888d7f0c2c487467d85e64f5a33ac2a1050649e22fcc05b1ca917862e381e880930124074412b841604aa2efcb3315dd168630d90cb213e3e7c8169007083a19d41be8d188b2b171c3ec458b8982139a29fc0bd044e323a293c55f089914463f2948089a31344a2044ff891632e43468cb6894b14fc7534403a67a2e2a1dfc1b31e990e5e5f28fd485b7180c2fc869a845b1444226422b8c62094a080c7710165016e102805a816713d497d40798e361c843b586be80b701e402d822d020205140a1813d045602cc1cb410185b6016c1168101028a05a40a1813d04560e5e6db8d0e845708b46ba4101872e040402d80bd081208b40368df3239629448b58c81045602cc5c483710c12182c7278e07158a0af475382bb2ada439406c83bf190a52fc67d83c120e213fc3468cb0877f149c833439780b608b408583bf14710b6e02d822d05b5016e1cb931500b608b41cb80db22da042a02dc397262a016c7508397080644ba23ac1550bbd10163f28754872f01e41cb434186821cf495e440386e20af21dfc40d1e710e5e02d8a788727208c3e9436d8e421f0c20141878c82061a18bc0950b162f520f6c67d0f3a3042081c4a51941016e03c805a81b3310c46e40bba8d2504c5b3405b8ade15ac05d816b01b2016c9918101045a17845348283202e05ec22a844f236235241878e7d06820ad40818c391bd5040ea7f836c8177036402d9323020208b405d81ed02b6443491c810306e2472a081c08b020507b606c805b0116165406c805b011611d4991810113b607b418b836b056a0e4c7458d3c862f036402d808b02024c8c4ed81710176040e0368cdf202e00d401081a501e902ee2b280d900b6022c2ca80d900b6022c23a93230202276c0f680bb06d60ad420a8d3d19c63d7205dc0d900b6022c23a81012646276c0f6891f02e2113c116856b08aa0c5c8e582bd05360e5c05d8102872f3a9c305916a817702ec116912303220d2c9918271013601b40758dbb22d618243058e11072e393440888330fb2165c2028f6115962e641df8c70880b41bc7858295116223cc2028c82862f4c8c045838f1d06451c74c91eb2246183c3099121296e3a9c3a0801d062d165601a8ddc8727022c23a82b5082a338c5ea4317871e1f1c8f593cf035d07b699187690ef639fc1cb831680b715ac02d4103806a43c202dc0d922da016a05ac92f2265016e06c8101045a01b42b7856503da00d405a83f9056a472c528916b2386447c303860b08ce3a9c986810302d6352406e8845185e3154918805b199216541c985a11bd63b2c3fd87b3141209a41318fd28ff72dd41ab8bae8b4337ac75d828f1d950e4e1c98a5c8b2b01b43fd83931679040e88f822d00da06148958ddd00ae174c0468e590576168459e859514b22cb482d40b581b200d40f685650ade08b40368ab72362470c23391cb027e0c841878103016a1ad470b8d8f24621ffc1cd836d152224c4084904a8ff72b94819410382d643c408187fb07f6200c04687d30ba62a4c2d08c4f1c190db61b6906e956f08b40369521030a44ac0ab8df317da119a52eca5d14c91ad602c802087272c045898b1d169e2d445a68a670d4e1cac35a86f91bf507b62b2856f01b20404116817b072608148e58a5122d60c0c8e1836706e2182c23390ef16d20af475382b305361ffc1cd81ed050a0eac83741ed80da03ac0f68ab696d30de48778d8e8727320406cc22d0216036406b839329ba30ba1b6cfbd20e640641b690329017092c6d69521243a202a2c5c58b09250d661ac834f16d1363e036911f1b1e385a2cac5951dfa098c7f047ed8c0e1fb2794cf291f5d0e4e116839306e23ce27b0c28503db541c66b81ed24910e4e11682470482090c89780130c0e464ca5b409381260e4c9ee8c4494ff0bcc844461b8c36432430f90c68c37186c30e90ca83b307647cf42d9a24e0b620ecc2fb219505960b28a7f03b13d763098e4c9ea73d2c86384ab21811266918849922c53d4620682bc85b30b6430b4f398216036c15e4d43a9be018a5f6d0ef17d907b60f680008b6706d42d94c85971e350c5d24c83990632143298b24825708440958b189e2f37c4a8d4c5385460ffa571d07320320bcc7c54a9b9536314c5714f0b970e4bb453a4f079e2e4032578caf120e130ee1d983cb18753c068c782bc9df73efc7a64e499c923ce276bcf531f5206cc83b4ecda00e01f47a64ec9a0de43248159005098e431a75acef11dce128c75b4bdf818e075470c4a7f97be29fa758c44113ed37161e092ce90eb008443a80c096d72dac6e24e919ec6)) (q (ReplayFast.packedGroup 6 0x43618d8315021a0b3e8e18f8a821b104c18e831b0cbe0c5418182e90526470c10286751eca3c147ba8e7d22da45ac36e829b1f3a18243058e1106f6245c45a8ebf1b46225c46282cf16fe04342878f96916b39f4151810529460684715441386360c548e18413051e3e2a209c31b23863daa06bc0d708260af2441cedf051e3b42085c0350191035e73e92790216497418180d712ad1b36366868d102a48ea43bc28d0f7d20f6353829e9067206469944058fba1012411c6112896097a26bcb7d2236005400b84d684fb3214036827c9013044436e88768f071e0c24d958f21511fee17d81110dba2f1a3c1c78321991fc60ea84a51c9d1e6e02d80c68f07563c49644238c26108a397c20b191d17be411872e8b2728d43fd405180a217ba2c6c3d50b1906960d285928eff01446aa4779952a327211ac20b046914f629e90d68ee71dc424e43f987f23aa23b7c61d162d1dae1028e0a8ecf27d441e47318c2e120c1de472f8f365322375c3f510261cac3f846e18926309c246422d8a7608b2364c827150119965608aa68887068c23e8db508861942330c29706ae2f2232fd1c31f41190622d857ba62a3a8226fc05b13e110d65a984331d410fee545828900e205f40b68d8a87b72bd434e43c180864d4c99043ada056432433e8f9c85bf03cc8e842ab8dde1efa0bac205055605d416f4343a49e0d0a1ccc57319b50b866cf808085bf0aac45a8087239600cc734831b040a1e2c75042ab828a472a140d05715523fc213fc60704b9096e6f68998842f084c6fb8c8b0fee2962109c2c7057a1acc15941e5a1be2ea20e4c2250312062c0e48c2883a3384472081e0830f089403b807102da075c71a4157844a39d49448cab23a5037e1d680df0d9100ae11281e503d2474c044819d0056329a06fc7ab03a20ed41e08bcc811f1ba4163406b80b608942b78189031601dc6cc815b00d620248ed878513c62b4c03c82c7058220ac06c8787101e10d4398804f0c4a0a02035c06b0ade1dcc0c5916d1b5230a2035c56f00b601ac646818a80d701ac32f8665044a15bc5698883011e016c2b78de5044a01c403b865b27de368439782810581023e02d807700e23814112816d26320862035c05b22ba0ddc68e82250416085c2b792b30096016c03b807915a645741ba8377011e0084108845900d61de432f866501d20aac219879f1411023e06f82c480f308942b78079011e055c0c483770cce1f920abc08f0ade01e40ab818b0ece01e42b78157027a062a0abc56f04b6023c03c821102ae089456981a100b605b44418b972252061c1d082b318fa084a0c3c56f00f2055c0b68b97030e0f4c894808f00b60b1c13f8660830f05b402d8c29030e46fa12dc08f0ade4c546884157811e01e42b7877303161dac63c866727dd023e2b7808f13c6568c112856f00f22b4c047878523b6062410881570316072462487e48393016c0c3c02b04b6505a0abc1a12a620b82047c56f0342055c0b68ac5030e023c3bf83a1073a0a8c7a8408f830e01e40ab816d158a06841fd87630ede072473a808f074238bc09e408f811e28020e4c76f0ec6055c0c3805b02da2b140d083fb06ee021c0e48a0107421ffc4d541c9834207241cc4187830e055c1bb816d158a3d4415595a327dd09f65c78a0309be2e520f1c4af14f1061e2b7815702da2b141bb81870efe46fc0e4c2a30579061e11280790342055c02d856f15a60dd41bb915f11c205b456281870dc215ec7808462830f06841ed8c070c8207940f082e30b8e4dfa0abc3750ade089403c8ad302ae061c60341578ade01e41d8815502ae4acc1bb8375044a2b4c0d081c917c2078c1d087ff0af6097c72e41e3827a07243b78377057a0a9436b41c986ee016c16381a98ade4f6a09ec3770fc901e609e814300f20ddc0b481e3158901e60a1813d0ade06841fd822500b6076c00d85dd106601e439d8735255e31f43c3407987f606842ee878b039208942b7813d0286076c04390e3130e016c58c801b106609f4604814505be06a45cb8cd500f106a60d4929d0dce1bac63e87828bbb15bc75042df8f0a476c8ea81a884fb08941fd81a10ade04f40a181db0392022c0478a991d41076e2ee8de08393051409e856f034207743748cb719620b7c65c81db03ba050c0a2813d03420fec11280e304fa07246f04cb980b60b0a16fc1a105be0e6265bc143027a15bc0d083fb044a016c39d90e713ba01540718b191cee4abc8ed91be9963209c658839d21d635fa658ccd523b513563af82c68563134c15884d485c30b841d04ca1a16a432c28e8f9e8cab565c32a4c7986ee31e2647c209041a3a02119c23308310efe1df8f9e990719cc8aa937c98ab3704621c30922ed30d682b8f27206a41647c393b920a930be090833b1bf20082384c25f0c221c224a1c3f312850a0630b86bb05012bc6578906698231ecc4744c039e220b025f6c6db1b352f9640d835f28652f561f9859d12871e542eb8942971b209c9534b8b840e24841af850496eb080c9424551803e005413e8d52813302642a8834696d30c0c1998e6296cf06cc3df4b65896a37ca596c367241905d60ba8b2c9667016c09e80b0965b016c756449982b21262589c05b05812c068e1902e95df470c0404ae58a762c821a4c7f5105e0d22474d32706fa22a447483cc8f83) (ReplayFast.packedGroup 6 0x119495481b10aa601b432484bf0976399c32e8e970b9a120c3cf86170de60dc43928c9719f22cf45f28c7088cb083418d831d062a00142fc843303624aa47338d06886721440d98b6120e508362fc92a906360c741818315041a17e41b88e751cce12fc25d85cd122e47ac3df8a9120a1104e015846487f7187c83843db9eb21ecc7ab420d841a025425d420d8416188c015820d0c22184c53d84d90d6219a43be8464841b12fc25d8585041a082c311802b193e29ec6188e9f0cee10cc23283670aca374a16dd0971ff2304479f41ef9e8606cc833419d833a162432b90e4829306cc01481110dba0df48d4813881ef131c3fd909e8057060c16d802b005e091430491c306ce49140028315063a016c1b8816d02fa081470c81ef01ee1f9415e86b30426354c4e18149034a0e9c5bd8c670a462f0a0f7c3710fca0af4359805b02da00ac0be802f040a3864122860906ce491418a831d063601c4954842701ee354c0d28a91104207ba07bc20501ed0b6e8e19315062a0c7418d89c105b60dd4835906f20e61d2c5cd43cd8d1e1a144ea888c85b70c548e18205005600bc122860900b605b40be8e1920a203de92a83fa805700bc12291c3262a001418a8303063a0c6c17482db01ee060c0be816d020a182c3048071040a38e41e68bef10ea06c401593470b7a142429485470f120a8c20989c1085a148c1ed90bc8827186c09a8ec910e2473c49d89910826156c3a59073085b402414790ca8827409c85f906b217a1b7489f43db851e400207bc2db020a0b6c04d802f048a182c304931500ba0c54181831b06960dc40b6807102fa081471c83cd17de21d40668e53253e4d1c2de85090a8e03a43f292a71022280c07b8b86879b38e4588821885b70dc49f78315063600bc18e830323860914038817d084e05b495484bb097e471415e89b522ce173474b811b004107c67308e0717bd00168e1800506363e7a0f2ce8922d504361959242800b0c6c00281e523863c12002d1c3000a0c7418d865f08261ecc08681f11f3a3e5425486c70bea25dc0c180091d7d07c618d83db0636001422a83cd063a197c209810d062a0c0c17481f123d61f7c48b8e9c800b0c6c00291c305b64c547ce43db89523e5216dc31b063a0c54209865f0f6607948e185f71f320c0c7ba842d079a0434174876f13122634888892512e24c9c7b5867f012e0b6c2fa849724164f347cb89bf129d0b6e18d86c71f29001618d800523863afa002c42d079a079418e831b0cbe104c3d9810d0c3e0c0c174849f23863e5407984a903e2025c0028707249600241ed89230b150026079802510aa2184031800922ad001625489891322263442f8971000a0b6c34d85fb1b2d17de0f487d912da31ec56844f3a79a245c8f5449f86360c0c8e18f74885b0f340f2831d0636197c20987b3021a187c18182e90c021b7478187e90d3625d44b9885310be258c24f85f71eea00f4314842d1ef61d2c7bf845f08a23af47bb80250086018c0798f78885b11742168ebd1efa3de40dc935e893f1804086831d0636197c30f84130f660c0c0f286dd1e061fa434d897510be0f347ba803d0c5210b47be8f790a3e06e47bd935f08ba3af21e6c31d0636197c18191c312020c6c0f291c3103e0c7432f84130f66043430f82e9079a1c1c4c689710d3619c47c943cd86360c7432f84130f6607948e1881f021a187c1818f051eea3e4c7ca9105047a107433880ff0986454c4ba8f910c56217c9a28ebf030611645968fcf0c623e720f8cf75070e3daa0f2d37122da079401a831d0636197c20987b3021a187c18182e9093e07c43c18f75047a1b74390808b1db245ac064806d0c1206c4708837b180e0f3457f89cd175a239434184f28e431b743d9861f05d23e4c7b5896706fa0e6c456896f13121c84abb41f1893e07c418e831b0cbe104c3d9810d05d224b47b5838711c124b601a830322d639845c9860927d6384224fc035063a0c6c32f8413021a0c541748497093e1654470838712ae24b47b7495785d20c7418d865f021a104c24b81e511c21b7411e8315093e528469787b30c3e3e4c7ca841d0ce24ccc363915312e62bec4b1864f0e0124b602d912c91c30c6c1818f74870f1ecc30f8673070e25bc1cdd111117e0e6a37bc37d0ded127e24b81e5063a0c6c32f84130f66043418a8303093e3e74086831d0636197c20987b306060ba447089018dba3dd2470c61f0d3625cc4b189cd1396454c380864f15fd127e33586710ce63e947d18f6d0d8e022c69e8e11175a01b495390e112790e6e36e890083e307c40f29371096d07c618a831d03ca0c6c209810d26e21f6432f87b3093e2e4a0f2c1e50736023401a8315063645ac06280c90c1243940f844b1806a2e0a1cdc303062a0794287808d0fc60e6c2588035063a0c6c32f84130f660434470837d22d603245c086090b7e45c2470cdf31ed512c618d830303ca37cc7ba41e586360c0c2588f75063a12cc258831b11c207948b68ba083cb238418e831b0cbe1b7418a84b30fb212c424b84130f66043418182e90c923e6c7ca86c70bea25bc88888bf03ca3dac339890083cb19fc69e8e11175a245c79581e491c30c5418e84b30fb20c6c32f84130f6604345ce48b58c52436a44bc61f14c21c1a287c67f1aae384218cc41b0631104e18a831b059d))) (q (q (ReplayFast.packedGroup 6 0x35c31881390b42127c43741a7964243bc294832b2ab1049e09d87b3016a00ac001846708da12cc00e8497000a0c0c174834b0246049c4b38451034e408c8128fe70d8e147436d828f112d069e20e87b30c3a1bdc7fe8fff0d8e14740d3937688a33fec810828f070d049e8b586090c3a19d473e8e1105360dec266812721323b9c2288fc8899b408c76a8fb708a31b1c44841278ce2107411e86dd0e7a19f200ec003013604ec05a84970056001418a8303063a0c6c174801d26e2186c86090c7205612cc3d9846d08ce427437b90050cea048c7e9828501ae001a00ed06f096a4202001c0b5062a000c00e8127085b470c8374127800a02d40d991c31e950076001801d2386049a209c523075b009c4044373865643ba093c005036600ac75b83031e3e049c09d861d016a0c54174841308ce3c340d2c36721dd00760018127027602d40158005062a470c1b98edf003a3cc2093c315024e470c83841278636470c1df4003a386000a042d38f0cf9000e0018005062a3cc405a906f20e200ac76f83730276007623390670d8e03cc8e88fbd261a0a6c8ee86751fe5000e002802b06e60c7405a861b0276125c18182e900063c7c7a58eb71e9a357c7a487b30eea1dec7a285231e8e12ec2338f430a761b1c042850b26ca474400e88231e19000e002802b027602d4181831d06360ba40d28ef1218640b425d811106e6186c24b846d08ce42ac079842d0f56049c09c800310de0ed445f867c824f0814650857d0a7614242858613003e049c1d68778885b08143ba90b50afa14ec284850b0c26007c0938495075b13344ed41a5800a00ac1b9831d016a186c09d849706060c6c174834b0f6606947198eef20561dec8548523075902be149867100fe46b435580ae834b0a4c18e80b50c36125c002802b06e604ec3d981f72772081418184bb08da119c25f853f1dd63b4457a857d0a7613340c0899c827702d424b8005062a0c0c18e8b010b12009c8e1861b027641cc86490cb1e9e06cc4559009215a1b1c0798e230a8d04ee01a831d016a470c1818b0100560c54233858b0276165c25b808d08a21ad42cb87d920e61edc33a9009085a069499644518276162c18e80b52386162418a8597096e1f6430d9073219242b47eb87b70d8e099c448829b0fbe10b457f413b8b160c7405a91c30c36162418a813b12de41cc86490ad218a1b1c25990a1266610b433a8e7d151e3f5a09dc58b016a470c015846708da0c7430d858906062c0418a911121f641cc86490c50966428420e867108a2402427590b70a762c8409d44eb917e0c0c18e8b01047a0ba436f84eb111a0cac31890ef1fad048e29d916b040a182c28491fd0b7a16040918e070161162e8e1831d2195162618e802b23863bca2a3c6751fad0dfe4ba91cf0a4a04d2077c6c70f66009c30e81110ef6149409987b310de21cc45f89710cfa0dec1be84970d2619ac3388e111ff612cc80140858222009c09980ef0dba044411e86c70f66009c30e886f10e621c48e788bf12e220ec4c8867d0d261c041f9838106fa0dfc2fd86030ce219b43a287492762257c02f8085106914fe25d80270c3a0ba43d98497052607dc29f90231ffa04442a38da7118d151e33e837b23d514fe3638ed326bd136676f8989131a25c42fa86930526220c2fd86031d6e127e0458d96875b40ac36e87b31c62187c149935f10b2217443088bf12c625dc1d68d1f0e0246b42fa83810e5620643ad866d12b51196149935e88a30a3c1be808304f10da63d986dd0e0e26241b4898c834f08f436d81130c3a26244c688bf124a22344b88d1f0cfa13ec0d386310c5a1a4c3ca87af116d08b6088935681af1b7411e8005036e0c7405a861b092e00ac06b8eed1dd23bc47778eb709661b1c3d986311dce1074338888d12de1a4a06bc6dd000a04440db831d016a186c0d8830306360ba4013804101ae430c86383bf096618c4133909f0b42107404594a31b2e03aca1740d7800a06dc18e80b50c3606c424b802b062a0c0c18d82e90f66104c8608f4b0966427420e86710dee401404594a322d6035c30386090c161f6c144837b122e0eb468c9151117e18cc85d8989212a4ddc11690b288271ecc36e8111047a06dc24b863104ce104c0f790a70966426420e867111920ecc8a944138f661b1c9d8896512d20da645f89710cfa0ecc2fa42758d8e08f420d80430c5e19d47f986731906222c464827500210b66294853b2642425a106c879026504ee7eb93e51cf9001e11e877b0dba001c01387071de23b9c7778963098e19c476886050c6219d476340b58c4645ac174831b063a0c54002802b041a114422a82d9138241cc09d8e67097e0dcc95491d31cea173474b857120d2044c05a42d986e20834228831d02760c5431d84550c4600ac181831b22d6399c25f84bb06d2245c16c92050baa507c0ff85f30b990da625f8e6706d2297c1d843758dba49921b9c02906e90da61d589bf25523a5a09dc20d0c761154311802b000a0c54181831d06360ba4334874306e60da4534845121de104c075853f22d6497423287a5027511964e08464827704ec6274465a0e63b7c1fd802720323ef498d80411a85104e10686230c7639c4334420d8c4645ac10643db87b63cd2106d1c304190dd60138eb6841b0834209831d06060c5431185f906ea) (ReplayFast.packedGroup 6 0xc7401e813700020014003802701ae000c18a830305d2048a09bc05b026e000c01a8205018a022404389da826f0014003858b0002035c001831506060c7405a8df3004e0ba48b6812382223d3c0d98293026621bc439911110b64c9c80484f32142319c9a1403f83664d7a015cdf32195000618a831d000200f4839400185d20c5400280d7000e00ac01e86dd004e044418e831b007e048c837813708aa2704932813910e221345378000826f0c54002800301ae001c015803d034a418c09b803f004e044418184f30086106c04d90511fe6092442c935f20cd04de1748315000a035c003802b007a069401f8027022241941068911270604dc83184c320cd04de01e831505d2001406b800700560fec0d29065022200fc013823d083a01fc106891127061b74338888b0d52264c091906f1bfa0c7418d842f08aa27048358707263649949c087ad0e8e1bac0208634824700fc1748315000a000c06b8007005600f41fd81a501361b740138111045a41ac57890670d8e0b7c7de82750246418c836930d075e0a6c28e91dd20d23fcc29d813b164100fe18a802b007a026c5788315007a0014015809b007e07ba000c32b000100fe1748315000a035c003802b007a0754837802702220c7418d80f303ee27048358137220e21c4195884d00030004031824f007e55847de41f78056001c0798315000a000c06b803d03aa41bc0138111047a1154831841b0086018c425884f106a092448e807f1fe6139c722906483ab0c5401e82e9000a035c003802b07f6069436e80270222419c07986c7207613b47de891904ea22fc83183731a3d069601e831520e100ae18a802b1e764dc418a907100570c5401580031be60752091c61f004e14943d888088057000c6f9802b0362187c06b86dd000e000c00283151e6241bc01a812324fa0c5400181f70ce63cc401a8205000a001c01380d7022208f483281a51f7a191c19b80c7020e43c20fbcf31024e3fca091c61f0dba009c088823d1e6241bc09181270ce63fca091cf3120c600d420d80430c5e2224421807b019100ae0fb81230ce6187c06b86dd000a001c0138111047a000c015831505d20dfc23887750ef614942918df320d641bc228906c88e30c54002802b0006035c0038027024619cc0fb837f0c3e1b74088823d0f6200f4837906708da41b436383af0a3a1146834853b003a419459081a51f790ebe0028007004e035c088802b062a0ba49328139065621c4877883b1f7a45041d7437f9be6119a0fbc0031be60c540ead16d1e61069620e80831179048e0028007004e035c08882e9024604e443788bf0cfa0dec01e83151e6207947f941238006001418a85250a4614746f9906d20d608147988ff320d245ac76c81270c12182c6ca87f0800f00ac00380031be63bc2003c0031be600ac18a8edf01ae000c015800505d2048c2c4861f0f66001c6f98eb703660a4c08188e90a4a3b44776813b1d6a02bc7734007800a162406b800300560c5400381b1036e37cc77681271da2220c3fd84b11dcd001e2c487b30246035c0158005062a0ba49b88205000e06947688883034f0df404241a5806a000c18a830322d63b640f281270c1239841ce81d521c236543ff857e800f1ecc30f80d7000600ac002831506060ba47768525098e3b448b6850f000d049e01a87028247000c015831d024637cc779412386360c740158003024e035c00282e90c3e1ecc0818122824f37cca8341238f66187c18e802b0606333c06b800505d2131c3838989117e19f41bd812323863ada091c02b03ca4dc47684103805206cc3bd40d7800600ac18180d7000637cc0028027024e040c181831d1602000c18a901922da048c0d98f1e827715f49e641278606040c001902d0c46485a091c7b30c3e3c7c6a5829303ee02bc7f384f32041040e181831d0006001418a81230fb2049c6f98b012052406481185250f6a040a091c3030006048c093cdf32059048e181831d1602000c0158005062a187c05a8df3040a40ac76a901920461b1c3d984670246408424d8671015e1a4c78f8973006a45ac4b181f10c164ddc10082110a863a9c81241239be640642798fe7051e19ccabb897512e6217c4b1895526ee3c7c812808d09d103bea508d2e81af37cc76a40b5805611b401ec03d0006445a00ec50b003e13a2001c13b016a00ac002831506060c7417480030a4a00748e1861b20e23bc481687b5036e009c3bd401da386000ca24813b00061ec430f80050a4a02d424b802b062a0c0c174801d036e035c08886dd0ef626dc0138ee91dde1b1c26c40d785d20c0c18a8005005602d409d80030b2e007406b84b7011a1ec430f8497204640ac3638d910d260a3c3358fe7050e19d414d84cc81af06dc1bf401da0de406436e89b71312263445f89710cfa0dec3d8861f0b2e125c83384b70d8e1a4c33991eb1fe5000e09d80b50056001418a830305d2000c00e861d01ae03bc9b8901920da08f436e84b308da119c83390650d8e1074338812320d214740d38fbd228211c2077d071096a420a06bc00326e2049c8618303205200ac776813b003a000c04d80b5000a0ba423390a701de035c0d28fd0824f04ec00e861d0006026c05a802b000a0c0c18e831b05d212cc2368467024e427c778902d083a009c08886dd0246328485a81a71faa)) (q (ReplayFast.packedGroup 6 0x322054c6c10c921d0c40c86691b0618ec06d86a1083e02d203dc2e9000a035c000802b003a188c04186c1001e001c30f87b30826009c09186490dba044411e800306964ddc3808743103237cc334847b245e18ac31d80b51b0602a403d866d0d861a947ec8d4f211d02a630f83810cde346203dc0b50c3e1b7411e80db1bde2314302867100f602a2064c31d063645b4064407b808608f406d8def118e240c421843b087a01ec26087290922386ca0d40db87ea1caca0d40b588361074054c0b51ff1003e3d9861f0dba0a3c1be86730cfa0e6c4618989114e1c0413c8743001e19a43158d18810700ac00080d705d2020c1478673073607da041c03d05d2001406b80070056187c00087b30826009c091801d0c921b740888003063a0c6c1a5808322da032422a80a903660a4c9dc80af010a0fcc1c080b5008604cc4378873239e20dc45f88e712e2264468f83cf0d2a1c0440d85fb0cda1caca0d85d90bb610fa05ad093211a04ec84840a9803a0ba418d831d000a000c06b80010056001c30f87b3082645b40648455040a009c09181111e923cfc05a81b10ef621440548f410ce204cc30f86dd047a21bc45f83191a3e043478640c98c3e040c7a340b5803a45b4000802b01ae00140038003062a0c0c18e831b08aa1ecc30f802705d202d43bd836922fe2bdc14540b5840a1ecc28e80c9027602d48bf85d1122e0692064c4330e0a428c149935f09523b4a05aca77294204ec8bf80b50b96245c33c83a6816b52842f385e50b6e0e4c0f682b881070814174800501ae001c01380010056048c30f8003062a0c7418d900301063c549dc80af02063ffc7fd857d0152172c2e885e5294229dc3e040a980060c5418d8a39033a276a041d16d003b035c01586dd00020014003802700060ba4054801d0c3e1ecc041812301ee032405a877b0e0e06c44c48127117e2494801867d0766036c44b866b12ce45c4046920b0ae207ac7ff40db8d8e3ff2064c7b30c3e1b74147837d0ce619f41cd88c312de262445386950e0209e4325800f1a3102d605a81b10152000c3cd40b581b60014015851d016a020c174800701ae000400e8205004e048c05480350006042c7ff90030292398406380c9010e45ac3058e07020e12920a4c0db01060014015851d1ffe081405480350006052410881f0829302a405a8205006a1fc4305824482171ecc14781a681b70014015851d016a020c003801d01ee08140548003062a0c0c18d81271db207948b5806d044e0684603941f19d2181c2ef8bcb01b6099c72787f1066e3f3207bc2e9000a035c0038027000200ac00e812301061ecc30f80f70216454485d41238f66187c29281b70ef5042e041800100560074054803501ae000c0028205218203dc33e88bf13124ddc859916b03e2182c1008211094903de04180a90002035c1bd837d03ca4012041d371015100760549371063a186c05480d700561b74003823d0006001418d82e9218e08b485e81390cfa231c46280f71d0a3284041810b011a007490590970cd618bc20d860482170014003802701ae044411e909f083a210c02080431faa2b9484b408386360c74650802b000a3a1406b81390cfa231c48182e9000e08b485e8003001e01ec08581cd0106425c31793bb1a3219ac2399347213d020e00183150606007429d909f0a8a020c1ce812281ef001401580d7015204e433e88bf063a186c000800700060ba407b41398002035c1bd837d0247079480340f7806a1b74013811110de262409c8707036206dc1e581272186401c5c180f68153035c01586dd000200140038027022208f4001831d05d200f430d81231e9a06cc86380a9029204e4803886f106e075484b841b008618bc9dd9381111a1304239869d213d075600280010366001c01382e901ae044409c8871109a00ac1ba832b21de42ac7ea80f30082099c03240a982460ba4002800301ae001c000802b007a0c74863822d217a3d340d98027022208f418d8e85194207541069097003a14ec84f841d21562c848bf80f31faa02a402093fc841b0ba47a68e85194207540d98027022208f420d80430cb220fa0eacecd00fe04ec84f4123863a00f430d80d7005600040038003000a0c6c174812302063d1c1168f4a82071ecc0d98293020623a4057852312da26fc84d813b2001048e000802b0f660c7401e861b01ae000c002831b05d2048c7a581b30526040c47480af247e2e84802813b2139048e000802b0f660c7401e861b01ae001c0018005062a0ba409181d51e2a3bec1be8673073602144b795770d8e07ba0eac7b3004e04440d982932772040c47485251ffe400c0ea8ffb015f128c05741d58dba08f42be801d05b60754294850b0a12007c309849283ab18bc20d83c1264201ec47e8dd50925007629d801c82470c7401e861b03aa048a0fbc96f2aed075617480050056000414987b301ae06cc042837b0dba001c0138111047a000c18a830309e619d4998829b03aa010431882671d0e271c4498425111e01eca8841d59ade02bc7e44123800200ac18e803d0c36035c36e8005000e08f4001831b05d2048c29288511e9204ec7a0841d0ce207544458d1910920dec003867526624f9478641d58c5e18c479f8ae51e19048e3d983ac8057000c18e8123005506961b883a6826f0a3c1498f1a8247) (q (ReplayFast.packedGroup 6 0x1c9c6d8402589de168c10f84e113ae31842b592210786304c3fa85eb259a03b4014811323ae2d2c012814f197500fea8b92d9253e016c4f78a43148a290402f8a3d25e2288c535804500b6291401f89ee80bf16d43c6403f80b600fa022c5a30f22066411088f511de22144758979182606fc2cf85790ed247a4089868d03f1010696c929f00b6125c02f89ef148a29044e28a0700821a9c06a92f10f1a288c53585970b6a08849518a3d11ea23b45a585eb259a22148c4868d18260a7414f8029021e01146e7405faa2e4b6494f8031092e4bc43c692210b2e16d4408806300be2b3c5668aa114fa2b4456484e104461a9c3c88ab9086e2b1c3948a6512b20d7c60d405f80c648843fa88112a2e00c410f805f18ee33fc5e08d0119ea1384032928f08160eac15f83552062308a032ccc5086e33b43948199166a1a9c068821f11ea23b447581fd231225648db8795132a15dc5a1852d0ca62f9202fc21f00c648843f987f51022545c018805f19e231bc5dd8cf309c24a8c06886a7197a23c447688ef086e234c4cd918912f233948db872904e20d6c9878bf1187e40c460e835502a20cbc42382c92929017e10f8063244220442b5823103321e4402f89df177a31cc06883c30bd64a8c9668b3516ae2d2c07988f111ea23bc096814d113a23ac4bc81890b3e15e43f7834b1b622cfc135863104dd018e1f883f71769017e2708791043e48843fa88112a2e00c402f8bbf176e2ed421b83c325464b345dc88ed0d8634ea02fc7910332087c06886a700be0eac15f83c320623184606843712ba31b202fc0d10332087c02f8cc313c231d421b928f0bd64b345ab8b4b19d623d404e810f029e23ac012859e80bf1a9c06887910332087c2b5823100be21f447689a9037a4a8c8f4812d18c22f6421b8b0b18da2574606405f8d4e03443c891891282211c4ac91b7131e167c2bc87290e5646d402281151216054a020d2d900b628cc52285f1147a1e4402084371475010602d8a41140e1a9c1fb92d9148a545c5218813253e27bc018872912b223b4978803fa546288a01ec4050f7500ae515892f0f7d009e00091ca804b107403f85c8803b12bc26b4011a69e0cc2003c001048d001601280050342001c0088bc5221600048e58243147231249ff8803042500160089007000e41c400091cb1e9a0a340089007000e41c41a580010006442c012802b007a40b48b78027007e0e0c86590b50db63e7c0898ca1036208ec863807d00524d74002886f10e6473c87d892510b6264427d80a72682033c85e81831de2017c078801d11ae2c0a01fcca1179d00f60158011200e001c838800106fa472c7fa8b5a804b442c0089007000e41c40008024804f0004013402ba2163e7c003907100020bbc0ec902d004f36ec00b9410804b472c7a683bf10ed00761958333072d004600091cb000e41c400190c7001e3bc433a910b0486090498092791faa0efc30c8609002a076414d82670512296c448925b18921b0411382c6801f00048bb4007800e510c77882050006431c000910b0486090493c8f9f0c1251945af80150536451c144902d06f60bcc33e822d118242f44498da31faa0ab44ed4007800e510c778400799023d340038003218e0094007809f00223d447ea829b0082099c6d1889910a60192007c00f1faa00466408f4d000e06c41028001221620047a88e631f3e0aa419c81b50f8e430a007cc811e9a009476680070006431c00080410c62099c8858f5115ce271c7cf829b025e1092003c00722163e7a003d443000e40b46408f4d0052000c86380011de2003c12182410c12182ca328015002e0a24179837b045a19f485e88c7239e240c89b90b505b247f2007cef119023b34003902d022232047a68029040a000c863800127e2181ca328f5105e61b7414d800f1faa398c19c8051066e0aa419592651d0a075c3e38800801f0104318826713921092003cc811e9a00a400190c70002510c12182411de218243058b5f1006519400a8017200e3b347ea82e305ca08ec020863104ce0cac1bd8253113222544a988a71ea20a6c4e7827b0c0647944218491092a044c24b8571216a15f48618e850b5d001685a8ca1083e044c9c04003a25e0006174831d062a001406b8111000e0004015801d0022000c0d983b70cfa231c8e789bb001e116c8b683da801f0004001800f003a0c6c8b683be8007003c00e802b000a001c01380d702220ba4001803d212e115485e85231376441c9f38871065604e442690ef1e9a3f5402090ab01e6018a001c0031be600748b680070086106c008800f00560004002802701ae044411e8003062a0c0c7a6803f106a20fc42c88c50cfa0ed485580f3014d00fe7a68ecd00fe13cc84f4011800637cc007801d005600040028007004e035c088823d00060c54181831b05d245b41df8f4d007e13cc33a909f1faa107403f8041270200442918905217a115484b864d215500fe803837d010a0a348b68efa801f00f406b8001000a00ac03d8989117e19f41c08d1f131a25c44c8885f239e0ba400e862301061b0400780070c3e1ecc209802702461b74088823d00060c54181834b015202d43be86690c5645b406483cd007e07bc099403f81fe00fc2798f4081933c547fe81b308c902d6174800501ae0004015801d000e187c3d984130006) (ReplayFast.packedGroup 6 0x4ce46ae851b157210dc56340699be600dc6c285db00d2039455f8cbf026206cc5f583231a7d039625780370c4a039422084d31b721b946e840e5895e039435c842b006e18942eb85d91a06073c3728dd103c501a601b85d70bb216d4034843719ca547c6ae85170ad6328a034c0370bb6175c2ec8abd197a15ac663813103662fa469f815b046201a200ec01d1be600dc31285db0bae176425785bd0b8610ac6688d032b622a4c9728eb0803b007401b832303d101fe2558d68803b06c46c2801d19460da46b98df308ba351424b81b9129a20dc03f844f1ab106e601b85d70b6216bc3d5851b03710da601b8df3095e16f42e3844f1496170c2ed85d70bb233446dc8d02803b36146b280370bae0da46b984f91aba00745258d631ad227442e39173094632b21b4cd850a420da46a2845f1aee17641b689390ab10db641b934908a635621b4c5530b2e017459441b99496357208fd1b1006d01fe2ed85d92b0100de01b807f1aca2d946c140379b0601fc6b28d73023e35a45978629006e446c86d84972b0a358a08fcb2f00fe35942928d85010b016c0ba407f965e17646b4861f023e35cc6c1862900fe3614042851f1946116c227845d1aee35646a28c63233635b2042cb2f1ad2047c6b987b11b0601fc6c2862924ce176c2eb8d811a7e1f640dc8cc519ea110c568407f9b0635c4292807f1ac61ec425585b312a225cc4d68d47012e19fc4a98991036a00a430f89b70ef618046a0808527aa34fa08fcb2f1ad20da46ae811f1946176c6c1801d089e358c22d8d59270635dcad98908823f360c1b48d5d0bb6176400e8d630ce2128c9c1890d223a24fc4b780851a7e047c6c285230aae1d3c0038d6c823f047c8d243699b060da46b1836d2b0635ca1b6c4ab0b590da66c185db27062434484884111fa13dc28a8ca308b635dc22793491ab101fe03f85db0bae1284ac385d7094256221adc38924610d5603b80711b5e37fa198c6210ee219a2059c0b30e390cbe4fd87e4863b088c5f2431b9016020218acdf301010c0e0de808085d7302c58942e38ad60b720cfc013003635820abce75033e055a16fd2a90fc90b7602d915b1a510b6e757824e85b3050c0b380a8857f056c11280a910ae460a02fc45508b6017c23080808573450c6cf8ea0856309c414a42ad80aa06da059c0b3008b2084022429f832e0e1214ec9ed15561384559428ba5c2483c269867903d508161028e2a84f7081438441db840a076a0c3c205030d09e61028c2e84eb08146ed426f840a1fb2135c20514b9094e1028a74849f08141dc4093840a024a124c205094908ee10287f8845b08141b64227840a317a10dc20507290866102853c841b08147d341fd840a12720fcc2050ee507de1028e4e8157081405541f1840a39320f6c205188907ae102867a8243081409041e5840a3a9a0ecc2050e65075e10287b883ab08147d841c7840a196a0dfc2050f8d06f61028e1e836f08147c64055840a01520d3c2051cad06961028c2a833b081431f418d840a161a0c4c20513b5054e102854e829f0814495414d840a21120a4c205107104ee102880e827308144e94137840a4432099c2050f1504be10286d8824f08142ff4123840a178a025c2050095046610284bc822f081408c4115840a086a089c2050431043e35192a1195233ba086c05b2945042e6ef80ff8642000420c40f785d62c02047c05b011e32343c0408f80b63234102805b1492023c388870b0d762c4a047c76d011d03c607b80f1086103de07b924d01fe03c4a08801723cd041e37487e481ef03dc374836f0e6a016c26a80f1225d03fe08380f70dd20dbc39a805b09aa1cec07b86e90e6a016c91580fe820f493416e80f12ab5040e016890e81ff31a416340f781e21cec07f882b01ee201c1c5810305524aac225916928b903de117882b02b249341b787ff01ee15bc5694103840a08bc415873b06de201c1c582a92556071c05540ff81e21cd407f8079086241fa07fc0f108620f9a07bc20521e63a8a078c1590e6a03c48c586e881e31cd41b78e370fc9036e54887bf173e100a06bca89161d035617782f10cbd033e102843481931c3c38b8616816b08142c7865a815308141128e12814f056400c409d844a109a042c2932359020e000832880f700049414065a0f20af2031d0790fbe0ac202fc6b120f23a32022c205031901063148d9e807f08141508391057a103c208872f015500c609b900f051a3d7a012d2a925e200fc020951725b24a7c0128acf159a2a84568881309c2088c55c878d2a7617c42cb8ac715921ca4018840b06be2992018cad10f222a841f8803111da25643618a73259d009601f92d9004a31dc67f881d09c233143c685f10b2e33d40cc8b35173900960128045254631ca022c03f004a4a8c02281c317090116012803f008a138402f85f1254631ba012c03f043e0104a8b82310062125c47888f511da23bc49988d3133622144bc8025008a2054270805f20f217c43ed86bd085e31bc67984810f1a15aca9d844507e20f0c2cb8ce501da1ca41ad8bf1161a2c2c60e835502a20cbc42385390dbe4e6c08b8197124d017e02f8cbc808b017c678402591de25e447a88eb110a23b4a8b805b006206643c885a30b3e5364aae846f0fb6285c409802513be31cc66083f107861fbc2628bd312b2))))) (q (q (q (ReplayFast.packedGroup 6 0xe34112819f16160b8c0d882e900b600040c58b75057e470c12284030b2649143058aa50e3605cc10b813507c607241094217844a11d45ba805b07ba072410b41358c360c941908b99026a33ec8279045209641347dc886f0d0e107c36d82390a91077e06a82f3059d07160e2865f059e0bc47bf41c5838a406c17d8b00838b0bbc53f41a7860a0ae20a5c2f1070d050686c89d90571030e1498b66816f01b401a80b7018a021ca0b8e65239600040a58c5922d6084c30380c304bd03f662c83c8816f45b48e58001039607148b5860b0c0e01b40ba91cb034e294404191c3029602dc930800118b245b401a91b32a36050404082832a6203f46b582e681fb03f46d941d3834608d20a0c225006a05bc8b5860702ea294404191c3016e125c000807108ae15940108db304be380c28680f5028212cc61c850720662e648458280838b052c8e58001006a07120d3d3712396052c18483d703a6077c01a806d288e54cc05b800118b206c4174916d02ea45ac15e86070c32182414481c5034e2bbc22b827f057a49848d98b8d068a30e213fc3211d2604d47dc903f1fda4134809904f10de19cc36e8318834f0a9c02a81a68297472c000916d006a01b406380b128160304734837f010e052c15b916b2386181c13f8081037a08bc168c137009d052e8b68afd239645b41c99371006a01b406080870162031ca05837f1cd244b48e5800105d245b40ba814b14a245ac15e82130c36181c359825f05a214ac06d82cf296e05fc4e0804f1cde14a4837906b0ab624fc49d896b13161954ae5907280170bb4005437f8d622cda18cc23906310c5e1bf8ab683b3076418b44058e6e108a1c6c0010719100e001857a87f7188c917424983fe1cba049c20b01250846108824887ef1004541426b8c4209aa076c21f01d908b611692fa812707fc0494249840209220a7cb6b067a053a18dc24723b208bc15b8d4922ee0c6a051c0a300ee314c1d043f3813e28bc3468a3087e313fc5c843db85c62d3a1e7c8250a064b5c3e943cd812e15a206bc0d714d90e760f4839c83b7118408e41c5816e37fc11281c51666076a1e0d15924621ce469c43bf8b8a2c7c55342218442088c4f442578c0e183c12b8e46877310a423140738cba01ca1d9c6d3006d09d613a8b0c874f2c6401083a722410ebe02d8d8c875b4a9447143aba5fa0e9e04a8112873b1bbc075439b9ab6326a1cbc8170eba1ef205dc0bb28410e5678b91b88727375c697422b88fe27da005c8bf21f60cb41328def001608aa1c6c02f0072062a1c5d10f2011033e067847a870b0564a0740a380e201dc6c340a18142028c3df4383992e2a8a1c0cc0b054223721bfc2f705ea197a1bace2520910d663bb876506b1053e08a838d029d0dce02d84dc86db2d442d28b3c86ab390c9e44335920e287419a4353873e3b0a1a6c0b1225a354a1a1c56723f90d0604f8295234222ca19ac9ff144e0d4c5104329897645fc07542d985b20272190d1c31f090a7615e8f331805096602d8d0c83bb159472541c7869a174a0b3c64700b2069a0b1c1150b061ea20a5c06d02ea472c5288328828b44f4226864306850476750845b0101040e3e187c9022903f6009801b1d6637d2075c10301d62abc07e816301fa1d0c5318c89156604740758aaf0e5244e44d188f702960474695814482c71554556411d823a052e54f92f11561047608e80fc81d72ac4aca80ea828b016c4f641339c020cd2037c68d1b8900f640a806f133600f43aa89b10fd653aa037c81512fe26bc03740eb81fa03ac54f40fd81fa2ad2075cab10ac2456c075811d86be298a075c11d258e017402d89ed01d610dc555411d886e016c4f68ab3069634ac479898115560a745a08a6281fb545c55840eb8446034c07580fd22f2344c3f08863156a245426484ce81d71304075829d02074aa455840e583fe3092028cc9b182e32ca00cc01906d2491200cc04d02f2039400c8133054e05e402680e5003204cc0bb816300a10066026817902ee059c02d801903b90396026802d02f205dc0b3822f02060514072801906aa38146f3808707a6079a081c17702ce0134081811d0682096208ec04d005a05e40bb822f023a0a9c0e3411d805a007c0a5817702060c8411784190fea4af49224103861e040a028c04d005a05dc02d8051054e181c308864504b21264901814304ea021c08e836d0d7e300a1b6c145130e1cfa08ec611023a08bc623805b06da07760ee8c0286db173435f8c510fad04ce0168b070266447c0d58baa86d308bc0ac8de283cb0e2c19b417383ca26fa05ac17301690d6608a879f03d50d3687685cc864740247ff851d1ed508c619f8112808b011438e41f18de238720f1c54103e105ae373830d0e3d05a60b4816702d63a8200ec01d10f5073e3e587c5022906e638787171ba1050e704834481cb050c05440ad815a0394078835915da0d34574411f80aa097a072cae716ba02b41a980f116b1030e0ac80a880ff1fcc410929c80d338ec8a640378c4204ec30b401d806e189c8b5811f1aca360c6c2801d00d235946b981b501ca00dc2ed85d70bb206e403f8abd1576157c061407f9aca35cc0da85d9086e01fc55741b9836a01fc55840e5806e18942ed85d70bb210ac0728abf15b22b5423e84490ca103966b980370c4a176c2ec952f25b2) (ReplayFast.packedGroup 6 0x1ba41fd862322da09cc884808308f613d4a748669002e18e40118067058208cc92e94dd0fe60d4a033c2d505660b9c1018c5117f5008e31186e90cd218e4315931500063a848848023002a1154a7491c308f609cc8b691bd07f64954143828900c60ad4624850315ee07740f980670ba60e72033cfd905361ba423d877902560494128889910a6019a0f9d07d03e623fc5eb83cb1c1e41ca0eec1dd09ba1de4a83871483bb3b847608ef701863ae20b0cae301aa2c0417d8f74825f1154031412b9d42115483c9109002a040489782730106470c8b682b31a2a0a245a2821b104a1de461a812504c63bdc7708ef91d823ae49dc8ef4824b3f047878fdd1ece3f6c9dc8fde823b363422a907882333bfc04695148203000c004857a81c3088c501407386ea0c8201bc6a50849002602d80370ee2188422d800908aa040499c806315ea01cc25b85c70b7602c44f2407388b6002401b805b0ee21884080933908aa018c57a808b0dca19fc90280730c720382080c45508b6002401b810104a612dc25f80631b79040632e81010c260492080c65d08b60024230805b006e1dc431080731b4a481468a84b7045a1c6408c85c70506487c097811c808b04ac64f400988aa016c01b87710c4200241298331060a18e425b84bf011a0402004c03716aa1dc436980450daa07f401b805b0cba04946e587990d0211840b08119027607745c483d9223e4aa43d586c1092e165c25987cf03f210746e0800883f330cc79881f9170e2a8c04f8a2483f347841af8a6710362be44fe8b1b1669073e1c98c708013413482185f512ee002479241618ee21b4c36a81fd0cba049408c813b008a11840bd812f8302448c0ee410181c237c409340e18c6e11ec16082c720f219e424a403788aa15ac07081cf02c207e42e985cb0f861f242be84db025e00dc06486b1020107e607081f90ee24e147f7812504a507e622a80e1039e41e415e8b3b033a094a0e7c1cf02c3058422d916d22fd073e0fc81cf149907e60fc80e104a6016c2b5816108c2116c3b880c7146a085ca8a82b7171507e634e8a4d039e03842b58ec500b6116c0638f070f7e46c40f78f94839f0384129865d0ee216fc21540679fb2019a070c0e1060a197407087710855038602d80e11be2116c0b084fd2572197406383e308460492070c56b00b6058422d87710c42073c41283310c6e038427e86390e8219e404681ea839f15ac02d816108aa116c3b8847b09fa0b1483c84dd23021d020b5c9830f9e46f20b0c1f908aa1dc4214856b039e016c0b08b8b20f2017c162416188661dc4214805b0ad610d40fc846108b618840708081072a0adc0b583df23e605846ec41cf80b615ac21a8433085207e4230842701c20adc10b40e1904a1dc422a8621066218dc26e86391ca2073c070828a884f10a42b5843303f211543b886210dea10c4198863708f613d426e8639084d10c62a9864900be10c41034435886610a40fc87710aa61bd432482530f9e017c2b5806d1e22081c5c5843088671dc4182865d08574e14092442988560c1421583310c721dc427a847b0c4218dc0fc84550ad6016c214442b83f211543b885530dea4aa4036834b0c9210ac103819d086328b45148920885741e40ce82bc88531374213d079058a134c33c86e0884b206436741f9884e3724212834b0ee2118422d916d23620e7412986c10da61b5404081f9008a19d43d583111e0e17d44b7911120ce408c7fe93271e85109e6e48425069611848b691b11dae38a4075442588b628d482144238ee24c0a20fc08111aa102a20ecea108b63b6a1ffce0117450d3e07882c685971a9436642278d4e553a078d51707fe01e462080f1183e2cf41ff80792a9603c4160841d17e60ddc77180792a9603c4117834f059645dc6b3822720290ffe565951707fe33ec2b7911f06ee47c21ffd51707fd107606c871487ff104c51f8b99043e027c2b983ff197d055e771815687ff08bc1bb856f0dd203c41608ea111ba039c06c807707fd104e1718cf688173b8c90344098fba1f9c367409d9dc602721d9d0fb055742a47e58da31dd107a60f482aa84171b0c96941258daa0eca08bc20b03fe045c0928082870f056c1c34405993610149788c56880b016c2008c9b25520b1a1f8d53b05790b66038807705b10f5e771840887931f6c15e43bf854e277408f4031877e00c479e41a59fd20a34790419d801e067441783710486090400191c500263c4c0ea419d9be60dc48e5910b001e067400185e8833b003c001882f045e3c4ca8d86d7033a1ab42358565089e2a0400d8a7b03490c1e1839394861b0c348e343bf806215721d8c2e316990036771800c80d73b8c035439399f20d7c59e42538c4204041298304870f3b8c1d8436d86da15bc2bd436d8ade164c3c243458512354a18cc0412195059606d91cd02c90c5e215840524490c163b88fef06610bc62b2850c85df16ac5fa42c385c62e92140c40f058509fe18b8a1e84730efc332423589160fc210bd1c301022ddc8c291088393091c8bb8a4f0101068e0e4821722e62cf40e4821722e6165c2cc8b4903463b8c59591cb1585085e10b81c906da016c2cb84ad058d085e2dc836c8393125c0e488b914ca16ac5a141c98392169c97b8b3c83934bdc53341b180b607fc104876b2439067e1b38db2826b)) (q (ReplayFast.packedGroup 6 0x16c4f9417580b628920a9c05b14ad052e02d8a12827b1b748898d1e826b188c334412b82021e1a094d24f088e149a08cc19d1e22447c18d4111967a33e4638831d147d04160ac803f06b6054a079c15900da102a071c4b71b8612fa070c6f90e5215549d240d7aa26415a067c56f015d01b60369176815f199c4d340ad9e260192053cb87174e2e645d4938911e2266c37c875716e101b607180cf18b24aa4036807100ee02b470280a701ae154c22e8461037a4bf48d989fb033e20840848ba9170e2e9c5cc80e114061be494b8b6f2719029e03b82251dc6007c07180a718b24aa4036827d0d6202bc91480f308c2116423a8b7881e746cc15e915901b102b62b280ac81bf125c06f40ad9dc601c405640e3819e029c62c806d1dc601c403b8e0501c646cc15e915901fa084c5ba8553057a4aa461c80f281fb01dc0388e05054606f406b40f3857211740de82a301df02dc4b040e388c2035a06fc06d02325004a8a40d79dc604d2067c82700da4c5407e40a798b2013415e82a7014e05bc01780a8814f013462c82bd014e4912063c96d064902d661e8404805b00b405a407380e61012061c8a304ed02ee17480ba817b4c0c13740b9a3863d0a049c0e7139e024c4ee40b1aa0e03cc42840af9c765002056cb75057d028609e836c80ff016c1a7407d9e561acc15b86d72a3634bc0c182a1054e119c323918d066e00040c1950705761acc14d856500fe1adc61680df038e0b3c833907103ee1c148ee832280cf24a485d404385260692014c2e9193100862b783da803f470c005c05b0016007c6a48f94803f00847a180290016028416382c10536007c2019109225e4c541078455002a0f4477490232156423c11e81110836010c0338ffd054a0a245ee80ce80cf01f41f48276803f02b4821800b1b9242b417c80a105820a6c163840100423d0c01490a9192a187400f8ee904d20f6c8fd836318fe423c46d90ef0765007e0058dc9215a42a430e80ad192a410c17c80a1058e103c16080211e8600a46cf852f22ee00bc62190ab0c12182c1e883df2046019c0b780af003e0db422b85fd046a41e43bc90a2815f187417c829b01c6044c7208ffd052209dc3df88a9036a258c8538bed1a6e428a033c12d00ce2a9498e83da8043002c05680a122da00d4a99805b02ea3e548e58245058e0b04303860b07ba103c49e80b1018e2dcc0a687db004205bc02b83b88043325485690a920863ba4750826918ba0f6c1a190a2801702b4821800b1e8645b485480211f2a05d40828ee904d246c464a90670142472c1ed90ab190e30dc2ef80bd06a900860058f4322da42a401a80ad2086028409680af1dd245dc0828dc701060b1c64a86e907b609947e59245009a0cec1698021045e0532057c0ad2086002c7a1916d215209a402e812d006a3a8412293352396182c8568c95010631741ed90a302520d0a005d0ab20ce0a4c056904303e602e40578f9504e628dc06e91b12152325430c9023215a1b743d987011312444400593271f960a0c7fe40af815a410c83381f3052602e404d812d018607a406b8ee91b8e42b404180af2772426441490a281af04b4056805d1c5102e60569043225e45dc57390a904d23ba2056c001221642ac51a91cb0482090c7ca90ad1e86005400b86090c1602b405c906703d202bc9dc80c32132428c74d920a8173028426f40ad8002472c7a180b92155028605b8f43014242ac05680b985260a448338ffd081a0772056c0a1146a42b40078ee922163e5400190a9015a3f2c133800100da2b9c17d9067081a04ac57c40ad8142000412186070482004c8858f95146a42b40078ee9000642ac05b8f430cea4edc5278ffd20463cac14881bf03be2d8a050c0b71e86410c05081011b8e372498091b121523ba4040906706223e5413482830366408c7fe837d051a2bac5e287be814342b482180b70d8242ac0c780a1213245fc06b80ad229e0af40e4896f18b222fc3df80b903de419c7ca87b304e603ba06bc0b7014245fc25d90ab20863d0c03682911ffa19d40409315053a46cc3af82b701ad028685590ad208602dc7a180a10296419c6a48f95005202b41488ffd23d619d41518389071e3f2c57790231b7e06f485240ada08642b40a590671a923e5417c82b7215602b418490230dba04440fc91b30ebe4af408441f9853602dc7a19109262a004c57782830c7a097c7fe832b059a09da0a5c2b7215642b482180b71e860e8c14987b3015a03bc8848273262a004c7ca808315de030c31e825f0676102a077d1b30ebe03bc64a8bae8143063c85590ad208602dc7a186c10fbe0af40e48ffd25e2316414886730f7e028434b896f117e02e483381ef02963e5406e9022817335241848f952046347c195832d01723f2a050c0b71e86125c05084fd03f239b483341f9a15642b405b8f4300da0e8c06187b31f2a281413980ee83e70bdc17a90ad23623e520dfc1bf00ba3d44001829b0556229413b41bf825a017404d8b6920460bcc08886dd23c60dec000840d1ea2000c73183e707ca0aa419c8d2f037e1f3428941dd857a0a6c0008241002a090c30491c32602442c00181dd0cea2d7c144837b215a3e5402e902305e6044448d88c111260aaa0eec00f23863ba2095c0031e5d0496288821480cf429485685231f29008e89793150006) (q (ReplayFast.packedGroup 6 0xcc00f80cf059a081c40d805d03923244069872304f9061e7508033003e4aa406782cd02934aa418a8df30066007c0528565249e0b1c23386630cba235400482730816141c74a86d50da615140a4919d007e0ef2093c01f014a02dc6f988f8814b00cc052812682c305846554127803e4aa413e40a5803e470c0c38033149a466409380150036024404a9335048a442430391b3014a4aa413a81bd009e475c163857d12d9029600081cb2386007c05b808104ba0adc0524127806646640008a4d030e470ca5e84910c1e18243d18245146e0b84009838d04ba097c15b818f001206040e38083067a049a0e3c0012386071c75585ef1645071e00f80b7059a25820c7c60f0c12091400991c300020b8412e82b71b3e007c05b81cb014b3cac1668dc108ce0c24052418780661a720c0c63d2212188c00a835881c32d1c59283db01c22d420a2ccf9167a31c40da831d0e52339a07ec44f21de020204bc09708cd03be06380c081bf024407440cb811e032a02ac2c500aa08c413040a5828a43ba04bc565249d015e0c08d9d209a025c7f6800b005e4c541228241266a412c30c904f0d8e015c95480b700da037c01981cb01de3c949be8af9174e09f44b7864f097e12ec88886ff04ee411414d82bd023227e202bc00b209a4c5482586c7005e09143038241012e3fb416187e5162625841479033081e083c621821507a20efc17b9145246203647dc90411dfe053454e8057207d025e005802f01fa3c94826829d1b3e45dc98a82a30c12412c363818f05861f9414981872066025c1ef820f09760294194418faa2a4aa48d9806d0066063c15f827c831f182430384bb15ea025c2a68a7b037a013a07ec10d053a03f48bb41879e4a41344b0829305120f448194181808236720bec2e91bbd05de28c8f53080902ae05582ad216227720b2c2df18b5058604882048197041ca9e80cb1af905563f292a917b5053ea28808080e7129c039413397e62f245fe8c6517f1041e04794a1029e04cc083414f8dd2023c72d87990f2e24c43f24133826634ba047c101029e05840a781550ec2023a0b0c763011d055638988fa829f1c2c3888da507fe34ba084c10905b104f6179813c82533b8c714405980b204a20a3c6f503bd036e30480da827f3b8c73a4139833a3c42095c3e1104a45ea08ac1e3022901d61db8074821f1e7c398410982ee061a052c0a505e9036e309822a818f3b8c38640ad843602b205ac2691d6d02b60c782e681470aa40a740939b561d447aa407d881a421a035c0cf00d5017e415812a80a3115c83c403b8066007c1458779087100ce01980510076056c2b283f10da22fdc0ce915c80a31ac408c8d2f057a338422a840280774aa401986b1088a00ec028805f2366546c789807d0316359c8d585691ca2113c0408d510d32080411281c70316487412f8f23257a05941788591021e41b203ec0010146017c78982bd19c2113c0c0951b0d621b5c95480331b1232641bc8093123e0ccc94e82410486005c30591fd00fa05845f9409381260d22051c05f00760144034c00708d9017e01d8051000600cc02f40518066003c028845922ba46aa028c00f00da01dc0198d892366546c78982bd19c21f6c22b84530572039499a824100a2020c03280db20d501969d482d71955014603b9335057a01741d1914918860fac83f827101461a4415a8109018e08742cb834080771ac4222813f00ee014459b8155015a067401d8c93015100ee09f8051015a067403286b1027e00ec02892a900d102b63588553255200cc5ba806d235600ec034c4532375014609f92a91b121ac403480ad016a01440368e20816b04fc05686b100d201dc9548033088a06740be816d074e324c09c80a91c4e173c27e80b4815b114c22f80ac827f154c019818b000e154c201846c80bf017c0c5403b9c764512019c0331be600ea019c03b1b120c6c4168821105e0c2c01986b1088a0dfc09f824680770c6c41688211dc600ec78491ba8077362418d882d104220bc18580331dc61ac40a391190075051e77185d2807746c43588445063620b441084fd028e3624417830b00661fd43c7803b20d9051e771823880773b8c1dd8c4f027e361c71f84051632334c9fa86ec80673b8c019803b028e46ec11c85d30e3a13f428083bb21090c2e18d882f10421fcc35884451dc60fbc1f5813f161a051c1858d8716320f341d0431b8d6209cc36b405b80b61c94093430589760eac53d418f8446063a088c6bb0565016e02d8110853b016c14e411d80b6047217bc05b16e503c602d80f08503016c140422180b6088217ac05b07e50b9e02d838285ab016c1a642cf80b61852015c05b00550b3602d8b8a8427016c109404980b60122163c05b07350b1602d877e8583016c40642bf80b6279a15ac05b06690aae02d89ea851b016c8ef420780b6081a145c05b0a090a1e02d940a8507016c5f3426f80b62f5a131c05b1419094e02d88fe84a3016c38a423d80b63cda11ac05b127908ce02d8cae845b016c734421b80b6325a10ac05b288d083e02d852e8407016c83e40c580b60312060c05b018103a602d80e883fb016c50741f980b6286a0fbc05b142107ce02d8a1483df016c52a41e980b6291a0eec05b14a5072602d8a2c837f016c4fe41b580b628fa0d9c05b1415067e02d89e8831f) (ReplayFast.packedGroup 6 0x5fc2b5814d0182025c04182f1162a02bc005401f803e01442b580ac813b007c2b580cf00a3014401f404580760f84412812b008a165453b94a103ae07ac2228015011a0272022c03b02560f8459d8229008a341490787970192036445a80bf1dc6038c7168b2681b3041c44f85e1063e4b8a064c3e125c2483c0958825045235340ec81e6817b0004731407994e207ca02fc07901b1012e1b7873500be3682024c7db007d0116022911f00750116080803f0f9e1f2402285bb009212bc47d87c3011e4c0c236832f00961af409d811506d634d2025c49500360752024c8fb008a12bc23340458202012c047804526061f243e78049019212446f980bd11f6132a064c489019e046a022c70f0e2e012c2be8049064e37cc188811b019e06e4243810304d603243218467005e011208dcdf30015012e024804b0b961f243e780011bee00ea025c08f26061f3c70a9171009204fc2e54049809205ac01d4049800617042db87c30f920b742f380490e2e1c3c025848f065e00fc1b283808023004409a40a180220282011c01100450466008811c81e3004407841118022104a03fc01100fd043e00883b082130044140410580220b0a07ec01107f503ce00884d081d3004416040e180220fda06fc01104dd033e0088372818700441d740b78022098a058c01104a502be0088250815b004411940a780220aba04cc01129d1025e008820e812b004426f40938022080a048c0111a1502060088ada80f7004468b407780220772036c011180101960088c4a80a70044690404f8022348a025c011279a024404a811303ca0444589404980221f242db85c1011e0b742f387c326063854246907b02260794175403f80222c4a01dc0110fc900ce2b7818a802300440198821023227ea019c03b033a00ec15b821723860264008803b105e1b5c3568033016e00fc0ff8209060900fe01d8099016e12ec008882f0dae1abc15b8033045e01c406f81bd05a100ee0088f2d013202dc8e184bf097601b42e68585090a3a5c01d8011236600cc21c804b0ade013c1a5803f012e06f41538048809f012c2b7855300da026405b91c3097e3a5c00891b3087212ec2e68585090a02b4019804f012e05e40b78cab037a046c02482a70546456462a80a6809f012c2b7855300da026405b91c3097e3a5c00891b3087212ec2e68585090a00eca8d8033030606240bd846700a603a4153844d05463fbc1808cd7159605140da8b9914e639ea025c06d013202dc8e184bf1d2e00448d98439007600cc2368463009e01c423b86070c221b2438c803f00f6004405b806d12fa0ae45658cf903d2024c04f8b98807f00448d9834b22b2303a01dc03f0102026405b91c3097e12ec00891b300da3a5c2e68b3d00761214025846d137e01dc0389259161a050c0d3404b80da026405b91c3097e3a5c00891b3007e020421c84bb0b9a16140198b3d07b6186c24b86c100ca025c0bc817f009606f414288510a0e037c3a6829b05460c64061838a812f0044019814e80cb00fc8e18099003e2cf403680b7097e3a5c0c1817b016206fa01dc099016e12ec03684bf0b9a12142418011236600ec66c403f813202dc8e184bf0976004403680330b9a161401f8d2d0d5e15bc057846d009e057c0b0403f8066026459e806d016e470c25f85cd1d2e00448d98fef0872013c032803f02b2025a032c71d1fde026405b91c3097601b425f85cd090a00cc59e80112366013c01f80971fee0d9c1a382d3249e32ac233403f8e3a026405b84bf09760044a8d91b3206200fc186830700ca03f4233403f813202dc25f84bb0b0a120c48b90f7274200fc92a8302812f01b405683a918720382040c1a90023000c320801080b74fd4909873711b1004695486670c92026405b84bb097e0044201855308c209cc2b28009012e016c2be808080b70044201855308c2026413985650012025c36986d5016e12fc95486670c9201b42e6820d1e2e141c02d40978da61b5404c80b709764aa4333865d0cc6007c0e78097019e03cc10680b081e7199c95481bf03de0d7c0ba40cf8f3e120c1fe40818a0e0512008c099016e12fc25d92a90cba198c036882f02320adc09c822f0fbe17343698485021e1614091912500220fb40ed808108ea32aa04bd2a90cce30e2036d1c3012e000c0364097813201b405b84bb006612fc2de9415012e033c2368467033a08941eb8171075625240298212819f02dc036807700e2364c04e4097813201b405b84bb0066025c0268225021205b41d582a701d1025e019809708d901b60368ea1019e119c07980fc819f01b420f40a59e3a47747f240998132001c0528553019e003c23640bd827602f4083955a814b029405b81051be645fa082c099020a209c0a44105a552072404c834b033a05949548cb3020a1594111938911de25e4478899b016e063c65a8125070e510c0ab4125824a03aa082d2a9194a02640ce92a9024e32d44108104831f208404c8149833a0412093c099033a05941a592970df21012092c3c3024a1012082c9fb019f000c04cc0b7003e029404c91c311f10266019801f024e4bc414582b7105e02940a480cf040e0d5c60a822f0272041410b8159016e01dc03884e5075a1b5c33180988293061c0a48ea0830f017402b4127830e4aa403680b7014a049c6f9832902ca)))) (q (q (ReplayFast.packedGroup 6 0x2d140178287021a08d4116825f073e021c3ff82b3007d00be8e58027168a45ac3038035001e08a40d0953f023e1fdc01f8551018d00b61b88004801b138c40a85ab07960bbc4c289b325150016002800d00590076394855529010036200803a8013003c7504005807600340028bb10dd200ba002c00d003a30145b18005069601b400481f30d4e03444dc9273143225ec5e88a85231237dc0d091b70fe6244a017c297001a2d8c036801d180a1a34002834b001207cc58486610d9625ec117815911be10643fa9159257a0a9c15082c9022606440178bd1158a4fb454281c317f900be1da92d0801b0014006802f16121984771844b00160da2017c00d16c6103c036801d180a1a3440a8005001207cc5428079043e070c96d857317fa2ec45f5943101ce2c2408981590cc100361d18b6300da0074602800903e600345e883d300f200cc017400d80822d8c0368009003a30149398bb106f60fb43c983a303e601b4004800516c600746028033005e026c1a5804b001a017c2cb82cb17d501060058b6300da002400e8c0500661a3477b402f805e03e2019c005069601742ee402f8d1a46bc432401d88022d8c002834b00da00240f98b3b104a2a1403c821f003a0e8c5828197005e15bc0478ea1172e1f4402e859710d100be00e8401160a2d8c20783a3161207cc002834b16762a1410f807900da002414b866106ae00bc07d80f9019a01744ee81b1017100be3298819032e219c431886510d6266c46f887f130a49fc0dd88330d96102409687eb053e0da409e85530ea50076002834b1a69001600e806d1612472c1238b6300764c040018241012a005401982970ca610b4002868d005e3c62019c01d06ee00ea017c3cf180900760178187003a062c2a9832100da2c2422580330aca2f2414b8bf917e6206432983a5134224d4396851d1136090a017c187003a062c2a9806d001207cc0aa8d2b161217b40198296803b07cc036801d02aa34ac479898106da0a5c40c80091612194c2f6917516822ec45f5953b0a610076036836d052e20647718187001208bca7c8bf90e522c24329801d0aa61d6c4cf8981006e45d45f58bb101ce08ea00ec1871d41002601780c30092002414b8045005e030c074804108fa01344a5856f003a002414b8041005e030c0268947117615bca9d94ef17622c241138bc8803b0ddc5fc80f1110e2ff4374804b00d60e8c5e48a8507ea054410f81990b3a03b400e404d80120a5c2b78009052e00bc02280c301d211f45fe846f080201442cd802f018603a423e8bfd08de002414b80450802014460287910aea01345f94051820e032c58285970335011602888f500b623ac022405b80a223b48c4802f0082030c00482970fb62ec4353898f04961cec5e4824d161101160178045150a002414b807f018603a4237847d17fa16742bb856f009901460178045150a0554004829725464a3c60283a3020d011601780c3008a0f22026c4ef09e212e45fc4045805e010406180e908fa2ff40aa822316c60114602859b0f2201ba020c1f3005f0024a8b8296801300bc2b58041001201340fb802f260a07e40d9868b0ad607f43a194690aaa4352026c02f001201340d98437016d0136017856100830024017930503f21d0c0fe94692a4a465c0cf82ab02aa16a4110956f0b6a0e5c0a5402f83e60026171800901d2030c94a803e80130b8c004874317e6030ca9d8bb101d211047d680db0aca056c3c7854b29de0c5c5848469100a016c5e48463049a02cc931400985c62ff406184e10e862fe40048401044614c45f984f1005e2d8c15e90790fb610bc2378533137a24dc54288f7008a34c4602402f89e21ca43a18945128e252c49988bb11ee14d4632853301c207ec2178d0920f21d9c41e8bb0801305541718bf917fa03a440c87430a622fcc27880090dea51a46028825005e140c5428bd10b3a250c34f86a70d861b141068bb1219e0464868400985c62fcc3a1853102aa2fe43948bfd01d22064004802f180a3064aab868d16c500be1f086e30b8e16543cb804525c612da004c2e317e61d0c298815517f21ca45fe8819150a16740178c05008200244d28943128a1b149f1400985c62fe45fe8bf309e21d0c298815517a2163428181f1219e00248688653161101061718bfd17f21d0c2988bf3150a00bc602872910321b1c361875317aa26845e8893518d604ca017c59d0e5220643a187ab18321c742e695571d4a082a016d2f102a900962b691968033125c3cd9036801f371c007800b004a4c5401d9197007e00bc122860b22ee0504020807119fa08bc88f8019005a039409b817302222e643468cfa804b002c16e80250016003c98a878507b600ec01f9315001e0104005805d00e20064016805700ce0994931402da2ee003c117847519fa00bc0b480ff005a39aa012c00b001e4c543c2803b232e33e200fc111015e0a0c01284048017007c01f845720f2367c304845d013a002c25d804d22ee00bc25f856b0c1605bc6e381790ade060c230856500e205fc9b28ecf136a2c540de8cab092a02bc151815d1a4e3c1c61a8b9b06ae2db2026c02f009a0a9c76781bc801700bc0b791771b8e00ec01f800b009a4914153817f168a06f4054814d035606bc10a8116801745dc00f8dc7005e05bc22e817908ae00fc83c818308c2) (ReplayFast.packedGroup 6 0x600080048027377c190400d8076000e2b5800d000615bc0294003806215ac0068021007e004c005801d003e1a3400191c3004e00ac22a827320f200640f7828d073100660058003005604043d58013003203c42d4904d21ba3a5c7944021843e15bc0f7401f801a00c42b5803f0026007c1d1802107be0f54002802f004a15bc0f78c4d0126336c0cb80d319f2183407d40258ade0a32010c56f1a49007e00680310ad600fc005801f013e009400280270041009601f800b078a006401380411c91008600c80010082158a00fc1ef020e054a00ec021001b00c42b5801f003a043c11e800c803b007c4098031079615ac01f85650032002c00e8005004a0444048807706e216a437c8ae1013e087c03a807b004e01940d687a70ac60f442108022804b1d0c01f80190d1a000401581010046442404c801108220f44184801504ae0b6c203401d87960d7437d801d0d1a194c01e401d8796044404880770b5204c400e809f1102070200fc0310ad6159400f8111009e01dc087911f013e087c00283c506ba04c437e82ff119e233444288b103762ffc0e08295032e01ec2cb827108f2019200fc0330ca600c42b5803f0aca004c0058553003e001488f8153013e087c01b80df19ba009401a403786e2006400589cf005e04bc1e88043085900d606f803719b9007e3298019078a0d7400b8035059e339c0da8729043e018489c801f0072266201ac1310dfa096c3ac401f86ba0f143298729227226844cc89a3133e221449a88af119622844c0829904da1a2434280350262007c01b8cbe806b06ec17e82ff03ea064c0ca86dd008e14da019c743006215ac2b280190016154c0df8b4716a208f404f8729223e2cf40028131078a1bf401990fd134222140e081bb0b2e065c2c68b1c8067447c1a58351089631ac1e0400d8d1a00fc0df809f001a070c2b98b3116924a5459c40318ad600fc2b280130032002c5338ad50ade2b74565803106960d741ab8005151a112c5a287a1246100c600980810ca620642a983a51342265c4cf893511a22604018803315be34d41ea802f016200dc55f40338d1a1be4015810120c100c6206837106d6001454694b91766319454b82c9122e2b62012c0d310d9005e03e8056802700d4009801700160dc40944017802600d400282292602090c6ef86090c1600cc51c81d103da0094018401387a60f7481c83dd000a0f4c2068411006a08a4024803f005e002c89782470216090c12086070c12182c0098015002e0b94022831308ce333429380ce808b011432f82ed1e063da41488f8080930f749804035804e00fa017c0192a4d009e01a8019004e0b543ff87f7050e01243ed937122da003c0ea4027804e003c00c803b239600bca9f87f7080d01260138035001e02340774043803200ac1498563006a022c077402f854a45ac045802f01ea010a022c2f901ed010e00c8609047e0d1200dc27f003500e64e788af056100ce0178c488007006404a8003000200141e38ee4805700647658edc803300cc01d82371062042c33a802b003246f451a8b69000200c40028025828e0094021901d05223f92012c1471e3a0bec7814019812a0024019803b004a03f48e1800f00321ff402c8466806700ac00c8ccb0066247c0228019007101160158019008a247c019c675006600ac00c8045808a3c1a019c019006600e601c80458ffa033a01cc02b003202e48e18dc9012a352406b803b007e45fc208840f00723eac00283dd057d00ce15080630722092415e8109014e104402a83f8805700ec117916b0c0e00fc01d91cb006a02148e1801900560efc0e6822c805712dc062879b01122b5a00cc019238600ec01f82a9054e00ac04684b3010a00d48b582f700661824114816703a500e615383090242028a015d1c3001e011401c87f504b203f4015804901ba4af2024c00f00b5011601f829b0076003c6a8840d146a2da488580011e0e00c40028147008a0bec0d282931e05011684380a5203900e601d800f00721e747314039807600e43ea40418202008a01cc03b07be103ca9f800f0032470c25f82e30b9a16142c180aa805743bc233401b8106001200cc019146a006c01d80192602189c99a83110026447c7f7938522c2097a00dc03b04b200648d88dc90099006601f82a90032100c0c080fc8033011401f82a7055200ec8e1800f008200e412082450002181c3048019081e352420883df07a200ac00d8e150226047c19f81628057389c543818d02260cfc08f401b857600ac0798177080a01cc0248f5a803300e4120800100761f5401d8039048200040228d511b8200c412286090c0e010401f82a70fea105c00c825504f24af200cc03b104a096420b80452386354412f811f0036385424993ed003203ac61d9050803300647a9874d153500e601f82a70076003c6a88013002a00e40258051082e016c731825f0106183c5f1827a80b7112c01d4051809600e401d804d801e112c11780bd0831012e01c8017002a004c0228041007e0aa401d91c3001e10342088ea10432112c9788e63036e0f7c3f18239057600ac0798f5a809302d40d14045811a00d40624041801e00ec0208d4907ba112c7314041801e04a401d8229007e0aa4013840d082a02f419c910b03b20782019c2f700762b5c8e5402fa2d600d48e5860707a2)) (q (ReplayFast.packedGroup 3 0x3a84305844b030a02ec108801d20be141c003400d807610341b64005807600b401d92f1000a00340044005802e100c01d8017020202840058023221203f404c8011082200540028639049d005e0048af9020a470c2b78ba70ca6005c5b883572095005e01d822f001e005c22587f50215005e007844b002e0062009c2e90025007e1748384800b00fc2038004803b0ba41b040199fee001200bc30f000900060078000800f2bcc0824001946a0d2c0008069001a00ec2b58af9000e10341748ddf0032005c1788cd71731005e0e2801701aa2c0417d8e8f04ce3af200bc01704ce3a447e3401980760004174836b1cc5) (q (ReplayFast.packedGroup 2 0x12001c03b000e000c004400785c60014006800900760284003800502fa002c225801d002600ec5d48b99167604c43df4007800a001c0068008800f0014003800d98420002003c03b001600140be80070f5608bc01481851b9a006c305801e800f00ec3d58005081e1034006800f1ae230846e68d7902fa) (ReplayFast.packedGroup 0 0x180011842)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33243 : (runProg 6 (evenMask 217) (s33243,get4 s33243 0) p33243).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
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
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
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
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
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
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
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
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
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
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h34 h48 h76 h82 h84 h86 h88 h100 h104 h106 h118
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s33243 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3255 127),(R Z7448 u34 34),(R u1 Z3 1)⟩,⟨(R u79 Z743 79),(R (R Z4792 u86 86) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1606,(R Z5581 u48 48),Z1606,Z1606⟩,⟨(R u49 Z2518 49),Z6499,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3454,Z7727,(R u1 Z212 1)⟩,⟨Z1065,Z5106,Z1065,Z1065⟩,⟨Z1901,Z5746,Z1901,Z1901⟩,⟨(R Z2750 u118 118),Z6655,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u88 Z382 88),Z3647,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1315,(R (R Z5218 u48 48) u84 84),Z1315,Z1315⟩,⟨Z2121,(R Z5852 u106 106),Z2121,Z2121⟩,⟨Z2987,Z6882,Z2987,Z2987⟩⟩,⟨⟨(R u76 Z610 76),Z3829,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1454,(R Z5362 u86 86),Z1454,Z1454⟩,⟨Z2328,Z6120,Z2328,Z2328⟩,⟨Z3119,(R Z7105 u118 118),Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R u127 Z3292 127),(R Z7589 u34 34),(R (R u65 Z34 65) u81 81)⟩,⟨(R u15 Z761 15),Z4836,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5636 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2569 113),(R (R Z6543 u34 34) u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨Z262,Z3515,(R Z7747 u34 34),Z262⟩,⟨(R u88 Z1156 88),(R Z5141 u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1933,(R Z5801 u106 106),Z1933,Z1933⟩,⟨(R u63 Z2808 63),(R Z6695 u118 118),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z446 65),Z3694,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u82 Z1331 82),(R Z5259 u84 84),(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨Z2149,(R Z5869 u48 48),Z2149,Z2149⟩,⟨(R Z3016 u106 106),(R Z6969 u118 118),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u79 Z647 79),Z3863,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1499,(R (R Z5408 u48 48) u86 86),Z1499,Z1499⟩,⟨Z2357,Z6159,Z2357,Z2357⟩,⟨(R u127 Z3163 127),(R Z7136 u34 34),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3324,(R Z7644 u34 34),(R u1 Z91 1)⟩,⟨(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R Z4886 u106 106),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86)⟩,⟨(R u100 Z1796 100),(R (R Z5689 u48 48) u106 106),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2633 113),(R Z6575 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3555,(R Z7763 u34 34),(R Z294 u86 86)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5169,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z1977,(R Z5820 u106 106),Z1977,Z1977⟩,⟨Z2859,(R Z6741 u104 104),Z2859,Z2859⟩⟩,⟨⟨Z491,Z3733,Z491,Z491⟩,⟨Z1388,(R (R Z5296 u84 84) u106 106),Z1388,Z1388⟩,⟨Z2223,(R Z5991 u34 34),Z2223,Z2223⟩,⟨Z3068,(R Z6993 u34 34),Z3068,Z3068⟩⟩,⟨⟨Z696,Z3885,Z696,Z696⟩,⟨Z1515,(R Z5493 u106 106),Z1515,Z1515⟩,⟨Z2388,(R Z6323 u104 104),Z2388,Z2388⟩,⟨Z3203,(R Z7346 u104 104),Z3203,Z3203⟩⟩⟩,⟨⟨⟨Z153,Z3380,(R Z7687 u118 118),Z153⟩,⟨(R Z969 u81 81),(R Z5062 u84 84),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u100 Z1864 100),(R Z5725 u106 106),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2684,Z6615,Z2684,Z2684⟩⟩,⟨⟨(R u79 Z341 79),Z3591,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1283 u81 81),Z5191,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2040,Z5836,Z2040,Z2040⟩,⟨(R u113 Z2940 113),(R Z6832 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z555 79),Z3774,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1415 u12 12),(R Z5334 u86 86),(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨(R u76 Z2275 76),(R Z6064 u34 34),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3100,Z7055,Z3100,Z3100⟩⟩,⟨⟨Z718,(R Z4665 u106 106),Z718,Z718⟩,⟨Z1542,(R Z5552 u106 106),Z1542,Z1542⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6443 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3234 63),Z7392,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3259 127),(R Z7452 u34 34),(R u1 Z8 1)⟩,⟨(R u79 Z747 79),Z4815,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1630 u24 24),Z5586,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2526 113),Z6512,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3460,Z7731,(R u65 Z225 65)⟩,⟨(R (R Z1074 u81 81) u86 86),Z5114,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z1912,Z5751,Z1912,Z1912⟩,⟨Z2766,Z6663,Z2766,Z2766⟩⟩,⟨⟨(R u88 Z396 88),Z3663,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u82 Z1319 82),(R (R Z5231 u48 48) u84 84),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R Z2130 u106 106),Z5856,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2991,Z6920,Z2991,Z2991⟩⟩,⟨⟨(R u76 Z614 76),Z3842,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1478,(R Z5371 u86 86),Z1478,Z1478⟩,⟨Z2339,Z6135,Z2339,Z2339⟩,⟨Z3123,Z7117,Z3123,Z3123⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 Z3296 127),(R Z7593 u34 34),(R u1 Z40 1)⟩,⟨(R u79 Z787 79),Z4858,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u100 Z1750 100),(R Z5643 u48 48),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z6551 u34 34),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩⟩,⟨⟨Z269,Z3522,(R (R Z7751 u34 34) u104 104),Z269⟩,⟨(R u88 Z1162 88),Z5147,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z1940,Z5805,Z1940,Z1940⟩,⟨(R u63 Z2823 63),(R Z6703 u118 118),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u65 Z452 65),Z3701,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1337,(R Z5267 u84 84),Z1337,Z1337⟩,⟨Z2189,Z5883,Z2189,Z2189⟩,⟨(R u63 Z3024 63),Z6977,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z658 79),Z3873,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1503,(R (R Z5414 u48 48) u86 86),Z1503,Z1503⟩,⟨Z2367,Z6168,Z2367,Z2367⟩,⟨Z3175,(R (R Z7156 u104 104) u118 118),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3328,(R Z7648 u34 34),(R u65 Z115 65)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u86 86),Z4891,(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨(R u100 Z1800 100),(R Z5698 u48 48),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2647,Z6587,Z2647,Z2647⟩⟩,⟨⟨(R Z298 u86 86),Z3561,(R Z7767 u34 34),(R Z298 u86 86)⟩,⟨Z1235,(R Z5173 u106 106),Z1235,Z1235⟩,⟨Z2002,(R Z5824 u48 48),Z2002,Z2002⟩,⟨(R Z2881 u24 24),Z6775,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z502,Z3739,Z502,Z502⟩,⟨Z1393,(R (R Z5303 u48 48) u84 84),Z1393,Z1393⟩,⟨Z2236,Z6008,Z2236,Z2236⟩,⟨Z3082,(R Z6997 u34 34),Z3082,Z3082⟩⟩,⟨⟨Z704,(R Z4199 u84 84),Z704,Z704⟩,⟨Z1519,(R Z5517 u48 48),Z1519,Z1519⟩,⟨(R Z2395 u106 106),Z6340,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3215,(R Z7354 u34 34),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3395,(R Z7691 u34 34),(R (R Z166 u12 12) u36 36)⟩,⟨Z990,(R Z5071 u84 84),Z990,Z990⟩,⟨(R u100 Z1868 100),Z5730,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R Z2695 u84 84),(R Z6623 u118 118),(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨Z349,Z3602,Z349,Z349⟩,⟨Z1288,(R (R Z5195 u84 84) u86 86),Z1288,Z1288⟩,⟨(R Z2054 u48 48),(R Z5840 u106 106),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u113 Z2952 113),(R (R Z6841 u34 34) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u76 Z594 76),Z3795,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1424,(R Z5341 u86 86),Z1424,Z1424⟩,⟨(R u100 Z2285 100),Z6079,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3107,Z7069,Z3107,Z3107⟩⟩,⟨⟨Z722,Z4754,Z722,Z722⟩,⟨Z1549,Z5561,Z1549,Z1549⟩,⟨Z2496,(R Z6455 u34 34),Z2496,Z2496⟩,⟨(R u63 Z3239 63),(R Z7421 u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3264,Z7567,(R u1 Z18 1)⟩,⟨(R u79 Z751 79),Z4820,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u88 Z1647 88),Z5606,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2531 113),Z6520,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3498,(R Z7735 u34 34),(R u65 Z233 65)⟩,⟨Z1086,Z5127,Z1086,Z1086⟩,⟨Z1920,(R Z5792 u48 48),Z1920,Z1920⟩,⟨Z2773,Z6672,Z2773,Z2773⟩⟩,⟨⟨(R u1 Z414 1),Z3670,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u82 Z1323 82),(R (R Z5240 u84 84) u106 106),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2135,Z5860,Z2135,Z2135⟩,⟨Z3002,Z6929,Z3002,Z3002⟩⟩,⟨⟨Z618,Z3848,Z618,Z618⟩,⟨Z1482,(R Z5388 u86 86),Z1482,Z1482⟩,⟨Z2344,(R Z6143 u104 104),Z2344,Z2344⟩,⟨(R u63 Z3127 63),(R Z7128 u34 34),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u127 Z3300 127),(R Z7617 u104 104),(R u65 Z65 65)⟩,⟨(R u79 (R u76 Z791 76) 79),Z4875,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1782,(R Z5656 u106 106),Z1782,Z1782⟩,⟨(R u49 Z2598 49),(R Z6557 u34 34),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z273,Z3531,(R Z7755 u34 34),Z273⟩,⟨Z1171,(R Z5161 u48 48),Z1171,Z1171⟩,⟨Z1957,(R Z5811 u48 48),Z1957,Z1957⟩,⟨(R u127 Z2840 127),Z6715,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z478,Z3710,Z478,Z478⟩,⟨Z1366,(R (R Z5281 u48 48) u84 84),Z1366,Z1366⟩,⟨Z2204,Z5911,Z2204,Z2204⟩,⟨(R u127 Z3049 127),(R Z6982 u34 34),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z671,Z3877,Z671,Z671⟩,⟨Z1507,(R Z5427 u48 48),Z1507,Z1507⟩,⟨(R Z2372 u48 48),(R Z6256 u34 34),(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨Z3194,(R Z7297 u34 34),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3355,(R Z7658 u118 118),(R u65 Z126 65)⟩,⟨Z940,Z4895,Z940,Z940⟩,⟨(R u100 Z1847 100),Z5706,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2660,(R Z6595 u118 118),Z2660,Z2660⟩⟩,⟨⟨(R u15 Z308 15),Z3572,(R Z7840 u118 118),(R u15 Z308 15)⟩,⟨Z1262,(R Z5177 u106 106),Z1262,Z1262⟩,⟨Z2022,(R Z5828 u48 48),Z2022,Z2022⟩,⟨(R Z2885 u24 24),(R Z6783 u34 34),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u15 Z531 15),Z3746,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1398,(R (R Z5309 u48 48) u84 84),Z1398,Z1398⟩,⟨Z2241,Z6020,Z2241,Z2241⟩,⟨Z3091,(R Z7018 u104 104),Z3091,Z3091⟩⟩,⟨⟨Z710,Z4415,Z710,Z710⟩,⟨Z1527,(R Z5528 u48 48),Z1527,Z1527⟩,⟨(R Z2399 u106 106),Z6407,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R Z3224 u118 118),(R Z7358 u34 34),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3413,(R (R Z7695 u34 34) u118 118),(R u100 (R u76 Z176 76) 100)⟩,⟨Z1023,(R Z5079 u86 86),Z1023,Z1023⟩,⟨Z1873,(R (R Z5734 u48 48) u106 106),Z1873,Z1873⟩,⟨(R u49 Z2706 49),(R Z6632 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z364,Z3616,Z364,Z364⟩,⟨Z1295,(R (R Z5200 u84 84) u86 86),Z1295,Z1295⟩,⟨Z2084,(R Z5844 u106 106),Z2084,Z2084⟩,⟨(R u113 Z2958 113),(R (R Z6846 u34 34) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u76 Z601 76),Z3813,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u76 Z1432 76),(R (R Z5348 u48 48) u86 86),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2295,Z6088,Z2295,Z2295⟩,⟨Z3111,Z7095,Z3111,Z3111⟩⟩,⟨⟨(R u15 Z728 15),Z4763,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5567 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2504 u104 104),(R Z6467 u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3247 63),(R Z7432 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u63 Z3269 63),(R Z7578 u34 34),(R u65 Z23 65)⟩,⟨(R u79 Z755 79),Z4824,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1655,Z5626,Z1655,Z1655⟩,⟨Z2541,(R Z6536 u34 34),Z2541,Z2541⟩⟩,⟨⟨Z244,Z3505,(R (R Z7741 u34 34) u104 104),Z244⟩,⟨(R (R Z1102 u18 18) u24 24),Z5135,(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z1926,(R Z5797 u106 106),Z1926,Z1926⟩,⟨Z2777,(R Z6683 u118 118),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z434 65),Z3689,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1327,(R (R Z5251 u84 84) u106 106),Z1327,Z1327⟩,⟨Z2142,(R Z5864 u48 48),Z2142,Z2142⟩,⟨(R Z3012 u106 106),Z6943,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z622 15),Z3859,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1494,(R (R (R Z5399 u48 48) u86 86) u106 106),Z1494,Z1494⟩,⟨Z2353,Z6151,Z2353,Z2353⟩,⟨(R u127 Z3152 127),(R Z7132 u34 34),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3319,Z7640,(R u82 (R u65 Z69 65) 82)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4879 u48 48),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1787 u36 36),Z5662,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2622 113),(R (R Z6564 u34 34) u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z284,Z3539,(R Z7759 u34 34),Z284⟩,⟨(R u88 Z1218 88),(R Z5165 u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z1972 u104 104),Z5816,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u127 Z2849 127),(R Z6724 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z484,Z3725,Z484,Z484⟩,⟨Z1376,(R (R Z5288 u48 48) u84 84),Z1376,Z1376⟩,⟨Z2215,Z5942,Z2215,Z2215⟩,⟨(R u127 Z3057 127),Z6989,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z691,Z3881,Z691,Z691⟩,⟨Z1511,(R Z5488 u106 106),Z1511,Z1511⟩,⟨Z2378,(R Z6287 u118 118),Z2378,Z2378⟩,⟨Z3198,(R Z7333 u34 34),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3372,(R Z7672 u104 104),(R u65 Z130 65)⟩,⟨(R (R Z964 u81 81) u84 84),(R (R Z5057 u84 84) u86 86),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u100 Z1854 100),Z5719,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2671 u36 36),Z6607,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u79 Z331 79),Z3579,(R Z7852 u118 118),(R u79 Z331 79)⟩,⟨Z1268,(R Z5183 u48 48),Z1268,Z1268⟩,⟨(R Z2028 u104 104),(R Z5832 u48 48),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2912,Z6817,Z2912,Z2912⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3765,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1405,(R Z5327 u86 86),Z1405,Z1405⟩,⟨(R (R (R Z2264 u12 12) u36 36) u48 48),Z6032,(R (R (R Z2264 u12 12) u36 36) u48 48),(R (R (R Z2264 u12 12) u36 36) u48 48)⟩,⟨Z3095,Z7030,Z3095,Z3095⟩⟩,⟨⟨Z714,(R Z4636 u48 48),Z714,Z714⟩,⟨Z1533,(R Z5535 u106 106),Z1533,Z1533⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6428,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3228 u118 118),(R Z7363 u104 104),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3420,Z7719,(R u100 (R u76 Z185 76) 100)⟩,⟨Z1048,(R Z5086 u86 86),Z1048,Z1048⟩,⟨Z1894,Z5738,Z1894,Z1894⟩,⟨(R u113 Z2739 113),(R Z6644 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z376 u24 24),Z3620,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1304,(R (R (R Z5204 u48 48) u84 84) u86 86),Z1304,Z1304⟩,⟨Z2105,(R (R Z5848 u48 48) u106 106),Z2105,Z2105⟩,⟨Z2977,(R Z6868 u104 104),Z2977,Z2977⟩⟩,⟨⟨(R u76 Z606 76),Z3823,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R Z1442 u84 84),(R Z5354 u86 86),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2318,(R Z6096 u118 118),Z2318,Z2318⟩,⟨Z3115,(R Z7100 u104 104),Z3115,Z3115⟩⟩,⟨⟨(R u15 Z734 15),(R Z4773 u84 84),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5573 u48 48),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2512 49),(R Z6488 u118 118),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3251 127),(R Z7444 u34 34),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3256 127),(R Z7449 u34 34),(R u1 Z4 1)⟩,⟨(R u79 Z744 79),(R (R Z4795 u48 48) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1627 u24 24),(R Z5582 u48 48),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2519 49),Z6504,(R u49 Z2519 49),(R u49 Z2519 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3455,(R Z7728 u118 118),(R u1 Z213 1)⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z5108 u106 106),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z1905,(R Z5747 u48 48),Z1905,Z1905⟩,⟨Z2756,Z6656,Z2756,Z2756⟩⟩,⟨⟨(R u88 Z385 88),Z3649,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u82 Z1316 82),(R Z5222 u84 84),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2122,(R Z5853 u48 48),Z2122,Z2122⟩,⟨Z2988,Z6888,Z2988,Z2988⟩⟩,⟨⟨(R u76 Z611 76),Z3830,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1455,(R Z5364 u86 86),Z1455,Z1455⟩,⟨Z2329,Z6127,Z2329,Z2329⟩,⟨Z3120,Z7107,Z3120,Z3120⟩⟩⟩,⟨⟨⟨Z35,(R u127 Z3293 127),(R (R Z7590 u34 34) u104 104),Z35⟩,⟨(R u15 Z766 15),(R Z4852 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5637 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R (R Z6544 u34 34) u104 104),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩⟩,⟨⟨Z263,Z3517,(R (R Z7748 u34 34) u104 104),Z263⟩,⟨(R u88 Z1158 88),(R Z5144 u48 48),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1934,Z5802,Z1934,Z1934⟩,⟨(R u63 Z2811 63),(R Z6696 u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z447 65),Z3696,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u82 Z1332 82),(R (R Z5261 u84 84) u106 106),(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨Z2152,(R Z5870 u48 48),Z2152,Z2152⟩,⟨(R Z3017 u106 106),Z6971,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u79 Z648 79),Z3864,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1500,(R Z5410 u86 86),Z1500,Z1500⟩,⟨Z2358,Z6160,Z2358,Z2358⟩,⟨(R u127 Z3164 127),(R Z7145 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3325,(R (R Z7645 u34 34) u104 104),(R u1 Z92 1)⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R Z4887 u106 106),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86)⟩,⟨(R u100 Z1797 100),(R Z5692 u106 106),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2634 113),Z6580,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z295,Z3557,(R (R Z7764 u34 34) u118 118),Z295⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5170,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z1978,(R Z5821 u106 106),Z1978,Z1978⟩,⟨Z2862,Z6764,Z2862,Z2862⟩⟩,⟨⟨(R u76 Z496 76),Z3735,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1389,(R (R Z5297 u84 84) u106 106),Z1389,Z1389⟩,⟨Z2224,(R Z5992 u34 34),Z2224,Z2224⟩,⟨Z3071,(R (R Z6994 u34 34) u104 104),Z3071,Z3071⟩⟩,⟨⟨Z697,Z3886,Z697,Z697⟩,⟨Z1516,(R Z5495 u48 48),Z1516,Z1516⟩,⟨Z2389,(R Z6324 u104 104),Z2389,Z2389⟩,⟨Z3209,Z7350,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3392,(R Z7688 u34 34),(R (R Z163 u12 12) u36 36)⟩,⟨Z978,(R Z5064 u84 84),Z978,Z978⟩,⟨(R (R u100 Z1865 100) u104 104),Z5726,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R u100 Z2685 100),Z6616,(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨(R u79 Z343 79),Z3595,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1285 u81 81),Z5192,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2046,Z5837,Z2046,Z2046⟩,⟨(R u113 Z2943 113),Z6836,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z556 79),Z3789,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1420 u12 12),(R (R Z5336 u48 48) u86 86),(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨(R u100 Z2276 100),Z6067,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3101,Z7057,Z3101,Z3101⟩⟩,⟨⟨Z719,(R Z4680 u48 48),Z719,Z719⟩,⟨Z1545,(R Z5555 u48 48),Z1545,Z1545⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6444 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3235 63),(R Z7395 u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3260 127),(R Z7471 u104 104),(R u1 Z9 1)⟩,⟨(R u79 Z748 79),Z4817,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1631 u24 24),Z5599,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2527 113),Z6515,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3463,(R Z7732 u118 118),(R u65 Z226 65)⟩,⟨(R Z1075 u81 81),Z5116,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z1917,Z5752,Z1917,Z1917⟩,⟨Z2767,Z6664,Z2767,Z2767⟩⟩,⟨⟨(R Z401 u104 104),Z3665,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1320,(R Z5233 u84 84),Z1320,Z1320⟩,⟨(R Z2131 u106 106),(R Z5857 u48 48),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2992,Z6921,Z2992,Z2992⟩⟩,⟨⟨(R u76 Z615 76),Z3843,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1479,(R Z5372 u86 86),Z1479,Z1479⟩,⟨Z2341,Z6136,Z2341,Z2341⟩,⟨Z3124,(R Z7118 u34 34),Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u127 Z3297 127),(R Z7594 u34 34),(R u65 Z62 65)⟩,⟨(R u79 Z788 79),(R Z4869 u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u100 Z1751 100),(R Z5648 u48 48),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2594,(R Z6552 u34 34),Z2594,Z2594⟩⟩,⟨⟨Z270,Z3524,(R (R (R Z7752 u34 34) u104 104) u118 118),Z270⟩,⟨(R u88 Z1165 88),Z5157,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z1944,Z5806,Z1944,Z1944⟩,⟨(R u63 Z2826 63),(R Z6704 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z455,Z3703,Z455,Z455⟩,⟨Z1341,(R Z5277 u84 84),Z1341,Z1341⟩,⟨Z2191,Z5895,Z2191,Z2191⟩,⟨(R u63 Z3025 63),Z6979,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z659 79),Z3874,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1504,(R Z5415 u86 86),Z1504,Z1504⟩,⟨Z2368,Z6251,Z2368,Z2368⟩,⟨Z3177,(R Z7157 u104 104),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3351,(R Z7649 u34 34),(R u65 Z116 65)⟩,⟨Z917,Z4892,Z917,Z917⟩,⟨Z1808,(R Z5702 u48 48),Z1808,Z1808⟩,⟨Z2652,Z6588,Z2652,Z2652⟩⟩,⟨⟨(R Z299 u86 86),Z3564,(R (R Z7768 u34 34) u118 118),(R Z299 u86 86)⟩,⟨Z1236,(R (R Z5174 u48 48) u106 106),Z1236,Z1236⟩,⟨Z2015,Z5825,Z2015,Z2015⟩,⟨(R Z2882 u24 24),(R Z6777 u118 118),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R Z510 u106 106),Z3741,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1394,(R Z5306 u84 84),Z1394,Z1394⟩,⟨Z2237,Z6011,Z2237,Z2237⟩,⟨Z3085,(R Z6998 u34 34),Z3085,Z3085⟩⟩,⟨⟨Z705,(R Z4309 u86 86),Z705,Z705⟩,⟨Z1520,Z5519,Z1520,Z1520⟩,⟨(R Z2396 u106 106),(R Z6343 u118 118),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3216,(R (R Z7355 u34 34) u104 104),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3397,(R Z7692 u34 34),(R (R Z167 u12 12) u36 36)⟩,⟨(R (R Z991 u18 18) u24 24),(R Z5072 u84 84),(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨(R (R u100 Z1869 100) u104 104),Z5731,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨Z2700,(R Z6624 u118 118),Z2700,Z2700⟩⟩,⟨⟨Z353,Z3613,Z353,Z353⟩,⟨Z1291,(R (R Z5196 u84 84) u86 86),Z1291,Z1291⟩,⟨(R (R Z2055 u36 36) u48 48),(R Z5841 u106 106),(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨(R u113 Z2953 113),(R Z6842 u34 34),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u76 Z595 76),Z3797,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u76 Z1426 76),(R Z5343 u86 86),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u100 (R u76 Z2286 76) 100),Z6080,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨Z3108,(R Z7072 u34 34),Z3108,Z3108⟩⟩,⟨⟨Z723,Z4757,Z723,Z723⟩,⟨(R Z1550 u86 86),(R Z5562 u48 48),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R Z2501 u104 104),(R Z6456 u34 34),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u63 Z3241 63),Z7423,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 Z3265 63),(R Z7568 u34 34),(R u65 Z19 65)⟩,⟨(R u79 Z752 79),Z4821,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u88 Z1649 88),Z5619,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2534 113),(R Z6528 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3500,(R Z7737 u34 34),(R u65 Z237 65)⟩,⟨Z1096,Z5129,Z1096,Z1096⟩,⟨Z1922,Z5794,Z1922,Z1922⟩,⟨Z2774,Z6675,Z2774,Z2774⟩⟩,⟨⟨(R u1 Z415 1),Z3677,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1324,(R (R Z5243 u48 48) u84 84),Z1324,Z1324⟩,⟨Z2137,Z5861,Z2137,Z2137⟩,⟨Z3004,Z6934,Z3004,Z3004⟩⟩,⟨⟨(R u15 Z619 15),Z3849,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1490,(R Z5389 u86 86),Z1490,Z1490⟩,⟨Z2345,(R Z6144 u104 104),Z2345,Z2345⟩,⟨(R u63 Z3128 63),(R Z7129 u34 34),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3316,(R Z7633 u34 34),(R u65 Z66 65)⟩,⟨(R u79 Z792 79),(R Z4876 u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1783,(R Z5659 u48 48),Z1783,Z1783⟩,⟨(R u49 Z2610 49),(R Z6559 u34 34),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z275,Z3533,(R Z7756 u34 34),Z275⟩,⟨Z1181,Z5162,Z1181,Z1181⟩,⟨Z1959,(R Z5812 u48 48),Z1959,Z1959⟩,⟨(R u127 Z2841 127),Z6719,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z480 u12 12),Z3719,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1369,(R Z5282 u84 84),Z1369,Z1369⟩,⟨Z2210,(R Z5915 u34 34),Z2210,Z2210⟩,⟨(R u127 Z3050 127),(R Z6985 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z688,Z3878,Z688,Z688⟩,⟨Z1508,Z5429,Z1508,Z1508⟩,⟨(R Z2374 u48 48),Z6275,(R Z2374 u48 48),(R Z2374 u48 48)⟩,⟨Z3195,Z7304,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3357,(R Z7665 u118 118),(R u65 Z127 65)⟩,⟨Z941,(R Z4898 u48 48),Z941,Z941⟩,⟨(R u100 Z1848 100),Z5707,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2665,Z6600,Z2665,Z2665⟩⟩,⟨⟨(R u15 Z309 15),Z3575,(R Z7846 u118 118),(R u15 Z309 15)⟩,⟨Z1264,Z5178,Z1264,Z1264⟩,⟨(R Z2024 u104 104),Z5829,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u88 Z2892 88),Z6790,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R Z536 u12 12),Z3747,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1399,(R Z5311 u84 84),Z1399,Z1399⟩,⟨Z2242,(R Z6023 u118 118),Z2242,Z2242⟩,⟨Z3092,(R (R Z7020 u104 104) u118 118),Z3092,Z3092⟩⟩,⟨⟨Z711,Z4416,Z711,Z711⟩,⟨Z1529,Z5530,Z1529,Z1529⟩,⟨(R Z2400 u106 106),(R Z6411 u34 34),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R Z3225 u118 118),(R Z7359 u34 34),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3415,(R Z7696 u34 34),(R u76 Z178 76)⟩,⟨Z1025,(R (R Z5081 u86 86) u106 106),Z1025,Z1025⟩,⟨Z1887,(R Z5735 u106 106),Z1887,Z1887⟩,⟨(R u49 Z2707 49),(R Z6639 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z366,Z3617,Z366,Z366⟩,⟨Z1298,(R (R (R Z5201 u84 84) u86 86) u106 106),Z1298,Z1298⟩,⟨Z2095,(R Z5845 u106 106),Z2095,Z2095⟩,⟨Z2961,(R Z6847 u34 34),Z2961,Z2961⟩⟩,⟨⟨(R u76 Z602 76),Z3814,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1433,(R Z5350 u86 86),Z1433,Z1433⟩,⟨Z2300,Z6091,Z2300,Z2300⟩,⟨Z3112,Z7096,Z3112,Z3112⟩⟩,⟨⟨(R u15 Z730 15),(R Z4764 u48 48),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5568 u48 48) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2505 u104 104),(R Z6468 u104 104),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3248 127),(R Z7434 u34 34),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u63 Z3271 63),Z7585,(R u65 Z24 65)⟩,⟨(R u79 Z757 79),Z4825,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5628 u48 48),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2542 49),(R Z6537 u34 34),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨Z247,Z3506,(R Z7743 u34 34),Z247⟩,⟨Z1129,Z5136,Z1129,Z1129⟩,⟨Z1927,(R (R Z5798 u48 48) u106 106),Z1927,Z1927⟩,⟨Z2778,Z6688,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z437 65),Z3690,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u82 Z1328 82),(R Z5253 u84 84),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2143,(R Z5865 u48 48),Z2143,Z2143⟩,⟨Z3013,Z6945,Z3013,Z3013⟩⟩,⟨⟨(R u15 Z634 15),Z3860,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1495,(R (R Z5401 u86 86) u106 106),Z1495,Z1495⟩,⟨Z2354,Z6152,Z2354,Z2354⟩,⟨(R u127 Z3153 127),(R Z7133 u34 34),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3320,(R Z7641 u118 118),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4883 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1788 u36 36),Z5679,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2623 113),(R Z6567 u34 34),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z286,Z3540,(R Z7760 u34 34),Z286⟩,⟨(R u88 Z1228 88),Z5166,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5817 u106 106),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u127 Z2850 127),Z6728,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z485 u12 12),Z3726,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1381,(R Z5291 u84 84),Z1381,Z1381⟩,⟨Z2217,Z5959,Z2217,Z2217⟩,⟨(R u127 Z3061 127),(R Z6990 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z692,Z3882,Z692,Z692⟩,⟨Z1512,(R Z5489 u106 106),Z1512,Z1512⟩,⟨Z2382,Z6304,Z2382,Z2382⟩,⟨Z3199,(R Z7341 u118 118),Z3199,Z3199⟩⟩⟩,⟨⟨⟨Z139,Z3375,Z7682,Z139⟩,⟨(R (R Z965 u81 81) u84 84),(R Z5059 u84 84),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R u100 Z1858 100),(R Z5721 u48 48),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2678,Z6608,Z2678,Z2678⟩⟩,⟨⟨(R u79 Z334 79),Z3581,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1273,(R Z5187 u48 48),Z1273,Z1273⟩,⟨Z2029,(R Z5833 u48 48),Z2029,Z2029⟩,⟨(R u49 Z2920 49),(R Z6819 u34 34),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3767,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1407,(R Z5328 u86 86),Z1407,Z1407⟩,⟨(R (R Z2266 u12 12) u36 36),Z6056,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨Z3096,(R Z7032 u118 118),Z3096,Z3096⟩⟩,⟨⟨Z715,Z4637,Z715,Z715⟩,⟨Z1536,(R Z5538 u48 48),Z1536,Z1536⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6436,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3229 u118 118),(R Z7377 u104 104),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩⟩,⟨⟨⟨Z194,Z3425,Z7724,Z194⟩,⟨Z1049,(R Z5087 u86 86),Z1049,Z1049⟩,⟨Z1897,(R Z5739 u48 48),Z1897,Z1897⟩,⟨(R u113 Z2743 113),(R (R Z6647 u104 104) u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z377 u24 24),Z3642,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1307,(R (R Z5205 u84 84) u86 86),Z1307,Z1307⟩,⟨Z2107,(R (R Z5849 u48 48) u106 106),Z2107,Z2107⟩,⟨Z2978,Z6873,Z2978,Z2978⟩⟩,⟨⟨(R u76 Z607 76),Z3826,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1447,(R (R Z5356 u86 86) u106 106),Z1447,Z1447⟩,⟨Z2319,Z6100,Z2319,Z2319⟩,⟨Z3116,Z7102,Z3116,Z3116⟩⟩,⟨⟨(R u15 Z735 15),(R Z4775 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5575,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2514 49),Z6492,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3252 127),(R Z7445 u34 34),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3257 127),(R Z7450 u34 34),(R u1 Z5 1)⟩,⟨(R u79 Z745 79),(R Z4798 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1628 u24 24),(R Z5583 u48 48),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2524 49),(R Z6507 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z218,Z3456,Z7729,Z218⟩,⟨(R (R Z1071 u81 81) u86 86),(R Z5111 u48 48),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z1906,(R Z5748 u48 48),Z1906,Z1906⟩,⟨Z2757,Z6659,Z2757,Z2757⟩⟩,⟨⟨(R u88 Z391 88),Z3651,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1317,(R Z5224 u84 84),Z1317,Z1317⟩,⟨Z2125,Z5854,Z2125,Z2125⟩,⟨Z2989,(R Z6891 u34 34),Z2989,Z2989⟩⟩,⟨⟨(R u76 Z612 76),Z3831,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1470,(R (R Z5366 u86 86) u106 106),Z1470,Z1470⟩,⟨Z2330,(R Z6131 u34 34),Z2330,Z2330⟩,⟨Z3121,(R Z7108 u34 34),Z3121,Z3121⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 Z3294 127),(R Z7591 u34 34),(R u1 Z36 1)⟩,⟨(R u79 (R u76 Z785 76) 79),(R Z4855 u48 48),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5638,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2575 113),(R Z6547 u34 34),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z267,Z3519,(R (R Z7749 u34 34) u104 104),Z267⟩,⟨(R u88 Z1159 88),Z5145,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1938,(R Z5803 u48 48),Z1938,Z1938⟩,⟨(R u63 Z2814 63),Z6697,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z449 65),Z3697,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1333,(R (R Z5264 u48 48) u84 84),Z1333,Z1333⟩,⟨Z2155,(R Z5871 u48 48),Z2155,Z2155⟩,⟨Z3018,(R Z6972 u34 34),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z656 79),Z3866,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1501,(R (R Z5412 u48 48) u86 86),Z1501,Z1501⟩,⟨Z2365,(R Z6163 u118 118),Z2365,Z2365⟩,⟨(R u127 Z3165 127),Z7149,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3326,(R Z7646 u34 34),(R u1 Z102 1)⟩,⟨(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R Z4888 u106 106),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86)⟩,⟨(R u100 Z1798 100),Z5693,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2635 113),Z6583,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z296 u86 86),Z3559,(R Z7765 u34 34),(R Z296 u86 86)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5171,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z1980,(R Z5822 u106 106),Z1980,Z1980⟩,⟨Z2865,Z6768,Z2865,Z2865⟩⟩,⟨⟨(R u76 Z497 76),Z3737,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1390,(R Z5298 u84 84),Z1390,Z1390⟩,⟨Z2229,(R Z6003 u104 104),Z2229,Z2229⟩,⟨Z3073,(R Z6995 u34 34),Z3073,Z3073⟩⟩,⟨⟨Z702,(R Z4023 u106 106),Z702,Z702⟩,⟨Z1517,(R Z5499 u48 48),Z1517,Z1517⟩,⟨Z2390,Z6328,Z2390,Z2390⟩,⟨Z3210,(R Z7351 u118 118),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3393,(R Z7689 u34 34),(R Z164 u36 36)⟩,⟨Z979,(R (R Z5066 u84 84) u106 106),Z979,Z979⟩,⟨(R (R u100 Z1866 100) u104 104),Z5727,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u100 Z2687 100),Z6619,(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R u79 Z344 79),Z3598,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1286 u81 81),(R (R Z5193 u84 84) u86 86),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R (R Z2051 u36 36) u48 48),(R Z5838 u106 106),(R (R Z2051 u36 36) u48 48),(R (R Z2051 u36 36) u48 48)⟩,⟨(R u113 Z2946 113),(R Z6837 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z557 79),Z3793,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1421,(R Z5338 u86 86),Z1421,Z1421⟩,⟨(R u100 (R u76 Z2277 76) 100),(R Z6075 u104 104),(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨Z3105,(R Z7058 u34 34),Z3105,Z3105⟩⟩,⟨⟨Z720,(R Z4696 u48 48),Z720,Z720⟩,⟨(R Z1547 u86 86),Z5557,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2492,Z6448,Z2492,Z2492⟩,⟨(R u63 Z3237 63),Z7412,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3261 127),(R (R Z7472 u104 104) u118 118),(R u1 Z12 1)⟩,⟨(R u79 Z749 79),Z4818,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u88 Z1643 88),(R Z5601 u106 106),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2528 113),Z6518,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3465,(R Z7733 u34 34),(R u65 Z227 65)⟩,⟨Z1084,(R Z5123 u48 48),Z1084,Z1084⟩,⟨Z1918,(R Z5789 u106 106),Z1918,Z1918⟩,⟨Z2768,(R Z6667 u118 118),Z2768,Z2768⟩⟩,⟨⟨Z406,Z3666,Z406,Z406⟩,⟨Z1321,(R Z5236 u84 84),Z1321,Z1321⟩,⟨(R Z2133 u106 106),(R Z5858 u48 48),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2995,(R Z6922 u34 34),Z2995,Z2995⟩⟩,⟨⟨(R u76 Z616 76),Z3845,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1480,(R (R Z5383 u86 86) u106 106),Z1480,Z1480⟩,⟨Z2342,Z6139,Z2342,Z2342⟩,⟨(R u63 Z3125 63),(R Z7121 u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u127 Z3298 127),(R (R Z7595 u34 34) u118 118),(R u65 Z63 65)⟩,⟨(R u79 (R u76 Z789 76) 79),(R Z4872 u48 48),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z1763 u106 106),Z5652,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2595 49),(R Z6555 u34 34),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z271,Z3525,(R (R Z7753 u34 34) u104 104),Z271⟩,⟨Z1167,(R Z5158 u106 106),Z1167,Z1167⟩,⟨Z1948,(R Z5807 u48 48),Z1948,Z1948⟩,⟨(R u127 Z2834 127),Z6708,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z459,Z3704,Z459,Z459⟩,⟨Z1343,(R (R Z5278 u84 84) u106 106),Z1343,Z1343⟩,⟨Z2193,Z5903,Z2193,Z2193⟩,⟨(R u63 Z3037 63),(R Z6980 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z660 79),Z3875,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1505,(R Z5416 u86 86),Z1505,Z1505⟩,⟨(R Z2369 u48 48),(R Z6254 u34 34),(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨Z3182,Z7162,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3352,(R (R Z7650 u34 34) u118 118),(R u65 Z117 65)⟩,⟨Z922,Z4893,Z922,Z922⟩,⟨Z1817,(R Z5703 u48 48),Z1817,Z1817⟩,⟨Z2654,Z6591,Z2654,Z2654⟩⟩,⟨⟨Z300,Z3568,(R Z7800 u104 104),Z300⟩,⟨Z1259,(R Z5175 u106 106),Z1259,Z1259⟩,⟨Z2016,Z5826,Z2016,Z2016⟩,⟨(R Z2883 u24 24),Z6778,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z512,Z3742,Z512,Z512⟩,⟨Z1395,(R (R Z5307 u48 48) u84 84),Z1395,Z1395⟩,⟨Z2238,Z6015,Z2238,Z2238⟩,⟨Z3086,(R (R Z6999 u34 34) u118 118),Z3086,Z3086⟩⟩,⟨⟨Z706,(R Z4311 u86 86),Z706,Z706⟩,⟨Z1525,Z5521,Z1525,Z1525⟩,⟨(R Z2397 u106 106),(R Z6344 u118 118),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3219,(R Z7356 u34 34),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3399,(R Z7693 u34 34),(R u76 Z172 76)⟩,⟨(R (R Z992 u18 18) u24 24),(R Z5074 u86 86),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R (R u100 Z1870 100) u104 104),(R Z5732 u106 106),(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨(R u49 Z2701 49),Z6628,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z357,Z3614,Z357,Z357⟩,⟨Z1292,(R (R Z5197 u84 84) u86 86),Z1292,Z1292⟩,⟨(R (R Z2056 u36 36) u48 48),(R Z5842 u106 106),(R (R Z2056 u36 36) u48 48),(R (R Z2056 u36 36) u48 48)⟩,⟨(R u113 Z2955 113),(R Z6844 u34 34),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u76 Z599 76),Z3799,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1427,(R (R Z5345 u86 86) u106 106),Z1427,Z1427⟩,⟨(R u76 Z2287 76),Z6083,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3109,Z7074,Z3109,Z3109⟩⟩,⟨⟨(R u15 Z726 15),Z4759,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1551 u86 86),Z5563,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R Z2502 u104 104),Z6460,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u63 Z3242 63),(R Z7424 u34 34),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u63 Z3266 63),(R Z7571 u104 104),(R u65 Z20 65)⟩,⟨(R u79 Z753 79),(R Z4822 u48 48),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u88 Z1650 88),(R Z5621 u48 48),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2537 113),Z6532,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3501,(R Z7738 u34 34),(R u65 Z238 65)⟩,⟨(R (R Z1097 u18 18) u24 24),(R Z5131 u106 106),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨Z1923,Z5795,Z1923,Z1923⟩,⟨Z2775,Z6679,Z2775,Z2775⟩⟩,⟨⟨(R u1 Z421 1),Z3680,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u82 Z1325 82),(R Z5245 u84 84),(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨Z2139,Z5862,Z2139,Z2139⟩,⟨Z3006,(R Z6936 u34 34),Z3006,Z3006⟩⟩,⟨⟨(R u15 Z620 15),Z3854,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1491,(R (R Z5393 u48 48) u86 86),Z1491,Z1491⟩,⟨Z2347,Z6147,Z2347,Z2347⟩,⟨(R u63 Z3140 63),(R (R Z7130 u34 34) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3317,(R Z7636 u104 104),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u79 Z793 79),Z4877,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1785,Z5660,Z1785,Z1785⟩,⟨Z2619,(R Z6560 u34 34),Z2619,Z2619⟩⟩,⟨⟨Z277,Z3536,(R (R Z7757 u34 34) u118 118),Z277⟩,⟨(R u88 Z1216 88),Z5163,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z1968,(R Z5813 u48 48),Z1968,Z1968⟩,⟨(R u127 Z2846 127),Z6720,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z482 u12 12),Z3722,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1371,(R Z5283 u84 84),Z1371,Z1371⟩,⟨Z2212,Z5923,Z2212,Z2212⟩,⟨(R u127 Z3051 127),Z6987,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z689,Z3879,Z689,Z689⟩,⟨Z1509,(R Z5457 u106 106),Z1509,Z1509⟩,⟨Z2376,Z6280,Z2376,Z2376⟩,⟨Z3196,Z7321,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3359,(R Z7667 u104 104),(R u65 Z128 65)⟩,⟨Z960,(R Z4899 u48 48),Z960,Z960⟩,⟨(R u100 Z1852 100),Z5717,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R Z2668 u36 36),(R Z6603 u104 104),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u15 Z320 15),Z3577,(R Z7848 u118 118),(R u15 Z320 15)⟩,⟨Z1265,(R Z5179 u48 48),Z1265,Z1265⟩,⟨(R Z2025 u104 104),Z5830,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u88 Z2903 88),(R Z6808 u34 34),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3756,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1401,(R (R Z5320 u86 86) u106 106),Z1401,Z1401⟩,⟨Z2245,Z6028,Z2245,Z2245⟩,⟨Z3093,Z7028,Z3093,Z3093⟩⟩,⟨⟨Z712,Z4615,Z712,Z712⟩,⟨Z1530,Z5531,Z1530,Z1530⟩,⟨Z2401,(R Z6412 u34 34),Z2401,Z2401⟩,⟨Z3226,(R (R Z7360 u34 34) u118 118),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3417,(R Z7714 u104 104),(R u100 Z180 100)⟩,⟨Z1031,(R (R Z5084 u48 48) u86 86),Z1031,Z1031⟩,⟨Z1892,(R Z5736 u106 106),Z1892,Z1892⟩,⟨(R u49 Z2719 49),(R Z6640 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z371,Z3618,Z371,Z371⟩,⟨Z1300,(R (R Z5202 u84 84) u86 86),Z1300,Z1300⟩,⟨Z2102,(R Z5846 u106 106),Z2102,Z2102⟩,⟨Z2965,(R Z6863 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z604 76),Z3816,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R u76 Z1436 76),(R Z5351 u86 86),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2316,Z6092,Z2316,Z2316⟩,⟨Z3113,(R Z7097 u34 34),Z3113,Z3113⟩⟩,⟨⟨(R u15 Z731 15),Z4767,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5570 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2510 49),Z6472,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3249 127),(R Z7437 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 Z3273 63),(R Z7586 u118 118),(R u65 Z25 65)⟩,⟨Z758,Z4827,Z758,Z758⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5633 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2543 49),(R Z6539 u34 34),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z258,Z3510,(R Z7745 u34 34),Z258⟩,⟨(R Z1153 u24 24),Z5137,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1928,(R Z5799 u106 106),Z1928,Z1928⟩,⟨Z2779,Z6691,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z440 65),Z3691,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u82 Z1329 82),(R (R Z5254 u48 48) u84 84),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z2146,Z5866,Z2146,Z2146⟩,⟨(R Z3014 u106 106),Z6960,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u79 Z645 79),Z3861,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1496,(R (R Z5402 u86 86) u106 106),Z1496,Z1496⟩,⟨Z2355,Z6155,Z2355,Z2355⟩,⟨(R u127 Z3154 127),(R Z7134 u34 34),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3321,Z7642,(R u82 (R u65 Z71 65) 82)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4884 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1789 u36 36),(R Z5683 u48 48),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2624 113),(R Z6568 u34 34),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z288,Z3543,(R (R Z7761 u34 34) u118 118),Z288⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z5167,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5818 u106 106),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u127 Z2852 127),Z6735,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u76 Z486 76),Z3727,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1382,(R (R (R Z5294 u48 48) u84 84) u106 106),Z1382,Z1382⟩,⟨Z2218,Z5960,Z2218,Z2218⟩,⟨(R u127 Z3062 127),Z6991,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z694,Z3883,Z694,Z694⟩,⟨Z1513,(R Z5491 u106 106),Z1513,Z1513⟩,⟨Z2383,(R Z6311 u34 34),Z2383,Z2383⟩,⟨Z3200,(R Z7343 u34 34),Z3200,Z3200⟩⟩⟩,⟨⟨⟨Z141,Z3376,(R Z7685 u118 118),Z141⟩,⟨(R (R Z966 u81 81) u84 84),(R Z5060 u84 84),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u100 Z1859 100),Z5723,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u100 Z2679 100),Z6611,(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨(R u79 Z335 79),Z3585,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1274,(R Z5188 u48 48),Z1274,Z1274⟩,⟨Z2033,(R Z5834 u48 48),Z2033,Z2033⟩,⟨(R u49 Z2921 49),(R Z6827 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z550 79),Z3771,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1409,(R Z5329 u86 86),Z1409,Z1409⟩,⟨(R (R (R Z2267 u12 12) u36 36) u48 48),Z6059,(R (R (R Z2267 u12 12) u36 36) u48 48),(R (R (R Z2267 u12 12) u36 36) u48 48)⟩,⟨Z3097,Z7035,Z3097,Z3097⟩⟩,⟨⟨Z716,(R (R Z4660 u48 48) u106 106),Z716,Z716⟩,⟨Z1538,Z5540,Z1538,Z1538⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6439,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3232 63),(R (R Z7381 u104 104) u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3451,(R Z7725 u118 118),(R u1 Z200 1)⟩,⟨Z1063,(R Z5095 u106 106),Z1063,Z1063⟩,⟨Z1899,Z5740,Z1899,Z1899⟩,⟨(R u113 Z2744 113),(R (R Z6648 u104 104) u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z378 u24 24),Z3644,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R Z1309 u18 18),(R (R Z5206 u84 84) u86 86),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2108,(R Z5850 u106 106),Z2108,Z2108⟩,⟨Z2981,Z6878,Z2981,Z2981⟩⟩,⟨⟨(R u76 Z608 76),Z3827,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1452,(R (R Z5359 u48 48) u86 86),Z1452,Z1452⟩,⟨Z2326,Z6108,Z2326,Z2326⟩,⟨Z3117,Z7103,Z3117,Z3117⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4780 u48 48) u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5577 u48 48),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2515 49),(R Z6495 u34 34),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3253 127),(R (R Z7446 u34 34) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u127 Z3258 127),(R (R Z7451 u34 34) u118 118),(R u1 Z7 1)⟩,⟨(R u79 Z746 79),(R Z4806 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1629,Z5584,Z1629,Z1629⟩,⟨(R u113 Z2525 113),(R Z6508 u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3458,(R Z7730 u118 118),(R u65 Z221 65)⟩,⟨(R (R Z1072 u81 81) u86 86),Z5113,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z1911,(R Z5749 u48 48),Z1911,Z1911⟩,⟨Z2762,Z6660,Z2762,Z2762⟩⟩,⟨⟨(R u88 Z393 88),Z3661,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1318,(R Z5226 u84 84),Z1318,Z1318⟩,⟨Z2128,Z5855,Z2128,Z2128⟩,⟨Z2990,(R Z6894 u104 104),Z2990,Z2990⟩⟩,⟨⟨(R u76 Z613 76),Z3832,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1471,(R (R Z5369 u48 48) u86 86),Z1471,Z1471⟩,⟨Z2338,(R Z6132 u34 34),Z2338,Z2338⟩,⟨Z3122,(R Z7111 u104 104),Z3122,Z3122⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3295 127),(R Z7592 u34 34),(R u1 Z37 1)⟩,⟨(R u79 Z786 79),Z4857,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5639 u48 48),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z6548 u34 34),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩⟩,⟨⟨Z268,Z3521,(R (R Z7750 u34 34) u104 104),Z268⟩,⟨(R u88 Z1161 88),Z5146,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1939,Z5804,Z1939,Z1939⟩,⟨(R u63 Z2815 63),Z6700,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z450 65),Z3699,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u82 Z1334 82),(R Z5266 u84 84),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2159,Z5872,Z2159,Z2159⟩,⟨(R u63 Z3023 63),(R Z6975 u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z657 79),Z3868,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1502,(R (R Z5413 u48 48) u86 86),Z1502,Z1502⟩,⟨Z2366,(R Z6164 u118 118),Z2366,Z2366⟩,⟨(R u127 Z3166 127),(R Z7154 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3327,(R Z7647 u34 34),(R u1 Z104 1)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u84 84),(R Z4890 u48 48),(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨(R u100 Z1799 100),(R Z5694 u48 48),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2636 113),Z6584,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z297 u86 86),Z3560,(R (R Z7766 u34 34) u118 118),(R Z297 u86 86)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z5172 u106 106),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2001,Z5823,Z2001,Z2001⟩,⟨Z2871,(R Z6769 u34 34),Z2871,Z2871⟩⟩,⟨⟨(R u76 Z499 76),Z3738,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1392,(R (R Z5299 u48 48) u84 84),Z1392,Z1392⟩,⟨Z2230,Z6007,Z2230,Z2230⟩,⟨Z3074,(R Z6996 u34 34),Z3074,Z3074⟩⟩,⟨⟨Z703,(R (R Z4191 u84 84) u86 86),Z703,Z703⟩,⟨Z1518,Z5510,Z1518,Z1518⟩,⟨Z2394,Z6336,Z2394,Z2394⟩,⟨Z3213,Z7352,Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3394,(R (R Z7690 u34 34) u104 104),(R (R Z165 u12 12) u36 36)⟩,⟨Z980,(R (R Z5069 u48 48) u84 84),Z980,Z980⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z5728 u48 48),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u100 Z2690 100),Z6620,(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R u79 Z346 79),Z3601,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1287 u81 81),(R (R Z5194 u84 84) u86 86),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R (R Z2052 u36 36) u48 48),(R (R Z5839 u48 48) u106 106),(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,⟨(R u113 Z2947 113),(R Z6840 u34 34),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u76 Z593 76),Z3794,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u76 Z1423 76),(R Z5339 u86 86),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u76 Z2278 76),(R Z6076 u104 104),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3106,(R Z7061 u104 104),Z3106,Z3106⟩⟩,⟨⟨Z721,(R Z4751 u84 84),Z721,Z721⟩,⟨(R Z1548 u86 86),Z5558,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2493,Z6452,Z2493,Z2493⟩,⟨(R u63 Z3238 63),(R Z7413 u34 34),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u127 Z3263 127),(R Z7488 u118 118),(R u1 Z14 1)⟩,⟨(R u79 Z750 79),(R Z4819 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u88 Z1646 88),(R Z5604 u48 48),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2530 113),Z6519,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3467,(R (R Z7734 u34 34) u104 104),(R u65 Z232 65)⟩,⟨Z1085,Z5125,Z1085,Z1085⟩,⟨Z1919,Z5791,Z1919,Z1919⟩,⟨Z2769,(R Z6668 u118 118),Z2769,Z2769⟩⟩,⟨⟨(R u1 Z408 1),Z3668,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u82 Z1322 82),(R Z5238 u84 84),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R Z2134 u106 106),(R Z5859 u48 48),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2998,(R Z6925 u104 104),Z2998,Z2998⟩⟩,⟨⟨(R u76 Z617 76),Z3847,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1481,(R (R Z5386 u48 48) u86 86),Z1481,Z1481⟩,⟨Z2343,Z6140,Z2343,Z2343⟩,⟨(R u63 Z3126 63),Z7127,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R u127 Z3299 127),(R Z7596 u34 34),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u79 (R u76 Z790 76) 79),Z4873,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1765,Z5654,Z1765,Z1765⟩,⟨(R u49 Z2597 49),(R Z6556 u34 34),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z272,Z3528,(R Z7754 u34 34),Z272⟩,⟨Z1168,Z5159,Z1168,Z1168⟩,⟨Z1955,Z5808,Z1955,Z1955⟩,⟨(R u127 Z2837 127),(R Z6712 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z465,Z3706,Z465,Z465⟩,⟨Z1364,(R Z5279 u84 84),Z1364,Z1364⟩,⟨Z2203,Z5907,Z2203,Z2203⟩,⟨(R u127 Z3045 127),Z6981,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z669,Z3876,Z669,Z669⟩,⟨Z1506,(R Z5417 u86 86),Z1506,Z1506⟩,⟨(R Z2370 u48 48),(R Z6255 u34 34),(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨Z3188,(R Z7168 u118 118),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3353,(R Z7651 u34 34),(R u65 Z118 65)⟩,⟨Z925,(R Z4894 u48 48),Z925,Z925⟩,⟨(R u100 Z1846 100),(R Z5704 u48 48),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2656,Z6592,Z2656,Z2656⟩⟩,⟨⟨(R u15 Z305 15),Z3569,(R Z7835 u118 118),(R u15 Z305 15)⟩,⟨Z1260,(R Z5176 u106 106),Z1260,Z1260⟩,⟨Z2019,Z5827,Z2019,Z2019⟩,⟨(R Z2884 u24 24),Z6782,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u15 Z530 15),Z3745,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1396,(R (R Z5308 u48 48) u84 84),Z1396,Z1396⟩,⟨Z2240,Z6019,Z2240,Z2240⟩,⟨Z3087,(R Z7000 u34 34),Z3087,Z3087⟩⟩,⟨⟨Z707,Z4413,Z707,Z707⟩,⟨Z1526,(R Z5525 u106 106),Z1526,Z1526⟩,⟨Z2398,Z6348,Z2398,Z2398⟩,⟨Z3222,(R Z7357 u34 34),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3412,(R Z7694 u34 34),(R u100 Z174 100)⟩,⟨(R (R Z996 u18 18) u24 24),(R Z5077 u86 86),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z1871,(R Z5733 u106 106),Z1871,Z1871⟩,⟨(R u49 Z2705 49),(R Z6631 u104 104),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z360,Z3615,Z360,Z360⟩,⟨Z1294,(R (R Z5199 u84 84) u86 86),Z1294,Z1294⟩,⟨Z2083,(R (R Z5843 u48 48) u106 106),Z2083,Z2083⟩,⟨(R u113 Z2956 113),(R Z6845 u34 34),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u76 Z600 76),Z3810,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u76 Z1430 76),(R Z5346 u86 86),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u100 (R u76 Z2288 76) 100),Z6087,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨Z3110,Z7079,Z3110,Z3110⟩⟩,⟨⟨(R u15 Z727 15),(R Z4761 u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1552 u86 86),Z5564,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2503,Z6464,Z2503,Z2503⟩,⟨(R u63 Z3244 63),(R Z7427 u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 Z3268 63),Z7577,(R u65 Z21 65)⟩,⟨(R u79 Z754 79),Z4823,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u88 Z1652 88),Z5623,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6535 u34 34),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3503,(R (R Z7739 u34 34) u118 118),(R u65 Z239 65)⟩,⟨(R Z1100 u24 24),(R Z5134 u48 48),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z1924,(R Z5796 u106 106),Z1924,Z1924⟩,⟨Z2776,Z6680,Z2776,Z2776⟩⟩,⟨⟨(R u1 Z426 1),Z3688,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1326,(R Z5247 u84 84),Z1326,Z1326⟩,⟨Z2140,(R Z5863 u48 48),Z2140,Z2140⟩,⟨Z3009,(R Z6939 u104 104),Z3009,Z3009⟩⟩,⟨⟨(R u15 Z621 15),Z3858,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1493,(R Z5396 u86 86),Z1493,Z1493⟩,⟨Z2348,Z6148,Z2348,Z2348⟩,⟨(R u127 Z3151 127),(R Z7131 u34 34),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3318,Z7638,(R u65 Z68 65)⟩,⟨(R u79 Z794 79),Z4878,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1786 u36 36),Z5661,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2621 113),(R (R Z6563 u34 34) u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z282,Z3538,(R Z7758 u34 34),Z282⟩,⟨(R u88 Z1217 88),Z5164,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5814,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u127 Z2847 127),(R Z6721 u34 34),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z483 u12 12),Z3724,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1375,(R Z5284 u84 84),Z1375,Z1375⟩,⟨Z2214,Z5939,Z2214,Z2214⟩,⟨(R u127 Z3056 127),Z6988,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z690,Z3880,Z690,Z690⟩,⟨Z1510,(R Z5481 u106 106),Z1510,Z1510⟩,⟨Z2377,Z6283,Z2377,Z2377⟩,⟨Z3197,(R Z7322 u34 34),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3363,(R (R Z7671 u104 104) u118 118),(R u65 Z129 65)⟩,⟨Z961,(R Z4900 u48 48),Z961,Z961⟩,⟨(R u100 Z1853 100),(R Z5718 u106 106),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R Z2670 u36 36),(R Z6604 u104 104),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u79 Z328 79),Z3578,(R Z7851 u118 118),(R u79 Z328 79)⟩,⟨Z1267,Z5180,Z1267,Z1267⟩,⟨(R Z2027 u104 104),Z5831,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2906 u104 104) u118 118),Z6812,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3763,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1403,(R (R Z5323 u48 48) u86 86),Z1403,Z1403⟩,⟨(R (R Z2263 u36 36) u48 48),Z6031,(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,⟨Z3094,(R Z7029 u118 118),Z3094,Z3094⟩⟩,⟨⟨Z713,(R Z4621 u106 106),Z713,Z713⟩,⟨Z1532,Z5533,Z1532,Z1532⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6423 u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3227 u118 118),(R Z7361 u34 34),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3418,(R (R Z7716 u104 104) u118 118),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1046,(R Z5085 u86 86),Z1046,Z1046⟩,⟨Z1893,(R Z5737 u106 106),Z1893,Z1893⟩,⟨(R u113 Z2738 113),(R Z6643 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z374 u24 24),Z3619,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1301,(R (R Z5203 u84 84) u86 86),Z1301,Z1301⟩,⟨Z2104,(R (R Z5847 u48 48) u106 106),Z2104,Z2104⟩,⟨Z2968,(R (R Z6867 u104 104) u118 118),Z2968,Z2968⟩⟩,⟨⟨(R u76 Z605 76),Z3817,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u76 Z1439 76),(R Z5352 u86 86),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2317,(R Z6095 u118 118),Z2317,Z2317⟩,⟨Z3114,Z7098,Z3114,Z3114⟩⟩,⟨⟨(R u15 Z732 15),(R Z4771 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5571 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2511 49),Z6480,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3250 127),Z7443,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u127 Z3291 127),Z7587,(R u65 Z28 65)⟩,⟨(R u15 Z760 15),(R Z4831 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5634 u48 48) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2546 49),(R Z6540 u34 34),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨Z261,Z3512,(R (R Z7746 u34 34) u118 118),Z261⟩,⟨(R Z1154 u24 24),Z5139,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1932,(R Z5800 u106 106),Z1932,Z1932⟩,⟨Z2806,Z6692,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z441 65),Z3692,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1330,(R Z5257 u84 84),Z1330,Z1330⟩,⟨Z2148,Z5868,Z2148,Z2148⟩,⟨(R Z3015 u106 106),(R Z6961 u34 34),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u79 Z646 79),Z3862,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1497,(R (R Z5404 u48 48) u86 86),Z1497,Z1497⟩,⟨Z2356,Z6156,Z2356,Z2356⟩,⟨(R u127 Z3162 127),(R (R Z7135 u34 34) u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨Z88,Z3323,(R Z7643 u34 34),Z88⟩,⟨(R u82 Z910 82),(R (R Z4885 u48 48) u106 106),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1791,(R Z5688 u106 106),Z1791,Z1791⟩,⟨(R u113 Z2632 113),Z6571,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z291,Z3553,(R Z7762 u34 34),Z291⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5168 u48 48),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R (R Z1976 u104 104) u118 118),(R (R Z5819 u48 48) u106 106),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z2855,(R Z6738 u34 34),Z2855,Z2855⟩⟩,⟨⟨(R u76 Z488 76),Z3729,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1387,(R (R Z5295 u84 84) u106 106),Z1387,Z1387⟩,⟨Z2219,Z5987,Z2219,Z2219⟩,⟨(R u127 Z3063 127),(R Z6992 u34 34),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z695,Z3884,Z695,Z695⟩,⟨Z1514,(R Z5492 u106 106),Z1514,Z1514⟩,⟨Z2384,(R Z6312 u34 34),Z2384,Z2384⟩,⟨Z3201,Z7344,Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z147,Z3378,Z7686,Z147⟩,⟨(R (R Z967 u81 81) u84 84),(R Z5061 u84 84),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u100 Z1860 100),Z5724,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u100 Z2681 100),Z6612,(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R u79 Z340 79),Z3589,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1282 u81 81),(R Z5189 u48 48),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2034,Z5835,Z2034,Z2034⟩,⟨(R u49 Z2932 49),(R Z6829 u34 34),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z551 79),Z3773,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1412,(R (R Z5333 u86 86) u106 106),Z1412,Z1412⟩,⟨(R u100 Z2273 100),(R Z6063 u34 34),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3099,(R Z7036 u118 118),Z3099,Z3099⟩⟩,⟨⟨Z717,(R Z4661 u106 106),Z717,Z717⟩,⟨Z1539,Z5541,Z1539,Z1539⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6440,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3233 63),(R Z7382 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3452,Z7726,(R u1 Z201 1)⟩,⟨Z1064,Z5104,Z1064,Z1064⟩,⟨Z1900,(R Z5743 u48 48),Z1900,Z1900⟩,⟨(R u113 Z2745 113),(R Z6652 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z379 u24 24),Z3645,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R Z1314 u18 18),(R (R Z5207 u84 84) u86 86),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2109,(R Z5851 u106 106),Z2109,Z2109⟩,⟨Z2984,(R Z6881 u118 118),Z2984,Z2984⟩⟩,⟨⟨(R u76 Z609 76),Z3828,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1453,(R Z5361 u86 86),Z1453,Z1453⟩,⟨Z2327,Z6112,Z2327,Z2327⟩,⟨Z3118,Z7104,Z3118,Z3118⟩⟩,⟨⟨(R u79 Z742 79),(R Z4782 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5579,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2517 49),(R Z6496 u34 34),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3254 127),(R Z7447 u34 34),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33243 ok33243)
