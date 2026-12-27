import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1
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
private def s24028 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135026965952036954) (lf 57349) (lf 57349)) (node (lf 15637880997) (lf 1135020364117229646) (lf 15637880997) (lf 15637880997)) (node (lf 6241869853) (lf 8707628889501600137224) (lf 6241869853) (lf 6241869853)) (node (lf 3326217) (lf 9003002001051137835064) (lf 3326217) (lf 3326217))) (node (node (lf 1187977) (lf 102258474057752) (lf 1187977) (lf 1187977)) (node (lf 1466533) (lf 891817738975625228) (lf 1466533) (lf 1466533)) (node (lf 6912794663) (lf 9002812825677532119052) (lf 6912794663) (lf 6912794663)) (lf 3293509)) (node (node (lf 10403094675) (lf 8855274910680699322396) (lf 10403094675) (lf 10403094675)) (node (lf 1564847) (lf 909832139229970470) (lf 1564847) (lf 1564847)) (node (lf 16040943791) (lf 9002839851673342902292) (lf 16040943791) (lf 16040943791)) (lf 3359103)) (node (node (lf 270351) (lf 819750795330633774) (lf 270351) (lf 270351)) (node (lf 761869) (lf 1098986074036666436) (lf 761869) (lf 761869)) (node (lf 16846250203) (lf 801734195516145706) (lf 16846250203) (lf 16846250203)) (lf 13086916652))) (node (node (node (lf 1597579) (lf 702640712344371216) (lf 1597579) (lf 1597579)) (node (lf 26941055131685) (lf 138546787582038) (lf 26941055131685) (lf 26941055131685)) (node (lf 17181671584) (lf 7748515291257270468616) (lf 17181671584) (lf 17181671584)) (node (lf 3522845) (lf 8707854103567829532742) (lf 3522845) (lf 3522845))) (node (node (lf 1155085) (lf 864793387331960856) (lf 1155085) (lf 1155085)) (node (lf 31339772796951) (lf 105013292957716) (lf 31339772796951) (lf 31339772796951)) (node (lf 1621361844068098148) (lf 8707754992490189996044) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3277139)) (node (node (lf 5838675991) (lf 1134992876326535196) (lf 5838675991) (lf 5838675991)) (node (lf 1613893) (lf 990885382885965866) (lf 1613893) (lf 1613893)) (node (lf 140753663541484) (lf 9003001981259928535060) (lf 140753663541484) (lf 140753663541484)) (lf 927831143100301328)) (node (node (lf 1237135) (lf 95663283666990) (lf 1237135) (lf 1237135)) (node (lf 647185) (lf 1044946177043005514) (lf 647185) (lf 647185)) (node (lf 16980484317) (lf 1062947375842476080) (lf 16980484317) (lf 16980484317)) (lf 1135002774548742190))) (node (node (node (lf 10000343173) (lf 8855220860888101011472) (lf 10000343173) (lf 10000343173)) (node (lf 131403384971431) (lf 738665112055087112) (lf 131403384971431) (lf 131403384971431)) (node (lf 1892515) (lf 8117234002149041668108) (lf 1892515) (lf 1892515)) (lf 3162411)) (node (node (lf 3154239499) (lf 138546787287064) (lf 3154239499) (lf 3154239499)) (node (lf 1405189058262908952) (lf 1062930883168428052) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 16040943787) (lf 738671705970737172) (lf 16040943787) (lf 16040943787)) (lf 3195235)) (node (node (lf 6107127819) (lf 864791188308672556) (lf 6107127819) (lf 6107127819)) (node (lf 1908933) (lf 129749620613168) (lf 1908933) (lf 1908933)) (node (lf 68727597867123) (lf 1062939679261065252) (lf 68727597867123) (lf 68727597867123)) (lf 107215269134360)) (node (node (lf 303139) (lf 100063611879478) (lf 303139) (lf 303139)) (node (lf 1089990970752647314) (lf 1062970471157170268) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2056439) (lf 1062958370958917680) (lf 2056439) (lf 2056439)) (lf 105558753960000))) (node (node (node (lf 11208302727) (lf 927820696129224720) (lf 11208302727) (lf 11208302727)) (node (lf 11216124826914795126800) (lf 1062954524547579912) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 7852564517) (lf 6567806579146423091212) (lf 7852564517) (lf 7852564517)) (lf 3326265)) (node (node (lf 3288473613) (lf 85769960390684) (lf 3288473613) (lf 3288473613)) (node (lf 16980123835) (lf 945846088077295652) (lf 16980123835) (lf 16980123835)) (node (lf 1135039063399416036) (lf 882786895388868628) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3342709)) (node (node (lf 10478164982626875817996) (lf 1135012667535654956) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1053962173196812426) (lf 990896933730746424) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 70926621122617) (lf 9003074047650059616292) (lf 70926621122617) (lf 70926621122617)) (lf 107212853395484)) (node (node (lf 1368103) (lf 927847084408291392) (lf 1368103) (lf 1368103)) (node (lf 104575551798932480008470554) (lf 8117197971152999383048) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 17249050817) (lf 9002902918560800620594) (lf 17249050817) (lf 17249050817)) (lf 1135020366734786638)))) (node (node (node (node (lf 90119) (lf 79167790186512) (lf 90119) (lf 90119)) (node (lf 127555698213028) (lf 8053768276) (lf 127555698213028) (lf 127555698213028)) (node (lf 68725718556701) (lf 891787497708060680) (lf 68725718556701) (lf 68725718556701)) (node (lf 3277077) (lf 9002902928456405270596) (lf 3277077) (lf 3277077))) (node (node (lf 5033287691) (lf 119852807585816) (lf 5033287691) (lf 5033287691)) (node (lf 1515685) (lf 945832893937762316) (lf 1515685) (lf 1515685)) (node (lf 16040911047) (lf 8560117989505461846028) (lf 16040911047) (lf 16040911047)) (lf 3227975)) (node (node (lf 14161240211) (lf 8043645193033766928412) (lf 14161240211) (lf 14161240211)) (node (lf 11806492703664705568800) (lf 1062954526560845862) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8855513644349823500462) (lf 8560172037099036901396) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3539327)) (node (node (lf 516123) (lf 837765193840148526) (lf 516123) (lf 516123)) (node (lf 7315431437) (lf 945864786217418822) (lf 7315431437) (lf 7315431437)) (node (lf 68727329366109) (lf 1044928579018031146) (lf 68727329366109) (lf 68727329366109)) (lf 13087211564))) (node (node (node (lf 1089541) (lf 837748699420786704) (lf 1089541) (lf 1089541)) (node (lf 59926403964965) (lf 105014501302310) (lf 59926403964965) (lf 59926403964965)) (node (lf 827427) (lf 8707773004689676255240) (lf 827427) (lf 827427)) (node (lf 3490079) (lf 9002956974950468698186) (lf 3490079) (lf 3490079))) (node (node (lf 24740957888517) (lf 927847081589604376) (lf 24740957888517) (lf 24740957888517)) (node (lf 93696104730989123407855638) (lf 882786897200971796) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16175145189) (lf 8707773006888699510796) (lf 16175145189) (lf 16175145189)) (lf 3359063)) (node (node (lf 100065692762246) (lf 1080949680529866780) (lf 100065692762246) (lf 100065692762246)) (node (lf 12027736550504854511682) (lf 105015306240048) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7852679251) (lf 765702099828031524) (lf 7852679251) (lf 7852679251)) (lf 981874338628845584)) (node (node (lf 2214830097) (lf 1080959575597432878) (lf 2214830097) (lf 2214830097)) (node (lf 1728595) (lf 1098989372571549770) (lf 1728595) (lf 1728595)) (node (lf 1056879) (lf 909828284765110320) (lf 1056879) (lf 1056879)) (lf 878307492936286266))) (node (node (node (lf 11074117765) (lf 8855256889685120040976) (lf 11074117765) (lf 11074117765)) (node (lf 1071961176664227982) (lf 74773166424072) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1990851) (lf 6272631652368769122316) (lf 1990851) (lf 1990851)) (lf 3457325)) (node (node (lf 9731956871) (lf 138546787303448) (lf 9731956871) (lf 9731956871)) (node (lf 1581241) (lf 860280998322323492) (lf 1581241) (lf 1581241)) (node (lf 9224444023324234301610) (lf 8117306064141126238228) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3211625)) (node (node (lf 12550643867) (lf 100063611633708) (lf 12550643867) (lf 12550643867)) (node (lf 127556637982856) (lf 891817741525762098) (lf 127556637982856) (lf 127556637982856)) (node (lf 13724918087124272316500) (lf 8707691955289546227748) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 131954482479128)) (node (node (lf 1351843) (lf 864793388674187322) (lf 1351843) (lf 1351843)) (node (lf 64327135158341) (lf 1062977068226936936) (lf 64327135158341) (lf 64327135158341)) (node (lf 2023615) (lf 1062960569982206000) (lf 2023615) (lf 2023615)) (lf 981891934036115520))) (node (node (node (lf 11208417415) (lf 1080943082923016208) (lf 11208417415) (lf 11208417415)) (node (lf 63225878470707) (lf 860268902083624972) (lf 63225878470707) (lf 63225878470707)) (node (lf 15638241477) (lf 8560054939110678544396) (lf 15638241477) (lf 15638241477)) (lf 3506491)) (node (node (lf 88520417976457) (lf 7600842270470639566876) (lf 88520417976457) (lf 88520417976457)) (node (lf 1581213) (lf 1044925280483532836) (lf 1581213) (lf 1581213)) (node (lf 138554573168868) (lf 990873288056373268) (lf 138554573168868) (lf 138554573168868)) (lf 3424633)) (node (node (lf 10537361549) (lf 5772050476) (lf 10537361549) (lf 10537361549)) (node (lf 893003) (lf 891820491177246788) (lf 893003) (lf 893003)) (node (lf 13872496543863466164280) (lf 828753594659766310) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 89620667629596)) (node (node (lf 12282355879) (lf 105561170018368) (lf 12282355879) (lf 12282355879)) (node (lf 138003542139083) (lf 6789068426640514777096) (lf 138003542139083) (lf 138003542139083)) (node (lf 3162371) (lf 9003056040948131495986) (lf 3162371) (lf 3162371)) (lf 119859854393428)))) (node (node (node (node (lf 1138821) (lf 927820693310210064) (lf 1138821) (lf 1138821)) (node (lf 127555698196616) (lf 1135026961187029076) (lf 127555698196616) (lf 127555698196616)) (node (lf 139103053766813) (lf 7231925392399170682888) (lf 139103053766813) (lf 139103053766813)) (node (lf 3408153) (lf 8707773037675025088580) (lf 3408153) (lf 3408153))) (node (node (lf 11476770955) (lf 819750793317302296) (lf 11476770955) (lf 11476770955)) (node (lf 16443187349) (lf 1044912086343999500) (lf 16443187349) (lf 16443187349)) (node (lf 15503777959) (lf 7453367388276404027404) (lf 15503777959) (lf 15503777959)) (lf 3195211)) (node (node (lf 46731190542357) (lf 927827293198991388) (lf 46731190542357) (lf 46731190542357)) (node (lf 565315) (lf 801734198536060970) (lf 565315) (lf 565315)) (node (lf 7584194665) (lf 7748542319452104507412) (lf 7584194665) (lf 7584194665)) (lf 878287698908119056)) (node (node (lf 86441664369572614215221262) (lf 7600923345159537033262) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 131405532717255) (lf 1044943978019749958) (lf 131405532717255) (lf 131405532717255)) (node (lf 14020102025499227553884) (lf 9002812842170206535722) (lf 14020102025499227553884) (lf 14020102025499227553884)) (lf 864786796906020910))) (node (node (node (lf 4630585349) (lf 79170608922640) (lf 4630585349) (lf 4630585349)) (node (lf 59926672416781) (lf 115461539487826) (lf 59926672416781) (lf 59926672416781)) (node (lf 1892581) (lf 9003001974662858768392) (lf 1892581) (lf 1892581)) (node (lf 3227941) (lf 9003074068540780544074) (lf 3227941) (lf 3227941))) (node (node (lf 702640716170477700) (lf 1080969471201902616) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 9076653869361651925158) (lf 909808494965243924) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7315742795) (lf 9002956940865608237068) (lf 7315742795) (lf 7315742795)) (lf 3539287)) (node (node (lf 31337759285257) (lf 927837185984806956) (lf 31337759285257) (lf 31337759285257)) (node (lf 15503843527) (lf 108864469516336) (lf 15503843527) (lf 15503843527)) (node (lf 16846332147) (lf 8560054952304818077732) (lf 16846332147) (lf 16846332147)) (lf 89619862323216)) (node (node (lf 4362346513) (lf 9298239972726016966702) (lf 4362346513) (lf 4362346513)) (node (lf 102158438020456222141603906) (lf 1044950575089516626) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1007711) (lf 891820483057057840) (lf 1007711) (lf 1007711)) (lf 981886984287633466))) (node (node (node (lf 13221798021) (lf 864770298930003984) (lf 13221798021) (lf 13221798021)) (node (lf 35737416622097) (lf 882780300131205128) (lf 35737416622097) (lf 35737416622097)) (node (lf 7315726437) (lf 8117306059743079727116) (lf 7315726437) (lf 7315726437)) (lf 3162419)) (node (node (lf 13892706443) (lf 819740897712635932) (lf 13892706443) (lf 13892706443)) (node (lf 11585104751532957909018) (lf 860288694903832612) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8389533805) (lf 7748380189865518874644) (lf 8389533805) (lf 8389533805)) (lf 3285391)) (node (node (lf 12550627467) (lf 1080966172666970156) (lf 12550627467) (lf 12550627467)) (node (lf 5302214667) (lf 1044940128856637490) (lf 5302214667) (lf 5302214667)) (node (lf 138554908754148) (lf 8707755005684329529380) (lf 138554908754148) (lf 138554908754148)) (lf 107212853051420)) (node (node (lf 1351717) (lf 981886979388637242) (lf 1351717) (lf 1351717)) (node (lf 51132995510293) (lf 1099008064269221996) (lf 51132995510293) (lf 51132995510293)) (node (lf 8658067577) (lf 1062970465587003440) (lf 8658067577) (lf 8658067577)) (lf 1135014321366990912))) (node (node (node (lf 13745036271621) (lf 9298239956233342550032) (lf 13745036271621) (lf 13745036271621)) (node (lf 12282388627) (lf 860278797688422412) (lf 12282388627) (lf 12282388627)) (node (lf 15906676901) (lf 882782497342357516) (lf 15906676901) (lf 15906676901)) (lf 3440961)) (node (node (lf 87970662170764) (lf 783712105122873372) (lf 87970662170764) (lf 87970662170764)) (node (lf 1564735) (lf 1098968476817285156) (lf 1564735) (lf 1564735)) (node (lf 7449960527) (lf 7748434233061047418900) (lf 7449960527) (lf 7449960527)) (lf 3187075)) (node (node (lf 14832378013) (lf 138546787287084) (lf 14832378013) (lf 14832378013)) (node (lf 5033730061) (lf 945863686705791044) (lf 5033730061) (lf 5033730061)) (node (lf 8389615723) (lf 7231952430489609371686) (lf 8389615723) (lf 8389615723)) (lf 107214061027372)) (node (node (lf 8486322024707295297670) (lf 8855419045659984740416) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1126020867820241050) (lf 9002677715489687502856) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3260675) (lf 7748515317645549535288) (lf 3260675) (lf 3260675)) (lf 13087211604)))) (node (node (node (node (lf 1138823) (lf 79172890460176) (lf 1138823) (lf 1138823)) (node (lf 1053944579064422562) (lf 119854821228630) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 778327) (lf 8117396129536604045320) (lf 778327) (lf 778327)) (node (lf 3391773) (lf 8707854102468317904964) (lf 3391773) (lf 3391773))) (node (node (lf 11476885643) (lf 95665565057048) (lf 11476885643) (lf 11476885643)) (node (lf 16443023509) (lf 860277698713649172) (lf 16443023509) (lf 16443023509)) (node (lf 13282196226605860044900) (lf 8707745985290935238668) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3293521)) (node (node (lf 10537312403) (lf 1134992876326518812) (lf 10537312403) (lf 10537312403)) (node (lf 1614019) (lf 882798991828877354) (lf 1614019) (lf 1614019)) (node (lf 111225898279995991999184944) (lf 8117513229723985657876) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 837759150552727568)) (node (node (lf 1564833) (lf 8855301942174068244526) (lf 1564833) (lf 1564833)) (node (lf 130855776895118) (lf 1098987173548294214) (lf 130855776895118) (lf 130855776895118)) (node (lf 17249050845) (lf 828760191729549360) (lf 17249050845) (lf 17249050845)) (lf 981891932828155950))) (node (node (node (lf 2483200005) (lf 1134986279256424464) (lf 2483200005) (lf 2483200005)) (node (lf 26941189349415) (lf 630578720997998600) (lf 26941189349415) (lf 26941189349415)) (node (lf 1876131) (lf 6789068428839538032652) (lf 1876131) (lf 1876131)) (node (lf 3162407) (lf 8707908158857985982556) (lf 3162407) (lf 3162407))) (node (node (lf 85771370446980) (lf 113257751363608) (lf 85771370446980) (lf 85771370446980)) (node (lf 35737953558553) (lf 990873288258060308) (lf 35737953558553) (lf 35737953558553)) (node (lf 16846266603) (lf 8707908114877520871436) (lf 16846266603) (lf 16846266603)) (lf 3490139)) (node (node (lf 10330428900450345582600) (lf 1080959575597105196) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 13356277897) (lf 120952655151152) (lf 13356277897) (lf 13356277897)) (node (lf 16846315731) (lf 828752495148138532) (lf 16846315731) (lf 16846315731)) (lf 10939105304)) (node (node (lf 12953329809) (lf 864791189650931766) (lf 12953329809) (lf 12953329809)) (node (lf 102158438020456222074355730) (lf 1098993770618060882) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2105595) (lf 1044942872669356080) (lf 2105595) (lf 2105595)) (lf 107214866939962))) (node (node (node (lf 2617434119) (lf 864770301345923088) (lf 2617434119) (lf 2617434119)) (node (lf 62126769446957) (lf 945860934235734024) (lf 62126769446957) (lf 62126769446957)) (node (lf 7852630117) (lf 6272640659568023879692) (lf 7852630117) (lf 7852630117)) (lf 3326259)) (node (node (lf 1187857) (lf 85767544471580) (lf 1187857) (lf 1187857)) (node (lf 16845856939) (lf 891802892548751396) (lf 16845856939) (lf 16845856939)) (node (lf 110016824881924623630630956) (lf 8707628896098669903892) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3178869)) (node (node (lf 51129237020685) (lf 105558888153132) (lf 51129237020685) (lf 51129237020685)) (node (lf 129206509461643) (lf 882810542673657912) (lf 129206509461643) (lf 129206509461643)) (node (lf 7986667575) (lf 9002956954059747770404) (lf 7986667575) (lf 7986667575)) (lf 878307490923020316)) (node (node (lf 1315106069256880132) (lf 1080966173204283450) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12618104422856248672278) (lf 6272523563778688778248) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8658034753) (lf 1099008059235991600) (lf 8658034753) (lf 8658034753)) (lf 981897981551394894))) (node (node (node (lf 1188963496839159814) (lf 85767544340504) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 133603213598867) (lf 860285394758287372) (lf 133603213598867) (lf 133603213598867)) (node (lf 9003074085041038983332) (lf 1044912086343614476) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3547567)) (node (node (lf 3422724115) (lf 7600896313666168111132) (lf 3422724115) (lf 3422724115)) (node (lf 516143) (lf 860285396503117862) (lf 516143) (lf 516143)) (node (lf 16175194343) (lf 7748461254658811691028) (lf 16175194343) (lf 16175194343)) (lf 3416479)) (node (node (lf 14832345229) (lf 131949449314348) (lf 14832345229) (lf 14832345229)) (node (lf 761925) (lf 1044942878508122180) (lf 761925) (lf 761925)) (node (lf 16980599019) (lf 9002893904764476096550) (lf 16980599019) (lf 16980599019)) (lf 105557613084716)) (node (node (lf 12416508041) (lf 1080977167783460942) (lf 12416508041) (lf 12416508041)) (node (lf 6241869909) (lf 7231862342004387381256) (lf 6241869909) (lf 6241869909)) (node (lf 3178761) (lf 9002893914660080746552) (lf 3178761) (lf 3178761)) (lf 13087211606))))) (node (node (node (node (node (lf 155653) (lf 131954482544752) (lf 155653) (lf 155653)) (node (lf 15637717129) (lf 1080977168320561230) (lf 15637717129) (lf 15637717129)) (node (lf 68725718605853) (lf 801715503818473480) (lf 68725718605853) (lf 68725718605853)) (node (lf 3293453) (lf 8707908139066776682552) (lf 3293453) (lf 3293453))) (node (node (lf 1138699) (lf 105557411594264) (lf 1138699) (lf 1138699)) (node (lf 1466517) (lf 891789698409218060) (lf 1466517) (lf 1466517)) (node (lf 16040927463) (lf 7231952416195958210572) (lf 16040927463) (lf 16040927463)) (lf 3342661)) (node (node (lf 12013707411) (lf 837755300651417628) (lf 12013707411) (lf 12013707411)) (node (lf 1581121) (lf 945860936248999974) (lf 1581121) (lf 1581121)) (node (lf 16040911055) (lf 7453367392674450538516) (lf 16040911055) (lf 16040911055)) (lf 3383707)) (node (node (lf 778273) (lf 8855256906177794457646) (lf 778273) (lf 778273)) (node (lf 892941) (lf 1098986069003329604) (lf 892941) (lf 892941)) (node (lf 16846250171) (lf 828755793683021866) (lf 16846250171) (lf 16846250171)) (lf 119859854393388))) (node (node (node (lf 1335443) (lf 702640712478588944) (lf 1335443) (lf 1335443)) (node (lf 26941055131661) (lf 1135039055815180400) (lf 26941055131661) (lf 26941055131661)) (node (lf 843877) (lf 8560172030501967134728) (lf 843877) (lf 843877)) (node (lf 3359007) (lf 8707908146763358076998) (lf 3359007) (lf 3359007))) (node (node (lf 24740957921293) (lf 102260219002904) (lf 24740957921293) (lf 24740957921293)) (node (lf 65424767508531) (lf 860285395295158292) (lf 65424767508531) (lf 65424767508531)) (node (lf 16175145191) (lf 7748542315054057996300) (lf 16175145191) (lf 16175145191)) (lf 3293523)) (node (node (lf 5838921751) (lf 8855419025868775440412) (lf 5838921751) (lf 5838921751)) (node (lf 11953940565910645915652) (lf 1044940128319766570) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 140753663541480) (lf 9003056024455457079316) (lf 140753663541480) (lf 140753663541480)) (lf 89619862028304)) (node (node (lf 1564815) (lf 981880382318870574) (lf 1564815) (lf 1564815)) (node (lf 7583948817) (lf 1044946171204460618) (lf 7583948817) (lf 7583948817)) (node (lf 9445872513900345131228) (lf 1098976173398310960) (lf 9445872513900345131228) (lf 9445872513900345131228)) (lf 1135014320159031342))) (node (node (node (lf 11074084997) (lf 783705508053106704) (lf 11074084997) (lf 11074084997)) (node (lf 855780147877691534) (lf 860278797419986952) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1990891) (lf 8559955859918876213260) (lf 1990891) (lf 1990891)) (lf 3195179)) (node (node (lf 3154239495) (lf 119852807929880) (lf 3154239495) (lf 3154239495)) (node (lf 12953526455) (lf 1098983322371915796) (lf 12953526455) (lf 12953526455)) (node (lf 16846250187) (lf 6789140490831622602772) (lf 16846250187) (lf 16846250187)) (lf 3309923)) (node (node (lf 6107389979) (lf 100061195714604) (lf 6107389979) (lf 6107389979)) (node (lf 1613961) (lf 134153237332016) (lf 1613961) (lf 1613961)) (node (lf 66528306159701) (lf 1098968476816900132) (lf 66528306159701) (lf 66528306159701)) (lf 113262784528408)) (node (node (lf 319523) (lf 1080963973643943990) (lf 319523) (lf 319523)) (node (lf 51132995625029) (lf 1062970465587028060) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056431) (lf 1098987168514752560) (lf 2056431) (lf 2056431)) (lf 107215269298240))) (node (node (node (lf 13355786375) (lf 79170609250320) (lf 13355786375) (lf 13355786375)) (node (lf 11216124835161333661712) (lf 1062924286098661384) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 6778560549) (lf 6789167508031340363788) (lf 6778560549) (lf 6778560549)) (lf 3359035)) (node (node (lf 3288473609) (lf 1134992876326191132) (lf 3288473609) (lf 3288473609)) (node (lf 1532061) (lf 990896932388569124) (lf 1532061) (lf 1532061)) (node (lf 131957302051044) (lf 891794094777827348) (lf 131957302051044) (lf 131957302051044)) (lf 3252619)) (node (node (lf 10478164980977407000588) (lf 113255335444524) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8634058124478159274122) (lf 1044940129259290680) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 66528306077753) (lf 6567806593440074252326) (lf 66528306077753) (lf 66528306077753)) (lf 981891931620196380)) (node (node (lf 10847144912193109418018) (lf 105558888316992) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 104576584825608357357961242) (lf 8559919828922833928200) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105585) (lf 9002920932959310135346) (lf 2105585) (lf 2105585)) (lf 1135020368882270286)))) (node (node (node (node (lf 155655) (lf 783705503086870544) (lf 155655) (lf 155655)) (node (lf 127554490237064) (lf 138546787303508) (lf 127554490237064) (lf 127554490237064)) (node (lf 8389369885) (lf 1044909887320358920) (lf 8389369885) (lf 8389369885)) (node (lf 3293461) (lf 7748542345840383574084) (lf 3293461) (lf 3293461))) (node (node (lf 5033517067) (lf 131948911886360) (lf 5033517067) (lf 5033517067)) (node (lf 1515669) (lf 990896930777956364) (lf 1515669) (lf 1515669)) (node (lf 16040911015) (lf 8707691942095406694412) (lf 16040911015) (lf 16040911015)) (lf 3260743)) (node (node (lf 14161436819) (lf 8855301932278463594524) (lf 14161436819) (lf 14161436819)) (node (lf 11806492703664705503264) (lf 1098983323579875366) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 1974385) (lf 8707745989688981749780) (lf 1974385) (lf 1974385)) (lf 89619861889040)) (node (node (lf 778267) (lf 8043618181331607306286) (lf 778267) (lf 778267)) (node (lf 7315628045) (lf 945864779774967878) (lf 7315628045) (lf 7315628045)) (node (lf 114852675792889672658419804) (lf 1062942977795948586) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 138549404860460))) (node (node (node (lf 872488965) (lf 864770297587662864) (lf 872488965) (lf 872488965)) (node (lf 59926403964941) (lf 105015306608690) (lf 59926403964941) (lf 59926403964941)) (node (lf 876647) (lf 8117513223126915891208) (lf 876647) (lf 876647)) (node (lf 3522847) (lf 8560280153176907939914) (lf 3522847) (lf 3522847))) (node (node (lf 3020136461) (lf 105558753935384) (lf 3020136461) (lf 3020136461)) (node (lf 93696104730989123407757334) (lf 891817739512496148) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1908965) (lf 9002920912068589207564) (lf 1908965) (lf 1908965)) (lf 3408215)) (node (node (lf 13745439023113) (lf 819750793317302316) (lf 13745439023113) (lf 13745439023113)) (node (lf 12027664488512300269574) (lf 105015708942384) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7852679219) (lf 6789167521225479897124) (lf 7852679219) (lf 7852679219)) (lf 981891930814890000)) (node (node (lf 4362346525) (lf 1135002771931185198) (lf 4362346525) (lf 4362346525)) (node (lf 50033618231379) (lf 1098989367538212938) (lf 50033618231379) (lf 50033618231379)) (node (lf 1056863) (lf 1044936275599491120) (lf 1056863) (lf 1056863)) (lf 927843788759089210))) (node (node (node (lf 13221601413) (lf 819734305072136208) (lf 13221601413) (lf 13221601413)) (node (lf 35737416622125) (lf 860285394489851912) (lf 35737416622125) (lf 35737416622125)) (node (lf 1990819) (lf 738667307924226060) (lf 1990819) (lf 1990819)) (lf 3359023)) (node (node (lf 11745239183) (lf 131949449314328) (lf 11745239183) (lf 11745239183)) (node (lf 1531963) (lf 105014366699556) (lf 1531963) (lf 1531963)) (node (lf 1941613) (lf 8707601874500905631764) (lf 1941613) (lf 1941613)) (lf 3309929)) (node (node (lf 14698127515) (lf 1135007169977434156) (lf 14698127515) (lf 14698127515)) (node (lf 1663051) (lf 909832140035276850) (lf 1663051) (lf 1663051)) (node (lf 13724936101522781798484) (lf 7748515306650433257508) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 13087211544)) (node (node (lf 1368227) (lf 8043645209526441345082) (lf 1368227) (lf 1368227)) (node (lf 46734814781461) (lf 1062977062656868447) (lf 46734814781461) (lf 46734814781461)) (node (lf 1958079) (lf 990907372917112880) (lf 1958079) (lf 1958079)) (lf 1080969474624847936))) (node (node (node (lf 13356032135) (lf 79172890968080) (lf 13356032135) (lf 13356032135)) (node (lf 11289920813158002606098) (lf 666609717040283660) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 15638241445) (lf 8707628891700623392780) (lf 15638241445) (lf 15638241445)) (lf 3350935)) (node (node (lf 720655664502898824) (lf 783712102706954268) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 2072769) (lf 1062954526426628132) (lf 2072769) (lf 2072769)) (node (lf 1957999) (lf 1044916484390125588) (lf 1957999) (lf 1957999)) (lf 3449251)) (node (node (lf 10805813397) (lf 119852807913516) (lf 10805813397) (lf 10805813397)) (node (lf 614413) (lf 891820484734795844) (lf 614413) (lf 614413)) (node (lf 13872528070710259417144) (lf 891803990382477350) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 107212853674012)) (node (node (lf 15503581351) (lf 981890277923536960) (lf 15503581351) (lf 15503581351)) (node (lf 121510733373595) (lf 7231790284410349322248) (lf 121510733373595) (lf 121510733373595)) (node (lf 3187075) (lf 9003074055346641010738) (lf 3187075) (lf 3187075)) (lf 131948912214051)))) (node (node (node (node (lf 1204357) (lf 79170474541072) (lf 1204357) (lf 1204357)) (node (lf 32438747504683) (lf 131949449314388) (lf 32438747504683) (lf 32438747504683)) (node (lf 16980353181) (lf 9002812823478508863496) (lf 16980353181) (lf 16980353181)) (node (lf 3424537) (lf 9002920942854914785348) (lf 3424537) (lf 3424537))) (node (node (lf 13624254603) (lf 864786790262095896) (lf 13624254603) (lf 13624254603)) (node (lf 1351829) (lf 1062926485121916940) (lf 1351829) (lf 1351829)) (node (lf 1908841) (lf 7748515293456293724172) (lf 1908841) (lf 1908841)) (lf 3178833)) (node (node (lf 10182728842672787832836) (lf 85767679016988) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 581699) (lf 860288695306485802) (lf 581699) (lf 581699)) (node (lf 62129722695729) (lf 8117477200926966628372) (lf 62129722695729) (lf 62129722695729)) (lf 89619861700624)) (node (node (lf 1319067) (lf 864786791604420654) (lf 1319067) (lf 1319067)) (node (lf 113813078204559) (lf 1044943972181205062) (lf 113813078204559) (lf 113813078204559)) (node (lf 14020102025498824900700) (lf 7231952432688632627242) (lf 14020102025498824900700) (lf 14020102025498824900700)) (lf 878307492130979886))) (node (node (node (lf 1409392645) (lf 981863889644126224) (lf 1409392645) (lf 1409392645)) (node (lf 59926403915789) (lf 127556167467103) (lf 59926403915789) (lf 59926403915789)) (node (lf 1925349) (lf 8707908112678497615880) (lf 1925349) (lf 1925349)) (node (lf 3260709) (lf 8707854110164899299410) (lf 3260709) (lf 3260709))) (node (node (lf 702640716170477700) (lf 113255335444504) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 9076653869361651925142) (lf 945860935041040404) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7315742763) (lf 8560280119092047478796) (lf 7315742763) (lf 7315742763)) (lf 3359067)) (node (node (lf 10330428900450345598996) (lf 95663149137964) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 13893165191) (lf 111063492804656) (lf 13893165191) (lf 13893165191)) (node (lf 16443662547) (lf 8707628904894762926116) (lf 16443662547) (lf 16443662547)) (lf 107212048367632)) (node (node (lf 10805813393) (lf 1135002771931463726) (lf 10805813393) (lf 10805813393)) (node (lf 102157552558725185994768402) (lf 1044950569250971730) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 974943) (lf 909834881834975280) (lf 974943) (lf 974943)) (lf 981891933633462330))) (node (node (node (lf 1105927) (lf 864770299064221712) (lf 1105927) (lf 1105927)) (node (lf 62126769446959) (lf 891817738707189768) (lf 62126769446959) (lf 62126769446959)) (node (lf 7852597349) (lf 8560027917512914272268) (lf 7852597349) (lf 7852597349)) (lf 3195187)) (node (node (lf 11745222791) (lf 837755296490553372) (lf 11745222791) (lf 11745222791)) (node (lf 11585104751532957843482) (lf 882810541331480612) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 68727060930605) (lf 9002758786880050085908) (lf 68727060930605) (lf 68727060930605)) (lf 3457393)) (node (node (lf 14698111115) (lf 102262634922028) (lf 14698111115) (lf 14698111115)) (node (lf 99740291233317385788735498) (lf 1062954527366152242) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023543) (lf 8117477209723059650596) (lf 2023543) (lf 2023543)) (lf 783715955829489692)) (node (node (lf 1315075282931302404) (lf 1080966172667183162) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 64327672045589) (lf 1099008059235991647) (lf 64327672045589) (lf 64327672045589)) (node (lf 8658067569) (lf 1098999263142838320) (lf 8658067569) (lf 8658067569)) (lf 113262784577614))) (node (node (node (lf 9739988966106397196292) (lf 85764859985944) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 16308953267) (lf 860280996711710732) (lf 16308953267) (lf 16308953267)) (node (lf 16443547845) (lf 891789696731316236) (lf 16443547845) (lf 16443547845)) (lf 3473729)) (node (node (lf 87970662170760) (lf 9297942725255005323292) (lf 87970662170760) (lf 87970662170760)) (node (lf 532543) (lf 860280998456541222) (lf 532543) (lf 532543)) (node (lf 7449927727) (lf 9002812830075578630164) (lf 7449927727) (lf 7449927727)) (lf 3219847)) (node (node (lf 10537312397) (lf 131948912230444) (lf 10537312397) (lf 10537312397)) (node (lf 7315628107) (lf 945863680263340100) (lf 7315628107) (lf 7315628107)) (node (lf 8389615707) (lf 8707691956389057855526) (lf 8389615707) (lf 8389615707)) (lf 102265520603180)) (node (node (lf 12416508069) (lf 1080969471739166784) (lf 12416508069) (lf 12416508069)) (node (lf 1126020867820175514) (lf 6272631650169745866760) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3285391) (lf 8117450199120411656248) (lf 3285391) (lf 3285391)) (lf 138551552344148)))) (node (node (node (node (lf 1204359) (lf 702640709660016656) (lf 1204359) (lf 1204359)) (node (lf 1053937981793255562) (lf 1135026961187029078) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 778319) (lf 8707691939896383438856) (lf 778319) (lf 778319)) (node (lf 3440925) (lf 9003002007648207601732) (lf 3440925) (lf 3440925))) (node (node (lf 13624369291) (lf 927841584031383576) (lf 13624369291) (lf 13624369291)) (node (lf 1098979476094877844) (lf 738671709124853780) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 1621357445551800420) (lf 9002893890470824935436) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3342673)) (node (node (lf 85771907383428) (lf 981870486714236956) (lf 85771907383428) (lf 85771907383428)) (node (lf 1630403) (lf 891817740988891178) (lf 1630403) (lf 1630403)) (node (lf 132507192107241) (lf 8707809040083765051412) (lf 132507192107241) (lf 132507192107241)) (lf 878304191582781456)) (node (node (lf 1269911) (lf 864786794020339758) (lf 1269911) (lf 1269911)) (node (lf 130855776862350) (lf 1098987168514957382) (lf 130855776862350) (lf 130855776862350)) (node (lf 139104664527069) (lf 882803388063301680) (lf 139104664527069) (lf 139104664527069)) (lf 1080959579020197934))) (node (node (node (lf 4630683653) (lf 7084333429808762830864) (lf 4630683653) (lf 4630683653)) (node (lf 91277957943850287122169870) (lf 860268901815189512) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1925351) (lf 7231790286609372577804) (lf 1925351) (lf 1925351)) (node (lf 3211559) (lf 9003074078436385194076) (lf 3211559) (lf 3211559))) (node (node (lf 85771571798148) (lf 5772050456) (lf 85771571798148) (lf 85771571798148)) (node (lf 66524816023607) (lf 1044940126843371540) (lf 66524816023607) (lf 66524816023607)) (node (lf 15906726091) (lf 9003056020057410568204) (lf 15906726091) (lf 15906726091)) (lf 3318163)) (node (node (lf 1269787) (lf 95665565057068) (lf 1269787) (lf 1269787)) (node (lf 1908935) (lf 127556167467056) (lf 1908935) (lf 1908935)) (node (lf 16309182643) (lf 882795691481890852) (lf 16309182643) (lf 16309182643)) (lf 13086588952)) (node (node (lf 1319057) (lf 864791189785149494) (lf 1319057) (lf 1319057)) (node (lf 133055538421954) (lf 1098993765584724050) (lf 133055538421954) (lf 133055538421954)) (node (lf 2105591) (lf 1062957271447273520) (lf 2105591) (lf 2105591)) (lf 1135014320964337722))) (node (node (node (lf 4765048839) (lf 9298023783451228373008) (lf 4765048839) (lf 4765048839)) (node (lf 62125695672337) (lf 990896930509520904) (lf 62125695672337) (lf 62125695672337)) (node (lf 7315693637) (lf 8560036924712169029644) (lf 7315693637) (lf 7315693637)) (lf 3359031)) (node (node (lf 1140973577) (lf 85767678689308) (lf 1140973577) (lf 1140973577)) (node (lf 9224227823600260169882) (lf 909832139095752740) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139104396091627) (lf 9002776801278559600660) (lf 139104396091627) (lf 139104396091627)) (lf 3195253)) (node (node (lf 10477894764999764770828) (lf 981890277923356716) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1053962173398212802) (lf 891817741928415288) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16577880247) (lf 8707854084876131860516) (lf 16577880247) (lf 16577880247)) (lf 927831143905607708)) (node (node (lf 10773348923200854310916) (lf 927847081992372288) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12618104422856248573974) (lf 630578717843881992) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8657969217) (lf 9002839868166017318962) (lf 8657969217) (lf 8657969217)) (lf 1080977171206242382))) (node (node (node (lf 1188963496839159812) (lf 85767678558232) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 8929061901273685835922) (lf 860288693293219852) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1892455) (lf 1062926485121531916) (lf 1892455) (lf 1892455)) (lf 3178821)) (node (node (lf 5570207763) (lf 837755298235498524) (lf 5570207763) (lf 5570207763)) (node (lf 1581247) (lf 860288695038050342) (lf 1581247) (lf 1581247)) (node (lf 16175194319) (lf 8117396136133673811988) (lf 16175194319) (lf 16175194319)) (lf 3441021)) (node (node (lf 8117288054694580748428) (lf 1135039055815114796) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 892997) (lf 1044942872669577284) (lf 892997) (lf 892997)) (node (lf 16980599003) (lf 9002956955159259398182) (lf 16980599003) (lf 16980599003)) (lf 107215269134380)) (node (node (lf 15637880999) (lf 981897974504931406) (lf 15637880999) (lf 15637880999)) (node (lf 68725718605909) (lf 8707601867903835865096) (lf 68725718605909) (lf 68725718605909)) (node (lf 3211529) (lf 8707773031077955321912) (lf 3211529) (lf 3211529)) (lf 138551552344150))))) (node (node (node (node (node (lf 286725) (lf 1135039060579942512) (lf 286725) (lf 286725)) (node (lf 15637880969) (lf 119852807929940) (lf 15637880969) (lf 15637880969)) (node (lf 8389369941) (lf 828737101985349640) (lf 8389369941) (lf 8389369941)) (node (lf 3490065) (lf 9003074058645175894072) (lf 3490065) (lf 3490065))) (node (node (lf 2885787659) (lf 113254932512792) (lf 2885787659) (lf 2885787659)) (node (lf 2007219) (lf 909832137485139980) (lf 2007219) (lf 2007219)) (node (lf 16577798375) (lf 7453313345080875483148) (lf 16577798375) (lf 16577798375)) (lf 3162439)) (node (node (lf 14161191059) (lf 7600923335263932383260) (lf 14161191059) (lf 14161191059)) (node (lf 11806208975238511067168) (lf 990896932522786854) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 16040911023) (lf 7748515297854340235284) (lf 16040911023) (lf 16040911023)) (lf 3408255)) (node (node (lf 221207) (lf 819750797746552878) (lf 221207) (lf 221207)) (node (lf 7315628101) (lf 909835989198389318) (lf 7315628101) (lf 7315628101)) (node (lf 16846119099) (lf 882798990016774186) (lf 16846119099) (lf 16846119099)) (lf 131952334995500))) (node (node (node (lf 1597587) (lf 783705503087034384) (lf 1597587) (lf 1597587)) (node (lf 59926672416811) (lf 105012756471820) (lf 59926672416811) (lf 59926672416811)) (node (lf 876645) (lf 8707745983091911983112) (lf 876645) (lf 876645)) (node (lf 3408159) (lf 8117513259410799607882) (lf 3408159) (lf 3408159))) (node (node (lf 1946296333) (lf 981886979388424216) (lf 1946296333) (lf 1946296333)) (node (lf 31339772698647) (lf 860288693830090772) (lf 31339772698647) (lf 31339772698647)) (node (lf 1908967) (lf 8117477196528920117260) (lf 1908967) (lf 1908967)) (lf 3342675)) (node (node (lf 12282159251) (lf 981870488727535644) (lf 12282159251) (lf 12282159251)) (node (lf 125357547602052) (lf 1062954526829281322) (lf 125357547602052) (lf 125357547602052)) (node (lf 140753663525096) (lf 9003074038853966594068) (lf 140753663525096) (lf 140753663525096)) (lf 107212048072720)) (node (node (lf 855771900466610318) (lf 1080959575597416494) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 925713) (lf 1062960575552520266) (lf 925713) (lf 925713)) (node (lf 1056891) (lf 882806686598234160) (lf 1056891) (lf 1056891)) (lf 864791194952532022))) (node (node (node (lf 13221568645) (lf 9297942718657935556624) (lf 13221568645) (lf 13221568645)) (node (lf 1071961176664260774) (lf 860280996443275272) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1925315) (lf 8707529812508821061644) (lf 1925315) (lf 1925315)) (lf 3375405)) (node (node (lf 5301985295) (lf 131948912230424) (lf 5301985295) (lf 5301985295)) (node (lf 1515703) (lf 1098959680724262932) (lf 1515703) (lf 1515703)) (node (lf 16846250155) (lf 7231862348601457147924) (lf 16846250155) (lf 16846250155)) (lf 3342691)) (node (node (lf 10537361555) (lf 100061329932332) (lf 10537361555) (lf 10537361555)) (node (lf 15637979273) (lf 882810542271004722) (lf 15637979273) (lf 15637979273)) (node (lf 68727597867093) (lf 9002812838871671652388) (lf 68727597867093) (lf 68727597867093)) (lf 10939449368)) (node (node (lf 352291) (lf 1135007169977696310) (lf 352291) (lf 352291)) (node (lf 64327672045651) (lf 1098999268176199772) (lf 64327672045651) (lf 64327672045651)) (node (lf 2056383) (lf 990902974870536240) (lf 2056383) (lf 2056383)) (lf 105564055715904))) (node (node (node (lf 11208351879) (lf 1080943082922999824) (lf 11208351879) (lf 11208351879)) (node (lf 1466419) (lf 1098983321566609416) (lf 1466419) (lf 1466419)) (node (lf 15906709733) (lf 7453250294686092181516) (lf 15906709733) (lf 15906709733)) (lf 3391803)) (node (node (lf 82208726765350394861289480) (lf 6862972507520915324956) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 2072763) (lf 990882084351082532) (lf 2072763) (lf 2072763)) (node (lf 138554573168874) (lf 909808493555744788) (lf 138554573168874) (lf 138554573168874)) (lf 3375481)) (node (node (lf 10478164982626875768844) (lf 1080977167783411756) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 614469) (lf 1062954527768805432) (lf 614469) (lf 614469)) (node (lf 13872528070710259515496) (lf 6789167522324991524902) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 1080953531236483100)) (node (node (lf 10847144907794593103878) (lf 981890277923520576) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 104576584825608357357895706) (lf 8707493781512778776584) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17248952513) (lf 9002956961756329164850) (lf 17248952513) (lf 17248952513)) (lf 10939449428)))) (node (node (node (node (lf 77978150488493595035746308) (lf 819734300642705424) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1044936279761125512) (lf 1080983764853276756) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 16980353243) (lf 1062924286098276360) (lf 16980353243) (lf 16980353243)) (node (lf 3326229) (lf 8117477227315245695044) (lf 3326229) (lf 3326229))) (node (node (lf 9597722763) (lf 8053424152) (lf 9597722763) (lf 9597722763)) (node (lf 2007225) (lf 990868890211549196) (lf 2007225) (lf 2007225)) (node (lf 16577781959) (lf 9002839847275296391180) (lf 16577781959) (lf 16577781959)) (lf 3293511)) (node (node (lf 7748434236364146507923) (lf 927827290917290012) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 96718788228421268019740704) (lf 105014769352746) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 62129856946281) (lf 9002893894868871446548) (lf 62129856946281) (lf 62129856946281)) (lf 89619861536784)) (node (node (lf 188431) (lf 837765196256067630) (lf 188431) (lf 188431)) (node (lf 1695823) (lf 990900782491205702) (lf 1695823) (lf 1695823)) (node (lf 14020102025499227619436) (lf 1098971775351783466) (lf 14020102025499227619436) (lf 14020102025499227619436)) (lf 138551552344108))) (node (node (node (lf 1409359877) (lf 927820693310373904) (lf 1409359877) (lf 1409359877)) (node (lf 26941055082509) (lf 105015709261880) (lf 26941055082509) (lf 26941055082509)) (node (lf 942183) (lf 9002956938666584981512) (lf 942183) (lf 942183)) (node (lf 3178789) (lf 8707854105766852788298) (lf 3178789) (lf 3178789))) (node (node (lf 80999653353768227677749252) (lf 105558888153112) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 100617327796375) (lf 891794096455729172) (lf 100617327796375) (lf 100617327796375)) (node (lf 1974505) (lf 8117513225325939146764) (lf 1974505) (lf 1974505)) (lf 3424599)) (node (node (lf 18143619751945) (lf 837765192095219756) (lf 18143619751945) (lf 18143619751945)) (node (lf 12027736546106338197510) (lf 107764957872176) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7718199347) (lf 7453250307880231714852) (lf 7718199347) (lf 7718199347)) (lf 1080953530431176720)) (node (node (lf 2214797329) (lf 981880384332185646) (lf 2214797329) (lf 2214797329)) (node (lf 63227757764691) (lf 990907379560972370) (lf 63227757764691) (lf 63227757764691)) (node (lf 1007735) (lf 1062950674377408560) (lf 1007735) (lf 1007735)) (lf 927848738104918074))) (node (node (node (lf 11074183301) (lf 7084387473004291375120) (lf 11074183301) (lf 11074183301)) (node (lf 26941189365777) (lf 860288693024784392) (lf 26941189365777) (lf 26941189365777)) (node (lf 8929278100447367282850) (lf 6789140486433576091660) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3506479)) (node (node (lf 13892722831) (lf 1135039055815114776) (lf 13892722831) (lf 13892722831)) (node (lf 32439015923739) (lf 90166329212964) (lf 32439015923739) (lf 32439015923739)) (node (lf 7584194667) (lf 9002749779680795328532) (lf 7584194667) (lf 7584194667)) (lf 3342697)) (node (node (lf 12550627475) (lf 864793387331960876) (lf 12550627475) (lf 12550627475)) (node (lf 6107553867) (lf 945860937054306354) (lf 6107553867) (lf 6107553867)) (node (lf 16980549875) (lf 8707745998485074772004) (lf 16980549875) (lf 16980549875)) (lf 138551552344088)) (node (node (lf 1400995) (lf 8855301948771138011194) (lf 1400995) (lf 1400995)) (node (lf 64327135158293) (lf 1099005865245966440) (lf 64327135158293) (lf 64327135158293)) (node (lf 1153058960071049406) (lf 1062964968028782640) (lf 1153058960071049406) (lf 1153058960071049406)) (lf 1080971125838446656))) (node (node (node (lf 1122313) (lf 1134986279256768528) (lf 1122313) (lf 1122313)) (node (lf 11289920815357025861650) (lf 860277698176778252) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 16443613413) (lf 9002776796880513089548) (lf 16443613413) (lf 16443613413)) (lf 3375425)) (node (node (lf 720655664502898824) (lf 8043564128240474112028) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 2072733) (lf 1062939679261450276) (lf 2072733) (lf 2072733)) (node (lf 7584211023) (lf 1062930883168043028) (lf 7584211023) (lf 7584211023)) (lf 3506553)) (node (node (lf 10805813389) (lf 131948912214060) (lf 10805813389) (lf 10805813389)) (node (lf 6241738821) (lf 909834889686761540) (lf 6241738821) (lf 6241738821)) (node (lf 13872528070710125199416) (lf 1062940778772693030) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 1135014318951071772)) (node (node (lf 12282290311) (lf 1080969471202082880) (lf 12282290311) (lf 12282290311)) (node (lf 1126020867820241098) (lf 7748299118475156291592) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3195139) (lf 7305793459875714990136) (lf 3195139) (lf 3195139)) (lf 131948912214083)))) (node (node (node (node (lf 1335429) (lf 79170608758800) (lf 1335429) (lf 1335429)) (node (lf 90068884478223274941366282) (lf 1135039055815114836) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 138553297944732) (lf 7231952413996934955016) (lf 138553297944732) (lf 138553297944732)) (node (lf 3490073) (lf 8117513256112264724548) (lf 3490073) (lf 3490073))) (node (node (lf 11476787339) (lf 95663149137944) (lf 11476787339) (lf 11476787339)) (node (lf 2007205) (lf 1098983321835044876) (lf 2007205) (lf 2007205)) (node (lf 66528037642343) (lf 8117450174931155845132) (lf 66528037642343) (lf 66528037642343)) (lf 3211601)) (node (node (lf 10182981044251920580612) (lf 981870486714220572) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 614467) (lf 828755796300333098) (lf 614467) (lf 614467)) (node (lf 7584194609) (lf 8707773011286746021908) (lf 7584194609) (lf 7584194609)) (lf 107212047745040)) (node (node (lf 1319063) (lf 864786791738638382) (lf 1319063) (lf 1319063)) (node (lf 130855776895174) (lf 1062958376529264710) (lf 130855776895174) (lf 130855776895174)) (node (lf 16980599021) (lf 8707691958588081111082) (lf 16980599021) (lf 16980599021)) (lf 95668451049518))) (node (node (node (lf 2483134469) (lf 1080943082922672144) (lf 2483134469) (lf 2483134469)) (node (lf 11068532859376786292748) (lf 129755190755423) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1990885) (lf 6051198665889813790732) (lf 1990885) (lf 1990885)) (node (lf 3309861) (lf 9003002015344788996178) (lf 3309861) (lf 3309861))) (node (node (lf 79174300680324) (lf 113255469662232) (lf 79174300680324) (lf 79174300680324)) (node (lf 9076653869361651826838) (lf 945837291984273428) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7181262891) (lf 8707854071681992327180) (lf 7181262891) (lf 7181262891)) (lf 3391835)) (node (node (lf 10330428896601853558792) (lf 95663283355692) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1035941177349128326) (lf 115461539381296) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16443662515) (lf 9002776810074652622884) (lf 16443662515) (lf 16443662515)) (lf 1134996725959720976)) (node (node (lf 12953329821) (lf 7084387493895012302902) (lf 12953329821) (lf 12953329821)) (node (lf 102158438002440724053245970) (lf 1062964973599031378) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 909407) (lf 945863679390810160) (lf 909407) (lf 909407)) (lf 1080971125435793466))) (node (node (node (lf 2617319431) (lf 8043645186436697161744) (lf 2617319431) (lf 2617319431)) (node (lf 62125695688721) (lf 891787499385962504) (lf 62125695688721) (lf 62125695688721)) (node (lf 7047258181) (lf 8707601870102859120652) (lf 7047258181) (lf 7047258181)) (lf 3277107)) (node (node (lf 13892706439) (lf 864776894657429532) (lf 13892706439) (lf 13892706439)) (node (lf 12550824107) (lf 882795693293994020) (lf 12550824107) (lf 12550824107)) (node (lf 7584194605) (lf 6789167512429386874900) (lf 7584194605) (lf 7584194605)) (lf 3482023)) (node (node (lf 14698373275) (lf 927847081589604396) (lf 14698373275) (lf 14698373275)) (node (lf 129207314800843) (lf 1062947375842844722) (lf 129207314800843) (lf 129207314800843)) (node (lf 8121147479) (lf 8707773020082839044132) (lf 8121147479) (lf 8121147479)) (lf 837759151358033948)) (node (node (lf 1315106069726666786) (lf 8855419042361449857082) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 64327135043605) (lf 5460866824533992112136) (lf 64327135043605) (lf 64327135043605)) (node (lf 8658067521) (lf 1062977062656868400) (lf 8658067521) (lf 8658067521)) (lf 113262784593998))) (node (node (node (lf 1188959098322862084) (lf 783712100156669976) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12550824083) (lf 765688908842614796) (lf 12550824083) (lf 12550824083)) (node (lf 16443547813) (lf 909804095509233676) (lf 16443547813) (lf 16443547813)) (lf 3506497)) (node (node (lf 87970662154376) (lf 819740899860201500) (lf 87970662154376) (lf 87970662154376)) (node (lf 516155) (lf 765703202493775910) (lf 516155) (lf 516155)) (node (lf 7449731119) (lf 7231952420594004721684) (lf 7449731119) (lf 7449731119)) (lf 3375485)) (node (node (lf 121506572181645) (lf 1080983764853276716) (lf 121506572181645) (lf 121506572181645)) (node (lf 6241738765) (lf 990899682979577924) (lf 6241738765) (lf 6241738765)) (node (lf 8389615675) (lf 7748515307749944885286) (lf 8389615675) (lf 8389615675)) (lf 107214866432044)) (node (node (lf 11208532105) (lf 9298239982621621616704) (lf 11208532105) (lf 11208532105)) (node (lf 1126020317460381850) (lf 738665108900970504) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3293443) (lf 8560172056890246201400) (lf 3293443) (lf 3293443)) (lf 119859854393430)))) (node (node (node (node (lf 1204363) (lf 6420169578360718196752) (lf 1204363) (lf 1204363)) (node (lf 1053944578863022218) (lf 131949449314390) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 2105565) (lf 9002839845076273135624) (lf 2105565) (lf 2105565)) (node (lf 3473693) (lf 8707908145663846449220) (lf 3473693) (lf 3473693))) (node (node (lf 13624500363) (lf 100061195714584) (lf 13624500363) (lf 13624500363)) (node (lf 1499191) (lf 860278798225293332) (lf 1499191) (lf 1499191)) (node (lf 1621361843598311524) (lf 8117459182130410602508) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3162451)) (node (node (lf 1237015) (lf 1080949679992782876) (lf 1237015) (lf 1237015)) (node (lf 1663171) (lf 909832139498405930) (lf 1663171) (lf 1663171)) (node (lf 1153054011731837160) (lf 9002956945263654748180) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 864780748316999696)) (node (node (lf 1269903) (lf 9298023799943902789678) (lf 1269903) (lf 1269903)) (node (lf 1071970524325265550) (lf 945866978798223434) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16980549869) (lf 891810587452260400) (lf 16980549869) (lf 16980549869)) (lf 95668451344430))) (node (node (node (lf 4630814725) (lf 783705505637187600) (lf 4630814725) (lf 4630814725)) (node (lf 91277957943850287122137102) (lf 666607518017028104) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1990887) (lf 7453151215494289850380) (lf 1990887) (lf 1990887)) (node (lf 3260711) (lf 9003074085033454960744) (lf 3260711) (lf 3260711))) (node (node (lf 1171471) (lf 131948912214040) (lf 1171471) (lf 1171471)) (node (lf 66524279136281) (lf 1044916484390510612) (lf 66524279136281) (lf 66524279136281)) (node (lf 15906726059) (lf 9003074034455920082956) (lf 15906726059) (lf 15906726059)) (lf 3514795)) (node (node (lf 3959660571) (lf 1135002771930857516) (lf 3959660571) (lf 3959660571)) (node (lf 1630345) (lf 127550328922160) (lf 1630345) (lf 1630345)) (node (lf 9224480056519836713138) (lf 990882084149395492) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 95668450738200)) (node (node (lf 1581217) (lf 8855301946572114755638) (lf 1581217) (lf 1581217)) (node (lf 119860928987282) (lf 1044956072647655516) (lf 119860928987282) (lf 119860928987282)) (node (lf 2105583) (lf 1098986069003108400) (lf 2105583) (lf 2105583)) (lf 927847087293972544))) (node (node (node (lf 9597689991) (lf 927820693713305616) (lf 9597689991) (lf 9597689991)) (node (lf 62126769446929) (lf 1044940126038065160) (lf 62126769446929) (lf 62126769446929)) (node (lf 7315693605) (lf 8707610877302113878028) (lf 7315693605) (lf 7315693605)) (lf 3424567)) (node (node (lf 26939175837705) (lf 981870486713892892) (lf 26939175837705) (lf 26939175837705)) (node (lf 1581243) (lf 909817291058266148) (lf 1581243) (lf 1581243)) (node (lf 139104396091621) (lf 801722100888240148) (lf 139104396091621) (lf 139104396091621)) (lf 3277173)) (node (node (lf 85837127537679366701088780) (lf 1080969471201902636) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 981897982089117834) (lf 909832140437930040) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16577781943) (lf 9003001990056021557284) (lf 16577781943) (lf 16577781943)) (lf 927848736091652124)) (node (node (lf 1351813) (lf 927847082126590016) (lf 1351813) (lf 1351813)) (node (lf 1794139) (lf 6789032397843495747592) (lf 1794139) (lf 1794139)) (node (lf 17249050865) (lf 8707746006181656166450) (lf 17249050865) (lf 17249050865)) (lf 1080977173353726030))) (node (node (node (lf 1122439) (lf 95660598984728) (lf 1122439) (lf 1122439)) (node (lf 1515699) (lf 882810539720867852) (lf 1515699) (lf 1515699)) (node (lf 7047274567) (lf 7231925394598193938444) (lf 7047274567) (lf 7047274567)) (lf 3195205)) (node (node (lf 5570453523) (lf 837755298369716252) (lf 5570453523) (lf 5570453523)) (node (lf 1564859) (lf 882810541465698342) (lf 1564859) (lf 1564859)) (node (lf 16175194287) (lf 8560117993903508357140) (lf 16175194287) (lf 16175194287)) (lf 3506557)) (node (node (lf 270363) (lf 138546787581996) (lf 270363) (lf 270363)) (node (lf 565261) (lf 1062957277017636932) (lf 565261) (lf 565261)) (node (lf 16846315739) (lf 8707854085975643488294) (lf 16846315739) (lf 16846315739)) (lf 113260637044780)) (node (node (lf 15637733513) (lf 1080977167783477326) (lf 15637733513) (lf 15637733513)) (node (lf 51133398294557) (lf 6789149491433807593480) (lf 51133398294557) (lf 51133398294557)) (node (lf 3260681) (lf 9002956965054864048184) (lf 3260681) (lf 3260681)) (lf 1080983770423492698))))) (node (node (node (node (node (lf 548869) (lf 138551552344184) (lf 548869) (lf 548869)) (node (lf 101166211170440) (lf 131948912230484) (lf 101166211170440) (lf 101166211170440)) (node (lf 6241820701) (lf 882780298319101960) (lf 6241820701) (lf 6241820701)) (node (lf 3195157) (lf 8707755023276515573828) (lf 3195157) (lf 3195157))) (node (node (lf 5033271307) (lf 5637505048) (lf 5033271307) (lf 5033271307)) (node (lf 16443138213) (lf 909804096918732812) (lf 16443138213) (lf 16443138213)) (node (lf 15638257831) (lf 8117396131735627300876) (lf 15638257831) (lf 15638257831)) (lf 3211591)) (node (node (lf 14161207443) (lf 864776896133988380) (lf 14161207443) (lf 14161207443)) (node (lf 11806492703664705568816) (lf 1044940128051331110) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 16040714415) (lf 8117450179329202356244) (lf 16040714415) (lf 16040714415)) (lf 3441023)) (node (node (lf 221199) (lf 7084387489496965791790) (lf 221199) (lf 221199)) (node (lf 6241689613) (lf 909835982755938374) (lf 6241689613) (lf 6241689613)) (node (lf 2072701) (lf 990885382684278826) (lf 2072701) (lf 2072701)) (lf 10939727916))) (node (node (node (lf 7158066364012550996100) (lf 819734300642869264) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 105014367084580) (lf 24741897609229) (lf 24741897609229)) (node (lf 942181) (lf 9002893888271801679880) (lf 942181) (lf 942181)) (node (lf 3440927) (lf 8707809069770579001418) (lf 3440927) (lf 3440927))) (node (node (lf 3020038157) (lf 102262634922008) (lf 3020038157) (lf 3020038157)) (node (lf 30239992635415) (lf 882810540257738772) (lf 30239992635415) (lf 30239992635415)) (node (lf 16175145189) (lf 8560199054298754662412) (lf 16175145189) (lf 16175145189)) (lf 3391829)) (node (node (lf 12282159239) (lf 9298140883638609985564) (lf 12282159239) (lf 12282159239)) (node (lf 1630279) (lf 1098983323848310826) (lf 1630279) (lf 1630279)) (node (lf 1990771) (lf 6272640672762163413028) (lf 1990771) (lf 1990771)) (lf 89619862044688)) (node (node (lf 2214830105) (lf 95665565368366) (lf 2214830105) (lf 2214830105)) (node (lf 184725470298128) (lf 1062960569982378058) (lf 184725470298128) (lf 184725470298128)) (node (lf 1056887) (lf 891813885987192880) (lf 1056887) (lf 1056887)) (lf 864793393975787578))) (node (node (node (lf 10000375941) (lf 7084369458605781860368) (lf 10000375941) (lf 10000375941)) (node (lf 1071961176664260750) (lf 105012487651336) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1925283) (lf 9002677717688710758412) (lf 1925283) (lf 1925283)) (lf 3391789)) (node (node (lf 9731956875) (lf 8053768216) (lf 9731956875) (lf 9731956875)) (node (lf 12953526455) (lf 860278799299035172) (lf 12953526455) (lf 12953526455)) (node (lf 15772246187) (lf 7748371182666264117268) (lf 15772246187) (lf 15772246187)) (lf 3178857)) (node (node (lf 10537361547) (lf 1080963973643681836) (lf 10537361547) (lf 10537361547)) (node (lf 1908873) (lf 882803389875388466) (lf 1908873) (lf 1908873)) (node (lf 13724936103172250681444) (lf 7231952429390097743908) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 13086933016)) (node (node (lf 417827) (lf 1080963974181027894) (lf 417827) (lf 417827)) (node (lf 51132995624981) (lf 1098999263142862940) (lf 51132995624981) (lf 51132995624981)) (node (lf 2023663) (lf 1044946171204288560) (lf 2023663) (lf 2023663)) (lf 107215269314624))) (node (node (node (lf 13355835527) (lf 981863889644470288) (lf 13355835527) (lf 13355835527)) (node (lf 32439284424723) (lf 1098953083654496264) (lf 32439284424723) (lf 32439284424723)) (node (lf 16443580645) (lf 8117333081340843999244) (lf 16443580645) (lf 16443580645)) (lf 3473723)) (node (node (lf 79724190736521) (lf 7084333436405832597532) (lf 79724190736521) (lf 79724190736521)) (node (lf 16980074653) (lf 1044940127917113380) (lf 16980074653) (lf 16980074653)) (node (lf 138554371817700) (lf 945837291111579668) (lf 138554371817700) (lf 138554371817700)) (lf 3408249)) (node (node (lf 10537361557) (lf 113257751363628) (lf 10537361557) (lf 10537361557)) (node (lf 761931) (lf 1098983324787834936) (lf 761931) (lf 761931)) (node (lf 13872528070710259515448) (lf 8707628905994274553894) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 1080971123422527516)) (node (node (lf 10847144912192639614982) (lf 1080969471202066496) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 121510733439179) (lf 6051198663690790535176) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105537) (lf 9003001997752602951730) (lf 2105537) (lf 2105537)) (lf 13086933076)))) (node (node (node (node (lf 1106053) (lf 864770297587499024) (lf 1106053) (lf 1106053)) (node (lf 127555698213000) (lf 119854821228628) (lf 127555698213000) (lf 127555698213000)) (node (lf 14832853149) (lf 1098953083654111240) (lf 14832853149) (lf 14832853149)) (node (lf 3375385) (lf 8560199085085080240196) (lf 3375385) (lf 3375385))) (node (node (lf 10403029131) (lf 138546786959384) (lf 10403029131) (lf 10403029131)) (node (lf 12416491669) (lf 1044940126306500620) (lf 12416491669) (lf 12416491669)) (node (lf 16577781927) (lf 7305793435686459179020) (lf 16577781927) (lf 16577781927)) (lf 3342663)) (node (node (lf 1220629) (lf 8043708243428550230044) (lf 1220629) (lf 1220629)) (node (lf 1153027620231119008) (lf 860285396771553322) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 70926084186217) (lf 9002902902068126203924) (lf 70926084186217) (lf 70926084186217)) (lf 734172510832263184)) (node (node (lf 778263) (lf 9297996778346138517550) (lf 778263) (lf 778263)) (node (lf 5302214727) (lf 990900776048754758) (lf 5302214727) (lf 5302214727)) (node (lf 14020102025499227619420) (lf 6789203553321033809962) (lf 14020102025499227619420) (lf 14020102025499227619420)) (lf 878304193596047406))) (node (node (node (lf 2483101701) (lf 79170474704912) (lf 2483101701) (lf 2483101701)) (node (lf 59926672416805) (lf 107764958093380) (lf 59926672416805) (lf 59926672416805)) (node (lf 106994141370981130044981282) (lf 8707854069482969071624) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195173) (lf 9003002010946742485066) (lf 3195173) (lf 3195173))) (node (node (lf 86321394720901) (lf 981890277923356696) (lf 86321394720901) (lf 86321394720901)) (node (lf 7010591510958326464662) (lf 909832138022010900) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1925227) (lf 8560235083095773691916) (lf 1925227) (lf 1925227)) (lf 3490135)) (node (node (lf 31338296188949) (lf 864786790262095916) (lf 31338296188949) (lf 31338296188949)) (node (lf 12027736550504384708614) (lf 107758515421232) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577896691) (lf 8117333094534983532580) (lf 16577896691) (lf 16577896691)) (lf 1080971122617221136)) (node (node (lf 4362346521) (lf 1080959576134516782) (lf 4362346521) (lf 4362346521)) (node (lf 50033618214931) (lf 990907373118521426) (lf 50033618214931) (lf 50033618214931)) (node (lf 1007727) (lf 1098979471933243440) (lf 1007727) (lf 1007727)) (lf 107214866645050))) (node (node (node (lf 13221666949) (lf 7600923328666862616592) (lf 13221666949) (lf 13221666949)) (node (lf 62125695688749) (lf 882810539452432392) (lf 62125695688749) (lf 62125695688749)) (node (lf 1876069) (lf 7231862344203410636812) (lf 1876069) (lf 1876069)) (lf 3244337)) (node (node (lf 11745222795) (lf 783712100156801052) (lf 11745222795) (lf 11745222795)) (node (lf 67623924949035) (lf 860285396368900132) (lf 67623924949035) (lf 67623924949035)) (node (lf 8389501035) (lf 7231871355800711905300) (lf 8389501035) (lf 8389501035)) (lf 3244397)) (node (node (lf 14698111123) (lf 102260219002924) (lf 14698111123) (lf 14698111123)) (node (lf 7181295691) (lf 990896933328093234) (lf 7181295691) (lf 7181295691)) (node (lf 16980549861) (lf 9002893903664964468772) (lf 16980549861) (lf 16980549861)) (lf 89620667007004)) (node (node (lf 1466531) (lf 864793391090106426) (lf 1466531) (lf 1466531)) (node (lf 64327672045637) (lf 1099005860212703327) (lf 64327672045637) (lf 64327672045637)) (node (lf 2105473) (lf 1098993765584617520) (lf 2105473) (lf 2105473)) (lf 107215269593152))) (node (node (node (lf 13745036271623) (lf 1080943083460100112) (lf 13745036271623) (lf 13745036271623)) (node (lf 12550856883) (lf 738667311078342668) (lf 12550856883) (lf 12550856883)) (node (lf 15906676933) (lf 828739301008605196) (lf 15906676933) (lf 15906676933)) (lf 3408193)) (node (node (lf 79724123619464) (lf 8855220867485170778140) (lf 79724123619464) (lf 79724123619464)) (node (lf 138551351525532) (lf 1098983323445657636) (lf 138551351525532) (lf 138551351525532)) (node (lf 7584210991) (lf 1098959680723877908) (lf 7584210991) (lf 7584210991)) (lf 3539321)) (node (node (lf 121506840682637) (lf 8053751852) (lf 121506840682637) (lf 121506840682637)) (node (lf 7315480645) (lf 909834883244310596) (lf 7315480645) (lf 7315480645)) (node (lf 8389615731) (lf 9002812839971183280166) (lf 8389615731) (lf 8389615731)) (lf 95668450738220)) (node (node (lf 15503646887) (lf 1135012667535835200) (lf 15503646887) (lf 15503646887)) (node (lf 990912328639266970) (lf 8117233999950018412552) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3219847) (lf 7453367412465659838520) (lf 3219847) (lf 3219847)) (lf 131954482479188)))) (node (node (node (node (lf 1597573) (lf 1080943082922508304) (lf 1597573) (lf 1597573)) (node (lf 837765199679471754) (lf 1080983764853276758) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 778331) (lf 7305739390291907379208) (lf 778331) (lf 778331)) (node (lf 3375389) (lf 9002956971651933814852) (lf 3375389) (lf 3375389))) (node (node (lf 13624270987) (lf 1080959575597105176) (lf 13624270987) (lf 13624270987)) (node (lf 2007189) (lf 1098955282677751820) (lf 2007189) (lf 2007189)) (node (lf 13282196226605860044900) (lf 8560172032700990390284) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3244369)) (node (node (lf 10182981046450943836164) (lf 1080949679992766492) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 680003) (lf 882810541734133802) (lf 680003) (lf 680003)) (node (lf 7584161841) (lf 9002920916466635718676) (lf 7584161841) (lf 7584161841)) (lf 819744752043212816)) (node (node (lf 1319055) (lf 8043645202929371578414) (lf 1319055) (lf 1319055)) (node (lf 113813011087502) (lf 1062958370959122502) (lf 113813011087502) (lf 113813011087502)) (node (lf 17249050861) (lf 8707908131370195288106) (lf 17249050861) (lf 17249050861)) (lf 107214061338670))) (node (node (node (lf 4630618117) (lf 79172890624016) (lf 4630618117) (lf 4630618117)) (node (lf 1433647) (lf 860264503768612872) (lf 1433647) (lf 1433647)) (node (lf 1876163) (lf 6272559594774731063308) (lf 1876163) (lf 1876163)) (node (lf 3326245) (lf 9003074072938827055186) (lf 3326245) (lf 3326245))) (node (node (lf 85771571798154) (lf 1080977167783411736) (lf 85771571798154) (lf 85771571798154)) (node (lf 1515577) (lf 990896931314827284) (lf 1515577) (lf 1515577)) (node (lf 16040960235) (lf 9003001976861882023948) (lf 16040960235) (lf 16040960235)) (lf 3440987)) (node (node (lf 10330428900450345598984) (lf 981880382318559276) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1630405) (lf 120959097602096) (lf 1630405) (lf 1630405)) (node (lf 16577880275) (lf 801730896981262372) (lf 16577880275) (lf 16577880275)) (lf 1135014318145765392)) (node (node (lf 1319069) (lf 7600923349557583544374) (lf 1319069) (lf 1319069)) (node (lf 102158438020455122562727954) (lf 1062964968028889170) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 115457138689183988937637950) (lf 990899676335603760) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 102265521111098))) (node (node (node (lf 4764803079) (lf 8855301925681393827856) (lf 4764803079) (lf 4764803079)) (node (lf 35737416605713) (lf 909832137216704520) (lf 35737416605713) (lf 35737416605713)) (node (lf 7047258149) (lf 9002749775282748817420) (lf 7047258149) (lf 7047258149)) (lf 3309875)) (node (node (lf 13892968591) (lf 927827290380140572) (lf 13892968591) (lf 13892968591)) (node (lf 12550758555) (lf 891817740586237988) (lf 12550758555) (lf 12550758555)) (node (lf 8389500973) (lf 8117333085738890510356) (lf 8389500973) (lf 8389500973)) (lf 3539313)) (node (node (lf 1286173) (lf 105558753935404) (lf 1286173) (lf 1286173)) (node (lf 120410416439435) (lf 1098983324385181746) (lf 120410416439435) (lf 120410416439435)) (node (lf 8121147447) (lf 8117513238520078680100) (lf 8121147447) (lf 8121147447)) (lf 864780749122306076)) (node (node (lf 10773348923200854310916) (lf 981886981401952314) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12544308438262509879316) (lf 6051162634893771505672) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8658034801) (lf 1099005860212703280) (lf 8658034801) (lf 8658034801)) (lf 981897979403911246))) (node (node (node (lf 1188963496369373188) (lf 837755296490422296) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 16308986035) (lf 105012756086796) (lf 16308986035) (lf 16308986035)) (node (lf 15369543845) (lf 990868890009862156) (lf 15369543845) (lf 15369543845)) (lf 3522881)) (node (node (lf 1204243) (lf 7084387479601361141788) (lf 1204243) (lf 1204243)) (node (lf 516151) (lf 105014500917286) (lf 516151) (lf 516151)) (node (lf 16175194347) (lf 7305739396888977145876) (lf 16175194347) (lf 16175194347)) (lf 3391869)) (node (node (lf 14832345237) (lf 119854821228588) (lf 14832345237) (lf 14832345237)) (node (lf 7315480589) (lf 990899676537126980) (lf 7315480589) (lf 7315480589)) (node (lf 8255135803) (lf 8707745999584586399782) (lf 8255135803) (lf 8255135803)) (lf 105564055535660)) (node (node (lf 15637733541) (lf 113255469711438) (lf 15637733541) (lf 15637733541)) (node (lf 1810525) (lf 6789140484234552836104) (lf 1810525) (lf 1810525)) (node (lf 3350935) (lf 8707746009480191049784) (lf 3350935) (lf 3350935)) (lf 131954482479190)))) (node (node (node (node (lf 1335435) (lf 7084252365015470014480) (lf 1335435) (lf 1335435)) (node (lf 8633913991695749628042) (lf 1135039055815114838) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1810593) (lf 7453367386077380771848) (lf 1810593) (lf 1810593)) (node (lf 3490077) (lf 9003074065242245660740) (lf 3490077) (lf 3490077))) (node (node (lf 7453250302387237781643) (lf 1080963973643681816) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339772796967) (lf 860280997248581652) (lf 31339772796967) (lf 31339772796967)) (node (lf 1621361844068098150) (lf 8560181039900245147660) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3195219)) (node (node (lf 3691192343) (lf 85769960734748) (lf 3691192343) (lf 3691192343)) (node (lf 1728707) (lf 990896932791222314) (lf 1728707) (lf 1728707)) (node (lf 132507124990184) (lf 8707854076080038838292) (lf 132507124990184) (lf 132507124990184)) (lf 878307490117713936)) (node (node (lf 1564827) (lf 927837188803641390) (lf 1564827) (lf 1564827)) (node (lf 925775) (lf 990902975072010314) (lf 925775) (lf 925775)) (node (lf 16980549853) (lf 1044932977064558640) (lf 16980549853) (lf 16980549853)) (lf 107214061633582))) (node (node (node (lf 9463472261) (lf 783705505771405328) (lf 9463472261) (lf 9463472261)) (node (lf 96218744414351) (lf 860277697908342792) (lf 96218744414351) (lf 96218744414351)) (node (lf 1892547) (lf 7748299120674179547148) (lf 1892547) (lf 1892547)) (lf 3309863)) (node (node (lf 3154255887) (lf 8053751832) (lf 3154255887) (lf 3154255887)) (node (lf 66524816023577) (lf 1062954525352886292) (lf 66524816023577) (lf 66524816023577)) (node (lf 16040943819) (lf 6272631656766815633428) (lf 16040943819) (lf 16040943819)) (lf 3162467)) (node (node (lf 6107144219) (lf 837769590141796396) (lf 6107144219) (lf 6107144219)) (node (lf 15637995657) (lf 129755190755376) (lf 15637995657) (lf 15637995657)) (node (lf 2007157) (lf 1044925280483147812) (lf 2007157) (lf 2007157)) (lf 102265520603160)) (node (node (lf 1335331) (lf 927841586850152502) (lf 1335331) (lf 1335331)) (node (lf 133055068520594) (lf 1044956066809110620) (lf 133055068520594) (lf 133055068520594)) (node (lf 2105535) (lf 1044943972181000240) (lf 2105535) (lf 2105535)) (lf 927848738507571264))) (node (node (node (lf 10134560903) (lf 927820693847523344) (lf 10134560903) (lf 10134560903)) (node (lf 11215908654132681342992) (lf 1044909887320743944) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7852564549) (lf 765688905688498188) (lf 7852564549) (lf 7852564549)) (lf 3506487)) (node (node (lf 1140957193) (lf 1080949679992438812) (lf 1140957193) (lf 1140957193)) (node (lf 12953542813) (lf 945860936114782244) (lf 12953542813) (lf 12953542813)) (node (lf 1135039063399416036) (lf 828743699055116308) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3309941)) (node (node (lf 10478164982626875818004) (lf 105561169854508) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1053955576127045770) (lf 945860937456959544) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 135805928259766) (lf 8707908128071660404772) (lf 135805928259766) (lf 135805928259766)) (lf 107212853379100)) (node (node (lf 1876133) (lf 8855365002464456196160) (lf 1876133) (lf 1876133)) (node (lf 51133398278219) (lf 7231754255613330292744) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105597) (lf 9002893911361545863218) (lf 2105597) (lf 2105597)) (lf 113262784872526))) (node (node (node (lf 1122437) (lf 100059182366744) (lf 1122437) (lf 1122437)) (node (lf 12416606357) (lf 882782499154460684) (lf 12416606357) (lf 12416606357)) (node (lf 7047274535) (lf 8560090967907697573900) (lf 7047274535) (lf 7047274535)) (lf 3260741)) (node (node (lf 10134659219) (lf 8043618171436002656284) (lf 10134659219) (lf 10134659219)) (node (lf 1564855) (lf 891817740720455718) (lf 1564855) (lf 1564855)) (node (lf 16040943823) (lf 8707691946493453205524) (lf 16040943823) (lf 16040943823)) (lf 3539325)) (node (node (lf 270359) (lf 7084369475098456277038) (lf 270359) (lf 270359)) (node (lf 893021) (lf 1062957271447494724) (lf 893021) (lf 893021)) (node (lf 16846315707) (lf 8707908129171172032550) (lf 16846315707) (lf 16846315707)) (lf 10939433004)) (node (node (lf 12416491657) (lf 113257751429198) (lf 12416491657) (lf 12416491657)) (node (lf 8389369947) (lf 765686706665242632) (lf 8389369947) (lf 8389369947)) (node (lf 3293449) (lf 8707854095871248138296) (lf 3293449) (lf 3293449)) (lf 119859854639194))))))
set_option maxRecDepth 524288 in
private def p24028 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc5618a835286530c4c194432f86260cba155c2f70555079e0e181e683c7070c0f141e58386079211ec2f9047907660e081d883ab07040ea426d838e09b2184c2f306110c1e1798306860b0bcc18243b5862e0ed2195c31306550cb6189832c87630c5c1d843b9862e0ee21d9c31707650f8620b83e087cb105c1f246278cf2189a33bc6790ced064635e81908c3f1af430f466b8d7a1ae2302c6bd0c09185635e86148c6f19ac31b46018cd6180232cc66b0cb1003635d800c8d331aec34c46038d76180a351c6bb0d451b4e36a86d28c931b5432446ad8dd61ab236ec6f90ded1ad637c86b48d4f1be435346658df21992323c6f90c8d1b0638186c08beb1c0c2fa46b38e061aca354c7030d51198e38186628cb71c0c32d46d18da21b7234bc6e30d2d193e371864e8d2b1bcc34a46bf8de21afa2f4c6f10bd11a76378869c8b6f1c242db46c58e0a16da361c7070b6d1b0638085b6885f1b0421746bf8d7e10ba315c6c5085d18a6361842e832318a40c846278c560642311c627032117d63118190801b17d400645f18be200322f6c5ed001917a62f4800c9ddb013c19242d185ea0b42169c2f505a50f8e20b83e287b310641ec43db88320f6a1dbc317076d3b7e18c8eec861f06f41874e3f863238fa76ec3191db93b6e0e68ede9d630c7c76d4eaf863a3aba754c31d1d613a9618e8ea49d3f0bd474f4e93863a3aa2728c3131d2510462088e50848b0c041224217839a085a10dc1cd043508660e68218864b0c641924363863a0d8a1aec31d06b90d6e18e835a85630bfc15842b585fe0ad21ddc31f07750b6e17e82da83e3072c0f8421d839a08721dec31f07790abe17f82ae85670bfc159427b839e09ea10fc1cd043d0cd618d833486bf0c741af4361863a0d821e0c31f0781390e18e8e429dd70c6c7754ed1839a3b4277ac04f0d41184e37586128c4b18940c84ef380760c8a778c11718620c8a357c6bd0d5d1976375865c9af30c8c34086de99a333446bc4eef8c161b7a776c46f0649054e0a98e6a9dd701ac24883349aeb034c067802686470c4419143bf863e0efa668ceeb19a20f546ba4eeb879a0f246674ee9835604f40af4e15879a3852773c13d08323b941d586b30d6a1c0c37c86170d56057c0bf83d88c4319e43104ee5828615dc1d583e29dc713e427b844c8dd31bac3744ee193ce27b41d589f09c6b0dbc1c48caa9af7348470d83cb1c690efe29d83be9af3334c6bd83cb1af1373e6de8cef0796373a1dfc10b077d3b7e18e84c708993b7602883249db704141e0448f891e122c2e6426b838e09aa76cc31f020a0efa74ec5dd1d393b5e18f83be9dab11f402b849d00ee3b4e36585ff8d7617fa704ce09071e384a768c4c7013a0872124c30104913b3e22a849c9d930914282c5050a021132187c5e7061d3b1e7638ec9192a0dbc65a4ec99d8e3b241b68c989d9b11541914ecb839207cc15981f09d930dcc763cca9194a0e146484ec587020df41b58e0c9d873b0c60280df18dd3b0e07080e317b93b062e9858e86eb0dd41b88e188d031aec3404ebf81f600e41e68e791cee0452305c6bb0c1530c6341860d8cd61832615cc2b07a60f1c6164c2b98560f346184ebd819a0e6275dc4ef05f2095405f823a9d73175418441db88ba12cc0e2808503b60854320862c8ca306ec05d40f58de21942077c0f5032e03ba75bc0cd01d93ad675a846108ba387a75acd4d08b2353a154c2f705513ace2fd867c80cf0c6c03380d706693ac6049835c9d5f052c0a3835c9d5b19b4325c7030c95186637c86189d5706e405dc0cb01e502de05b801101753aa6049835e9d4f0bec1874e5d81ae3972752c09306c13a8e2328ea18976138a74fc57702860b4274ec4f70b993a6e17e85850b993a660de830e9d2f0f5407c81169d2b115c0ec4e938902016c1974e9183ae3a3e03a8e8d8c5e17ee37985fa9d1713f42904e8982ae1052743c1c10c5a0762742c17901713a0e35487030c1d3a062d084e49cff08840eb4e7d8b120f4c2a541db838200d411981da8d9f1b8c36740e981d202c273dc3cd01f6045a73cc46103b539de31986098da2182273ac1210aaa39ce09b856b1ce3185435e86ec9cdf13ec2904e6d85ee047c2ab82ab0ad6196c38186e49cd715ec1f84e699cd208bc1168be49cd32f5c1188bfa9ccf02440584525863a399a28fc51f0b7a1492733c4c7013a0d7a732c42d0939398e14a82891a011a3614a828119e5001600280030d19398608080ff0349397e32886f10db139762838398848f0c04123468d8a5609aa342c6bb0d1917ae2f586849caf1a1437886c68d430c6472b46418de21902330c3731b6d17de2fb86608be717cc3504007800e000472dc47d06591b2624e85ef8bde1b2232ac5f30ca91a1e2f786868c7718ec37986529cb31bcc31d4e5788e60c92121c3010485190e31d86f30c8539562eb85668c731bc431c44e988fe1272272c4e908661392729c127024a009a728c57b1c9f052c1f84e4d8a421194291430b85e60c2a725c0a301c939267238c5f0466362a723c22f045a08846354e45989635041158d2898af35846a1823118ad380e28b85151c05390e0a3814b06c1075e0e081d69c8316fc032c06500d2069271fc04b06492f5671f8bd5005600bc61a4bd59c7e2f9c01a8bd49c7f00b4019803917ad) (q (ReplayFast.packedGroup 6 0x14ac0198ac708c20a2c57d8a290b8a0bf42df82f105fe0c0417d80a102e6273c1778af30b0e168c11483f7125e1de44a6894111aa0b3c16682a302c6185c27985470dc218dc1a081d7007a2bf2279c4610382158436081d509e63e127d3c033158e3e9c7e08af795e6088457b4fa79f4e0a0c57c8297161614ac0198ac708c2075c31986d11f7615242a38587052e2c2c17e82fb05de05dc7de4fbb852e2c2c17d8fbb0a8a25842d08fbd960a0d041e78afc9f770a2c57d82ff05f626e415e88aa9f4f00cc7d38ac69f7312cc7dc8af2914f0e2457e84691f7522664f982bd137900ce0198203114e3f3c44c48a78066080c5218af705122bec0d1819906020a4c54e81311f9a092c12b80f3101500ce019889985262a72019c2951fa62c1c01989cf15e60a2457d82fd06022c2c22985631f7a290c0988899111a084c4534fbd85122bec1808fbd15ee0a0457c852b1f7e152436c80f5000a0ae4446824b11313f4e583828915f6172c2df82fb15ee0a542918b0b0a2e158c4f94fc985fa0c0417d8fc89f9f00cc4e78af305122bec17e830105f6290c0988fc99142224c1098882939f0bf41808fb280670a2457d82fd06020bec538829516163f3c0198fc9160e158c4e7899b04262bcc7e08b0904622bda7e4c03305262a74538828915f6068c0cc82fb0406290c0758af70262037440740339f9e29c41498a9d00660a54585828115f20a2457d8fd3160e3f247df845916123f04579822315ed3f2614a8fc89fa729c41498a9d00660a54585828115f20a2457d84530ac63efc1ea8afd1f7a0cdc5218aff1fa304c476a4fcf852a2c2c1448afb1f9a2c1c2b18fc511193f361498a9d05122bec0d18199040603cc5218af701c63f2e09888089f932c2c1498a9d1f8f0f547d04fc585fe0bec7e1c95f057225227e0c2fd06023cd27dfc52b01f23efc135865701ea182c36c8115057e15227dfc2bb05723bbe08a8eef0a913ef61ea834315f93eee1c48eed15f93ee617e8301095e12c410f809d16013ede06f807a9f6b11bc7cf4fb38122085a7d8c47d00ae0cba7d7c039022a3eb673b81d89f5711f47674fa988e63e7a7d3c03d1f413e96584823314e13e8e2318fa186822bf27cfc04506493e7617a85750d813e6e32d866c9f3307340e582449f2f0eac1a683f91c4916462ba85909f2b00e40e94f938bc63a727c8c4cb0a413c161aa8f0487b7155409083da9f1f00bc2308f8d80ee3a340ec4f8b82aa16141f84f55818e032401341bd837a3d52720c5bd1c82092279cc2131e713e26090855507b1199633286c49f0f0ba405c4f858c6e18aa7c1c46306453e06729802704e20aca7bfc9471efb0af408f8f7b8aae0aaa69fcf7b046608c469f4f7b98f208bc6294f799ef231bc1178c4c9ef308cc1188d389eef322c1168d489eeb357c6ea822d19713dce2aa85669ee3047c090894482133b1c1ba8e0d071238b2083c109020e06927b7c4d509a225f27b6c929015625e27b5c00f003202e27b4c40f08413d9e28380d707353d5e0918f569e0f084c78346738122191625e821a830313bc10982350c8a192432586730476060477b4ead9d5a08ea7b2c21b012a024407845a9842608d432286490c9619cc11d85a906153d8e01f80b09ec301540f34f598a0e3d62262c4c504393c4e78981649ebf04941574f5d9aea09227adc31f063a0fba7acc0d704913d5e2ac82a89cbb39747688e909eab179c2104f538b7216f41f9819d07313b0637a8ec09e2304f42ba8f1102c13d4630986229e9f18842c74f4d8bde10ba748c0d71d213d2e04080f28c4b04843124f49836e3cda7a3c04b1dbd3d160ce80f29e870c2c0b08f418c3e19d2793cf2706453cfe2f18f1c828f12b427d8f30828b05140a380269e7b07841074f3b8bde18ba79cc13d0aea0b4a79bc5e308413cd625e82189e6717547974f318bca148a797c30b0b223cb636e866e9e57084c1694f018bbe3c02794c06d01e53c9e31b86829e4b15dc1a683e49e470c2474c81369e4316141fa4f1f89fa3c7625685229e3702047844f1981023aaa78bc047016509e62bf814d04f20b6a78ac0810ca13bee26885d3081604fc2b9834d0b223bec1f24f138c36184c09946258c321892788c5910c43188437f4f0f895a39b2786c08101dd3c2e256851e9e1303340794f07828615dc1694f058662113219fc0cd0736148c19f80f29e07048409b4f01836e104c2104eff82960fca076c19d01d93bf62b983e49df719ac37e4ef98222057a77bc5db06153b9e06582469dcb04fc0b04e9581963a52766c13d02c13b2604980b89d7f0dec6384eb98b4a0c2a36bc6770dad3a760dd84209d33185433a4e9782f203ba1f1c13f0ae60eac1f14e9589fa091a748c507048d3a1e2f9867e8be31b442f84e7f8ae60f8a187c2fb061d18a6340862880bf0cd41a4405d80ba017c0d24e7d89f60e6a73cc4fb0a3939b627d85229cb70f246704e4b89fa0912384c45f1d0d1c1e1fe8ee68e0b0c047644703805e3a42380c4591cf91be615e8e6c8def06a472546f3882e3b921bac37706e91bc60188ecc8af315e474e46eb85e63ae2371c1c11d7d076e11981da8dab178c74c46bd8626396a35dc0391cf11ae60e08e948d1b00ec74b467988ae39fa1a9c2930d19074e0e081d2861b0bcc186423b85f208ea10ac1c50429) (ReplayFast.packedGroup 6 0x75a522c36f160a2914293852d16152c1601e8a531dbe2c12585c2ff06023edc52c83850712296c5858a369f6f00f452982ff060201840f8843b1cca075c31785ef0936144c59a838507122cdc1518a769f2b2c045954a45807a0c4452981c7148a18aa529caf305fe0c0423d847d03e201845294edf8b8a0bf42e582ff0602399421d84c903e2006410b4e6585fa0c04117822904322c32587cb2515e60bfc1808ad3147e2b5c575806108fa2b2c0f88513087a126c3638b0f06de2b6a587c311038e2c1c56484b3161e1afa5a5c37b17292c960368b1d95e60d22587c52d15be0bfc180838507122b8c5368b0b87ce024c1e08361003610ec0f84a57805e295a584c02f0c5a1ae2583c2fd0602131c04e821e960b075c3178b330bde2c06289849a94af1a0c522c6370d7112c60198af305fa0bfc1808a570862113c219843508ee11a4239846f03e2014c00c801b00c2087c13d8a4509622e645e68b5715de2f44593831308fa071c01784b30452075c31686bf0a5a29ce76b8bb889630bf417f827b0602087c2588b49159e2d445878b53062611f40e0802f096608a40eb862d0d7e14a453944b18b96068c58084b117920e6c1af8369174112c6189852b038e0bf4180821f08fa2c142f586bf14961af4592838d09620d7c58e4b058c5a1b1c24d8b030a222baa581c02f0d71292e23e831314952c062e581a3172a0e6c1af83691709292e2f586bf0d7a12d4259838d06be2e92522ca6514c2294c52e8a3f148a292c259831308fa0704114852b0d7e18b40ea4aff9e76126a57ec00f0649295e52b803295f717bc34f4af98be61a2a57bc46103b12a1657381f316c5203640682bb101d29ce76b8b4c94af2bcc17e85cb03460bfc180839b1dba0c940078011002600a40278045009607c421d843d094a087c1af827b14e60dac5578b85163a295c56d8b4b06260714113808500ae03e457b8f9494e72a3c5348a8114f22a1451b8a6d14e60c4c0e380f900ae022c35c8af7801a18d2579c2ff06022b1e248806b03e12a7617f830106b60d74538c43b0f8300640f842cf89763a92019c033153a0b3c58287c115fa013c1bf8edf1611290e00c80b2939305cc05947c1859e0de458242cf859e2bf40198a9d06fa0d945388b010ef3011c0ba8ec8859f00cc54e85cb0346013c7768edf08662c241c1836914e22c0474983370735083623e832880670b3c1068b0b07aa2bf4019846f161210cc1e98b05079a2c0c1c1836914e22c04151c3e71d4900ce167820d16160f5457e82a30c6a17fc0198ac7007238fc7cf8a7114860cdc57f805701be01d2106c5bf03321084106847308da2bf41bd8b08841b0b3c1068afd07962c0c279c5330b3e1542106c2a30c6a17fc1068033158e00e47d18f9f14e23edc521420d851a0b3c57d813114863ea457e83d1160a083415f82cf09e600cc56382a30b3e18b4317877901ea17bc58389c908ae3992167c4f300662b1c01c820d05fe0a8c31686350c6603d430586d1022e04543e082cf16160a3457d82b9057e27024e4c20d051a0a1457d8af9057209aa167c20d03560b3c2a585490baa0afc1848afb0ce209f432e8af91efa09aa3e0c033158e118c22b8afd06822c1a371c17905dd0d1631a86330c161b441a242a380662b1c4e48f94841b00cc56382a3160e115c4e48af70072075c31a87c115ee2bcc585828d041a1b8c58283d11f522bf2579c6e3160a00cc56382a3160e115c4e48af70072075c31986d10c6a182c27982cf07a60d1608b854b0b0e0d12371caf300662b1c1518b0708ae272457b803903ae18b40e08fbd16160b3c3718afd00963b7c58483371f722bfc189847d0d7d1b8e7de8b0b13922bdc1ea86e29f7b2bcc7d3c17905fa0bec7d2c59f05dd2bce7de8fa715fa29c40198ac705462c1c22b89c915ee00e40eb863509e607047d28edf15e601140428a43066e2bfc189805700193ef6584838314e13e9e7d38a709f770f541914fa780662b1c1518b0708ae272457b803903ae18d430584f305fa0bec1c48b09070e0dc45828b010b4212ec17784e702ae11b408b83d516153e9617e8301097a3b7c008821e9f4711cc71f4af7953a0a2c57b4fa185fe0c0417d897f057a224a57bc033054608224e4c03313922b1a106c2a300660832151c033158e0a8c4e4c9c915ed3e160988fc8939300cc56389cf1f823e921a2c15705fa0bec17742a380662b1c7d18033158e0a8c01c82fb03ae18d41a28b0b0f823e144e48a2985da23524e4c59f080e2c123e0c60b09e600cc5638039038228a417e82f105fe0c0417d8115022e069c4e4899313721f0409e811f13d23df432f8191018603040064f8585460d143bc8b0a914f14cc2a8477988ce15442998b0307963e82371c2fb12ad0b3e29582cf15f113ce07d80f916061b8457c434580662b1c151803903ae18cc36886350c1618b407a834504fa2be407c852b04d63f1c2a58033158e00e42498549022a174437c43458a7e00cc56382a3021e2bec14d86e116061b8c0988a43068a13cc53846e185fa0bfc085853b04f50d161a2837d15f9151e25d84de89e700cc56382a3007213cc0eb86350d020d041918afc89e70f5457e84691c7d0b3e17e82ff0a4e14a413d810b16050a8e54e8fa716120a8c4538a7085472a747d38b091f720a0c57c82971616))) (q (ReplayFast.packedGroup 6 0x3e52075c29116f22f2459181f514ba00c41a881f503a22a140758af31722297402b807500ee036409880b702e62aea547c43b09cd0d460fa8bc9164607445428fb701d607145798b9114ba015c018831105fe0c042fc86010d060c8c1a881f1003202e40bc8bbd079e0f445e6829915750d462f5843d08f62c3c196832f17420d3c1a886bf0bd20eb407b8ed7176103ae59d8a5d0346066417f82fb151e03ac11180dd1f9b20ac41382b910113ede59d8a5d03460664026804915762a3c0758131044603744044bc9960e2e847e0836f179129c617e82ff06020864538821685230a445bc845f052a2f32738c5ff14ad0a4622a8453043f0a545c04037896200dc10f845708aa2b4a10fcb7908c62b9a01bc4b100662bcc10f803705222de45c8803d1ce207e452e805703b218d42ff8075006607e452e80e3167539c610882ff060201840f884310876138c58ec5cb0b7e148a148c033096200dc10f82911ce20c4401e81d90c5a18d431785eb0bfe1a042f78b1d0de20f541e78fcd1fa6126c7db803315e60a2c5554fd395e60bfc180847b08fa07c45558b8d001e014c00d8b31023601d406e817515013f3657982ff06023f3423d847d03e22aac5c68fcf801e006c0bb811a9f9b3b3c24d856316b63ede02b8fcc963b087c01b803d03b218bc2f782ff0602294c58e806103e210c421d8fb7093539c62588e7103aa3f0458b8221165939c60198af309622da423e862f0bde126c31785ef00662bcc2588b6908fa127431a85ff0c5a17ac0198af316d211f42b18b5903f2293c0178e709f6f142c2714b89807a1332148c033096200dc14886cd0c6e076401e803917020a5c5534291806612c4579829116d211f424d80330962087c5c0850b0b3a2a7623685510886137a148c033096200dc10f8af3007a076431a868106460a445cc8a9d052e2aaa54ec46d07960f445c48b8d0a662a72148c033096200dc01e821f03b218d434083230c5a17ac17f830108fa126c285829107a23edc0fc8fcd00a6015c0f88a6514b610c421d859b09bd3f361cf832c9f6f142c01984b11f6e087a148c0330962087c01b847d007a076431a85ff0c5a17ac73882911f8f145c55042919f8e07e41488a649f8f142c7dbc2ff0602084403081f11f1b10c421d84e29dbf0bf417f810304f539c602b8bb580ea2e961d1832c96a704847b98b099ce204ca01bc21f15a62b9c01b8af315ae11f418082fb16a62a6401d8b090d0618045d28ae307a2126c5da8aef16a22b440fc8a3f1596015c03a825d04aa264a5dac50b05fe0c042368bb503e210ec2ce84de976b2a645798ad700c228fc52b8131051a2b425d2c21f15a62b9c01b8af315ae11f45d28aef08da166c2a8844309be142c24d4ba5843e2b4c573803715e62b5c5a88ba515a12d4e10f8ad315ce00dc5a94ba583f20d225a9caf315ae0a5c5778b5105162b425a8c5631f55283e14b8aee806f2bcc56b8ae70d8e1b2c2f5868116122a645078ae3052e2bbc1e78323006e001c1b68a6d071a2b6c5a5c4bb1d25283e57386cb0d022c2454c86c7141e2bbc2368b4a941f17ac5798ad708fa0c442e2819f05fe0c045a886f1064628fc0008037000e01840fc8a6d03e22b4421e8b0f0ac63b6456d83f5069a283a5a8c5eb06220f2456f86e1159e071c29586bf15e62b5c17f830116a207c421e8ed896a312bc0298019065a0e341a7835f15b52d2e17f83010522166c2a8843d03e201841084b0980760c8c1e583d507a22b7c5778ae30a662bfe2368a9d8b361542530c3e7077518a601e862903b1295e02b8076949729942b18a4c948b00e40988f8c899f037403a44998a663b6210fca4515e6087c5b48b7915a62df423e8499149e00bc7e681d889332bcc5b4847d03f22cb45ac822f0a26158c0ea8f3b0931087e5228af3043e2d2c57f837b15d600f42678a6103f22d940ec85630c5318bc2f78faa899f00f423e852b038e0c4402b8b0914ae17ac35f8323065a0f3c1e4838d069e2f045da8ba507ce2a7210fca45043e2b9c5a8803d0dc218a45d8421f86222bcc10f8ad716922e540e0803d0dc22e2429483c903b218b431a86330d021b44378854b14a6133c35f421f96a61b8410f8aeb176a00f4314c3c9099b3c9c0ec421f8dc211f418882fd05fe0c042668adf0a520f2452581f1087610f413d801d0206087c54c8ac90076071425986290645292e18882fd05fe0c0402980190036018413d8a3f08861bc410f867b1592071452544cd807a070423e831103b21c2431a862f0d0217bc1918fab0936150c26686be948b0bf417f8a451dbe2d4c7db801b04f614d45c0837b17a13ede5a98fc71f6d3f3631785ef0936144c5964fc980ae04c403b4fc785fa0bfc18081f1087a09ec08186e106f62bac5da8abf007a1ae47dec3cb1e4d3ee6288849a96a72bcc5a28b49159e2d4c01e86b908fa18bc2f7849b0a262ca27dbcb81050a2d1276fcbcd050a2d42522ca4515fe2de2732c091043d2c960bc80b2961f10ec23d8e93071a0cb257fc37b1791291617f8301164a2c3c5228b81149e2df40308b2d03e208bc2898431087610f40ea86310d9e2df42a8858715fe13642598b16948b294c01e8a45167e2c2e35c862f0bde2c1628b849a95ff0bf41808218948b00f4529836f160a2c1c52284af09663994586851315fe) (q (ReplayFast.packedGroup 6 0x9ec00980f7003a00ec2b083df15d60b3c1ee83b70d4a183408b815701710f7e04486e105022b7c29483b514da2b4c1e480ad1dbe2a6417e83df0a96161c17d87010d45158656f83c90a520f7c2a5803b0b8a067c1fa85610cfe0c8a2b0c587007618242f98117076e055c201841515c50f7e01d83c91af102b63708adf079214a422184350ac22bac05685890a961b6434e83b707ba3a9456d83df025e2b8a2c4c443086a161c27345618ac202b605685888ac315842c4c2831531158622186e115be0f2429485610dbe152c2c385888ac314a42b0458985fa0bec2c486a38dc62b8a2b0c3cb0d460edc1ee836f1d4a2b6a1f2c63903c90ed604483b508be0a0456943b581120a141408aee811302242318461147d0c5e01e81d885e3006405a4263802600740594089811200f414186e105fa0bec1318ab314d20a1456183c90a5207643198aa10da2152c2c382ef006617140cf830102f2273c1f88ab7153e0ffc11c8221126d098e044803d0dc2076431a86811f762e241e58285177104be2d084e6822b0f542664089850628ec3708b79145e29f45b88aa70072294c51f812f03b214a41e680fb062e00cc0e182f10c5a18d4319869d0c161b441da83b71cf604542a4854b0aaa04842b98403027e069c2e8856b1cea1bb402a866b032217a404483e4825f14a41e680d9007203ec17e82ff05f6076431686350c6618c434e860b0da2193c1db8e7b022a15242a58403025e0af42b082bf136a2cb4788822f0a2a098a529cb2d00660c0417d89cf162e088411c8825125e09742568938949b0f245af4a3b850628ea525c5630a9128ee51d803d14961ae431785ef006611fc7e3849a949728ec01e86b90dc23ef431785ef006611fc24d8517166928ee51d86b900720a0c5534a3b8c5e17bc51d4a3f850a2e0251dc03308fe126c28b8b2c941f2c5c4e4c2391659180e17e8301097a39922fec62d0c6a18bc2f585ff0bde13ce23e8057176a126a267c01d04f507f602b81fc896311f47dc429188fa2c1210fced3093507f61c7832c81d7093412b899880e711f424d40378a663b5a019c033096200dc0fb81fd00e603ac10f8291007a00c451f429183ee283c23182ff0602121c0f8801b00a6003c0fe81d90c6a17fc1488a4700ea046c267817506f22cda267c0df14ed0a46231829103b10d460b980b8852318d42ff81fd05220a5c532429185fe0c0424381f10036014c007829700ea03742678a94843f03ac0398297170103ae039829105fe0c0424381f100a607f40fb80eb15a6293c5968aa7005e04c403b85fb0c5e074c1108a71162d03ae17f830103fa07ec24381f10036014c0fb8af301d6118c01e835114762a8410f81d886a300f423181d90c6a1a0419183d1079617f41a8813109e6296a2fec2fd05fe1b8413d853517710d4601e846303b218d42ff83d106a20f2c52284f394b20eb614d846709e50d465c68a5714b503ae0fe81f715e62b5c51f8a9915de00c4098846714ae17f430480ad022a0f441e58ae309e62b7a056c0f901f62b3c3708ade80e70a4417f8301090e07c400c8053001e07f40fb8af3015a01cc22f80eb15ae28fc54c803102620f5452b8eb3064503ae22f803d03b218d42ff83ad06a204c40758aa0875b117c01e81d90c6a17fc03b835194760f541d6407395a6293c5968aa708c200bc09881d90c6a17fc03980d901ba02d453e40ad85fe0c0424381f103fa07dc1a88ad30036003c05684cf82e6046a056c461149e00bc0ec86350c062cb400d800f14fa08b406e8087015a055c08d4087810a021c58b8b0716d90d4617f8301090e07c400d801900a6003c0fe81f708be0d4426783cf15c6296c59b803d03b218d42ff811b00ea03740b98a8a899f117c1d6803106460cbc34180d90c6e27240ec8acb01ba29b21d6c45f171228fa1a8c2ff0602121c7e781f0865f00c41918eb300e90a460fd8b5905fe0c040fd8b2b03fa29340fb8ad1007a121c0f8805308c60a440eb821f843e18d2148c22114e22c4a10fc5ff01d7038c03a4037896200cc01b80eb052207d457981f3065e2da4527821f0d9617fc5968b5914a600b41498aa6843f2bcc5b4847d03e62d64148849d0ac6087a197c1f315e60bfc180832f075a00c40ee835116b6133c02b807501b202d405b8019012607c45ae843108760dbc5b282ed09cd0d46579832f03e60eb40ee8031062229c417e82ff0602292c5298b1b038a0d4403b807b00a6036406e81f1150210f423d80b5052a00740498b9904f62e142b18b49096a3b3c539c52b1e990d46098835094a7015c52b807505fe0bec5298fc514bb0af415f894094a70c0417d8257049a3e844cd4a4b80622cc452b813105262a82267cb5b165629ec02b84ce875b0a540fa8a65149629740fa8a531d9e1b2c340832307aa0eb252ec1f500760eb61498a3a865f180436681f5065e00c401d8a5314760a3c14c8a4b1d9d0cbe53881f515e6077c0f982950c021a0c191832f17320f541a8c29315550cbe300868306460d4436685f90bd60c4423e8fab0936158c525850b164e2d0c02b81c50a260cbc52e8a8509c612d404584430d7e17a41d680f714e50d46366831116ce2d6c589835108fa3eac0e2849b0a86142c31584af09c52a1623e8fab0936158c2858ea1175129765e88b5117290d465b28b5b08fa) (ReplayFast.packedGroup 6 0x10cc21886511de13da6071832e97f300b45fc4f4d8a2e14546af421d85ae0872551c309154619c27a1c08f05b53d0604882429e5f220c12e88089e4b07840f48f7e9e2706d405b4ef181e603342844ed39da601d276fc1b91d4d3b764af8ecf84ba20da766c16d016d3ace0d38f129d5b3ab412a825310553ab6497825d10493a860bc80b69d13097441c4e75869a38b2732c0cb0485390612889389af32f4469fc9f3049626ba5e8c259049e266a5e4c0cb036603ca5e2c09101692f06467825311a92ef670f8e3106e232f25dac34308f12ec601f80b484db14ac07c826c963703e458d4bad848208622d4c24b0b51292e2298a4a899b00f42664ba988a23ee2580c451160118a622a8628973334fc7ba418184a606025cac03903b112c622884b094530bac51440d381a639021fec1431e490f8e1fe83e283db17947534127824e07b255bc02f156d2e460db8f688de30c4437846d585f61b5235dc1c10d752e360668e7c971303840718bd68293052416d4b85802a005c7714b7580963b225b8c3e706c12da62ab82a896cb103c7a44b618122023412342b5833606540bd41ed83da0ad25afc1b30192069208bc0f9022d2d7623f81e496b703340d24747835e04ca3a2c7450e8e11325a8c4ff089914d629a8550969f026c1f583609693024410e4b318b7a170c2d14b27837603c2591c1ab1d992c7e22985631fa12c6e295826a822f00e408b4b0f85aa0aca585c6a90dc92c1e3428634960b00b47e44af385da02da577c4571615133621184cc8bf318e42fc4aeb888610d42734ae38122086a56fc6010d1d2b6e22b8b0483c711fc11c829f03c52b5e0998e9906112b4602a8702959f00d422b822d03ad2b2623b8edc957f0eac4ba4ab788ae075a559c4bd04392abe25e84e09557016c240832c951f10c45474aa588de3bb2551c6e90ad52a7e15982b504e607bc2264a99818a13d47564a8b8886139a082c10507792a0625d835a94f717542b98f2e81db064c0764a6980b60792532c2271801294e1a08210946f12ec0974a0f8af60fb24e4c4bd09cd26d625e84e2930312ec1af493f898e0d82367c45109623cec0eb463b8b0e3a2226cc47d00ae0cb20fec47d03f912d623e849c885b007405c431788c60c5a1c2c3090dbe159a1a2c6e50ad50b36056808900660b345a28a7d154e273c01c80f9162e0d144e48384876b007405a43ad88c214ac0ec826b01ea18b21c2c3850c5a0764213842304d618ec0f143858c7203d41da4345815a0d1453e8089168a00cc14f8b59070a0eb41468b80875b273c58b83d316ea05e41e98b7505fa0c0417d82ef0b422df411488cf022221f21c2c03314fa273c507434594fa0eb40448b45006629f41c2829f16b203e417e830113120a34134834517010eb64e78b17139200ca1a2c03908c20d121c2c9cf162e00cc17f830113922602166c0ad011200cc01e8463059a29e453480f9075a0e1453d43ad875a0f5421643ad875a10b61468a94875b022453c80f908c600f45454385853e0764316863901ea09ac21681e700aa016c51b833d15010b3617e82fb150a0b3455183d107aa2d3c54c8b56859b2a1454f84d9059a0f441e783c315762b0c55984670a6615442ce8385157d0b365428a9f09b200cc17e82ff06020bec25a83cb07aa0eb45e28bbd175a119c2998551051a0bb42ce8b6117820a7c114893f128223444a4892b059a06ac2ec82391e850eb61ea83cb01f22a7c231803d062200cc0e181d90c5a03d41d68bcd17720a6c1028a6500aa17a40458ba907ce0a8c287c44307750eb601981e10b3e0a3410483cb01f200cc23383ad16be154414f852704d512d655d8ab71f4e2b0c01984b509020cec55544d9806611fc28786cf156e05e426c8aa5096a0a3456144b588c600f41888033038614ac1e481d9156618b435f84af096a0a8c55744d9806611fc231803d053e0764316863901ea079c005826b0a561362367c03308fe118c01e83cf15860a34552829f03b218b431c89b503c5143e231803d07a20f540ec862d0c7213640bc8bc5051a00cc23f8b61053e294c0f144d98066118c01e81d90c621b3c17e82ff05f60bbc2c38ac9051a167c2ce8b6117820a7c11484b309b224fc4a088d10a26143c1668acb83563d0a564c2fb05fa0bbc2c38bc50b422f4411484b309b2144c5a14a9f939e0bf417d8a9f07a20f5458f8b27153305e47d24a8b8a560d161a281d8950b118c5c44a6d82c23d043754a5b807e02e208bcfad022d2966231803d03ad294e11c8b36947f273c58b4a3b8976139a4dac23915411b8e2ec8567061a1b7e33b86ee8c57196431546a38cee0c321efc5d9061902b60448ad3015a2b4456783df05fa0bec145828d15322bbc07c803b0a561b8c36f860b022e055c35182ee8dc7117c01d82fd05f6152c2c382ef02ae3bc2351caef0a56117c01d85871af2152a1efc28b051a2a641ea8aee815b29b41ef80ac8c13011c301c10502350f7e1ef8047052e2bbc1e483cf15be2b8c082858982ea046a2b0c433088615421efca9907960f4456f8ae300660adc0f083ad041102b60568a6c876b078c13dc42d04d502b656580ad06f62baa056cacf00660a7c17f83010c062b2411c89808113022414080ad050a2bba056c0890dc20a0456f8529076a29b456983c9015a3b7c54c82fd05fe)))) (q (q (ReplayFast.packedGroup 6 0x10d421985c7109e17444288545080a214c7f082b7057a211c7c0801d1dae3f9440f8b6510aa0d6c2c64fe5815604447f24fe18a8a17442c98f72826b391c03084a9026a3f8c41c41359c8e018427d84fd1f8e3fc441581df106e12a421a84330a3e132c236846f1d9a01b4416882f0a8a04d440d8b6506b620cc41883bb0b1b0d341d58e28826b151415f81110b1a04d2766cecd0415391e0308fc71fc2095c1268ff8976b391c5da4ff989fa3fd627d83a113213f860308ff504a23f827fbc67106113fd67e3806109f63fce1d089549fe32024405c80b0496203a7f7c95504a224c27f6c93d04a225827f5c87d04a2220a7e3c6d500c1164e7e385928dab0b2436a4fe99612159a7f3c5571f393f9626b840b02c618842c94fe389ba147a7f0c4fb09fa0e844984ed38222151476943338b4206f2030c3330bf601827efc06d0415394602b8fb115bf2b7c03a458d8ba2184430a86dd0dda16342d68566975b2eb4626822118c52eb611682231a5517ee17584e4866717ec1998bad010239447eec81704ae22c2728cbad0666020407585fb00da018423884651a5a3f7412b8e511e9a04844344fdd8bf62eb4199808110ae03ac28383a113bd3b761d583d89ca33f646aac2bf0572271a5d6c5fb06660184238846512ba020441a82511272222c0368979057e3f646aa89468bf717ec7ee82591dba3f7412c85fb1fb60ccc03680611ca23f7c5d682591aaa3cba7eec5fb06663f7412d880f1fb63d0c03084e51fbe211c08f82bd04b6203c036825b1e02207c0d380ab1f7604dc20381110c2218640b14fdf88e211947ec4fdd8bf63f6c7e7c5071f9e0e8c4154e5188e2119415b8e5104113f6e0758eac9fb307a416282088bf7020419945ed80ea17ec2f6414f87e60fb40a78ed69faf212412b89bc9f933a643a34fc78dba1b9a769ccdb04423332199c33300c211c4232820b08de3b4a7a8c40d07e53b4e2838ecd9dd60d22720c5170ad5388e0758ead106a39044ae4333886610c4284806108de11c4232821104160d2419987c098bb220c43e82531115225e44b824f04b2224a44bc8b10496225a619c0571da601ca587c4050b25018603080811de129a628a851718651f0616281f0893704f47a8813284bf00bc55b80571d1d018658781d10b7a3f1c2558e231c8e1f0412f820900c209040ca8ea701d5097e117822d04be07442558b991c8e1f0422781f918ba11fc24d86c70c7229a411b82c901d529a6116822f14d20cf465047c1886610c41058211048203ac10d82c70f81388e5878fc704be20d4766825112ba35fe164830e871b0bac4bd425f84be08bc11684ab1fb1097e7eb825f061e3f2425581f90a2a0e342278fd9006a075c31685eb0a2e35fc555837d1c460ce470e425f8a2a10cc2188509046e12ac7eb8303089e3f6401a81d70c62193c070825e9faf07447eb84ab0a2e2e627ecc51719710f961f2862c9faf3ab42838fd5873e3f3a7e9c54f08f13f46017803517c93f3e4aa825d10593f2625581d1059208427e3c5bd016e3a84789c16d08413b3649c8e578a0e0e844b24e519d5a07a45d68f2f057a3b72534c48114d12eb64a0825d104d05fe2de842082fb04f4172894c82c7058c0be8164827300e40eb4135827205fc09a4b89851a0c3a5bac18502bd019e775806704852c3e2de8e5116ea395c5c48ea7032a077c7898bb51d9a018621984310b8e01841208bad161e07c2789c5bd1e252e2672b80811ca22e245ba81df176a03ac1208ecd895608225c4ce57010239445ba8e57171212ac7664fbb84b2096c4284f4384b2096c42c4ecd81d608241208ecd068611e401f85c30b7a153c142842102f202d47a182ee9f6f08946954b89810207d4075803f171200fc5e282429aab176408f8d549e9b17646aa4f23991a08c47024f139d4e3b7c7894e5796ea12ac0ef821081d703ac12c825b049e20ea699c2e301712ed67a68d3296eb2dd41a38bb49aab06bc7914d51812602d2696c86f04ae27ca627cd4d0462313a5dacb7505122ed25c4c0cf01692dd62558b8905123944105843308622dd428480cd051a11e419b8fb696eb03bc065824101e63eec0d9844f051a11e419b8b751aa208941b48d2c9aa3357c6aa8d51071e0a4472b84d89f8b055416d4b8985122e247284d339a66088c62a4b8985922e227a0c0cf1e813ef617480b69f772fec7dcc22517e53d36118822518912e267a680eb0956082c12081e903c20adc2de828d04fa3ee42108ea11712215c4378849102e3e962ec81af1f493ee62e18193036e107c16d8b3105dd21060d78aa281d703ac42b824b10813dd626a80ab069a32a2792c3ab1c6d39460ef8f751ca23ee42558081041220d44458f251f370c3c4ae4f25835a094449c81e9128e0ae44bc85d91f363c927dcc4ab042139460ef8e51068e2ed61468bb49ca33dd40ef8e511f7225e2521c00f14853ee6146828b05d60ba44bd88df111625b40888545199939460ef8f751ca225727dbc0ef01e60e5c0d98b749ca30adc1628979128e222c2ec8557035e0c24338865d0dd23df40f0820b092615aa321cf9d0dc9079632181e48d0b18fc3428e509f5b023c0b480b89f57220c129887c9f4f3dfc4af4fa59efa3e6e7cd83089f4325bc15f89569f2b0aec43f4f7f84a624ea7bac1df1e9b12ac7a64ef18376) (q (ReplayFast.packedGroup 6 0x1c5649b881a8c3320d416285c71f563fb403081a702220f8c2ec86190ada047456b461989f213dc41a80610e2a3b8c128877087c7170c2e3877b1dc615342b68273023a14f4099895907523f6a1ebcd7f200a13ec41a80610b8613ac2e38619056e0afc52e892f0eee1dec46a895712c20be47718111081215142e8856d04e6066c4ac855507c60f5c4ad83a905de0fd429282da8c33170c03088351afe401427b84fb09d6171c8048619126e235446788d70ea21d3c47188d910360bcc2ec81af018a106c77181bb1eca253c468811f0aae2da47fd4619a012170c03088351afe401427b84f909f6069c30c878d03763d941778f2912c225c44a585d9061204447744f29834e3ca408889571266258c3bf894305e61bac062841b04ee047c33a82db02760642794c1a7200e255c4a186eb1dd3047c7e4478d90723fb408890068c3313e427b883500c2171c80681bb1f260fdc7b286190f1a253e7d3856c8c3313e427b85c70c3204444ab877f0ada04740d08f291e9918660d384f909ee170c2e38ee90efe253c2b682730c313ba62e881a72015253e4ab894f1dd21baa806c835034e20e47f685d10222402e2a28feb16a62562804c5c3106a35fc80284f709f613ac804893711aa233c46b88e311b2206c17985d9035e031420d854503763d9416288d1023e155c2b38b698dda1b940c8865b1f3a04ec5b488d304ca0b6a804c5c3106a35fc80284f7201206ec7c98f6505de09f416d81550829401e2e881a7200d40260d382c5107217447f68111200f15147f58fe912813fb64ab893304a220ba41ccfed1071401617b895d11be3e6c4b685d9035e04447f5897b080e0b941848ee912a13fae08881af08121bac383c6710cea184c30f87068937047c24d4fe9823e155c7f44fdb9d063e227d5c2c512593e9e0d08f4a9d9b06840794bc189ce3c2a321c6431ee51e363c5878d08992dd67f5880896a33b344af493791aa094446746218812188217bc83505ee2d447d5493192622552353c4450a1118660cd82da85ef3f6c285883505ee10f422185090c2303340dd8f4a85ef1844780883516a23e9c3538f5716ea184480484d100c2142c7fe855705ee175c27585511ffe15142028ffb17a638ec37286c1081e15cc49b825312b5184641a8b511f4e1a9c7ab8b750aae047c5e09005201201842858ffd106a069c2eb8fff080e04440998fe90c22184c29f86190ce22cc4206830902be04fc4ad5005906a155c08f81a70bae3ffc2a2900382223fa2792c0750bfe195a5bac92b04a625025a8c5bd09523f6a49ec4b709c124c61298930925b072c0e782b08e0f2dd409946a780c22d4416286a70e0e0bb42a8470782ae20d47d38fff2016142c0308ffd05da1c1c2a28405200e134415f8e3b081e0eec792895a8e0f20d449e90028d4f20d45a8900b1f4e175c7ff8fdb00c216f45e081a702221c1c29f855116a60afc0dd840707ae0eac4ad840d08410f5e7c483d70d4e1aaa383c83516a23ffc5e08111034e142c2e18fa720160b142aa85d700c216f44968b53057e24bc17c900512c20b947fe8706a00b1dec3bb85cb0b8616f427585c70b0e0f8c177895b04de055415882db091e13042264e419f3a163e2ba86f50b1d0f8e20c83e30ae61b1635a86c4925b20d45e08111058a15542e385451c820afc3bb8961125a0b941588265200a0a042418208925b25843bd8777106a01842e585c30b7a123c22682e5096e1c1e49685a30e0e10344ad4e418222069c09085550bae04cc30a86ed1c81402e49a825312b140264b0893d84a624f2803c50b0b0e151426884e51c0924b64a682531259401641a8bc10222069c2eb806105de101c8028253057e0c244968ee98cea187c77450058b8616f43bd894d089a04f425b815f0b46185c20686631d3e256a5a8cfdb0b7a2d42801ca2912c1400612988ce9fff24cc12989569ffb12dc2714b5185863b7a281c50316a1189e09e86269fb720d47e7c50b1afe3f6a41acf151069395e176897a906b13f47e78e5710693fee2e885450acd395e27e8fcf1cad3e6e15b82bf1f353fe600b802101713fde2e58fd59cc2046a796cf2d06113f3e78a8fcf0a0e0c0c7ea4fcf9afe3f3a7e1c2c51f85048e37481230a7e3dca7e1c1e91f853fc60918ff69fc7011c08d4fc384e60ac27abca5d1f8539963c3878908991dfe3bf8781089915b613982b28247156409185c30b8e1ab432e856c868b1aa41a245a7839a072c732456d87b23d5c1d482650a7915a62b685a70ad11c5638a871308993f862aa856a9f8f13f4280806109c534d669a899c9d9b20dc128893a964702ac5914e478aea15142c74593812a086a09ac1350b2518862c7862102bd04d611781349a6b266c2a289928b2717442c9856c908b0afc37544a985923b7a09acc57044a2b8c69a4061826a018427e8431094e12a4238846f01020d24108820b00d61f022c6c6dd161d12a6253851e826b12a409a806109fa391c2c6824b108516362548e471f8e2162254c1351c8e018425484fd0b1a3b341258fe310893b362c68e4700c212a47e38fe310b5163609a806109fa3f1c723858d1fe130061108c008b1b174403084a909f613f428f84cb08e211bc766807d00fe16340d7824b057e0c2433786dd107a2c3e2e88545161d1636030851f08da132c27d8439086e) (ReplayFast.packedGroup 6 0xa341fb81b908223d94091828b0512058c5da8b851ff202e400f8ee282c7069c24982b70246170c2e382dd051209f40b18bb50a7a04f405083a902c2186c35686e91f1215a44d585451341058e4c78ed31311057627d87150822048c3b8815d133e3e4c3c383f7081a269c47889ad022202ac0b186170d660ff4172898c82bb1dc438a841102ba1e2415f81af0bb20c2433a866b05da13ec4748f9307ee103447683fd05ca23923c4c15d0f111e1e2098f9282bb048c0ae85d9057e069c18486750c3e3e4c1fb840d0e0e04444d180ab1dc905760d384fb024626440558f9307ee10344c98997022204fc0ae86170d660ff43c3480b857e3faa38ac4110e2a048c6bf880b049a095c449471588221c546bf881c90530ba4478481d824603ac3b8c4f700c22f0238ac41102460bac07587710e2a095c7fa47158ee2048c20882eb0e2a20ec15f85d905da20740af883c8ee3048c20882eb049a092c172884d0c86084c3b8812302ae02dc428878d815604442038c3718ce0a4c2d08bb48ee30bb440f47158e2a210c12b899a8e2b093412588588d8b32fc1128cca8beb1044091806104b2093c7e785f513361b1415e897f03761e4c3c885c7073e1c5428189908d8b17d4091824f08220964362899b13261dc44bf85010f111dc62fa8123049e104412c8fcf0d8a1354030850b1ffa06ec3c4899302ae044405582c519fe322c02387711fed1e2617688e68f0f0b944c34771818e02e2362c4111f9e048c2de86c509522f42362c5f50246093c20882590b7a3f3c4ce85d7132634d47f288e70376020474b84208beb16f420885f48c87130410c45f589523f3a208c12309fa35fc20885f51162095c78a88168beb10446bf812304b2096c78a880e88233c5432184111afe13f409185f51a59183e35786748beb171c09184fd00c2183c2fa85050d8a1dc412b81af0bb221a47e1854d1fe23f5a280c111080e02ac28047718b8e048c27e80610c1e17d428286c510ae279c05389ed02421b7c176890a8dbf04442038eb28c873c5403084fd082235fc09185c71a5a17d430785050d8a190c12b8871035e211433886e910ca17642a28f7310d11b167e186c48c87141c27e84111afe277c20d89f500c2048c30785f50a0a34b427585c713ce1b7c4f685450ba215547e182e30d8a190c4e646df89fa10446bf89e713ea0184091860f0bea141469685c712163f0c36286eb1379104678a84108a030af408f8eb2882335fc091825904b63d0c27e80610c1e17d42828507109e1b7c28088510ee2207c2098fc7166214cc208885506b613541fc8e748eff13f47fe47718246096412d885100c213f430785f50a0a175c283884f0a02171c0d381111f8e1dc4598840d1d4221541ad8f748ee31dc429f8b5310a51dee584856a8ee30af47e188468dbf3c5436f47519ff6163437346df9afe1b7c091825904b6214442d84d30a0e213c20d806109fa183c2fa85051e86175c27585c7161e1bd47e182e3108e3f9c42646df9e2a048c12d82591afe3d0c42d881f1f76175c36f473b8ba21b7a375c5d10dd51bfe117822d18891bae0d381110a8a3fa236fc5451fc91b1615e82bf13791ac67bc8f768c4f08bc311c22119b1186613e82810421183e307872d04ae1f2a307c25904b61c722fac5f50f9a095c39745f584b2096c38f44f983663c2224dc59b09cd0bde0e581c9040d048e09182f7111613dc41a80611afe2dd47c984f9093621ca27cc1bb1f260fdc44688830bb2221c27d88850e761ce4771887d05f213ac2e3871510fe155c15d84f9111e1034444817d05ca220227cc1ab07c71bac36f8ffa858717442a28e40824720d4091893b05ee25e427d8967018a01843c487871dc613dc17c85c705862d447c983e311c2126e2098bc087c7257c0d781bb12de106c08887151eae25247f5811f12fa04cc206860f12ee04fc2fa42c385d20bdc0918979061e0adc4b78835127613ec4b380c508360be447081a702220b0c16e89490936254a091c12305ee13ac1f182b7057e3e6c187895709f60b8c4aa894d083625642aa8f0112c217442a284051c810f8e09184f907c6018427b8f930826139c30c44f989f2048c1f184fb05c60bb441a8fed1072188c2e8882b1052101472386ff0cee06bc1844623906a0e847f7461982f2147c1a380ee89f30ba409143e385ee25b4174895d07af395c0d785d9080a0b8c4a88f2d1c8d09ce21e84430a11048e6bf883500c2170c2e3900509f60f5c09182b7057e2974496892f0ef623544aa8ee305f203140d3841b0a9a09cc2b6853d023a25641d482e51f12253431386b082470f5c6bf900509f620d403084eb0c323e4c1fb840d07c6048c46a88d711ba234417985d90aae05f417288d282fb106c1fe85770d89048e7c9840d07ee13ec09181110f1a05f2091c1a709f213ec27b89571266258c3bf894312d60bcc2ec80c50836047c09f8623024625a21f1cd7f200a0f5c30c81bb00c2171c7d583e30ea21c5477143e389ee13e43b885c71f563e4c1fb8061034e04441f1878d8bb21c1a1f1c2c507c51dc60dd80610b8e1dfc38ac2c5129d186680284fb106a3fb438a81110c3205f42ec815e8e0f069c383830882bf04440d383090ce219d4309861f02660614203815e82fb069c497895512820be4062841b023e04cc307817d0be9))) (q (ReplayFast.packedGroup 6 0x324a353c8d10d4e3332468c3c907aa331a311c62311a2373a47fcc7706fa36da47dc8fb19de0f3c67048fb87a60f446de48e991d222b20a9c14f1302007476b815291f306ec75b48f7822223ce1a683ab1a2123a6695822b189922be22b805709111c1e0888706915b352464582271b29229672282291c9114ee29d822b04662fca44dcd5719920f346ae487794b2118c01e8f2690eb33d468083c919f1210e1b2837b185120d66ec83d519d91cee39d83d5079637f239dcdf9079a37c236bc6d717d62fb41e48bf08daf1b5c1ea83cb18591b5e61383cd18411a9e1e58d588ccb36b41bd8da48c47373c1e683d51b6910b6009842c8c2f14a42a545f59a9633141e68d4e8b4b30345fa822917fd15de27f8ea5107114ee5ec822917ad146615d889a8a13089c6cb450197ca29945fd44c180aa1222169c24105a512260178e8f03b1116e0168b1e8823015c02a8d6a821714ec085438b80722faa1a2c45d03b10c1e22d8eb4817b02f44578f0a84cb00bc72840bd9e2a020405e423d86d20dec6d941819b0a08a469d40bd85da02f209acf57110502f6321827701de17d418381230b7a12a445785cb0376108420680f316b610441fb80bd0192122424982e5026a14242608ea90142171c29e80b903ba081c0f0848b0566099413983bb0c4613ac0c0873b0dae14643534181847a15dc1a2890303022382183c0ef0142190c13b85f5058a0adc09185bd0952172c0dd842108222d6c1fb840d09061224249853d05ca09cc1dd8623060e1b5c39d86a70bae13ac41a839f12aa276c28089b6860f13ac2d285db060e19d433686630c2e06ac565838b030a19922d2c4eb0b491bae023829a8da70af44db46a79216175c35343759eae3e54446423d83560dd42ec830b159619b409f813d0c9608f230dcc8b06d637ea30bc617073e235a30bc39f121e23e478388e88b4b15dc0d583050cea187c2d282f30bb21e1c30b896512a205f44ba461781562c8c565813f13a916967b6838a8aef15dc49443758356186c1ba8acb0c2e16942ed86630dd5187608881a7057a3fa228cc5d7106a069c421813f02c2185c30e86630da63a7c28c84d512991cee4ef89f11dc21cec1a68d10908727944cb895b1396044410984d519b11a9e27588ad11ce23dc48486a7120d1b5e4f0839f13e519962ec8877068b15dc1a2818110e6236c0d782bf1085060636b81af10ea13540c045778bb20bcc49188ef11be247448084170aee3c1c2aa866490ef2b2c09f813d13a2229415f86de8daf135436b43458bb221dc47e88ff11f60afc1a248f18aaa2512476c015003e02e2475cd190792341a39dc8b10e76242a472c1df09c5233e2ed830c915f3c5417688cf09ba146c25b85c7010222bc32180ef03ba3fe405c88a10032122c46ec289041d234672d8ce6919f0bb425b84e303be119404088af8416084407782c51ed6122a456c7570a06241236bc5db0a321b5c77b48a1858a24b454f423d847a262a1c5c66b0c3e0dd4488890307fa24921bac61b02c10426763810906ea0e2c1c38e10913f016c0f3489988123be2449c4d10b2122262078efe90ff102c20084071421216628b85151c7921560d781a7103d214e1a382068217042c1e0484b881a168a40cc557057620a2406c819101a0afc15e88469033216440c82b9109521360c98420908b17642eb885690871554414434587560d1241fc845108620fa422c84504aa09444f64845932a09744d4484390a6094c4344841802a007c059483d88da137a2fac31b0be9122613b864301de172c0dd8ef101e62d6c71f80c90692122419a483b86e2342a2fac31d0bea20e60668396906b224c45688a9114222bc353c2f90d4d0d162aa83451f1120a62ec8aa28e07015c381481d913e0aec458478d9aaa22623c4c5d910811e1e2aa85571385049e0938f808c4710c43114771858a122a39dc11113cd1c56765820e8dd70b444ec46a78aaa05f2321c1951d99188e21985088c3704fc09e89d68beb10fc353448b8b96170c2de8164890712fc1af44118b96023e047808d03490c266008bfa85a7130410d4165891e07c209ac4830916083a091c123082204d418485bd0e2a12a444b413582ca0bb438a81650612048c09a824b0bea0be403085bd095224f44f989f513ce15142e885c309ae101430d89f10ae6162c16986f48c37103c72788a71c750b4e2e884eb082e15cc360855513d905961848123026a092c2fa85bd0e2a12a44f984110246092c2de84a91216279c39d89f50246092c48589e7080e02ac08881a705ca059432189cd0c2e084c09e86630f1a0b4c29e857719ae10344f8456989ee139a29ec04701720ea600e811a86131dc438a8f930b423c2a13bc1931e89058e13b8fc482bb0af437541358bea104409a815d11de3c0420881350bea057447789af024626c417484d7133206bc422866f0dba2c3c4d2415d826a17d4208815d136226bc4d2815f05d626620afc5d9057e057a0aec5f5082204d44d781230e76269209ac15d05d604d40ae8411105204d420889b30246018438a815d09ae13dc27385bd1dbe269c08882dd05160a2466586430c4504d60ae82eb0e2a05742de8edf1f260a3420884f7024601840b184e70a3e124c1fb82b705d20a2447988eb0a8a04d20b1c1570e2a057427b806109ce147c2de8edf1f26) (q (ReplayFast.packedGroup 6 0x10345d74315950e28dc546407b9d92024c749807b0169075622184bb173a3b645584061809e2dfc0308a7f06d60e045b78a3716ed0186027802b0836105c20c8053095e10ec25c84b7097612f45b78b1901160c543488687041a2dac0308f011112264450d85451431018605b8f6b1d7a0cd2029c41b082e106427184e71e0202dc7c9840d13f60b3c27d8ebc809f013c23b844f00a611e40ea8469159a113c23b847903aa1a6c58184790a220da4030804b083618b431a85eb0d3208341d380d913560cdc5c349ab81262c9234dc37f167111a60278053089e11dc23c81d5068629220eac51108360d0c0ea8a4101c611a41d341d58a2208bc34d81d50c5a17ac1068995866e295234dc41b01c6265455b447988de11dc20d8aed1682145c1a1847914c5006e00d811a84cb10641a1833714c609945cb44f98a2e2d02030c46f08ee0184576838314dd11a634985eb041a0cdc56c406188de01845498343147200bc1a282918c5a17ac10683371505018623789af07062d02029c04f08d2014c548846908de0e0c5e54053809e11a42378bcb00a60dfc0bc8bbe80a7013c025847708d22ba42378bcb086600ac20d841708322cf428a822f00a602cc06c83a70d261a6c34e86370d762af41bf8369177e2e8c1518bb30a520ee407b811a80a7024c1b48ba2809f10cc015841b00a60a440308b7f07060da453f8b6f05462dcc27c869f0d2a26ac02783a6935f106c28b8acf01c22652030c5a109ca2cbc2f18060935b038c59744cd82f20ec405983cd099926ae06c8ea09333107428e429180a60a445bd846516fe19e61bf8b76899b011c554429180a62ddc1bf8b7f08e22b541488b2e87d7011c4cc4291889e106c28b83eb05222dac19e8a5108f3038c1d3869b0c6e2c0a1f5c51708361b1c36585eb0d3208341d38b6b01c60cf452840e9960e0832029c02b07d6014c074411586f62f0a074c0e906f60de45e140e9886a113c238837915ca00f433f8baf1db22ae41ea84cd15de2ce2031c03d171e3d9c10686730d1e2c8431b86791671014e1be811507d600ac21c84370866113c23c89ab079219fc1d88029006200ec34f8687041a0dec1b2806308e22b045cb8a3514c62e9c0ba805301d1018e21c84370866289c5208a9b15b22b74031817501d3024c749802701fe03a24d5c11508f210cc4d5847115c20a8c1b28adc93570fdc219837b06ca162223cca6f08e20dec549411587d6124c01581d108f20df408a4263808e098c08d411586ca113c01e867f0866168427289ad135e02dc0ba89ab007a04524d7c44f007a19fc21a843315122a1c5b883e7003a0f024d6c50b007a106c06c83a70d3618dc22781d893572ac41518ab493530f544c8499787ce0d945d143eb87d600aa4c8c41708322812029c41b0832014c031832b172d19fe1e4899087d70fac1e783c906f60df41b2867e87d7113c1be837906f60d941f5867f13230c8c74383b08cff10cc2c4846515222efc5d182a3176516265e18a93174e0a8c5db43b1882e106429483b087d700f41f5846508d62bb21f5c03d15d211c41bd8bca81d300fc752839301260fac07481a489f314a420b8419077203dc07d8aa9008e16221d9c093004d013e28a8b2e8057013c5628417083200ac5c1803b06fa0de41bd8365152e2f1c5e98bab09763a4c04982a3177603ec1e583b30be619fc191845508c62f3c5788049040602d427c80b880570d041a18a67179e0cdc4cb8b9b0d1e264402b8601064a012c54b80df00552646227847708de2bc44c88bd2933f12ec5b8499d811a024c1cc420d88361064106499788320d0c19b8a671f622e6a027c997009e2eaa4cbc99717060da44ce404f933e013c54b49a38c6e2ada4cfc99717060e0c4ce404f932e2e0c049804f02ea2f1c1bf899d954a2f4a027c9971706013c05c499982e63b224cbc37d06f20d9454b8bc70ef22eaa4cac3a70d2e18c2296c52d04d500ae015807493231a3c2f586370d8e2adc26a8072931f10340de496583723c6a49bc5e31d2a25947458e4d0ca22d8449b89c8927f027449f498d8bc613ec2108197073501860308e4c876b004c1da44c5802a007c05a406580ca07c216cc2d90989262e292898b06bd14de29c85370b99262e0678246931314c429785cc930f15cc1fd858a92ef06c412b830a92eb04440998e8307b125c627d896b8bc6148a467c1210aaa176418686710c261ab437487471f120f342b345799d32233a19fc5dd0af217342bd8ea480f713ec2ee81b3067d01e603d800100f125960658b2686c712ec1b1495983620c2a4a8c03903b239dc089485190a2254412e825712d921464ac885092b721bc12b897892b3219412c882e92a3255c7dd89e6929f257c7a189f291f723ec6db8dd307aa33a24a6c463079603ec7d7494b87aa21da452cbb5114918260ba8608860f132c1834855835a21524a4c57b1ea115b62ad856c928b156c7e141638afe058a49bc03f126d250e2ce829a926f3c0405c492987060da4642490392060dec1c1836919212496492837b0706320a492cdf706fa322a491c2331a552406283831d1202120a488c3691bdd243e1b48da892130de41b38db2914b39144528e49044e31ea482c7f70ffa0eac3f745099abe142465c490392060dac1be8e10920732641b28ca89203007c28248d1879a) (ReplayFast.packedGroup 6 0x2dfc7528390825f000423684671cf210640978921123a134427c8bca825f11e4234800108da119c73c84730832125c50f88c904ca0d2c148811106ae0f9c1c9812f0812107c0668fd4892f000423684730a7e16c40c581830b5609941f3833f07d316c40c581830b56106446284d107d2188223cc0010a7e16c420b818b030616ac20c8a1b067e230a234c00108e611b408a444f8a6214cc727440980022b041c1837b14d63e8c55443e9976e0f2c5bf43b18002105c20c8a19118e2e4448f840702220ec420684211572064c24c8e6a8763106448f88c70a7e16c40c581830b560cfc51043a98af610342e6819908410e9e23684670a390e4e0978b7f01660e461be8a9280c70004239806317950cae21c844b0aa10456195811486530cac194834b945e0dec51a412f976e2dfc1e5837d1582011c549404f8732013c13284fb127a04ba19fc4091e9e2262195c37906fe2dfa194c5cd07d2045608a8b76862b119c2a8429186f614445bd4265800211b4239804f025f2e9c1b28b7e809f0da41bd8b6e805706741c983f4805305547904001805200ac20b8419000228644c888c30a8a286c780891b0222099415f82eb13d5000e2ef829080030004001804f025e2dbc1bc8b9e825f0d941b38b76809f0004014804f0655000e0008029009e00ac001840d062a04bc194832b9c7e0d04548836b17450ca60008029009e2dec5b7833b06d20e545bf84fb12790c56015800300021064194833706290ca61ca883909f6218c1d28a06862b00a4015833b062a265c5bd4291881a21344a4412f86f20f241be836507aa2e7c5438ab10c122e72029c57d0b021132000c001037a0cfc014804f0056105c20c80530bc6177c09782910652286450e8a2106aa101426884df17850ca620c854511920ca44f7412f8b66060c20c8a0913c60cac45d4053800206f401485b3030616ac20c8e9d00a628244f188bb10c60afc2b5812f0dde038c3514053800210840db8e9d067e00a4027802b08320a44029886b123e0e942038a1d095a2efa029c421036e065474e81bd082e10642a2834b11862054464887b06aa02942bd85a3080e014c546434b863a105c20c8265056e0af415f87c513d626ec1aa856d11421574226429187a60a441a08bbe867f000401485b30836060c20c81bd13ba27fc45a832b857e20a2194c2bf04c90a461ea83d316ed09962d98183031e16ac3bd4083819a0e6a000c029009e00ac13283e7010612b400040038836106420689f713fe151450040018056013c014826507ce020c1a0800116e60dec7518bb6800300ac014826507ce0c540278083068e0d0420b84190a520a44000868f0d1618042f983b107720f24001800b14a226b403a429196d60a4452a400188361064194832b0846000402b867f14a1020e18a841b08322e4c5d9808306862dec22f83c90cfe0ec4000833e81072ecc18a8b93083610641a48a5f0106015c1d8833f95f20caa18ac337067a0cec52f8b7b17660a46018845f0cfd0996014802b0836105c20c89fb1322107c50c88c30a8a286c780891b0222099450b83a510ce033405e839b067a0cec47c8a33157a39847f142658832105c20d89fb07ee0d2c014804f0a1613ec1488337067609945bd82cf06fa0c52148c419082e106c4fd84fb083a39f404b8361097614820eac09b06c104be2d98183031e16ac73940e980220ea2041ceed06822ecc1e68abc805300ac24980290a220dec04180e9025e0da41c18b6f14fe024c1068b7303aa2dbc049820d16e6132c1488e931d4a0e4420c841d081e098c28e8aa9079a281a148c43b097e09941aa8335081e290a132c4170832266450b420d87ce143c5b841d586f614440bc80d90836075434f8695074d07561d883cd1552011c764412f866e020a074c083066e00a41bd8b7706fe00a2041c02906f6020c33c80290106013c1bf8383064a012c546408380520dec02780e916d60e0c04140e9805214441b4802b06f6114c027841b062611f4106868b0d1217ac34385f30d2e1b1c1d3849707060364074808316e62dbc53f8093099903a6229808316de29fc1f382a3021626442578b470a86071c21740839f3e38fc56480e880f7012c04980b280c3020c0ab80b08053018403d804f005604bc1928ac91e8e2a947cf8029066e03a413283cd07a60752074ca39150629bc0748b0283ab0cdc027832500223e7c7a38ac903a9099620c8a3d155a037c72841d584ca0a4410689af0d1e18dc19f412f809e00ac09783250022012c0228051066e07541d8826508fa083434785eb0c6e1b1c1488adb067f2c0c524429194de2b84572836b133e2b72132cb8f15062e2c1b5899f170d0756352869f0c6e1a1c106899516062b62097c04f064a012c0228051070229bc51c8291160501ee030804f00c72b2471f8f9f15da099454980df14c50186030837d00c2018c015845300f60f2433f83b100621a7c5318687041a0cf45cb407b80f60d945d3407b86f20d2c5db8bc30b120f9c2218eb113522b02031c02b009e0df41bc8365062a018c5cf812f00f6106c2d08ea109ca036428583a680f7114c34986950d3a19f403d83b1064600ec0ea407b87aa0f240ea406388a60c7425d82cf1d26138c27384fb0bba01ec00a80290092011c33f82cd067e113c151853715ca11342468062889f))))) (q (q (q (ReplayFast.packedGroup 6 0x254124435986b20e62227c0cb049110ae25e8b48867f14ac19f410b87ce042a212ce710c6910262f584d888070f9c1e043f383d209221f4c0ab159503ee29480fb1ddd0f963c688ca80eb015c24080750bf23d821dcc5d5027e100c56543b186de1982168c5ad05a1054e45f83b9118217441d9881305d221e444380a30352054c1d843b98766204c1dc83a511790ee62f083b911660ccc73743b987660e8440943b78ba6224a1d9c5e709510ec616e88a287531cec43a43a78632021c481439387020dfc64c439181fa14b21bac37d070638721abc4bb06c10d560d788ce86a3111c21c84e686970dec1a5413586a204d217ec4d509ae28520f2cf6f12f2135c51141db888e10e426f4087888a10dc26f408584e20aba02cc05916fa2cb40428231044a28fc53e4085965a01645be808706aa0212043c2fd03b50216596808516b2079417f8301010e24aa0f2c03305fa0bfc18082fb125e25041aa829f0432085c5a28443099d021617e805916fa02140edced1139e29f41bb8b6c810b01645968b1706aa0a2c5be828915a6076c166405980b2293c5968fc106aa2c5c01982ff06020214111822101122b4c5a2829305122a9c5ac8131053e2242042cb2d0066016452780551f820d5458b81e505122b4c017828b010a0b320f2c2ff06022cb47e0835512560bec0f2892e80b32cb47e08355162e0bfc18082fb00b2080c5698221125e24ac10281e596b2021e15d893a80b301b45968fc106aa2c5c01982ff06020dd4111892b00b20a245ac828106ad01665968fc106aa0c0417d8b17044624bc043803303c22b4c1048035056e079402c887d1e9a24ea1bac03303c20dd41668385851608221bac089168a2de401982ff06020a2414a8b5917020a7c2b1898483cb2c5c019835503c90d5e14f8b4486ab00cc11c8b1686a30c0c1ba434b86fa0de465a433f88fe0a7c24e86c70c7203d40f3800b04d50ca60238350859f03ec1e68529076d0a461488cf3079233c2148c3d507963792042c08503cb0a44212842303ca0852148c1d7052218b4215864104290a461f281d684cb0fec3794183832a3a9a0a9c40b09ae3c4208acee30a4500ae0dc8f4a8003106c000802b082e10644fd4001852200ac0008115036e3c045c8814b089e16e41f9855108663a4c14b817a822b0a4401580010306177c2bd842103260fc4299818b02a604520c5c53308e60c940098ed6830700ac000853f0b62106c0c581830b56106413242918056000429f85b10836062c0c185ab0832103c2068265940224344fb833f1169067e2068e6a825f00fc1d9404f8b3a139a015c12f0056013c00085e30bbe10747a98355107a04542398550825f013c2f380010a7e04ba015c04f000214fc01585e7025f16cc20b81830b5610644f58a19059e0e12015c04f0b7216f40008533005604bc1f8819d073610d42f185df0a8e0cdc08a412f883a013a015c39500560e62031c0a51595013e03183f7009e000429f85b30b62105c2d58419140a1034505812f140e13441d2858b10c61bec37488bb1412159c15f896513c504be0278419025e218c5c6818f867639b2097c00109f60e9c20c804f082e28145c8891300c61034052818f0a6214cc2978989033e28941fa8fa3025e0ca20c7c4fb074e1542097c00115161542031c04f13223a7402780630832218a031c42103263d6c0278199032e000420c83a50fca281c27d898d074e26247828398809f000420b84190762013c7808063123610344c78e9d120e208c43d83a5057e247427d83a7025d018e1d8804f000214fc13285c300c610840de8193031e3d6c1f885331dae008c281847308ce0a420c7c5b3082e060c0c785ab08320b3c80188c284cb013c000859f04ca0ec40278001084206f40c9819703320e641cd8989063a0cc419b833b05220b3c2bd835507e211340118ed6859f105c20c89eb057e230a148c00108ea0a42132c265009e000423a846708e60a462368fd284cb013c000812f0b3e06f2097c04f0002105c20c812f13d61f1c3e2840d00060ea41aa84210a5e11340cb848d073504be2d983b10b56000429f85670dde19dc0c18419061a018c2108e9d032e06641cc839b06620cec291883f13123b6c7484063809e000420b8419081a166c7378a17074a1844433404f8762000420c812f0aa214c4297804f00c6173417d82ff13de271415d826480c71064027841714362e44490812f000213ec49e88c902220a5c204404f80020ec409785510a5e14cc29885270a6a14fc2d985b1082e16ac20c804f1722018c202829109f624f448e84d10b162edc5aa86fb01fa1ba41dc887b0ace1a9415e86590a590a465c885b30b5610642e68e9b05f60bfc47e890711ea391c15d86fb0dd23fea031c001025e154429785330a62149c29a84170832018c2e68033146228ac07e83b90d4a1964135829f04cb0a34516406389f604bc49e80010aa214cc29f85b10316060c2d5833f000214fc20c88c507d213441a08062809f000409785510886105c20c804f064a00440258045066e0d8447c839510ce13ec1d28a16809f000409785510a5e14c4221826509f617340d1834b145e013c167837d1449099620b84190002285c54e84d116fe0df41b28a931d4a2e9a097c001082e1064219847308da119c73c812f1722286c50b84d104ca) (q (ReplayFast.packedGroup 6 0x46a0bec0d702fa0b8418f831d0052050c22484370632154420a862302ea0e9a170c31f063a00a40a18449086e0b942a8852f05bf0c6418f8dd31b960f246db42c386320c746e883b11b8909962a284d11bb1035e0a180c5089210dc18c831d04ca035c2a8808705c217ca132c0d7010e0e9c13282c304ba094c22484370aa2050c0628319063a0b7c170c54509a238c41b28e1e85bf1e8c78a873684cb050c03180c50042005c18782b704ca1eec16f80b884cb13443a840d780c605f413280d70f1e093c3ba426580c60974129871b1e2a1e3a0bec437088a0c6418e82e709c616ca0a1c063018a1ebc0a187f302fa1fbc2eb82e70ebe0b8413282c304b21e02132c31f063a00a43f482e1058609943c0417d818a05f42ec831f063a018c3d780290fd21e0417a875f027e100413285670496048c39289370f2d0bd60a187f300c60b9c3d74265827e10041f4417d82861fcc03187af05c20b0a0a1c1430b0e174a0a1c0630f5e0b8c3af4063818a0bd421f86090ba2050c3af8611073a1fa41ff8063099613443f785e309de1f4c0be84f51d161e5a031c609028610fc031875f073a1fa41ff841704ca10dc222831909ce386220bc75f073a1fa41ff8437088a0c7420b84e708370d94716441784ca1d7a1fecbbd1c6a384c1bb8c9a84cb10dc2228319063a05e427389028287182420280c50a8a112421b80630aa2009418c8017063e050c1328531023635ea132c2650286182420280c50ba215d421f82f5073a1d8420c83fd0d8213ac20e84ed1e3a1d9a132c143018a10fc1ce85b08287182420280c50a8a17442ba8449086e018c2a88319063a09942aa841b0286105c709834d0faa13bc1b480871c3d105e1b28efd0d661bd41bd858a84cb182420280c50a8a112421b80630aa2111418c831d04ca38bc70d836f09ce38ea132c609018a112421b80630aa210541328179074d099620b84050ba215d417a84ef04ca1f641fe86c109ea1e642d683a10e550ff62a285d10b1d099620285450ba209943ea83fd0d661bd47234265880a15d418c831d063e0eac1328e171c521acc1b786f50b15182603187fb087e1db406287f30b8e182440086f307561adc3568f890e991826031843f073a1db22e3c3f70a6214ba2d5c40b080e1fca21fc1570b8e018e2d580630bbe0c6c18e8f010c4a108474e8197072e10fc3ae83a10e2110fe0de843f0e4a0e843e9443f858610040628449086e111421f86530e8a18243a146538bb20afc38346118c220312276c31b063a13ac27683950eb918967808319063a3fe42c4c5a11205018e0108319002e0c7478085890c4a1ff478085df018a175c3b187e9080e168409e81bd1d3a0b0c395825d00c518963f480c50f060c6418e8f010ec604f47fc840712060bac2d082c31f2617642b3872a8c2315543f3441b8aaa1fd2062c61109de1f7c3f88449086e0c7418f86531f26106c3fc80c5073a3c043ff8551069a0eac714837d0c430f5465181751a21031630887f10ff21d2c27787df004a005c18e831f0ed6046c08880c50b5623cc3ff40c58c221d2c3b581a70ca63e4c18e831f100e105401487b9027a031220dc6210ffe16ac1ce85c6818b184427787df0b5a1e7c06282f908361fc43a587f90c4a2262310c61109de1f7c3f88319063a0c7c1a686211c15194e30884ef0fbe0e84399462187561fe2308c80306360c743088839073e1f7a308c803074a1cca304c31d063e3e5a2fcc2bf1e9917ce2aa87fa8bc32eb42f045e79b0634e41148dac8bc3360c69c822718dd105e20c84170fe90e9e18e83a68ba7055c2e3c437088a0c6418e84e70b673fe448145b18aaa1d822b3c25701462b2a2a1c29f0722194c72c85208a7302f477345218902227a1dbc31b063a20e2161c3b705861f44012801706360c7418f85ab0f921f0c41c8f010e82046c3e387bf11ee1d621dbc521076e1f32290c4ef0a850b0e29082c30eb21f0c1ce87c90b0e112421b831d063e13bc3df834d0f8e1f3c2a883ab0a8a38a2290c31b063a1f341cf85670f7d0ede1d2871e85871f3c2c383b7010e13bc3df85210f860c7c18e80290f52035c3c984f50836102c29c82c28acf0e9441c871e8a43055c2c383a1073e1c7c3e684151f250ede0ab858700420c6400b831d076e1f342f1890301663e4c28f85210042005c18e8319120602cc20a85c3063a0c7c1fa834704ed13be18d831d0a690ede18d831d074a1c7c1db88390f7d0ede06b879309de174c205831d063e106c77d87c900521ea41db86f50b663e7206bc0d70ace3c643df85b1073e1f322d9c5390f9d16c62b385ad89fa24da2d5c40d0af9162605c89028b0302c445245679afe159a2bec31d063e283a2b3c0d70a871efc1d0871e8a7315543e3439d881e14c206bc50706360c7406b839c8a6b13ec1ca453182963d6a297c40507f22002296c5390775149e2aa82bf1f122c2c2b3451d8a6e0f02287c595151d12de25b84b90b9913e617284e489bf3d64241852504890d660688358899f145c28a8e1c899b2d847b144a9929e256c7a18ece893b3d642924009844a002210acadb1e762b3a004c23909662d74004821486eb0dd424e8cb889330dec24c449d86ea0dec64b449986d2383a234c4bd08d1125e5b080b4891b2d8405c415382a622aa23cc5bb0b8e148a234cab30432) (ReplayFast.packedGroup 6 0xc6c128815f04261c740d582f9039e072c0e680630e2e028c6b18b111b1e0a940c840a382be0be40e581cd0146064415382a11ac9028e0e581cd15ea0a7c58a40638046051c39a82ed0e1e0b9438c813d05d61c4c18d82510e3a06ac0af82f9039e072c1578727023a10640c84023828e09340af80bf01ae007c00a814905d60b9417680b104aa076c011874f0eaa084c03189590cda192c75d87650bba029c2d484cb1cdd018e17685d90ed1008e0a3814905d60b94176801f002a02c40ed824d089610e422384410046018c33a89590bb23992031c2e50ee604f417582ed04aa0294302861f02be02fc17c815b01ca00040c8812b0e71008e0a3814905d60b94176801f002a02c40ed8255049a112c0118063055219d4051813b027e1ec476b819e855325642ec87b68147028c0af80bf05f2187c302815b0dee00040c8812b0e7d018e051814702920bb400f8015016209340af81cd00c5076e12a824d02be02fc17c81cf039607340ed831d0eae1e9c051821304a229d46308c5903220a9c08e82e70f4909560d881a90ead09460af82130c9a19a411d85af1e5509360af824d04a2076e20b8776828f057c0ed82a904aa09341288785028e1dda154c2a905d21282154c5870e260d4417a41db8552076c396858702be10e422381cd0e26138426982f51b160b8c109871883b7161c0ed80d68553161c0a4c0d70292076e1a885e31cdd05261d28148828f051c06b414985861e1206bc0d703b605241d087da81af35fc0af8149017e007c00a80d705ca0bb405882a90eb61ef43d5877d0352028c10985a9003e111c0e6835f06d2319206bcd7f0292035c17182d102be052415487bd0f561df412883f30cda198c7838b650fad0b461d087e081af35fc0a483a10292057c3de825105de035c3be875b0fc21ef416887d685530e840a4c1db0e5a1b5416f871d069a1cd439081db0e5a05240d7870c82931c4c38e85d5098e1c640a485b90b860aa4185c3f71e910aa638e85d50e260c6c185866f0dba3e4415442df8e1e1c741a682df0e690d363918721004610e400f8447002a0d7c1928f0100061c3c420811b0e521c34088840712060d342d08d12898f057c18d821315320c2a24fc11f0242127a250c31b0e25086e0a2817a813b0274263821a81ab0354013449f8d0a1482211c4a10846127a00bc0171eb904be00b812e80a7005c0294115802e04520a2c017028913be00b88a0824f005c09344ed802e140a262c0171ea9113600b85048893005c7714445802e1c1221fc0171ca5009e00b8026886f005c22641558ce219b432e866302a910be2178c56845b08b41178c98885f08b41178cbc882f0bac3c544138392073447444018b86148a1f9c5d512b10fa627e83f2824b115c5ca4085824a02121f0c09105b10d6627f835887b3005c11b815f1ae90ee601e8708876f15dc04143b1857e1e221d3c2b91f49019e7488066873b37741c18c7c863f07240e68d28863b1e9c09e87568637057c125824d0e390c66256820a85eb072400f81cd002a1602173c2c5055d0aa62c88a7b05510b862ea89768293073c0e6814885bf1c8c386880b0e610b4605183b885531ca406b871883b70e7c1d2872082bf057c2d381cb039a392c7cc85bd0486065c225843912020aa42108841002a0c94168840d03b6240a168c01508720c940af85a7039607347258f990b7a090c0cb844b12020aa421088410b121052154c5bd08720054780842103b60c940bc890282bf10e42238d7f0f221dbc154879b09c6096426a815f11da05e416887a11ba210143ca42d185da23b2161c4470872138c0e481cd098a2292154c15f11da05e47a4415f85520d446bf87911e021d4c39e879502be1e72154c76f03920734452418385620abc2dd818282ab0b4415440d782aa035a0c2c6490ccd05f60ba80931e2d050e4848dc506ca36da06bc1cf039a161416d40c5874a0e7c40840b3835e15e43a3408788be0c8a031c21318bd00a629d8500804b15c42b7842e80430eac1ec81851cfd005e03180c50892009421b8319002e0c6c18e831f0286021c27782c30aa20084014839d0f761eb42a28e0906ca035c1e5811b1a2d00860a18087089210dc161855102fa0084062831d063e105405982df06fa0b8471482e719550b8618e831f0792188216fc319063a0c7c7058e130a8a20041d587fa81670b0c0a18087089210dc2a884ef018a111418c836506d20b7c2a284e71c3d00860108319002e0c7476282e11f263d241b280b319290b0e31282c3010e008418c8017063a3b147808f93016632941b28c9485cf0f2c0ba8d1685c30c6418e831f1c1a38941e48e2e85bf20041a687e28587050c03183f707f2101c0be857d0f660b9c3b1426585ca154206bc31d063e0d94714408784ca0c7c18e806301ae1ed40148143018a112421b8319120a3c042a88805010e151471b837b1c2d09960a180d7063e0c7403187b500521ff41fc80c50ece04fc13287dd069a24143fb83e10d6e1ab47c4874884cb035c18f831d00c61ed401483b70ece008418c8017063a0c7c059872f014a24146498365194505f62d584050b8e1db206bc14300c6035c0be826505c215f43d983f90586167416f426582fa035c0a18063018a112421b8551010e09943dd42e181ae050c18c831f0b3e188c2098025002e))) (q (ReplayFast.packedGroup 6 0x3bc075406980d22374105406981622b8c21d8223139e03ac0f8806902b508b612c824f132506ae0d583d307a2387c1178d4e835706ac2208e3a83d70f44095410d82560f546bd410985160842058c0b109fa25aa058c22d021202c411b815f05d2048c144802305da3b9c122825703c20aa425481cd04d6109c2ab811f0556196c3728ffb10a102c6084810d045a08dc0af829303ba048c14480231dce091c06780b1061e07aa16fc583086d07ae12281e11dce0aa425481cd04d607ac42881111c06242a084cd7f02110b5e1b48ca48463137c4814109821a08b4091810905ca0bb4768823103ea113c16f842e8463042411b815f045a0a2401181df02460774086820f047e0b5c11842c387960f54658423185da0a5414482930602399c42882c30b32107c1188537020f041c76b42319cce2144154832504610b0e0e682c284631b5c1d48131089608c46858d1b07923492225cc3b188e0f2461f42d7845a0424176812305ae03ba223c83b1a290dbe61d8c4506de30f216bc1dd0919088e16b816905dd042611b815f045a0a24011829502460774086822303ea020412b81090896111c254444b82f21332084cf5906862f140844223845a08dc0af82231e2a12a412b828900460a54086844790a215140e68f2284af113412b825910e10426292810885870b0c1188c8d18720f4c64342e785ce0f0e1e183d107a637e21e1cdf307aa3802173ce6319ea0a9e1e78cfa844708b409181dd054d07ae61c822319a90436116810d03ea0b9a086c22d03ba0a041e1820f03d207ac0918293088e091c0ce81a107b2043427283010b2a165c2e685370abd111e11683f388e226d21e1c2890459096e40f825b12150a962ae855b086d08b615283c307e6084411682dd176a3b44217c34312050fce15283f304210a96164822c8543189c3624129876a02d4094808e84cf130c2e6422d9e2a0f0c150822d04121ac40f481cc845b0f0c1508267068608b478a828b051a111c21783d510a10a8609182671e2a0a82133cf150952082c1e182671cd22e640f481e1055209ac152426784163c540918b61016e0b8c133844a889b216c12d89f488970d2472e8eea845b08b462744478dfe30d41188cca88830f541e98e188873157c2e6441788d209121e1c417078601b4040820903d217ec15481cd03c212a413584271efa196c372865f0c2a155c08f88511ff604dc42a81ad05da216a213c84704b626f220bc123078607e412284f908d10fce03f80810246125a1e1c3c3024613942cb85a107e6091c209c197084109ae12b825904d50fce23789b487cb095c12c80a310910f0e1a4820b1dd613e472e43a78b2a165c2e6435195e613921a6c9bd049e25fa19fc0bd12790c7e0cc81a301e50c7612588ee844b089444b431b88be01541ea8f6885f3158c229833e85eb149448142f19da2240a173c123048a0b44172846885bf3d047b142d188e22aba154c2a904b23f72154c80f04b622c20e6c1cd04b62032112c1cd04b2089412782a8858738146ff83d319fd0aa615e897e854f2d8405a8bc901710a9628b80e310ad0a865b08bb084f704a40d2426b874e2122134c46d0935099e02580b484ab12b47114251810203aa126c465136908ee04780b4844b266c12789f28207040c01341db83b631542288c5283b7115c22e8cb881e306640d180f0839b1e3440e83e4837f278415c89be835708bc1128d2e831b34f46c382291ba105462308b94829b05440a6802682c311942a3415b96be3daa0aacc7106d636ca0a4c1df09cd051e11e8dc906ca36ea09fc19d1d5e390c27f839a827b114c274413b88be3bca043c3d50d1a30c4043412b825604ec68e83cf1a0904ee1e183c51a1904ae4758d20824f0b14093411d86be0d7426183f081cb114c0728548821f18bc2f7807281f7037c45740e58d921b6a06bc52b053e2c6c72f8a4a81870a7c1c840c1888610d427140bf88de138a054c00f05e1028e0d783a71032047c0f084931fbe17e2031c40d1d39008e7ec81e9128a07740ef8085089a005a010c6fd0cd61bec3568020803f04c407d400d82be051c011873505d60b94176871d0e321c3c38981ab027a0c6c00686690cea3ae4795400d8046187c357801f001a03f4393870d1f121cc200fc023028e1cd438982eb0636057c17287190426073c0e68d80801b06fc01181470e6a1c4c176870f039a07240e7870b003e005405882eb0e3a06ac0af82e50e32084c09e80630186030405180bf0152003432b863f0bd218b40e580d701ca2bdc0ec842704d6043c456829f1acd043e01181470e6a0bac389831b02be0b9438c8213039a16746c640e58046051c39a82eb0e260c6c0af82e50e32084c18f40d78392072c0e684cb0466349c209829f04f6079a05fcc4918c2056c087803901f2250c2f48c6b0c5a0d12051c15f00c60304061818d0046051c39a82eb0e260c6c176870f05ca1c6409e82130e3a06ac00f801501621c2c0e481bf039a0adc14682c5060a1c5c33781550c8e099c13480a3189205840ad8c6d046a00e42f887008147008c0a387350e260bb4055870e80c7008c0a3873505d61c4c18d82ed0e1e0b9438c813d02be084c38e81ab05f2094403182b7058a0c1438687170cda047c32581910b6a08ea031c023028e1cd4176870f05ca1c6409e82eb0e26) (q (ReplayFast.packedGroup 6 0x20dc15f880889bf025c0d244d39f42221a266c6e50ac913264d186cc85ab262418a401789fa005a055c2d5122237da053c0ab014e2082263c175016d108e2888422825704ac6d244c385ba3c647d9439389da0e521a5c34b072638641c18c94897f1a9c2fa4485873e0e9442e4447890a075a11ac0ab04690e2602983f083d70244272412b950a34e2086c10d02560f4c0f5436f86de111c1bb83891a0512e6034887688072dc4221840284e709cc4c44267897e099a250c8fb07ce188a24dc3e707790b5e1c182d6892f3d9c1af4487890e0272247c497091e31ea24bc38306d231d2247c36b1b91121601e848485eb3d9c17a448d9b5a14446d544879ece1492112c2250535121601a8039187510fe6d78cdf07aa3692043c0871a6d0636034818c803f0f3400f4023858a008a010c3fb004108fe0d3843e842f08fc10b433f81220cfa043c03b010d11ae2ec8526802f3e6400b446980d23ab2222c4350889115603486f6846b01a411a426180d20982031c5df00c5113601e8f82886b169c00643c187ce10cc1b0801d086a0f02220c07f00fa02040068026869b07841a6443f824225d2217ccdf1b4a34e44a58dae85ab0dec1b28dfa84df09bc21741cb856624b421f41b5836a072c157419b85aa066a0f5c3c703d6385a21ec43d1d7e31ea21ec38306fa36ea137c37906fe37da125c26f04960e04641442f9bfe0dec6f94427871229da125c26f1be504366bd810d1c2a04aa0cdc19b1d8a092a1f2caeb02290f862538436849309244218369183d0d9e2d08aea86ab3dc4099414d828a0532128cf8b077e09421a6c033091d066e7628c94813f066c04f843e8137007404d827a863b11b42a84307852e0b32173c01d13010b7e076844085ab0e041b38379192109ee02e827a85570afc1aa42a980320cd2150c9890aa109be1bc837d190d09ae09085f884b70bbc13782da84b30da46534257845208cc634414d829a0bba126c431087a154200fc02d003d09264218c24830301a40c042319252186a117cc53045634c2116c8ad045a08ac491422d989a08a46314181830236ea10fc0690b490876242855e819f165425c84e681233c340678e95010208740e48049095a3eb418f86430a3e056c23882890c3211340a48a8f088602442dd8114843b020478680cf1d2a12b4108820b04ee190c28f844d03c200cc0ad8a8f0f810606034818083db01a42f3416583c200cc0f8850f02c905560aa837d06ca31d20e6c21f00f103ae22a84511b75033e7858f0d0b5a19ca048c715042101a603482c9061e01a6034812303da0964048849301d60aa425480cf048e09140cb81e103f607a413581cd084e178475086f90b9e10820f6c09100d20a240fb80cf024609141878254819f033c0348259049906d615282b282bb1194273409981320872067cd7f02ba048c0f68069036a07ec06741b582ba06d40f68259012201a435881cd03d2214a0dac15d024607b403481f7019f09240678341046105760488fbd04b2024403482a9036a129442881ed024601a40fd824507c20adc12c8091095208b41808493058a0f94213855702ba2d24221855f0b9a173c2ef856b04ae1b9c26b858c82bb024417182e504ae057412d41b584b2024415484a900d207b41a38123045a124c10381e103d209ac0e68427036a1be40718844845b07dc0248bc5048907b612c80911afe388a0dacbf7045e306a0afc1b503d9047e08f820681230244164815e8443117c23183071ac106ae16d857f05bd057e1878090823f121c032409184b2024427280b18b2e168474e40af82622532048c08101de020478a806904b2225c0af83411af202c421782c504420adc44b80a1069a0a34145811f0dbe0c740bc80af012206ac15040b184b2057c13b831f0c8601a40dd8207090e019415580b115c610cc221822c855701a444b856d095608b41558131054209960b9853c845b3ecc04882d504ca1baa112c26f05dd057e12c806903ee01a4235804901220a4c14082950512225c0af8493024611a4112834103760c7c321849702f20b9c1168d3f0f0e0ec44f34469855e0ac421f85c1054a024c2644091812234cc7d94259895a01a2127c57f05b5092e1b28ca482bf057c127815f04961f2a128c5851f89088612582590146260a034c4690a3e01a2058c0b11b2a08846a440b1845e3eda034c48d00d202c41878250891b01a405882c904a111a623482eb024611a42cb848d0162148c075412982da04a2234c46909c9125e04780b8891b02040344469824625aa034c12312d601a2226c5dd017a148a200c5b9080101a66bf8068888306cc0bd4069816203ac03480ee885f08b44f3824b13490c76217831d121510be12c824f11cd01a603480b101d60a24107842f03663c6c7758ac9069110be058806901d601240e4842d098a02c40758309837603ca034c06905da084416280b104162b1c7b581f1086238fc1a442ab861208bc7dc40698556012c0588211058a082c0f0803301d609dc03481b300ca10c41924069816203ac13b861900d20bbc16d85b90b0a10540588e9d01d50aae058820b04220b14111cac70691085e5388197055501a605880eb01de01a4058809105ca085a034c0b100d2088c04882170752012469943a9858a0842034c0b101d601a407742ab8b2610ec03242238162) (ReplayFast.packedGroup 6 0xa246ed8da30246113c16881310102304a168c0690ab221f426182d0813f012400b8deb1d4202d46f3809306e6378a00bc0171902027c7a38dde813f005c64080951bce012417284e50122354404f42e5802e320404a8de700920bb4764809f86da378a04acea10b4207aa00bc4171b46025404f80171b220a246ed835306b2080c0fa8de91ade059c0acc2390a2e24e204fc095002e11c41448ddb067e368c77383530102304c0988e810ab2379c174815904a5025600b80a108e20a240e4809505ca010c0fa809e85cb368c04882891bb6304c172835286b30b94609409581220a246ed80950bca368c091835305ca304c101852285cb03747e540958122005c6c882891bb63f342748c1303ea368c6b7823902ce0d641024017897a05241f980910912025400e82891bb6105c0ee82e51e6a0fa400b8da305d607d47e680dd1825122625e88e5156619141448ddb082e02446d1816703ea07a460980dd05ba3f3220bc0691b450b4611c8d9084f30cdc6f0420183fe020a054c201015100d601a802f17b5059e23881670efe105a0b3c47104f2010c144828105ca0f0c168816684f311c413c84bd05ca0522215c49109120b942154491809211c42488b6109ca024405a449189fa24f2244c04908e214e41da877f09d9094e12988728833136c26e82a4875706bc2aa82bf0dc50e56040808284a7236c1298d7f11aa238479f839511be235429b825d1e2a206a0c4c5550ae60eac7c486ab0d5a1ad436181891cfd094e12988d708320e7c46f441991b221cc47088db02460aac36a88d484a7236c47084fb11be21cc09184eb04a60e5615588d884a7155420c85d711aa06f41fb88d914520b7447188d30a8a15d47ce8ec0845330dc62282291869075614f83ac8357050c5a584f4817b0e541cd81a103a902a60fb82030785021e0aa84f5081a2a02041c28b01de02a410081fb0592021c1a080bd05da10b419d81ab01060f6403185a11d52051a0d5c0d907b2018c2ef85a104a614741108488810f03bc05484a5095609f41648201012213941a0822109220cec0d5815702f223ec04341ab84ee024427282ef11da06ac2438146892302a410081fb04fa0d0416482c50122139425284ab092615940bc8123089e1564034822101220364248855b0a2a079425f895c8acb048c13b844f0122139411082ef085a23b40d58ae3088603641298ed70911157e0dd8f08897f0ec405188f087ff0ffc43f89148913334436b8055097e122436b455d92da0e7c4b1449186f20dfc248455b985e356c2608d7c892335dc6a684c1184902a632882890c8609dc07780a901de082c16281f1086238fc248453780d214dc46a42538122094a2acc069012231722a5c02d1da9152618980570bd9151e22c84511bad14ee23f81e68a1301a4284425380d2048c4ab896d089e094c499411f823e084229bd00111bd14267ff896c8443088475a4257949a2d9a05cc049017108be284822f04ae1422292cdbb150a350226fc3791b75112e1bd8be487271a1c303420580d22d420a6c14d022a01fc0fc82050bbe16842108199037a0b1417284df025213d2102c4e5029b053408a82051e0225ac09180b70475053608a820512d613ec09184f70b9601fc03e800d05920b140a6812909ea055420f844a8477168427a416f816e05bc11d415b8246388c18085cc822f10441974115851a0454144815b05ca0b140068393022a0b240ad82e50516165c2d084210332045c47d8484822f16842ca859710a2388c091810d1cba045a1c9ce5d0a4a0cec25580c11d460e4a0adc11509c9053e051888a822f14dc0a74115822a137425682c50512082c4b584ad09fa056a08ac5e315d612b40068349022a148c23884fd09f2082a043c0871a76338408b8d9a810f2a140438d428a63301c06f8c70810f2a140438cc08a331464454444b88960d7c00e827a8a430844104807d069a07c216bc347078503460688e7c82b707e42458afd0a49014e12688a700a502a60ad80a8837f14840df421786fe0b5a011c4350045073e0ce82168207073c081452f801a02443c2452d81222bca293c9611d1225ea248c4a50692124410545258446082a290c2bf0da5143e6208cb7079a32b2282c33d06760842277c0a5105d137e09184171c45127609182451c450d5e24e809c83ab075426f8356827b158c09e444590a60822209c34106860842152c2a509dd0dae68b836b188d0e5e1ca83970b7a104a127c24f074a0e84501424f90de0e7c430424384860e941d089fc848721a41cf885e82d70d0c1054167888a090c0ce824e80bb05ac0b3805c825f035409783968a07055427a840d06ad0f662ef8e9c84f3111413c83d8890b121443283a113f1140607180e117bd0f661ec824289ff00c401d8be689f30b1456344f591fe0e041bc8c7089db0f64123444b812e260206ac0d101a90b9e3c389c70ab228720a7c3bb1dae0b9c0a744078af614b2202c5b910990fe630783da87eb101420383f9124d006e007801a83ab12ec0ea405380a60fd2161c44b0586234464d44e981ba368a26bc4d70a950d6649782bb1255007e2b18453003d0aa61ac82a88993270415c89e8857b0af415f89b8825302dc05a801902510f0e256820e8563132403942a7878633d41538d00813f0ac415782a5034212ec04f44e19056)))) (q (q (ReplayFast.packedGroup 6 0xa240e48049098a021403480c7061e028474288fa8143028415e889d0576054a050c4c9117d027600b8201041d015600b80e700aa081c146808280ab028402a80cb03f602740348413028d028602a80e70142082a054c45d08ae3752050c3a9039d022619b8dc080ab039c10f8069019a031c06c8329011202840c0814706f60de41ae8d4119da063423183e71b9a0f2c057832f03da01540fd8d6c81430d04044c01701ce0844146829080b3166c54e4033837e146445c4017834606647a580170b9616fc18082fb1e3a388a00bc03316560a2402c80f9002d00ce0198b3b00b30d0400b403380b22ca4142805916520a0c55086e1166a00cc23f8b430ac614a41e680e480b300cc044805905f22d0a044c03309260adc79e40599f52005e0198059015203540508b2b04be022453b80ad1652005c55080d7052a2d0a050c0d500b20a24050837d14ed0286050825881ab03540508017059a0a2405484930b8a16fc2e482fb01e22c740ad40f1812203544e78069015200cc180816102b22c4a06ac5c50b7e172417d80d501e2056a0b0c2fb00d20bfc09a40d58152124c58e40a9851e058406a830105f602a416680a101e20952054c0d5051e17142df85c905f6080c054831f02b50a3e0b080d500b22a8401d825f14ee022416689cf16520a541448b0d1686080c595845f07aa3efc7c28a4684bf0df402c416181aa005c12f8a77051e2cfc2568059070e0dc459b8b330b420582147c05901aa097c00b842684bf005c07885c50b7e172417d815b0066078414582d681ab035412f829315cd097e06a803303c207441c240d5967601a402c8abb01aa2b9c12f894b1799097e06a803303c20a3410440d5967601a417f82fb051204d45b140ad806611fc02c8089060e02b4166803d0d72005c3168a9514f218e414f80d481af0f5406b4259802e0b32117c5630969083606f8c7a803b126c00e820c83cf375c2958d9e81fb00b461940d5875a002c0f340458706004e0098ac918a5004e12b837f1966011465783c1064a00440098402808b035462180fd19761a840228be308ba0cdc64f8057148a0a3464440fd81aa310c01c837f196611740e882570996097c1e683dd127e08bc35d86350c66182c3688e7b0c76185a06ac37f1966095c77a8eed197610c421983c1195e0a0c63f80fd02ee0cdc64f834305162f8c644802f075a150c14e8c5b01d2006c24b81f0812f025c06a835e84af096412b425f88b214a41e682cf0d4a1a7431b86d909ae1aea12cc369093209647d18ac901022e84148425986d20dfc7508e2a84af0e0c12c42158bbe085211cc321028d04be01f812e842b15ec425420588ca12ec25684e283e70dec1bc841a83c7143c0f18007078e32c20f1c3c507a630fa0eac3c517d9060e44d8183199a0f1c6ac4183878a0f4c663416b8bbe10e209dc0df181502fe2378a3a80870b1414d4007800e349405f837b1a19001e00380bf1a1a010c09d4007800e060c0b5821083072b0c1ca80bf029905ae23880bf1a1a010c27284e30976345c1b685a11a4102fe1a080bf06862fc205fccef01c6348c05f8c47009601a419b8d0f04be333423b8324817f02841b583831a4a02fc021c16b1a1a0d04021851e82d7010c1bd8d24808712b46918cef00d2001c5f880910a16010c66682110272343c19b814c8087010c67784ad000e2fc4071816a808712b40038043041505ae0f98d0119de048c03480911e621382021c8dd000f33bc0ea86c70bd60d1c691816b1a1a0ce4687847d0102010c666821515de311c003838f030507561a38d2302d6343419c8d0f08fa010c6668adb19dd05ae1a38d230086333401e833d1a1e11f40b541838386345a021c1f50086060c1ab836b01022f120c1c1f519a607fc6808cef024601a41a38d2319b6091411c808110fa0d4c140829f03c624ac31e81830caa24d44978205072211aa0e1c03f1aa105ae5778cee82770d947518d16820f048c27a40c3833a065c0bd40618a66041a018cda5006236ba00bc0a100c2005c14980ac802f0284030808900b20c5c31a86810c5a03d40b98297008e1134019860302360a2c12b80f70276005c0618bb8827700f401983c903aa2d32030c061051e0d0407cc03303c205aa030c343006607841a0820e8063080c602803108be0c441498cdf07aa04ec33d86830c1a07dc6b481c300aa0cbc06c8ec300920a046cc80f90d1a01842f442918106084205fc4bb017d09e62cd8aeb15fd0456005806f12a103861ea813a813f04940988e8d00f101ee0208602802f045406c80171a8a368c03d8deb013e377c0708c8109720de41b28de71bc605f425d82a30521027e08a8da301c60ac203dc11501b2005c6a28da3013e37a4034827905a2378407086cf190200e41b48cf31bc605cc03d42d184f204546d180e30672304a13cc37b1bbd045613c8ddf022a304c040807f06fa0d946408d511bc5045600b809f04f2377c5ab806d0422020c08a837b1bd509e613c82b18686304a13cc0171a8a368c04f8de900d2097c13c4261846e098204fcda3068e304c04f80171a8a01a4231833b1bc2038c381413988ae0ac2087c457021e04e204fc3411bbd005e00b8deb013e0e0c640409f802e37ac1448ddb013e024416881f703ea368c6f48c1300d2144c445813106a50b461a98d6f013e) (q (ReplayFast.packedGroup 6 0x56605b819a82a7012c1a44149881629b208cc43b05510326221821d019103fe256896b1e1613dc296814880f701ec0c440af88a608ba045c5db02b900f601e815280f73c542ac400187f60002029c32b00a50186280853080bb06840304041801a3ed4020807b05da046402e8173004e139400c815880f7010408d810101fe0a4c0d18445067a03a4131801b00f600347da830f011616842ca85971cd60d3405781f10832388c28140af9ece0d8c0cd408b8082046c08081a3068e02bc045896b09c902be177828305b617042e18401015d068e7da814c8117068c322808b05a611120d1c343029a068c120808b0889068e25e821905c603a20acc159033503f61fa83ff123103de07e80ee809b167c1ec4029805208b409880f6808f0a2c020804701de01040268211040e07842568d7f1c4607a40bd84ad092601a40c484a903021be20ccc4a307c1064603489790952257c78a8f7e831b10d40088b61043505ee034817b104d06260348f2f111506062ec85d712b905ee4a0825d128d05de41583a512b905c6034852682df167c18a416787d6050a021c2ed008613920afc03d09fd00e601d803917f105762ec85d5144503de07b82291996089c66c40cd87de10141f640838b721082025c34300960d0456482108097012c350808300960b14066413984ae38e2003c0071c6e0f4c68d40c5818a22dc1d08816823f213c1cf885681a3047c67a834119be047c0688cf4823f047c1bd8cfe823f0df461c8379012a33ea068c0d106862fa2068c06919fa145c19b8cf702722b2466140a192ce221415f89548087010c2f1811e80870adc0af80430122138405081b1035a220a050c4ad01220adc0af804309c202844b88ff281430bb41718f0b01a2132c02182bf1102028444740d19e16132c04882b702be010c27082ed05c622344be895f12a606b4050c57506163cca047cdd90ac63752021c4ad02ce0adc0ae816f042201fc1048091001a11e40938043055a141406880690bc606dc5b2851f0142023c209835b02a9010e02181771e9105be17684ad03be05ae2f18091001a0f9428f4167895a147c20082b705da3cfc2de84fd09ee0524290416585da0586575831c82bb3cfc7a484f7095a09a428f415b82423b720a9c02f0715052e071820c800f0f141e38006820f02440068448800300040c441038002064205fc0010b6d02f667683d11ba1026e04d84df1ba1026e1bd837f1b6d025e08181ca803302fc19e84bb0032121c4c6814b06b5006605f84bb0122057400c800d169e041c19e8487017a3cc403f82ef04b6107c16d82750882025c04d40bd817e0cf400c817116ca02f2083c4bb02ba100205fc4bb09ce05740488084803312ec27d835b0906041c05f804f09ce11c428d8091029a006427e85bd041205940a9815982ee03a20a9c6d516ca0892083c4bb09f63a4c05f8106829706f45b2825105dd02f605e8a80809f11b40274137881e052c0db817a815f02bc272412d98360e0c5ee411f82463c7207ec00501e5036678a8153112a04b44d382bf012226942ed81af01b2145c1cf830d023e19c409086130d5a1d1c09b83db005a03f20a9c12d134e02441818509112a04b415f8091134a176c0d7830d0ce21ba47f0811e825b35fc78a899282530a34041411f9e2a268207ec4d900ae2b7a07cc123048e388a07bc229045608cc65f40f19856001c0ea8bee81cf2c0c017842481cb082c27c8210802f005c0b54061802e018204dc0170135017600b805c8107005c04140bd802e02f206bc017023d035600b816e819b005c09440cb802e0b52064c01704cd031e00b8272815f005c1d340ad802e0a82053c01704f5028600b84b6811f005c047409d802e069202fc3d100bd022e0fa8166810b11c4237814d042101d62a6854f086d0196174825280131b1c32086390011017e1e7800680ab029c277825280630a245648049018e3e1c0d08281006207dc1578293052a001407380cb067607dc09a805509261564048805f1836305c5fe8515093e25742fc897880bf024406c805f1ae237b467a8df7005a04b428a807512ba20644bc405f86f6381467f831b1ae5015609a86648063039c107803101ce032c11140318392012426280c901ce033404281ef00bd001606680311dd6031c19480d901960334073806900aa072402484c50062019414481f704e20a7414a80050116302c23e8c08811703640458dd719d636fc6cf802d1636015c792408b812211f46e08da71b86338c28881310ac6232a002c1f70512022c257809d038e10a46ce8d9f000a300a04ec0a1013a30346048c0f1806151c258831314e502866ea8dd703ce33ac6df8d9f0a8e2c6c189862a813b02742a384531bb102760028dc11b4e338c2888131039900160028dad1bb233b409885630a9500162888ba918661b1c01680f5000e001466e408b95c603dc0454065802e0a540fb828901ee065c0ce81cf00ca2b1c21d847b05260a04045c08b181a302c6048c0f18062ffc2a384b3062612c40e38a7281173a4c04e8dc719d636fc6c4808b005a07142a4409d813a14446d68dd919da116c6e0409d8142027448740a19bb233b46e0845301f902762a38ba9039a1b1c09885eb19ca07f4671403180aa0a5402a80e7013a0d0402a80e705120274034803101420a4c02a40a180aa) (ReplayFast.packedGroup 6 0x952058c005178902b60028e22814b00340a240a1800a0ed204ec00510a102660028ea0812f00142344091800a02d2043c005016d0216002882e810700144044081800a20aa039c005106d019e002882480cb00144164053800a20ca027c005106100e6002886c8067001442d400d801a001605880048063003c04d40298a220112002c031010208441a08f0d010201940dd80f3000a013a00acfd103b1004600a80110ac2105419b84730052121c04c80528053005414684730022154420a8163061e0bba008c473002a107435080110ac2012c77a813706c205840568123091d005600a828d0065005601c86a1002a00440b08ac9009600942398f9f066e229c2b0824d00ce0d84014838880cf01cc09c82171c4232d407d8c2e80530a3419b819d032610842de839b1e6e012c2398f9f01da00a4062403382c2012c2398f9f066e3bd416f80c3056a0a140db81bd013a158472181b5072e00cc118402988e63bd40258f9f02c2019c01c8285056a030c3508011159206dc0de8137013a15841b08099036a08c4014813480731a8400a8011066e11cc04b80cd114e1584126835f00720e241cd819302fd019e03380a50706347c0988c2e80b70a7c02d853a80cf3104643813117c100c6032808101de00c4184401b9bee006c6d2404f861e013c0408091004e157c1cf80a0809f02040dd80bb061e024401380650abe19941cf8082806700cc1d0880c80870064785404189ca0066031801900ce0244007804f010a129c238834912d601040918043087e04aa042c01905da2bac0838f3e809f059400cc091016e019c0078f3f0b7a170c28d84f709fa048c187806306920104027801902d611c404240198032021a042c2250a41006603384fb0a6a12b429185dd0031019e00780db151e019c19e83c300d60cd2033c33d031e16ec00783c306620cec06d8091001a021410889c909ce019c08c8ac703ba049a06dc5dd1e1e003c775833d0785033645380cc81b337045558d6c81af168412540cf877e3d7c76b40cb804a0842064c28d0421031e2ed818112bd02fe701848c814b02941c183811bfd0296645837f190d020e034893080e7354c6ad837718a101be6388c970a263262031cac90686003c529405980e630cc36383a1081100e60ce819701060fc2015c0391989009602c834100560d2c03780931712009419d80b7076a018c09f80371ece0472037c4ad004a00ac19d83970682016412782430aaa03141a382491712124c04a80e30762047a031c255012901360f480c8805710742cf80cb02460252012c025051a0194048834706760d042338f150056249413780ab083a013403185510abe031a026c3b71d5100ae0dd8065068e03dc09a8467068e0bdc32182a5009a1582012c3471d5601940158f0d0c8609dc16481b91d4e0a1401885bb0566035a00dc0690a2a006a00bc8bd004e02fc5098d7f13ce0afc00b80a510ca279c17086750c0a033c48b81a908aa061c0124017917a009c05f8d7f014a21944f382e10ce21ba4356867714260afc03487eb0fda01bc00b8a06817f2854013806905d602fc4f340cf85da28546bf89e7014a21943f587ed117a284c503826b057e17540d8806f01c60c3433886770d5a1ba400b40bf942622f415f80bf141a029445e88650362284c1ef86710dd21ab430986750bb20bcc3f587ed140e3e2409083db07563c0c7f083af00ae114c03880db00e6040c36381410bd102fe50988bd07ba281c052886503620f7c33886e90d5a184c2ec8f8902420f6c1d58fe10266114c1678afb00e502964b680a50366019404080f6814b22f405f80a513ce0afc50940a5804e245c06c82eb142a0bf405280ce817f02fc1d989e6819f0b744e940bf917a281c1818917034e036411b8509060a19c43748a130bb2020408d8fe1064e124c0a980ee814b084c79c8185046900960528148802f17541798fe107b60eac2aa845300e611f42a086c70bde17ac35f80250d7a13c405f400f802e3cfc088800f002e11bc2b4400f82220a2400b846f0bba0c94007807f06323c7478f8770802f005c2378110802f3ff406784e51f1a0304162801680eb060c11981e280b312b40328351095a129402c834100ca003427280750976066a08dc1af07f20f7a04ac347012a157c1a0811a812b0d0404a81ab0135025604a834701de0d0403281471d26110c0b78065028e03bc75483e70122107420f8b9101ee14f4311855c812b0d040948e8106ce00340cc84bb012a0552094c341028e10f4749817d1d52110c256840d062a1284242411b823604a4750843c825312b4740411b813608140a1411180ca0532080c51301fb01a400d40b1810204a204bc87f01f9019605881ea8027004c65c404788962f7a013c9791116006c4b68973055625742aa80270222069c0908047026618543768ffb0719011e7cd888a804f25e44b9888b003601944ae82ab12d9006e4b6811b058a0c3c4ae89790a5e222c15f814f04a63fac088897b01a203a400d80470c06025c0138553020206244b9414f92f2046c162830f12ba0afc1eb411b8236251c0ae895d0512053c4bc415d8592046e445830f12ba251c15c815d04a625b408880d1008e180c08d81011fd625cc173897b031308fc0cf8abe82bb251c4bc896d0aae0c3c4ae888b057206bc17683e312f5))) (q (q (ReplayFast.packedGroup 6 0x8542a6818b0079000e00185df081a10840c9819f018212ec0828ed9077e00e2004c02d0012009a01ac02d004d00362678db90013145c01b4005800a0d0c1a3800906ea00a428b80ba8013001419e83430082028c17683330bbe03ec2108487032e02a427a400580fa00d4081803f068601b404380050142035405880a5011a06dc053800d001207e416380ab047a36ea006c07d067a0284006809d013e0afc04c81bd005a02ba01ac07d06ca0dec081833d010e028406a800d03e6036c207808f1a2a0ef41e58e26805b00b40208035013200d40258069013500e6007811902c20a6a01ac069005100661a38018805b00b417680690067021c014c029087900b6176806900c6021c11d401f808e0bb40208015005a007c03f402d85da0ba402c83a50065007e01682ed003e011c04581af057e0c3433886131e0600e41d28034805b011c1768041002a016c26a888e803f011c014804705da010400a809b087a051c1bd840f02ea024c1b08ce1088615841dd80951b7a36d46dc801f0059011e17482ed0159010e081804300c602e2021c00f061e01a405d808900f6017403a8211041e07a421581e11eae3dc405a8ec31ef6155c02780810cbe196c0d786af0c2a1b941aa8f89079a3952016c0510cc9002e0818ac9002a09940628051069201ac02180c31b4a301c670802d02620a546de856308461b2c3668eeb0c1617fc2fb80770582002c14e81130122055c02340c580a2083a061c37b00290146014800f00a1010e1bd8db88037010c00d40178086005a05ec043020102ee02180fc804f010c013407b808601ea05ac04301f102be02180f6815b010c079408b8086022a055c04301dd02a602180ec813f010c062409d8086030a047c0430175022602180ac80ff010c0f240758086064202ec0430139016e02188cc80b3010c4fa40358086287a014c02900c60052014c3830682012c022845115920cdc1a18c4b18e62f6c01a802900b101161a080448093074410840378a22005200cc29300320a2c103828b061e00da00cc341003100de02181e1092601a405a807b01fa064406381e90df203e200cc01901b6059a00cc0b90879005600a8dd90032303401b8fa91b760d946e4843d0ef2026a00ac019181a012402e8d4108c214fc00c8c0d006e0cf46e083130382124c23e805b011e36b40fc827f1b4214ac1a18dbb07722a142f586bf07920f3c06c8dcd1ba200541a78dc880b70064606833d1b8201746a0862900b5006600c805d852600da00cc01900da042401bc03b006e0146018843c807700dc144803b1a820d040548dd519da303401686b90c5a18d431785eb0bfe17bc279808880330d0400c4037806e36b400c805106823752028c05119da00ec6068131005a0cdc6e08a570c021b3405786a11bb100de676803b181a36b40988d4100ba37540548125013e039c52281151b82055c19b803b181a36ec21e842d006d017601d8c0d19da04c40128dd91f1e015c19d8dc080770d0c01d405b868636ea024c3471ba900ee01d8dbb19da0d1c6ea80751bb2149405e83cb1b9a017403f80cd087900ee6dd8ced068e375407580751bb200ec0ff81f51b5a35b419e8dc100b618fc34080490645016e02d82871b4101d607086830cfa18dc2f781511a8207fc0fa8dad027a35b201bc6350d0233b43788835079600dc6e640499b7610f411c8265009233b441a8ec9079611d417688a71b99006621e809901350026004834700e9002608e80750012369400c80ab1bea00646fb8d470706320c289806904de1de4068810f067a37b2069c0d70081006600c80d28013047403a8da5001237dc00c834701a703f428b8df4801336940698d9303ea080c6b88df508fe0022069c0ff01a6249207fc0ff01a6006a004c009160104761a1807580423054031804b025900861bd8c1b0146008460e8c19079e0dec60d8019037a02746024021819600841bd8c1b053203441e882791831008614a8bf709723012000c5d10aaa056c0008021130e1aa428684cc800f01d40038d1f1c660f3471d40c78a16031a08dc2bf023504660078942820b006447241038032040a02ec19500b9030600c80c081a700641f940018ba2000205cc23b0081028e00c8e80808f011c4ce80b904210246283848a808f267452d403d920629841a540138026011c1c18c24802b0f9c082401386fa011a008c0130706004c564803d0022167c19b834100c6024400a83811c71024600980110b3e11cc7cf8063070230ba00ac0df115e0e047104013959200f477a804b08e63e7c5ea83370682018c0ed8013194232e45f285fd0029004e0318ac900960d040ed80110b3e3bd42398f9f17aa0cdc1bf80130052327402c8be0807b00442cf804b00c600f4628837f18a900f61c180630022167c1c08d5a8057057c01e802a8063010c04381190b7a0444018806902d205e40b9816d023a034c0c6819100f6024402482c501f2028c07b411d822202b40184119810e05e4789411185d2021a018c087009605e401841079ab6347c4a58e3a800b00145d84103800a0d4207dc00502b103e6002817a81ef00140bb40f3800a05c2077c005093903b600280f8818b00140624055800a015206dc005098d035600281c2819b001406a40c3800a093a05dc00509090036006812e816f001427040b5800a) (ReplayFast.packedGroup 5 0xe940134001800a0844016802700020034016800b001100060008010801b08dc04b40079a72000c00681d1000a001c065829a801b000c1468031001e0034009801c801b00c40078013000a0064612801503a2326406e800d004a07ec11084c11aed003600c800f002a004c0028c25005e00b40e986310c9e003200cc00300310036009800f000a07441a4800d01ca038c130401980620dec00c828d03a20014009802b068a18b407a82c9000e006c6118c0717d6304400f8c268037006414681d1000a004c0158345001e001c00d839d070618b407a80130592325c64d8c71003f07ec13680ab0596003c178401b803200b422e80131a12338461d81fb01ba2b44667401986f6124c0098383005a003c03780268027000c025800f002600ec16480168027011405e8050800f001c1a081d1000a09f4108400780060a1400980310026040c016801303a2009c00c887700be026404d8515000d0066016802703a20014015822103ae18d42ff85050032145400d8d0b184a2c147034019805a00140e8842f19c2301c5828db0802709f400980330031004e019802d03a2088422386350bfe0014011833b00c224940098079003e04c41c18d0a80470014024401988c60744002802b005a075c43b86350d02008c00c810b06950076016801d10ed008e1b780e107f9007600c834b003a240a00fcc3b160a323a00cc37d0585004601a83a5005a019a001c0030022005e000808880230b24149800500320842001c293000a00640014007820e3862001c05104210006001802d004e001c0028041002200a40918023002e29a400f84d1029602140278073000215140298859052e04da011c0030082001c1a0833b0696240c7b382f5083a262c0268244802f009c00182531afe008c0638075015a017400b807a8013009c021805100120c3c05f8c79027602da003c111000e021a00bc0b50a8a1872003c005000e0a5401280c8800f00b4025800702f205cc0868031054e04d44a281e9019d001e016805d010e055c00b84d312de25a44ab8887010a031c1d1800680031514000403380060102008c035074a00b4041400783620c3433886e90d5a184c0908f031fc20eac08d8f890166015c0388495065a0e4c73d4003805a009c17680870006003c199806301a60e9405b400385da000c1fb82eb005a094c01380af074a0214041865300e5000e0de85df0842065c00180a905da00ca001c2ed0bbe10840cb8003127e001400380870022066a003c0870b462cc416c8407073203a400381e3011d001e0438055021a03c456480df000e01941cf802680070bb404385df081a10840c9819f0006)) (q (ReplayFast.packedGroup 1 0x5c02880010012005c00180d1004a0d040168027000e36bc6d2843f000a07dc19d802108be35a46d38411022e0384240867b0bd62e92004c02d016e) (ReplayFast.packedGroup 0 0x1afe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24028 : (runProg 6 (evenMask 217) (s24028,get4 s24028 0) p24028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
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
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h40 h84 h86 h88 h90 h94 h100 h102 h104 h108 h112
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u112 (R u108 (R u100 Z2273 100) 108) 112)
  have u106 := (R u112 (R u108 (R u100 Z2279 100) 108) 112)
  have u124 := (R u112 (R u108 (R u100 Z2285 100) 108) 112)
  have u76 := (R u112 (R u108 (R u100 Z2286 100) 108) 112)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s24028 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4708,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1011 84),(R Z5827 u107 107),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u38 Z2357 38),Z6791,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3359,Z7684,Z3359,Z3359⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),(R (R Z4940 u76 76) u86 86),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u94 (R u90 Z1319 90) 94),Z6066,(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R u49 Z2610 49),Z6970,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3639⟩,⟨⟨(R u65 Z437 65),Z5135,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6262,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 Z2847 127),Z7117,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3880⟩,⟨⟨(R u15 Z728 15),(R Z5436 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u40 (R u38 Z1939 38) 40),Z6566,(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,⟨(R u127 Z3164 127),(R Z7398 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R (R Z4288 u86 86) u106 106)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4761 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1077,(R (R Z5862 u107 107) u124 124),Z1077,Z1077⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),Z6842,(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,⟨Z3458,Z7792,Z3458,Z3458⟩⟩,⟨⟨Z247,(R Z4991 u76 76),Z247,Z247⟩,⟨Z1344,(R Z6114 u88 88),Z1344,Z1344⟩,⟨(R (R Z2673 u20 20) u36 36),Z7007,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,Z3703⟩,⟨⟨(R u15 Z519 15),(R Z5182 u107 107),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1712,Z6335,Z1712,Z1712⟩,⟨(R (R Z2909 u88 88) u104 104),Z7169,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z4018⟩,⟨⟨(R u79 Z751 79),(R (R Z5488 u106 106) u107 107),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u40 (R u38 Z2034 38) 40),Z6618,(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,⟨(R u94 Z3223 94),(R Z7499 u88 88),(R u94 Z3223 94),(R u94 Z3223 94)⟩,Z4366⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4810,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1168,Z5963,Z1168,Z1168⟩,⟨(R u113 Z2533 113),Z6897,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3517⟩,⟨⟨(R u15 Z314 15),(R (R Z5041 u76 76) u106 106),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R (R Z1418 u20 20) u26 26),Z6163,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u113 Z2739 113),(R Z7039 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3767⟩,⟨⟨(R u15 Z633 15),(R Z5341 u86 86),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z6395 u88 88),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2966,(R Z7213 u88 88),Z2966,Z2966⟩,(R Z4080 u76 76)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5636 u106 106) u124 124),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2134 u106 106),Z6694,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3253 127),(R Z7537 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩,(R Z4527 u106 106)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4881 u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1205 u20 20),Z6022,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u49 Z2550 49),Z6933,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3587⟩,⟨⟨(R u40 Z369 40),(R (R Z5086 u86 86) u124 124),(R u40 Z369 40),(R u40 Z369 40)⟩,⟨(R u94 Z1530 94),Z6211,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R Z2801 u86 86),(R Z7085 u88 88),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3849⟩,⟨⟨(R Z695 u30 30),(R Z5372 u86 86),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z1922 u102 102),Z6478,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z3084,Z7292,Z3084,Z3084⟩,(R Z4168 u107 107)⟩,⟨⟨Z917,(R Z5730 u124 124),Z917,Z917⟩,⟨Z2317,Z6727,Z2317,Z2317⟩,⟨(R u127 Z3294 127),Z7604,(R u127 Z3294 127),(R u127 Z3294 127)⟩,Z4646⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4735 u76 76) u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R u84 Z1018 84) u88 88),(R (R (R Z5841 u106 106) u107 107) u124 124),(R (R u84 Z1018 84) u88 88),(R (R u84 Z1018 84) u88 88)⟩,⟨Z2367,(R Z6797 u88 88),Z2367,Z2367⟩,⟨Z3417,Z7740,Z3417,Z3417⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4947 u76 76) u86 86),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u94 (R u90 Z1325 90) 94),Z6079,(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨(R u113 Z2632 113),Z6979,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3645⟩,⟨⟨(R u65 Z450 65),Z5143,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1629 u30 30),Z6286,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2855,Z7134,Z2855,Z2855⟩,Z3886⟩,⟨⟨(R u15 Z733 15),(R Z5447 u106 106),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u38 Z1943 38),Z6578,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z3194,(R Z7408 u88 88),Z3194,Z3194⟩,(R (R Z4308 u86 86) u124 124)⟩⟩,⟨⟨⟨Z35,(R Z4787 u86 86),Z35,Z35⟩,⟨Z1083,Z5891,Z1083,Z1083⟩,⟨(R u49 Z2513 49),Z6861,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3465,Z7807,Z3465,Z3465⟩⟩,⟨⟨Z264,(R Z5004 u76 76),Z264,Z264⟩,⟨Z1364,Z6131,Z1364,Z1364⟩,⟨(R u84 Z2686 84),Z7014,(R u84 Z2686 84),(R u84 Z2686 84)⟩,Z3716⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R Z5190 u124 124),(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨(R Z1786 u36 36),(R Z6350 u88 88),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2920 49),(R Z7188 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z4030⟩,⟨⟨(R u15 Z760 15),(R Z5496 u107 107),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2083,Z6626,Z2083,Z2083⟩,⟨(R u63 Z3234 63),(R Z7504 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩,Z4472⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4835,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1180 u88 88),(R Z5975 u88 88),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u113 Z2537 113),Z6902,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3531⟩,⟨⟨(R u79 Z331 79),(R (R Z5046 u76 76) u107 107),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 (R u84 Z1431 84) 90),Z6174,(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,⟨Z2750,Z7049,Z2750,Z2750⟩,Z3794⟩,⟨⟨(R u79 Z647 79),(R (R Z5350 u86 86) u124 124),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R u100 Z1867 100) u104 104),Z6414,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R Z2989 u26 26),Z7236,(R Z2989 u26 26),(R Z2989 u26 26)⟩,(R Z4112 u76 76)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5656 u106 106),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2144,Z6702,Z2144,Z2144⟩,⟨(R u127 Z3259 127),(R Z7544 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩,Z4536⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4891 u107 107),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1248,Z6030,Z1248,Z1248⟩,⟨(R u113 Z2570 113),Z6943,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3595⟩,⟨⟨Z390,Z5094,Z390,Z390⟩,⟨(R u94 (R u90 Z1538 90) 94),Z6223,(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z7091 u88 88),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3860⟩,⟨⟨(R u94 Z705 94),(R (R (R Z5397 u86 86) u106 106) u107 107),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u40 (R u38 Z1927 38) 40),Z6534,(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨(R Z3095 u44 44),(R Z7308 u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩,(R Z4182 u124 124)⟩,⟨⟨(R u84 Z948 84),(R (R Z5736 u106 106) u124 124),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2329,Z6736,Z2329,Z2329⟩,⟨Z3317,Z7631,Z3317,Z3317⟩,(R Z4656 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4743 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u84 Z1022 84) u88 88),(R Z5846 u106 106),(R (R u84 Z1022 84) u88 88),(R (R u84 Z1022 84) u88 88)⟩,⟨Z2384,Z6808,Z2384,Z2384⟩,⟨Z3433,Z7746,Z3433,Z3433⟩⟩,⟨⟨(R u65 Z226 65),(R Z4953 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1330 90),Z6091,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u113 Z2636 113),Z6993,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3663⟩,⟨⟨Z472,(R Z5170 u124 124),Z472,Z472⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6299,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u40 Z2871 40),Z7146,(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z3980⟩,⟨⟨(R u15 Z741 15),Z5456,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2015,Z6590,Z2015,Z2015⟩,⟨(R Z3201 u30 30),Z7422,(R Z3201 u30 30),(R Z3201 u30 30)⟩,Z4326⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4793 u86 86) u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1092,Z5931,Z1092,Z1092⟩,⟨(R u113 Z2525 113),Z6880,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3491,Z7817,Z3491,Z3491⟩⟩,⟨⟨(R Z294 u86 86),(R Z5009 u76 76),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1389,Z6139,Z1389,Z1389⟩,⟨(R u49 Z2706 49),Z7026,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3724⟩,⟨⟨Z579,(R Z5319 u86 86),Z579,Z579⟩,⟨(R u100 Z1797 100),(R Z6366 u88 88),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2943 113),Z7199,(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z4042 u124 124)⟩,⟨⟨(R u15 Z766 15),Z5507,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2104,Z6662,Z2104,Z2104⟩,⟨(R u63 Z3239 63),(R Z7522 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩,Z4494⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4852 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1190,Z5991,Z1190,Z1190⟩,⟨(R u49 Z2542 49),Z6913,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3553⟩,⟨⟨(R u79 Z341 79),(R Z5075 u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1470 u30 30),Z6186,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u38 Z2767 38),Z7062,(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3823⟩,⟨⟨(R u79 Z658 79),(R Z5360 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u38 Z1875 38),Z6438,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R (R Z3012 u106 106) u124 124),Z7263,(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩,(R Z4128 u86 86)⟩,⟨⟨Z864,(R Z5688 u106 106),Z864,Z864⟩,⟨Z2154,Z6710,Z2154,Z2154⟩,⟨(R u63 Z3265 63),(R Z7562 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩,Z4552⟩⟩,⟨⟨⟨Z152,Z4902,Z152,Z152⟩,⟨(R u90 Z1264 90),Z6038,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u113 Z2574 113),(R Z6949 u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3616⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z5100 u124 124),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1553,Z6231,Z1553,Z1553⟩,⟨(R u63 Z2820 63),Z7101,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3866⟩,⟨⟨(R u94 Z713 94),(R (R Z5402 u86 86) u106 106),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u38 Z1931 38),Z6546,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u63 Z3126 63),Z7333,(R u63 Z3126 63),(R u63 Z3126 63)⟩,(R Z4256 u86 86)⟩,⟨⟨Z969,Z5744,Z969,Z969⟩,⟨(R Z2344 u111 111),Z6747,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3323,Z7646,Z3323,Z3323⟩,(R (R Z4668 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4749 u76 76) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1071 u86 86),(R (R Z5855 u107 107) u124 124),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6825,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3452,Z7764,Z3452,Z3452⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4964 u76 76) u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1334 90),Z6102,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R Z2669 u20 20),Z6999,(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3694⟩,⟨⟨(R u90 Z491 90),(R Z5177 u106 106),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6311,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2881,Z7159,Z2881,Z2881⟩,Z4002⟩,⟨⟨(R u79 Z745 79),Z5461,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z2027 u104 104) u111 111),Z6598,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u94 Z3219 94),(R Z7489 u88 88),(R u94 Z3219 94),(R u94 Z3219 94)⟩,Z4352⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4798 u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1130,Z5955,Z1130,Z1130⟩,⟨(R u113 Z2529 113),Z6889,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3498,Z7849,Z3498,Z3498⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z5034 u76 76) u124 124),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1400,Z6155,Z1400,Z1400⟩,⟨(R u113 Z2731 113),Z7034,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3739⟩,⟨⟨(R Z591 u44 44),(R Z5324 u86 86),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u100 Z1848 100),(R Z6387 u88 88),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2955 113),(R Z7203 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R (R Z4058 u76 76) u86 86)⟩,⟨⟨(R u79 Z792 79),(R Z5601 u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2109,Z6670,Z2109,Z2109⟩,⟨(R u127 Z3248 127),(R Z7528 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R Z4508 u124 124)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4857 u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1197,Z6006,Z1197,Z1197⟩,⟨(R u49 Z2546 49),Z6917,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3561⟩,⟨⟨Z353,(R (R Z5081 u86 86) u106 106),Z353,Z353⟩,⟨(R u94 Z1482 94),Z6199,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2775,Z7080,Z2775,Z2775⟩,Z3842⟩,⟨⟨Z689,(R (R Z5367 u86 86) u107 107),Z689,Z689⟩,⟨Z1913,Z6454,Z1913,Z1913⟩,⟨(R u63 Z3037 63),Z7282,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4148⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R Z5705 u124 124),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R Z2212 u44 44),Z6716,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3271 63),(R Z7566 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩,Z4632⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z4914 u76 76) u106 106),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1280,Z6050,Z1280,Z1280⟩,⟨Z2593,(R Z6956 u88 88),Z2593,Z2593⟩,Z3620⟩,⟨⟨(R u1 Z414 1),Z5130,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6242,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 Z2837 127),Z7112,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3875⟩,⟨⟨(R u94 Z717 94),(R (R Z5415 u86 86) u124 124),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u40 (R u38 Z1935 38) 40),Z6558,(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨(R u127 Z3152 127),Z7361,(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4271 u86 86)⟩,⟨⟨(R u84 Z1004 84),(R Z5820 u106 106),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u38 Z2353 38),Z6754,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3351,Z7651,Z3351,Z3351⟩,(R (R Z4688 u107 107) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4724 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1012 84),(R Z5835 u124 124),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z2358,(R Z6793 u88 88),Z2358,Z2358⟩,⟨Z3378,Z7685,Z3378,Z3378⟩⟩,⟨⟨Z194,(R (R Z4941 u76 76) u86 86),Z194,Z194⟩,⟨(R u94 (R u90 Z1320 90) 94),Z6067,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u113 Z2621 113),Z6972,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3641⟩,⟨⟨(R u65 Z440 65),(R Z5136 u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1606,Z6270,Z1606,Z1606⟩,⟨(R u127 Z2849 127),Z7129,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3881⟩,⟨⟨(R u15 Z730 15),Z5440,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u40 (R u38 Z1940 38) 40),Z6567,(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,⟨(R u127 Z3165 127),(R Z7399 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4296 u86 86)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4762 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1079,(R Z5872 u124 124),Z1079,Z1079⟩,⟨(R u49 Z2509 49),Z6845,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3460,Z7794,Z3460,Z3460⟩⟩,⟨⟨Z261,(R (R Z4995 u76 76) u106 106),Z261,Z261⟩,⟨Z1345,Z6118,Z1345,Z1345⟩,⟨(R u100 Z2679 100),Z7010,(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3704⟩,⟨⟨(R u15 Z531 15),Z5184,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1736 u36 36),Z6338,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2910 u88 88) u104 104),Z7171,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,(R Z4022 u106 106)⟩,⟨⟨(R u79 Z754 79),(R Z5489 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u40 Z2040 40),Z6619,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3224,(R Z7500 u88 88),Z3224,Z3224⟩,Z4368⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4811 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1176 u88 88),Z5966,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u113 Z2534 113),Z6898,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3519⟩,⟨⟨(R u15 Z317 15),(R (R Z5042 u76 76) u107 107),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u90 Z1421 90),Z6166,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u113 Z2743 113),Z7041,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3773⟩,⟨⟨(R u15 Z634 15),(R (R Z5345 u86 86) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z6398 u88 88),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2968,(R Z7214 u88 88),Z2968,Z2968⟩,(R Z4092 u76 76)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5640 u107 107),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2141,Z6695,Z2141,Z2141⟩,⟨(R u127 Z3254 127),(R Z7538 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩,(R Z4528 u106 106)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4883 u106 106) u107 107),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1208 u20 20),Z6023,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u49 Z2551 49),Z6934,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3589⟩,⟨⟨(R u40 Z372 40),(R Z5087 u86 86),(R u40 Z372 40),(R u40 Z372 40)⟩,⟨(R u94 (R u90 Z1532 90) 94),Z6218,(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z7086 u88 88),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3854⟩,⟨⟨(R Z696 u30 30),(R (R Z5390 u86 86) u106 106),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1923,Z6482,Z1923,Z1923⟩,⟨Z3086,Z7294,Z3086,Z3086⟩,Z4172⟩,⟨⟨(R Z939 u20 20),(R (R Z5732 u106 106) u107 107),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2318,Z6728,Z2318,Z2318⟩,⟨(R u127 (R u112 Z3298 112) 127),Z7611,(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩,Z4648⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4736 u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R u84 Z1019 84) u88 88),(R (R Z5842 u106 106) u107 107),(R (R u84 Z1019 84) u88 88),(R (R u84 Z1019 84) u88 88)⟩,⟨(R u38 Z2368 38),(R Z6803 u88 88),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3418,Z7742,Z3418,Z3418⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4949 u76 76) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u94 (R u90 Z1326 90) 94),Z6086,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u113 Z2633 113),Z6980,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3647⟩,⟨⟨(R u65 Z452 65),Z5145,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1630 u30 30),Z6290,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨Z2859,Z7135,Z2859,Z2859⟩,Z3895⟩,⟨⟨(R u15 Z734 15),Z5449,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u38 Z1944 38),Z6579,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z3198,(R Z7409 u88 88),Z3198,Z3198⟩,(R Z4310 u86 86)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4788 u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1086,Z5903,Z1086,Z1086⟩,⟨(R u49 Z2514 49),Z6870,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3467,Z7812,Z3467,Z3467⟩⟩,⟨⟨(R u38 Z267 38),(R (R Z5005 u76 76) u106 106),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1366,Z6134,Z1366,Z1366⟩,⟨(R u100 (R u84 Z2689 84) 100),Z7015,(R u100 (R u84 Z2689 84) 100),(R u100 (R u84 Z2689 84) 100)⟩,Z3718⟩,⟨⟨Z567,(R Z5314 u86 86),Z567,Z567⟩,⟨(R Z1787 u36 36),(R Z6354 u88 88),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2921 49),Z7190,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z4032⟩,⟨⟨(R u15 Z761 15),(R Z5498 u107 107),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2084,Z6627,Z2084,Z2084⟩,⟨(R u63 Z3235 63),(R Z7509 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩,Z4482⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4836 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1184,Z5978,Z1184,Z1184⟩,⟨(R u113 Z2538 113),(R Z6903 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3536⟩,⟨⟨(R u79 Z334 79),(R (R Z5054 u76 76) u124 124),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1447,(R Z6178 u88 88),Z1447,Z1447⟩,⟨Z2753,Z7051,Z2753,Z2753⟩,Z3799⟩,⟨⟨(R u79 Z648 79),(R Z5351 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1871,Z6418,Z1871,Z1871⟩,⟨(R Z2990 u26 26),Z7251,(R Z2990 u26 26),(R Z2990 u26 26)⟩,(R (R Z4116 u76 76) u124 124)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5658,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2145,Z6703,Z2145,Z2145⟩,⟨(R u127 Z3261 127),(R Z7553 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩,Z4542⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4892 u107 107) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1259 u26 26),Z6031,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u113 Z2571 113),Z6944,(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3613⟩,⟨⟨(R Z400 u88 88),(R Z5095 u106 106),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u94 (R u90 Z1539 90) 94),Z6226,(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨Z2806,(R Z7092 u88 88),Z2806,Z2806⟩,Z3861⟩,⟨⟨(R u94 Z709 94),(R (R Z5398 u86 86) u106 106),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u40 (R u38 Z1928 38) 40),Z6535,(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨(R Z3096 u44 44),(R Z7311 u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩,(R Z4184 u124 124)⟩,⟨⟨(R u84 Z950 84),(R Z5738 u107 107),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2330,Z6738,Z2330,Z2330⟩,⟨Z3318,Z7632,Z3318,Z3318⟩,(R Z4661 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4744 u76 76) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1025,(R (R Z5850 u106 106) u124 124),Z1025,Z1025⟩,⟨(R u112 Z2390 112),Z6817,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3434,Z7747,Z3434,Z3434⟩⟩,⟨⟨(R u65 Z227 65),(R Z4955 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u94 (R u90 Z1331 90) 94),Z6095,(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨Z2647,Z6995,Z2647,Z2647⟩,Z3689⟩,⟨⟨(R Z480 u26 26),(R (R Z5172 u106 106) u107 107),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6302,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2872,Z7148,Z2872,Z2872⟩,(R Z3986 u86 86)⟩,⟨⟨(R u79 Z742 79),(R Z5457 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2016,Z6591,Z2016,Z2016⟩,⟨(R Z3203 u30 30),Z7424,(R Z3203 u30 30),(R Z3203 u30 30)⟩,Z4328⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4794 u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1095,Z5943,Z1095,Z1095⟩,⟨(R u113 Z2526 113),Z6881,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3493,Z7838,Z3493,Z3493⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z5029 u76 76) u106 106),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1390,Z6146,Z1390,Z1390⟩,⟨(R u49 Z2707 49),Z7031,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3733⟩,⟨⟨(R Z588 u44 44),(R (R Z5320 u86 86) u106 106),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u100 Z1798 100),(R Z6370 u88 88),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2946 113),Z7200,(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R Z4044 u124 124)⟩,⟨⟨(R u79 Z786 79),(R Z5508 u124 124),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2105,Z6663,Z2105,Z2105⟩,⟨(R u63 Z3242 63),(R Z7523 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩,Z4496⟩⟩,⟨⟨⟨Z88,(R Z4853 u107 107),Z88,Z88⟩,⟨Z1191,Z5994,Z1191,Z1191⟩,⟨(R u49 Z2543 49),Z6914,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3555⟩,⟨⟨(R u79 Z343 79),(R Z5076 u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1471 u30 30),Z6194,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2768,Z7067,Z2768,Z2768⟩,Z3829⟩,⟨⟨(R u79 Z659 79),(R (R Z5361 u86 86) u124 124),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1897,Z6442,Z1897,Z1897⟩,⟨Z3018,Z7268,Z3018,Z3018⟩,Z4130⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R Z5690 u106 106),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z2155,Z6711,Z2155,Z2155⟩,⟨(R u63 Z3266 63),(R Z7563 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩,(R Z4624 u106 106)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4905 u76 76) u86 86),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u90 Z1265 90),Z6042,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u113 Z2575 113),(R Z6950 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3617⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z5101,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6234,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 Z2824 63),Z7106,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3868⟩,⟨⟨(R u94 Z714 94),(R (R Z5405 u86 86) u107 107),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u38 Z1932 38),Z6547,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u63 Z3127 63),Z7341,(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4266 u86 86)⟩,⟨⟨(R u84 Z998 84),(R Z5750 u124 124),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z2345 u111 111),Z6749,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3324,Z7648,Z3324,Z3324⟩,(R Z4672 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4752 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1072 u86 86),(R Z5856 u107 107),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6827,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3454,Z7765,Z3454,Z3454⟩⟩,⟨⟨(R u65 Z238 65),(R Z4983 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u90 Z1338 90),Z6103,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R (R Z2670 u20 20) u36 36),Z7000,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3696⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z5178 u107 107),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6314,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2886,Z7161,Z2886,Z2886⟩,Z4004⟩,⟨⟨(R u79 Z747 79),(R Z5462 u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z2028 u104 104) u111 111),Z6599,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨Z3220,(R Z7491 u88 88),Z3220,Z3220⟩,Z4358⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4802,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1153,Z5958,Z1153,Z1153⟩,⟨(R u113 Z2530 113),Z6891,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3500,Z7851,Z3500,Z3500⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R (R Z5036 u76 76) u106 106) u107 107),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1401,Z6158,Z1401,Z1401⟩,⟨(R u113 Z2732 113),Z7035,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3756⟩,⟨⟨Z618,(R (R Z5325 u86 86) u124 124),Z618,Z618⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z6390 u88 88),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u113 Z2958 113),(R Z7205 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R (R Z4060 u76 76) u86 86)⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R Z5602 u107 107),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R (R Z2130 u106 106) u107 107),Z6671,(R (R Z2130 u106 106) u107 107),(R (R Z2130 u106 106) u107 107)⟩,⟨(R u127 Z3249 127),(R Z7529 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩,Z4512⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4858,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1198,Z6014,Z1198,Z1198⟩,⟨(R u49 Z2547 49),Z6929,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3572⟩,⟨⟨(R u40 Z360 40),(R (R Z5082 u86 86) u107 107),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1499,Z6202,Z1499,Z1499⟩,⟨Z2781,Z7081,Z2781,Z2781⟩,Z3843⟩,⟨⟨(R Z692 u30 30),(R Z5368 u86 86),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R Z1918 u102 102),Z6458,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z3057 127),Z7288,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4158⟩,⟨⟨(R Z889 u26 26),(R Z5725 u106 106),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R Z2214 u44 44),(R Z6717 u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3273 63),Z7577,(R u63 Z3273 63),(R u63 Z3273 63)⟩,Z4638⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R (R Z4915 u76 76) u107 107),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1287,Z6054,Z1287,Z1287⟩,⟨Z2594,(R Z6957 u88 88),Z2594,Z2594⟩,Z3632⟩,⟨⟨(R u1 Z415 1),(R Z5131 u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6246,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 Z2840 127),Z7114,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3876⟩,⟨⟨Z719,(R Z5416 u86 86),Z719,Z719⟩,⟨(R u40 (R u38 Z1936 38) 40),Z6559,(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,⟨(R u127 Z3153 127),Z7387,(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4272 u86 86)⟩,⟨⟨(R u84 Z1005 84),(R Z5823 u107 107),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2354,Z6762,Z2354,Z2354⟩,⟨Z3352,Z7665,Z3352,Z3352⟩,(R Z4692 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4728,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1016 84),(R (R Z5838 u106 106) u107 107),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u38 Z2365 38),(R Z6794 u88 88),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3397,Z7687,Z3397,Z3397⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4944 u76 76) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u94 (R u90 Z1321 90) 94),Z6070,(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u113 Z2622 113),Z6974,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3642⟩,⟨⟨(R u65 Z441 65),Z5140,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1627 u30 30),Z6278,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u127 Z2850 127),Z7131,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3882⟩,⟨⟨(R u15 Z731 15),(R Z5441 u124 124),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 Z1941 38),Z6570,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u127 Z3166 127),(R Z7401 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4302 u86 86)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4784 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1080,Z5879,Z1080,Z1080⟩,⟨(R u49 Z2510 49),Z6846,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3462,Z7804,Z3462,Z3462⟩⟩,⟨⟨(R u38 Z262 38),(R Z4997 u76 76),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1349,Z6122,Z1349,Z1349⟩,⟨(R u100 (R u84 Z2683 84) 100),Z7012,(R u100 (R u84 Z2683 84) 100),(R u100 (R u84 Z2683 84) 100)⟩,Z3706⟩,⟨⟨(R u79 Z550 79),(R Z5185 u124 124),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1763 u102 102) u106 106),Z6342,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R (R Z2911 u88 88) u104 104),Z7172,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩,(R Z4024 u106 106)⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z5491 u106 106),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u40 (R u38 Z2046 38) 40),Z6622,(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨(R u63 Z3232 63),(R Z7502 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩,Z4426⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4812,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1177 u88 88),Z5970,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u113 Z2535 113),Z6899,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3527⟩,⟨⟨(R u15 Z320 15),(R (R Z5044 u76 76) u107 107),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 (R u84 Z1422 84) 90),Z6167,(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨(R u113 Z2744 113),Z7043,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3774⟩,⟨⟨(R u79 Z645 79),(R (R Z5346 u86 86) u107 107),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u100 Z1860 100),Z6410,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2977,Z7226,Z2977,Z2977⟩,(R (R Z4098 u76 76) u107 107)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5642 u107 107),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2142,Z6698,Z2142,Z2142⟩,⟨(R u127 Z3256 127),(R Z7542 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩,(R Z4530 u107 107)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4886 u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1235,Z6026,Z1235,Z1235⟩,⟨(R u113 Z2568 113),Z6938,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3591⟩,⟨⟨Z374,Z5090,Z374,Z374⟩,⟨(R u94 (R u90 Z1533 90) 94),Z6219,(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z7087 u88 88),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3858⟩,⟨⟨(R Z697 u30 30),(R Z5394 u86 86),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u40 (R u38 Z1925 38) 40),Z6486,(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨(R Z3092 u44 44),Z7295,(R Z3092 u44 44),(R Z3092 u44 44)⟩,Z4178⟩,⟨⟨(R Z940 u20 20),(R Z5733 u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2319,Z6729,Z2319,Z2319⟩,⟨(R u127 Z3299 127),Z7622,(R u127 Z3299 127),(R u127 Z3299 127)⟩,(R (R Z4650 u106 106) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4738 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1020 84),(R Z5844 u106 106),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u112 Z2377 112),(R Z6804 u88 88),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3420,Z7744,Z3420,Z3420⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4950 u76 76) u86 86) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u94 (R u90 Z1327 90) 94),Z6087,(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨(R u113 Z2634 113),Z6981,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3649⟩,⟨⟨Z455,(R Z5166 u107 107),Z455,Z455⟩,⟨Z1631,(R Z6294 u88 88),Z1631,Z1631⟩,⟨Z2860,Z7136,Z2860,Z2860⟩,(R Z3974 u76 76)⟩,⟨⟨(R u15 Z735 15),(R Z5452 u124 124),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1977,Z6586,Z1977,Z1977⟩,⟨(R Z3199 u30 30),(R Z7410 u88 88),(R Z3199 u30 30),(R Z3199 u30 30)⟩,(R Z4312 u86 86)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4791 u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1088,Z5907,Z1088,Z1088⟩,⟨(R u49 Z2515 49),Z6873,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3488,Z7813,Z3488,Z3488⟩⟩,⟨⟨Z268,(R (R Z5006 u76 76) u107 107),Z268,Z268⟩,⟨Z1381,Z6135,Z1381,Z1381⟩,⟨(R u100 (R u84 Z2692 84) 100),Z7023,(R u100 (R u84 Z2692 84) 100),(R u100 (R u84 Z2692 84) 100)⟩,Z3719⟩,⟨⟨Z576,(R Z5315 u86 86),Z576,Z576⟩,⟨(R Z1788 u36 36),(R Z6362 u88 88),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2932 49),Z7194,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z4038⟩,⟨⟨(R u15 Z763 15),(R Z5501 u124 124),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2086,Z6658,Z2086,Z2086⟩,⟨(R u63 Z3237 63),(R Z7510 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩,Z4484⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4838,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1185,Z5982,Z1185,Z1185⟩,⟨(R u113 Z2540 113),Z6905,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3542⟩,⟨⟨(R u79 Z335 79),(R Z5055 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1464,(R Z6179 u88 88),Z1464,Z1464⟩,⟨(R u38 Z2756 38),Z7052,(R u38 Z2756 38),(R u38 Z2756 38)⟩,Z3800⟩,⟨⟨(R u79 Z656 79),(R Z5352 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u38 Z1873 38),Z6426,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u90 Z2998 90),Z7255,(R u90 Z2998 90),(R u90 Z2998 90)⟩,(R Z4120 u76 76)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5660,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2146,Z6706,Z2146,Z2146⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7555 u88 88),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩,Z4544⟩⟩,⟨⟨⟨Z141,(R Z4893 u107 107),Z141,Z141⟩,⟨(R Z1260 u26 26),Z6034,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u113 Z2572 113),Z6945,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3614⟩,⟨⟨(R Z401 u104 104),Z5097,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u94 (R u90 Z1545 90) 94),Z6227,(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u63 Z2814 63),(R Z7093 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3863⟩,⟨⟨(R u94 Z711 94),(R (R Z5400 u86 86) u106 106),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u38 Z1929 38),Z6538,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R Z3097 u44 44),(R Z7318 u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩,Z4188⟩,⟨⟨(R u84 Z951 84),(R Z5740 u107 107),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z2342 u111 111),Z6742,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3319,Z7643,Z3319,Z3319⟩,(R Z4663 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4745 u76 76) u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1046,(R Z5851 u106 106),Z1046,Z1046⟩,⟨(R (R Z2399 u102 102) u106 106),Z6819,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3437,Z7755,Z3437,Z3437⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4959 u76 76) u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u94 (R u90 Z1332 90) 94),Z6098,(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,⟨Z2652,Z6997,Z2652,Z2652⟩,Z3690⟩,⟨⟨(R Z483 u26 26),(R Z5173 u106 106),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6303,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u40 Z2875 40),Z7150,(R u40 Z2875 40),(R u40 Z2875 40)⟩,(R Z3988 u86 86)⟩,⟨⟨(R u79 Z743 79),(R Z5458 u107 107),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z2024 u104 104) u111 111),Z6594,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u94 Z3212 94),Z7432,(R u94 Z3212 94),(R u94 Z3212 94)⟩,(R Z4342 u106 106)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4796 u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1100 u30 30),Z5947,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u113 Z2527 113),Z6884,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3495,Z7839,Z3495,Z3495⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z5030 u76 76) u107 107),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1392,Z6147,Z1392,Z1392⟩,⟨(R u49 Z2719 49),Z7032,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3735⟩,⟨⟨(R Z589 u44 44),(R (R Z5321 u86 86) u107 107),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1817 u107 107),(R Z6378 u88 88),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u113 Z2947 113),Z7201,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z4046⟩,⟨⟨(R u79 Z787 79),Z5587,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2107,Z6666,Z2107,Z2107⟩,⟨(R u63 Z3244 63),(R Z7525 u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩,Z4504⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4854,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1192,Z5995,Z1192,Z1192⟩,⟨(R u49 Z2544 49),Z6915,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3559⟩,⟨⟨(R u79 Z344 79),(R Z5077 u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u94 Z1478 94),Z6195,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u38 Z2769 38),Z7070,(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3830⟩,⟨⟨(R u79 Z660 79),(R Z5365 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1911,Z6443,Z1911,Z1911⟩,⟨(R u63 Z3024 63),Z7270,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4142⟩,⟨⟨(R (R Z886 u20 20) u26 26),Z5699,(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨Z2156,Z6713,Z2156,Z2156⟩,⟨(R u63 Z3268 63),(R Z7564 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩,(R Z4628 u107 107)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4906 u76 76),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u90 Z1267 90),Z6043,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u113 Z2576 113),(R Z6951 u88 88),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3618⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z5121 u107 107),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6235,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 Z2826 63),Z7108,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3873⟩,⟨⟨Z715,(R Z5409 u86 86),Z715,Z715⟩,⟨(R u38 Z1933 38),Z6554,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u63 Z3128 63),Z7356,(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4268 u86 86)⟩,⟨⟨(R u84 Z999 84),Z5751,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z2347 u111 111),(R Z6750 u88 88),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3325,Z7649,Z3325,Z3325⟩,(R Z4676 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4753,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1074 u86 86),(R (R Z5860 u107 107) u124 124),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u112 (R u108 Z2492 108) 112),Z6828,(R u112 (R u108 Z2492 108) 112),(R u112 (R u108 Z2492 108) 112)⟩,⟨Z3455,Z7766,Z3455,Z3455⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4984 u76 76) u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1341,Z6106,Z1341,Z1341⟩,⟨(R (R Z2671 u20 20) u36 36),Z7005,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3697⟩,⟨⟨Z512,(R Z5180 u107 107),Z512,Z512⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6318,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2906 u104 104),Z7162,(R Z2906 u104 104),(R Z2906 u104 104)⟩,Z4006⟩,⟨⟨(R u79 Z748 79),Z5463,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2029 u111 111),Z6607,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u94 Z3221 94),(R Z7492 u88 88),(R u94 Z3221 94),(R u94 Z3221 94)⟩,(R Z4362 u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4806 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1154,Z5959,Z1154,Z1154⟩,⟨(R u113 Z2531 113),Z6893,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3503,Z7852,Z3503,Z3503⟩⟩,⟨⟨Z300,(R (R Z5039 u76 76) u106 106),Z300,Z300⟩,⟨Z1404,Z6159,Z1404,Z1404⟩,⟨(R u113 Z2733 113),Z7036,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3763⟩,⟨⟨(R u15 Z621 15),(R Z5326 u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z6391 u88 88),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2961,(R Z7211 u88 88),Z2961,Z2961⟩,(R Z4062 u76 76)⟩,⟨⟨(R u112 (R u79 Z794 79) 112),Z5605,(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6690,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u127 Z3250 127),(R Z7530 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩,Z4522⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4876 u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1202,Z6018,Z1202,Z1202⟩,⟨(R u49 Z2548 49),Z6930,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3575⟩,⟨⟨Z365,(R Z5083 u86 86),Z365,Z365⟩,⟨(R u94 (R u90 Z1527 90) 94),Z6203,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨Z2790,(R Z7082 u88 88),Z2790,Z2790⟩,Z3847⟩,⟨⟨Z693,(R Z5370 u86 86),Z693,Z693⟩,⟨(R Z1919 u102 102),Z6462,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z3062 127),Z7289,(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4160⟩,⟨⟨(R u90 (R u84 Z904 84) 90),(R Z5726 u107 107),(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨Z2295,Z6719,Z2295,Z2295⟩,⟨(R u127 Z3292 127),Z7595,(R u127 Z3292 127),(R u127 Z3292 127)⟩,Z4640⟩⟩,⟨⟨⟨(R u100 (R u84 Z177 84) 100),(R (R Z4937 u76 76) u86 86),(R u100 (R u84 Z177 84) 100),(R u100 (R u84 Z177 84) 100)⟩,⟨(R u94 (R u90 Z1315 90) 94),Z6062,(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u49 Z2597 49),Z6961,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3633⟩,⟨⟨(R u1 Z426 1),(R Z5132 u107 107),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6254,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 Z2841 127),Z7115,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3878⟩,⟨⟨(R u15 Z726 15),(R (R Z5417 u86 86) u124 124),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u40 (R u38 Z1937 38) 40),Z6562,(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨(R u127 Z3162 127),Z7393,(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4282 u86 86)⟩,⟨⟨(R u84 Z1006 84),(R Z5825 u107 107),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2355,Z6767,Z2355,Z2355⟩,⟨Z3355,Z7677,Z3355,Z3355⟩,Z4700⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4732 u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R u84 Z1017 84) u88 88),(R (R Z5840 u106 106) u107 107),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨(R u38 Z2366 38),(R Z6796 u88 88),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3413,Z7739,Z3413,Z3413⟩⟩,⟨⟨(R u1 Z201 1),(R (R (R Z4945 u76 76) u86 86) u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u90 Z1323 90),Z6071,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u113 Z2624 113),Z6978,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3644⟩,⟨⟨(R u65 Z447 65),(R Z5142 u107 107),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1628 u30 30),Z6282,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u127 Z2852 127),Z7133,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3883⟩,⟨⟨(R u15 Z732 15),Z5443,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u38 Z1942 38),Z6571,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z3177,(R Z7407 u88 88),Z3177,Z3177⟩,(R (R Z4306 u86 86) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4786 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1082,Z5887,Z1082,Z1082⟩,⟨(R u49 Z2511 49),Z6847,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3463,Z7806,Z3463,Z3463⟩⟩,⟨⟨(R u38 Z263 38),(R (R Z5000 u76 76) u124 124),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1355,Z6130,Z1355,Z1355⟩,⟨(R u100 Z2685 100),Z7013,(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3708⟩,⟨⟨(R u79 Z555 79),Z5186,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1765,Z6346,Z1765,Z1765⟩,⟨Z2912,Z7173,Z2912,Z2912⟩,(R Z4026 u107 107)⟩,⟨⟨(R u15 Z759 15),(R (R Z5492 u106 106) u124 124),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R u40 (R Z2055 u36 36) 40) u48 48),Z6623,(R (R u40 (R Z2055 u36 36) 40) u48 48),(R (R u40 (R Z2055 u36 36) 40) u48 48)⟩,⟨(R u63 Z3233 63),(R Z7503 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩,Z4470⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4827,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1179 u88 88),(R Z5974 u88 88),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u113 Z2536 113),Z6900,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3528⟩,⟨⟨(R u79 Z328 79),(R (R (R Z5045 u76 76) u107 107) u124 124),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u84 Z1425 84),Z6170,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u113 Z2745 113),Z7047,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3793⟩,⟨⟨(R u79 Z646 79),(R Z5349 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z6411,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R Z2987 u26 26),Z7228,(R Z2987 u26 26),(R Z2987 u26 26)⟩,(R (R Z4100 u76 76) u107 107)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5650 u124 124),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2143,Z6699,Z2143,Z2143⟩,⟨(R u127 Z3257 127),(R Z7543 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩,(R Z4532 u107 107)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4889 u107 107),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1247,Z6027,Z1247,Z1247⟩,⟨(R u113 Z2569 113),Z6942,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3594⟩,⟨⟨Z380,Z5091,Z380,Z380⟩,⟨(R u94 Z1536 94),Z6222,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z7089 u88 88),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3859⟩,⟨⟨(R u94 Z703 94),(R (R Z5395 u86 86) u124 124),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u40 (R u38 Z1926 38) 40),Z6490,(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,⟨(R Z3094 u44 44),Z7305,(R Z3094 u44 44),(R Z3094 u44 44)⟩,Z4180⟩,⟨⟨(R Z941 u20 20),(R Z5735 u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2326,Z6731,Z2326,Z2326⟩,⟨(R u127 (R u112 Z3300 112) 127),Z7629,(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩,(R (R Z4652 u106 106) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4740 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u84 Z1021 84) u88 88),(R (R Z5845 u106 106) u124 124),(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨(R u112 Z2378 112),(R Z6805 u88 88),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3432,Z7745,Z3432,Z3432⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4951 u76 76) u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1328 90),Z6090,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u113 Z2635 113),Z6992,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3651⟩,⟨⟨Z459,Z5167,Z459,Z459⟩,⟨(R Z1657 u88 88),Z6298,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2870,Z7144,Z2870,Z2870⟩,Z3978⟩,⟨⟨(R u15 Z737 15),Z5453,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u40 Z1978 40),Z6587,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R Z3200 u30 30),Z7411,(R Z3200 u30 30),(R Z3200 u30 30)⟩,Z4324⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4792 u86 86) u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1089,Z5915,Z1089,Z1089⟩,⟨(R u49 Z2524 49),Z6879,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3489,Z7814,Z3489,Z3489⟩⟩,⟨⟨Z284,(R Z5007 u76 76),Z284,Z284⟩,⟨Z1388,Z6138,Z1388,Z1388⟩,⟨Z2700,Z7024,Z2700,Z2700⟩,Z3722⟩,⟨⟨Z577,(R Z5316 u86 86),Z577,Z577⟩,⟨(R Z1789 u36 36),(R Z6363 u88 88),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2940 113),Z7198,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z4040⟩,⟨⟨(R u15 Z764 15),(R Z5506 u124 124),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2096,Z6659,Z2096,Z2096⟩,⟨(R u63 Z3238 63),(R Z7511 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩,(R Z4488 u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4851,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1186,Z5990,Z1186,Z1186⟩,⟨Z2541,Z6907,Z2541,Z2541⟩,Z3547⟩,⟨⟨(R u79 Z340 79),(R Z5073 u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1465,Z6182,Z1465,Z1465⟩,⟨(R u38 Z2761 38),Z7058,(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3813⟩,⟨⟨(R u79 Z657 79),(R (R Z5356 u86 86) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u38 Z1874 38),Z6434,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u90 Z3009 90),Z7256,(R u90 Z3009 90),(R u90 Z3009 90)⟩,(R Z4126 u86 86)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5661 u124 124),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2153,Z6707,Z2153,Z2153⟩,⟨Z3264,(R Z7556 u88 88),Z3264,Z3264⟩,(R Z4548 u124 124)⟩⟩,⟨⟨⟨Z146,(R Z4901 u124 124),Z146,Z146⟩,⟨(R u90 Z1262 90),Z6035,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u113 Z2573 113),(R Z6947 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3615⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z5099,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z6230,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u63 Z2815 63),(R Z7094 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3864⟩,⟨⟨Z712,(R (R (R Z5401 u86 86) u106 106) u124 124),Z712,Z712⟩,⟨(R u38 Z1930 38),Z6539,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u63 Z3125 63),Z7331,(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R Z4254 u86 86)⟩,⟨⟨(R u84 Z952 84),(R Z5742 u107 107),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z2343 u111 111),Z6744,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3320,Z7644,Z3320,Z3320⟩,(R Z4664 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4748 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1070 u86 86),(R Z5854 u107 107),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6820,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3451,Z7758,Z3451,Z3451⟩⟩,⟨⟨(R u65 Z233 65),(R Z4963 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u94 (R u90 Z1333 90) 94),Z6099,(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R Z2668 u36 36),Z6998,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3691⟩,⟨⟨(R Z484 u26 26),(R Z5175 u106 106),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6310,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u40 Z2878 40),Z7151,(R u40 Z2878 40),(R u40 Z2878 40)⟩,Z3998⟩,⟨⟨(R u79 Z744 79),Z5459,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z2025 u104 104) u111 111),Z6595,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u94 Z3218 94),Z7486,(R u94 Z3218 94),(R u94 Z3218 94)⟩,(R Z4344 u106 106)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4797 u86 86) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1129,Z5954,Z1129,Z1129⟩,⟨(R u113 Z2528 113),Z6886,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3496,Z7842,Z3496,Z3496⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z5033 u76 76),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1394,Z6154,Z1394,Z1394⟩,⟨(R u113 Z2727 113),Z7033,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3737⟩,⟨⟨(R Z590 u44 44),(R Z5322 u86 86),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z6386 u88 88),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u113 Z2952 113),(R Z7202 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4048⟩,⟨⟨(R u112 (R u79 Z788 79) 112),Z5600,(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z2108,Z6667,Z2108,Z2108⟩,⟨(R u63 Z3247 63),(R Z7527 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R Z4506 u124 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4856,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1196,Z5998,Z1196,Z1196⟩,⟨(R u49 Z2545 49),Z6916,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3560⟩,⟨⟨(R u79 Z346 79),(R Z5080 u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u94 Z1481 94),Z6198,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u38 Z2773 38),Z7078,(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3832⟩,⟨⟨Z671,(R (R Z5366 u86 86) u106 106),Z671,Z671⟩,⟨Z1912,Z6446,Z1912,Z1912⟩,⟨(R u63 Z3025 63),Z7279,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4146⟩,⟨⟨(R Z887 u20 20),(R Z5700 u124 124),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z2159 u44 44),Z6714,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 Z3269 63),(R Z7565 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩,Z4630⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4909 u76 76),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u90 Z1268 90),(R Z6046 u88 88),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u113 Z2577 113),(R Z6955 u88 88),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3619⟩,⟨⟨Z406,Z5127,Z406,Z406⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6238 u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 Z2834 127),Z7109,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3874⟩,⟨⟨(R u94 Z716 94),(R (R Z5410 u86 86) u124 124),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u38 Z1934 38),Z6555,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u63 Z3140 63),Z7360,(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4270 u86 86)⟩,⟨⟨(R u84 Z1000 84),(R (R Z5817 u106 106) u107 107),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z2348,Z6752,Z2348,Z2348⟩,⟨Z3328,Z7650,Z3328,Z3328⟩,(R Z4684 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4757,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1075,(R Z5861 u107 107),Z1075,Z1075⟩,⟨(R u112 (R u108 Z2493 108) 112),Z6840,(R u112 (R u108 Z2493 108) 112),(R u112 (R u108 Z2493 108) 112)⟩,⟨Z3456,Z7768,Z3456,Z3456⟩⟩,⟨⟨Z244,(R Z4988 u76 76),Z244,Z244⟩,⟨Z1343,Z6110,Z1343,Z1343⟩,⟨(R (R Z2672 u20 20) u36 36),Z7006,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,Z3699⟩,⟨⟨(R u15 Z518 15),(R (R Z5181 u107 107) u124 124),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6334,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2908 u88 88) u104 104),Z7168,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,Z4008⟩,⟨⟨(R u79 Z749 79),(R Z5486 u124 124),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u40 (R u38 Z2033 38) 40),Z6615,(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨(R u94 Z3222 94),(R Z7498 u88 88),(R u94 Z3222 94),(R u94 Z3222 94)⟩,(R Z4364 u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4807 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1167,Z5962,Z1167,Z1167⟩,⟨(R u113 Z2532 113),Z6895,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3505⟩,⟨⟨(R u15 Z308 15),(R (R (R Z5040 u76 76) u106 106) u124 124),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1413,Z6162,Z1413,Z1413⟩,⟨(R u113 Z2738 113),Z7038,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3765⟩,⟨⟨(R u15 Z622 15),(R Z5340 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u100 Z1854 100),(R Z6394 u88 88),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2965,(R Z7212 u88 88),Z2965,Z2965⟩,(R Z4074 u76 76)⟩,⟨⟨Z811,(R Z5630 u124 124),Z811,Z811⟩,⟨(R (R Z2133 u106 106) u107 107),Z6691,(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,⟨(R u127 Z3252 127),(R Z7536 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩,Z4524⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4877 u107 107),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1203 u20 20),Z6019,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u49 Z2549 49),(R Z6932 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3578⟩,⟨⟨(R u40 Z366 40),(R Z5085 u86 86),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u94 Z1529 94),Z6210,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R Z2800 u102 102),(R Z7083 u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3848⟩,⟨⟨(R Z694 u30 30),(R (R Z5371 u86 86) u124 124),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R Z1920 u102 102),Z6470,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z3068 u107 107) u124 124),Z7290,(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩,(R Z4164 u106 106)⟩,⟨⟨(R u90 (R u84 Z905 84) 90),Z5729,(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,⟨Z2300,Z6721,Z2300,Z2300⟩,⟨(R u127 (R u112 Z3293 112) 127),Z7596,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩,(R Z4644 u124 124)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R (R Z4939 u76 76) u86 86),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u90 Z1317 90),Z6063,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u49 Z2598 49),Z6968,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3637⟩,⟨⟨(R u65 Z434 65),Z5133,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6258,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 Z2846 127),Z7116,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3879⟩,⟨⟨(R u15 Z727 15),Z5432,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u40 (R u38 Z1938 38) 40),Z6563,(R u40 (R u38 Z1938 38) 40),(R u40 (R u38 Z1938 38) 40)⟩,⟨(R u127 Z3163 127),Z7395,(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R (R Z4286 u86 86) u106 106)⟩,⟨⟨(R u84 Z1010 84),(R (R Z5826 u107 107) u124 124),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u38 Z2356 38),(R Z6779 u88 88),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3357,Z7683,Z3357,Z3357⟩,(R Z4704 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24028 ok24028)
