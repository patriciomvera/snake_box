import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1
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
private def s31912 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 734172511369134104) (lf 1044950569250865208) (lf 57349)) (node (lf 1581217) (lf 83570400542744) (lf 1581217) (lf 1581217)) (node (lf 1761367) (lf 115455096930340) (lf 1761367) (lf 1761367)) (node (lf 139105067245805) (lf 8560280119092047478796) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 9740205143286557491204) (lf 107214598209590) (lf 8117513257211776352326) (lf 9740205143286557491204)) (node (lf 8781505959233624260750) (lf 837765193840148526) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 2105505) (lf 1062964968028889170) (lf 2105505) (lf 2105505)) (node (lf 3260681) (lf 972892978165727252) (lf 3260681) (lf 3260681))) (node (node (lf 10182981046451145187346) (lf 119859854573658) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 4362575931) (lf 9150566947541339553850) (lf 4362575931) (lf 4362575931)) (node (lf 13282196222757368004680) (lf 7231925392399170682888) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3522875) (lf 945863679390810148) (lf 3522875) (lf 3522875))) (node (node (lf 33537051025421) (lf 117653516173328) (lf 33537051025421) (lf 33537051025421)) (node (lf 126458200121538) (lf 860264503768612872) (lf 126458200121538) (lf 126458200121538)) (node (lf 16712114405) (lf 846753699786424332) (lf 16712114405) (lf 16712114405)) (node (lf 3285391) (lf 7305757423382114566186) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335431) (lf 89620399128600) (lf 8117450201319434911804) (lf 1335431)) (node (lf 15503581351) (lf 783712102706954268) (lf 15503581351) (lf 15503581351)) (node (lf 1108003719927611542) (lf 990896932522786854) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9445872513900345000124) (lf 1062930883167944724) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 11476885643) (lf 1135014320964337722) (lf 9003074068540780544074) (lf 11476885643)) (node (lf 16443138197) (lf 95665028497454) (lf 16443138197) (lf 16443138197)) (node (lf 1892547) (lf 5460866824533992112136) (lf 1892547) (lf 1892547)) (node (lf 3490073) (lf 91263223513124) (lf 3490073) (lf 3490073))) (node (node (lf 5838921751) (lf 83570400100368) (lf 5838921751) (lf 5838921751)) (node (lf 12953559197) (lf 963875879145603136) (lf 12953559197) (lf 12953559197)) (node (lf 1941613) (lf 8560136001704948105224) (lf 1941613) (lf 1941613)) (node (lf 3211591) (lf 1062964968028782628) (lf 3211591) (lf 3211591))) (node (node (lf 121508719730843) (lf 1135043453861691408) (lf 121508719730843) (lf 121508719730843)) (node (lf 99740291233317385788735498) (lf 1044909887320743944) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577650871) (lf 6936741460621285212172) (lf 16577650871) (lf 16577650871)) (node (lf 3449251) (lf 1044953872215113770) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483200005) (lf 89620667334684) (lf 1062968271932588092) (lf 2483200005)) (node (lf 837765199679471754) (lf 9150422815860589019164) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1126020867820241098) (lf 14497079352) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 2105535) (lf 8117369114535909539860) (lf 2105535) (lf 2105535))) (node (node (lf 5301739535) (lf 10939383880) (lf 9003056064037875679324) (lf 5301739535)) (node (lf 855784546461073558) (lf 9298023804341949300790) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 7852564549) (lf 7748299118475156291592) (lf 7852564549) (lf 7852564549)) (node (lf 3260709) (lf 1098971775351734308) (lf 3260709) (lf 3260709))) (node (node (lf 10330320810210796666888) (lf 1116988373152940048) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 96718788228421268288241696) (lf 119852807913544) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1657386792662171752) (lf 9002902895471056437256) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3440975) (lf 118758396330022) (lf 3440975) (lf 3440975))) (node (node (lf 270363) (lf 9297942723055982067736) (lf 270363) (lf 270363)) (node (lf 15906611397) (lf 945832893937762316) (lf 15906611397) (lf 15906611397)) (node (lf 136905641238745) (lf 882782497342423052) (lf 136905641238745) (lf 136905641238745)) (node (lf 3473791) (lf 9002902918560800620594) (lf 3473791) (lf 3473791)))) (node (node (node (lf 11208302727) (lf 95668451000366) (lf 8117513256112264724548) (lf 11208302727)) (node (lf 1351139265865924620) (lf 981870486714171420) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 16980353243) (lf 1098986069003329604) (lf 16980353243) (lf 16980353243)) (node (lf 2105597) (lf 8707709960891962720276) (lf 2105597) (lf 2105597))) (node (node (lf 5570453523) (lf 13087146062) (lf 5570453523) (lf 5570453523)) (node (lf 94905178124558541550600218) (lf 864793388674187322) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16040927463) (lf 1062924286098178056) (lf 16040927463) (lf 16040927463)) (node (lf 3457327) (lf 115454224302116) (lf 3457327) (lf 3457327))) (node (node (lf 3959660571) (lf 1135009369000722448) (lf 3959660571) (lf 3959660571)) (node (lf 46734143692805) (lf 138546787287118) (lf 46734143692805) (lf 46734143692805)) (node (lf 16309182643) (lf 9003074032256896827400) (lf 16309182643) (lf 16309182643)) (node (lf 3490139) (lf 1062968270456193062) (lf 3490139) (lf 3490139))) (node (node (lf 1269903) (lf 864774696573861912) (lf 1269903) (lf 1269903)) (node (lf 981902380672499858) (lf 990873288258060308) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846315707) (lf 7748515293456293724172) (lf 16846315707) (lf 16846315707)) (node (lf 10939334672) (lf 945863679390810168) (lf 10939334672) (lf 10939334672))))) (node (node (node (node (lf 90119) (lf 878301993096364056) (lf 127557845188664) (lf 90119)) (node (lf 417827) (lf 83570400591896) (lf 417827) (lf 417827)) (node (lf 119311441748167) (lf 127550328922148) (lf 119311441748167) (lf 119311441748167)) (node (lf 139105067049149) (lf 9003056020057410568204) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 83572078723204) (lf 107214598438966) (lf 1062968272603676742) (lf 83572078723204)) (node (lf 11289920815357227327522) (lf 9297996778346138517550) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 942181) (lf 129756868477023) (lf 942181) (lf 942181)) (node (lf 3375377) (lf 9002956945263654748180) (lf 3375377) (lf 3375377))) (node (node (lf 86321931657363) (lf 136352529055856) (lf 86321931657363) (lf 86321931657363)) (node (lf 8389107771) (lf 105558351347776) (lf 8389107771) (lf 8389107771)) (node (lf 1925227) (lf 846751500763332616) (lf 1925227) (lf 1925227)) (node (lf 3440961) (lf 1062957271447273508) (lf 3440961) (lf 3440961))) (node (node (lf 51131384569869) (lf 138546787237904) (lf 51131384569869) (lf 51131384569869)) (node (lf 1035945575395639430) (lf 74773166325768) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8121147479) (lf 118756651335692) (lf 8121147479) (lf 8121147479)) (node (lf 3457393) (lf 8707709972986590625834) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1597579) (lf 783715955829489692) (lf 972886383780216892) (lf 1597579)) (node (lf 8486322024707295297670) (lf 7084369465202851627036) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16711884953) (lf 1062940778773078054) (lf 16711884953) (lf 16711884953)) (node (lf 1056891) (lf 8560036929110215540756) (lf 1056891) (lf 1056891))) (node (node (lf 1155085) (lf 105564055650368) (lf 1098997070428012626) (lf 1155085)) (node (lf 16376021140) (lf 1116988373153480750) (lf 16376021140) (lf 16376021140)) (node (lf 1925283) (lf 6567671468958578475016) (lf 1925283) (lf 1925283)) (node (lf 3440925) (lf 118758396182564) (lf 3440925) (lf 3440925))) (node (node (lf 14429659287) (lf 864776894657298448) (lf 14429659287) (lf 14429659287)) (node (lf 1135012671898730652) (lf 1135012667535818816) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16980484325) (lf 7453367386077380771848) (lf 16980484325) (lf 16980484325)) (node (lf 3375433) (lf 129756868476964) (lf 3375433) (lf 3375433))) (node (node (lf 103914654638221) (lf 7084252369413516525592) (lf 103914654638221) (lf 103914654638221)) (node (lf 1810635) (lf 105012755988492) (lf 1810635) (lf 1810635)) (node (lf 66528440295481) (lf 972870987395973132) (lf 66528440295481) (lf 66528440295481)) (node (lf 3219847) (lf 8707908131370195288106) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000343173) (lf 981874339434151964) (lf 9003002003250161090620) (lf 10000343173)) (node (lf 8633913991695749628042) (lf 864776895999770652) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1126020317460381850) (lf 118759873044540) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2023663) (lf 945837291111645204) (lf 2023663) (lf 2023663))) (node (node (lf 95667109314694) (lf 119859854393416) (lf 95667109314694) (lf 95667109314694)) (node (lf 9076653868811560468630) (lf 1116992771199664182) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16443580645) (lf 9002677715489687502856) (lf 16443580645) (lf 16443580645)) (node (lf 3211559) (lf 891810587452260388) (lf 3211559) (lf 3211559))) (node (node (lf 119307280507029) (lf 100060793061392) (lf 119307280507029) (lf 119307280507029)) (node (lf 17248559293) (lf 117655261069384) (lf 17248559293) (lf 17248559293)) (node (lf 1990771) (lf 8117513223126915891208) (lf 1990771) (lf 1990771)) (node (lf 3162451) (lf 972880884745601062) (lf 3162451) (lf 3162451))) (node (node (lf 221207) (lf 819738700300075032) (lf 221207) (lf 221207)) (node (lf 43435743043599) (lf 1044912086343999500) (lf 43435743043599) (lf 43435743043599)) (node (lf 1121531563521933528) (lf 118756651499532) (lf 1121531563521933528) (lf 1121531563521933528)) (node (lf 89620398407696) (lf 1044953872751984690) (lf 89620398407696) (lf 89620398407696)))) (node (node (node (lf 11208417415) (lf 963865988708352046) (lf 990910678431400004) (lf 11208417415)) (node (lf 11142112669538808283150) (lf 85769423847452) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 2072797) (lf 990900776048754758) (lf 2072797) (lf 2072797)) (node (lf 2105537) (lf 972885281584218132) (lf 2105537) (lf 2105537))) (node (node (lf 14161191059) (lf 117660831105108) (lf 14161191059) (lf 14161191059)) (node (lf 103916399583387) (lf 102260219117626) (lf 103916399583387) (lf 103916399583387)) (node (lf 16040911047) (lf 7748380183268449107976) (lf 16040911047) (lf 16040911047)) (node (lf 3195187) (lf 129749620293668) (lf 3195187) (lf 3195187))) (node (node (lf 6107389979) (lf 963875879145439248) (lf 6107389979) (lf 6107389979)) (node (lf 97926681115941660810297348) (lf 136347495825486) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 68727597867093) (lf 6936642381429482881036) (lf 68727597867093) (lf 68727597867093)) (node (lf 3277149) (lf 7231925411090868355114) (lf 3277149) (lf 3277149))) (node (node (lf 1318945) (lf 864774698855563288) (lf 1318945) (lf 1318945)) (node (lf 51132995625029) (lf 105014500835364) (lf 51132995625029) (lf 51132995625029)) (node (lf 9298289549712696230074) (lf 9002893890470824935436) (lf 9298289549712696230074) (lf 9298289549712696230074)) (node (lf 10939432976) (lf 1062957271447273528) (lf 10939432976) (lf 10939432976))))) (node (node (node (node (lf 77978150488493595035746308) (lf 89620398800920) (lf 1062970465587003448) (lf 77978150488493595035746308)) (node (lf 1315106069256880132) (lf 9150548914451132366872) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 135804250415255) (lf 860280998456541222) (lf 135804250415255) (lf 135804250415255)) (node (lf 141304224653501) (lf 81367618846740) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 5033271307) (lf 107214866546746) (lf 8707908146763358076998) (lf 5033271307)) (node (lf 12282388627) (lf 95665028399150) (lf 12282388627) (lf 12282388627)) (node (lf 106994141370981130044981282) (lf 1062970465587028060) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490065) (lf 8560280123490093989908) (lf 3490065) (lf 3490065))) (node (node (lf 10537345173) (lf 702645106632753168) (lf 10537345173) (lf 10537345173)) (node (lf 68723839311901) (lf 105560633049152) (lf 68723839311901) (lf 68723839311901)) (node (lf 16846266603) (lf 990866690986672136) (lf 16846266603) (lf 16846266603)) (node (lf 3547567) (lf 1044943972181000228) (lf 3547567) (lf 3547567))) (node (node (lf 85837127663781805736280076) (lf 136347495596048) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 57729259970569) (lf 882810539452432392) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712130803) (lf 1098955282677268492) (lf 16712130803) (lf 16712130803)) (node (lf 3178869) (lf 8707746001783609655338) (lf 3178869) (lf 3178869)))) (node (node (node (lf 1089541) (lf 878304192388087836) (lf 972888582803505212) (lf 1089541)) (node (lf 1908873) (lf 819740901605031964) (lf 1908873) (lf 1908873)) (node (lf 67626206978123) (lf 882798991828877354) (lf 67626206978123) (lf 67626206978123)) (node (lf 1007735) (lf 7231889370199221420052) (lf 1007735) (lf 1007735))) (node (node (lf 1946296333) (lf 963877535526600768) (lf 9003056058540317540434) (lf 1946296333)) (node (lf 31339772698647) (lf 837769591081353270) (lf 31339772698647) (lf 31339772698647)) (node (lf 1876069) (lf 7305541231908302716936) (lf 1876069) (lf 1876069)) (node (lf 3359007) (lf 846770192460890148) (lf 3359007) (lf 3359007))) (node (node (lf 14429642887) (lf 1134992876326060048) (lf 14429642887) (lf 14429642887)) (node (lf 516143) (lf 9150566950839874437184) (lf 516143) (lf 516143)) (node (lf 7584210991) (lf 8560172030501967134728) (lf 7584210991) (lf 7584210991)) (node (lf 3162443) (lf 1098999263142838308) (lf 3162443) (lf 3162443))) (node (node (lf 121508719730837) (lf 702645112269930520) (lf 121508719730837) (lf 121508719730837)) (node (lf 13624713357) (lf 860280996711710732) (lf 13624713357) (lf 13624713357)) (node (lf 13872528070710259515496) (lf 9002776796880513089548) (lf 13872528070710259515496) (lf 13872528070710259515496)) (node (lf 3441021) (lf 8560136024794692288562) (lf 3441021) (lf 3441021)))) (node (node (node (lf 13221666949) (lf 1116999920441557020) (lf 7748524331441874059332) (lf 13221666949)) (node (lf 4093992973) (lf 9298023790048298139676) (lf 4093992973) (lf 4093992973)) (node (lf 68725718605853) (lf 909834883244310596) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105473) (lf 1062930883168108564) (lf 2105473) (lf 2105473))) (node (node (lf 1224988445433233416) (lf 138546787188771) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 66524816023577) (lf 1135007169977630774) (lf 66524816023577) (lf 66524816023577)) (node (lf 16443547845) (lf 74770549080072) (lf 16443547845) (lf 16443547845)) (node (lf 3326247) (lf 990889780730806308) (lf 3326247) (lf 3326247))) (node (node (lf 119307280490633) (lf 1116992771199516688) (lf 119307280490633) (lf 119307280490633)) (node (lf 581699) (lf 1117012562409111624) (lf 581699) (lf 581699)) (node (lf 16577896691) (lf 1044953869933412360) (lf 16577896691) (lf 16577896691)) (node (lf 3359063) (lf 972885282792177702) (lf 3359063) (lf 3359063))) (node (node (lf 778263) (lf 7084387477402337886232) (lf 778263) (lf 778263)) (node (lf 1728595) (lf 81370236092436) (lf 1728595) (lf 1728595)) (node (lf 8389615707) (lf 1098955282677432332) (lf 8389615707) (lf 8389615707)) (node (lf 95668450738192) (lf 9003056040948131495986) (lf 95668450738192) (lf 95668450738192)))) (node (node (node (lf 1122313) (lf 1135002774548742190) (lf 8560280149878373056580) (lf 1122313)) (node (lf 11745452199) (lf 1116978477548830748) (lf 11745452199) (lf 11745452199)) (node (lf 778331) (lf 1098987168514957382) (lf 778331) (lf 778331)) (node (lf 3219847) (lf 9002893894868871446548) (lf 3219847) (lf 3219847))) (node (node (lf 14161240211) (lf 136352529055828) (lf 14161240211) (lf 14161240211)) (node (lf 138001260109979) (lf 102260219166778) (lf 138001260109979) (lf 138001260109979)) (node (lf 15503777959) (lf 6567806576947399835656) (lf 15503777959) (lf 15503777959)) (node (lf 3506487) (lf 909830483788398628) (lf 3506487) (lf 3506487))) (node (node (lf 14698127515) (lf 5235081232) (lf 14698127515) (lf 14698127515)) (node (lf 1630279) (lf 119854284357716) (lf 1630279) (lf 1630279)) (node (lf 13724918087124272316500) (lf 972858892767887372) (lf 13724918087124272316500) (lf 13724918087124272316500)) (node (lf 3162467) (lf 882798990016839722) (lf 3162467) (lf 3162467))) (node (node (lf 2214797329) (lf 83568521445400) (lf 2214797329) (lf 2214797329)) (node (lf 46734814781461) (lf 97860763140132) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727329366109) (lf 9002902897670079692812) (lf 68727329366109) (lf 68727329366109)) (node (lf 119857706909712) (lf 990900775847247928) (lf 119857706909712) (lf 119857706909712))))) (node (node (node (node (lf 1335429) (lf 107212584943640) (lf 1099008059235991608) (lf 1335429)) (node (lf 10847144907794593103878) (lf 9298275989428408090648) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1108004270019068102) (lf 882810541465698342) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 139104664395965) (lf 945837291111481364) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 11476770955) (lf 102265521045562) (lf 1062968272872112202) (lf 11476770955)) (node (lf 16308920467) (lf 95665028448302) (lf 16308920467) (lf 16308920467)) (node (lf 1876163) (lf 1062977062656868447) (lf 1876163) (lf 1876163)) (node (lf 3293461) (lf 9003056024455457079316) (lf 3293461) (lf 3293461))) (node (node (lf 1237015) (lf 83568118398992) (lf 1237015) (lf 1237015)) (node (lf 139101174472891) (lf 963875879145553984) (lf 139101174472891) (lf 139101174472891)) (node (lf 16846250187) (lf 7305757404690416893960) (lf 16846250187) (lf 16846250187)) (node (lf 3260741) (lf 1098989367538040868) (lf 3260741) (lf 3260741))) (node (node (lf 103914386186389) (lf 1135024762163740688) (lf 103914386186389) (lf 103914386186389)) (node (lf 12175328519692063694914) (lf 909801897895477256) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16577880279) (lf 972868788372684812) (lf 16577880279) (lf 16577880279)) (node (lf 3342709) (lf 8707755008982864412714) (lf 3342709) (lf 3342709)))) (node (node (node (lf 4630585349) (lf 89620667236380) (lf 8707809062073997606972) (lf 4630585349)) (node (lf 90068884532267569981440010) (lf 837755297832845340) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121510733439131) (lf 1098971775352168490) (lf 121510733439131) (lf 121510733439131)) (node (lf 115457138689183988937637950) (lf 8707628896098669903892) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85771370446980) (lf 1116998271643877440) (lf 1098999269853921372) (lf 85771370446980)) (node (lf 100617327796375) (lf 864791189248278582) (lf 100617327796375) (lf 100617327796375)) (node (lf 7047258149) (lf 666607514057605128) (lf 7047258149) (lf 7047258149)) (node (lf 3490079) (lf 118758664650788) (lf 3490079) (lf 3490079))) (node (node (lf 13745439023113) (lf 95662746484752) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564847) (lf 119852807864392) (lf 1564847) (lf 1564847)) (node (lf 131407344877742) (lf 7748524298456525225992) (lf 131407344877742) (lf 131407344877742)) (node (lf 3293515) (lf 7231889380094826070054) (lf 3293515) (lf 3293515))) (node (node (lf 8117414157133615939732) (lf 783709902878392344) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1613965) (lf 882810539720867852) (lf 1613965) (lf 1613965)) (node (lf 136905775554777) (lf 972875385442549772) (lf 136905775554777) (lf 136905775554777)) (node (lf 3359103) (lf 8707746006181656166450) (lf 3359103) (lf 3359103)))) (node (node (node (lf 4764803079) (lf 878301994572759086) (lf 8707755023276515573828) (lf 4764803079)) (node (lf 7315365925) (lf 1116978477548503068) (lf 7315365925) (lf 7315365925)) (node (lf 1567320846287716380) (lf 1044942872669577284) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 8658034801) (lf 7748479269057321205780) (lf 8658034801) (lf 8658034801))) (node (node (lf 1204243) (lf 117658683621454) (lf 1204243) (lf 1204243)) (node (lf 1531963) (lf 1116992771199991862) (lf 1531963) (lf 1531963)) (node (lf 7047274567) (lf 945830694041714696) (lf 7047274567) (lf 7047274567)) (node (lf 3506477) (lf 103358120001572) (lf 3506477) (lf 3506477))) (node (node (lf 972861642219094152) (lf 102259816349712) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1630403) (lf 117653516222542) (lf 1630403) (lf 1630403)) (node (lf 16577880275) (lf 8707854069482969071624) (lf 16577880275) (lf 16577880275)) (node (lf 3490135) (lf 8707755006783841157158) (lf 3490135) (lf 3490135))) (node (node (lf 1319067) (lf 837753101091291160) (lf 1319067) (lf 1319067)) (node (lf 102158438020455122562727954) (lf 891794096455729172) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16980599019) (lf 8560136003903971360780) (lf 16980599019) (lf 16980599019)) (node (lf 102265520603152) (lf 118759872757816) (lf 102265520603152) (lf 102265520603152)))) (node (node (node (lf 40133852274697) (lf 100066497462326) (lf 9003074065242245660740) (lf 40133852274697)) (node (lf 16040452263) (lf 9297978763947629002798) (lf 16040452263) (lf 16040452263)) (node (lf 1810593) (lf 1044946171204460618) (lf 1810593) (lf 1810593)) (node (lf 3318163) (lf 8560181044298291658772) (lf 3318163) (lf 3318163))) (node (node (lf 46730922074131) (lf 117660831318102) (lf 46730922074131) (lf 46730922074131)) (node (lf 9224227824150620029082) (lf 102262098264122) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 66527500755017) (lf 7305676339897124077576) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359035) (lf 1044938474622779428) (lf 3359035) (lf 3359035))) (node (node (lf 14698111115) (lf 7516782608) (lf 14698111115) (lf 14698111115)) (node (lf 98531217785703672605851654) (lf 1135043453861691476) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712114419) (lf 747674506507878412) (lf 16712114419) (lf 16712114419)) (node (lf 3342691) (lf 1044928579018096682) (lf 3342691) (lf 3342691))) (node (node (lf 12953329821) (lf 1134990677303164952) (lf 12953329821) (lf 12953329821)) (node (lf 64327672045589) (lf 107758515421220) (lf 64327672045589) (lf 64327672045589)) (node (lf 114852675792889672658288700) (lf 990910674673303564) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (node (lf 136350381572112) (lf 118760812396600) (lf 136350381572112) (lf 136350381572112)))))) (node (node (node (node (node (lf 90117) (lf 878287699444989976) (lf 1062964968028782648) (lf 90117)) (node (lf 303139) (lf 1116976278525296664) (lf 303139) (lf 303139)) (node (lf 12617996332616565440534) (lf 14496292900) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 139105067245789) (lf 8707854071681992327180) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 9740205143287027277828) (lf 963877534855512118) (lf 8560235114981610897478) (lf 9740205143287027277828)) (node (lf 1581231) (lf 7896044228741662457902) (lf 1581231) (lf 1581231)) (node (lf 140752254075040) (lf 1098993765584724050) (lf 140752254075040) (lf 140752254075040)) (node (lf 3293449) (lf 8117513229723985657876) (lf 3293449) (lf 3293449))) (node (node (lf 10182981044251920580612) (lf 1117012567442522202) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 35738222026781) (lf 1116994970223247418) (lf 35738222026781) (lf 35738222026781)) (node (lf 16712016103) (lf 972875385174114312) (lf 16712016103) (lf 16712016103)) (node (lf 3350935) (lf 118760409694244) (lf 3350935) (lf 3350935))) (node (node (lf 33537050976269) (lf 119852807864336) (lf 33537050976269) (lf 33537050976269)) (node (lf 117661100425350) (lf 630578720997998600) (lf 117661100425350) (lf 117661100425350)) (node (lf 16980549861) (lf 882782497342259212) (lf 16980549861) (lf 16980549861)) (node (lf 3375473) (lf 972880885014036522) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1597575) (lf 107212585173016) (lf 8560172059089269456956) (lf 1597575)) (node (lf 12282290311) (lf 783712104586002460) (lf 12282290311) (lf 12282290311)) (node (lf 16711885015) (lf 1044926379995160614) (lf 16711885015) (lf 16711885015)) (node (lf 9445872513899808129212) (lf 1098959680723779604) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 13624369291) (lf 105557948629027) (lf 990910679370924114) (lf 13624369291)) (node (lf 16443220117) (lf 1116988373153251374) (lf 16443220117) (lf 16443220117)) (node (lf 1892515) (lf 630578717038575624) (lf 1892515) (lf 1892515)) (node (lf 3522841) (lf 846767993437601828) (lf 3522841) (lf 3522841))) (node (node (lf 10268893331) (lf 1116976278524854288) (lf 10268893331) (lf 10268893331)) (node (lf 16980123837) (lf 981890277923520576) (lf 16980123837) (lf 16980123837)) (node (lf 7584194661) (lf 8707709954294892953608) (lf 7584194661) (lf 7584194661)) (node (lf 3227975) (lf 1098993765584617508) (lf 3227975) (lf 3227975))) (node (node (lf 88521223348365) (lf 6420169582758764707864) (lf 88521223348365) (lf 88521223348365)) (node (lf 14698504331) (lf 1062924286098661384) (lf 14698504331) (lf 14698504331)) (node (lf 9150697582724241866934) (lf 7231889365801174908940) (lf 9150697582724241866934) (lf 9150697582724241866934)) (node (lf 3506553) (lf 1062968270724628522) (lf 3506553) (lf 3506553)))) (node (node (node (lf 4630683653) (lf 107212853379100) (lf 1098997068951617596) (lf 4630683653)) (node (lf 1053944579064422562) (lf 9297996768450533867548) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 990912328639266970) (lf 882808887433527356) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 2056439) (lf 9002812830075578630164) (lf 2056439) (lf 2056439))) (node (node (lf 5301985295) (lf 13086867528) (lf 9003074078436385194076) (lf 5301985295)) (node (lf 1107989974220161190) (lf 100060793208886) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 7852564517) (lf 972858892499451912) (lf 7852564517) (lf 7852564517)) (node (lf 3309861) (lf 97860293378084) (lf 3309861) (lf 3309861))) (node (node (lf 10330428900450345598996) (lf 1135002771930857488) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11806492703664705601568) (lf 7516880968) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1657395039200723052) (lf 972888579313844232) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3457359) (lf 990883183661088806) (lf 3457359) (lf 3457359))) (node (node (lf 270359) (lf 6863008534118911098904) (lf 270359) (lf 270359)) (node (lf 15906414733) (lf 118756651819020) (lf 15906414733) (lf 15906414733)) (node (lf 141303956185305) (lf 891789696731381772) (lf 141303956185305) (lf 141303956185305)) (node (lf 3506559) (lf 8117513246216660074546) (lf 3506559) (lf 3506559)))) (node (node (node (lf 13355786375) (lf 107214061289518) (lf 8560235113882099269700) (lf 13355786375)) (node (lf 1351139265865875468) (lf 85769423798300) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 14832853149) (lf 909835982755938374) (lf 14832853149) (lf 14832853149)) (node (lf 17249050817) (lf 9002857866071852417044) (lf 17249050817) (lf 17249050817))) (node (node (lf 10134659219) (lf 136350381572174) (lf 10134659219) (lf 10134659219)) (node (lf 103916399648939) (lf 864793390553235514) (lf 103916399648939) (lf 103916399648939)) (node (lf 16577798375) (lf 1098953083654012936) (lf 16577798375) (lf 16577798375)) (node (lf 3506479) (lf 14495973412) (lf 3506479) (lf 3506479))) (node (node (lf 6107144219) (lf 105557948629008) (lf 6107144219) (lf 6107144219)) (node (lf 11953940565910847266882) (lf 981902372551442510) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 9224480056519836713138) (lf 666609713080860684) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3539291) (lf 8707908129171172032550) (lf 3539291) (lf 3539291))) (node (node (lf 1564827) (lf 864774696976515096) (lf 1564827) (lf 1564827)) (node (lf 1089988771729391762) (lf 1044916484390510612) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16846250203) (lf 972885281047347212) (lf 16846250203) (lf 16846250203)) (node (lf 13086818320) (lf 118760409694264) (lf 13086818320) (lf 13086818320))))) (node (node (node (node (lf 155655) (lf 878304192119652376) (lf 129756868476984) (lf 155655)) (node (lf 1368227) (lf 1116976278525345816) (lf 1368227) (lf 1368227)) (node (lf 135804250415315) (lf 129755190755364) (lf 135804250415315) (lf 135804250415315)) (node (lf 141304224719085) (lf 9003074034455920082956) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1138699) (lf 1116999922186387510) (lf 1098997069622706246) (lf 1138699)) (node (lf 11289920813158002606098) (lf 864786791604420654) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 876647) (lf 134154915053631) (lf 876647) (lf 876647)) (node (lf 3408145) (lf 990910675210174484) (lf 3408145) (lf 3408145))) (node (node (lf 10268876947) (lf 138549404860528) (lf 10268876947) (lf 10268876947)) (node (lf 68723570860061) (lf 105558754000960) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315742795) (lf 882780298319167496) (lf 7315742795) (lf 7315742795)) (node (lf 3473729) (lf 1098986069003108388) (lf 3473729) (lf 3473729))) (node (node (lf 85835946946058649289785356) (lf 117653516222480) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 57729259987013) (lf 860278797419986952) (lf 57729259987013) (lf 57729259987013)) (node (lf 8121147447) (lf 990868890009763852) (lf 8121147447) (lf 8121147447)) (node (lf 3482023) (lf 7305793452179133595690) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335443) (lf 878297595318222876) (lf 8117459208518689669180) (lf 1335443)) (node (lf 1368201) (lf 819740898920677404) (lf 1368201) (lf 1368201)) (node (lf 136354006220952) (lf 1098983323579875366) (lf 136354006220952) (lf 136354006220952)) (node (lf 1056887) (lf 9002758786880050085908) (lf 1056887) (lf 1056887))) (node (node (lf 1140957195) (lf 107215269249088) (lf 8560280157574954451026) (lf 1140957195)) (node (lf 16376103060) (lf 1135002771931398190) (lf 16376103060) (lf 16376103060)) (node (lf 1990851) (lf 630578718380752904) (lf 1990851) (lf 1990851)) (node (lf 3473693) (lf 1062940778772611108) (lf 3473693) (lf 3473693))) (node (node (lf 12282159251) (lf 85766739034128) (lf 12282159251) (lf 12282159251)) (node (lf 532543) (lf 963875880890449984) (lf 532543) (lf 532543)) (node (lf 138554371817700) (lf 7748515291257270468616) (lf 138554371817700) (lf 138554371817700)) (node (lf 3424585) (lf 134154915053604) (lf 3424585) (lf 3424585))) (node (node (lf 121508719763613) (lf 702645109585575960) (lf 121508719763613) (lf 121508719763613)) (node (lf 1941707) (lf 76972189581324) (lf 1941707) (lf 1941707)) (node (lf 70926621122617) (lf 8117333081340843999244) (lf 70926621122617) (lf 70926621122617)) (node (lf 3375485) (lf 9003056036550084984874) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13221568645) (lf 981891931620196380) (lf 8707908141265799938108) (lf 13221568645)) (node (lf 4093992997) (lf 7896071240443822080028) (lf 4093992997) (lf 4093992997)) (node (lf 1810525) (lf 1062952873400983612) (lf 1810525) (lf 1810525)) (node (lf 2023615) (lf 118757188370452) (lf 2023615) (lf 2023615))) (node (node (lf 9346855575561) (lf 10939662408) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737953558553) (lf 1135007169977581622) (lf 35737953558553) (lf 35737953558553)) (node (lf 15638241477) (lf 747672307484622856) (lf 15638241477) (lf 15638241477)) (node (lf 3227943) (lf 909824986230177828) (lf 3227943) (lf 3227943))) (node (node (lf 119307280507017) (lf 100061195714576) (lf 119307280507017) (lf 119307280507017)) (node (lf 1153027620231151776) (lf 1117010363385823304) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7852679251) (lf 8560235080896750436360) (lf 7852679251) (lf 7852679251)) (node (lf 3227987) (lf 8560136018197622521894) (lf 3227987) (lf 3227987))) (node (node (lf 221199) (lf 819738700702728216) (lf 221199) (lf 221199)) (node (lf 12322848423038629232654) (lf 1062954524816015372) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1153058410315186392) (lf 990868890009927692) (lf 1153058410315186392) (lf 1153058410315186392)) (node (lf 107212584452112) (lf 1062968271261499442) (lf 107212584452112) (lf 107212584452112)))) (node (node (node (lf 13355901063) (lf 981891932828155950) (lf 1044953873959944260) (lf 13355901063)) (node (lf 11142328850567594852390) (lf 1116978477548601372) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1810589) (lf 1044943978019749958) (lf 1810589) (lf 1810589)) (node (lf 3162371) (lf 8117450179329202356244) (lf 3162371) (lf 3162371))) (node (node (lf 12013723795) (lf 119859854393428) (lf 12013723795) (lf 12013723795)) (node (lf 138001394393259) (lf 102262098165818) (lf 138001394393259) (lf 138001394393259)) (node (lf 16040911015) (lf 972868788104249352) (lf 16040911015) (lf 16040911015)) (node (lf 3277107) (lf 134148203675684) (lf 3277107) (lf 3277107))) (node (node (lf 10537361555) (lf 105560632983568) (lf 10537361555) (lf 10537361555)) (node (lf 11953940565910645915652) (lf 1135043453861691470) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 112434676557187077582389332) (lf 7231790286609372577804) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3342685) (lf 7305712387385840779306) (lf 3342685) (lf 3342685))) (node (node (lf 2214830105) (lf 9150449835259330035736) (lf 2214830105) (lf 2214830105)) (node (lf 64327672045651) (lf 91265840758820) (lf 64327672045651) (lf 64327672045651)) (node (lf 2072701) (lf 972886380558991372) (lf 2072701) (lf 2072701)) (node (lf 13086916624) (lf 1098986069003108408) (lf 13086916624) (lf 13086916624))))) (node (node (node (node (lf 1106053) (lf 107212584845336) (lf 1098999263142838328) (lf 1106053)) (node (lf 1368103) (lf 981868289167409176) (lf 1368103) (lf 1368103)) (node (lf 135804116164807) (lf 860285396503117862) (lf 135804116164807) (lf 135804116164807)) (node (lf 141304224522429) (lf 846758097832935444) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 5033517067) (lf 107214866595898) (lf 9003056051943247773766) (lf 5033517067)) (node (lf 16308953267) (lf 1116988373153153070) (lf 16308953267) (lf 16308953267)) (node (lf 1892581) (lf 1098999263142838335) (lf 1892581) (lf 1892581)) (node (lf 3522833) (lf 8707854076080038838292) (lf 3522833) (lf 3522833))) (node (node (lf 10268876933) (lf 819738698689216528) (lf 10268876933) (lf 10268876933)) (node (lf 8389107741) (lf 1116998268757803072) (lf 8389107741) (lf 8389107741)) (node (lf 15906726059) (lf 1062924286098341896) (lf 15906726059) (lf 15906726059)) (node (lf 3178821) (lf 1062958370958917668) (lf 3178821) (lf 3178821))) (node (node (lf 85837127663780156267462668) (lf 138546787287056) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1477237857281687560) (lf 882780300131205128) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16712130791) (lf 6272640659568023879692) (lf 16712130791) (lf 16712130791)) (node (lf 3195253) (lf 9002893906963499352106) (lf 3195253) (lf 3195253)))) (node (node (node (lf 872488965) (lf 864780749122306076) (lf 972892980850081852) (lf 872488965)) (node (lf 15570616456) (lf 9150404801462079504412) (lf 15570616456) (lf 15570616456)) (node (lf 104576584825608357357961242) (lf 990885382885965866) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007727) (lf 7305676346494193844244) (lf 1007727) (lf 1007727))) (node (node (lf 9887580933094851559428) (lf 981890282822516800) (lf 9003074072938827055186) (lf 9887580933094851559428)) (node (lf 65424633159703) (lf 837769593765707830) (lf 65424633159703) (lf 65424633159703)) (node (lf 7315726437) (lf 972854494452875272) (lf 7315726437) (lf 7315726437)) (node (lf 3408159) (lf 882798990016725028) (lf 3408159) (lf 3408159))) (node (node (lf 14429905047) (lf 819750793317302288) (lf 14429905047) (lf 14429905047)) (node (lf 1581247) (lf 1116998268758130752) (lf 1581247) (lf 1581247)) (node (lf 7449731119) (lf 8707745983091911983112) (lf 7449731119) (lf 7449731119)) (node (lf 3195211) (lf 1062977062656868388) (lf 3195211) (lf 3195211))) (node (node (lf 121508719730829) (lf 9150287705672744402968) (lf 121508719730829) (lf 121508719730829)) (node (lf 15906463885) (lf 765688908842614796) (lf 15906463885) (lf 15906463885)) (node (lf 13872528070710259515448) (lf 801717703244398604) (lf 13872528070710259515448) (lf 13872528070710259515448)) (node (lf 3473789) (lf 9002857882564526833714) (lf 3473789) (lf 3473789)))) (node (node (node (lf 882786900221427845) (lf 1134996726765027356) (lf 972886384317087812) (lf 882786900221427845)) (node (lf 7315365931) (lf 85767142047772) (lf 7315365931) (lf 7315365931)) (node (lf 68725718556701) (lf 945863680263340100) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658067577) (lf 1098959680723943444) (lf 8658067577) (lf 8658067577))) (node (node (lf 1224996691971784716) (lf 138546787188803) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1405158271937331224) (lf 100063075008566) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1099008067021611204) (lf 846751500763168776) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3244331) (lf 1044932977064558628) (lf 3244331) (lf 3244331))) (node (node (lf 119307817394313) (lf 1135007169977434128) (lf 119307817394313) (lf 119307817394313)) (node (lf 614467) (lf 136347495825480) (lf 614467) (lf 614467)) (node (lf 16846332147) (lf 1062968268442927112) (lf 16846332147) (lf 16846332147)) (node (lf 3408215) (lf 8707745999584586399782) (lf 3408215) (lf 3408215))) (node (node (lf 516111) (lf 837753098406936600) (lf 516111) (lf 516111)) (node (lf 50033618231379) (lf 860278798225293332) (lf 50033618231379) (lf 50033618231379)) (node (lf 8389615675) (lf 7231970430594467725324) (lf 8389615675) (lf 8389615675)) (node (lf 107214061027344) (lf 9003074055346641010738) (lf 107214061027344) (lf 107214061027344)))) (node (node (node (lf 13745036271623) (lf 878304194132918326) (lf 9003002007648207601732) (lf 13745036271623)) (node (lf 11745452175) (lf 1134992876326748188) (lf 11745452175) (lf 11745452175)) (node (lf 778327) (lf 945866978798223434) (lf 778327) (lf 778327)) (node (lf 3227907) (lf 7748524305053594992660) (lf 3227907) (lf 3227907))) (node (node (lf 14161436819) (lf 138551552344148) (lf 14161436819) (lf 14161436819)) (node (lf 138001260044443) (lf 963872580610670650) (lf 138001260044443) (lf 138001260044443)) (node (lf 9076870068535266164902) (lf 765686707202113544) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211577) (lf 945859281344233508) (lf 3211577) (lf 3211577))) (node (node (lf 12550627475) (lf 5637734416) (lf 12550627475) (lf 12550627475)) (node (lf 47834058006599) (lf 1117012562409111636) (lf 47834058006599) (lf 47834058006599)) (node (lf 13724936101522781798484) (lf 8117234002149041668108) (lf 13724936101522781798484) (lf 13724936101522781798484)) (node (lf 3228003) (lf 891806189405798442) (lf 3228003) (lf 3228003))) (node (node (lf 4362346521) (lf 981868287690866712) (lf 4362346521) (lf 4362346521)) (node (lf 64327135158293) (lf 12818251812) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727329235005) (lf 972892977628856332) (lf 68727329235005) (lf 68727329235005)) (node (lf 119859854393360) (lf 1044943972181000248) (lf 119859854393360) (lf 119859854393360))))) (node (node (node (node (lf 1597573) (lf 963859940656201752) (lf 7305793462074738245692) (lf 1597573)) (node (lf 10847144912192639614982) (lf 6862972507520915324956) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 972895731106496662) (lf 882796792805621798) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 139104127525053) (lf 118757188206612) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 13624254603) (lf 107214866874426) (lf 1098997069891141706) (lf 13624254603)) (node (lf 8929061901273685835922) (lf 1116988373153202222) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1876131) (lf 1099005860212703295) (lf 1876131) (lf 1876131)) (node (lf 3326229) (lf 9003074038853966594068) (lf 3326229) (lf 3326229))) (node (node (lf 1677910035) (lf 83568521052176) (lf 1677910035) (lf 1677910035)) (node (lf 12685107357) (lf 105560633098304) (lf 12685107357) (lf 12685107357)) (node (lf 16846250155) (lf 7748479262460251439112) (lf 16846250155) (lf 16846250155)) (node (lf 3293509) (lf 118761349333028) (lf 3293509) (lf 3293509))) (node (node (lf 121506572230805) (lf 1117012562409111568) (lf 121506572230805) (lf 121506572230805)) (node (lf 12175256455500754599946) (lf 945830694914506760) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577880247) (lf 8707610877302113878028) (lf 16577880247) (lf 16577880247)) (node (lf 3252619) (lf 9002902914162754109482) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1409392645) (lf 107212853280796) (lf 9002956967253887303740) (lf 1409392645)) (node (lf 102816082649227) (lf 837755298235498524) (lf 102816082649227) (lf 102816082649227)) (node (lf 138003407855819) (lf 891810589130145842) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105595) (lf 9002776801278559600660) (lf 2105595) (lf 2105595))) (node (node (lf 1171471) (lf 1116999922857476160) (lf 1062977069904658536) (lf 1171471)) (node (lf 135801968418983) (lf 864791189650931766) (lf 135801968418983) (lf 135801968418983)) (node (lf 7852630117) (lf 666607515399782408) (lf 7852630117) (lf 7852630117)) (node (lf 3522847) (lf 990885382684229668) (lf 3522847) (lf 3522847))) (node (node (lf 31337759301641) (lf 95663149137936) (lf 31337759301641) (lf 31337759301641)) (node (lf 1581121) (lf 7516831816) (lf 1581121) (lf 1581121)) (node (lf 70926084186217) (lf 972886380290555912) (lf 70926084186217) (lf 70926084186217)) (node (lf 3342667) (lf 7305676356389798494246) (lf 3342667) (lf 3342667))) (node (node (lf 8117414157133615939724) (lf 783709903281045528) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1941725) (lf 882782499154460684) (lf 1941725) (lf 1941725)) (node (lf 136905775456473) (lf 8707664920497642422284) (lf 136905775456473) (lf 136905775456473)) (node (lf 3383707) (lf 9002893911361545863218) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4765048839) (lf 837765199141748782) (lf 9002902928456405270596) (lf 4765048839)) (node (lf 7315169293) (lf 1134992876326420508) (lf 7315169293) (lf 7315169293)) (node (lf 12839492372788973043740) (lf 1062957271447273535) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8658034753) (lf 972880883537641492) (lf 8658034753) (lf 8658034753))) (node (node (lf 3422724115) (lf 117660831105102) (lf 3422724115) (lf 3422724115)) (node (lf 94902964506261946789871642) (lf 9298276005921082507318) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 7047274535) (lf 118756382900232) (lf 7047274535) (lf 7047274535)) (node (lf 3359023) (lf 107756703383588) (lf 3359023) (lf 3359023))) (node (node (lf 972865490711134344) (lf 102260219002896) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1663171) (lf 119852807913550) (lf 1663171) (lf 1663171)) (node (lf 16577880243) (lf 9003001974662858768392) (lf 16577880243) (lf 16577880243)) (node (lf 3359067) (lf 972892979373686822) (lf 3359067) (lf 3359067))) (node (node (lf 1319063) (lf 9150422813661565763608) (lf 1319063) (lf 1319063)) (node (lf 102158438020456222074355730) (lf 909808494965243924) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16980599003) (lf 8707709956493916209164) (lf 16980599003) (lf 16980599003)) (node (lf 107214866432016) (lf 1044938474622779448) (lf 107214866432016) (lf 107214866432016)))) (node (node (node (lf 9739988966106397196292) (lf 107214598111286) (lf 972888583474593862) (lf 9739988966106397196292)) (node (lf 16040452239) (lf 7084387489496965791790) (lf 16040452239) (lf 16040452239)) (node (lf 2105561) (lf 1062960569982378058) (lf 2105561) (lf 2105561)) (node (lf 3326211) (lf 8707754996888236507156) (lf 3326211) (lf 3326211))) (node (node (lf 46731190542357) (lf 1117010368419266646) (lf 46731190542357) (lf 46731190542357)) (node (lf 9224227824150619963546) (lf 1116994970223018042) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 66528037642313) (lf 972870987127537672) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391803) (lf 1062952873400696868) (lf 3391803) (lf 3391803))) (node (node (lf 14698373275) (lf 136347495497744) (lf 14698373275) (lf 14698373275)) (node (lf 98531217821732469624815622) (lf 1117010363386036310) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16980549875) (lf 765688905285795852) (lf 16980549875) (lf 16980549875)) (node (lf 3178857) (lf 1062942977796014122) (lf 3178857) (lf 3178857))) (node (node (lf 1319069) (lf 83568521494552) (lf 1319069) (lf 1319069)) (node (lf 64327135043605) (lf 108864469516324) (lf 64327135043605) (lf 64327135043605)) (node (lf 114852675792889672121417788) (lf 1044953870201847820) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (node (lf 136352529055760) (lf 1062960569982206008) (lf 136352529055760) (lf 136352529055760)))))) (node (node (node (node (node (lf 155653) (lf 783715955561054232) (lf 1098993765584617528) (lf 155653)) (node (lf 319523) (lf 1134990677303214104) (lf 319523) (lf 319523)) (node (lf 12618104422856248672278) (lf 120952655151140) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139105067245757) (lf 9003001976861882023948) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10268778631) (lf 981891933365026870) (lf 990910678565617734) (lf 10268778631)) (node (lf 1573038) (lf 837765195719196718) (lf 1573038) (lf 1573038)) (node (lf 843877) (lf 120960775348316) (lf 843877) (lf 843877)) (node (lf 3326217) (lf 8560235087493820203028) (lf 3326217) (lf 3326217))) (node (node (lf 10182981046450943836164) (lf 1135026965952036954) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 68723839311931) (lf 1135009369001164858) (lf 68723839311931) (lf 68723839311931)) (node (lf 16712016101) (lf 8707664918298619166728) (lf 16712016101) (lf 16712016101)) (node (lf 3375425) (lf 990899676335603748) (lf 3375425) (lf 3375425))) (node (node (lf 51129237020685) (lf 7516831760) (lf 51129237020685) (lf 51129237020685)) (node (lf 126457193447558) (lf 666607518017028104) (lf 126457193447558) (lf 126457193447558)) (node (lf 1135043461982863588) (lf 891789696731217932) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3408241) (lf 8117414162626811232298) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1204363) (lf 1116999920173121560) (lf 8707746011679214305340) (lf 1204363)) (node (lf 15503646887) (lf 9150368772665060474908) (lf 15503646887) (lf 15503646887)) (node (lf 14564384921) (lf 1062940778772815910) (lf 14564384921) (lf 14564384921)) (node (lf 9335178535360133824700) (lf 7231871355800711905300) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 13624500363) (lf 105564055601216) (lf 1044953874899468370) (lf 13624500363)) (node (lf 12617924756) (lf 1135002771931168814) (lf 12617924756) (lf 12617924756)) (node (lf 1990891) (lf 6124949611188743929864) (lf 1990891) (lf 1990891)) (node (lf 3375389) (lf 882796790993436708) (lf 3375389) (lf 3375389))) (node (node (lf 10268893319) (lf 1134990677302771728) (lf 10268893319) (lf 10268893319)) (node (lf 139101174472861) (lf 105560633147456) (lf 139101174472861) (lf 139101174472861)) (node (lf 8389533805) (lf 9002857859474782650376) (lf 8389533805) (lf 8389533805)) (node (lf 3293511) (lf 120960775323684) (lf 3293511) (lf 3293511))) (node (node (lf 103914654638229) (lf 6715317487938654404632) (lf 103914654638229) (lf 103914654638229)) (node (lf 1053962173196812426) (lf 1098953083654496264) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2039929) (lf 7305676342096147333132) (lf 2039929) (lf 2039929)) (node (lf 3539321) (lf 8707854088174666743850) (lf 3539321) (lf 3539321)))) (node (node (node (lf 4630814725) (lf 963859940924637212) (lf 8560280145480326545468) (lf 4630814725)) (node (lf 1053937981793255562) (lf 864776895194464284) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1126020867820241050) (lf 891816086688284732) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 2056431) (lf 882786895388934164) (lf 2056431) (lf 2056431))) (node (node (lf 11745222795) (lf 13086916680) (lf 9003074085033454960744) (lf 11745222795)) (node (lf 1107989974220161174) (lf 100061195862070) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6778560549) (lf 8117233999950018412552) (lf 6778560549) (lf 6778560549)) (node (lf 3326245) (lf 846774590507466788) (lf 3326245) (lf 3326245))) (node (node (lf 10330428900450345598984) (lf 864791188308672528) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11806492703664705568800) (lf 136347495596104) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1657395039200723048) (lf 8560199052099731406856) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3490127) (lf 1062940778772758566) (lf 3490127) (lf 3490127))) (node (node (lf 270351) (lf 7084369463003828371480) (lf 270351) (lf 270351)) (node (lf 1062970471896088716) (lf 990868890211549196) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1153058410315284712) (lf 909804095509299212) (lf 1153058410315284712) (lf 1153058410315284712)) (node (lf 3539327) (lf 8707809056576439468082) (lf 3539327) (lf 3539327)))) (node (node (node (lf 11208351879) (lf 95668451049518) (lf 8707809066472044118084) (lf 11208351879)) (node (lf 1433647) (lf 1116978477548552220) (lf 1433647) (lf 1433647)) (node (lf 16980353243) (lf 945864779774967878) (lf 16980353243) (lf 16980353243)) (node (lf 2105593) (lf 7305793440084505690132) (lf 2105593) (lf 2105593))) (node (node (lf 10403094675) (lf 136352529055822) (lf 10403094675) (lf 10403094675)) (node (lf 103916399648923) (lf 9150449853951027707962) (lf 103916399648923) (lf 103916399648923)) (node (lf 15638257863) (lf 6272640657369000624136) (lf 15638257863) (lf 15638257863)) (node (lf 3522863) (lf 120952453529636) (lf 3522863) (lf 3522863))) (node (node (lf 3959644179) (lf 105558351282192) (lf 3959644179) (lf 3959644179)) (node (lf 11953868501719538221060) (lf 1135024762163740750) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 2007157) (lf 6272559594774731063308) (lf 2007157) (lf 2007157)) (node (lf 3178845) (lf 9003074048749571244070) (lf 3178845) (lf 3178845))) (node (node (lf 1237135) (lf 7896071238244798824472) (lf 1237135) (lf 1237135)) (node (lf 1089990970752647314) (lf 1062930883168428052) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846250171) (lf 8560172032700990390284) (lf 16846250171) (lf 16846250171)) (node (lf 10939383824) (lf 990899676335603768) (lf 10939383824) (lf 10939383824))))) (node (node (node (node (lf 155659) (lf 864780748853870616) (lf 134154915053624) (lf 155659)) (node (lf 1400995) (lf 1134990677303263256) (lf 1400995) (lf 1400995)) (node (lf 119311441748119) (lf 129749620613156) (lf 119311441748119) (lf 119311441748119)) (node (lf 141304224719069) (lf 765693303332306964) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1812045835) (lf 1135014320695902262) (lf 8560280150977884684358) (lf 1812045835)) (node (lf 11289920815357025861650) (lf 95662746697774) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 942183) (lf 134154915053663) (lf 942183) (lf 942183)) (node (lf 3440913) (lf 1062968269248233492) (lf 3440913) (lf 3440913))) (node (node (lf 10537312403) (lf 138551552344176) (lf 10537312403) (lf 10537312403)) (node (lf 4362575901) (lf 963875879145504832) (lf 4362575901) (lf 4362575901)) (node (lf 7181262891) (lf 945830694041878536) (lf 7181262891) (lf 7181262891)) (node (lf 3506497) (lf 118760543928356) (lf 3506497) (lf 3506497))) (node (node (lf 85837127537679366701088780) (lf 119852807913488) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 40136939708425) (lf 747672311309844488) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798679) (lf 1044912086343516172) (lf 7986798679) (lf 7986798679)) (node (lf 3506545) (lf 972885283060613162) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1597587) (lf 878301993364799516) (lf 8560181066288524214332) (lf 1597587)) (node (lf 1908903) (lf 819740899323330588) (lf 1908903) (lf 1908903)) (node (lf 1794139) (lf 1098969576328912934) (lf 1794139) (lf 1794139)) (node (lf 1056879) (lf 765693304271880212) (lf 1056879) (lf 1056879))) (node (node (lf 1946263563) (lf 105564055699520) (lf 8707854110164899299410) (lf 1946263563)) (node (lf 1499191) (lf 9298276001523035996206) (lf 1499191) (lf 1499191)) (node (lf 1990819) (lf 6936606350433440595976) (lf 1990819) (lf 1990819)) (node (lf 3490077) (lf 801734195516096548) (lf 3490077) (lf 3490077))) (node (node (lf 14429642899) (lf 85767544340496) (lf 14429642899) (lf 14429642899)) (node (lf 516155) (lf 9150548936441364922432) (lf 516155) (lf 516155)) (node (lf 1957999) (lf 972885280778911752) (lf 1957999) (lf 1957999)) (node (lf 3490121) (lf 1044956066809085988) (lf 3490121) (lf 3490121))) (node (node (lf 103914386137229) (lf 702645109988229144) (lf 103914386137229) (lf 103914386137229)) (node (lf 1663117) (lf 860278797688422412) (lf 1663117) (lf 1663117)) (node (lf 66528306077753) (lf 8560054939110678544396) (lf 66528306077753) (lf 66528306077753)) (node (lf 3391869) (lf 9003074050948594499626) (lf 3391869) (lf 3391869)))) (node (node (node (lf 10000375941) (lf 89620667564060) (lf 9003074060844199149628) (lf 10000375941)) (node (lf 2885984269) (lf 864776897878818844) (lf 2885984269) (lf 2885984269)) (node (lf 68725718605909) (lf 1098981670956818492) (lf 68725718605909) (lf 68725718605909)) (node (lf 1958079) (lf 990873288056438804) (lf 1958079) (lf 1958079))) (node (node (lf 18143082815497) (lf 13087146056) (lf 18143082815497) (lf 18143082815497)) (node (lf 66524816023607) (lf 100061195911222) (lf 66524816023607) (lf 66524816023607)) (node (lf 16443613413) (lf 765686706262540296) (lf 16443613413) (lf 16443613413)) (node (lf 3260711) (lf 945853783786012708) (lf 3260711) (lf 3260711))) (node (node (lf 88520954912905) (lf 963870381587218448) (lf 88520954912905) (lf 88520954912905)) (node (lf 1597507) (lf 1135024762163740744) (lf 1597507) (lf 1597507)) (node (lf 7852679219) (lf 9002956938666584981512) (lf 7852679219) (lf 7852679219)) (node (lf 3277139) (lf 8707709970787567370278) (lf 3277139) (lf 3277139))) (node (node (lf 778267) (lf 819738702581776408) (lf 778267) (lf 778267)) (node (lf 12322920488879339945998) (lf 1062926485121916940) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1153058410180968664) (lf 1044912086343680012) (lf 1153058410180968664) (lf 1153058410180968664)) (node (lf 89620666875920) (lf 1098997068280528946) (lf 89620666875920) (lf 89620666875920)))) (node (node (node (lf 13356032135) (lf 95668451278894) (lf 1062968272469459012) (lf 13356032135)) (node (lf 11142328850567594852366) (lf 1134992876326518812) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16980353181) (lf 1044943972181205062) (lf 16980353181) (lf 16980353181)) (node (lf 3187075) (lf 8560172037099036901396) (lf 3187075) (lf 3187075))) (node (node (lf 14161207443) (lf 10939662420) (lf 14161207443) (lf 14161207443)) (node (lf 102816351084699) (lf 1116994970222919738) (lf 102816351084699) (lf 102816351084699)) (node (lf 16577781959) (lf 8707610875103090622472) (lf 16577781959) (lf 16577781959)) (node (lf 3309875) (lf 882808885621522468) (lf 3309875) (lf 3309875))) (node (node (lf 10537361547) (lf 1116998268757737488) (lf 10537361547) (lf 10537361547)) (node (lf 15369543813) (lf 117655261069396) (lf 15369543813) (lf 15369543813)) (node (lf 13724936103172250681444) (lf 7305577262904345001996) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3318163) (lf 9002812842170206535722) (lf 3318163) (lf 3318163))) (node (node (lf 2214830097) (lf 9298023787849274884120) (lf 2214830097) (lf 2214830097)) (node (lf 51132995624981) (lf 105014769303588) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727732084829) (lf 8560181039900245147660) (lf 68727732084829) (lf 68727732084829)) (node (lf 117658683621392) (lf 945864778902454328) (lf 117658683621392) (lf 117658683621392))))) (node (node (node (node (lf 1138821) (lf 89620398850072) (lf 1062977062656868408) (lf 1138821)) (node (lf 10846928735012479320070) (lf 1116976278525575192) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 118211661586583) (lf 105014500982822) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664527069) (lf 882786895388770324) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 9597722763) (lf 107214866645050) (lf 9003074066341757288518) (lf 9597722763)) (node (lf 12550824083) (lf 1135002771931070510) (lf 12550824083) (lf 12550824083)) (node (lf 1925349) (lf 1098999263142862940) (lf 1925349) (lf 1925349)) (node (lf 3178773) (lf 9003001981259928535060) (lf 3178773) (lf 3178773))) (node (node (lf 10537312389) (lf 864774695634010128) (lf 10537312389) (lf 10537312389)) (node (lf 12953559227) (lf 1135012667535720512) (lf 12953559227) (lf 12953559227)) (node (lf 16040943819) (lf 1098953083654176776) (lf 16040943819) (lf 16040943819)) (node (lf 3195205) (lf 1098987168514752548) (lf 3195205) (lf 3195205))) (node (node (lf 85837127663781805736230924) (lf 981902372551442448) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1477237857281671176) (lf 891817738707189768) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 16712130775) (lf 6936723446222775697420) (lf 16712130775) (lf 16712130775)) (node (lf 3277173) (lf 7748524317148222898218) (lf 3277173) (lf 3277173)))) (node (node (node (lf 1409359877) (lf 878307490923020316) (lf 8117513251714218213436) (lf 1409359877)) (node (lf 1400875) (lf 7084387479601361141788) (lf 1400875) (lf 1400875)) (node (lf 121510733439179) (lf 1044940128319766570) (lf 121510733439179) (lf 121510733439179)) (node (lf 1007711) (lf 972870987932844052) (lf 1007711) (lf 1007711))) (node (node (lf 10537246859) (lf 105564055928896) (lf 1044956074325377116) (lf 10537246859)) (node (lf 93696104730989123407855638) (lf 9150422830154240180278) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7852597349) (lf 8559919828922833928200) (lf 7852597349) (lf 7852597349)) (node (lf 3440927) (lf 891806189405683748) (lf 3440927) (lf 3440927))) (node (node (lf 7896026202252887867526) (lf 837765192095219728) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564859) (lf 9298276011418640646208) (lf 1564859) (lf 1564859)) (node (lf 16040943791) (lf 9002893888271801679880) (lf 16040943791) (lf 16040943791)) (node (lf 3244363) (lf 1099005860212703268) (lf 3244363) (lf 3244363))) (node (node (lf 6936696433977169445004) (lf 9297861658262689251352) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1810629) (lf 801717705861644300) (lf 1810629) (lf 1810629)) (node (lf 13872528070710259417144) (lf 6936777489418304241676) (lf 13872528070710259417144) (lf 13872528070710259417144)) (node (lf 3506557) (lf 7748515314347014651954) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1105927) (lf 1135014318951071772) (lf 8117459212916736180292) (lf 1105927)) (node (lf 7315218445) (lf 85767544700956) (lf 7315218445) (lf 7315218445)) (node (lf 1567320846287716436) (lf 118760409915460) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 8658067569) (lf 7231970434992514236436) (lf 8658067569) (lf 8658067569))) (node (node (lf 1224996691971784712) (lf 138551552344136) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1405189058732695606) (lf 1116992771199762486) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1892455) (lf 882780298319003656) (lf 1892455) (lf 1892455)) (node (lf 3375405) (lf 1062947375842476068) (lf 3375405) (lf 3375405))) (node (node (lf 720660063086346376) (lf 864793387331960848) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 680003) (lf 138546787516488) (lf 680003) (lf 680003)) (node (lf 16443662547) (lf 1098997065461956616) (lf 16443662547) (lf 16443662547)) (node (lf 3424599) (lf 9002893904764476096550) (lf 3424599) (lf 3424599))) (node (node (lf 778255) (lf 837753098809589784) (lf 778255) (lf 778255)) (node (lf 102158438020456222141603906) (lf 747678908379611156) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8255135803) (lf 972880883000770572) (lf 8255135803) (lf 8255135803)) (node (lf 100066497314832) (lf 882808885621522488) (lf 100066497314832) (lf 100066497314832)))) (node (node (node (lf 13745036271621) (lf 864791194952532022) (lf 8707908145663846449220) (lf 13745036271621)) (node (lf 16040452267) (lf 9298275991627431346204) (lf 16040452267) (lf 16040452267)) (node (lf 778319) (lf 118760812568650) (lf 778319) (lf 778319)) (node (lf 3285391) (lf 972886381095862292) (lf 3285391) (lf 3285391))) (node (node (lf 7748434236364146507923) (lf 981902379597906006) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010609527555859234970) (lf 1116994970222968890) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1908841) (lf 6936741458422261956616) (lf 1908841) (lf 1908841)) (node (lf 3277113) (lf 118759872757796) (lf 3277113) (lf 3277113))) (node (node (lf 14698111123) (lf 117653516124176) (lf 14698111123) (lf 14698111123)) (node (lf 98531217821735768226848834) (lf 136347495825492) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13724936103172250566740) (lf 8707529812508821061644) (lf 13724936103172250566740) (lf 13724936103172250566740)) (node (lf 3260771) (lf 118758664765482) (lf 3260771) (lf 3260771))) (node (node (lf 4362346513) (lf 83570400493592) (lf 4362346513) (lf 4362346513)) (node (lf 64327672045637) (lf 103360468844580) (lf 64327672045637) (lf 64327672045637)) (node (lf 114852675792889672658419804) (lf 8117513225325939146764) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (node (lf 10939662352) (lf 1062958370958917688) (lf 10939662352) (lf 10939662352))))) (node (node (node (node (lf 1138823) (lf 963877532842246168) (lf 7748515319844572790844) (lf 1138823)) (node (lf 12282355879) (lf 783712101901647900) (lf 12282355879) (lf 12282355879)) (node (lf 1108004270019068054) (lf 945860936248999974) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 9445872513900345131228) (lf 990873288056274964) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 11476787339) (lf 1116999922454822970) (lf 9003002010946742485066) (lf 11476787339)) (node (lf 12685041813) (lf 1135002771931119662) (lf 12685041813) (lf 12685041813)) (node (lf 1925351) (lf 1099005860212703327) (lf 1925351) (lf 1925351)) (node (lf 3375385) (lf 765703198936973348) (lf 3375385) (lf 3375385))) (node (node (lf 3691192343) (lf 963853888912556048) (lf 3691192343) (lf 3691192343)) (node (lf 16980091067) (lf 1116998268757852224) (lf 16980091067) (lf 16980091067)) (node (lf 15772246187) (lf 972880882732335112) (lf 15772246187) (lf 15772246187)) (node (lf 3342661) (lf 990907372917112868) (lf 3342661) (lf 3342661))) (node (node (lf 103914386186381) (lf 136347495825424) (lf 103914386186381) (lf 103914386186381)) (node (lf 12175328513094792527882) (lf 118756383383560) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16577781975) (lf 6567806579146423091212) (lf 16577781975) (lf 16577781975)) (node (lf 3408249) (lf 8707809052178392956970) (lf 3408249) (lf 3408249)))) (node (node (node (lf 2483134469) (lf 89620667285532) (lf 990910677894529084) (lf 2483134469)) (node (lf 129205167055019) (lf 7896044218846057807900) (lf 129205167055019) (lf 129205167055019)) (node (lf 120410684874907) (lf 1098983324385181746) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105591) (lf 7231925398996240449556) (lf 2105591) (lf 2105591))) (node (node (lf 1140973579) (lf 1135012670153392192) (lf 1099005866923688040) (lf 1140973579)) (node (lf 135801968418967) (lf 864791191529979958) (lf 135801968418967) (lf 135801968418967)) (node (lf 7315693637) (lf 6936642379230459625480) (lf 7315693637) (lf 7315693637)) (node (lf 3178789) (lf 1044928579017981988) (lf 3178789) (lf 3178789))) (node (node (lf 31337759285257) (lf 963865983540641808) (lf 31337759285257) (lf 31337759285257)) (node (lf 11806208975238779568160) (lf 136347495546952) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 13577380161132323242088) (lf 8117459179931387346952) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3359055) (lf 8707628905994274553894) (lf 3359055) (lf 3359055))) (node (node (lf 8117414155484147122316) (lf 783709903683698712) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1810573) (lf 891789698409218060) (lf 1810573) (lf 1810573)) (node (lf 141303956283625) (lf 9002812825677532119052) (lf 141303956283625) (lf 141303956283625)) (node (lf 3408255) (lf 972886383109128242) (lf 3408255) (lf 3408255)))) (node (node (node (lf 9597689991) (lf 878304193596047406) (lf 972888583340376132) (lf 9597689991)) (node (lf 7315365901) (lf 85767544750108) (lf 7315365901) (lf 7315365901)) (node (lf 1567320846287667228) (lf 1062957277017636932) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 8657969217) (lf 8117414150532183326740) (lf 8657969217) (lf 8657969217))) (node (node (lf 5570207763) (lf 119859854393422) (lf 5570207763) (lf 5570207763)) (node (lf 94905178124558541550665770) (lf 864793387868880954) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7449927719) (lf 990866690986508296) (lf 7449927719) (lf 7449927719)) (node (lf 3408175) (lf 108856349229092) (lf 3408175) (lf 3408175))) (node (node (lf 972865490711117960) (lf 102262098051088) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1728707) (lf 7516880974) (lf 1728707) (lf 1728707)) (node (lf 16846315731) (lf 8707908112678497615880) (lf 16846315731) (lf 16846315731)) (node (lf 3391835) (lf 9002956955159259398182) (lf 3391835) (lf 3391835))) (node (node (lf 1319055) (lf 9297996766251510611992) (lf 1319055) (lf 1319055)) (node (lf 120410953375891) (lf 945837291984273428) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980598971) (lf 9002857861673805905932) (lf 16980598971) (lf 16980598971)) (node (lf 105564055535632) (lf 1062952873400696888) (lf 105564055535632) (lf 105564055535632)))) (node (node (node (lf 79791760533807327459983364) (lf 100066497511478) (lf 8560199086184591867974) (lf 79791760533807327459983364)) (node (lf 96218744414351) (lf 837765193034842158) (lf 96218744414351) (lf 96218744414351)) (node (lf 1777825) (lf 1098989367538212938) (lf 1777825) (lf 1777825)) (node (lf 3350935) (lf 9002902902068126203924) (lf 3350935) (lf 3350935))) (node (node (lf 10182728842672787832836) (lf 1135024766928781398) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9224227823600260169882) (lf 1135009369000935482) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 13282196226605860044900) (lf 8560054936911655288840) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3473723) (lf 1098981670956531748) (lf 3473723) (lf 3473723))) (node (node (lf 8043618171440365453450) (lf 138546787188752) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 98531217821735768159698950) (lf 1117012562409291866) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139104933028069) (lf 801717702841630732) (lf 139104933028069) (lf 139104933028069)) (node (lf 3211625) (lf 1098971775351849002) (lf 3211625) (lf 3211625))) (node (node (lf 12953329817) (lf 963853888912998424) (lf 12953329817) (lf 12953329817)) (node (lf 12544308438262509879316) (lf 108858027065380) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 114852565098911132447113276) (lf 1062968268711362572) (lf 114852565098911132447113276) (lf 114852565098911132447113276)) (node (lf 138549404860432) (lf 118761349333048) (lf 138549404860432) (lf 138549404860432)))))) (node (node (node (node (node (lf 286725) (lf 878297595049787416) (lf 120960775323704) (lf 286725)) (node (lf 352291) (lf 963853888913047576) (lf 352291) (lf 352291)) (node (lf 12618104422856248573974) (lf 127556167467044) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139105067180221) (lf 8707908114877520871436) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10268778629) (lf 100066497790006) (lf 1044953874094161990) (lf 10268778629)) (node (lf 1466419) (lf 9150422825756193669166) (lf 1466419) (lf 1466419)) (node (lf 876645) (lf 127557845188703) (lf 876645) (lf 876645)) (node (lf 3178765) (lf 8707809040083765051412) (lf 3178765) (lf 3178765))) (node (node (lf 10182981046451145187332) (lf 136350381572208) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 4094124061) (lf 9298276008120105762874) (lf 4094124061) (lf 4094124061)) (node (lf 136355080093924) (lf 9002812823478508863496) (lf 136355080093924) (lf 136355080093924)) (node (lf 3408193) (lf 1044942872669356068) (lf 3408193) (lf 3408193))) (node (node (lf 51131384569877) (lf 136347495546896) (lf 51131384569877) (lf 51131384569877)) (node (lf 1035945575395639430) (lf 105012487553032) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2023543) (lf 945832893064970252) (lf 2023543) (lf 2023543)) (node (lf 3441009) (lf 8560136020396645777450) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1335435) (lf 1135014318682636312) (lf 9002893916859104002108) (lf 1335435)) (node (lf 127005875364007) (lf 9297942725255005323292) (lf 127005875364007) (lf 127005875364007)) (node (lf 136903762043033) (lf 1062954526560845862) (lf 136903762043033) (lf 136903762043033)) (node (lf 9445872510601273245884) (lf 7748380189865518874644) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 7453250302387237781643) (lf 107215269199936) (lf 1062968273408983122) (lf 7453250302387237781643)) (node (lf 16376103090) (lf 9298122879135705120814) (lf 16376103090) (lf 16376103090)) (node (lf 1925315) (lf 6272523563778688778248) (lf 1925315) (lf 1925315)) (node (lf 3391773) (lf 891803990382395428) (lf 3391773) (lf 3391773))) (node (node (lf 12282175639) (lf 837755296490422288) (lf 12282175639) (lf 12282175639)) (node (lf 16980091037) (lf 1116998268757901376) (lf 16980091037) (lf 16980091037)) (node (lf 16980484331) (lf 7305793433487435923464) (lf 16980484331) (lf 16980484331)) (node (lf 3342663) (lf 127557845188644) (lf 3342663) (lf 3342663))) (node (node (lf 121506840682645) (lf 6862891440528599253016) (lf 121506840682645) (lf 121506840682645)) (node (lf 1663173) (lf 666609717040283660) (lf 1663173) (lf 1663173)) (node (lf 66528440393785) (lf 7748398199865981878284) (lf 66528440393785) (lf 66528440393785)) (node (lf 3187075) (lf 9003001993354556440618) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9463472261) (lf 963877533110681628) (lf 8707854098070271393852) (lf 9463472261)) (node (lf 1053944578863022218) (lf 864776895597117468) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1126020867820175514) (lf 909830485197799484) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 2056383) (lf 891794094777892884) (lf 2056383) (lf 2056383))) (node (node (lf 11745222791) (lf 117660831105096) (lf 11745222791) (lf 11745222791)) (node (lf 1107989974220062870) (lf 100063074910262) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15906709733) (lf 8707529810309797806088) (lf 15906709733) (lf 15906709733)) (node (lf 3162407) (lf 882803388063301668) (lf 3162407) (lf 3162407))) (node (node (lf 84122774184073) (lf 100060390408208) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559201) (lf 138546787287112) (lf 12953559201) (lf 12953559201)) (node (lf 1657395039200706664) (lf 972892977360420872) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3539279) (lf 7231970444888118886438) (lf 3539279) (lf 3539279))) (node (node (lf 778273) (lf 819738699897421848) (lf 778273) (lf 778273)) (node (lf 61028197556295) (lf 1044940126306500620) (lf 61028197556295) (lf 61028197556295)) (node (lf 1153058410315284696) (lf 945832893065134092) (lf 1153058410315284696) (lf 1153058410315284696)) (node (lf 13086818339) (lf 9002956961756329164850) (lf 13086818339) (lf 13086818339)))) (node (node (node (lf 13355835527) (lf 107214061338670) (lf 9002956971651933814852) (lf 13355835527)) (node (lf 25841409253391) (lf 1134992876326469660) (lf 25841409253391) (lf 25841409253391)) (node (lf 139103053766813) (lf 118760544133190) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249018049) (lf 7748515297854340235284) (lf 17249018049) (lf 17249018049))) (node (node (lf 12013707411) (lf 138551552344142) (lf 12013707411) (lf 12013707411)) (node (lf 138001394393267) (lf 9298023806540972556346) (lf 138001394393267) (lf 138001394393267)) (node (lf 15638257831) (lf 7231871349203642138632) (lf 15638257831) (lf 15638257831)) (node (lf 3162419) (lf 127550328602660) (lf 3162419) (lf 3162419))) (node (node (lf 3959644171) (lf 105558753935376) (lf 3959644171) (lf 3959644171)) (node (lf 11953940559313576148996) (lf 1135026961187029070) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 68727597867109) (lf 666609714423037964) (lf 68727597867109) (lf 68727597867109)) (node (lf 3244381) (lf 801734195918815274) (lf 3244381) (lf 3244381))) (node (node (lf 855771900466610318) (lf 8043645190834743672856) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 8929206034056095482002) (lf 1098983322371915796) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846119099) (lf 8707745985290935238668) (lf 16846119099) (lf 16846119099)) (node (lf 13086867472) (lf 1044942872669356088) (lf 13086867472) (lf 13086867472))))) (node (node (node (node (lf 286739) (lf 878307490654584856) (lf 1044956066809086008) (lf 286739)) (node (lf 1466531) (lf 963853890657894424) (lf 1466531) (lf 1466531)) (node (lf 119311441649815) (lf 134148203995172) (lf 119311441649815) (lf 119311441649815)) (node (lf 141304224719037) (lf 801722100888141844) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 2885787659) (lf 864793393975787578) (lf 9003002008747719229510) (lf 2885787659)) (node (lf 12550856883) (lf 95663149350958) (lf 12550856883) (lf 12550856883)) (node (lf 942187) (lf 1044956066809110620) (lf 942187) (lf 942187)) (node (lf 3457297) (lf 1098997066267262996) (lf 3457297) (lf 3457297))) (node (node (lf 86321931657349) (lf 1135043458626453624) (lf 86321931657349) (lf 86321931657349)) (node (lf 8389140541) (lf 981890277923422272) (lf 8389140541) (lf 8389140541)) (node (lf 16040960235) (lf 118756383064072) (lf 16040960235) (lf 16040960235)) (node (lf 3522881) (lf 990900775847247908) (lf 3522881) (lf 3522881))) (node (node (lf 85837127663781805736280084) (lf 7516880912) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 57729259986953) (lf 860280996443275272) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986667575) (lf 1062926485121433612) (lf 7986667575) (lf 7986667575)) (node (lf 3539313) (lf 8560172049193664806954) (lf 3539313) (lf 3539313)))) (node (node (node (lf 7158066364012550996100) (lf 837759151358033948) (lf 9002902924058358759484) (lf 7158066364012550996100)) (node (lf 15637733513) (lf 819740899725983772) (lf 15637733513) (lf 15637733513)) (node (lf 51133398278219) (lf 882810541734133802) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056863) (lf 6936741465019331723284) (lf 1056863) (lf 1056863))) (node (node (lf 1140957189) (lf 963875884313002048) (lf 9003002015344788996178) (lf 1140957189)) (node (lf 31339772796967) (lf 7084387493895012302902) (lf 31339772796967) (lf 31339772796967)) (node (lf 8929278100447367282850) (lf 7231754255613330292744) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522845) (lf 93462246801444) (lf 3522845) (lf 3522845))) (node (node (lf 12282159239) (lf 85769423388688) (lf 12282159239) (lf 12282159239)) (node (lf 516151) (lf 981890279399964736) (lf 516151) (lf 516151)) (node (lf 7584211023) (lf 8117450172732132589576) (lf 7584211023) (lf 7584211023)) (node (lf 3539273) (lf 1062970465587003428) (lf 3539273) (lf 3539273))) (node (node (lf 121506572181645) (lf 702645110390882328) (lf 121506572181645) (lf 121506572181645)) (node (lf 14832722117) (lf 747674510333100044) (lf 14832722117) (lf 14832722117)) (node (lf 70926621024313) (lf 8707628891700623392780) (lf 70926621024313) (lf 70926621024313)) (node (lf 3416479) (lf 118759201636402) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221601413) (lf 107212853608476) (lf 7453376426261984362564) (lf 13221601413)) (node (lf 7315218469) (lf 9150449837458353291292) (lf 7315218469) (lf 7315218469)) (node (lf 51133398294557) (lf 891820484734795844) (lf 51133398294557) (lf 51133398294557)) (node (lf 1153058960071049406) (lf 1044916484390191124) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 10035172900632860393480) (lf 136352529055816) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 66524279136281) (lf 1116992771199713334) (lf 66524279136281) (lf 66524279136281)) (node (lf 15906676933) (lf 801715503818375176) (lf 15906676933) (lf 15906676933)) (node (lf 3309863) (lf 118759201587236) (lf 3309863) (lf 3309863))) (node (node (lf 119307817394325) (lf 100063074762768) (lf 119307817394325) (lf 119307817394325)) (node (lf 565315) (lf 119854284357704) (lf 565315) (lf 565315)) (node (lf 7718199347) (lf 990910674404868104) (lf 7718199347) (lf 7718199347)) (node (lf 3424597) (lf 7748515307749944885286) (lf 3424597) (lf 3424597))) (node (node (lf 188431) (lf 9297978751853001097240) (lf 188431) (lf 188431)) (node (lf 12322920488879339913230) (lf 1098955282677751820) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 2056315) (lf 1062926485121597452) (lf 2056315) (lf 2056315)) (node (lf 107212852920336) (lf 9003001997752602951730) (lf 107212852920336) (lf 107212852920336)))) (node (node (node (lf 7305658333200028598407) (lf 1116988376039227438) (lf 1098997069488488516) (lf 7305658333200028598407)) (node (lf 11142328850567594819598) (lf 963856089681149980) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16980353181) (lf 1062958370959122502) (lf 16980353181) (lf 16980353181)) (node (lf 3195139) (lf 8707745989688981749780) (lf 3195139) (lf 3195139))) (node (node (lf 12013756563) (lf 13087146068) (lf 12013756563) (lf 12013756563)) (node (lf 138001260109995) (lf 1135009369000837178) (lf 138001260109995) (lf 138001260109995)) (node (lf 16577781927) (lf 9002758780282980319240) (lf 16577781927) (lf 16577781927)) (node (lf 3424567) (lf 891816085010481188) (lf 3424567) (lf 3424567))) (node (node (lf 12550643867) (lf 1135012667535654928) (lf 12550643867) (lf 12550643867)) (node (lf 125357547602052) (lf 1117010363385823316) (lf 125357547602052) (lf 125357547602052)) (node (lf 13724936103172250681428) (lf 7748299120674179547148) (lf 13724936103172250681428) (lf 13724936103172250681428)) (node (lf 3514795) (lf 846770192461004842) (lf 3514795) (lf 3514795))) (node (node (lf 4362346525) (lf 83568118792216) (lf 4362346525) (lf 4362346525)) (node (lf 64327135158341) (lf 93464864047140) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727732019293) (lf 8707754992490189996044) (lf 68727732019293) (lf 68727732019293)) (node (lf 117660831105040) (lf 118760543928376) (lf 117660831105040) (lf 117660831105040))))) (node (node (node (node (lf 1204357) (lf 107212584894488) (lf 1099005860212703288) (lf 1204357)) (node (lf 10847144912193109418018) (lf 1134990677303492632) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 135804116066455) (lf 860290894061338662) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664527037) (lf 891794094777729044) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10403029131) (lf 963877535123947578) (lf 1044953874362597450) (lf 10403029131)) (node (lf 16308986035) (lf 95663149400110) (lf 16308986035) (lf 16308986035)) (node (lf 1990885) (lf 1062977068226936936) (lf 1990885) (lf 1990885)) (node (lf 3277077) (lf 8707908119275567382548) (lf 3277077) (lf 3277077))) (node (node (lf 702645114753925252) (lf 83567715745808) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 106115557187741) (lf 105558754050112) (lf 106115557187741) (lf 106115557187741)) (node (lf 16040943787) (lf 7231970428395444469768) (lf 16040943787) (lf 16040943787)) (node (lf 3227973) (lf 118760812396580) (lf 3227973) (lf 3227973))) (node (node (lf 86322065875085) (lf 1117010363385823248) (lf 86322065875085) (lf 86322065875085)) (node (lf 1663051) (lf 891787499385962504) (lf 1663051) (lf 1663051)) (node (lf 16712130743) (lf 7231871351402665394188) (lf 16712130743) (lf 16712130743)) (node (lf 3309941) (lf 8560181056392919564330) (lf 3309941) (lf 3309941)))) (node (node (node (lf 2483101701) (lf 85766739091484) (lf 8560235109484052758588) (lf 2483101701)) (node (lf 3959808043) (lf 837755297430192156) (lf 3959808043) (lf 3959808043)) (node (lf 138003542139091) (lf 1062954526829281322) (lf 138003542139091) (lf 138003542139091)) (node (lf 974959) (lf 8117333085738890510356) (lf 974959) (lf 974959))) (node (node (lf 10537246853) (lf 107215269527616) (lf 1062970472834891868) (lf 10537246853)) (node (lf 93696104730989123407757334) (lf 864791188845625398) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7047258181) (lf 8707493781512778776584) (lf 7047258181) (lf 7047258181)) (node (lf 3473695) (lf 945849385739436068) (lf 3473695) (lf 3473695))) (node (node (lf 1253401) (lf 95662343831568) (lf 1253401) (lf 1253401)) (node (lf 1564855) (lf 5637783624) (lf 1564855) (lf 1564855)) (node (lf 16040911023) (lf 7453376393276635529224) (lf 16040911023) (lf 16040911023)) (node (lf 3260747) (lf 1099008059235991588) (lf 3260747) (lf 3260747))) (node (node (lf 8117288054694580748428) (lf 6862972505321892069400) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1941701) (lf 846753702135431180) (lf 1941701) (lf 1941701)) (node (lf 136905775554793) (lf 7231925394598193938444) (lf 136905775554793) (lf 136905775554793)) (node (lf 3539325) (lf 972885283597484082) (lf 3539325) (lf 3539325)))) (node (node (node (lf 2617319431) (lf 819750800632234030) (lf 8560181070686570725444) (lf 2617319431)) (node (lf 4093943821) (lf 85769423749148) (lf 4093943821) (lf 4093943821)) (node (lf 1567303803656110108) (lf 990899676537126980) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 8658067521) (lf 7305757411287486660628) (lf 8658067521) (lf 8658067521))) (node (node (lf 1224996691971768328) (lf 13086916686) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1405189058732695576) (lf 1135007169977679926) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 7986815079) (lf 891787497707962376) (lf 7986815079) (lf 7986815079)) (node (lf 3391789) (lf 1098976173398310948) (lf 3391789) (lf 3391789))) (node (node (lf 972865490711134356) (lf 102259413696528) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1614019) (lf 1135043453861691464) (lf 1614019) (lf 1614019)) (node (lf 16443662515) (lf 8560280116893024223240) (lf 16443662515) (lf 16443662515)) (node (lf 3473751) (lf 972886382303821862) (lf 3473751) (lf 3473751))) (node (node (lf 86441664369572614215221262) (lf 837753099212242968) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 102157552558725185994768402) (lf 882786897200971796) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16980599027) (lf 8117414146134136815628) (lf 16980599027) (lf 16980599027)) (node (lf 107214597963792) (lf 891816085010481208) (lf 107214597963792) (lf 107214597963792)))) (node (node (node (lf 40133852209157) (lf 878307492667850806) (lf 9003056050843736145988) (lf 40133852209157)) (node (lf 11745419407) (lf 819750795330633774) (lf 11745419407) (lf 11745419407)) (node (lf 1810649) (lf 990902975072010314) (lf 1810649) (lf 1810649)) (node (lf 3293443) (lf 8117459186528457113620) (lf 3293443) (lf 3293443))) (node (node (lf 1220629) (lf 117658683834454) (lf 1220629) (lf 1220629)) (node (lf 9224227824150620029098) (lf 1135009369000886330) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 66528037642343) (lf 7231889363602151653384) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326265) (lf 990895278289027108) (lf 3326265) (lf 3326265))) (node (node (lf 12550627467) (lf 119852807815184) (lf 12550627467) (lf 12550627467)) (node (lf 98530627489893313900199942) (lf 138546787516500) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 139104933028083) (lf 9002677717688710758412) (lf 139104933028083) (lf 139104933028083)) (node (lf 3309923) (lf 990885382684344362) (lf 3309923) (lf 3309923))) (node (node (lf 10805813401) (lf 1116976278525247512) (lf 10805813401) (lf 10805813401)) (node (lf 51132995510293) (lf 107764957872164) (lf 51132995510293) (lf 51132995510293)) (node (lf 114852675792889672658419772) (lf 9002956940865608237068) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (node (lf 13087146000) (lf 1098987168514752568) (lf 13087146000) (lf 13087146000))))) (node (node (node (node (lf 1204359) (lf 981891931351760920) (lf 972885284268572732) (lf 1204359)) (node (lf 11745419399) (lf 783712102304301084) (lf 11745419399) (lf 11745419399)) (node (lf 1108004270018969750) (lf 118758396649510) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 9445872513900345131196) (lf 1044916484390027284) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 13624270987) (lf 1135009371618508858) (lf 9003056054142271029322) (lf 13624270987)) (node (lf 16443220147) (lf 963865983540953134) (lf 16443220147) (lf 16443220147)) (node (lf 1990887) (lf 1099008059235991647) (lf 1990887) (lf 1990887)) (node (lf 3424537) (lf 801731996492808228) (lf 3424537) (lf 3424537))) (node (node (lf 5838675991) (lf 981868287690473488) (lf 5838675991) (lf 5838675991)) (node (lf 139100906021021) (lf 1135012667535769664) (lf 139100906021021) (lf 139100906021021)) (node (lf 9224444023324234301610) (lf 8117414143935113560072) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162439) (lf 1044950569250865188) (lf 3162439) (lf 3162439))) (node (node (lf 121506572230797) (lf 138546787516432) (lf 121506572230797) (lf 121506572230797)) (node (lf 12175328519691862294538) (lf 990866691188293640) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16577781943) (lf 765688906225369100) (lf 16577781943) (lf 16577781943)) (node (lf 3424633) (lf 990910676686569514) (lf 3424633) (lf 3424633)))) (node (node (node (lf 4630618117) (lf 107212853329948) (lf 1044953873423073340) (lf 4630618117)) (node (lf 129204361715851) (lf 837755300114546716) (lf 129204361715851) (lf 129204361715851)) (node (lf 138003407855771) (lf 103360468844600) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105583) (lf 7748434233061047418900) (lf 2105583) (lf 2105583))) (node (node (lf 3154255887) (lf 1135014321366990912) (lf 1099008065946943596) (lf 3154255887)) (node (lf 135801968320663) (lf 9150449851752004452406) (lf 135801968320663) (lf 135801968320663)) (node (lf 7315693605) (lf 7231790284410349322248) (lf 7315693605) (lf 7315693605)) (node (lf 3195173) (lf 1062942977795899428) (lf 3195173) (lf 3195173))) (node (node (lf 31338296188937) (lf 95665028186128) (lf 31338296188937) (lf 31338296188937)) (node (lf 11806492703664705601592) (lf 138546787237960) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 13577380161132323242088) (lf 8707754990291166740488) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3408207) (lf 945847186716295206) (lf 3408207) (lf 3408207))) (node (node (lf 8117414157133615890572) (lf 783709905562746904) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1941645) (lf 909804096918732812) (lf 1941645) (lf 1941645)) (node (lf 141303956283609) (lf 846753699786588172) (lf 141303956283609) (lf 141303956283609)) (node (lf 3441023) (lf 8707755013380910923826) (lf 3441023) (lf 3441023)))) (node (node (node (lf 10134560903) (lf 107214061240366) (lf 972892981386952772) (lf 10134560903)) (node (lf 1351112876378849292) (lf 963856087936253980) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 1810651) (lf 1062957271447494724) (lf 1810651) (lf 1810651)) (node (lf 17249050873) (lf 8560136008302017871892) (lf 17249050873) (lf 17249050873))) (node (node (lf 5570256915) (lf 10939662414) (lf 5570256915) (lf 5570256915)) (node (lf 94905178124558541550665754) (lf 864793388271534138) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6912794663) (lf 1044909887320260616) (lf 6912794663) (lf 6912794663)) (node (lf 3440943) (lf 111055640920100) (lf 3440943) (lf 3440943))) (node (node (lf 1269787) (lf 1116994970222805008) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 136347495596110) (lf 1613893) (lf 1613893)) (node (lf 16846315699) (lf 9003056017858387312648) (lf 16846315699) (lf 16846315699)) (node (lf 3473755) (lf 1044953871946678310) (lf 3473755) (lf 3473755))) (node (node (lf 1269911) (lf 864774696171208728) (lf 1269911) (lf 1269911)) (node (lf 1089990970954113218) (lf 118757188689940) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846315739) (lf 7305793435686459179020) (lf 16846315739) (lf 16846315739)) (node (lf 107215269134352) (lf 891820483057057848) (lf 107215269134352) (lf 107215269134352)))) (node (node (node (lf 9740205138888510980100) (lf 107214598160438) (lf 972892981521170502) (lf 9740205138888510980100)) (node (lf 131403384971431) (lf 837765193437495342) (lf 131403384971431) (lf 131403384971431)) (node (lf 17248755873) (lf 990907373118521426) (lf 17248755873) (lf 17248755873)) (node (lf 3211529) (lf 9002920916466635718676) (lf 3211529) (lf 3211529))) (node (node (lf 83418980732527781374738436) (lf 119857707090010) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1548349) (lf 9298122885732774887482) (lf 1548349) (lf 1548349)) (node (lf 13282160193960349040712) (lf 8707628889501600137224) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3506491) (lf 891820483057057828) (lf 3506491) (lf 3506491))) (node (node (lf 1286173) (lf 5637783568) (lf 1286173) (lf 1286173)) (node (lf 127008023044231) (lf 1135043453861691504) (lf 127008023044231) (lf 127008023044231)) (node (lf 16980582645) (lf 76969572335628) (lf 16980582645) (lf 16980582645)) (node (lf 3309929) (lf 7231970447087142141994) (lf 3309929) (lf 3309929))) (node (node (lf 1319065) (lf 981868287690915864) (lf 1319065) (lf 1319065)) (node (lf 12544308438262509764628) (lf 111057050353700) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 114852675792886373586534460) (lf 1098997065730392076) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (node (lf 138551552344080) (lf 990907372917112888) (lf 138551552344080) (lf 138551552344080)))))))
set_option maxRecDepth 524288 in
private def p31912 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d741f88f54a077398c81d83f1204d0f8e07983e2a2f7013487d42f9866a0be28bcc1d903be05528bbd16903ee077c0dc517581d20f928b9cf1b07d23c0a8b8c29b005e08ec0bb82faa2df18fc2878622a2db13bc275864e85170824145516b87e234b28b4c1f702a9459e183830d15c945961ae80e907c540d61f89034a2c7177417c5161a2be38641f48e1ca2bf0fdc1f88f1ca2bb198c1a5515b86ba0f8a3bfc4d900b21404040877f0d071db4341515986b213941c250ef866607f4191834a8db743bc36d5157817e09ba17dc33505f545560b781baa2a714740528246a2a312dc28050878a6e14d42574365869e0d92835d08720d60e3c829508787220e34843514f9b9204f46b8514d8c8618ec2e5514b8caa17e28a4c1290839451e01f9145897a0daa38dc76d0e35450e0ec81df02b51a663b686988cf30d3c0c291090cf2450638e869b8e061a6a6adcd491ab60fbc6974757866619a4100834a8e8711cc39e87430f761e2c344875701a6070c203513f8a620cc405f826ca27b1eb43d78784a27714c42928542a273195c1a05137a232197c32746e78f4e1b9a0aec15d098612fc83c415d9e1212ec785415982b2076c0ae513581e60f9a15ac32f056944ce1d78714a26300e41b3512ba1ba00bc0b581e6a24f1eec36d46a78f5e1a9a891c12902b5446e877873ca23317642eb84aea22b072c0694f418bb6119c31147318a62151233fc04d01c600ba0dfc5d502d20b7a0dec1bd03b206fa33cc3fb01b60412108c4b9042119d626f805b06f519b603f85cd8d7e0ebe3d4867e81cb0ebc07290090992403436186790e363d047ec85cd1f5e153435e866d0e621b9c2658fe3098e402c1a78ee3008a080c258849b0932125c24a836706d644cc88d83ef0cea3ff47fc83e50a1610b41cf800d01260a347ba82d9048d3d0607290091dc6131c89545cd81ca40242658fe309920d3c8069109053a392a1d7c0e52012132c8938fe281cb13d41d782331dc61734267900b09361254127911501ca3dd22e6c3af1a1e3f8c1c88ee3040644647a08ff906a612c489a83668b93173431e85c8a23300dc7714f419e820e9c7f1510d840608427a0d12306be13d41d584d298831d443dd869c8ceb0fec1fa83ef1c96401c7fe80e90ce91c7e00387128ceb126424b83ef22310ebe33a900b0962448c80683af099e3f8c88d871f0e3619e43618ee3040644c410846758cea3b8a38fc34f06ce00fc6e4809722191b1e24c8493070919d688a83afa2464034258849b09321b1c7718203226e3f8c267804b201600bc6208e4b008244ec1158f4109b61c7c35e86c10cda19d43b887952272401c1d783530a16124289dc54b0a9a3ff40798faea27317c41fc8572875f0ebc7fc4c419dc644dc7f1804b099e402c12d8dc904b231047ec5127a24e3b8a89bcee3008a0d3c1019123201a12c489b80491c9644d488451379dc6011410186c722464034258849b093200bc89991358e3619e43618210a2670d3c884836b1c960fbc0748ffca25f07dc0ab4c41835a02e2363c6c71dc600f46e4912f18823f62898c4cf1dc601147f1512f8d8e3b8c0228fe3099e44ae12c900aa23b02e40cb81a303cd1b1e363911d1dc5310602f805d00263104895512d835202e2895c0b9224b06a40ce81e6a23b01847a0820522491c7e10284b122391b1e771801f00aa018c7f7871f1fc6133c80586c72253093c7ba471f8d8619e438d86bd0cda1c7c26c8351224640342588499092e0e2c1bd836908020fbc1f18ffc8d8f125424d80631fde13640308f410d7a19b43638055040a08641328244a24712c42688ee31fc60d3c022912322521b0c33c871b06cd44a677184d11fc6449e0228203224b12c4108512389a23f8c24c849307160e447f78d0f00c60e12890c6750f2a15ca88fc5a102660b1288ec2111dc5443e04b910ea237447488d8feea23b00a4249801d0709446e1c59009098e3b8c88a900aa2333ff421a83e4a22f1cc43d38712a22b093c12d8f7501323722889c25b1b914446014801506dd443e00e8015012a442c044510d869e44247258025002a31041b1836707ea00fc01c90071b92343c0d78095022e442e0a6814703cd4426260804307f60daa883c3f301ba0412882c5a102661072881c6c10d2f1e0434b51018b6e16f432750ff8b6a43f6350876f0f4543ee04c80b8a1f3141c87bc5bb0b86193a87ac5e505ed0396138824481c7039407181e6a1d3136c000850121d21b1a313c2531d751896312863b0c4d1b4609381548cfb19f436850f38d9e1c963b68724a1e318e42a287b921df1eec3c150ed8f4e1cc2003c66d0e3d0006003800109b60862875c71f21d31e9c3bd477d8e421cca37bc67d0ded1d3633a874c8ce319c43be46eb8cea1baa390c6710e411b2636487a90dd1439e1ab836ea1cb19542a250e38f521b2239cc6790e7143863d386c68da71e6c36950df89b61402347c78b0d1d43760968131005d436e097812b005d43660928123005d435e05f80d483a7074c0e585d305c217ec86ac6f90f761eaa1a1c32b0685434e05880ce84fb082c13e8240a1a33f8c1f48ffca19f076c0ef81baa19b0fd41f49004a1970e2c1c88d3aa193190431d816f05f1431e032806903cd32868638ca1006600dc6b14ca1a18e32e401e8ca0a18f00d401d80411945) (ReplayFast.packedGroup 6 0x14748e85243a2721eb2920c343032248fe356870ca47b0304069523ba3f20da290ac161242948e60b5816d005d48561859214a46f04740a2472f8d261cba91ac55522c91ade34786b68e7f1d7439f52338f06150a918c63d0c86188a917c6610bba188a916c5990c9d48ae29983cca453178417c92278ab6193a912c53304d9488e0fc9154a443140433886bea43f176c2308622a43b02fc29887c2a37f0c448df521b817e034a90cc2c70c920a0290bc161242b174c17052138a26090a908c4d121cd483e32b83430bf648363ca8706a417043c084802ea41308dc17052078eaa101a891c4252245481603c80d4a40703dc0a05201872e0f328ffc0b123ed475632e91d4a3fb1a7c34651fba21a47e6362871ca3ef02fc11b80d3227e47d68938688a3e707fc24151f186821a840a251efa1b60b1a8f6c0c3079d47ae0f680b1017e14c432a91e98a4a1f0a8f3c5e70891479607d8142a3c70dcc8f0c58f23bf048420351dd824e0b128d8c52f2361476e06083cf071e15128ecc0bf23af0d0c8d980d2a3ab46dc8e9d1a90a8547460bd8446a39f17ec8e6c6af0f6d472e0b485d505c147266d4825b1f45471e0c89157a2ae034a8e2c127058d445688a8190a38746cc1a151c1823e05128dfc657068546f60b88446a37714bc1e651a38ba61eb429882370f06449c37c91a304d9074e2e985fb03a61eac893826ca37305ec2f384468a8f03ec0c745418a8e18b42a051b783de46d632e8342a3671a4438651b181820f328d7c7890a8946b629791ab86e60f3a8d4c70f0f1d469e02d866b0e251a86350870ca34b0dcc1c951a383960b828d0c1630ba2467e1e98432a33b1f0406a519b8e7a1a228ccc53304dd461606a87c10a8946060c8917181ae455e34786aaa28b1d3438c513b8ba210ca89cd13d0bf544c60f2815aa25b005c8ad511d823e050a86bc05d00be079a869c6770d711f160eb87788f87034c2a187c18d261e3a3dfc0c101a91eee1079170831b07b40c647af809a44723bfc38f0efd1eb632a913a8f5307b486947a788e246123d0c20b23011e6e19891568f170cac89c476f869e45123b6c34f226119e602186788423080c1084761808e44b21a2c32b068909b6198826c8473081c11c43a186a60e82388c1f521ad0dd61a8837486f70d441bd42b7865e0ada10dc2050435085e10282168433081410c4215840a0852137c33104dd09a61988268873b0d4c1ce42dd865a0b72135c33104d50a36104828c85130824144434186560d0219fc32b067d0cf6195833c86cf0d3c1b34363869e0d8a1b5c34f06d50dde1a8837686f30d441bc437d86a20df21eac35507a90f6e1aa83da87af0d541eb43cd88ea0f3235ac7110d691c3e388870e8e031c4438046e58e221b92351c7110d451a4e388869283af1dbc0eb46ad8ede1ab23a2c76f0e891cb63b787608d231dbc34847038ede1cb2350c76f0d41004638180108d8b1c0c36246858e061a1233bc76d0ced1e263c587888dc31e2c370474f8f421d3a3aac7a10ea91cae3d0872a8f2b1ebc3d6475d8f5e1d7237dc7af0df51b5e3d786d68eeb1eec3ba467b8f7619ea3adc7bb0eb51d463dd87508e7b1eec39e46f98f761be23c0c7810f291da63c087688deb1e0437a47678f361d9a39ac79b0e691bce3d486f28ee31e9c3b8466b8f4e19aa3a4c7a70e9118e63e086388f7b1f1431c47b98f7a18e23bcc7c30c711dde3df86388eeb1ee431c44918eea12423b9c77309211dc63b884908d771de424846b98eee12420ebc6b903ad1ade35b81d68d6b1aec0eb46b18d6a075a33dc6b103ad004633d80108cef19dc00846738ce60042337c66f002119ae335801085b70cb416d42df865a0b7a170c32d05c110ce2388432880b11cc202440388e6100a203c473080d0f2e23a83ca879f11d41e7439b86a60e6a1cfc353073d0e661a9839887b30d541ec5193841a464a8b0c33522c10dbe1ab836ea2bb0ccc8ae516f8c8a45ba8b1c33522c545d61ae9174a26b158489a5109869e4422363c0630d8d06fe19681be8ceb0d4433a51978996439a87ac33521e90a0619c8280848308341204245841a0912121c20d04850e961ad83a485870cdc16142c7866e0b1a164c33705910f7e1ae83de85fb0cd417e42f7866a0bda17ac33505e908a61058228848f0834123427d813a09f21f3c35d07cd0f861ae83e0870f0d641c342c1866e0b02162c33705890a6e107829a84930834124438586b20e121c0c35907010e0e1ac838287cb0d741f2434b86660d2a1c4c3590711454e1069152a23f0cdc88f469f8f421a7a359c6b303ad465602183688de31bc43acc76f0eb11bbe3d086ee9c5701940f34e279c4e38aa8c9c273013a09123cbc6990f2d464627784e70b890e2603684f10711463e10785dd0bae0a6a8c6c0c7018a00ba1b4c34f06d1462e19b8597024e0b127a7cf4f07e60fbc7344f4f9d020fec82f43e386ba0f8a713d18b1c4e0fec7a7518b87e60fbc712518982c2063a8c3c3f320c11abe38886aea30b05a42ea83d3086545862ee82f6831b02c488a818c9e0b45847808e1507da3c121b7c04b06dd460e19b812705811e7e3d0879e965f2c9459583d3165d46061388242a2ff3a5483983f1215d45f631e86430c393d761a78043020645041b443e38ac20f8a7aad167149e0c045204e2b9c56)) (q (ReplayFast.packedGroup 6 0x12942c24c2f8d2e1c641b54c2b842e3076246828a98270c2c5704c0b8cd61a525fbc13d07223d725f9c71d0d8a2fa6022910c95770b3c1688aba979713942834bc7898e141a03dc057027a01ea5dcc17f01712ec660987989753011460e4b9580e208ca5c8d2f90d852e3e00b801f01112e1e1f8836a97030244217839e87872e045c383c3260a2e3c5c8824d04b60edc61b4b9187864c145c38bb1049e0edc5e54b8f87722e061e18b91172a2e041e19305170e09345c74b95970e2e441e19305172a2f1c25c8bf717512e565dc824d185d2e461e1822b17222fcc1e18b87178e12e45f48b9506ce2fde38e86c517222e1c1088bc697e70f0c9828b87185e093c1df8c5c970308ac5c04b91878608ac5c38037007a01145c883b917012f1e6158bc717e60efc64b4bf3970e30ac1e1824f17e52f1e6158bc7170e30ac1e1824d17e74c1461a4bed81220e725d4cb87006e31ac1b34b87878608ac5f98bed170e00cc5d44bf3a5fe2fb49878bf697db2fb45f98bf787722fda5fdc4d909fd2fb65fd8ba918164c1c12a8beca60f4c141e14c0780c24bea5fdcbf3076e2fda3bec77d07392fce6158c07096e0f0c5f4822b172a0d9c38a86710e3a1a1419b833317f62e1c5f9805909b24b64977930705a22ada635cc2b07862fa41c8838d18d54c4e2aa915aa62344348fcd1f906cd4c3e0228039170d4c3655b82cf16254c2e2e08506a6130e34977530780721c7438a86850ce202041679150972b0e2c1c88b94a60b0cd419b8339175b090c5d68240a6071a0c9775301854e06c408b52ff84560f0a97ec0e705354bee0248151011143f687e8142a5e3133430a8584a59f0114967910ca5df016404045cd808204f42e652cf8d7e19c496c523ba47644325c7c22b171d48fe38e86c50421488601b8210985708b41e14c278a1a0e72610c4b92442084260cc4750186075a608c7210cdd244e48982cd12292fa619b833917a713c40368228975b127400e822887872fa45e98bad0786306412d83b7184d2f4e1e183b918310f0e6088c2107862f4c91f83f518560a8c977523f97d247ee02284c5183b47ec1b54c138d8a44325c5d23f031d0dd626c83748787304c1e18c2b07f630641fc92ce8787304c60e8be900822e2c6088c2107ee30641e186c30d3203f40c283b917594b9e2048c1780c60e1a60ac0930a1a0e7a5c5cc13182a04f45c592cd18320fdc60b52c986060c4457e4c139826305e6108c1197d20cd419992e72592305c608824f049a309c5d6861b03660ca2609cbe900824bec61584c3221a4bec6158c1317d2130c60e80410d861b0434c878125e14bee60e8be900824bf45c592fb18320f0c3618699020604f460a43c397d2010497f8be9097e309c9648c11049a0f0a97fd10d17d14bee5f4804125f54bf65f48041259a306497dc4c525f61b0c88652fb97d2131402092f98e360daa978c1050ae617ac97852f78d821e042b652c997d24ba497292c8a5e305fc19a8333030e4bc21e1c3c317594bd62aa8584a5e30ca460b4c138a9a4bc46094c1d81ba036c60e8c13066a0cdc979c0f30ac20a6a978c335066e15242a5829b01e63072977d2e7182d4bb60289196a5cf2fa412c824b25cd4bae59982cf15794ba619a833925c14b9e6138c1125cb0cd419c92128ddb153406d92e505161bb437386990f22040c1688570a5cb0b3416592e382061e5c2b852cba5964432970c09904814b7e1c784d900b20dea96ec04102064b6e881910ca5b30e2c26c9150a5af0ce41998284a5ab10248b252d388124b462728386a59f0ed461052cd89a20dba965c5710f021b02964cc2704b62eb2963c4cb06dd4b162aa9174a58714c42a152c1865a174c3ba52bf8cba475e0fa91d6a44f157c91352bd8ba617ea14cc29901ea155415452bb83fe04a4241863d083d4ae62c485b0a457030c91552b7806e130c2e6c0810b9a443295ac17b0bce1112959c6650b8d4ac633292aaa55f46cc1a252ad82c2174c16f52ab83f6120a15bc58f02420ada90bc313046e485a954c11f0b1210128e7c30b239d4a9e86d802f05220b12952c52f0a8519fe04c820d0cfd2ace55884fb15654a8e167811d0b160ada950c187031235c294fc13308414a7607880ed03cd4a6e0dd915502da091a94cc049022d452e2e8844d22954a5e19a816f03cd4a560b782faa46f01e491b515d83f24572949c21d0501498e0909262a39708dc8e552918a0e08ca947c2e1251b0d0c945c6fb0e0d49469288366a513144c122528782de458a942c15104654a0e23681fb22a949662ea9258a4671dd4919511583da1a443569114a5030e941e2527f8d6e034a93ec047017145c68b8818aa4f7015c10d527980f2051293bc51b048d49d62e885faa4e7190c2cd85a122ca1112938c049011149be09582c0a4db04cc20f526b8252107a934c0c1017e2a6a0e9c23703a5499e1ae835b0885496611b913f24b20b82932c237227d498e2c782b4a4c30e8c0bc8446a4bf19540f6852524bb02c43e15207a40e1d0235ac6b50e8d466e8cd80d49603174c2e88b00a4b747340c852598df61b728e7c1610ba6473c0c852578d3e1ac292ad1cd0bf1494e02680b8a4a31404927c6710e2949363238622a4530cd4914524b8092435c01752498d3e1c241a2524789da0e1a922c17108c606ea8e8c2450482) (ReplayFast.packedGroup 6 0xa3c17c54498416083c1615447a582174c18587ab0bf11ee63ae87b8a88b392c23b8e4ca887138428354418ca615a42d9543f9cd239d41c68cc2a7a74f4c9d59122a87b087c037543b843a0a4c161441986ba0d6420c543985260b12a1bc745235950d616693baa86717540b484329e233c441c68f06a8630304903507d9a6e41f41c8904ea85f0c142e9942d8ad217e2232c465088d04b620f812d0831481e0909206a39b17e40c7d1cd031d50ae2e982dca40f0dcc2c79206a85303ec0c9542788ce46f287ed0fd0b6550961718242a8471a4437f5421804a007c064541f851e447aa0ec1330591506e0908404a8330c5414d82a8a76b13ec9da54178c7e19242e254158e4a4cb2903d207079d4ece186901e95b30b441658ad8988331040a2466f8cb24eca096c12d07c90ad608e82b4875f0ebc3375413888e11040ba915a8f3b1e543ce506b839e0f3a6a8d06b1aa13bfe1c8838f1dfd504626c8c20a81f01141b5540d85520a54194540b958e2c441668b52a813038c09a54078b160b3c2da5405a4ae050aa01c4df06f95006983910ca7ff04cc16353fd8846172a381c7030f194fee836838b21114fe67038de7071637ba9fbc037007a32da9fac38d1f2d42466ae9075071a4242996c4df26591e2e0f783110f154fce0b1925b24e94fc66a9906d071a42229f7cf53071a3d620cac2e30551064e0c981c103294fb61718328a7d72c4456382cb13e94fa65ba8b25059a2b4a9f3ca0f06e628028f8c1f323e14f5604b93d4a7cb0ef424153e3809602229f0c05f084144ce232861ca1ff05ec17e4083a266020a865c58b21fe48da64bc341192e16d26a8cd51219634b29efcd411abe0e2c69a53dd80d6103c1c353db80f2356a9ecc58b023a1f129a6c01326994f5e7998f1307163c229eac19d01711c9636787250ce94eb600a93aca7a7109493553d199c60e3478a53cf99b63c0c1c68f0c8e530dcc8d284070ea21ca29e6c63f0c92160428285c4a76b19649da53cb806a33529e4c2e9048d4f1e1b98406a78b0e3c1c89058a78716b485f53c1804a02e29dfc21d058d4ef610e91c4a777162c2da407f807201fc9dcd1330ed94ede0b782f8a76b162c9d9c53d0b6a4ec63cf8786a75f09fc29c4c0b981604129d6c01d01114eae0318384851b153406d828ca75313fc1b353a7814209125fbc4b717ed4e9628a83a48be70fb42f9523b808a48ea5c3c043170d4b3e25b92cea46f07c491b51a38612468a8ecc1f523b14e562709394a32b12dc8ca53a3807e0daa60cc33118314e860fa921aa343113c8d0536b898a4daa9c7c12f271d4e7e18691b6a62b011498a52bb884a4aea956c30b25594576190915ca37f07bc8df524583f64912891c1ff2245451e1a79146a1df198c8775367896e4d9a936c4b717d142d62d0926ca14b1384271864e856b162c15a5097a12e42d421790a4a73b421483f842f20f54e6e25084990a0d4e660358382a72f077c0ed81b6a72b143c26384aea72713a41c2539180ce079a9c7c223058d4e361fa83fb1d21498e26d8218903b07cc0a146f1880a1bc4931481b90362074257538b83de07d40f989108e971d9c3a5538987a6113c74151db8a5e0304386870b0d221d143c491db01a94e1e29286550a854e16060852f079d4e0e100866909054e062ab8584a6ff0264123537d8c7e191430e537b8bba0a3c18e82f903be0b029bcc1f9069546561c59194a6ef0bfc0da537581ba4b7296dc04125b54dce0d6917a891f10bc2478b80a6e3005c873532f835a494a965c04122191e5e37382090ee20a34284932e8be7061c2f98796a477121491d8485091a13e4965536f808a48ea9b6c09904894dae0228366a3f312e402291f904214c460229310a6d3013c873524fa49e45429b3c3910ed94d9653580b113211ade28982468d6b1adc06a43cd8d6a0f329b1c71d0d8a00fc108400f885e0d4c5c087370e721d3435c800f07b14d86289852aa6bf10bc97c535d8a264d6e26686170a551dde2d8879f0eed0de602d84df06f11e5e2a58797220d4d663aa86b0a6af445c3b753558a161d2c3a687350e320e7c001876ea6a713449a8c05121cd4486890871887cf12941f3410382061c729a7c0a50a3a0e929a6c01d01714d2e3ca85f68f2f1e5c2b95349858a0b1c1499347844a12ba912c0c324494d168a080fea1a703742a590d2a687197429781f526830d148d7d1af0e154cfe90685f8a67b03a41f0513586ba44d299dc06307054ce6330846d25554cde2f3817b05f54cd6188830b13a14cce18e916289ff493c27f5331a53a456a997c2d9048d4cb602d8218a657093467f448f891e0f62994c2e322a54c9e2158d52a64b0b8c12340df8bb61102046c35501be0234335532384e20912990c4db00ae08621cec09107394c7e26c838f00b20de21cec50b07394c7626d927a8d7719f435d531ba1c619ba98cc4772185040e34d8102a62f10042d2842aa53f168494f5283863e4a0a98ac03d006e32ba8a2d14506d54c3e886821b260f438c35f4c2b898a2fa2364c6e70d79085e61586bd221a1224242828b0d92085a615d0e10dce30aa982d1bf25ff19ec382524183de49025f9c4c517e54b6e96d8104a5f303842a783d89ebb0e440404c978e1e1e92635c65b0b661e94387834498bb196c1a24c2f985e041261bc495186b))) (q (q (ReplayFast.packedGroup 6 0x5192a96c49f0a0d54ae34880ceaa4f0dcca93552388d607ec9c1848326721994a91545589465152a91c63f016a02dc088952302ae06e40f28123024e0c6ca9590d9041a082c1408284aa571264255829b2a53161415455278e8646b2a92c52f0bf5470e8e180d6aa47077c0cb8156aa43475c4bc897112fa14942978106aa3f1f8c45392bf1199547606092beaa37124c24e852aaa33094c77c547782460d74a3b5517a7621512a8ac52f2861544ea40838907024e641c1849d00ce4a5c1238280a7e707b418980b127e54c3e165930eaa231444295537586424de2947c3230ead070618082370cba14c40e0826d038a072c94741c18dba449c37d870505c207048da522ba44a48ac8e9c7450dc5041e32e91d3067d040626283f126e90016083800502013ed606e80db1f691386270930aaa170d64a85550f948e2b7c1858b1e80f700d403d53af8a2e4ebaa74c4c529d1531e29094c6a1fb177487e492983e224a2a1dc59b28750ad616782b4a3db14cc8f653b78bc24edaa13c5db284d4ffe2d093fea50f0c7c94343cd88ea0f329f0c06327c1543615286170551542e27484aea9bb096c7574f899af63e226d0c8f912020f4c4774d7b9af63682758cf3329ba381a6bdc25d04a609646bd4da19d6236041278da09d63096c758550981420bb4077817caa0f018c9c9550589c214e2a81cef91bb209347c35501899e0dba350c1450d420cf2a7fc36b0ecf115438bc7670e2d4c462629310a9ef2a0454583031441536ea6d94f6a9fb42c41f88e98a9b7092c12b8da28ae7536c2b98e22a9b70fbc1fd8e18a3934724a6d53af89d64ebaa7dcee7049e3de2336c4b9071e016433654f99dd2373c1268f7a9d63095412e8eb0a9bf537c12a825b199917ee2fd91b4a3530fd41b54cb599620e2c65a509387220e3484945fba35217ea613c093184d53de75982511b0553d66ea8ef5049a3e0aa79c24b194d53c61fa83e91a9953be1288ccc9c3b3c7470e83f31e6153b62608f349d4f015c02c8ea6a9d7391472983ef1c9153a625e84b71e65539e25c84bf098a41d2802d4e707f60fc480254e79fd60fcc7f054e5a9ca32fc66083ef19915396a7283fb07e23532a72cd3507e634aa2b9c3f11e4515362a68572a9c71c4c876839ea9c3152c2b94f019e0238541f98f0aa9bf329c1278ca293930b344e454dd849a3ea2995ccb726563382a6dcdfd1e5209347d151c9a9b6093c8e454db9b12095475c53498c7e19249a4466d806e19b488654d99e123e441259024a9af43640ad476d9e06093c7c640838eda00e404154d584964102a69d06d29a342fc1f790a69eb3016402b8f58a99f152c2b640f38ac203caa66c041197d532e25f910ca993532412a825b1d6553266d1824f1b05531e25e815ca98b348c8258efb204a48fe01c923f26cd530e679824f19a153067b8824f1db552fea5f8a45060e2b728d7c65d235e46daa5fc30d060228daa3bd47721b12ae61678ab8a1fb0c7417d49b3859e43f24d2c9a513651bf637e86e1244952f66ec825b1df13e266ed8f89049a3beaa5dd29d07c152e61868301147d269616889a4a96f08dc91254b589f61512a59ce8307de39aaa4dc65d068921dea4d82d110ed52c60f98140a95f08dc13554ad9bca37b61c68deca89f0abc16d54398afe17129a4c57f0b8d4d1e8d491b4a2c351249a44ab5a89204cc9ff9439268d28ce8b0944f22c517ee32e8542831f174c0b0818e886717440b184510865063e0c785fa936728cc16589b293b7276c1658ab495b728641658adaa9570e346f154a983be079405390d8a94f016c10d454788a6151a394c07909f6162408f8728a94b076c24154a388c646f298cc42502ad38ae98c90be925307cc0f589288c9b0ef49c140698c9a01a4715822881e703cc1f24d159a2a0e347f55169822245a2a31c28f28c60be264bc58b059a325aa01c05b2805528602380889227528448982d1059e2512a50c96d12460b2c4a8549f8cb619644b545638526158aa4ec31127e526964d482cd1349270e4e882cd1385526e43b82cd1011526670d803d1ae1525e7f7900907163f8aa4ac4a3095214e2a49c65b06812bde1818af6a92303a408b5467860a28da64bc65b192d4bae4e682cd13d12b6656c92ea80d301a4a33548f80b2015c7ab548d96222d4c16889f48cd7036c33552a7a71e4a9aa45d0691a9e52261c69084a90f40fc80f83911a3952162649442a907132ca21548189d20e02a3cc49328f151fe010801d0026088c86d806ea8fb196c32e8b52a8f7131ca215479892a14e2a3bc4ad22b551d625e807ea8a31284a284abf96262cb458e9207157d519e32686450c7e519aa39d07321820e2c847547189f6355c846838d20e151be04b809503cd013e02780b8a8db019c1c2506b8b120dcc8358406a8d7145c12254698142079aa33d16d045151960fb811122ee06e4043808502d605b4017820f05494cce147933328c7077c1625461872232caa2fc025022d515e167945690eb512443a545d803a0e12a2dc5170485516602f8134a8af194c0f580fb0ad243f28f2c1eb23c94ede18d8297276d21de40782cf10ed51560108384a8a7127c2528538a1fb04742c590fca74f0bdc9d382f8a89f05dc12242c9a89e0b228e6c453239951462538538a89f077c17e544d8a1e14aaa25c16f0636) (ReplayFast.packedGroup 6 0x214a1e494d8926439a3cec1fb08d60004088879c8be711ac2f993830509019e03383828f4714c42d7479da72e055a3cbc1f506851d0e99f83428be717cc142474189f614c4a8b92b88e0707d432e91db06851bae84f90c1085e42c22f9c47b26e916c629885430db609ba2d7c6592969148e1ad8357094e1264258c52b0789000623581fb016e02d4a918429084a0004199866905060d2c18b8325035a067425884a1094e008c255945124ce17a4064864f03ce049c2d144b18dd612c40f3808501910a66297865909f615143c3878d0eaa54ca000d523084a10a405a80b708d607ec14281110b5e000414c95130be6148c4b3896312d2259427d83730f4639e41fc908c8a4717cc0fd80b7016a548c21482850222148c375829900020ce4212846b0cb202a4a329169064e067403881e701761c0c5848b1716322c7c27d85890ad203442d8879f0d191c0e32c852f01a21a443c68545270e13ec58a462da55e034a2f9c1fb016e02d4a918429050a044429184b100e21bac000833908d617cc1d683bf03f602dc05a952308520a140888523096208ac03880010c5a14bc37582990cb216bc19c8425015211aca32832705fe06740f380bb0e060f8c8c1874109f615143c3872b0f3e4694a1a894c8e83548416689468e07110c381897512fa25cc4bb852507a6113485647038a5e196427d85450f0e1e143958795234a0e544c58999132a4e348a546eb829612c2316c52300020a6432c9523084a11ac316898112e225fc2c484fb28ca0bfc193831b131225642b485250ba616c43ce85f68c5b148c00080b7016a548c214828502220ce423581fb096201c40a585f3a8ca07d405482ff033a46d40f3870d017654aa258c4b102a9148e14c800103f602dc05a9523085204442d78425015211ac29185f30c5a1f9c46181f509f61bac64b86d110fd1bae17f8301037205bc449462d8c5a1f8c060951f05fe45da316c52f0cb213ec2a287870f1a1d54348874520d61fbc0fa923c8be717cc453452386ae0d7432c80710a46229c46288c30fc63c1429780c103ea547c12c87c28a470d7432c84fb0be6148c3f387ef0a5e469438185448be722c43ef88ab0b12527a291c4fb0cb207d406b868d0d1e1a44395879f0e161e341ca83430a8a150431b852304b216c470f8f2d1e3e010c2f94299800207eca918429022202a4235829911761fec32e81f50c5a055403880d70d1e1c2c1a182ff060206e40b7889c8c5b10a4467842511f6049c445858f293e239214cd523085202d405b8299029612c214cc0012a4610a4054846b0c5a0a6445c87f92a5e4afc06088e28c5b0004a918429050a044421280a908d625ec58981f52a5e46d4386872d0c5a02ec95f462d96962d1419c81fb03ce4a5c0ce817102d62bb45a883e107721e9c1e9901d07ee396214cc00103f6548c214828506721094054846b053225b431681e7033a5192316cb2d017609dc58e852f293e2afc2c382c6853300040fd952308520a1419c842508d61974a978299132e18b40ce81e7017609dc4c3852f06e646b490387410e8e25443aa870f058e0d0c2c381c3080d18b6a9184250852265c4c881fb016e02d408885af08d606e40b8816b13360f84375802e853307d419c80b5016e02a40fd91b5257e1c3405d869103ce035c0b58071005e087ca89806e800307ec05b80b52a4610a408885af084a02a4235829900022d4c4838b7b16662674484862d033a05bc0b8816b16062df41f0802f06021bae1e98085206e346c1c883b9203918b60dc82ff0c5a2da2000c29903f602dc05a9523085204442d783b9000116be9cd82312a6a12c694890d88533548c2128429015211ac5a1898f164a0a643168b5c853323bca974001816e02d4a9184290222109423581fb000251dc1f1835d050a0ce413280a9026e05fca32916905fe067419380850456079c14c82a9230602ec139915b0b0a30d4a8980d909621bac2d78b2b1cde093c71845af9db63c1c7638ea50b5e0abc55e91d7129d1bae37583f7008603f434b86c10e3244341b38f0f07163cb2375c6eb1c2e384470f838b28151bae9888045221a1af487086eb071638cc1278e7a8dd739e49968e28800302d4142811108d600040ef81e1033a05bc0b5917928ca08ac25384ab054a091c90c829a800302dc05a952308520a140888425015204dc23581fb02fe06e43a1832700020d3c3758b1b07de0fc48bf8e91053e30d425b8f051c823a4c988926d0a9e038412784f90d7a1e5c71b4b1b9d0642ac1fd804322fe0a7c7828fc324da036c58d46eb88d607ec1fb83e91d0a3c14988838b2a2639ca000d1030002399c1fc9067053e30d47828fb5165d000613283eb07da39c47368e45053e30d41668f051c7a39bca73854f01c2093c1458e310dd21bac13890e30d823894000910ca20739ac83080dd07e645fc61a8f05165f539c595c041221a2c6e88180fc8e870ce45888b2b12d622d445b858921b2079c05d951316360dcc3a183cb072e110c5978e7321020fdc828553584620552a93d07107da418a948c20b0946126c948549f8182549a3d1c96512c625ac4b4896d0a5e1624a4f84fb0b621e8c3ac95338e8a41aa14cc4ad053200ba61ac4cd186a14aa8d5c65b23ad18b606081f523ae034c316865b0d122dec39e91aaaa6315541ef552f85fe)) (q (ReplayFast.packedGroup 6 0x22fa458c1ff06b211a495d85f311620a6445d55af83fe17caad5c7df116e22ac29780c12b5603543448691114e1cf43c691ad0b5e22c445d95ad8b2a108c20c55ab83da07c441a8001101d56a62178d4aab4f0d5c1ae8fe51ffe0fbc80955a583be076c0dc55a383ba0a02ad0c35706ba3522acfc35706ba411c83083f31cd5411e1ac835d1f0a0e2c84083f11ced3e1685583f11d213526851906907de42e2313c627208e3e141278ef68c4f35243138f2e9a93092c12c8fa48f9f200c011835700361f3c0448079198232fc69783f1198932fe1f683e9197d33061ab835d198235241fb8d2aab3b05c4933559b86ae0d648388d2f071e4152accc35706b24084815d02b071a347aacbc52f11ad1f0e29087c2ab2b030446b559386b20d7408e811f2b1d564614794c8ab1f220494f88e8a5174a2c0df455d8aba0f7aac6c19505550b762e982dc8877193c21d9574ab1716042e4558989da168460b558781460e92ac2c4ed0b2a305aac1c50f0a22193a8efc58109a531062c7811f1882477aa74cf031e360fc470d54e78aaa0f92784c6490c7e172a783d4e729d23c242598f068afb15dc2be84aeab033c9c2d68f2aa7874f0c85d44ff9be60fbc6ff436386c6136c27f5279841a018c1ac804724f110762ca841caaff010c1b3557d898212dc80b53a9896e136c9d449e393ae278a9b7c4c526dd55ee0948595084e1072a0ec5a12839493e1c8924f26cd55e6278911f045155de052851d048955d681b83e4aae7127c24b8506aae313242835303a6061b0aab7c555086b10d41f25049a0920fec810556d83de526c386869103ea0304ab5c0b101a5470e0fa830d0162470a8dbc303236d4ed616793b4aa67199ca99556987ea4e8aab3d22705354b8e2a580dd25c55596172829aaac72b6450a4abf898a4e8a068c0d1038a035a2dac6590e121c2c3cf8789157e16d2ab0c1df05f1557e32b816308a24902941c5dd0cc24a0c18f83bf0c4555760fa919b8182466c9c2555b8dae1b724ebca09050626f448d8f41135e02c40f6875723fe486c4eb869106321e343d68a0caab31f042d74f4186421d5a1d9c171284e119c7a083b30375555e1209469813a51a2aaac57f0b91554e2cb85caa3ff07b48ff54eba00a53aaaa8c29d223e10aa924c1f324910a2e070828aaa9f140c28284aea81350240f34daf9b1e092c6d7554d8946126c283554b84ba35fa7f3c4c509723f9aa76c4b729d955267f18ffd07e2392a845d08b20a5547e24e84950a0d043e106810ea993165c162531b85220b027c8d4c91f223c241268de684334c6c10c50a79d1a41b41f890a6a9c315fca8f4bb189862ec4a705547898e14aa845d08b07de41faaa2c0dd07e6550e2a583d89c7f550c72183ef1c7d550e1fd83f11f8d55060b881fb08c606e28b1c44d0f4d1d7618c91628ea71d743a9553f867214dc327553d853e447a0bcc4e5070105d60bc8174aa771edc2fb525ba4b617e2906c5f9241a524aa9cc79f288154de0bd85e705f154ce0fe834a8f6f1edc3878342aa5f0c4492a552b89ca305aa94c49b095a161292ac45324aa151aa91c4c90b09548662f92cd174505d60ba802eaa3f197c2e350cb859e432aa8bc4e50841479e0bd91e6aa270c8c1a545df8bbe178c25754b588ea11c45ad549f803200ac08b545f802a517a2ccc4e30b3212ba001c47508e2000aa3bd2d5093e4b9aa28c3f5190950f60c294358e6e502e3b48456a7eb00fc90c911706cd0e8623a8471012614341d053b1a47a461492e53a1803e045a9c6d2d51901000e39180070e6a1c4c1cd800306cd486623a847124314cfe0d79252a4bb11c492e43d588e211cc2a583d4a55f0df426f822d18351d2e23884730a960fac957874b07a94abe23885f107d6115293cc099005d49de00f915aa4bb17c422a523d88ea11c4285839886eb11d42398374a43302441cd51a5830a115a8ccc47108e603741eb518b873646168768764a25701641bb428b8a9e0a2a881c50b073d1cc619b85970c9d06060f785310cba02fc398878d235e1a440eb8181274142c603690b0a1ab431c114509f87224fd27c7cf8b1f1e0e3c67b4f119bc637ac1c58dfa9dff427c77f8f10a16313c41c2509f99be33541c58cd6a0d70bac93b50378aba15643274fc38ca6174c90a90d50bf115462a985510c9d3ed60f68313016206422fac5d1089a17d2796c1f51d4b0c3c1a14e7b83da497273cc10d022a463216ed28b05b939060fa8301068538f606191989c6f18dc2da4e298b2616442574e25868a073c384869f1635387e0fa82cb249248da70bc5310f35346e3339374969707d45a54d15a76216ba5becffd201a0fbc7f14b7b824e07fc2cb918b02ae0a849594b5183ea030432e852f23092d2e95780d4965f047c2c4865b068a1c2434f87550f3e207495483f30b652c6e0f89278957f18dc2a24abd882a01ac1c34a8d8b2a107a4cdc31b2529265e1ac8063010e44aa4cac38129022606276864e92eb429428349598a5e14c45464951899e439a3cecd151fed17ce33284290905148e1f483f52161043e105828080031e7421284290be60ce4000846b03f625642918975021205240878151252246340f3816d2a2625440174975836e4e5c0f0816d02d6544c8b48951010e00bc24d820f095a54a24acc00108d6044419381bc92a3) (q (ReplayFast.packedGroup 6 0x4a7c6a243cd904a233c011835700360d643fd808900f20f346978d3d0716355a1e6c7fb03e2030408e832f1156240c23888f1089e2144941889d02d20f3433d842f0d3a480c66048fb91e20d641ae841b11f60dcc1e9907f08ee4204227800110a1490643d80790fad469e044807a90bb0cb4198885ca313030441f5173912201e43ed47418cb21d0281fc35906ba162481f516b90f613ec44448098956126425384a106b20d742c4858b10364a7c40451458b16220a868c47308e223d283ec817023e236a6a2c35706b20d746a2907d06e64344871916b00f21fdc8a287faa2d70d5c1ac835d104a208c8a2c4fb28e210bc84150e386b20d7469e842f1a7143463f98901103e1ca4481507d89561264253835709420d641ae881b11f61fbc47c88f500f213ecad494709a8b12ac24c84a709420d6c83e8373103623ec3f788f900f213ec6a2507d86ae0d641ad907ca11b0d6c1ae94f2a1130c2c8c4508586b20d7443f929f11b541ee1ac835d211941761ac835d023e0474ad8503f8b1656c2675c07b005233aa819c8f5253e2212818c665090540360f7865d29393fe6188955e9efb19742a24b8b97161e5a7afceeb1efa09346e84f5b912e479c47a4f498ba2195c2fc4da9816249026a3cd4704ae092c6d44d479b12094475c4ceba4fa4722374c25b1de91b2602284c50d910ac61ab82b119d63b8c7f184c5008a1ba2675cceb1a8d13fe27f8de29a8f0ac41ab835d1dc63f8c7fe900d098a153c1f785710f32350e3628c2a99d70ac46758d4305463f626a1cee30052095c99f8dc899d70ac41ae835700f655241188ee306ae3f8c1ac949726dd1ce61ad903106ae407c01484a71baa53d499187388dd30d5c1ad835d1fc63ff47fc900721a21b268a2935e85630ac403d86e919d608ac3644ceb8dd20ac403d8359046233ac35e877b18563c3496c8f2699d70d641ae90e10dce529c145907e8dd301ec157822b19d608c47af46c986ba3aa47ad84c505161b245f442b180f60d5c37482af05611ba61ab835d20be0d64829807b05161ba487194a7056134ee2cb82c299d70d5c1ac8ea91ea24b3c7ab4b87916e219a376c03b0dd91ce6048803f069a0d641ae90332052396c7a48b8701ba08148d343dba0520e2c81f43d988e611c41ed42b184563d4203dc35706b20d748b98d51045a4f3c1ec807b1a763fbc829907f1eae00dc26282af1f7a4434361871b06d6422c1f882a11ce901ee1ec82ad06ae0d648b98d51045a4e6c03d93f10e72343c67582af0562340a39cc2ad06ae0e347f18f51055e3edc158c02d09560a6c25383bb2a8e197c8c7857f03030c74310407b87b20cbc156835706b245cc6a893cf040608b49cd85a509ea12ac016834d06b60d7425f8739006e0e3462a905d20be3f8c7a8850b055e137c1588fb70536479ca6586bd0d861b0487087710d321a0c37a932d0a9641bc2db82a1083239a46d0813d00f6037416b818101f91ce61ab835922e635449e784bf07b2080c116834d06b60d746968d471a86343c67595bf0a160abc26f8d0329961af436187710e36152c1b58d5522d60a8466143d987b20d641ab91731aa208b49cd8029094e0d6c1ae907b27e242141c6905d20be3d441dd94a720d21b3c2178739182a3e34122824704ea551c8f385dd0cbe1cc4442508586b245cc1ab83d91aa24f3c1168d2d19d656fc2629401294d41ee1ec835706b245cc6a893cf045a42146968ceb2b7e41ea842c357006e0e347a8907ba94e438435e94ca87b30d5c1ac91731aa24f3c1168d3b20a63d5c26292b72112096c6f583bd06b20d6c83d850b06ae414c01c835d20fe42149ce83e926aa0dac38990e121da49ec1cf848d001a0f6295bc3591eae0d7483f835720a60d6c83d83bb077e42146f583e927461c4c87090ed24f6122c5c05173a56e4c4495b835b1e2e5384a3a9172aac30a3c16182c10c8655828b9c029094e0d7478d8f2522e610bc12382d9280d51d601484a706b20eec1de8f0d1e5236248e4805928ea097405882471dea0c6c41d54e1a622336a95bc3571fc60d5c01484a7256e22dc3ef885f048a3e3411b889127670c543ab52b786ae3c0c95b82cb05a221eca7088cea56f0d5c696835920a6016440992b702b241bc08882a3276620eaa70c499094e0d5c2cb94e111aa14ac466852520d9570e33291f2ab83231ca0383d3118956fe01c804519b556f61f7936eab7714bc47253b9a7720202adcc6430c76171aadbc42f1829529e26f94a6a2e70d5c1ad835d1e363c0c78b8f2519b645cc75c842f00720d94adac0930a1a538aad9c35706ba3d3e7a7906f1d1e0fc485455b1911a4a7c47e55ab8f7e239a0e9c30903a5106e094841a91571184455559d86b20d742398475102e236c21288a688370d641ae8425083553ce40f91e71015501e1ad835d1122479c46452bd8a4a4af2846c7d7253e1fba68ac7f70fc613ec3f3852f06b20d7482b83730fde4a7c95d87d70fc613ec32c87cb1a2a501a82bc35706b20d74846905707d2420a9ecc52529f122fe48688a111ce24144878827111a14bc32c832d02d211d406085d5117707c49ec48b785061f7a458ccad29e6328a455c35b06ba037a3e7c8430f9e20ea453c129083520d62ca8418901f118cace47df8fbe56ac45588b70a5e03044538079101e000441a88b124be) (ReplayFast.packedGroup 6 0x16143a78569089a21dc20c85f50f561f140c983c70eea162c2f790b90dda1baa2f7c3cd095612642c2874f0ad2113420c83bb1c55106620c874f089a17bc22983cd0ad2194c3a98475095612642c2807d2736501c3c587fb120214bc27d8c9b0eed1e2e1ad835d23ce203c41844198e9e0f342b4878b104a10642e888bf895612642c2807d00460d5c00d8359280e4e6c044947308ee01ea20cc825095612642c2874f079a15a443b81930ea61f141e3865308ea01f41ac835b06ba17e43d587750b0e16242c5856723ce1fec6a5929f08321bae1e6835b06ba11dc9cd916b0dd5209625584990b0a1d3c1e6856910ee064c3a987c5078e194c23a841b117617442fc88250f561dd42c4914491771d4c03e888b06e6501a445c35b06ba3d6a412c4ab093216143a783cd0ad221dc0c987530f8a0f1c32984750bf21eac412877490ef322c23b8c92904b106c03e83cd0b0e16248ee828f112d1f161ab835906ba422c23b908e8f1712ac24c85850e9e0f342b4878b0e9e0f342b484ab093216141ab835908ee41cc9cd947326223cc2376c74f079a15a41ac835d253e11dc3a784ab0932161403e835706b20d74857939b28e61bb23dec31b0f4f091417a478b84b23caa3bcc1c922751d4e461874f095612642c2807d079a0d6c1ae88e12736239c44984fb0ad2479c85e88dd08ee1baa3a7c8d711e60d741ad807d112a479c47585d1079a194c3a7835d06b601f444a91e711d611c444583cd11de2424462474f86560cc45c346ed918e0f4ca03419386b6064c84e45b38b160b342d9456786b20d7444b929f10e5064e23b909a80fb01f41ac835d07fa000494f819310320d0644088c4832701f41ac835d07fa4a7c000880f079a064c1a08f410fbd0d062e9833b060a21dc1a081f503e61f2a1a0c5690ca60d049068709089a1e7c3fd944080fb01f425584990f4e16144218193079a15a42b387df05b20d5c182835d0dda0ca481d46ed8326159c3ef8305079a01f44218569095612643d3858505b200b400d811706520d5c1ac9043205e409c0a88d25071a20ea2b3c07d067622dc41581932346213a1ffc89d0ea6458a0c9c07d0f4e0d641ae885503264a7c1fec0011a95064e3d3807d10aa203c16c8001117e1ffa03ec3cd0f4e01f41fe81930cb224321fec35b06ba173c2ea890508be11020c9c7a700fa239c3d3807d121a1e9c03e87ff08ea0f343d3807d207e0cb429787790e8a05840f680c10f8a4174413841b11fa46b446a407d865a0f341ac835b06ba174c329807d0896114422988eb11161fac47792670882077c32188d72b2a565c21084750ef223a43a291ad118901f603e819303da1faa0c9c1932b3a01f446b888b079a194c1fe8867116e0ffc297807d11dd0ffe18586530ba6058419687bd288e1abc38787010ace0644844878b0dda4ab21fec5d3065a14cc3de8701242d0ebe23b83c4832701f418583cd0ca605840c98867116e36a43f54193ab2607ac0b092170dfe306446b407d86160f3432985d302fe12ac24c87a70b0a00b400d85691f86209403e8117032501f625584990f4e16142e983cd0ca60c2c2b48fc3104a01f40c9c4772b6501f625584990f4e16140b085d3079a194c18585691f8617e43d586f9255a1ed435687b10e9e03dc8e683ff07fa064c0f680e100fa05441268f2a80fb00fc0478137040e0d341ac824d19c63c541c68059075e01f2412c5f90f6a1ab41ab835d215e41cc1f881931013093479847b9875e02023d3c8ab065a0f3447284710baa23ec3d3888b118a243c47747a791ca23ec1e6832d0baa345423481690cc2113c4048d4b0f4e07fc41284828f4f1754238832d119a231c32c852f0b121ee43d34825865a23942ea88fb1a2a05a423488091a96113c9cd817f0046209487787df060622ec82382a325f6566245dc3cd06ae0d74830907109f63682404c44f273605fc23883cd005a0d5c00d835906ba4a7c20d8809022e03ec45d90471cd5345647d83cd08d24e6c68a8d4b0002210c427883b108e13ec1b990569a97008c00d842b234d345619688e50baa23ec9cd846902d211c41e6835906ba4a7c20d880911763454440c3cd0fd623bc4408d458cb234f627d90ca917723343f1887b0cb214bc06088ba9a2b008c00d8089065a345406081f100f234c4444811d059e495c91b4d3186ae0d641ae84fb28e234c41f48d4a901311c41e688231012204c487c659121314bc27d90f091f723ec481c3cd107e1f9c00093390856205c46188e10802196427d90cb210923ee47283cd00460d5c1ac835b06ba235c227846911c24e6c46184fb28e2425c83892fb208d23d60f9949a91e30f4c46d488b879a0d641ae888a91cb0f34480865911d60d641ae84690fe64e6c46488dd09f6415c1b988f5253e106c44290cb103d233e7cf8f25049e42da44ec3d32835222e2c4858b2b1d214629787e68ff70d641ae85890b1640ca1e6c8f109561264467939b079a161448787fb1206203c428845308be2096016835700360d641ae94732b42567c08b81511ab6566c1c8838d20ad1fee1e6890f095612642c2939b119e23c4011835706b20d7422688e511f6209444594732b42567c97d93db0ff5222e011801b08ee469a1e6c8cf1156240c47288fb08d222ac9cd88cf121256ec011801b06b20d741e680891116))))) (q (q (q (ReplayFast.packedGroup 6 0x2174011801b026e022403d807700f201cc03a889110be231c23982330b820594462823706ae0d641ae8f951f160fbc7cd41678cce0a120b2c0bf0f8e01f42d2834d09ea1704466853104de529c36786cd0dea0b547be878d03ae05940b3867684df2314016835700360d741378e270dc6045c0eb880f02d2232203bc26b00fa17bc69d813d055a00a425382490fb61f8c3e9807706ae0d641ae82370d621b7c7198f951f160a8414e8f9b1d6a3e041f7830917611b7e03e85a506ae529c1c686cd1c621bd414e82d506023dfa358c35706b21d0a2f7c02904d6129c1248023003604dc04484ab005a0d5c2508359053608a42f787df0d621bac3ed87e30fa608dc36f86ed055e1d0e79c838d1e751bb61ab83591ed60e347b446eb84d617bc3ef86b100fa008c2508229005a12ac14d801b026e022401486ed10be346c03c882b01721baa376c26b0bde1f7c358807d00461284114802d09560a6c01484a70492006c09b80890dda01e44488d1b107602e411b80b11b3a0abc6c946ed80fa199c01484a704921b7c9ba8029003602e411b88310dd702c465282af19511b7e67882af19c91ac60118029094e092400d8137011221cc92087d710b21ac441680b9046e02c465346b18932129c8ae888d0a56222411b852519fd17be135885d059621cc92087d710b217bc38883cd83e601f434495ad110611cc08f867b02d20584442880f105909ae1e682cb04d621fc44487d700fa56b444192412aba0dcc43d426b8dbe1f9c03e828f1a760f34135821d2b22077c2cb933306b20d7494f835b23ce1ac437686eb10951bb636f828f00fa165c999959103be0f341358d3b043a0d641ae929f0d621bb43a1844d0ffd1d0e147807d0b2e4cccac881df079a09ac69d821d06b20d7494f86b10052129c12282f505fa0c6c2e788550cae01f42cb8665051e34ec10e959103be07cc01484a7045a09142e282f50aca0bfc3a146ed8052129c3de88428d6304641ae835b23ce43440f9832b0dda058c35887550e9e23f447988d507a60dcc201474f83e604643af46ed805a04dc00d817f022e0d741ad91e705b20d64482888b11d6501c22980fb06e639d423b8e768dd700a425387bc8dbf01f437586ed06ba0d6c8f38359253e434403e859704d60f340f982d92b224ccc08c86df111623f43af884706361d3a36fc35d06b6479c09b802300360d6436f886b10ce0f4c044885f00f20dcc69c46df80fa165c1478d3b042656440ef811926660d741ad91e70052129c71e86df224e1d5438287530f2e0bfc3d347538c56195c202890507a623ca376c3cd0dda1d4a3afc32b02c64c123a9c07d0b2e4ccc473865710c61d3c17f831b23b202c441f474f80fa0a3cac881df0052129c3d3426b879a07cc165807d04d61d3c06086eb10fd1d3e1e682cb0fae0f3416581f304d61bb603e86eb851e087469d426b80fa17bc2cb86eb266609aa375c0bf0182218a135c7ff0bde1f4c3fb88510cae01f40e5835d06b6479c06188dd210a564414781df1a76235c109844d07a644ec3af87630dc21c3c1358343046a0bfc17a45ef90b202fc3eb441b8b2e0b1a1fec31726f10f369d987de85f71f7c18c8663116e177401484a70696076412282fa868300e49dc419386320a1203ec19300fa00b4011801b07fa106c1a088191016423420c8469022e200c9cd844f0112204c823959a8683064c23483fd0836064c03e83cd00520d5c00d835b06821f8c44888c303e2106446680b90a5e03042f78659078a02c43e1434187fa106c011801b01120d041ac835d253e064c45583cd005a4e6c44086eb0832045c2f780fb0dda24043fb844f00f23312376c35706b213eca3883e91cd91bae03e83cd11361bac3ed434187fa106c0c9807d079a008c00d8469273602241a09283112a224444d87db10161bae03c8d3086830ff420d80230036064c044939b08d20d641ae929f00fa0f340168357022e17bc1a08819211a208c409844f28e117be016801b022e1f3a1a0c07d06820d5c1ac835d198203ec7398e671d060e34227940688331774330831f08da4a1c0fd816f0c420a840dc43fd87fa10640c988ab079a0d74461846911ae240c46e88e12736113c27d90aa88330ff40c988ab11ae23c446e43fd832622ac1e683fd08d2352c6d0939b083200042f7829911d117be1e684fb032601f41ab835920ae0dcc877888b0fde211c3ef844f16a201c4a38441980fa57021fec3fd032601f4014801b06ba11a46a588c5280e1f8c00080b91076113c0588df487fb064c03e83cd0052006c1fe837311d2222c44b84690fde4a0c9cd88f9108e02e427d844f016238021fec35906ba41fc215835d06b241fc23b9081032622ac1e680012736420c27d88ef1202113c427419380fa0f341ac835b06ba1d3c3a981931142479c48283fd11fa0f4c486939b11aa13ec1b9908287fb064c1ae835b00fa22848f3890507fa21540b1875308ea1d3c1e68359253e106c4468827065e047416781eb01f6501406087fe87fb064c1e6835906ba0ff4000929f104e243444687ff0cb234f446a41938e9e01f42f784530f16064c2f7874f08a610643a9807d079a0d641ae884b12020ff4000852f253e423444293b5280d17be0c9874f079a15a425584990b0a1f1445d841b117d064e1e6875308ea194c2e884ab0932) (ReplayFast.packedGroup 6 0x56b42558b1b06b21faa255c137005a047408f907d23b641ea1acc07706ae0d6458d881d0fde1f9c1f883731fbd0d76016865d00ee01f41ab835d2b5a231c462811f103a401407d85650afe20ec46a880f0a4a17d446441bf837e01ec03e8429005a197403b87cb03ea526c8ed88168943165c06b434d89820da203dc07b00ee01f42d2835706b208c425042fb9dc644a480542b18cba387a016c07706b201f401688cd09fa12ac014801b0fee0ac43ef8d1b0172213c0588dcd0716370a158c34d11120ac403e86571c3e0bea27ec4ab005a01f403b85a506ba13f4800856d2afa405c2b394ce8adb01f42bf890c8acf01dc3cc86c517d23b9a27ec4fd09560e2c46644fd895600b403e80770b4a0d641ae8ff31fda12dc486857f1fee152c2b687930ce213f41ac807706ba3fb41f7923b1db912ae03b835906ae01f47ef88cd11c20dccad688f8805b23bc1ab807d00ee0d742558fe105621704a75842900fa00b400d81172b5a203c6d044ab80fa233415885c100ee00b41ab801b06ba12ac47794eb219a569c2b381512601159e03b835706b21e741f78248895701f4ad6835d06b60d3401684ab0536479c143888900ee23e46d0858f02421bc2158c34d00ee01f4255802d06b60d7441a82b10536479c6d08ffc856301f42d282b100ee3eba250cee31fc63fbc9679008869b0d34011801b01121fdc1a6882306b20d7494f8077005a0d5c00d88cd11de092403c8da11a16203c1f883e9022e51121e6d4c31a250d3603e826b88522dea124c07706ae0d641ae8fed1fc20e3468641658b1e227209fc3bd036901de0b2826b00fa126401484a706ae14ac03b84292b8601ec00083bd19d6091c11885c91e0e04fc17182a10e720c3c186885480ef09ac03b87cb104e208c0fa830f0a4a549440b41c58bf61e340e2943682cb059403b807d04920bee2148822849301f4011801b00f61284044416584d600a400d865d05f607d445583cd01720594124870d0d5a1a441a6807b00e203548e19188869b09ac0fa807700fa10a440f881910060c340588163089e0642124c26b0cba0d343cb416580fa09ac32e8023003605943c692a50a42092416f8088894311a4ae1424986ae0d6c1d7807a82cb030403e95ad049209ac0fa80770956126425384a10d221d1406a91ad00e2059440d43cd80fa09ac0fa865d049201dc99c846d0852205c94191db1c82202a1a6c30d107d0bee03b807d0f960b7e0ff84690be509ae13587df03fa22dc01484a7048a01f421485f307760ef48e4426b80ee208c3ef87cb116e201c135880b23fe468c401915d104d09ae03b88230fbe01f43e588b7100e02fc298866705f60ff4413925f1005092603b81bf80fa204c21481bf00f601f401484a7116e1f7c1229533046217249ad864d239106fe03e835d2af6231c3f181f503fe17cc0df86890eb6000422f8469118a20ec46491a111a906fe03d807101aa03044614165885201ea09fc07d0b4a0d5c1ac82b11f6e3b3c7e492cf1f79035e32f943880ef09ac03e8029094e0d6c1ae8077116e0b2c06b813b2482087420d8d3b03be07941438247050219142249173116e07cc09f87f70cba0c043f9928d037d04fe45b81f3065601e446188cd02ca11d4060865d03ae1c3472040d7916e07cc195835906ba04fc06b907b05be159c842929f04910b7e45b889711b623e432e91db1c81035e09f88b701ae1f6c44983732aba226a06bc13f116e07cc19580d710fe1f5c124c0c1079a035206bc023003604dc044807d043a106c69d81df03b60a1c06b807b06b20d6c3f383731a6e11dc93390e30fe5035e08f88b703e609243a880d70d1e1c2c1808343236a18ac9e388e081af092437c88b703e6035406b80c10152238416f81410d3e1c248db91b523120bfc18281bb08da239a16fc0a90182072c45b81f301ee0b7c8c480fb11ad0b7e0da82ff064e0b7c2e995aa849322dc0f9869d0d121c140a080d501ae03dc06080a911c246dc8da9377231104fe45b81f306560d641ae889110f61f8c461929f08ea03044638165049101de135835906ba21742f7929f00ee04fc44887e310be231c0b281f1017e11cc124c11f0d6904fe03b835906ba17bc156802904d6129c1248023003604dc044807b00fa0d341ab835b027e17041168d3b0dd6339c6958d271a5233dc66a8d35040a016c26f821b0a96143426186ba8dd70d643758d4119c633bc3a194a68dd701f42d2835906ba130437586f30ae212342a58ce91a72336402d821b0e874c1c61546f389820d5c1ac835d29ca0fbc1b0829d19d234e466c875700b6137c98787de8dd71e443cc90e10d8a2fa466594a719ad04fe03e85ef0b2e04fca6486eb053e1bb63ab82848dd701f4371c6650b8904fe03e85ef0b2e1b8c09f85c48dc7077c011801b026e022403e85ef04d6129c03d84ab094216fc2bf847724ce17a429c87308dbf537c99546cd8e2247d43cd426f8de61afa09fc66500f901de03b87d300f2217a03bc0770046006c09b8089027e01e4014826b094e09243ed823704dd1ac6322862084df08b41ab8359213e3e3a134c3911f2d04fe03b8213027604fc1ac835d0bde4a7c135885d11221f8c46380bf08e605940eb86e3046e09a20b2c16902c22324407883a80ef04ec09f807d0bde0d641ae929f055a00a413584a70492)) (q (ReplayFast.packedGroup 6 0x12c23ffd1a30fb11fee00c921b23ee1a4444f878d0f591fe603593908fef11449f947f38162475a3f7c7a7036d1fb60fb917903691fae0e781448fd3457414247e783e201e43f1d19d0b5d1c9639294a689d313a44c0457da1e64cb200dc01b0af91f8600d954e8bbf006c2ef4599803616620bac01b02e91f7e00d92388fb7006c71447d7803639e23eac01b23dd1f4e00d94d68fa3006ca5447cf803645823e5c01b15691f2600d947e8f8f006c95347c5803651923e1c01b27291ef600d920a8cff006c33f47bb8036421a3d3c01b24951e7600d87ba8f37006c89b4799803644623c9c01b21b51e4600d90d88f17006c86e402f803600ba257c01b095d1dde27d92b88417083c10591828eb7093c12d8d928ea735e412a8e9c8ea33cf41268d9a8d4307cc350474f83c6193a2b6c3090ad91b261f486c880db01b4abc44e1899213823a1c0ef2ac911962ed84648e731304ab446f3898a53b2378c4b925951bae3339512825704ac98d46bb813241aa2fec01b04ca00648c6418f8616063a2f7c33b1349151e0f585468b1f195ca1745678aaa4cc2034c4eb00d113f60b4925889631d5c17a44458cc2487a17ac0190567099414242b18e0a449c3868331017e07d43cd82b303ad07a632b8797237e1f32096c20f041634ea087c44d108100b61cb83ca8053195c796401989620a0c258802d08d600040108019011200a41058233041e126c10584a309ea141c9588d3b084616ec2e0810f1182232c452881110f20b2c9a1410f821e237c45a8821110e23dc0fa807905960dcc620410f821e22a440a82b110f9043e060852f021e21d490388ae821f083c2f787028053083c10587e50fea1f2429782830fba07cc119929109ea34ec01482cb0fa900b625882830962515424d80270946006487380b9025a043c283802d11821f8441c88cb09fa2292016c02d0fca237c454883d11c6197405884fb295a470a016c02d0fea1f743e687f90a5e13ec8d7402d841a07a445a8833117214bc01680b109f617f46d6824f1b1907a60608703109a241c05891aa821f04b400c8027017200840878477084610a4044949f03d20bd441e87cd109a200441c884506e601e4aae42f5895a00ac8ad849b0032439ca2a84450ace0bd446087e109fa232a2b3c7ed11b213f447b44458f92208427e881485eb083417a87e511be02c403c94df0b1d0bd61b982f50fea1fa42978f0501f6475412d8d6c85eb02c403c8cb083d3006401380b928aa1f744548833101a229445780b100f20dcc658412d85fe0bd43788833060e223a087c6650032009c05c849b21ce5154256820f005612a4096915b0d76120cae181e903b20774a4f810f0a5a191422283a5078a148437585670bf60bfc15246f186020c344174567a93e12b4015915b109a23b441088f70ace23fa375d49f095a00ac8ad8833115a2034457856711651aee00c8027017208341dd91c8825b1654546812d03b6117c24146b583ea526a17ac20f041a0bd417b81e10c8a043a2ffc45f074917f60609525106622e432c8e7a8beb079414045f383ea54922c7c1f5257e02ec2fd852d021d0ffe2c783fe8acf03ec9c444b189620a1227ec0b12a3912c62b384b109fa215c2f988050ace21bc16785fd041e126c254820d054a3b647b785f5049e14ac7ee456789fa215c2fe820f004e082c00c86670fa2159c9bc8829017202c46ca8dbf055e36d22b3c7d1041621b427e8857041e126c01384a90032159c1918d1b10e214ac41480b90a4a02c46cd82af1b75159e436849b004e12a410680190646346c438852b01724f62258c86f09fa215c2f9880506460c8443884b1105113f6107820b283a21a469d82c30582161c31e81db069613f4191887089fb21bc2fe856709fa216c2e9865310da18ac23984fd10b60cb43d587750a5e21822f9c20f041617cc8c188568be707f42fe856709fa216c2ff90ef0d6a21c441485d302c21f442f986ad0f6a21b4315c6550a4a17da2f9cfb5089617ca2ffc6b5105213f442d90ef10e2174c437886d0cb217f42b3849b0952082c29585250bee1eac37c92ad0bfe3aac1578ee88bff17f4437886d0cb2159c27e885b21de21c42e985250bee1eac37c849b095214ac35a862b0bfd1ad6107811106420a92315c4fd10b6009c105801910524ab490a82af049a02e46cd45ffa1de54a480c45fd85fe13f442d820f054e0a942fa8871061620a468d95288beb4574877949e8acf083c2b285670bdf0bfc15345678ace20a42b2820f06420a9a2b3c565041e159c4388323054d159e27e885b02c2219422985670d5a1ed4436856d8caa4af22b3cfb50fa113f6107820d062a0bd40ec82f70c760d2a258d45710c901de0bd8076895714d414044a78bfe18a42fe428986e61cf43a883cf0c6e4f1a10dc21b091a0a2224cc40907110d7617c82f506b7146c9b643598b7216fc3274357a5f6443c02f805d0f5d09261fb83f11ffd06fe26d84b90a0101ee021807a80fb164c279407ba68a0da203bc20f041a179c17e402d83de07b43ee40298cba4d02011c0231a2e0e3c8114023871a0e2c690401b80461f7c03d820108ee01f433384990052129c1ab801b06b6346ca8980b90961008e01680770046006c0df813703e60224a4d87090e0e1a7c3ca835d049200b403b81f329361c2434f865d00fa) (ReplayFast.packedGroup 6 0x6ca0b48f98bca12ba47bd14f196523ce74b8e6f0722331a478cde90b5a3792477d0372661184e309864e91db06cc87d48eb964a28241658ad291d323a41fb83f91fd523a67f283fb2025239e1fa8e4c91cb0fec1fc90688b3f13a41c2459b8b3e166c257433984ca006419c823b05d21e440f348e3848e129414d45198a32193a470c2b10551237e76d8ee707163b7246ecf271e060e2c78648db99b63c9c1c88f0291b3144c2574135804a04d246bc4110c9d235617480a10d6d233617481e69197099400c83390c22149c2949037095d23262088134918f181c308864e91372f1c87c8511113522166ec88851ba523160ee81e51076055244cc8991a39230e6848fd5071a3f5a20bc06b082d230604e80c8917f29341838ae2917b0e4467d48bba1224f14699838b1a7d09a67c788bb04d233e245dc38b071a33f245cc7db0b8922de0588a44916b05240a781e6910f008c443901a916737eca308de2915f2554184896e915b188432188ab89e61e62454ce31027a3dc2452c94f059625aa450c8950c86035a1aec09906ba090244fc0970171227656082cf13d9226e441852a913304f472d489799f604f471a48958afe197c30f4893a03240441fc8e5082130784084927c912307840ee81b8911f190c31d85c490f7223c43d8a44911f0c3c1868a5a911b2234187830d14d9223659483131491222e52b830d162109fe263851304fd04261de8108911304d40f34887a05a0e4468c4885872232b213fc52b067209fc27388848213011c0ee80c70bfa06e408494a0910b141c441c7db0f352206305855090ff1b14910487d8aa212ba43dc3131629103e207838290f33be41c88cd290ef0fdc5d448758296054c0f348739b1a16b46c848718fbe079a437c0e7005d21b64368d8f09663632436c4b9097e381a435c1e103ca03d2434c7990c39219e2ef885090cb1e448974863928e25ec166896290c34fb4154485f8bbe11023b9c77325e5217606d8217855e085a42dcad925d6558a42ccb1d05962b3a42bc41b058e138c28346478c8e111a42ac4c32595214e16889ee909321244298def049a3e62429c24f04b63692428c519074910fe21f874e8feb177c223448f81ba061401d848f0d2a04123b9d1b92269124625d850b06a610bc2a5877309221cd43a687f4909f0964426c2571bf9212e6bf8ee5030a3842424cd851e26095475a48479d76362c12a8f2e908b093c76e484382ee05cc0174417882e491a420cd1d071a40a241fc531295d20f699b80f29077042c08985fc887319842308482886f104c21b84390c9e1fe49c948398cc211a4241483588ea0cbc090935923c520ce2298810906315a422984a6905f07fc0949318905b1314a07482b8f7620a62fe8280904f09c4abb482587224dba410c059071e2082411c4b521bd208609e80350101207e8c1881ba7fe0f8a40cc19703cd109e2ca84270b8d205e40b88191d120fd4733481987d20fac7384817a9663a5240ac5970b89204ea9685849023194ca16480f82c2174c92d480da5e60e9c8dc480b8fb6171a403c7f90709201601e803b1c21200e01b8c2090030a0c12047ff804a091a3fec2af294d123e8768749091d1fee157828a87cf0f9c1d24365808604148a083648feb440c00695428a9b130c2a644fd89fa296a3f8c4b700860daa081d1090086040a3f2c38b26dd1f761db86228fb34a2c19e47cd818214bc8f4476f8656030401481f525fd1bee1f285550bae1882314c3350cc2177427445d588d64ac227ed46714890c9699a89a7060a26a218fce0b049a3eb217ac5270a521f6a158c5810af212ba136c13d25c507a626083f50be244843b741c185360a7c99b419384da18cc904410f8bb644ca03bc5950b8d00ae12a8f3680430bd401581e9004212c419088530caa12c417f8019234614943d6882f0f0a01dc3ca8849021e49d2015c019032607a40108265292a12c417f84ad00560bd419983250632198c41e882f09fa08dc424922b0bb611841cb864f27061104205915a832700840f484b100321f343f281930ffa0c9418f82b10fb208dc0e0922b0b9e17541cb94a30fe1064e17a84b100320c5c3ff4021803209940f49495004e008406481930fea1f943ec8161003214c425882ff234608dc3fe922b244a19841cb86dd224e1bec382878305c246dc31485cf0baa1f742a187f10666080429084610882193c9c1861d0816159a3fac19303d207b43fa80b10ff51fd60f481930fea07b400c80bf0162034c3449127227e200411b888e90030c8c25847f5803202fc25882ff0cba1fca0c9c1e90fea200400c80bf09620bfc05892bf03260c5445e4193896200641328192900312c400c826503261ff23fac07703d21fd400c91eb03d11fd632a84b105fe00643f885d108a2149492146fd846e1bf490b42b189620bfc00c88a9117a0c7c4478237245648941cb86dd284e1bec8e588b283d3200446f880312161fd442681ed003214cc23a84b105fe07a447f80771132174c0b080b12412508c90d41e98fea21340f68019017e12c417f8331093612a40b185d108a2201445a865703d21d7c38281190eea161c15887cf110d201625882ff00320c5444c80b12412445437f48038fea200442681ed11be12c400c82650162486c3449127244a08dc0c988989003006413282850642))) (q (q (ReplayFast.packedGroup 6 0x9bc8864f83a1623e0a7ccc20d1f313f7e64d825b27e13f5e1a48acf0c9d3f260ee91309d6f3adc6c382551e4108fe11f82809f87193c8528538887f10fc0f34fbfa14a12ba7c1d3ff07024e6427682c69d73096c6f144178586105c1604d539d72354c12c824f1f053ae675c8f289f5f0c6c14d4f6f847a3dba7d1c30f06022772274c64f09d2168a7cfc01327413e6e2cd82c29f333e3c158402b9b2200ac7604f9784a609647574f958a4a28627c7c5170a364402734c81b25e5352ea2f92529a53352c77445758aea39a46948ee8975b27d429289f884fb0d241a38acf175a516c13e864f057e23327c5c2511d5d3476077829a8aeb39a468e954a8adf56349bf44898aea12242b74f89a54a446c9c24f878a4a19543fb4f818e161e247554f7d84ea51aa75cceb904a63bd2780c63326953aae29285409d3b199c9bc4e699b7e3b6412d8fdc9c0f39a474083e91d1537ee12b8e069a1b37ec68690ba982752f4825484f894a3a72426cf011d56304c59446e9909a1ba44274f7b87da40727b8c047045620a2780d2c91d5515ce2b98f009edf17f425548aba6fa22aa374c25d0dd13dae26190c49b0b35ec6c24f6987c6205a57bc31115ed266e298852f143d1fce3058601066d06ae0ef87f2834306ac0d081e69213111c1f2490793360a6a077c0eb01dd22fea5c88be902f241c40b83f912113d6e33295529e7b1334ac186010a5538c630185db10a20f1221fc43f1c611466a2985508a2b145428c4f3b8f36231c2584d6b808a35aa45cc65f1171260632f8620866f0cdc4c04df99bf2060c7454f31a2b63d3a796c2b11881322e1558c8b0551367601f8d9c9ad700f40208d6a9e1b0fa48544ebb86222b72755ca3b14da0c145244e9d892e14aa741d0eb25b1063e0f580fb08a6063a597d499007636223f9c1db03691f2e01b910c8edf11d43b74777861a1fca01ac3f300691d7e0f7875e8bc307cc59745b38cb616ca0e0c5570381168632c87768abf16843e540a58a3a029217bc5e105ed0bc62af82f09bd7084c6f5499783ee265a5c5c1ed1715086610282189cf307ac92a4e778cae54ba3afc4710ebd39d6228900c9b530c346d44e7386163f0a2ffd06920de0fe473440a5814a17fa737c2a90e860aaa162c2c528921e4a484c3ed1212419a3ead4490fa939ae5ab89f905a22c524e7c2d1059a273a3f2cee51fca3fc43f2900e9ccf006c2e340ef81de079a17bc29705ed042e08581569c8327ac07d8b269c6b40dc42f4e3386062bba483d17f120e461c40b4e31a53a55d2714c38b201d240e481864e9c4f0aa418e829a9c031914311469d821a04540174145823e0514144869c867f196c19f4dff8226042c0174def853a0b026bcc7df1af137b66b68c169bd70f0c8b64dd995c20c1c524464783c6191a247c3ed091d37367ec8ee304ae3722053c1df014e1e4a6e1c3e31e9d0bc617880ef053536ee6df8ed9049a3dba6a3cd4729e936862668da09b6b0a6c1524daf823a1a826d2c0e3022d222686b88889b4315442c24d9d8086358a0bbc0a70fbe05dc1944d8b9ee237041268eda9aaf362c12c8d8b049e3e1a67fccff19c12ad60d68ab499ff355c67f4d9b9ede3b641278fdc8ea31d4475542fd86520a3c17e4d95849e096c6d64d939b2633341298cd29b27093c12c8cf49b17546475e4ab5853a2ad26c2cf891b5e094412b8ebe909f36244278dd49af3210c1944d6d8926127c2c2426d892a439a01ac03504d9355e1258d229aa753547d14d4b9ef6092c7ee4d3d8e3a442269cc3ef23f533ae9ff842a95cf093c66a4a518f2200bc0718156946b2b9c6758a350612294269bc51b0c9d2136820884d1e5134c66558cd104b6344a694c2571b9d347612c825b1b7d345612d8fe89a1b096c7934d099b1a095475e4d05848204d4aab440f8ff2103c0f34cfd921609a412a88ba99f753e467d825529b933ee6bf824f1b3d33e680591131dc5339609485a2866b2b3c672833509d23394174880699e3138c2d14cef803a4562675c301061e290a674c32513692b9e1868313060e2b9a672c24304821274a2e4ac995922c541848adc95930c3c1808aee938f2b244fb89c7059a277a662c55f054d2b2698682cb05a22b22660c423075611f423294ba996b01444a84cb381424f22081c3fb020532c60508246995f131c5bd4ca99a0a3efc1c68fb8994f130426294c71e6d3296264860512e923e617e85e111f1326e65994ab1bd5324e2638bc72a361844303897499170a3c194409b8136147a620c6490c7e171a60cc5e10bca1f825f4cfe91a260e347fa48cd919a555a5d4c87527592e1e9fd90ba96f7560c2954b2ba32217142cb8228959f146c5674ae38bce43fa56cc5290a4e166a09ac01d02692b3e1758242958340dc8ad4ab585fa0ca2526cdfb0b5a37fa40ac66710290e1e3fc83868c2745b486a46098c12184a4d2c4b9165526062cd864e92ab0ac42e2490b921632d41c88dec929f127c8ad494b9aa641b41c890ba921f197c398490d87764e0a43bc4c510ed242e6ef8de5071e32ba484c3f7102d241e40b83fb22fd24164b3891b0596252a481d22d0b3a12ba480c6530fed227644e8b34906b24b44b38973129626344bf898b03de058c41a48ff87220e3c828905b07d6415247ec96713220b344a54411885611f420881e691f7) (ReplayFast.packedGroup 6 0x458e1f4882ca2c325ec0588a58907b1704409481b903620f28a7c4fb1ea924064c690551202415a84fc32f06562ada82dca571256294c2f98a449fff2d0c5858b370be625ca480c90108a217447ff4ebd8cc211a4294905a99eb521c459825711b523fea8182511d7922c6458909f049a095c67a45239a6a23fc2915145a2a60f128a0d1ed23a6489281ec42b090537e628d82449bab37549508df89bab396c6ea8185207944ee2588661203544de9888cd2a1a3434459a8313149d2b7e30886070a4e240a46bc47b11ad1fd63fa8a390602291a3fac307061a2b7a232c4652a361fd289ac81708ee3d3a206c40d266122ae30e917d115513b608788510c39104e20984ed0ab2168a30fc63f0c8a187a0d3c1a71e05042e091810a9b87370c154513399620a027efcfdf279d326e12d8c9aa2630a8c374494d87060e04009894c9a6f0f8c15444e98c02182c274474f8e9e0bcc69b4ad796522b5c1668b78958b2c2c56282cd168943ce5ab8b15059a2b2a653d41905550576653815c9ef715fc29490f29e770fdc7bd45398a723cea897c5d71c4d44a67f282491c99448612e8cd2a2370bb415343c384260f0c368917921a944661518d84a0bb084c1e195830c22181c463827920b9444e36f8f910722342287fca8f15d22d0c8d18b46a1eb0a7c47c50f389621e644c04887a1e6221a471c0a101de0bb447150f384d2094448550eb9ab6108217bd0f505ed1906320924ca1c7090c24e93dca1bf1b7c7c8838d1091437677f8269049a242a1f3c38929020a02037c06f1af103c607883e6887b190c31d8f3c87cf028c21e83e6a1b7342436f838f109143661c48232a1a30c3c1868a749eff12e425a84b31e6d178e95a9153048e178c2204eb189f616d217bc2f7095d365612e8d8c9a133ac46848d951d613dae88694cb1ed536c61278db09647093c7bf4ad5a3c22b52480cb271652259c5918901149143360f981f51235432e04a80c8a09f0d3c1a8904e93534e2c4d449c993922782860c3ed1fc142ee00d87db2a7d40fe6f582288a47148c81f50af83ba079441d815690d70a044358828957303741f692da914b229449049558a920f7a096c12d12a9216655c88588f9b19543e647cb89861f2a2f0c2d10bc142ae18b9222a00319948004ea58cae3a9211fc0c5047d21be107886e91b3083446c4177803a05da851c1ed238d32963078ca492ab165c4aa449187d61242409c4c9102539de0f98e769b5f0b2c6d7501f8f0212227cbd1b90bb6498435b49d5a03e125c8b245f59f2e17ba149c2930b360b1c3dd85f487ff27f41ff89d495730b4455c4df5860228ea6b9cd731c0a0fcc6fa4295852e0a5257dcaa315f62de48d18b74a13f53bc669509d99ba338c1fa8cd4a1371f7c0dd509784420a02849d3bf03ca4a4a848c21d1051423e7be864ea11b11ac0de508b84ea14e27c5cdbb04ae3e2a519c5131466484a843c7ff0c9d421610e8284a10720a41425043843a4ffa411c5ad1045356e31e9042945f28bc53582cd149134d669a8d5aa103049c83fc59b0f9d41f616182c10c7a529271ac6491051029e05382c08a7b196429e4647893e191c71a507b83fe03ba831ce8b21720fcc851501fa67a05c483143db87b6407a83bc1a50332435a75dc3f91d7510fe206840b087d414e829932d1ea13ef60fd846b036d340e6818fb7071a3ef2839c7f920a140be1fa91faa0570fd48155027a04e40bc1c68d248cdf162433750718c02182c4ba50678cb2150a65cc039008632e281ac19b1f3d408681a9020a0c7459499e849f0fe93aee1fa8e549c67398c1fb9026836b07840ee81b4931b2d6c4c68b230be62dc227ec4fd1c663aec16c830b09f941865888b550622295a82ed05d0c9d1ac631f86b0a0bf03bcab341a79e360fbc795419b834e066c0f3505d9bd614e282dc7990c41415e5348a49125a17cc52e455d8bb6157247ac5b511e941565948b7716c217cc4c9505188460e0a786d03722c9148e29190509a933c346a45051a0c60fac83b4e339c662c5281fd0c120e20fbc8554d35a9e234ac1f58d349e1b3c341fa903e9e1b3c348375049a0923972415c17108850a5614a882aa08f0eecad750438c8619243258902a07f0fac82f483d907a4bca81dcef71c2606146c05033862a54ca816d3df2126416c1c790768fff146c17787ff2acd40a659e82cd1585407651582cd14b1406e3cc861ea02f166c8e247ed82221fb2809c8c50501403e00b93c08f2302dc05a8790a01b0524804d46f24a54016571957723cd40062ca93fc9fff4e2c9074aaf8b5a12d401a42cf859e2aba7fecaa51fef08dc57e4c9783ea325a7f9cad505962c9a687c40b087515f6687857d1fc53fbe45d8269049e3bfa09fc13f037122de45b89629ca72c544fc82cb1595364e32b953a93a301e44e84cff9b2633fa662ccc5108115f61c68fee86f315f41bc48e791d239144738e529a6f4ba469b937e9fdb25ec1688916945302c42f7c5ef145226a41678a4e9f472d144f882d116153e86a7d9014814f07940534f9786260c3444e48af915e0c3c4b7830112c13e36a608fe89b373f949888ee49a5334a47cb8d9a93a33e8c4f6830913a1389e71382aa917b3e8445e8f8c99d340dc1ef4841854e4bf415543259082407a181c32519d227b418189dc9fd70ed49c1426f85ae)) (q (ReplayFast.packedGroup 6 0x1fe02b8039097a4d9c1c884db0e264ea403f8341249e438429d81f113664c725f3d18d211639fc8ae8e7120ee33241c8838d1d3239f485e8d77077a3a5427293dd20e23a6c8ae8e7117ce093c12c8e3b1cc6026435d8f7d21f212548c9937f224a0b8c9a6890125a61b2474450bda0e242f2845d0711d360eb48755077a11635dc023907122ba08c4269917f1cfa018ca5090771c4646368ae93111ce1461e1c59310a117422c838c3bf1aee388c8c3918d1992388c8388e99077e35dc5f38e8f195e324c293860721ee3f341268e3aa0e3388c8ae9070a31b388c1df8d7722fe39f4a83802117ce1b1c9d5933b2a362b7c8c3c2571cc545fe8ae8e7104623a641c591f91c4545be362926ca2bb388c1db915d1d35422e8458e9aa2bb0ee4875c25b1aed42f612d8e9aa117096c711507784623a64417933b1cfa0e2c8738e70a0e348fc7384fab88462a32608c05918224b7a704cfab1c12093479a506f83c207740db43e78aaa1032033c06707cd04be09782c083d300e40f4501f82a201245c78089022e407c82ad2d720ed407e966836f092e05445c78049022e022402f805d00c24eb424d81fb252e461c420859719d530be1fb8043185d406e2669070995f131ca8d8caf0a0d403611881588f2300843c85007850a3f4e1388232995f170c2dd8cae9fa34bb41194fcf9a1221241c58f909f9b09d4a8241e383be078c4664fc78a2651a41234fc182ea0f927dfd2950535074e298852503a53eee14e82c285933b5c11d828f0c9219141644fb3826a51a27cbc21327fd3db63f0888e9e73053c6a54ed7804a005411d88289c87407c38c406d80da0e2271fc4e51aab132498549af82b226ba683c06301112de6ac482c292033b5c79c86c30e3624047e98fbf1f7620b49b58d551a0e4d9c1c68fd11f9a3f046de8fc707d23f3c1de8b789b7b10240bc4d559e721b0c38d8ed71f7e3eec9b5882d04623f441c58fcd1f82018c97d8e3f187b102499d4b7984b636f2480c3b71aaa3eec4808f6d049a3b5a480cf390d861c6c61e8fd11f9a2de476b84c527464d9c9b583f71a0e0e2c48080631f8130f6289820d1dae30f4aa383ab077620b47e78f9707d20fdc7e38e4322ea127c84588829e733b5c79c8dbd04b63f4c1db90069e733b5c1dc8fbb098a3ce47d983bf1fa6093c7b68099265e4b2c721500798563eea79cced704b23ce27dfced7077236f412d83b71fa53dce02481512921053e0a7900c811b1d640eb808d08092fee1c78bfa9e730efc7e94d55877e36f25bcc3bb1f9d240697d8e428147028c5d448458352201a3f4cd5520de0e4485e47df8992170423695228e9f21dc803460d8962197c28185052035180e2bb87e088db183430185511f7d033e0fa80ce87673dcc4228ff482d70c9c3e240c98766032499c847d0cc211b419381bd037248c4700816b016e1d3c3ef88290fd11f7e99c846d019211f40dc84b1037a02dc3ef915d10fb087c14247f79e72093c7a947ef850a09dc11947e588fa435c00094a087bf18741ef841887670c9c1d947af9b3a0daa38bc7bb05090ece23680c9077e06f2064c0c907560eca358c40d03cd0ece0648327267211f4330846d0766188c1d685d92b0e06ea328c71706d51906875842a8833223c30e43df8bb2175c3f0437f89e6042e11082848193509c236810b035a0efc05a86410c4a48c496283df009a00843c584210f5e51b41bf87d701910f7e23681ad077e4ce4312800102db15fc215410ba5ae0f7c085819908da0084358816d0832078432887e88d6318949a983c48ca3198429385290d6e0a04110887d1d790f7ea13933908fa11b41ef917e883f130c97b910c87bf191432480210002198499c846d03be0664358916f1c024b1426683df084210ac85d87e887bf15eca85410b88da4ce423e917e81cb243426684c70b921fbc26784970926148414283bb0a520eac48084830ca218f431d80e502164ef49e983812312504c4469057131a415422887e50fee23f2072c3bb1202120c31f863d0a520eac4868285099a131c2e487ef077e133c24b852101ca08ac5c786c716f20a0441481e50092107c1ef82aa81cb0a142e480e5046524064868285099a131c2e483bf099e07fc480822b01cb087413890b101c924060ff81dd03b6076429483ab0776243414284cd098e17243f784cf092e14841198b8f0d8e2de414086490c8a107c2239189111a24025bccb8f275a133435b92992b192dce5358b791f0e2dca8b8c1ed016245c27bcc31502f933de1268f7887bf0bfc19491b907be35244804a9b8a5e14c454d48a9915233da8c4d15b1a91461e08a87c7108145fe19381ba8fdf243424d8495077e0eec96b828522fe08ac00081fb25562e3c9d687ef0c7e44ce0f0816f226545fe26684c70b92133c11982710466087410f849300020e14072d0dd138e03926d0c6151b4145ce0b1919ea2db5584a3185e5044a18ec096cc190259243e48785d70bb21f84250516b817e14c43f3508fa75a08ca47ac2d111e938960f880790cb60b447128b4a851303043df82890d11124626d84909a2b3b6c68a8dc09f8714547e14d65a0d6423a6b1cd651aea093c6b14d9d9ad63672733c65f05ea149c7334599aa9a547c2638bc70b32545a1ffc9fb13fe0ffc5024e018c7e380286cd2d121b1220e2638883178d) (q (ReplayFast.packedGroup 6 0xe047e98d091092436c67d86df158a43d4015884707d63ada87ad221006e4c0a7cece391f4a0fb47ce50eb84b6224a86bc5a30c9d39f696b8e7c9c3b4b5c70e4d1da5ae34721f3d2d707cd369696b8da49f674b5c7d94ba9a5ae2ea2657d2d7195d406e96b901a9e734b5c79c4845a5ae2112051d2d70145435696b946888db4b5c2365073a5ae41ca6d0d2d71b411f7e96b87de84fb4b5c13e47e5a5ae1f927e1d2d71f85359696b8d6495bf4b5c56f48d7a5ae235a471d2d711c5103696b840c8a734b5c29c4d05a5ae3412843d2d7210d10fe96b843e9e1b4b5c7865035a5ae40d20cdd2d70335417e96b905e9a1f4b5c6874ce9a5ae33a231dd2d70c752b0696b8ac09f334b5c7cc4f8fa5ae3e3a077d2d701dd068696b81a096f74b5c5bd443da5ae10f2863d2d7266142f696b91248a2b4b5c28a4519a5ae1462463d2d7118d240e96b890291134b5c444440fa5ae103a304d2d70c11329696b8ca4870f4b5c1c348b5a5ae22d243ad2d710e9324e96b8c928b3f4b5c2cf4613a5ae184a21bd2d7086d42e696b90c6900f4b5c40347f9a5ae1fe21acd2d706b142a696b958288774b5c21d50a5a5ae502284dd2d721ed422e96b9556a1034b5cab34975a5ae25d283dd2d728dd154696b8550932b4b5c4ca5077a5ae4352838d2d72215413e96b90a48acf4b5c2b35037a5ae489a80bd2d725391e9e96b87a6a0134b5c86b479ba5ae1e6a7e6d2d72201038e96b80e28c9f4b5c32741e7a5ae079a477d2d711dd1ac64b980b114a90d6e96b86b086670ccc2708df686674b5c23d85db1bee429426490f8848b4b5c0cb869d03461fe20b3d2d71f9a09147e9809904823df41ad835926da1274119816706663f5c1144ff384b24fc27ebc5d52699059e9b6849d013209041ad8f7d06363f5c0b387309faf4d3411442459f9a026461b8fd304893f3696b820d10263e3c2de87e10aa209d49b64a2b859a28aa7e3ca5915da2d4c4bd91ff1525226e1fb889a9ef725cc5a18ae914aa47fc5474f79a5ae514c81b4e61818239ea72fc0b1146d39769bf91449cb702c452b4e59926e02c450e46eb84021baa72bc1f12409395629787e69c5f14d47964e1385a2524a6b4c57b0b0612ba528d2d728d22942438d2d703ee21c265ec1ff0da1265e06d8c2e81eb03d4223953080374b5c26385bd0b6e140cac1801b16f5233687a832889d3384c4668e5509d239841dc8e58919b233472d8cbd132e08c472f49979c2613a47308997049e38ba4cbc38b1cae4b5c72d8cbd00c613a473084b127564cec24e825b1ad2464c04c94a1132e49f272dce131cb648fc72f4e5b9cb60d7c7bc8e5d1f8e13242e0850709ca395c1c693109ef313a473083bd1cb3096c6b4489b87ea14ea440d2d7113513a67bd8cbd2a02395470993111caa3dec65e8e131ef2397c1c58e5b1cae0eeca838e5d1f8e47ec96b843d06b2133425883e9186a39642938881081213a27e3ce551c2614ec75d91fa9ef7384c1db8f791cbe48fc72a4f79876e08c472a8cbd1c2623341c68e571cb613945e385c10a7647ec1dd83f51cb923369888e12866712c42cb916c857f4b5c1388347159e0d246f581e321aa233415f93af066537766ee8f791dfa096c8264f7984ae097479b4ddd9b22382c12c8ddc9e7b1f0ca0b4abba5ae41ec5c749c9ab023b8a421c085010e210a4d4c9a91576272c16689e293533fcc505481da492207242cc8591392280a441c883125226a274dc085010e00ba74ccd6d27553a5625b9250822f2e3c08b4e8f885a45d2744c0db01f939fe2aa92d49cfb42942e549b9aa0e0a0238ac409262515c62b88259049638e22b8ce2104a63832246c9b929b10d561aa80dd18150da61b487150ce21c643c08571091a454262ed06307f20fb48544b2383de3172472c5ff11ca0fdc85c4363896e0d8a4dcc9b904b22c8a4dcceb304a63bb24d5c9b913de27e44d586fd13a539c6a2d83329ccf4e1c2928655227113b627683c49cc7328c8908ce09c634894aad82609c470dbc24992e69c3b12bc3cc95830c451cfe1e7873f2865078e0f081e28a2f145c7e6414fa5ae053a105c20b21011ffe22791728c7718ec3ff4357a5ae0d5a70cd2d7221d19fe96b867e9bf337e48e84df78cc2043a683c04b1a0d36761af8d9c9b1b144c8c9481986a6413a11fc535047d02e602680b90c97068c96b881882ef00540bb4293841e0a4a208c64b08210a5610782949a1f343c560433386663f5a6b9c6011c61042606281089adf4b5c80447ff8c8a1ffa3f9c4cd0fe5330625881f72135236632c865516ad220e0f581ed03de24522b1cd730ac614ec1f68df68ac70fac1fc8d6e84ff387413f8e2307da3c8a13fc3eb07f2386209ac4690cc214a40648cc525ca144c106847d110609fc73e8cb10d6e3f1c00a80c5026a190c2eb8f3d0c0e210415590171b4904d6330852912ea4294823857f0b76108c66088d90ac604d2662ce6303b60eec6c686611ce2083429492e50a2641fc73e8e670c863cf43038cc49ccf14a44ba90a51ccd39f629485dd063a25d48528f7a91074b94289820d242654142ee90a5110539c648690069cc720e46c6c0e526c1074e32a81d291ff23fc6c64cf799ee3b9a71dc3211ef113a63f984e89aef0aac664cdff24e12f9e8a68f090a3d26ce154958d25e514ee7478be71c45) (ReplayFast.packedGroup 6 0x20b45d549bd8ece0edc1df88b307763154260945115162f0a3b3c3ab11660efc5df83b718a2022c5ed8767077631da3b3c4710e720fd43898719000e1d243b483d508ae31cc0bf876718c625345cc8f7314ed1d9e3b383f50e721c4c3a483d518e617ac63a83a1909e4b52045c3b707560efc459847101160e8462883fb152d0e8645983bf07560edc4de84b501162a3c55189bd096a022c5478a9e851b11c48d2408b88ea11c45dd8bbf07f60eec8848bc50e261c6437390ed0ed20e841cd839908ae2ecc0458509030e091c5db82d905c60a345da49bd954a2a845dd8bbf1792131c1dd9109178a1c4c38c90ed0ed20e844de8bb30bd64d82550caa508e22a846288a978776442463b8a970e312a961fd8aa387f20eec62b4aa1953e13045454a9f88e20eec90c943d18ad2a5e0c2940a951f0fec545476788e21ce41fa87669517486488b93a286d313041b44a77898200fc1b5871321da486463a4a2187163a0c1ba434d87160d3438fc71f06e901de211866500ed26f6238845492770fd41fd8be091db0e2c1ba48b3981e22cc64f88ed174a0edc63083ab18fa0efc5e7921921da1c4c9b38c9d0e661c844a68c71077632548b18c831b7a3232476c8b3193e540463088ed181e24ec63e83bb077e32545e7921921da1c4c55f91631136320ca3b8c8c927722cc1d58c9e91db303c63888b3193e5404630847508e60efc1d58bcf18fa4864476873307161c8464e822f280630b2476c4c527e922ce607893b11661af4876923d11d9253623a847300b20e341bb48b3897e22cc02692cb0a7524ee12d8bce8147027c05148ed875a31f2459c47508e2093c12c83ad1872313463e90fb077206b4476850b02fe318464a8399113650d210dc2af043510de212914924d607fc33284372b5d050603c8e5723fa0502448c51b213521c61218e7121161274252812719c91f769e88f0a862f224436841b982de0c5c0dc47978da245e2316c1f50c591b460108087010a21c20a2c93b116626f43ee8019028a253454582cb14ee165c550865d144213d42818505151e2a94999879b0a5a15143c786d10e1e1e5a547ca2109ea2a8449d894d15162a067c08028944325345458aa10cba051445989bd059629dc49d81f10fba1284552830f0052149451087070bf615947804a218fba051445989bd129a2a2c1658a770dc7165c371494d929a1bac3ee494d8fba346c5108aa5154224ec45989bd03e202c43e68a96828b2a5c49d80c1116626f40f887dd151e01e472b81450d1a1a2454f869f0e7a2a849c28b1b06e204647d548b3850a43bc5528aa10fba56bc22584290cca2a3c49d8525000228841de80b106264454459878d09ea3aaa459c5cb076a0eec459958527f11f76551893b151e2a5c06087dd137a395455047dd92762a5c06087dd154214bc9478001154a497c51047dd95461f7454748ab8ff245623eeca8b152e24ec55084fb05322d4454f807122451b465458a8129ee0c140648aa489e7146c1ac440f861a37d21bfd04313510db623e840e81770db405d8469251e19843ee81ff05be0e9c1db848326a6484496684250026005400b894d0da20dfc6528975231e0a921bfc57b00420dfc45592310c46380470e85d90bba1e8427948ab863a22aa1bfc57b00420dfc3028d0704650dfe01092311c020dfc70e47dd87721f7213cc27905091f761b68cbd2422004c3ee8abb15d2185c30280bb004219842bf857b02da25d4a9e8233074e341e6f5903f095e1eec28f4cbd8fba2aec1b6861723912ba605d836e95770db496687dd06da02ec330860521ce00542bf831d12ea22ae7e982408fbb02ec23486610fba0edc31185d90bba444412347dd86da02ec94782850fba190c32285dd0bae424c9a990e7002e36d23eec4690cc21f721b6c4690cc20db41db861d0176439c00b836f26a232f4897436d81760084234928f0cc20db41db8869050a08844558d07157528a65148912957708841194a559ac6095412d8e0c906b358c71c824d1c411f3e1088f6a8f8f3a346b8825b1c35035e8be80d6885f3b7c770842f1dc90db63308469017600841b683b70a0621a2210c015004a420a20cc2c505090db605d836d2ae64bb49b88e2686db11a405d8661076e18748be85d90f9e11a405d83b70cc218748be802110d2106428184690cc20db220cc5d9017611a433084a10f9e0db60ed813320790b1629b90968177132c294846909a245f41b68021251e02ec14290850f8e4ef4847410fa1260a1205dd28f0a5211a4268866108320b148be810f09960ee406b86250cc2187406482ff22fa125c24982a91c4e03cc31d801f01d60e1421080f31a1233ec86d8abb01761f64517883527d202c427d92bf164d1f6613f8563049a096c7ce4419858a14a4234866109a218742ee862505fe45f4087836d0996032494783b9050a035c15480f308324ef431d8cfb158a218c52a856288330aa4010888308321f1c842908e883303cc14389c708321f6252ac0b120b6295412d827e8fb32c2c5a087d915d1317662e90630a760fac740441984fe43ac2b142c581920db4294846909a2189414e8661021e125c8ba861d0bba45f4265849509264a3c1dc841921ee517c7cf9271048e0b1467d89c7070a436a87bc66108d218949478419053a45f409b81ff23ba120c14293d302a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2eda22ac051174e002426684550a22185430086170c162f1425883e9178248d42aa92d508162ef470e904f1bd62f245d784b707160f5400183ab177d144622a8009099a01445d3883d17920eec5e283e91782155497a92d50b4a28845de445580121334288845500a22e9c0049235107a400497a44558a2201445d38009246a10245de84710bd618540648bc51ee611545c187a10ec914460048051174e11c45e08a770e261d2497c82a1176901460048511178a2f0c0288bc9107a17042f5901b179a040c05d8bba820711c41fb8043097a53fa028c511178a01445de87cb17760fdc08147cb801211d49668b83076e0e9c98f8bcd177e1d2e3918735247901465e18511178a002402883ed07ee2f045dd8555081244b490840518e962e0c0288bbb074e0edc5df8bab0ff22f32028c39100a11d2e5e18511178a00249668bbb07ee1fc43898749233230f45e0451188ee2f0a081c38b0e3e465201ec5111f99002601e81030f9600241da8bc4801300f43e5874b174e00245e6810311660fe49d883a7177d1d2e3e5803d10fe2f040048bcd020622cc1da874b178921fe081803d00121f2c5e688b308e22eac43f8b83076a0e9c5e28bbf0be248f45e187371ee61da40bf845890ff00f43e5810325da2f240048bcd074e2efc3fcd23d10fe1cea3e5c3b902050dde23a84732255040e01e80091166040c1bb8bbb18be2fe43fc86bd0f951fe687683ad0ca348f462843778ca2040c1bb800911660fd41f79451192231fc60287cb0d7a001c876894d247a31a40788c768ca3040c1bb88b30ff2130401c865106d61c7436287ca8ca300244598c050ca230323fcc8b30012317c1bb8c572762314401e83ad1775040e1bb803d001222cc0818bbb18be315c3fc93b1075a31423fcc10317260ddc62b803d177622cc1fc83eb18aa2f5c4408c5282070ddc45987f902060fd41f7893b28a22e7c63f8881a5f63dcc1a6c05f00ba192a081c7f906ee00240818c91180a01143a6888082071fe400488b3137a010c3288ba31912002445980430ca2040c64c822f1852011c260834d18de0f5439386c5259630321a6c0632a5610940444103808e22cc0218651004200241a68c8918de018c04481370296054c83d802f01b2040a4dec7f9137a00244598c0d18062f445c4925d25f6301c3b2806317d6001c1ea8bfc937b002445980450ca22f945d1835719111fe64598377007a2f141fa87f9008a2eaa440c3ad18ed194626086508ff322cc260803d00122f345e286518ca249723d0c00712991d369ab923c86ef00f400488b3077a0ea45e68bbb177e48f439d90ed0d8a1c4c8848ba714ee00f445983ef17822f0c5d5803d00122f344598259176e06c47b987cb1705014623a8b36807b22cc028803d06ee00fc25d836b04b61c643b4925d0e9a0ea4602474d807e12ec1b587190ed249745458c7708ee31d21bbc05106ee1d341d3876784b62ffa3a6c37718a200f40288009116611d42ef8c570be20954618934f1bee2d822efc47718a90dde01e88b300a211d41ce87370ed249741bb8c5708ea11c422f8b5a86ef0ed423a839d0e6e1da492e805a807b0ddc23b803c87ab11d42399402807b00f4028805b84b6301201ec8b300a20fd41f583f9007a016c12d8c0080b7014422580a900b60f541d09351092e4b5412d8bfc87ab002462780f10789016e225808b074e016c1d0c25b17a1016e23a847325da4d4424a849722ea46e412d8bff18120e7426c873304aa1c845f7837d0f42016c5f54051801222cc23a847108e60e8462f8c8900a20ed464883eb07f232045f29351074e4bb424b8c7b19324b54048839b18de1ccc26c872106fa4b7c02a92fb174501460048c890742317c2ef8c6f074e31ec02883b5192101460488009116611d4238850f07362f9439b80510e9a439c1ea84972719177e00485df193232241d08c5f076a32443b383a718f51d9e00488b308ea11c423980910a1e0e6c5f287370e661d343b4872107aa115c96f8c8102fe3dcc5d1450f812211d4238850e8bbf00241d08c5f08ea11c49768be5076a32441d38c7b0122143e8c5828c8743002464488b3098200242878c6f0bbe32040788c7b07422a2a078c409070603c423e87f88bbf002445984c107de2a2c1ea8c7b0e9a0ea438c87391921143e004850f193222cc23b8c910e721c4c003894d04622e8a287c03f116600241a683a187ea11dc64843998116317a1bbc009007a3222045c25b17f100f612d8c0280130edc00489bd11660eac3b383bf1776022c5eb83bb18ae486439d87370e661b143a687690e42143c01e8c5307d60f5201ec03d0742313c23a847307320dd41bb867518b2016460d822f1725143e1068c31049a2fe21ccc3a1189e315c1cc8a8f0a1d00f62638c5917f200f4108450f81d20f941d08c4f095e177c28791bd11023dcc62c838f17252a3e23a847309aa0df402a805925f62e4a1ccc471094a125c1cc8b931ee605fc22c85eb0a550e6623a8473071e01649578c5880131d9c459847508e21304004809115160e6c1fa873b0d8a0eec1cc43a1a5aa102424f8380873330ac6024009937a1d9c04583bf11662e9c00483f507310026004839987762f12004c47508e211cc53b87130e32001c87687490ed20e6c1cc83d508aa00242458bc10bd60df41d08bbc94ef) (ReplayFast.packedGroup 6 0x317a082c8750821000e0e38003020a2e4c1bb87230e6a0dd602883bf075a194462f41058006071c02883bf075a317c628923d0e661c841ea8375020a306a0eac095012e2ea2001c1d5096e000c47641d583aa1c8c00387350e264dac03f8c0d247a4dac5ff828d875a01420eac94d07aa07549888c09045e2faa0eac3d507b208b45c6400380a2001c001871326d60eb45ff41c7877201420c4c3d5183611d462c931f04562e4a0c1c3bd00a104161178c5881e323b41ea80f104622f8c6038c2281e3253403f8ba31712022e02294ca80ff0efc028405b973a307c1178c8680a3060c1d4818900fe2f7c03f805b0312014423a808b0bbe185452e408b81e201fc0c18051269e185402d808b00a2451c38c876908e2115c12a8c3281e303c41d5818281e3322403fc05b030601440458471038e041403f818508ae1d943b487490e321f2c8a383ab030631bc0788c8080ff060c0c4808b001215945ec90b1075607545ea8be5170a01fc71f8be2820b0144045818303120a340828be307562f948a383a10e250416028808b007e11d42388473030a115c3b2876b0ed2001c34d8719274612141be800b0209075623d800900c64e4c36390510b3e1544a5a85db0b09071e602818917c2022c26292cb00b60144045803f1721016e04581d507ee32141f88c7f073a31a402d828d191d016e04581d507ee321400480510b8220f480d805b038d07560c4808b17c22f7c1f48bdd073a2f6414681d517c50e86003894d07aa2e141178bd4873b03c40c1428d811612dc028803f07161c7c1b341d5801206240288bdf0b8220f480d83a1038d060e0c1818900a2022c004847103aa31dc5ed8c75030a0fdc22b87690e321fc48a38c79074631ea0eac18303120144045803f0012486439b876903aa0e743a684a9051a0e8e2e0901b10790a360458051151612dc0c48c8f051a2f8a1cec0510306486487687130312022c1ce8be107d22f741d18be3096e4d9c9fa8b85071630f45ec43a38306022c1af83a300110e760c1808b06be00241fb83f118fe0e7464783a3907a170480d83c4873b060c04584b726ce55fc5cf838b187a31a20eac189011601446428bdf07ee0a320c1c45f030507361f89198830752d40c1847508e211ac5304183831200242b2863508ea11c40e6862f08e6060c17f861916ce2d8c73c882f13fd060e23b818917be01440c18c4883a30e2c64c41c78312022c5f283f719210626004847508e211cc0e381ff03124b145b184250252229c8a4859d2756056a0c4c009038e07fc0c4855522ca109409481d1087235b40ad93ab08be4aea0c4c189038e03dc22f91e70002037c220839d0c8610948a441d18b2a10da0e3c47508e200840e3847708be11ac4ff8b391306517c7cf807919922e720e3c009054603dc23a8471038e07440ea83a313fe2ce40a089828747062423a91b9248a1d5c3fa808b00a2311c5fa92190607350c39d418987560ea40c480f700120a8c1d18445248a54dc1ce830308aa56bc74c912288ab3e7c8ac90011ada0e12181c0f70756002415183a3088a49140c49537073a0ea418192bb1f3d0e7600485650c6a11d40e681c70c5e11cc5ac8a5f16ca0e7457943a3a69e3612181c3a907560e8c00482a30eae062423a84452a6e115488f830313f62c5c4268acd059630fa181c18900120a8ca9b83ab088a0ea41d1875701ee159431a8475039a071c317830308b2291c58f950f23990c0e00485650c6a11d40e681c70c5e26b45028303239911660c4800905461d5c1d483ab0746111422a911f2a6e022c1af84750a1e299c5688af70596116459f450f83120024151875707520eac1d1844508aa447ca9b808b06be159431a8475039a39dc2888a39145a0c141658459a4e2230a22ac0090aca18d423a81cd08e62d6452f8b1913fa39dc5b243a380120a8c258847508e211cc95d8dff07462d8a1cec30b2399062615080088117014422a808b031200241d383b7073a4b3422c44a989522f9222cc00926a61e841da84590952096c602850f17fd12a6648850f18f5116600484d121ce005c3fc800907da11643b3855522b6220420484a9071e096ca90488184b632223b3c25b190112a612d8c6e88b300245c48c0318020e3c2aa915b08122ff21cecc9904b630220c4c08b074e01440c4839d08b2312c12b8c0c88b30edc045439d8312022c028800926a60ed41ce825d188d0626045800926a601440c483b50ece0e76004847508e20e7412d873717a230143b4818508b217ac41e8c02831300240c48399a6b612a400d951e8313002464485c1194a20f2045c051073231540458c5700a2002426683ab18a2486439b8769031210f443fd44d06b230d20c4c00908e217ac30b84590312310a3e5c3ed2331022e04583bb18bd022e04580508bbf118c0b881fb036d115622a87cb17ae014443f85df18ae061428845df8f96177a43fc46b08aa22023e5c45510fe112c3e5888183f606dc0b8847508e22ce243fc3b500a230141db825b19211f2e02883b7076a1f2c28881850ff3016c64847cb876e1e861d08be48c2b0614642451188ea294a22ac00900a24d4c1cc800926a62fe40048257049a310c9ae8c3087b30dd41bb8ba080a300240288ba708aa4d4c5dd40e18a9e03841ec4455978611545e68051174e00241518bab04b2)) (q (ReplayFast.packedGroup 6 0x2032248c0410f9d116ea8083b91b9d0c0e11592c72a02022c054803b09224b340fc83b50606130c1b78495092e096c80a8f452022224c8058211030a388c35e92db1fea43842ba8cfb01b24cb4659919307ca09945d48df886070ed4a808ee9074e124496681f90152022c772884b1dbe0fe42f8809106de125c1818b8f07ca10b4881918508b50c0e0548303017629b2248d2cd0c2a08ac96381f9076a0e9c314825b1dca3b9c7508edf040a1242314c25b1dc11856045950120060ed41d39011091e3fea1b6d01108b23ba20fcceeb077237441db825b2031022e0fc8e510776022a0fcc1f91ace0ef4045433785de091a045c08b1ace384412d836d1ca1022e1df86151c22392c1dc8e45011635542728e4704624c441c68cba81170ee47228e4d01160fa47248e4b0c520cdc61e8e46866f0cdc72746299c9e38441dc8e45247e32ea19bc38b066d022e1dc8e451ca23844416871d0d8a022a30ac3b91c8a38440228e4d0a762fcc21c460f8efa4c7a1b6c24d020a38b219bd3111c2107e612d8e10837307e40dc4039807e00e40228ca2859f270c16882ce8447276c572412f844604ba0c9c161046e064a144c11f03e201e414442bf98324532106c0b112e5060629a853704ca0064a0b88fb099a513209ac32d02c20e72082c1352512028414285131b1a0414295954701ca1d5c15f8ba90465041694480a1050a144c1218663020a1d7209ac271030204d411941818a260834072852b07760cdc3308180866f144c072852b0d6e4eb4179c66123e508366c68513026a3f4c10686b719622ea2106c2f30a2614ac26681351fa609d46c6820d08fa11ec19b88d522350cde43a81e7171e10aca2c888f0e61083613882f304ea3b5c289852b099a04d47e98d8d041a0cdc43a8b8f08fa1e9cac64337a0860bcc289852b099a36340ec88d511c60a9a179c1351fa614a409a8271077609d42898d8d041a11ec23e836d05e62ea443a81e7048e2e3c2ee8903066e5162179c513041a235465882f3115a210c481816c86db4eac1b68629196104d62898231026a551a0c0c27501ca177410685130c9e1f6c1dd810512ea3f4c0c092870bba083430b82f92a1a210c2ffcf9f24e104162ee8d8d0a26083417182ed0bfe0a1413a864f24520eec31080c9099a42ec3f983bf12060a846788fd3020a47cc6ea85ef1b9918261dd86208bff0b8c3ab45db9f4e2024702459f82a2017402f90348b3b22443f04595a18e3d3a2afc8571cdd1446304828c8a1f1cc481f8232897b4f3c020943e80cb019486544a9996e328c12c8cac890b4eb4117927100ba02e223ac14d14a111ce01b94cc88b3010422c447187d60fb429d445990aa1b0c34c86bd0e922ec4aa28451220d115e9d68047294211569ea87612011082e2af820b085511062e084e12a3e55cc3ef4439898246a221bc09924f90f7e6978cbf1a550f66368916887af099400c87ba862f09d4a2d408da2ee569418b4003800602321eac00324650e8e00190f08743000c960439d800649fa1cdc0030d65075e00181d686fb000c33d4377800618e21bac0030ee90d5e30786050c9d0c0e0fb81b7272e07843cb428d8cbe0f7a117c05f24e1073675d8e32838f17fc472889b1d15040e478936f10e503c632b80e18eee072c6d4407f9a5a353c1fb8cc280b717144478597120d01462648551095d00260ce88448007002402d84c900061394028930b01e101460e3805b000638fc004400380062ff4001805106ee000c028805b0772313c633807f18de00242e080e118ca1554a9185eb02062f6412c82a31889038600180510772313c00491630e261d240e680e117b20a8461d405b80060144117805b0772313a02dc003045e31b402d839126222ff2117c05b00e2060e858823280b70a34001800900b62e745cb8b8903062e7c61586c30e3620b48b183f7173639fc5c2405b851a016c0e3cc03060601441d68c75247a071a02dc375051a000c028805b045e0d5c5ec422f86ea000c146805b17fa014437886c30e3608bc1fb8377877a31a2117c28d0fe20dd202dc05103aa0084023818300c60eb411792fb005e04dc1df80d9187a016c021837722be2ffc3a68c0c80b70144010804717c22f445ee83e900b50dde25b86f10d7a4b7487683f718ee48f46484375851a000c0288c8718da2e84604818300c6011c2628c8f25f6022401081d517c604dc01783f701b24b72146c003001203c414692cd189e2fe4031837525f61cec5eb86c50de23162146c05100122e4c2689368845f018ca50418989922f2a02dc00300a211d42388473075a20b438990ed0e920f5c00680d9073600bc0318c628007062402d8003190e23b4393916f1805071e1df8c888313000c078c1c718a9016e00181c718aa01441d6807f0006016c3918735191248f463a405b89ea000c4a683d500b500f63e184c9178e00f4257400381e2000c11883768007000c0c4838d01e20a34117837d07aa1c8c39a923d04622e621bec231171908be00485c1099207462738506831303c403f81c718be0dd439d87330d8a1c841ea8c1b045e2e4c5fc8037299503c6001805101e20efc0e381d081e30a340e380f118a21d2c0c440f180060a341c584bd18f248f439d87330d8a1c8407892cb18110dde0e3837700fe317a1bbc003071a01fc5d141d183a2) (ReplayFast.packedGroup 6 0x41e41d384c48ceb4c5c33a44c58fe614ec70584c50896007c00e90a1091e42cc6ee824d06de3eb424a849720d632cc48444c5876a430a21ac7f30a7601847b28063212a007c26288772186406496586bd0d864384876871b294e0ab41578901086a46543f844358a760fc485980f30ac210d44d9842d214230547d647f3a17e05443f987671bb91fce02e805f003a02e23f8c23121891f8644c8fd887030e041c1849f24ed1f662728bc689c7138c5e3422596a60b44588412d86365584147944b044a43242f2812c8f870d1c14247c19f2a28523acc7590b5a357409e8e968eb314ec09e8d6089830a0c0a2445587421e0a1ecc7c1270d07de3ed85ca836b1154260419f8e4e18541fb8f90827f1f0c84d408d822207dc046819f027d06ae08881ab036a0f620e1c7590d2210140e781c301a5091605a82448f9f136c8748e948f9727544154727908e1c9c127825b1b551d3e9e182488d67352465a8c5c8c8f1acca5e44ad8b2639f213ec27104f91056256864681db03b420a4629802a1d3a01dcd9d0075089e251822688e719743144045808a11ca3dec1f31c25078e0ec81e28f2f07843cb440d83ca10320bbc1171e764082013c02702ed1eee1a88c108f5f0d7c3d7446d899211b23dbc52915bd1e862588ebc887f10fc4774647892e191a1f3c1e507cd1e5e0ec88e2881b076c206477d81822d723bac28f05811dae19482e705511d9e82a8f9e87d31d9c7488e6d07d23a123b3d52707ee3e1220ac415129e2af23b2c2ff0ead1d860c986888ebb1b7c67d813d0c291d6e1418228814f008414290851052039c05344a98952398c12d82571a451d3e012809910510d36023843726e60d340b742f7aa364d8417b474d877e0ef4311474b83f611ac8aa474983ea07c44f44731868646d431447279c0609347d2472395ba274c1658ab0844f124c24e82271f351c7e569845314611c5e2cb85050f351b2633285051f9a202a01cc039262a33540198d828cf3197c17a864e845f051c117441b808210a46508d9d00764f8c02f80610836367401d8ca100820dbc24b92cd27c611f47379008808352640208b2e8c23405c2068fc103cd00ee6b58d83007638520c9d1270df2064a2acd32f004249f4023886508ad1536327914d1f32171a28dc5970fa913067bc83e488ab508480b436b803a004c22a4207812604142ba409381263e2c217820705463d7a103ccfb076e362c049851b040e09347bb836b19ee4d8c39c436b8e721c643c083f5098a09246578c930bd618442d285bb0ad642a42a4834f80421f82103c0931d5e023c67d83ab1dbe143428d8ee5085e0edc6c5836b1dc20a8c7af87390e261c643c083f50982081c1a78679093e152442785590bd618443b8856b0b4a41745e38ea109b633da1b5c03f07d256dc876871306d610e425b854d1ebd19e607482a31ebe0f9439c842d29c510be67d83b7011633ec28d80931b1610bc262824d1eee0fdc9d1871d0d8a19e442a8f5e8cf3022c1268f77030a0a7c33c8f66885f33ec28d8093085e0a7c4258ee51b16022c761867981b630bc25b854d873233da217cd8b0126146c7728eaf100a022c67d8f5f087219e43898ec321da0eac76f8c15085a03cc217451b877633ea049ccfb077633ec6cf83b70a360eac6e58dd11b82367c6e286c9011635fc286809307ea20b4389871921da1e041cf95b7085a371c07480f307ca36cc42785eb0a991b266e08dd122121c7436288551afd146e6bf84cd075637141dd83b71b9610f46e0824b1b7e185ca26824906b20a7c97a8db30d92371a19bc51b066d183630688a08da3195c3db8f4886bb07ec09f419baa0623fc12582571b5905be258917b0132065c0d1886f005e0d7413980e2822f4b34155804b12a212c40b783b9022e05340a38085199243546c2416f896205bc0d18197016a40243de848482df012c0b78085076a33020b7c04b12a208bc044805d033605bc3688dda82df08bc025808900ba05bc0fd81e682df04449d6816f0096439c24a82471af51b4602590e7092a254496682ab0da202a46c281fb25351b460428f9e8b3f0544024859f01111b1e60986b31bf63cca359c2591b291a6637481051a8d19ee2e08d55017635b217dc4e527b909261248cf907723f8c8058ee305f609647ec9373077a1d3c0454249877e3b8c6e48cf9049a04147ba41a5a25209248604199833206940f3465196e2058c6d446398846175231ac0451971157e021804127950ffe2e092ed09960aac154820f07fe0c5417382970e2e426a1ffc5c125da0aa415585c30b760e9c1db83b50772132c963822d21ce00546b28e690abe18d421182ff0dbe33ec3ec8615027a56bc4e58a0913e2278c48d870307fd18d61548e6905564714163939706521b7c67d87d90c2a04f44eb455f8552083c42f8443093e077c2af462fa13625d2314c65b0cae2dfa30aca55106911c650a8b5300f226721b6c36d20050fe623890b307f23a1a1b6ce5106da4062207c40f1bb10b3e142822d0955088e1678222812b026404a84188923306484d445ba01e43ec4144459a1c21b9c60e927a86071d6c3a841f9860607e41dc8d7e83f30ed41dc845b01160c0c6e58dc707da116496681f888b7022c181822b258e540496681f908b6124436087810772372c1fc85f10a9a36cc07983e327fe))) (q (q (ReplayFast.packedGroup 6 0x2d0c03c826b16ee195c8e1426b8afe177418e86091129033e2338a69080e2c94186819114120b744c780cf16ee15fc03b8b6d023e2d0c03c826b0d41101e0c88a0905ba263c1008283028a02fc20680791685064616e846714d2263c05895af0896118459293b3080e2be40b0819088c30b74ad7844b08ce29a44c780e10cae0b7c5bb40cf931e2c94014870d0d221ab42338a6901620c4c0f681610316033c09c876f16b90b762338a6905ba0c4c4c780b103da11845928283028a02fc90d868903264ecc57c446185ba119c534898f016207b4014870d0d221df406942dd96ea2ddc24d90ef164a196c23082dc89372ddc5ba8a0909364a3c592449b931e38945a1446188ce29a44c7844b08c21942135c26b11d511be282958a88cf119c0008a0888cf119c5928b43131e01e40648b770cae0084237849b16da047c251812d15f20c1413591f089472d0c2338b25131e03245bb86571c3e2b4a24dc63908df119c5928b43131e38945ba44679686263c0008a0900f207c45ae87bf0d12449c3f98af9296e1302206c98f0cce346c1a58a6905fe0c543d4876115f1101e18990ef16ed06464c781ed03221aac347921b09810c0674d815485bb000453482dd131e1df43bb42dd8cb656bc5ba40cf964a1df4067426b84d607d419d88eb14120b445ba82850b2e008410e943b277e34ec0f28287051e2be41808399121e4a4c5bb823505ba3a921ccd3cd07ad0e064b38b2509ea2c2c58b852f01820e044f187290512395c59086890d22108c39e878d270a43941b88b29151a076c41c438183fe0e04594883905be10944028b268703030429784f521ca1e343a28231235a448c590437b9cd2205a16bc409070109fe26d8e9484bb0f6c9d59486841f132c5e541f78afe008423781c1064e26020e0c5d90bae3db207ec27f04b6158a06cc58d09be101a028c0510b7a55c2040cc1722860e1a01ec66703ed0016021869b01fa002c00283fb1d121b1407b835f18560e640e0803d120215cc1fd83e3080210243798f35041e3c5201ec6c51856020434d800507e2010c7448ecd007a3c741dd8f21077a361c12e829f1de502060e083990d8a30ac021869b01fa03640058e8926261c5420080811da63b2425b820f87160dea040c1c10d36010c07e80d92626155420694e701020e643628c2b001603dc107829f05ae08ac9ff881b02a6550421187570bdd0b5e98984010e2a0d7c7738edd11be126a0a9c15321aa3a6a0e0c08104561a6c002835f00863a241fd83f101fa03643628c2b01023cac33e86f7007a002c1cc8f1b29ce10b4792956f1e2e4c4c79384b71d9e003475493ff24c6070414f826505ae1334794910321da1c4cabf88dd24f21a6216bc29f0aaa0b5c97892f50dd2119c21b42d78492169416b833b050902061cc86c51856010c34d80fd00161a1425184e10102336a270c35f11b5128e1cc86c51856010c34d80fd01b2002c00283f11d121a141af84a309c23bfc38a8cd907223c7a270c0430102337c66c84b726261c54200837b19ad128e1f883fb008603dc48084a329fa3d746a644a380860d7c1f18401081240b40408d5f1a82126e25b837b89b20dec00387132afd0e663628c2b00861a6c07e80d9001600141f883fb007a3a24342835f045a08c41cc8f1b1d9e3cac66d931329ce02049ff81c1279e13947cc818887330d7c1cc89011e46338c2b0849b0fba02021ccce3f1aaa138424e849f09461f7c787930919b900f61fb80048037006c1cc803d0a0635b201ecbc70af200f21ccc3990961006e80d86170962006a26bc5a909ae3082366c453016250a21bfc2d1162d035606a80710ff20dfc0a285310fea02fc39488091f2e1b32394cb2716161f9c4f1437f86fe1fe44048b271616278c58b8729164120264048a0b16de2d7c1448b4490130b444f88a07053227ea3fcc99112360b444b340d58fea03544b989911f0625fc4078299131503563fc81f500e2197440480d50d1e1c2c8da86910f1a1a24893880d028a44fc12992c2901f109485a480d8ff207d4038865d10120354347870b236a0bfc01080010fea049c9df888d08d22b649184809800201c406091c314b91fe64b387f912ce000452481ed00e22c5c5938b0b0a5e1f8a3fad3e90fea19744d488fd000228bc058939f061a54743848755238601c48918ac510122b3464b8b5e901313ec1c78ad516dd1fd64d481ff0fea2c9c5628839084a2c5c402c29916411fe60608b168feb2c9c32c89a911fa2b5c29287f5000228bc7308b168feb14bc58b47f38cd20ff23f8c99f130a24fc49786fd12b91bc64b289190596252233ac453101d18462fe8874898b2184155449b881249dc969448f8dd24dfc6a9443580c20406015825b1b61018679b8101258e42fc0808435218a0184025802125f60754a50853b005e04dc06c8bb9134910d608083a7020242fc1da90c31c160184850843521664bec247853a886b42fc0308101098a012c1b78495092e126c21a8610898b054c9f144359c1609348c98fac820341e485f806125f614ec43b8e2a80c308c486280611eca10d43f9853b00c6425485f86f10d7a001c08083b920f20e2c33a92ce820310d43f980611eca018c84a805d217e04dc43a83b9203214ec0ae90792596040435e90b321c2529c15682af120215847374435886a) (ReplayFast.packedGroup 6 0x4840b28405072e2c3c1e880de88631f3458443c7916e02c45154379899a185c9ae951b11990d9e0f681f514890d8e0fa802923661efa0b9cb8f02e621d213fc3bf1215094685887d9046506166558cf3049a334201fc03f1da606146578ece830b00fc769801b120217ac01f8ed3076e3b1c1dd8ed107ea0efc6be87390e261c648708781091216945e38c930fb2139c7628ec91d3e09449968ead04ca28ca01fc27f077e00fc1dd8ed10bd63b0c6be81850c2e24042d683f51c861ce20c2cd7d1d8a09440c2403f807e24041db83bb06c63b1c1fa8ed086c70d8c427803f120212d41db83bb07560efc0828ec71da23b2c6be8ead2746143438990ed170230547478ecc86c700fc154427f876e3b1a0c2c1051d5900fe1db8ec7077e35f401f84b707563b2c1dd8ed1099a13d45f88ec30a424d84756951b06f20d9c389871d0e3243b43428769184e3054adb842d08623b349628e0f030a0fdc22e81831d9220841e38ccf0b220d8c13f86550b520f520c1d3ab03050de627a839106f24eac667459184563a7a2c6c3bd237116160b081d68aef18f42058ac08ae34ffc1f18d3a8ac74ffc1f1926f22b508ee11d8d648a73131c28185bb0a7115869a385408abf0c6c8aa4555800a34f22a9cfb31ac9153611a91c88a8b2cf44298b088a3b0ffc8e445199eb6165c00d92b28a2b13fc12d9131214d13fea6984ff04b6069a181c75106061d4a270c2371c61137e0d68756898304dc13744bd835a3ce20e8c4cb03a112b6265850685df0cfc384879f0b650bae17782eb054d129e2d385ab0b5a0e8a236c80106510e4e79a8f0b07163c521bcced307163b221a1d0e321150c667148ff0862f10f4266887e8007000c3c642cf871e43d2135c2ab05520c5497941898cbe09aa0c3c0d10e5e0e4a0b3c275210d01fe28e84aa80a314c41bc401b86320ccc124816700361324a21951f062e12c4167805104620624116881308da0a940c389c71f464ffc1f184a3214e53a403f8e07097e523c2e6418782ce1324a2183170962547c409846d0666092402880c90632006c28384d5059e08c40c4822d030e0ab41a184a387721ba21a1c4bd287e4f3c9f894cb0d7a4384a4588771a5a49ec7a841878bde1fd46ea83b9287e0c9403f8187291241a218cc3330492059c00d84c92a3e0c5c25882cf00a208c40c4822d26a60a847cd89c7064a3fcc9e7431782ce3294409406f83be078403742cf859e0a0c0b384c9062e0d242334317862e0a0c00d833309350c5e167828302ce132418a8585094a154c2ab93a6859f198c199831706321774167431780360a0c199832309350b3e3a6869882cf140c2de8021062e0ac40b3834326ea043408a82850bfa0b3a1a1c2a3003601446a58d8482cf059c199823100360c5c1a1864d0eb90d0e2818021056215fc0b382310b7a0ccc2648285059e14d40f081dd1f9a120c2358c19119a28d43f0431780423e3c19985030b7a16dc796854c85f31e143ca862a82cf0be428182310b6e0ccc2648317068619341de8021050a40c4251816709590d0e18b8503066613247cc8343270640c42538021095b076446644a78042006c2db85bd0c0602ec28a83c486870ccc18b82ff003616f4028856509ea112c1518619076a11e422f841b095a14b42608883094e137c1a18a17235e26d21a1c6570da20d0c509891f23b627fa26fc9e913da278c4f390e5227a452a260c5a5098112b600d85bd0b4a0ccc25684c186760a0c04081b5214e53a4aa484bf04dd12b601083331f9a0afc19444a793f227cc36889de862f0ccc2ea42f989621d5c281801b0b7a0ccc1588f8f059e07749f28d8480a30ccc806833300a20be49a4948485f3014417c951f0bb23f3217cc0510666008423682f280a308c41998fc9228608b440984a700a2191428182a100420a8c17c8285062e12ac1584051866608c440985031f9200840288f99059e0ccc0ac84a785461d5a251c57707ae1e6a24dcd5325c21ba2233c5190b0911862b884e8866713242e0847b12ea0ccc2ee881288834afc3e6889c866711846aa84e70042110426485c12886547c199867b1c7e006c72e8281046207944628640834b06940454461850a17049478812880f14bc203440d8abe3852199c5c109924bd400d8ca5066603cc2064427940603ec532440da58a0a92203c6590a890b768c48d4901d2071a0c8c0cb0315020604080cf0dd6064416e899309822d1c05f82650676278c3338e570d12449c89f83fd1ff90b760c880cf05ba199c14183fd028a468c57842dd819e0cec04089e303220b74292846b03e2195437580c10f9a4a94054878d21561a4472b828321fd0b760c8866705ba0ff44ad42dd85ba033a0c8c6eb019e1d5c18a819113260b744ad4191867602044f1819103d61d5c18a86eb019e101c57e91ff0981101e32a80b10a4a487426041918eae0c5437580cf14da0b7451d408185be0644000953303fa199c141808114d90b768d184c083230644067828321de05144c991ff20662bf2135cc410b8e56e433c917c832305fca9981fd0cce0a0c040c145019e1494ad783bb089610a417f82650a621eb473387850b9e17443ca84ad094e159421385c92566020411883b50b224fc40ac8fc9053a431c7bd90051681033e0678af9080e2c940c88a0905ba19942338a69131e)) (q (ReplayFast.packedGroup 6 0x58c59d81bd13ea04e408c8b110ec61abc3b28546837b295c2288163167617ac4bc80c1037a396c85141bd85fe54cc830411994ae2d3c21983d10ba22cec06787ff16920c4c0f585d102c6151c35386ad0f6a20cc5a98423220a10744bc8ac702320304197839a8273295c0f5845102c6195c18891bf0e1a25e434880c117161efc09c875e836f0c3c32b91d701ff030459d40b3865607cc752870d03f611ac04880a90e121a7c09b876f0242057c0dd80b308e2165c7dd40b383e60b440a1409181ee04e4090407b803608ca01ac25904ae379a019c1ad1a9500460ea927c801f3bd400783b91b01003e01a80550152045c66983b7074e0ed477d8ef11dee12cc285801126a24d4c24b8efd0c4a17c40078b4700660fac77980e9248a0f92007c38f1dde4b547798b8107d6152c39b800f0f0213e42b540338be2296c058897c80230edc77d83a71de2142c0488353076a3bdc08b8cd3006602a427481bd20760b5c0db8ef30d0e1a5406e8b8107da02cc07f873b00f201cc41b8010806b4bb4054811719a600d41e0807a806b0e9c1998efd1df612ec97684e90996045c669803301523bc416b83530122142c77980350a0e074410784d51d463a9c10290d2806b0ccc77e85a5006a3b6216bcefb1de2360404883f122060b5c2168055232e005c1f283e1084655ca1f8c4051b023bc404880f700661ccc39a872107e2036c76283e30802102477792df00aa0ccc155440580ae016475184991ddd0fc677883530ce608141048ea31d8a12641f18eef08024b7c116805485af142c0488353096600cc881842d05ae03cc7778ec500b2136410480db0cee1eec35c840112a906de285809106a600cc8768b8122063bcc21682d701e63bbc7628059041219aa03dd03b037a13a477b80711db204f40db83b71dda01ec4d741b789d20fdc1db8eec80f713a476c813d00f60ccc2aa8efc80f73b6409e807100aa21e425b840500f5015602a864708a901561de904500aa13a40db83f120451156825805509d206dc81183bb208a0fc61fb83f0886307d42b041b7836e0edc82541b7877252f202ac1b7077e01546ab904a880b002c1a043f1a3f63be20dbc6c7020a066a02acef9069a348401b810522f605bc82581a3032e015485c8f4b1df212fc7ed910d036e1af47d890e10dce0abc10a821b04ca0b6497041b78c8e0264026886f22f6068c0cb90b9036d05be026816e844b00841178224878f43548e442c98b5a10d215ed2cd1f9d09b60fe8870847f071c3fa422785fe28d4a3185f4844b012423a417782ee13a20ebc4850222386493e41b7869a08ca0b5c42b27fe1fd20b2c8d916aa194c5a941218152032c0db815f03ad03c62e98832818b0a1400cc0190462006406f821d018a05ac09081650c923eea062c0df043a0064a8f80c501e204aca1d9043051e55841138165265e0a8c64984ad1f4610ac0b6d15b09fd048606f80192a3e031410e824702d64a4c0b281e51bdd03c610e8127277a23143ba8649048e4a4a00cc0df0032048410e80c502ca558412380f0818b09940624121843a04ac119822f00924efc3ba85fd0c924a4c1238cb120e24eb200cc0df043a04ac1328019093a125429a823f024208cc0388e9b045e012424282c10eea20a414e82a10d6e44ec6ee85450d8e39ac2d68b1306c625ea090c0df043a08cc06f821d047e04ac821826500323a6c0b281212ac20aac06480f102da49f435b86e881e3037c13280c5003203c4821821d044a059409080c9046649f4155816d1a8d089610e812b046649c40248e35271d05ae06f8265018a00640789043043a547c00d8247054e0a4c263816a8243037c10e81652ac2099400c80f1208639ac112812113ee277c48b89f513a62eb40fa8a810ba616b46c94225844a236473580df2ac20484292854504da17cc7f6426d8a5e2c4c5868add20ce162422a416581be087413280c5003203c40b282bd04664f8c025938f025e0174324828f252609b412342c393be245c4fa89ef175a17ca15ec21d04ca0064a8f84cb1f360a4c147824682cb099400c816501be087413280c5003203c4a1d904301be04ac7d1842b22b63d3c14f82c320fa08cca74863d0c9236842ac85151bc61f1c1f88df282cb037c078821d025650ec821801b1f4610ac79840c581be0064078943b208608749d680c5059208fc0b2864907ae4efc16181db046651ec00d84cb02d60a747d1842b0b29059606f821d01e24eb40b281db03f64efc119945f0036138c0fd8c8b08f245f20b2c0df043a03c49d682c9002a04ac8488629047e031482190d502ca037c16182bd275a0054119801b0556324c7d1842b07c6465c27f42bda75a005414e82331b4a0324aa3816b8856123a0b2c63d057a166c11984c905520a9c6d281b108564aaa078c21d0256049c9de81ff0c9203c400a90d5212103c69de8649043a049c3ba812b1d3603c4809412185fe558456440f1848e547c11940df81e211a406f89c701e204840b5901c8243037c4318121018240a2090c0df10c651f43bb40f181be43cc090901d01e2114c3fa40f1a1e6218c06f812101e2407206fcb1110c6037c879812106ce2c4c1e38430824300044e340df938e00044318367116e11a45848b1116262adc2c589c710c6030406981ff10721a3434487f5084a1d5439e8b0d2376) (q (ReplayFast.packedGroup 6 0x13ec32c81350f1e1e9471b85ae826b1a4c3518e57039e2c6a06bc13508d2035a09ac469039210a421185bb0aee04d427a82ff0afe197c0e0828d07c21484854813f0a7214b4a1d84af086227144f2943113c112be50789cd28622802250c81707c611920fbc0cf03ee278a177c013003a3e7c0ff832e83ef1c0c4fd40d78afe035c44794170961072e2bf828c826b04d40e4c57f08d2062209ac1f71252108c09a81c914960a2452341c9884607dc2bb82ff03921a3c38591b514de0a2453141c980f215dc17f8daf03ee1efc3888a2d143e1284257943b073104d603c857705fe04d40a080fb0aaa1a3434f81c929610506067865d238504d609a80c1039601e42bb82ff22e203ec58b4135884607dc494857705fe395c347870b063a050407d80cf16422b84177811f0269050603c8141039307248b84555816203421fcc5551f2103f607e83f91d2642b41f990c28aef15fc32f860d03821822248c7ef0831026e023927d21f6026a1f0c35707c10c2e44b8f7483eb006c24840f1861603c20a9c14b02a503fe0fa80fe8ae719242bb414f8222053a01fc03f1da9143e0308d6087cf076c1f3436d91260db2242d09b0a1d05060f8814087c3231c242429385260f822b8d3731569064e18381928ad7397c4ab44af8a0612ba2aac61507f600aa2a5d40d055513ce27982b0849b37a4785824d1f2510be0628a290bde088c1838884847f08fc21745478c161804a9f84b28613285c18489d88a8b2d1435884c88a2728fc058895c8a230f8c2b9450b8a5e25c20e6c1cd209113e60828092898f11f40f34491898e08b4486828504621244a21951f09f23314ad14491ab72310424885130a0f12ac0ee83bb206113e641c954689d31d9c93844e7850a08ac25544e3a5f605447cf44c9949a3722177d39f0162259a050c0a11751008629b8020801f003c77642cd859a0bba107c653041d12fe9ff881f0ae210aa25dc1991f3d103696683c484ab09546be41ef83de1e944a9840d1342267c32c93bb12fa13ec4cf41ef92a610344d082ff0e1e12ec4b794930f7a07bc4928001126112ee4a9840d097624941908931023a249435191e5132512ee4a9840d1342267c1418943097610944be89990532262225dc6e5121a193467d8235244a2622206c9a1059a25bc206899f0f1e0a0c4a18531134216bc4be440d862a2584190893102c2267c17f840d0506250a206c7010dca08dca27883e808b18d4022840c80430084717437980420de2037c02100dd054e010815286030084180403d804200f225bc0211d3506260108188838300840e0412d804204b209fc021027d12d601087ca896700846b444b1804219e2257c0210e2d124601086c885ef008417b42bf80420afa247c021101512260108490890b008428844798042167223ac0211a0d0a36010828c88cb0084470445d80423cf222ac0210d3911460108842886700846bb441d80423062204c0211bfd101601088b8880300843db43f1804221a21f2c02108c90bd601082f487c300847cd43c1804241fa1cdc0211ab50e3e01088f8870700846bc437f8042219a1bec02110bd0ac601082b082eb00840ba436780421f6a1a9c0210fad0cbe01087d2863f00843e8430580421e9a16fc0210f310b5e010879285a300843c5402f804200ba122c021095d083e2b48e78840b4fdc88641d196be0dfc4fd41bd865a16120dcc1bd00ed06de4f58b1d05122cb209cc82f070504ce01184a9020a22c208cc5250165008e669811909620ef41dc8d1f1a2e21dc89b84e90046521c1228f388233334c09981191a2d04ce669801b1a4a04cc6568c2b0d861c6c39c8d1f077612a2099c01b1a4a334c1de902f1a3d048614281b925c1008e68c83b9004504661dc83b7195a096c691402b8056040418f40ff83e20d9c00089de8167048408c81330272295c68d93eb004227d4588812d15d603fc5aa81f31d4a1c14893830f0cae18e44bc8b491676047c06094b706c6475c548821d016504e607f8b55023227d4067817f0271048607f8b55023227d409980cf0242295c07d81eb08a6022c0db8b110eae0c5457590890d521a7c88e82a300ee2d220dbc0ff16aa033c52b84530cae03844bc412188d6074407b811913ea04cc68d8b1103e603fc5aa8657068a1c34384869f065607ec9588423169225e408f91c1024206da0e8c11913ea04cc68d8b1103e603fc5aa8657068a1c2434f846b2562108c0a1811f169106f600d900081ff04cc2bf8665004211a407f81c10c4103fe06489791cb64a3c4458b11065604644fa8a5703d6033c07d81330afe0c7403b8aeb1692058408f818b0d4a03fc1be411982660004ad780cf037a2d5422f8118837b0b7c099c1bd018a2d4c0998a57037a2c44591870d0d2225e40f78b3b0182396c06941bd8266295c0de89f512f2396c0f6875705fe2d4c06790ef27662d540b28aeb0ad219d20dec757026606f41918b54826700040998f41291904ce5a980cf13ea03245aa8569049210ac0e88757162207cc63581330b160c14563941f15d50746124842b01922d545a982ff02660c84588413383f6033c2b489f5067e07cc63582ef0e0a1c1c3188ac7224e1e54408813327fe11341098b4f02e2079c59d8e3d04ee2a420dec0cf14ae04e618981eb12f22cec0608e5b22ae1b3208cca57169e) (ReplayFast.packedGroup 6 0x197417f80c9251e220c19e821f23b63ac42138b5e843f032417f928f0176087c7ff86b10179087e4748ca51b3608cc1fb81208217087c05d8323045a042c186421f843e0b2c17986610c0a37ac11484b30a6a09c428f83ad01250cbe215824885e719843028deb0afe0b2c064821f04520a0c3fa80df02d204fc2bf84b30af614d486b416985fe220c2f7885b1226216418e852f0e060304514822301a655640b4421f843e0bca186c66109a60fc2179c32305090b2e1919084856f4eb403d42b58c3a157440b417b914a035c059416992da02c40bd8b3102d2113c85180c116390ace05487cc82f72ccc4b68b1d018214bc0bd8b35056627ac589896d16660f6472b42b396662c74297896d0002293c0bd8b350182497a0bdc17b15ca0324527816112da07b43308b33163a14bc060845f22ce02c406986890d161cf435383cf03162c4c1b98b2d027e39020bdc96d1666179c0bd845f163a111c060839723621d1c34982b30192293c0f6956a85672ccc58e896d02f6179c22f8447072e46c439e87830a5e4e1c59a4227913a273c56d421d94e202c44ce421997a608ca04ac285013202d404a8329071e0b9c14b83d7081506f62bd84308283016c0a040bd819e04644b98b37251e54745854083819e149405e4005aafe1c740028082832324bc29289308303186c179400581620012096c9b50a4a26c208ec9250a4a248208cc11900e503ee5068525019d03e69b287f9019e07445358b27061a5472070c6b7275a331206cc993019e2ca43818b60817b264c0678b2926862d82039c0b312fa01cc4fc800114b601d458a865d017a56bc22580e08027004c00e8085065d02f603a80c500ea2c5403989f90002296c4be8433016501d603989f90002296c4be80b305062a549d991ff15dd01ce03a93b300ea01cc09b897d01662c547358e53025a0a3c52d8d3b273e084c10e8705152a449c70b407580e625f40f8813701662bbc05e8a5b00ea2c5472984fd236e1c2438687050d3e449c5a381bd01f62d3408f8191296102f67a08073026e25f40598b151cd6394c56480bd2a3a2cfa05ec0a90b2e0a1484293bf1a7611ac867829d272d01ce039897d016601d458a865d068901d614180bd152901ce0398075162a02f64be80bf01661d5c18a8321044d01d6039833b056501ce4be80b305962c5435a87090dde1d5432e8a9500e601d4469818116ae0474124881d08462d345a380f9056a036405e8218856b2d1c5a682b71596087425f8f3f08ee0fb47a1418192fa02cc1658b150cba23d427b8441017a25f405982cb162a1ad438486ef0eaa197454a807300ea234c468811d103a0ad460582190bc24a8c0c042b581b6037415a92a9030102f605580bd0c591106059897d05962c54219d56d167d06f64be80b327fe410c1098e17152906463568161032206f21a2c1f3068a1c2434f87eb16950146297805088630b7c205c51f04890fd616b82c08473174c11c43f3a102508482f43eb86720ca21eec3dd081610ea1f0c4e505b906de0db896c87ab3bbc75a82531e250e760988387a17a4d321becfef0772436a1b5c3ad0b190d367bf8cfb00561b7c42485ad0efd0c6679c80b508a90bf61be817c85cb3e1c59c42cb85062a52113c1f114b62bbc058832d23ee058454a839d023b047c08e8181969a410c565414184ae32bc0c081410cca1b8c2e285870126089c17f887b0e962b22113c0b31ca6195484f85210586060c4b18b0901fe14bc3e683d5116e174c23581fb0abe1c8a0c1c2cb128e17cc5614181a08e0506062809280b7024c02d90470002089a02dc3b704ae32bca8d8183050a11f486e822b08ee024c4278b8f00b6004c02f805d201220a43248181271e089c737855f0332210202dc3b704ae32bca8d818321ba2e3c9d6847b075611dc0388093109e148497d843305520bfc17282fd0dc6223c02d8e6f0ee6112489a80cf20ae26344828f8702822ca217ec3b704ae32bca8d818321ba2e3c9d6843325f60aa421582e584ae0edc657951b030643741158093109e108c9ff8faf044f0edc12b8caf2a36060c86e82e500e208ac97d847d050a03dc024822f02a2007c804882902be192432293bf044e244c8b885ee85cb0aac19482a905ca152c1db8257195e437414282fd010e184217ec2ab1916131417f809304bb244c42c80c1110628a4489885b0882216212bc3b703ea2434a8d85c904ba03941df9361289a024c062828505ba3c4412b88dc84bb0efc2e4890d2a3603941dd951126c214aca268093018a097414282dd05fa354400084e709d241ba17ec90d018a546c16e8d511e22139c0f090af05fa28a216ed0b128da0a020fcc08b06be092447381a507ee1c5418c41cf839e08c40c241cf839e0614090c12103530efc27c41219db63f9c7f48d151f1a0964023834d013210dc7ea83bd011605fc0d4836b1fca04840178273202e2ae47f041cf830a07e480f8248830b061468581cf076e344a0e7ccd1030a342c12d83b9195506160e78d13077e04140c241cf85ba33440e782590265073e0e7852126e60f3216eccab04b633420e7c35f011614846858cd11a6221dc1de8d10839300ac39383f51f21070e3fa80df038635441c380ed1ada35220e1d57310260b720c6c0b10d5a070c1f983eb0319070628185930b9504fe21291f2826b))))) (q (q (q (ReplayFast.packedGroup 6 0x1c2438687070eaa1cb43a2879501aa284c2e88811142a18e40598a0f27ce0f4c3bc840281ab0c3c32b846b019e03dc50080c101aa28542c7881113b218cc90091b881ab03dc50080c10c7202cc9f391d7079602a41cb80d4805b008c50b80cf01ee114c22689b114262804060814b003e18e43a489e901664f9c32b8ea5061e475c38680a90e8a00b406a414b8046285c067845313623d040678a1501ee008c50b844d142628042b486530182114c4d88171089627a418791d7059a02a44e692450bbe42149398fba826b0a0c4df4121a5861b6c932411d8046286207bc0e1122224840118925023a0c4c48c852f0242007c49193870f0a1e5407b41219242246429780e11222008c4928313023a245444185fa81ef20c448d40e1804624947a080f7024218e40704121804624947a082851226410c07040f7924224642978f41122a008c492830f023a041a070c5eb023a246407089210caa247448a8921122e03d629781c50a850386187891481ab177c23184b4818f06b415340bd83da1d5c17f918081771624a2040818ad2033a03bd1150f1900c60458fe907f6406200fc077040219a401884770a321d5c1dd83bd050606e42d2833b08be11ac1da83a9036a020401c801f00361414adc8c41226a05740d38b7d091e0bbc137851f026e23040f190a4803f4534119903f0c26007400f8e3a80ef19a401884770382080428c875707760ef414181b90b4a0cec118914d1e12172418a82a3056202041da824908363c1c22f83a919d2147ca7484c11a0900c601186690eae06e49c195af01020a0c0188077062a02ec14f8815111e505c840801f171e121205dc1b9270600c405d8757062a346c1dc83b7004656bc040828300ee0aa42dc92cd00f639c41c4837d0eba26aa05dc02303724e0c040803100ee02ec18b83ab102a205c3b982a88177008c100875703724e0cad78081050600c403b809f055202ec2b39421262502ee18a82a90b7239c42d283e91e0a069405e80bb1e0e0cec0228233221a0e2436086f51fde0b5461082ad09aa41da05ecf0507d2477c18a8d1b0b4a077ca6480bb008a08647f7819f1842403c83d83ad09aa0bf205dc457033d027e14f8f6880ef0ccc1ff8d37102d00c63348283270656bc3ab8023006600c465792ed0b76140c2828d1b28be0f141bf8fc2806356bc3ab84e90cd20a0c1198d1b05463e7c595401380261022011c46900ee19843ab80c70c4a188c91785830bb20b7c05d8e5d0046120c0ee8418804701dc063922f0cc2188c2ec80bb1cba18942c182df0eae027c03b80c70c4a0ccc064934d063200443308077018e1114064900f0df648bc312857b0b06188c2ec80d5053602a405d8e5d05be38043ab8577050a0994110886b00623c1c05e83e91e0a443435e86c321c21c6c01183df26423d1c07a94be80474c449b380f50045035e230848d07ee189a05ec0c9081e0154099848d072202f204fc6251ae60f1404f8418818f0edc06483bf00ee1d5c2bb86610756149c29480d5050a035c24f80e1020a0b140f081dd03ca031c1f290fd090603dc8ba883b24e210ac2cc842e81ef198403b85770eae149c29480d501c2035c1428105058a077424181e121fa1fd406480f7085617bc111839b060e151c0e640f78cc201dc2bb87570a4e14a406a80e101ae0a1408282c503ba078487e83ab07ca07943fa80c5044214dc06483bf027e404ca9a8ce9033605dc07ad14f117d038603b83bf040d035e29384b30f41035603b85770cc20f0410594a480ef0c8c06a81a901aa149c03b95af01c214a41058661027e181c4ca8c93050a0edc23e861701ae08ac13c8277087e03d206bc0772b5e035429380e10a52082c3fa8c93250a0c7406a83b70c2e0deca86407781aa038406485270a5201dc2158c930416100413c80d7024205a40b540d79f3e4bec119407781aa14a4293828501920efc07083b708fa181c30b852105fe198417a80770962101422e953f0a5a09ec13a943b012613d4441817b0bf615041c087870f1a12843aa86ad01ee3e7c852815f026a035c378896923c6251209ac88320b622dc0c540f58fea148c06f40e181aa039405d8181063a038406483bf0cc2120c0ee93830c2e07d43e1955501ea12ac149823f021717fc11940f581aa07d4330848303ba060418e80e1270610643e180bb019208ac13c9555077e185c85888cb1aa21acc2a240bd817a3ffa06ac66102160354ad7813f23e602ec947818901ea160c2bd83d7050903d63028333053e04d42a883570b460c74151849d1cba12440a58419050a021c0f081cb01ea17f20e5c3ad033e1fd4049418982164a3c05d86610c3a4df46fb8189078a21449a784208313032433080d5021618749be928f23e61aec0089013050904d68c191c5053e45f206ac661019202ec16580d50176198409a857f0312108c15a413581aa4a3c09a80c9039605a60b480c48397035405d810b0cc24ffc21582b5053e41f206ac0bb251e04d408582ff019e072c0b58fa30fea1fe406a81d11f0635443818380826b042c33080c901760b2c0e58121811602ec10f8121019e4a3c05d80c90116087c090813512ce24b44c88eb1273d0486090808a826b022c10f82ff251e02ec1148135024323a46528233171e07e4090413583ee04d459342cb8546352ca2f84ec8453) (ReplayFast.packedGroup 6 0xbc29080050aca002404983b700da4374059807302ca3f1c4ac85a70ad2419c0818783074215aa005c02f001247240028009045a3424115856500161d7465090b10699002e0048d850046002c01d822b045a1fbc013887d08aa10248589085000a002467d822d1a1216b46c282ff04561b7c011884921b6136408c80b30586200c6c78183116d00ee002800919f608b468485ad04561b7c6c280230676007c141803b06420a74036884921b6136408c9161026900ee002800919f608b468485ad0aca3dfc11586df0eba18546508aaf069a09bc24c8eb6800b00f400480050076008c08c8d8f007600bc004804f1f2200f4988404f807a00ec0048005005e00ac00d886d19f6008c11586df2162212402c811926a6363c2e68d74807b0024017803b0056006c11590b121b500ee00283b7007a006c858803b045609fa01dc005007a42c4004803b1b12008c18b403b8036008c266852b0a120edc0058819005e002410193111bca377ca6d84b909b2374c14f82a31b6e00ec10894110d7a16943b892f50a9e378201ec023000a0edc017800904ae364412690b11be232bc8c38e08800b0024002804f005e00f2027c02f000a008c004822d0456013c15182a1099a4d4c21e875705ee513414290b1110e2b246dd801906b2351a027c02300123d7c029804f0eae0a1402d801880a70024011801f0281013e11582510012008c00583b7049a08b47048f5f0456148410990dd01664c4406288d91d823c646718f1505060c84047850d0c1e0f242d88e58807b44640154005805e0024002803d00ca00aa002c005005e00240278053053e0edc6c240538036001414f802f004600243ab8d7b210a4234115815919ea02cc45b887b1b76060c161404f809e00be138802f0dd9013e0118009062e0a7c6c2403d800a00f4011800900160aac29d802f0056093465786f31c12013c3d787130e3a43b4362926d1d823c6460a842d01e642c4791839301ba08341b2404f855600bc004824d0a760fdc23b85da807b002401e82ab076e00bc015403d804600242689381053e0c5c00f86650b72361413c9085210d0016154801b054a0024115803d00a600bc027800500460024486887d07063ef41bc404f854a00bc01e82a90456006c0118317000b3c1c004861522261b7c3ae80051f2100f6154802309a200f4142801f0cd2119a01ec3b700120aa41158ca1003609c430a875d2162002436f8d0919f6212486d835100b22084167868100621a5c10480db1d1202b43dc40319d5a095401f402f84e20a1418a827c801300bc018800906920efc9d9827d05fe0ee400d8565009e08ac01e84eb09de13c46f583571fde173c059807512b2022e17c9386807b00c4017800901160a7c9a6803d097a013c11583470eb60f0c88f801f0855022e01883210011013e1418009877e00c4017828504ee0a7c11082710456421413c803d0772006c054800b0012013c571808b21623fba045c2ff011602cc011811900e602544bb8e7512c5025605980ff0f9a0b92045c0b3148a24aca8e8a528013006c78384bd05fe02a40bf81b3217a00241f387911fde02cc011811900e60b0c0a5818312c62c2407f87cc809f0ca42c181bc807b00bc1df801b045600f4138900727664b8201ec22b005e006c005804f17ce11bc158803d0921013e018822b077200bc00d82a3009e025404580c511b623cc12788bc812b08ac017801b009e0ee404a88db077a04f443b88ce812b0314124404f806208ac017829f0772006c141832300da3fbc08c813d26223ca2018c757077e0a141388d2900460a1413882210456421443e83b9005e006c00590b11fde037c08c85810af20ac433294c508ea1794564402f80620aac06a828504e208ac11687ef10fa00bc79c80651aa500be15581a301c600ba018c22b045a00c443e87ef009e06b485e82a901d600be05b80b5005d013e1dc804f097a0194026889f045a4cbc018828504e20884115908504f2002c269809508620ef42a485eb00ca172412487f5027a025c46d88bd0fd20d8420f824f0e9d04f63b6906c812f4c4484e8f291e4a07a479540658046095a027c031050a09c41108279045a002c1dc804f0046213c3b58064809f013c034c0230651013e15482e7052e013a032c28504e20884116827900160efc027c51f09a60912018c28300ca00c201cc8a9027a2b9a018c0d505520d1c1a493b3050600c40f382b900d2417a018c19d01aa0aa41a380ef2766025c0be842d050608b41a481df070e2cac027822b22f24b840058323077e42c47f78fc7135604643ac8031079a3e347d0882526ce3b7cada8eae80170eac1d68039104e0ea41d3819f1f2233ec115875d0dbe18541168d0922263c1c1a0800b17ed00e61d58827075a08b46848cfb1b0a0e9c1d482a3005607242d6822b1a123e44889803906d1052e0458ee920222ae480141359006363a06ac4df1e721932016c6550a4a3e22014c0f7019e008c50b802d01aa26c405883130052284c2e88ff902c627a47da801f0d5a28543da88328053008c50b80d513620c4c07b80b1005a117c50080c1222a428c3868161005227644f491b9062a0eb46eb40d5805a008c50b80cf01aa007c50a8a010ca615a43f989d90612174c2fc87ab224e52dc09a40d5805a008c50b80cf01ee1d244f48ea5061e)) (q (ReplayFast.packedGroup 6 0x1f04508802901ea280a028c1d7054a0aac2ab8047000a49f4807934d08b64eb43248645238a1e7201fc03f0076014404684370022354a028c02f007e075c15282ab0aae011c142800529422e3c9d6934d00a23dc432486450faa3efa028c02f050a09d401f81d7055652849a680c9000a0d7461b9132807f00bc142803b000a15d46c2827504e600fc374802321a211ec23e8477087e01442ff817702d50146042808710ea05440ba95090549003e08b800e807f00ec374803b019206ac6c28005085607ec9ff847703764a6c3cb8c37054d003e01d800f1ba6096c812402f85063d040178aa9043a29c44ce81ed017e486c344819327662c0a017cf41005e1d5c17f93b300462bec01f8a9b270d00fe3c687850f2a00fc8d1856d08a6289201fca4112be02c42299114805f008c5bf93b3005d005e059802300e6005c00f8669007e0ff4576828323462a4a01fc017003e25ec0118073016629648b081ed0f9a2cf200bc03f002e08c41428265004601cc08c80b300a221ec1878ac912c62c243a580ff0565014601d80051df601547a6811709721f3c812403f802e08c41428265004601cc08c80b305fe00fc0dc933b00a601441de95af08ad014632a803b000a342467d83031092136c99680510d9643842a186d30ef61e140df88230a021e546c78ebf0bee121c047823880a70bfc01f81b9002e08c4142823504ea09cc02786430b2e199417f8071004601cc08c803b00a602a403280b120b607ec00085d508d623bc2748fff06b203f2032c0b312c625c429791d5020e24ac0c1800101c1014e05982610db21b5c348878501a2142c9c3404f8cca00142e285cb1aca10a415b403f8046046402780b2802f008c03980b3007a13d4029801712f62a0458940178cca06e417f801b050a008c08c803b007e0aa403280010baa005c13a8fff05861d740d983b9013d005e2dd80650636006c154850505fe046401d903708f2043c14d8fff0586005c3ae90e70366027a032c01b05520bfc142811900761314194876b052e3ffc1cc834f0912147c6e183b1239100fe976829d0cca06e400d84f5004601cc08c80b3007600fc6208f0d29a62c2c5408972807f00ec97680051a7619940dc802300e6046421485bb097a016c181803f1f21016e14280230476154c0fd8328807f13d4059803b26223ba401f82af128e2a0455b4053807a006c011811900760aac0298efb1fba413482080c5054e4bb421183e3204a56f481c4053850a008c039800510f60c3c5648b13276e04540868f6f069d013e4bd8b130be62cf201ec005046500ee01e8285004619a49ba8757062a016c039803b125625c449b86fd12ad00ee027805b12b200ec32c85210a86014c011951b007616945e3800500c9016e029804f0046546c01d85a5178e148400284fb00b61504032c78d0d222e54068405b80b60194027803b09f6014c32c82850eae0bfc011866926ea0c54a8d85a5178e148400285310a7e1e1c3c2872b0dae1e541318261046e08cc4938071106247ec1ca406580a60a143ab82ff00460c542908961128613844c440538076013c32c82850eae008c18a852100a602c4032853100da13ec29f8783224e022c4b094b71311022e01d804f0cb201942988521050a014c03684fb0a7e1e143ca87830df202c43ab82ff062a485c418895a80db02c4011866926ea1d5c18a80730ad61bf44b8406580a602c4142866926ea396402dc939050a1d5c0118315126a0cb44a185d3009e00ec27d8659000a14bc14c83a3127a162c9ff893280a702a401d804f0cb20a143ab8023062a484c17f866926ea14840298a27143639642e9832d09f63aac3c280930f2a266c25385f680a7013c142866926ea1d5c18a890d0076014c51b8927147245ac14c89a7084a28f2029c03b009e196414280230cd24dd42908053024224c2029d1a3009f0a143ab8023062a484c17f866926ea00ec290804f0152144c1968053144629cc32985d314c652dc29986dd0dc2024c3ca83770b4e17da029c285004619a49ba8757062a013c05887f0809f0a143ab80230cd24dd418a8053009e1fc2029c2850eae0bfc3349375062a14845118a3f046e38c4531404f809e02fc0608a98809f07b4142875705fe008c18a803b0a42013c58280d30d161e5441880ce809f07b4142875705fe008c01d8521009e2aac32991cf08a6033a027c237009d00ee290803b007a0a1400f86690eae0c544ce8aa926ea0bfc5818237017e0874538804f84c2064c36a403d8506008c02980232a36213c002804e8077008ca8d884f000a00ec01e804f8732013c21e84cd05620d649b08506809f016c011801f208e001412b8caf009e042c262405b803e008c2ea8317077e04140a0403d804600f4029cc35020a013e1df8023028100f6141803b80461484142801f0eae0c8418a8a9b005e19549c38783224e00ec4c38941296e257a01dca9b24d239ec5208121144900be5568a75160e47fc4d040279602022a005c15109d100260678b7313210016011800b004e00bc002856500120502013c283000a159401380230016546c100884f007639bc83b403b8eae0c8418a80050aca009c1548023001619a400f82bb16f6133c1168023045600bc0028009216243740398fc70ad243fa013c757053a0c843ab8315045a008c005822b003e) (ReplayFast.packedGroup 6 0xe0429290cd0ac1028600481b900be1414118801b0cca008c142803f002e00ec194841d013a019c05090df011e0eb4154829707ae147c1a740a180760ee428e409d847608f41b34097807641b475c8f02812b00ec7e5825b1b71023e002932f097a310431440859b7221746cc406f88ae075425b405f803e002201fc009007600fc0378d85010a01f47be808f0092017a047c2a505560cdc1ac405f807e00ec0378d85010a01f4002800900be146c04784e30549023e01d8d851efa18ec3cb83590556039c23e830480fb0274050405f807e021401d806f1b0a08c400480051d3a0a140d58275275a022428d806300be01f42798009007601bc6c280851d3a0a1413982a70f2e131a045c74b092e2102042c03b0dd201be01f800900de007c142805100023f5ca50406f807e011c0eb8009000a00440ea83bd054a0aac74e851b0aae16fc2dc82850f8a059c5c783991ee100fe00480170076001401f8085077a0ee43ab808b046601ec099806f0556123479c838d0346065c83990271dde40ac8fd408b801215dc00b803b000a0a14119807b00de141415582a719fe01340a7829513a222ba042c03b001200fc6c2803d00df006c3ab85c3050a0a9c13a903708f100fe01d86e900da00fc004800500de01ec15581a3035e40c2037c7570aee0ef40028a35111a0dac03d82a701e63522036c3b90d3100fe01d84a3007d010e01d8d52807f002400b9487064a006c3ab84e518820aac142869905ba00be139804322f500260118008804f001403d4009804e0014004802f046601ec97682aa805f0024042803f004e00bc14288c5000a08cc03d84ad25da218420c400980da0024042803f004e00bc045951f2ae6448c0ff81551ade45940478285000a231408981e707d6019c037408f8076361423b90d50bc64a02045c005004e08ca036c027007e00240ff815a801300fc013802f002e002403681590252049409381db03be4364045808d838615f2045c0051fa101b601f80270012056409481250246049c036802f002e43641da803b0afa0c946a887f5054655cc1de816c801311dc01f8149004e076c094812703ca001423d808b007e04a409381e503b602140138005046601ec15495731a3a0f8c95a88170011022e119807b05520aacab98cf129063474173864e810b000401f406d85fe00fc013802f00da03247aa802f050a009c01f80c9000a4dec462803b000a01ec155861f054e044c809845b0f2e22d4374406d85fe43448b487910fd900fe0178017007e008c036808500f225b418789a0810b27ac1878a1880db005c01f8471005e01b2021c1a30c9601ac33f403f807e009c0178023002e00ec254818502664344142803b000a02d405b8cff00f609cc155864b05a20b5c0db830f044d00fe0118085005e00fc17f8027002e022c021803b264d010e002803b19da0a141328d3f265a438435e86cf0e3602342358d590086023c6ae8ce109720812047c03b0036338428784c30409010e01d81ad0772331c69988bb008610e400d850e811b001417f93ff04ba0612045c08b011a2674599836316fd02362928b350e062682045cb690a4a2daa042c02f05fe005c238806d810a25b407b898703e614bc2fd802300d9021603c89eb0e06280a036c5250f8201e44d0403f86e2009c0178285002e001411984f52a3e007403680a901160214489803f00f2061a045ccef265d02160138005005e08cc142951f003a55cc03d82a90e860924272847d100d01b60178285004e0014119951f003a139427a8017007601b467d8273196609249ee84c6803b00149ff806721b20074992812e80db0dc442d8913007e01e40f8919b10b100fe489885b13d62a0408e4027804600bc142808504e600fc0368457275a009c17f8231002e00ec002832905d20b8c04593ff16f20fd4160943b0096076c863842b065e03e446e85151e21022e142827304ea01c401d825d039e0d7c1248b8f08ee11f423d83af269e22241ee92b4810b00fc0368457004e0bfc118802f002e00ec0028d0919f6008c194802d10920e2c7c893e300be1dd412e406d804e00bc1428005010e01b4008845b00ff18fc0ff93e480db02141188017007601b403f8d091f2247241c581510272212203fc02f010a0a14139807f02a2089203fc06d004e00fc017807f0116023401d9144811b0a14139808703fe0ce2045c28504e6021c30c81ff07d501fe013803f005e008c430406d804e00fc0178069010e0a14228806d004607fc1d3831f03ce484441d940d0bf901b6228827305c641c496682a8804f000401f802f004e01240258457275a0192016c3711f06216c1138913005a2162032c285007600142ef846b078a41bc029c07f0749009e01f8457275a2e3c17f8231005e01c414280170076001404485fd00c6017c82a81a100a60aa41fa8565057a41ac193831b22a646f4032885b044e2164297802680cb00ec0e7835f075e525a029c089007e014c18d803f08ae4eb45c782ff005e005c14d92f3094a156c9f08247036e024c42d89130e062162029c2870112017c01f802f050a2e3c2fe81a105fe005c01d800527fe0b1c2c3863d0c8619241408235053e0b8c994861d237a06dc195847303f640240af805303e61cc438286f900ca0b6c58340658df22c041ba942b160614bc57a405388e6))) (q (q (ReplayFast.packedGroup 6 0xb6002825b0109009601d89c900c2096c264401d812a3b3a00ac021001600ec8e4802104e6005400b80090b4a55cca8f92ed1966006c118800b003200ec002801d09fe158c012802d01da104c0cc81e728be12046b2402d80763f7a00ec019001600841418231002a005c00485a52a3e4bb412487f5003a4f3c8fd8096804b448c8b24015802e00242d2951f003655cc11880210016006401d800502b20aa41718247002a009414d93ff003a465c6e193cf27e2096c01188f701f5008600b80090b4a0084a8f801b005a4dcc0ca937e805b0ee4010801b0462005c17f800b003200ec002802d005e18a4140932f03c2077445593cf27e2093c1de830b038e07dc07b402f804200b4141801b0462005c005801904f600bc0199159073a019a019c63f05fe00ec2be83bd25564df402a402f8066005a016c01b050608c400b800b007600140ac91431f920a0431f8645077a18742b84021802e002c002803d0ab2115c03f8628802f002c34c83b90016005c0108699008e00bc0448063003200b41ed402f8042002c34c800100a100b60108017001600640238051000200ec044806311ba09645c34021802e002c00c802d290e00ec010894a805b002c0364017801600ec37480090032002c1418231008609cc00d82ab0b4a02648bd816f005e4cfc05c81a3032e032409887c907720232005c0090b4a002c016801700360aac79c814f06a610ac3258131063100b600580090b4a001425e802d002201ec01f951f0ade0014141800b005a004403d84bd007e0aa400485a5269a0bfc1dc801922b2013c02d90130c92471489183e3226a1fd202dc02300ab00242d28c8b04b9013e01d81851f1a0e341d9403f800a002c0168011046500b600282830016000422b807b03660c6c19384bd077200242d2803b04660aa427a837b19d64bcc3fa808306d9002e005803b005a361413a827300360a9c15580090b4a001401f956105da013c45a8410807f002c00d802d05564bb401d803f1b09013e153847b210d00b600485a50016547c14182310076001417f802d19f6013c02a84cb29060a4c1409013004611dc837825c80ab013c141800b007633ec00d80090b4a547c118801921be0fe400e87f4809f002c118801900764bb486f806707c2139417d8385224609ec25d402d80121694005951f196609cc01688b525da006cab99551007e0bac13a827308fa11ec0f3823b209e235c2d1403f8076454c1d7402d80121694005951f00360aa4ac69329048e00548cb803b075d002e00580090076001401682331a1233ec96682c8805b006400485a5007600b46848f9119f616b41c5802b10924eac0118d6c805b024c00c803b19fa019c14180090b4a008c891802c802f00ec0058d85001600fc027800500aa005c1198019007600140eb848d07160ef408480d7137247ec77740558032002c01f803b000a00f40eb848d077a042406b89b923f64f5a00bc25900320024027803f00160a0c2d2803b002e0044694848d071603241ea80010059005e12980190012013c27d803f00160a0c2d28269077a11ec7c18067027e008c00b885b0309013e0058d570016015401d8fa904963cca01fc00b00760ee46c2402184b2236a00cc2830012169400c82490012169400c80b304ca008c23b847d023201cc01f830f067e041c38486372a72008201fc02300e6046401f8009016619644b188a3161203fc060852f1f124a943e68e7b0f0e1e3445b80ab015e1a7c3aa879f0d2200043df89df00b2013c02d811f255202ec1aa814280b702bc055803b000a50543dd8c25023602440a1404f807600147b1866f282900fe00480b30cb200ec00284f5007e258c584852f080e1e1c3c680230f3e1d1408c93bb270a3d143378724807f002405985b511ea4e7c35a80f7000224aa010c02302323ffa00bc02900f225ac187899e801700f400580170042075c0a882830012169401d80050aea1b1c06284fb2ac2216a010c273002e002c15282ed0556155c0b9807d04ea0084052934f0bc6343c23f835a80434b3423b803b078a1f9421b4017801601f413980090b4a00148a98247092a129401082a5002e21d45c78ceb0535008601d81d726a2167c1e2401783b2002c13980090b4a0014152879701de4ffc0a9842a8017002c18d800b00fa454c12384950002115c01d836f075d002e23d8283001608f4034400b84e632cc43a807d1aca00242d2841080130014004803f00be0a14011866500b6013c1948233002e027411e82e3092611bc0058464802f001402f805b0012008c01f804f04660ca433282850076005c2378021057e172c8e4809b06cd005e02f8285001200fc0dc8067000a016c1198017007610a422b8b8f1a120af44249417071620a40258f90809f017c142804f001200142ea842300ce000402d803f002e00ec23b837d08ae13a415e906f282e0a02027c0090baa07ec02f828504e600fc03284951966079c000805b00120014119804f171e40242cb88c880cb000402d805f007e00141198457275a13a41b7806480b70024332805f050a00fc00d850503720284000808f04e609d404e809f0b7611e4a1d805a813f07ec33292ab0a3206c482f82a8811f002405080010372017c118801b09ea008c142803f05fe005c01d80670baa11ac1ff90df011e0aa404f80cf01b2) (ReplayFast.packedGroup 6 0x43848ac8006800700b40108003001e08b400d8dfd005a004c01b815d221a41b48fd94d107a21af4870800706e21b0c38d90ed0dce09247e58f61217e015c10d82af008610e422c927b216e003424584dd075242645f6839f01861cfa003c01300024fc4988800680070084001800f045a00dc199815d221a1b0c38d86bd0dce00b40098dbd006a00e48fd803f008a42cc21c8477215901161f7828b055e3d9201fc90107de3f1201ccfb91ea61fec83240359fd2406469c9002800700840168037002600040018333045a05747ac910d0d7a1b0c87086e70e36001c9b58ca917d24fbc10d801921be0b64005c00b0069001e7f48fb920b21ff47a94003805a00dc00082031e0e22ec88693110d7a1b0c35f8fe918b6379c82c9075000e1a0c33880590cda2fec977931f28224b7c06680cb09ae04ec297800320cd00b601c802d0042009c007822d007e0994009803729961af48709311008900fe988828501aa3ae201cc02d004e00e4007801b001600fa022c2491ea2010c7db403f80260a9c14287c301aa0d2419a803e807300b4010803729961af4870801300023544681857d008a09941169053071a523c01c8f56808b0084000802d1aa2009c009801b050a0a9c06a8315239200d6121801f2a3d00b6013800f004200d4005931100260ccc15384bd045a00dca6586bd21c20a143e1831504b600b41a18d971bbe37043fe8db6806b002c01a404380ae00e61578214806b009c009800f06660a9c25e8021050a0d2418a8039006a3e4412d824f020247ec1f78dbd1b4d00e6567945b0486125431740358026003c19982a7004e12f4010800121bd00b61278da2804f000400980270551009603c899e8027004c010c01d001d004e00586ed053a0a7c00983bf001e08b4010801300324ecc8fd83bd06f50086007822d0026003c0ae8001008a443435e86c10032002c0048f4121c21bd419d83150b4a4d3480792e12ae6329c7c687f7055a4ffca5382d321b2416401c8e64802700ec009802523f600840e34025804a003a010cf4f08be03ca009c00f0042004a012c00b001200947c84021804632ba009c001008a057488686c30e3611dc1e293291f22067c416400f807a0006000800f02a200644868147029a04446b783c70025003e000927100ba008c00781050042243407284e70a55008600783ab0046213c082800103ae49c402487670bfe0c5c3ab874b1082029c324938e801f003c010800124e201740eb822f275a08ac3b385ff206a1d5c92283c500a60a12007c00103ae49c4115800f26a600b49a88767011617fa007c00103ae4eb45c79271045601241d787670bfe1d5c3a59245050a454c9d288288003003c0258035000207fc00c93b30cd20a0c908836f28f20fcc15440018002008c90882a919160a3c1418032806b012c5c793ad27c608ac01683a7076a006410087570cd20a0c80492111c7639bca298414805b4eb402593ff0a3600642158fea801f08c40238001008600649d987570076002c043826d005a403c01a800f033e47ea016c08700761d5c01684b7009e00d48e4802b01461032027c06f0c99011e02387570031011e22b93ad00324ecc141824100763e448e491fb08ee067a016c071039e47ec0169310806b07fc23b83a9063e055a016c24908ee07e2007cf91006a00b4007402f850600ba020c1930d1100fe01d91c8805f0a149d98023005d00ce0fe803b000a460c09391c5211618f41a5829f02560a74180953520f633ec015c02b1a1216b4004402f8076001401f802f003e08047a08047008200cc00489c115562a543ab9183024e13ec136829d05220c04a9a907b1a11010601f802f008e00cc4e08943155629e454a8425154e545454e40338012174c0278425028a15a4020803314450106004856902c203c422987b10f6a1e7c3568fb5008224fa027c0f7137e268c00b80b10f9a26ea023c04f0eca4e0c1de844b003e00ec01f802f0eae015402880471345015601d803f008e03da028c1610ba600ec05891150dfe1534170404fa7060ef400f803b007e27043ab804784da472201fc03f003e008c55689431556011c53c8d4500e5011e00f8005026e4ffc215803f004600bc4a1866926ea289c05881612706112c05e807900e5010e2d28008807f00bc01f801f15521d942e981451e82288c0b0820e807f0024292803f0289010649e85a1126d00fe32a802f0ba615a40c78f4100671d9431587b3143a1e2427d8eaa805f00bc50d8f41007e2a1c0178a1b000226dc49a8a7b1c4a29f2017c935150a008c544802f006629ea017ca7d005e00fc543802315122a1449a84fb0eca02c403b8eaa805f008c0178a88807f24d4011801f151200fc50d8001136e18e45418a7d051229fa01fca7b150a24d4019c31114fa1c0c53f402f88a60512016c31504d900962d2951f2849007600e8021876a4e0c00c401d8046007419992ed0556132ca8f957305520ee41d383b508f625d417385e90bbe0ca410582a905e209ac221401d86660ed41db828d07fd00660058284802f07b40f580f6802b0354015400b802e002c141801904ca008400a8009007634341248005046616b4012829f003a0a8c3e3804101b600b479482171ec100b601d87c70082002400282331a1a09242d6802509f6169401692cd11ba105c031813910b5)) (q (ReplayFast.packedGroup 5 0x2fc0028b0514e608dc05881930daa00d2002c7a30f1a1e0c3489127227e49947fb8a4315fe16240c687408007006400f802f0eae4ecc000804b084a002401d800506420034038807b007a001c00e80cf000615a400a400d8032002400f8023001a02cc0678569001e006c1188020801f00ec0028233002210d46f682bc801b0064004803b005e14948d180130462004401b800f09f615aa000c019005e008c0008075002e00340128028801b006401193b300ea00ac00487570642003400c8071004601d400f803d003a547c02280268057277403c8960804f008c11b8043071a45048ff8988802f00640118001005e1d5c19093b3003e005c4cf8b0514e602fc02087a8802f006403a8009000a00bc29884fb001a005c01382312a3e00fc0228039046e099c3f18960804f00ec002823308ae4eb42368d08801b14c449889b5017e1f9a000c019000a00bc3ab832127660004038807b003201c4004875705fe007c011803d2a3e01140138007016600a403c895d0ba6058410780ce800f00f427a80090ca600ec19885310a4a00b4003853d0b4e1e0c1ba85ed08ee0032013c03b005608dc0138119032201e4096402b924e269c03c8a3680030064024800900760014017875706424ecc00f80230056159400d829f00f60adc22b846d006600041818d09055e10ac9ff8ab3046e468c38f8e7280930064004803b000a00bc3ab83212766007c011842b27fe00ac00d82a3053e30dc03d82b7008a115c966803300020c0c7c886151a123c1c15789971566074c518402b801200ec01582310026008429280808057006401d8005005e1d5c19093b3004608cc22b93ad08da00ac0194047803200140178047007a0124190831508ae0adc23691c8808f00649d9804c806700642ba8cfb062a011a018c265006500060008030809b099424d404b84ca09b2024c0011391011e1328240808b0994121404380023aca01fc001199500e60008ccc806f000479940358002097a016c0011dd1009e0008ebe80430004671401380023382007c0011b1d00360008f2e800f000479b4003800214441544001800200f40018013045a006c15382a9018e013406a93d5050a116c32280230ae1000e01d8013001e000c272801b05520a9c000946d22b205e403591230975000e007801d045a000498a801b02ba443435e90e1001a4c440018c9b000d000e0008003001e004c00d82a9003a08b498a815d221a1af4870800d23f611dc23d83af1a6a03a42b9843b0a2e1b7a006c001000606140098ce71a021ff46934003807600b401380370026000c1dc800f045a006c153815d018e12f4886934d0d7a) (q (ReplayFast.packedGroup 1 0x4ecc00f800300964722001c01900120004326890d2766008c8e4800b008d000600c802f0eae0c8417f93b3003e008c0048001084a00c4001807503de) (ReplayFast.packedGroup 0 0x1900021d5c326890d005e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31912 : (runProg 6 (evenMask 217) (s31912,get4 s31912 0) p31912).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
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
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6181 := (m.poolC false [17, 24] [30] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6285 := (m.poolC false [18, 53] [30] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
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
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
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
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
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
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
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
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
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
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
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
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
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
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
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
  intro h22 h44 h82 h84 h86 h88 h90 h92 h102 h104 h106 h112
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u112 (R u104 (R u102 Z2058 102) 104) 112)
  have u100 := (R u112 (R u104 (R u102 Z2067 102) 104) 112)
  have u120 := (R u112 (R u104 (R u102 Z2070 102) 104) 112)
  have u72 := (R u112 (R u104 (R u102 Z2071 102) 104) 112)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s31912 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4050,(R Z7675 u92 92),(R u1 Z3 1)⟩,⟨(R u112 (R u79 Z794 79) 112),(R (R Z5033 u103 103) u120 120),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z2189,(R Z6211 u82 82),Z2189,Z2189⟩,⟨Z3208,Z7031,Z3208,Z3208⟩⟩,⟨⟨(R Z165 u20 20),(R Z4444 u106 106),Z7783,(R Z165 u20 20)⟩,⟨Z1181,(R Z5447 u106 106),Z1181,Z1181⟩,⟨(R u112 (R u104 Z2500 104) 112),Z6667,(R u112 (R u104 Z2500 104) 112),(R u112 (R u104 Z2500 104) 112)⟩,⟨Z3355,(R Z7158 u44 44),Z3355,Z3355⟩⟩,⟨⟨(R Z482 u26 26),(R Z4700 u120 120),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u22 Z1502 22),Z5700,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R Z2671 u20 20),Z6808,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3596,(R Z7251 u82 82),Z3596,Z3596⟩⟩,⟨⟨Z679,(R (R Z4877 u72 72) u103 103),Z679,Z679⟩,⟨(R (R Z1812 u100 100) u103 103),Z5954,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u90 Z3006 90),(R Z6906 u82 82),(R u90 Z3006 90),(R u90 Z3006 90)⟩,⟨Z3823,Z7435,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4110 u120 120),Z7693,(R u65 Z26 65)⟩,⟨(R u84 Z950 84),(R Z5095 u106 106),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z2241 u111 111),Z6278,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3226,(R Z7051 u82 82),Z3226,Z3226⟩⟩,⟨⟨(R u65 Z237 65),Z4512,Z7817,(R u65 Z237 65)⟩,⟨(R u90 Z1324 90),(R (R Z5491 u106 106) u120 120),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u113 Z2532 113),Z6713,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3437,(R (R Z7176 u82 82) u92 92),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4748 u72 72) u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 Z1538 90),(R Z5732 u106 106),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2753,Z6836,Z2753,Z2753⟩,⟨Z3644,(R Z7281 u82 82),Z3644,Z3644⟩⟩,⟨⟨Z707,(R Z4903 u72 72),Z707,Z707⟩,⟨Z1897,Z6019,Z1897,Z1897⟩,⟨(R u127 Z3063 127),Z6935,(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨Z3861,(R Z7480 u44 44),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4162 u106 106),(R Z7725 u44 44),(R u1 Z43 1)⟩,⟨(R Z1070 u86 86),Z5136,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2342 u111 111),(R (R Z6474 u44 44) u92 92),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u127 Z3252 127),Z7103,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4558 u100 100) u103 103),Z7850,(R u15 Z309 15)⟩,⟨(R Z1388 u92 92),Z5607,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u49 Z2549 49),Z6742,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3493,(R Z7201 u82 82),Z3493,Z3493⟩⟩,⟨⟨(R Z587 u44 44),(R Z4811 u72 72),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1629,(R (R Z5769 u100 100) u106 106),Z1629,Z1629⟩,⟨(R (R Z2882 u24 24) u40 40),Z6855,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3683,(R (R Z7338 u44 44) u92 92),Z3683,Z3683⟩⟩,⟨⟨(R u15 Z726 15),Z4965,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u102 Z1967 102),Z6079,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z3111,(R Z6972 u92 92),Z3111,Z3111⟩,⟨Z3884,Z7604,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4338 u103 103),Z7755,(R u65 Z117 65)⟩,⟨(R (R u22 Z1100 22) u24 24),(R Z5167 u103 103),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨(R u112 Z2377 112),Z6567,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u127 (R u112 Z3293 112) 127),Z7126,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4640 u103 103) u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1471,(R Z5656 u106 106),Z1471,Z1471⟩,⟨(R u113 Z2621 113),(R Z6762 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3540,(R (R Z7232 u82 82) u92 92),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z621 15),(R Z4848 u72 72),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1727,(R (R Z5822 u103 103) u106 106),Z1727,Z1727⟩,⟨(R u113 Z2958 113),Z6883,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3739,(R Z7390 u44 44),Z3739,Z3739⟩⟩,⟨⟨(R u79 Z748 79),(R Z5004 u103 103),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2131 u106 106),Z6155,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3163 127),Z6995,(R u127 Z3163 127),(R u127 Z3163 127)⟩,⟨(R (R Z4010 u72 72) u100 100),(R Z7646 u92 92),(R (R Z4010 u72 72) u100 100),(R (R Z4010 u72 72) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4072,(R (R Z7679 u44 44) u92 92),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5039 u106 106) u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2217,(R Z6223 u82 82),Z2217,Z2217⟩,⟨Z3213,Z7035,Z3213,Z3213⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),(R Z4460 u120 120),(R Z7789 u44 44),(R (R Z189 u72 72) u100 100)⟩,⟨(R Z1257 u26 26),Z5453,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u49 Z2511 49),(R Z6683 u44 44),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3392,Z7162,Z3392,Z3392⟩⟩,⟨⟨Z486,(R Z4724 u120 120),Z486,Z486⟩,⟨(R u22 Z1509 22),(R (R Z5709 u100 100) u103 103),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2700,(R Z6818 u92 92),Z2700,Z2700⟩,⟨Z3616,(R Z7255 u82 82),Z3616,Z3616⟩⟩,⟨⟨Z691,(R (R Z4882 u72 72) u103 103),Z691,Z691⟩,⟨(R Z1817 u103 103),(R Z5963 u82 82),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u63 Z3024 63),(R (R Z6912 u44 44) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3829,Z7442,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4130,(R Z7700 u44 44),(R u65 Z30 65)⟩,⟨Z969,Z5116,Z969,Z969⟩,⟨(R u112 Z2287 112),Z6287,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u63 Z3232 63),Z7065,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z247,(R Z4522 u103 103),(R Z7836 u44 44),Z247⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),(R Z5506 u120 120),(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨(R u113 Z2536 113),Z6718,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3454,(R (R Z7183 u44 44) u82 82),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z545 79),(R Z4757 u72 72),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1550 u86 86),(R Z5737 u106 106),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u102 Z2796 102),Z6840,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3652,(R (R Z7285 u44 44) u82 82),Z3652,Z3652⟩⟩,⟨⟨Z711,Z4910,Z711,Z711⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z6034 u82 82),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z3080,(R Z6941 u44 44),Z3080,Z3080⟩,⟨Z3868,Z7486,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4170,Z7729,(R u65 Z63 65)⟩,⟨Z1075,(R Z5141 u106 106),Z1075,Z1075⟩,⟨(R Z2347 u111 111),(R Z6515 u44 44),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u127 Z3257 127),(R Z7112 u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4572 u100 100),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1393,(R Z5615 u100 100),Z1393,Z1393⟩,⟨(R u113 Z2569 113),Z6747,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3500,(R Z7218 u82 82),Z3500,Z3500⟩⟩,⟨⟨Z595,(R (R Z4830 u72 72) u103 103),Z595,Z595⟩,⟨(R u88 Z1647 88),(R (R Z5776 u100 100) u120 120),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2912,Z6870,Z2912,Z2912⟩,⟨Z3697,(R Z7348 u44 44),Z3697,Z3697⟩⟩,⟨⟨(R u15 Z731 15),(R Z4983 u103 103),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1990,Z6091,Z1990,Z1990⟩,⟨(R Z3121 u92 92),(R (R Z6977 u44 44) u92 92),(R Z3121 u92 92),(R Z3121 u92 92)⟩,⟨(R Z3974 u72 72),(R Z7624 u44 44),(R Z3974 u72 72),(R Z3974 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4346,(R Z7759 u44 44),(R u65 Z128 65)⟩,⟨(R Z1150 u24 24),(R (R Z5175 u106 106) u120 120),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u112 (R u102 Z2388 102) 112),Z6587,(R u112 (R u102 Z2388 102) 112),(R u112 (R u102 Z2388 102) 112)⟩,⟨(R u127 (R u112 Z3300 112) 127),(R Z7132 u44 44),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4652 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1481,(R (R Z5665 u100 100) u106 106),Z1481,Z1481⟩,⟨(R u113 Z2632 113),Z6773,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3555,(R (R Z7236 u82 82) u92 92),Z3555,Z3555⟩⟩,⟨⟨(R u15 Z634 15),(R Z4853 u72 72),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1736,(R (R Z5835 u103 103) u120 120),Z1736,Z1736⟩,⟨Z2977,Z6890,Z2977,Z2977⟩,⟨Z3746,Z7413,Z3746,Z3746⟩⟩,⟨⟨Z758,(R Z5009 u120 120),Z758,Z758⟩,⟨Z2141,(R Z6170 u82 82),Z2141,Z2141⟩,⟨Z3175,Z7000,Z3175,Z3175⟩,⟨(R (R Z4022 u72 72) u106 106),(R Z7650 u92 92),(R (R Z4022 u72 72) u106 106),(R (R Z4022 u72 72) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4082 u100 100),(R Z7683 u92 92),(R u1 Z18 1)⟩,⟨(R (R Z888 u20 20) u26 26),Z5045,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2225,Z6234,Z2225,Z2225⟩,⟨Z3218,(R (R Z7041 u82 82) u92 92),Z3218,Z3218⟩⟩,⟨⟨(R u1 Z201 1),(R Z4476 u100 100),Z7794,(R u1 Z201 1)⟩,⟨(R u90 Z1264 90),(R (R Z5470 u100 100) u120 120),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u49 Z2524 49),Z6695,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3397,Z7167,Z3397,Z3397⟩⟩,⟨⟨(R u90 Z497 90),(R Z4733 u72 72),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1516,(R (R Z5714 u100 100) u120 120),Z1516,Z1516⟩,⟨(R u113 Z2731 113),(R Z6825 u92 92),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3620,(R Z7262 u82 82),Z3620,Z3620⟩⟩,⟨⟨Z695,(R (R Z4887 u72 72) u106 106),Z695,Z695⟩,⟨Z1834,Z5990,Z1834,Z1834⟩,⟨(R u127 Z3045 127),(R Z6916 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3842,Z7451,Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z35,Z4144,(R Z7707 u44 44),Z35⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z5124 u120 120),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z2303,Z6311,Z2303,Z2303⟩,⟨(R u63 Z3237 63),Z7072,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u22 Z261 22),Z4532,Z7841,(R u22 Z261 22)⟩,⟨Z1349,(R Z5588 u100 100),Z1349,Z1349⟩,⟨Z2541,Z6722,Z2541,Z2541⟩,⟨Z3460,(R Z7191 u82 82),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z556 79),(R Z4767 u72 72),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5745,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 Z2815 63),Z6845,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3661,(R Z7289 u82 82),Z3661,Z3661⟩⟩,⟨⟨Z716,(R Z4918 u120 120),Z716,Z716⟩,⟨(R u102 Z1957 102),Z6042,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z3092 u44 44),Z6945,(R Z3092 u44 44),(R Z3092 u44 44)⟩,⟨Z3876,Z7585,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4184,Z7735,(R u65 Z70 65)⟩,⟨(R u22 Z1084 22),Z5147,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2358,Z6539,Z2358,Z2358⟩,⟨Z3264,(R Z7116 u92 92),Z3264,Z3264⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4585 u100 100),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1413,(R Z5631 u103 103),Z1413,Z1413⟩,⟨(R u113 Z2575 113),(R (R Z6752 u82 82) u92 92),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3506,(R Z7223 u82 82),Z3506,Z3506⟩⟩,⟨⟨Z606,(R Z4836 u72 72),Z606,Z606⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5781 u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2940 113),(R Z6875 u44 44),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3716,(R Z7357 u44 44),Z3716,Z3716⟩⟩,⟨⟨(R u15 Z737 15),Z4991,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2083,(R Z6103 u82 82),Z2083,Z2083⟩,⟨(R u63 Z3127 63),(R Z6981 u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩,⟨(R Z3990 u72 72),Z7631,(R Z3990 u72 72),(R Z3990 u72 72)⟩⟩⟩,⟨⟨⟨Z141,Z4366,Z7763,Z141⟩,⟨(R u88 Z1156 88),(R Z5190 u120 120),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6599,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3320,Z7136,Z3320,Z3320⟩⟩,⟨⟨(R u65 Z450 65),(R Z4668 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1492,(R (R Z5680 u103 103) u106 106),Z1492,Z1492⟩,⟨(R u113 Z2636 113),Z6780,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3578,(R Z7240 u82 82),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4860 u72 72) u100 100) u103 103),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1765,(R (R Z5844 u106 106) u120 120),Z1765,Z1765⟩,⟨(R Z2989 u26 26),(R Z6896 u44 44),(R Z2989 u26 26),(R Z2989 u26 26)⟩,⟨Z3765,(R Z7424 u92 92),Z3765,Z3765⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z5014 u100 100) u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2145,(R Z6181 u82 82),Z2145,Z2145⟩,⟨Z3194,Z7008,Z3194,Z3194⟩,⟨(R Z4030 u72 72),(R Z7656 u92 92),(R Z4030 u72 72),(R Z4030 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4096 u106 106),(R Z7687 u92 92),(R u65 Z22 65)⟩,⟨(R Z940 u20 20),Z5056,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2236 u111 111),Z6254,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3222,(R Z7047 u82 82),Z3222,Z3222⟩⟩,⟨⟨(R u65 Z226 65),(R Z4502 u120 120),(R Z7810 u44 44),(R u65 Z226 65)⟩,⟨(R u90 Z1271 90),(R (R Z5485 u103 103) u120 120),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u113 Z2528 113),Z6703,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3418,Z7171,Z3418,Z3418⟩⟩,⟨⟨Z512,(R (R Z4743 u72 72) u103 103),Z512,Z512⟩,⟨Z1530,(R Z5726 u103 103),Z1530,Z1530⟩,⟨(R u113 Z2743 113),Z6830,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3637,(R Z7271 u82 82),Z3637,Z3637⟩⟩,⟨⟨Z703,(R Z4893 u72 72),Z703,Z703⟩,⟨(R Z1892 u38 38),Z5999,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z3056 127),(R Z6927 u44 44),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z3849,Z7459,Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4150 u100 100),Z7721,(R u1 Z39 1)⟩,⟨Z1049,(R Z5130 u103 103),Z1049,Z1049⟩,⟨Z2328,Z6347,Z2328,Z2328⟩,⟨(R u63 Z3247 63),Z7080,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z4546,(R Z7845 u44 44),(R (R Z294 u72 72) u86 86)⟩,⟨Z1381,(R Z5600 u103 103),Z1381,Z1381⟩,⟨(R u49 Z2545 49),(R Z6731 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3465,(R (R Z7197 u44 44) u82 82),Z3465,Z3465⟩⟩,⟨⟨Z567,(R (R Z4805 u72 72) u103 103),Z567,Z567⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5763 u100 100) u103 103),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2855 u103 103) u120 120),Z6850,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,⟨Z3668,Z7297,Z3668,Z3668⟩⟩,⟨⟨Z720,(R Z4956 u100 100),Z720,Z720⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6062,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z3100,(R Z6966 u44 44),Z3100,Z3100⟩,⟨Z3880,Z7595,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4320,Z7739,(R u1 Z92 1)⟩,⟨(R u22 Z1094 22),(R Z5155 u100 100),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R (R Z2372 u38 38) u48 48),Z6559,(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨(R u63 Z3269 63),Z7122,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z406,(R Z4626 u103 103),Z406,Z406⟩,⟨Z1447,(R Z5650 u120 120),Z1447,Z1447⟩,⟨(R u49 Z2597 49),(R Z6758 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3533,(R (R Z7227 u82 82) u92 92),Z3533,Z3533⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4841 u72 72) u103 103),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5817 u103 103) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2952 113),Z6879,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3722,Z7368,Z3722,Z3722⟩⟩,⟨⟨(R u79 Z742 79),(R Z4999 u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2108,Z6135,Z2108,Z2108⟩,⟨(R u127 Z3152 127),Z6989,(R u127 Z3152 127),(R u127 Z3152 127)⟩,⟨(R Z4002 u72 72),(R (R Z7638 u44 44) u92 92),(R Z4002 u72 72),(R Z4002 u72 72)⟩⟩⟩,⟨⟨⟨Z159,(R Z4430 u100 100),Z7768,Z159⟩,⟨(R u88 Z1162 88),Z5442,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u112 (R u104 Z2495 104) 112),Z6619,(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,⟨Z3326,Z7142,Z3326,Z3326⟩⟩,⟨⟨Z463,(R Z4684 u120 120),Z463,Z463⟩,⟨Z1496,(R (R Z5690 u106 106) u120 120),Z1496,Z1496⟩,⟨Z2655,Z6784,Z2655,Z2655⟩,⟨Z3589,(R Z7245 u82 82),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4865 u72 72) u100 100) u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1788,(R Z5852 u106 106),Z1788,Z1788⟩,⟨(R u90 Z2995 90),(R Z6901 u82 82),(R u90 Z2995 90),(R u90 Z2995 90)⟩,⟨Z3774,(R Z7431 u92 92),Z3774,Z3774⟩⟩,⟨⟨(R u79 Z787 79),(R Z5020 u100 100),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2155,(R Z6195 u82 82),Z2155,Z2155⟩,⟨Z3200,(R Z7027 u44 44),Z3200,Z3200⟩,⟨(R Z4042 u72 72),(R (R Z7662 u44 44) u92 92),(R Z4042 u72 72),(R Z4042 u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4052,(R Z7676 u92 92),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5034 u103 103),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2211 u44 44),(R (R Z6215 u44 44) u82 82),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3209,Z7032,Z3209,Z3209⟩⟩,⟨⟨(R Z167 u20 20),Z4448,Z7784,(R Z167 u20 20)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z5448,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u112 (R Z2503 u111 111) 112),Z6671,(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3357,Z7159,Z3357,Z3357⟩⟩,⟨⟨(R Z483 u26 26),Z4704,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1503,(R Z5705 u120 120),Z1503,Z1503⟩,⟨(R u84 Z2682 84),(R Z6813 u44 44),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3613,(R (R Z7252 u44 44) u82 82),Z3613,Z3613⟩⟩,⟨⟨Z688,(R (R Z4878 u72 72) u103 103),Z688,Z688⟩,⟨(R (R Z1813 u100 100) u103 103),Z5955,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u90 Z3009 90),(R Z6907 u82 82),(R u90 Z3009 90),(R u90 Z3009 90)⟩,⟨Z3826,(R Z7439 u44 44),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4112 u120 120),Z7694,(R u65 Z27 65)⟩,⟨(R u84 Z951 84),(R Z5099 u120 120),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u112 Z2274 112),Z6283,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3227,(R Z7052 u82 82),Z3227,Z3227⟩⟩,⟨⟨(R u65 Z238 65),(R Z4513 u100 100),(R Z7833 u44 44),(R u65 Z238 65)⟩,⟨(R u90 Z1333 90),(R Z5492 u106 106),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u113 Z2533 113),(R Z6714 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3439,(R Z7177 u82 82),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z539 79),(R Z4749 u72 72),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u90 Z1539 90),(R Z5733 u106 106),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u22 Z2766 22),Z6837,(R u22 Z2766 22),(R u22 Z2766 22)⟩,⟨Z3645,(R Z7282 u82 82),Z3645,Z3645⟩⟩,⟨⟨Z708,Z4906,Z708,Z708⟩,⟨(R u102 Z1906 102),Z6023,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z3068,Z6936,Z3068,Z3068⟩,⟨Z3863,(R Z7481 u44 44),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4164 u106 106),(R Z7726 u44 44),(R u1 Z44 1)⟩,⟨(R Z1071 u86 86),Z5137,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2343 u111 111),Z6495,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u127 Z3253 127),Z7106,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4560 u100 100) u103 103),Z7851,(R u15 Z320 15)⟩,⟨(R Z1389 u92 92),(R (R Z5609 u100 100) u103 103),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u49 Z2550 49),(R Z6743 u44 44),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3495,(R (R Z7215 u82 82) u92 92),Z3495,Z3495⟩⟩,⟨⟨(R Z588 u44 44),(R Z4812 u72 72),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1630 u24 24),(R (R (R Z5771 u100 100) u106 106) u120 120),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6858 u44 44),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3684,(R Z7339 u92 92),Z3684,Z3684⟩⟩,⟨⟨(R u15 Z727 15),Z4979,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u102 Z1969 102),(R Z6083 u44 44),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z3114,(R Z6973 u92 92),Z3114,Z3114⟩,⟨Z3885,Z7619,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4340 u103 103),Z7756,(R u65 Z118 65)⟩,⟨(R (R u22 Z1102 22) u24 24),(R (R Z5169 u103 103) u120 120),(R (R u22 Z1102 22) u24 24),(R (R u22 Z1102 22) u24 24)⟩,⟨(R u112 Z2378 112),Z6571,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u127 Z3294 127),Z7127,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4642 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1478,(R Z5660 u120 120),Z1478,Z1478⟩,⟨(R u113 Z2622 113),(R Z6763 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3542,(R (R (R Z7233 u44 44) u82 82) u92 92),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4849 u72 72) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1733 u38 38),(R Z5823 u103 103),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2961,(R Z6884 u82 82),Z2961,Z2961⟩,⟨Z3741,Z7395,Z3741,Z3741⟩⟩,⟨⟨(R u79 Z749 79),(R Z5005 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z2133 u106 106),Z6159,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3164 127),(R Z6996 u44 44),(R u127 Z3164 127),(R u127 Z3164 127)⟩,⟨(R (R Z4012 u72 72) u100 100),(R (R Z7647 u44 44) u92 92),(R (R Z4012 u72 72) u100 100),(R (R Z4012 u72 72) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4076,(R (R Z7680 u44 44) u92 92),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5040 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2218,(R Z6226 u82 82),Z2218,Z2218⟩,⟨Z3214,Z7036,Z3214,Z3214⟩⟩,⟨⟨Z194,Z4464,(R Z7790 u44 44),Z194⟩,⟨(R Z1259 u26 26),(R Z5457 u106 106),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u49 Z2514 49),(R Z6685 u44 44),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3393,(R Z7163 u44 44),Z3393,Z3393⟩⟩,⟨⟨(R u90 Z488 90),(R Z4726 u120 120),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1510,(R (R Z5710 u100 100) u106 106),Z1510,Z1510⟩,⟨(R u49 Z2706 49),(R Z6819 u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3617,(R Z7256 u82 82),Z3617,Z3617⟩⟩,⟨⟨Z692,(R (R Z4883 u72 72) u106 106),Z692,Z692⟩,⟨Z1821,Z5966,Z1821,Z1821⟩,⟨(R u63 Z3025 63),(R Z6913 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3830,Z7444,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4132,Z7701,(R u65 Z31 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z5117 u100 100),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R (R Z2292 u100 100) u106 106),Z6290,(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,⟨(R u63 Z3233 63),Z7067,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u22 Z250 22),(R Z4524 u103 103),Z7837,(R u22 Z250 22)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),(R Z5507 u120 120),(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨(R u113 Z2537 113),(R Z6719 u92 92),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3455,(R Z7186 u82 82),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4758 u72 72) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5740 u120 120),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2801 u86 86) u120 120),Z6842,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,⟨Z3654,(R (R Z7286 u44 44) u82 82),Z3654,Z3654⟩⟩,⟨⟨Z713,(R Z4911 u100 100),Z713,Z713⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z6035 u82 82),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z3084,Z6942,Z3084,Z3084⟩,⟨Z3873,Z7487,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4172,Z7730,(R u65 Z65 65)⟩,⟨(R u22 Z1081 22),Z5142,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2348,Z6527,Z2348,Z2348⟩,⟨(R u127 Z3259 127),(R (R Z7113 u44 44) u92 92),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z354,(R (R Z4578 u100 100) u120 120),Z354,Z354⟩,⟨Z1400,(R Z5616 u100 100),Z1400,Z1400⟩,⟨(R u113 Z2570 113),(R Z6748 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3501,(R Z7219 u82 82),Z3501,Z3501⟩⟩,⟨⟨Z600,(R (R Z4831 u72 72) u106 106),Z600,Z600⟩,⟨(R Z1655 u92 92),(R Z5777 u100 100),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u49 Z2920 49),Z6871,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3701,Z7350,Z3701,Z3701⟩⟩,⟨⟨(R u15 Z732 15),(R Z4984 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1999 u40 40),Z6094,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R Z3122 u92 92),(R Z6978 u92 92),(R Z3122 u92 92),(R Z3122 u92 92)⟩,⟨(R Z3976 u72 72),(R Z7625 u44 44),(R Z3976 u72 72),(R Z3976 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4352,(R Z7760 u44 44),(R u65 Z129 65)⟩,⟨(R Z1151 u24 24),(R Z5176 u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u112 (R u102 Z2389 102) 112),Z6590,(R u112 (R u102 Z2389 102) 112),(R u112 (R u102 Z2389 102) 112)⟩,⟨Z3317,Z7133,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z446 65),(R Z4656 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1482,(R (R Z5669 u100 100) u120 120),Z1482,Z1482⟩,⟨(R u113 Z2633 113),(R Z6774 u44 44),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3559,(R (R Z7237 u82 82) u92 92),Z3559,Z3559⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4856 u72 72) u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1737 u38 38),(R Z5837 u103 103),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2986,Z6891,Z2986,Z2986⟩,⟨Z3749,Z7414,Z3749,Z3749⟩⟩,⟨⟨(R u15 Z759 15),Z5010,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2142,(R Z6171 u82 82),Z2142,Z2142⟩,⟨Z3177,(R Z7004 u44 44),Z3177,Z3177⟩,⟨(R (R Z4024 u72 72) u106 106),(R Z7651 u92 92),(R (R Z4024 u72 72) u106 106),(R (R Z4024 u72 72) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4084 u100 100),(R Z7684 u92 92),(R u65 Z19 65)⟩,⟨Z917,(R Z5048 u120 120),Z917,Z917⟩,⟨Z2229,Z6242,Z2229,Z2229⟩,⟨Z3219,(R Z7042 u82 82),Z3219,Z3219⟩⟩,⟨⟨(R u1 Z213 1),(R Z4484 u103 103),Z7795,(R u1 Z213 1)⟩,⟨(R u90 Z1265 90),(R Z5471 u100 100),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u113 Z2525 113),Z6697,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3399,Z7168,Z3399,Z3399⟩⟩,⟨⟨(R u90 Z499 90),(R Z4738 u72 72),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u22 Z1520 22),(R Z5715 u100 100),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2733 113),(R Z6827 u92 92),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3632,(R Z7263 u82 82),Z3632,Z3632⟩⟩,⟨⟨Z696,(R (R Z4888 u72 72) u106 106),Z696,Z696⟩,⟨(R (R Z1843 u40 40) u44 44),Z5991,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u127 Z3049 127),Z6917,(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z3843,Z7452,Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4146,(R Z7718 u44 44),(R u1 Z36 1)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),Z5125,(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨Z2318,Z6335,Z2318,Z2318⟩,⟨(R u63 Z3238 63),Z7073,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z269 u38 38),Z4534,Z7842,(R Z269 u38 38)⟩,⟨Z1361,(R Z5595 u120 120),Z1361,Z1361⟩,⟨(R u49 Z2542 49),(R Z6726 u44 44),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3462,(R Z7192 u82 82),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z557 79),(R Z4800 u72 72),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5750 u120 120),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u63 Z2826 63),Z6846,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3663,(R Z7290 u82 82),Z3663,Z3663⟩⟩,⟨⟨Z717,Z4919,Z717,Z717⟩,⟨(R u102 Z1960 102),Z6043,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z3094 u44 44),(R Z6959 u92 92),(R Z3094 u44 44),(R Z3094 u44 44)⟩,⟨Z3877,Z7587,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4186,(R Z7736 u44 44),(R Z87 u82 82)⟩,⟨(R u22 Z1085 22),(R (R Z5149 u100 100) u103 103),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2367,Z6547,Z2367,Z2367⟩,⟨(R u63 Z3265 63),(R Z7117 u92 92),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4587 u100 100),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R (R Z1415 u20 20) u26 26),(R (R Z5635 u106 106) u120 120),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R Z2593 u82 82),(R Z6753 u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3521,(R Z7224 u82 82),Z3521,Z3521⟩⟩,⟨⟨Z609,(R Z4837 u72 72),Z609,Z609⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5786 u100 100) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2943 113),(R Z6876 u44 44),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3718,Z7360,Z3718,Z3718⟩⟩,⟨⟨(R u15 Z738 15),(R Z4992 u100 100),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z2084,Z6106,Z2084,Z2084⟩,⟨(R u63 Z3128 63),Z6982,(R u63 Z3128 63),(R u63 Z3128 63)⟩,⟨(R Z3992 u72 72),Z7632,(R Z3992 u72 72),(R Z3992 u72 72)⟩⟩⟩,⟨⟨⟨Z146,Z4424,Z7765,Z146⟩,⟨(R u88 Z1158 88),(R Z5191 u120 120),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6607,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3321,Z7139,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z452 65),(R Z4672 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1493,(R Z5681 u103 103),Z1493,Z1493⟩,⟨Z2645,(R Z6781 u92 92),Z2645,Z2645⟩,⟨Z3582,(R Z7242 u82 82),Z3582,Z3582⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4861 u72 72) u100 100) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1770,(R Z5845 u106 106),Z1770,Z1770⟩,⟨(R Z2990 u26 26),Z6897,(R Z2990 u26 26),(R Z2990 u26 26)⟩,⟨Z3769,(R Z7425 u92 92),Z3769,Z3769⟩⟩,⟨⟨(R u15 Z764 15),(R Z5016 u100 100),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2146,(R (R Z6186 u82 82) u92 92),Z2146,Z2146⟩,⟨Z3196,(R Z7022 u44 44),Z3196,Z3196⟩,⟨(R Z4032 u72 72),(R Z7657 u92 92),(R Z4032 u72 72),(R Z4032 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4098,Z7688,(R u65 Z23 65)⟩,⟨(R Z941 u20 20),Z5090,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2237 u111 111),Z6255,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3223,(R (R Z7048 u44 44) u82 82),Z3223,Z3223⟩⟩,⟨⟨(R u65 Z227 65),(R Z4504 u120 120),(R Z7811 u44 44),(R u65 Z227 65)⟩,⟨Z1287,(R Z5486 u103 103),Z1287,Z1287⟩,⟨(R u113 Z2529 113),Z6705,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3420,Z7172,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4744 u72 72) u106 106),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u90 Z1532 90),(R (R Z5729 u103 103) u120 120),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2744 113),Z6833,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3639,(R (R Z7278 u44 44) u82 82),Z3639,Z3639⟩⟩,⟨⟨Z704,(R Z4896 u72 72),Z704,Z704⟩,⟨(R Z1893 u38 38),Z6007,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z3057 127),Z6930,(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z3854,Z7460,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4152 u100 100),Z7722,(R u1 Z40 1)⟩,⟨Z1063,(R Z5131 u106 106),Z1063,Z1063⟩,⟨Z2338,Z6415,Z2338,Z2338⟩,⟨(R u127 Z3248 127),Z7081,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z300,Z4548,(R Z7846 u44 44),Z300⟩,⟨Z1382,(R Z5601 u106 106),Z1382,Z1382⟩,⟨(R u49 Z2546 49),(R Z6736 u92 92),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3467,(R Z7198 u82 82),Z3467,Z3467⟩⟩,⟨⟨Z573,(R (R Z4806 u72 72) u106 106),Z573,Z573⟩,⟨Z1606,(R (R (R Z5765 u100 100) u103 103) u120 120),Z1606,Z1606⟩,⟨Z2870,(R Z6851 u44 44),Z2870,Z2870⟩,⟨Z3670,Z7298,Z3670,Z3670⟩⟩,⟨⟨Z721,(R Z4958 u103 103),Z721,Z721⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6063,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨Z3105,Z6969,Z3105,Z3105⟩,⟨Z3881,Z7596,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4322,Z7740,(R u1 Z104 1)⟩,⟨(R u22 Z1095 22),(R Z5156 u100 100),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R Z2373 u38 38),Z6561,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3271 63),(R Z7123 u44 44),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4628 u103 103),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1468,Z5652,Z1468,Z1468⟩,⟨(R u49 Z2598 49),(R (R Z6759 u44 44) u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3536,(R (R Z7228 u82 82) u92 92),Z3536,Z3536⟩⟩,⟨⟨(R Z616 u92 92),(R (R Z4842 u72 72) u106 106),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5818 u103 103) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2953 113),Z6880,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3733,(R Z7383 u44 44),Z3733,Z3733⟩⟩,⟨⟨(R u79 Z743 79),Z5000,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2109,Z6139,Z2109,Z2109⟩,⟨(R u127 Z3153 127),Z6990,(R u127 Z3153 127),(R u127 Z3153 127)⟩,⟨(R Z4004 u72 72),(R Z7640 u92 92),(R Z4004 u72 72),(R Z4004 u72 72)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4432 u100 100),(R Z7771 u44 44),(R Z162 u20 20)⟩,⟨(R u88 Z1165 88),Z5443,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u112 (R u104 Z2497 104) 112),Z6623,(R u112 (R u104 Z2497 104) 112),(R u112 (R u104 Z2497 104) 112)⟩,⟨Z3327,Z7143,Z3327,Z3327⟩⟩,⟨⟨Z472,Z4688,Z472,Z472⟩,⟨Z1497,(R Z5691 u106 106),Z1497,Z1497⟩,⟨Z2664,(R Z6788 u44 44),Z2664,Z2664⟩,⟨Z3591,(R Z7246 u82 82),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4866 u72 72) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1789,(R Z5860 u120 120),Z1789,Z1789⟩,⟨(R u90 Z2998 90),(R Z6902 u82 82),(R u90 Z2998 90),(R u90 Z2998 90)⟩,⟨Z3793,(R Z7432 u92 92),Z3793,Z3793⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R (R Z5029 u103 103) u106 106),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z2156,(R Z6198 u82 82),Z2156,Z2156⟩,⟨Z3201,(R Z7028 u44 44),Z3201,Z3201⟩,⟨(R Z4044 u72 72),(R Z7665 u92 92),(R Z4044 u72 72),(R Z4044 u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4062,(R Z7677 u92 92),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5035 u103 103),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2212 u44 44),(R Z6219 u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3210,Z7033,Z3210,Z3210⟩⟩,⟨⟨(R u84 Z175 84),Z4452,(R Z7787 u44 44),(R u84 Z175 84)⟩,⟨(R (R u88 (R (R Z1232 u72 72) u86 86) 88) u120 120),(R Z5451 u120 120),(R (R u88 (R (R Z1232 u72 72) u86 86) 88) u120 120),(R (R u88 (R (R Z1232 u72 72) u86 86) 88) u120 120)⟩,⟨(R u49 Z2509 49),(R Z6675 u44 44),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3359,Z7160,Z3359,Z3359⟩⟩,⟨⟨(R Z484 u26 26),Z4708,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1504,(R Z5706 u120 120),Z1504,Z1504⟩,⟨(R u84 Z2688 84),Z6816,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3614,(R Z7253 u82 82),Z3614,Z3614⟩⟩,⟨⟨Z689,(R (R (R Z4880 u72 72) u103 103) u120 120),Z689,Z689⟩,⟨(R (R Z1814 u100 100) u103 103),Z5959,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R Z3012 u106 106),(R Z6908 u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩,⟨Z3827,Z7440,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4116,Z7695,(R u65 Z28 65)⟩,⟨(R u84 Z952 84),Z5100,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u112 Z2275 112),Z6285,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3228,Z7058,Z3228,Z3228⟩⟩,⟨⟨(R u65 Z239 65),(R Z4514 u100 100),(R Z7834 u44 44),(R u65 Z239 65)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),(R Z5493 u106 106),(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨(R u113 Z2534 113),Z6715,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3451,(R Z7178 u82 82),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z543 79),(R Z4750 u72 72),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1542,(R (R Z5735 u106 106) u120 120),Z1542,Z1542⟩,⟨(R u22 Z2768 22),Z6838,(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3649,(R (R Z7283 u44 44) u82 82),Z3649,Z3649⟩⟩,⟨⟨Z709,Z4908,Z709,Z709⟩,⟨(R Z1923 u103 103),Z6027,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨Z3071,Z6937,Z3071,Z3071⟩,⟨Z3864,Z7484,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4166,Z7727,(R u1 Z45 1)⟩,⟨(R Z1072 u86 86),(R Z5138 u100 100),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2344 u111 111),Z6499,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u127 Z3254 127),(R Z7108 u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4564 u100 100) u106 106),Z7852,(R u79 Z340 79)⟩,⟨(R Z1390 u92 92),(R (R Z5610 u100 100) u106 106),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u49 Z2551 49),Z6744,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3496,(R Z7216 u82 82),Z3496,Z3496⟩⟩,⟨⟨(R Z590 u44 44),(R Z4827 u72 72),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1631 u24 24),(R (R Z5772 u100 100) u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6860,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3686,(R Z7341 u92 92),Z3686,Z3686⟩⟩,⟨⟨(R u15 Z728 15),Z4980,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u102 Z1975 102),Z6087,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R Z3119 u92 92),(R Z6974 u92 92),(R Z3119 u92 92),(R Z3119 u92 92)⟩,⟨Z3886,Z7621,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4342 u106 106),Z7757,(R u65 Z126 65)⟩,⟨Z1129,(R Z5170 u103 103),Z1129,Z1129⟩,⟨(R u102 Z2382 102),Z6579,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 (R u112 Z3296 112) 127),Z7128,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4644 u103 103),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1479,Z5661,Z1479,Z1479⟩,⟨(R u113 Z2623 113),Z6764,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3543,(R (R Z7234 u82 82) u92 92),Z3543,Z3543⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4851 u72 72) u103 103),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1734 u38 38),(R Z5827 u103 103),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2965,Z6886,Z2965,Z2965⟩,⟨Z3742,Z7397,Z3742,Z3742⟩⟩,⟨⟨(R u79 Z751 79),Z5006,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2134 u106 106),Z6163,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3165 127),Z6998,(R u127 Z3165 127),(R u127 Z3165 127)⟩,⟨(R (R Z4018 u72 72) u103 103),(R Z7648 u92 92),(R (R Z4018 u72 72) u103 103),(R (R Z4018 u72 72) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4078,(R (R Z7681 u44 44) u92 92),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5041 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2219,(R Z6227 u82 82),Z2219,Z2219⟩,⟨Z3215,(R Z7038 u82 82),Z3215,Z3215⟩⟩,⟨⟨(R u1 Z199 1),Z4468,Z7791,(R u1 Z199 1)⟩,⟨(R Z1260 u26 26),(R (R Z5465 u100 100) u103 103),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u49 Z2515 49),(R Z6687 u44 44),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3394,(R Z7165 u44 44),Z3394,Z3394⟩⟩,⟨⟨(R u90 Z491 90),(R Z4728 u120 120),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u22 Z1514 22),(R Z5711 u100 100),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u49 Z2719 49),(R Z6823 u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3618,(R (R Z7260 u44 44) u82 82),Z3618,Z3618⟩⟩,⟨⟨Z693,(R (R Z4884 u72 72) u106 106),Z693,Z693⟩,⟨Z1822,Z5967,Z1822,Z1822⟩,⟨(R u63 Z3035 63),(R Z6914 u82 82),(R u63 Z3035 63),(R u63 Z3035 63)⟩,⟨Z3831,(R Z7448 u44 44),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4140,Z7702,(R u65 Z32 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z5119 u103 103),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2295,Z6291,Z2295,Z2295⟩,⟨(R u63 Z3234 63),(R Z7070 u92 92),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u22 Z255 22),(R Z4526 u106 106),Z7838,(R u22 Z255 22)⟩,⟨Z1341,Z5508,Z1341,Z1341⟩,⟨(R u113 Z2538 113),Z6720,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3456,(R Z7189 u82 82),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4761 u72 72) u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5741,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2806,(R Z6843 u44 44),Z2806,Z2806⟩,⟨Z3658,(R Z7287 u82 82),Z3658,Z3658⟩⟩,⟨⟨Z714,(R Z4913 u103 103),Z714,Z714⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6038,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z3086,Z6943,Z3086,Z3086⟩,⟨Z3874,Z7488,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4178 u120 120),Z7732,(R u65 Z66 65)⟩,⟨(R u22 Z1082 22),(R Z5145 u120 120),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2354,Z6531,Z2354,Z2354⟩,⟨(R u127 Z3261 127),(R Z7114 u92 92),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z364,(R (R Z4580 u100 100) u120 120),Z364,Z364⟩,⟨Z1401,(R (R Z5625 u103 103) u106 106),Z1401,Z1401⟩,⟨(R u113 Z2572 113),(R Z6749 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3503,(R Z7221 u82 82),Z3503,Z3503⟩⟩,⟨⟨Z602,(R Z4832 u72 72),Z602,Z602⟩,⟨Z1659,(R Z5778 u100 100),Z1659,Z1659⟩,⟨(R u49 Z2921 49),Z6873,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3703,Z7351,Z3703,Z3703⟩⟩,⟨⟨(R u15 Z734 15),(R Z4988 u120 120),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z2001 u40 40),Z6095,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z3123 u92 92),(R Z6979 u92 92),(R Z3123 u92 92),(R Z3123 u92 92)⟩,⟨(R Z3978 u72 72),(R Z7626 u44 44),(R Z3978 u72 72),(R Z3978 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4358 u120 120),(R Z7761 u44 44),(R u65 Z130 65)⟩,⟨(R Z1153 u24 24),(R Z5177 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u112 Z2390 112),Z6591,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3318,Z7134,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4662 u106 106) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1490,(R Z5670 u100 100),Z1490,Z1490⟩,⟨(R u113 Z2634 113),Z6777,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3560,(R Z7238 u82 82),Z3560,Z3560⟩⟩,⟨⟨(R u79 Z646 79),(R Z4857 u72 72),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u102 Z1757 102),(R (R Z5840 u106 106) u120 120),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R Z2987 u26 26),Z6892,(R Z2987 u26 26),(R Z2987 u26 26)⟩,⟨Z3756,Z7422,Z3756,Z3756⟩⟩,⟨⟨(R u15 Z760 15),Z5011,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2143,(R Z6174 u82 82),Z2143,Z2143⟩,⟨Z3183,Z7006,Z3183,Z3183⟩,⟨(R Z4026 u72 72),(R Z7654 u92 92),(R Z4026 u72 72),(R Z4026 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4090 u103 103),(R Z7685 u92 92),(R u65 Z20 65)⟩,⟨(R Z938 u20 20),(R Z5054 u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2230,(R Z6246 u92 92),Z2230,Z2230⟩,⟨Z3220,(R Z7043 u82 82),Z3220,Z3220⟩⟩,⟨⟨(R u65 Z221 65),(R Z4488 u106 106),Z7796,(R u65 Z221 65)⟩,⟨(R u90 Z1267 90),(R Z5472 u100 100),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u113 Z2526 113),Z6699,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3412,Z7169,Z3412,Z3412⟩⟩,⟨⟨(R u90 Z502 90),(R Z4740 u72 72),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 Z1527 90),(R Z5716 u100 100),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2738 113),(R Z6828 u92 92),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3633,(R Z7264 u82 82),Z3633,Z3633⟩⟩,⟨⟨Z697,(R Z4889 u72 72),Z697,Z697⟩,⟨(R (R Z1844 u40 40) u44 44),Z5994,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u127 Z3050 127),Z6921,(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z3847,Z7455,Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4148,Z7719,(R u1 Z37 1)⟩,⟨Z1023,Z5127,Z1023,Z1023⟩,⟨Z2326,Z6338,Z2326,Z2326⟩,⟨(R u63 Z3239 63),(R Z7077 u44 44),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4542 u120 120),(R Z7843 u44 44),(R u102 Z282 102)⟩,⟨Z1364,Z5596,Z1364,Z1364⟩,⟨(R u49 Z2543 49),Z6728,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3463,(R Z7193 u82 82),Z3463,Z3463⟩⟩,⟨⟨Z562,(R Z4801 u72 72),Z562,Z562⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5752,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 Z2847 127),Z6847,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3665,(R Z7291 u82 82),Z3665,Z3665⟩⟩,⟨⟨Z718,Z4920,Z718,Z718⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6051,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R Z3096 u44 44),Z6960,(R Z3096 u44 44),(R Z3096 u44 44)⟩,⟨Z3878,Z7591,Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z88,Z4188,Z7737,Z88⟩,⟨(R u22 Z1086 22),(R (R Z5150 u100 100) u106 106),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R (R Z2369 u38 38) u48 48),(R Z6551 u44 44),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨(R u63 Z3266 63),Z7118,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4588 u100 100),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R Z1416 u20 20) u26 26),(R Z5636 u106 106),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨Z2594,(R Z6754 u82 82),Z2594,Z2594⟩,⟨Z3527,(R Z7225 u82 82),Z3527,Z3527⟩⟩,⟨⟨(R Z612 u92 92),(R Z4838 u72 72),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5787 u100 100) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2946 113),(R Z6877 u44 44),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3719,Z7361,Z3719,Z3719⟩⟩,⟨⟨(R u15 Z739 15),(R Z4994 u103 103),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z2104,Z6107,Z2104,Z2104⟩,⟨(R u63 Z3140 63),(R Z6987 u44 44),(R u63 Z3140 63),(R u63 Z3140 63)⟩,⟨(R Z3998 u72 72),(R Z7633 u92 92),(R Z3998 u72 72),(R Z3998 u72 72)⟩⟩⟩,⟨⟨⟨Z152,Z4426,Z7766,Z152⟩,⟨(R u88 Z1159 88),Z5192,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6611 u44 44),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3324,(R Z7140 u44 44),Z3324,Z3324⟩⟩,⟨⟨Z455,Z4676,Z455,Z455⟩,⟨Z1494,(R Z5685 u103 103),Z1494,Z1494⟩,⟨Z2647,Z6782,Z2647,Z2647⟩,⟨Z3585,(R (R Z7243 u44 44) u82 82),Z3585,Z3585⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4862 u72 72) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1786,(R (R Z5850 u106 106) u120 120),Z1786,Z1786⟩,⟨(R Z2991 u26 26),Z6899,(R Z2991 u26 26),(R Z2991 u26 26)⟩,⟨Z3771,(R (R Z7429 u44 44) u92 92),Z3771,Z3771⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5018 u100 100) u120 120),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2153,(R Z6191 u82 82),Z2153,Z2153⟩,⟨Z3198,Z7023,Z3198,Z3198⟩,⟨(R (R Z4038 u72 72) u120 120),(R Z7658 u92 92),(R (R Z4038 u72 72) u120 120),(R (R Z4038 u72 72) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4100,Z7691,(R u65 Z24 65)⟩,⟨(R u84 Z948 84),(R Z5092 u100 100),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z2238 u111 111),Z6270,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3224,(R Z7049 u82 82),Z3224,Z3224⟩⟩,⟨⟨(R u65 Z232 65),Z4508,Z7814,(R u65 Z232 65)⟩,⟨(R u90 Z1320 90),(R Z5487 u103 103),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u113 Z2530 113),Z6707,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3432,(R Z7173 u82 82),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z518 15),(R Z4745 u72 72),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 Z1533 90),(R Z5730 u103 103),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2745 113),(R Z6834 u44 44),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3641,(R Z7279 u82 82),Z3641,Z3641⟩⟩,⟨⟨Z705,(R (R Z4901 u72 72) u120 120),Z705,Z705⟩,⟨(R Z1894 u38 38),(R Z6011 u44 44),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z3061 127),Z6933,(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z3859,Z7477,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4158 u103 103),(R Z7723 u44 44),(R u1 Z41 1)⟩,⟨Z1064,Z5132,Z1064,Z1064⟩,⟨Z2339,Z6446,Z2339,Z2339⟩,⟨(R u127 Z3249 127),Z7097,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z302 15),Z4550,(R Z7847 u44 44),(R u15 Z302 15)⟩,⟨Z1383,(R Z5605 u120 120),Z1383,Z1383⟩,⟨(R u49 Z2547 49),Z6737,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3488,(R Z7199 u82 82),Z3488,Z3488⟩⟩,⟨⟨Z579,(R Z4807 u72 72),Z579,Z579⟩,⟨(R Z1627 u24 24),(R (R Z5766 u100 100) u103 103),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2880 u40 40),Z6852,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3680,Z7305,Z3680,Z3680⟩⟩,⟨⟨Z722,(R Z4959 u106 106),Z722,Z722⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6067,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z3108,Z6970,Z3108,Z3108⟩,⟨Z3882,(R Z7600 u44 44),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4324,(R Z7743 u44 44),(R u65 Z115 65)⟩,⟨(R u22 Z1096 22),(R (R Z5165 u103 103) u106 106),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R (R Z2374 u38 38) u48 48),Z6562,(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,⟨(R u63 Z3273 63),Z7124,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4632 u103 103),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1469,(R Z5653 u100 100),Z1469,Z1469⟩,⟨(R u49 Z2607 49),(R Z6760 u82 82),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3538,(R (R Z7229 u82 82) u92 92),Z3538,Z3538⟩⟩,⟨⟨(R Z617 u92 92),(R (R Z4846 u72 72) u120 120),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5820 u103 103) u106 106) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2955 113),Z6881,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3735,Z7387,Z3735,Z3735⟩⟩,⟨⟨(R u79 Z744 79),Z5001,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2122,Z6147,Z2122,Z2122⟩,⟨(R u127 Z3154 127),Z6991,(R u127 Z3154 127),(R u127 Z3154 127)⟩,⟨(R Z4006 u72 72),(R Z7641 u92 92),(R Z4006 u72 72),(R Z4006 u72 72)⟩⟩⟩,⟨⟨⟨Z163,(R Z4438 u103 103),Z7773,Z163⟩,⟨Z1167,(R Z5444 u100 100),Z1167,Z1167⟩,⟨(R u112 (R u104 Z2498 104) 112),Z6627,(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,⟨Z3328,Z7144,Z3328,Z3328⟩⟩,⟨⟨(R Z480 u26 26),Z4692,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1499,(R Z5692 u106 106),Z1499,Z1499⟩,⟨(R Z2669 u20 20),Z6790,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3594,(R Z7247 u82 82),Z3594,Z3594⟩⟩,⟨⟨Z669,(R (R Z4867 u72 72) u100 100),Z669,Z669⟩,⟨Z1791,(R Z5866 u120 120),Z1791,Z1791⟩,⟨Z3002,(R Z6904 u82 82),Z3002,Z3002⟩,⟨Z3794,(R Z7433 u92 92),Z3794,Z3794⟩⟩,⟨⟨(R u79 Z790 79),(R Z5030 u103 103),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z2159 u44 44),(R Z6199 u82 82),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3202,(R Z7029 u44 44),Z3202,Z3202⟩,⟨(R Z4046 u72 72),(R (R Z7673 u44 44) u92 92),(R Z4046 u72 72),(R Z4046 u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4064,(R (R Z7678 u44 44) u92 92),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5036 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2214 u44 44),(R Z6222 u82 82),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3212,Z7034,Z3212,Z3212⟩⟩,⟨⟨(R u84 Z181 84),(R Z4458 u120 120),(R Z7788 u44 44),(R u84 Z181 84)⟩,⟨Z1235,Z5452,Z1235,Z1235⟩,⟨(R u49 Z2510 49),(R Z6679 u44 44),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3372,Z7161,Z3372,Z3372⟩⟩,⟨⟨(R Z485 u26 26),(R Z4722 u120 120),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u22 Z1508 22),Z5707,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R (R Z2694 u100 100) u120 120),Z6817,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,⟨Z3615,(R Z7254 u82 82),Z3615,Z3615⟩⟩,⟨⟨Z690,(R (R Z4881 u72 72) u103 103),Z690,Z690⟩,⟨(R Z1815 u100 100),(R Z5962 u82 82),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z3018,(R Z6911 u82 82),Z3018,Z3018⟩,⟨Z3828,Z7441,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4120,Z7696,(R u65 Z29 65)⟩,⟨Z961,Z5101,Z961,Z961⟩,⟨Z2278,Z6286,Z2278,Z2278⟩,⟨Z3229,Z7062,Z3229,Z3229⟩⟩,⟨⟨Z244,(R Z4516 u100 100),(R Z7835 u44 44),Z244⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),Z5498,(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨(R u113 Z2535 113),Z6716,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3452,(R Z7179 u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z544 79),(R Z4756 u72 72),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u90 Z1545 90),(R Z5736 u106 106),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u102 Z2787 102),Z6839,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3651,(R (R Z7284 u44 44) u82 82),Z3651,Z3651⟩⟩,⟨⟨Z710,Z4909,Z710,Z710⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6031,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z3075,Z6940,Z3075,Z3075⟩,⟨Z3866,Z7485,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4168,Z7728,(R u65 Z62 65)⟩,⟨(R Z1074 u86 86),(R Z5140 u103 103),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2345 u111 111),Z6503,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u127 Z3256 127),(R Z7109 u92 92),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4568 u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1392 u92 92),(R (R Z5614 u100 100) u120 120),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u113 Z2568 113),Z6746,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3498,(R Z7217 u82 82),Z3498,Z3498⟩⟩,⟨⟨Z593,(R (R Z4828 u72 72) u100 100),Z593,Z593⟩,⟨(R u88 Z1646 88),(R (R Z5773 u100 100) u106 106),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6869 u44 44),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3688,Z7343,Z3688,Z3688⟩⟩,⟨⟨(R u15 Z730 15),(R Z4981 u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1989,Z6090,Z1989,Z1989⟩,⟨(R Z3120 u92 92),(R Z6976 u92 92),(R Z3120 u92 92),(R Z3120 u92 92)⟩,⟨(R Z3934 u100 100),Z7622,(R Z3934 u100 100),(R Z3934 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4344 u106 106),Z7758,(R u65 Z127 65)⟩,⟨Z1141,(R Z5171 u103 103),Z1141,Z1141⟩,⟨Z2384,(R Z6583 u44 44),Z2384,Z2384⟩,⟨(R u127 Z3297 127),Z7131,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4648 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1480,Z5662,Z1480,Z1480⟩,⟨(R u113 Z2624 113),Z6769,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3553,(R (R Z7235 u82 82) u92 92),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4852 u72 72) u106 106),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1735 u38 38),(R Z5831 u103 103),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2976,(R Z6889 u92 92),Z2976,Z2976⟩,⟨Z3745,(R Z7411 u92 92),Z3745,Z3745⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z5007,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z2135,Z6166,Z2135,Z2135⟩,⟨(R u127 Z3166 127),Z6999,(R u127 Z3166 127),(R u127 Z3166 127)⟩,⟨(R (R Z4020 u72 72) u103 103),(R Z7649 u92 92),(R (R Z4020 u72 72) u103 103),(R (R Z4020 u72 72) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4080,(R Z7682 u92 92),(R u1 Z15 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5044 u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2224,(R Z6231 u82 82),Z2224,Z2224⟩,⟨Z3216,(R Z7040 u82 82),Z3216,Z3216⟩⟩,⟨⟨(R u1 Z200 1),Z4470,Z7793,(R u1 Z200 1)⟩,⟨(R u90 Z1262 90),(R (R Z5466 u100 100) u106 106),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u49 Z2518 49),Z6691,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3395,(R Z7166 u44 44),Z3395,Z3395⟩⟩,⟨⟨Z496,Z4732,Z496,Z496⟩,⟨(R u22 Z1515 22),(R Z5712 u100 100),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2727 113),(R (R Z6824 u44 44) u92 92),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3619,(R Z7261 u82 82),Z3619,Z3619⟩⟩,⟨⟨Z694,(R (R (R Z4886 u72 72) u106 106) u120 120),Z694,Z694⟩,⟨Z1828,Z5970,Z1828,Z1828⟩,⟨(R u63 Z3037 63),(R Z6915 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3832,Z7450,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4142,Z7704,(R u65 Z34 65)⟩,⟨(R u84 Z1006 84),(R Z5120 u106 106),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2300,Z6310,Z2300,Z2300⟩,⟨(R u63 Z3235 63),Z7071,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u22 Z259 22),Z4530,Z7839,(R u22 Z259 22)⟩,⟨Z1343,Z5587,Z1343,Z1343⟩,⟨(R u113 Z2540 113),Z6721,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3458,(R (R Z7190 u82 82) u92 92),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4765 u72 72) u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5744 u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 Z2814 63),Z6844,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3660,(R Z7288 u82 82),Z3660,Z3660⟩⟩,⟨⟨Z715,(R Z4914 u106 106),Z715,Z715⟩,⟨(R u102 Z1955 102),Z6039,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z3089,Z6944,Z3089,Z3089⟩,⟨Z3875,(R (R Z7573 u44 44) u92 92),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4180 u120 120),Z7733,(R u65 Z68 65)⟩,⟨(R u22 Z1083 22),Z5146,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2355,Z6535,Z2355,Z2355⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7115 u92 92),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4584 u100 100),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1404,(R Z5630 u103 103),Z1404,Z1404⟩,⟨(R u113 Z2573 113),(R Z6751 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3505,(R (R Z7222 u44 44) u82 82),Z3505,Z3505⟩⟩,⟨⟨Z604,(R (R Z4835 u72 72) u120 120),Z604,Z604⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5780 u100 100) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2932 49),(R Z6874 u44 44),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3710,Z7356,Z3710,Z3710⟩⟩,⟨⟨(R u15 Z735 15),Z4990,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z2002 u40 40),Z6099,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3124,(R Z6980 u92 92),Z3124,Z3124⟩,⟨(R Z3980 u72 72),Z7629,(R Z3980 u72 72),(R Z3980 u72 72)⟩⟩⟩,⟨⟨⟨Z139,Z4362,(R Z7762 u44 44),Z139⟩,⟨(R Z1154 u24 24),(R Z5180 u120 120),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u102 Z2394 102),Z6595,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3319,Z7135,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4664 u106 106) u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1491,(R Z5671 u100 100),Z1491,Z1491⟩,⟨(R u113 Z2635 113),Z6778,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3575,(R Z7239 u82 82),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z647 79),(R Z4858 u72 72),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5841 u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R Z2988 u26 26),Z6895,(R Z2988 u26 26),(R Z2988 u26 26)⟩,⟨Z3763,(R Z7423 u92 92),Z3763,Z3763⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5013 u100 100) u103 103),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2144,(R Z6175 u82 82),Z2144,Z2144⟩,⟨Z3185,Z7007,Z3185,Z3185⟩,⟨(R Z4028 u72 72),(R (R Z7655 u44 44) u92 92),(R Z4028 u72 72),(R Z4028 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4092 u103 103),(R Z7686 u92 92),(R u65 Z21 65)⟩,⟨(R Z939 u20 20),(R Z5055 u120 120),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2235,Z6250,Z2235,Z2235⟩,⟨Z3221,(R Z7044 u82 82),Z3221,Z3221⟩⟩,⟨⟨(R u65 Z225 65),Z4492,(R Z7809 u44 44),(R u65 Z225 65)⟩,⟨(R u90 Z1268 90),(R (R Z5481 u103 103) u106 106),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u113 Z2527 113),Z6702,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3417,Z7170,Z3417,Z3417⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z4741 u72 72) u100 100),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1529,(R (R Z5725 u103 103) u106 106),Z1529,Z1529⟩,⟨(R u113 Z2739 113),Z6829,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3635,(R (R Z7267 u44 44) u82 82),Z3635,Z3635⟩⟩,⟨⟨Z702,(R Z4892 u72 72),Z702,Z702⟩,⟨Z1871,Z5995,Z1871,Z1871⟩,⟨(R u127 Z3051 127),Z6922,(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z3848,Z7458,Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4149 u100 100),Z7720,(R u1 Z38 1)⟩,⟨(R u22 Z1025 22),(R Z5128 u100 100),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2327,Z6342,Z2327,Z2327⟩,⟨(R u63 Z3241 63),Z7078,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4544 u120 120),(R Z7844 u44 44),(R u102 Z291 102)⟩,⟨Z1366,(R Z5598 u100 100),Z1366,Z1366⟩,⟨(R u49 Z2544 49),Z6729,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3464,(R Z7196 u82 82),Z3464,Z3464⟩⟩,⟨⟨Z565,(R (R Z4803 u72 72) u100 100),Z565,Z565⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5761 u100 100) u103 103) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 Z2850 127),Z6848,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3666,(R Z7292 u82 82),Z3666,Z3666⟩⟩,⟨⟨Z719,Z4954,Z719,Z719⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6059,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z3099,Z6961,Z3099,Z3099⟩,⟨Z3879,(R Z7592 u44 44),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4318,Z7738,(R u1 Z91 1)⟩,⟨(R u22 Z1093 22),(R (R Z5154 u100 100) u120 120),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R (R Z2370 u38 38) u48 48),Z6555,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨(R u63 Z3268 63),Z7119,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4624 u103 103) u106 106),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z5637 u106 106),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u49 Z2596 49),(R Z6755 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3528,(R Z7226 u82 82),Z3528,Z3528⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z4839 u72 72) u100 100),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5788 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2947 113),Z6878,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3721,(R Z7365 u44 44),Z3721,Z3721⟩⟩,⟨⟨(R u15 Z741 15),(R Z4995 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2105,Z6131,Z2105,Z2105⟩,⟨(R u127 Z3151 127),Z6988,(R u127 Z3151 127),(R u127 Z3151 127)⟩,⟨(R Z4000 u72 72),(R Z7634 u92 92),(R Z4000 u72 72),(R Z4000 u72 72)⟩⟩⟩,⟨⟨⟨Z156,Z4428,Z7767,Z156⟩,⟨(R u88 Z1161 88),(R Z5436 u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u112 (R u104 Z2491 104) 112),Z6615,(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,⟨Z3325,Z7141,Z3325,Z3325⟩⟩,⟨⟨Z459,(R Z4682 u120 120),Z459,Z459⟩,⟨Z1495,(R Z5686 u103 103),Z1495,Z1495⟩,⟨Z2652,Z6783,Z2652,Z2652⟩,⟨Z3587,(R Z7244 u82 82),Z3587,Z3587⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4863 u72 72) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1787,(R (R Z5851 u106 106) u120 120),Z1787,Z1787⟩,⟨Z2992,Z6900,Z2992,Z2992⟩,⟨Z3773,(R Z7430 u92 92),Z3773,Z3773⟩⟩,⟨⟨(R u79 Z785 79),(R Z5019 u100 100),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2154,(R Z6194 u82 82),Z2154,Z2154⟩,⟨Z3199,Z7026,Z3199,Z3199⟩,⟨(R (R Z4040 u72 72) u120 120),(R Z7659 u92 92),(R (R Z4040 u72 72) u120 120),(R (R Z4040 u72 72) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4104,(R Z7692 u44 44),(R u65 Z25 65)⟩,⟨(R u84 Z949 84),(R Z5094 u103 103),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R Z2240 u111 111),(R Z6275 u44 44),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3225,(R Z7050 u82 82),Z3225,Z3225⟩⟩,⟨⟨(R u65 Z233 65),Z4510,Z7816,(R u65 Z233 65)⟩,⟨(R u90 Z1321 90),(R Z5488 u106 106),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u113 Z2531 113),Z6711,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3434,(R Z7175 u82 82),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z519 15),(R Z4746 u72 72),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1536,(R Z5731 u103 103),Z1536,Z1536⟩,⟨Z2750,Z6835,Z2750,Z2750⟩,⟨Z3642,(R Z7280 u82 82),Z3642,Z3642⟩⟩,⟨⟨Z706,(R (R Z4902 u72 72) u120 120),Z706,Z706⟩,⟨(R Z1896 u38 38),Z6015,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z3062 127),(R Z6934 u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨Z3860,(R Z7479 u44 44),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4160 u103 103),(R Z7724 u44 44),(R u1 Z42 1)⟩,⟨Z1065,(R Z5135 u120 120),Z1065,Z1065⟩,⟨Z2340,(R Z6451 u92 92),Z2340,Z2340⟩,⟨(R u127 Z3250 127),Z7101,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4552,(R Z7848 u44 44),(R u15 Z308 15)⟩,⟨Z1387,Z5606,Z1387,Z1387⟩,⟨(R u49 Z2548 49),Z6738,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3489,(R Z7200 u82 82),Z3489,Z3489⟩⟩,⟨⟨Z582,(R (R Z4810 u72 72) u120 120),Z582,Z582⟩,⟨(R Z1628 u24 24),(R (R Z5767 u100 100) u103 103),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2881 u24 24),Z6854,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3682,(R Z7337 u92 92),Z3682,Z3682⟩⟩,⟨⟨Z723,(R Z4963 u120 120),Z723,Z723⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6071,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z3109,(R Z6971 u92 92),Z3109,Z3109⟩,⟨Z3883,Z7603,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4332 u100 100),(R Z7754 u44 44),(R u65 Z116 65)⟩,⟨(R (R u22 Z1097 22) u24 24),(R Z5166 u103 103),(R (R u22 Z1097 22) u24 24),(R (R u22 Z1097 22) u24 24)⟩,⟨(R u112 (R u102 Z2376 102) 112),Z6563,(R u112 (R u102 Z2376 102) 112),(R u112 (R u102 Z2376 102) 112)⟩,⟨(R u127 Z3291 127),Z7125,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4638 u103 103) u120 120),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1470,(R Z5655 u103 103),Z1470,Z1470⟩,⟨(R u49 Z2610 49),(R Z6761 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3539,(R (R Z7230 u82 82) u92 92),Z3539,Z3539⟩⟩,⟨⟨Z618,(R Z4847 u72 72),Z618,Z618⟩,⟨Z1712,(R (R Z5821 u103 103) u106 106),Z1712,Z1712⟩,⟨(R u113 Z2956 113),Z6882,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3738,(R Z7389 u44 44),Z3738,Z3738⟩⟩,⟨⟨(R u79 Z747 79),(R Z5002 u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2130 u106 106),(R Z6151 u44 44),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3162 127),Z6992,(R u127 Z3162 127),(R u127 Z3162 127)⟩,⟨(R Z4008 u72 72),(R Z7643 u92 92),(R Z4008 u72 72),(R Z4008 u72 72)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4440 u103 103),(R Z7782 u44 44),(R Z164 u20 20)⟩,⟨Z1168,(R Z5446 u103 103),Z1168,Z1168⟩,⟨(R u112 Z2499 112),Z6659,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3352,Z7151,Z3352,Z3352⟩⟩,⟨⟨Z481,(R Z4698 u120 120),Z481,Z481⟩,⟨Z1500,Z5697,Z1500,Z1500⟩,⟨(R Z2670 u20 20),Z6791,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3595,(R Z7248 u82 82),Z3595,Z3595⟩⟩,⟨⟨Z671,(R (R (R Z4876 u72 72) u103 103) u106 106),Z671,Z671⟩,⟨Z1811,(R Z5872 u120 120),Z1811,Z1811⟩,⟨(R u90 Z3004 90),(R (R Z6905 u82 82) u92 92),(R u90 Z3004 90),(R u90 Z3004 90)⟩,⟨Z3799,Z7434,Z3799,Z3799⟩⟩,⟨⟨(R u112 (R u79 Z791 79) 112),(R Z5031 u103 103),(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨(R Z2162 u44 44),(R Z6203 u82 82),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3203,(R Z7030 u44 44),Z3203,Z3203⟩,⟨(R Z4048 u72 72),(R Z7674 u92 92),(R Z4048 u72 72),(R Z4048 u72 72)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31912 ok31912)
